/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MeasuredPauliShadows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-qubit depth-zero noisy Pauli shadow

The diagonal input family is depolarized before the equivalent Pauli-record
measurement. The inverse-calibrated Z score has a state-independent raw second
moment and an exactly computable state-dependent variance.

See [the fixed preprint, Eq. (35)](https://arxiv.org/pdf/2311.10137v2#page=11).
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.NoisyDepthSh24.ZeroDepth

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Matrix
open scoped ComplexOrder

set_option autoImplicit false
set_option warningAsError true

/-- The two computational-basis populations of a polarized qubit. -/
def population (z : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (1 + z) / 2 else (1 - z) / 2

/-- The actual qubit matrix with polarization z in the computational basis. -/
def diagonalState (z : ℝ) : Operator 2 :=
  Matrix.diagonal fun i => (population z i : ℂ)

/-- A polarization in the interval from minus one to one gives a physical density matrix. -/
theorem diagonal_density (z : ℝ) (hz : |z| ≤ 1) : IsDensityOperator (diagonalState z) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hz
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ (population z i : ℂ)
    rw [Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    fin_cases i <;> norm_num [population] <;> linarith
  · simp only [diagonalState, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num [population, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div]
    ring

/-- Interpolating with the maximally mixed state scales the polarization by the retention factor. -/
theorem retention_mix (f z : ℝ) :
    diagonalState (f * z) =
      (f : ℂ) • diagonalState z + ((1 - f : ℝ) : ℂ) • diagonalState 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalState, population, Matrix.diagonal_apply, Matrix.smul_apply,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, smul_eq_mul] <;>
    ring

/-- The zero-polarization matrix is one half of the identity. -/
theorem diagonal_zero : diagonalState 0 = (1 / 2 : ℂ) • (1 : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalState, population, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]

/-- The depolarizing mixture can be applied after the basis change without changing the measured
operator, provided the basis change is unitary. -/
theorem retention_after (U : Operator 2) (hU : U * Uᴴ = 1) (f z : ℝ) :
    U * diagonalState (f * z) * Uᴴ =
      (f : ℂ) • (U * diagonalState z * Uᴴ) + ((1 - f : ℝ) : ℂ) • diagonalState 0 := by
  rw [retention_mix, diagonal_zero]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

/-- Each measured basis applies the retention mixture after its unitary basis change. -/
theorem basis_retention (a : Fin 3) (f z : ℝ) :
    pauliBasisMatrix a * diagonalState (f * z) * (pauliBasisMatrix a)ᴴ =
      (f : ℂ) • (pauliBasisMatrix a * diagonalState z * (pauliBasisMatrix a)ᴴ) +
        ((1 - f : ℝ) : ℂ) • diagonalState 0 := by
  apply retention_after
  rw [← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff]
  exact pauliBasisMatrix_unitary a

/-- Retention between zero and one keeps the depolarized input physical. -/
theorem retained_density (f z : ℝ) (hf : 0 ≤ f) (hf₁ : f ≤ 1) (hz : |z| ≤ 1) :
    IsDensityOperator (diagonalState (f * z)) := by
  apply diagonal_density
  rw [abs_mul, abs_of_nonneg hf]
  exact (mul_le_mul_of_nonneg_left hz hf).trans (by simpa using hf₁)

/-- Uniform-axis, actual Born law of the depolarized diagonal input. -/
def zeroRecord (f z : ℝ) (hf : 0 ≤ f) (hf₁ : f ≤ 1) (hz : |z| ≤ 1) :
    FinDist (Fin 3 × Bool) :=
  pauliRecordDist (diagonalState (f * z)) (retained_density f z hf hf₁ hz)

/-- The inverse-calibrated outcome coefficient for the Pauli Z observable. -/
def zeroScore (f : ℝ) : Fin 3 × Bool → ℝ :=
  pauliSnapshotValue 0 (fun a => if a = 2 then 1 / f else 0)

/-- Inverting the retained, uniformly selected Pauli direction multiplies its nonidentity
coefficient by three divided by the physical retention. -/
def inverseRecord (f : ℝ) (o : Fin 3 × Bool) : Operator 2 :=
  (1 / 2 : ℂ) • (1 + ((3 / f * (if o.2 then 1 else -1) : ℝ) : ℂ) • pauliMatrix o.1)

/-- The real score is the Z expectation of the reconstructed matrix for every outcome. -/
theorem score_trace (f : ℝ) (o : Fin 3 × Bool) :
    (Matrix.trace (pauliZ * inverseRecord f o)).re = zeroScore f o := by
  obtain ⟨a, b⟩ := o
  fin_cases a <;> cases b <;>
    norm_num [inverseRecord, zeroScore, pauliSnapshotValue, pauliMatrix, pauliX, pauliY, pauliZ,
      Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.normSq_apply,
      ← Complex.ofReal_inv]
  all_goals
    by_cases hf : f = 0
    · simp [hf]
    · field_simp [hf]
      all_goals ring

/-- The actual instrument probability has the uniform-axis Born weights for the diagonal family. -/
theorem record_mass (f z : ℝ) (hf : 0 ≤ f) (hf₁ : f ≤ 1) (hz : |z| ≤ 1)
    (a : Fin 3) (b : Bool) :
    (zeroRecord f z hf hf₁ hz).prob (a, b) =
      (1 + (if a = 2 then (if b then 1 else -1) * (f * z) else 0)) / 6 := by
  change instrumentProb pauliShadowRecordInstrument (diagonalState (f * z)) (a, b) = _
  rw [(pauli_record_kraus_and_mass.2 (diagonalState (f * z)) (a, b)).2]
  fin_cases a <;> cases b <;>
    norm_num [PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, diagonalState, population,
      Matrix.trace, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.div_re, Complex.normSq_apply] <;> ring

/-- The complete depth-zero moment statement for this physical input family. -/
def ZeroDepthLaw : Prop :=
  ∀ (f z : ℝ) (hf : 0 < f) (hf₁ : f ≤ 1) (hz : |z| ≤ 1),
    let p := zeroRecord f z hf.le hf₁ hz
    p.expect (zeroScore f) = z ∧
      p.expect (fun o => zeroScore f o ^ 2) = 3 / f ^ 2 ∧
      p.variance (zeroScore f) = 3 / f ^ 2 - z ^ 2

/-- The reconstructed mean, the raw second moment and the centered variance follow from the
Born outcome law and the inverse calibration. -/
theorem verified_zero_depth : ZeroDepthLaw := by
  intro f z hf hf₁ hz
  have hmean : (zeroRecord f z hf.le hf₁ hz).expect (zeroScore f) = z := by
    simp only [FinDist.expect, Fintype.sum_prod_type, sum_bool, record_mass, Fin.sum_univ_three,
      zeroScore, pauliSnapshotValue]
    norm_num
    field_simp [hf.ne']
    ring
  have hsecond : (zeroRecord f z hf.le hf₁ hz).expect (fun o => zeroScore f o ^ 2) = 3 / f ^ 2 := by
    simp only [FinDist.expect, Fintype.sum_prod_type, sum_bool, record_mass, Fin.sum_univ_three,
      zeroScore, pauliSnapshotValue]
    norm_num
    field_simp [hf.ne']
    ring
  exact ⟨hmean, hsecond, by rw [FinDist.variance_eq_expect_sq_sub, hmean, hsecond]⟩

/-- With the same physical retention one half, a pure state and the mixed state give different
variances even though the raw second moments agree. -/
theorem variance_witness :
    (zeroRecord (1/2) 1 (by norm_num) (by norm_num) (by norm_num)).variance (zeroScore (1/2)) = 11 ∧
    (zeroRecord (1/2) 0 (by norm_num) (by norm_num) (by norm_num)).variance (zeroScore (1/2)) = 12 := by
  constructor
  · have h := (verified_zero_depth (1/2) 1 (by norm_num) (by norm_num) (by norm_num)).2.2
    norm_num at h
    exact h
  · have h := (verified_zero_depth (1/2) 0 (by norm_num) (by norm_num) (by norm_num)).2.2
    norm_num at h
    exact h

end Qatlib.Papers.NoisyDepthSh24.ZeroDepth
end
