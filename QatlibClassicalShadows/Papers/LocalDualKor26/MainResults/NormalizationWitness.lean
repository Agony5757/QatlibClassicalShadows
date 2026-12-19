/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.InverseWeightedDual
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.PauliShadowStatistics
import Mathlib.Tactic.Module

/-! # Normalization of the optimal duals on the single-qubit Pauli measurement

Korhonen et al., arXiv:2511.02555v2, Eqs. (7) and (9) print the canonical and the optimal
duals as `F⁻¹(Π_m)` where `F` is the frame operator with weights `1 / Tr[Π_m]` and
`1 / Tr[Π_m ρ]`. On the six Pauli effects `Π_{a,b} = P_{a,b} / 3` those operators are not
duals: they reconstruct every observable scaled by the weight. The witnesses below identify
the printed operators through their defining frame equation and evaluate the reconstruction
of `σ_z`. Dividing by the weight gives `9Π_m - I = 3P_{a,b} - I`, the classical shadow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators InnerProductSpace ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank

namespace Qatlib.Papers.LocalDualKor26.MainResults.NormalizationWitness

open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame

open Matrix

/-- Real scalar multiples of complex matrices are their complex scalar multiples. -/
theorem real_smul_matrix (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (r : ℝ) • M = ((r : ℂ)) • M := by
  ext i j
  simp [Algebra.smul_def]

/-- A Pauli matrix as a Hermitian operator. -/
noncomputable def pauliHermitian (a : Fin 3) : HermitianMat (Fin 2) ℂ :=
  ⟨pauliMatrix a, pauliMatrix_conjTranspose a⟩

/-- The matrix of a Pauli operator is the Pauli matrix. -/
theorem pauliHermitian_mat (a : Fin 3) : (pauliHermitian a).mat = pauliMatrix a := rfl

/-- Pauli matrices are traceless. -/
theorem pauliHermitian_trace (a : Fin 3) : (pauliHermitian a).trace = 0 := by
  rw [HermitianMat.trace_eq_re_trace, pauliHermitian_mat, trace_pauliMatrix]
  rfl

/-- Pauli matrices are orthogonal with squared norm two. -/
theorem pauliHermitian_inner (a b : Fin 3) :
    ⟪pauliHermitian a, pauliHermitian b⟫_ℝ = if a = b then 2 else 0 := by
  rw [HermitianMat.inner_eq_re_trace]
  simp only [pauliHermitian_mat, trace_pauliMatrix_mul]
  split
  · norm_num
  · rfl

/-- Every 2×2 matrix is half of its trace times the identity plus its Pauli expansion. -/
theorem matrix_two_pauli_expansion (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = (1 / 2 : ℝ) • ((Matrix.trace M) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ a : Fin 3, (Matrix.trace (pauliMatrix a * M)) • pauliMatrix a) := by
  ext i j
  fin_cases i <;> fin_cases j
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul,
      pauliX, pauliY, pauliZ]
    ring
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul,
      pauliX, pauliY, pauliZ]
    ring_nf
    rw [Complex.I_sq]
    ring
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul,
      pauliX, pauliY, pauliZ]
    ring_nf
    rw [Complex.I_sq]
    ring
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul,
      pauliX, pauliY, pauliZ]
    ring

/-- Pauli expansion of a Hermitian qubit operator. -/
theorem hermitian_two_pauli (M : HermitianMat (Fin 2) ℂ) :
    M = (1 / 2 : ℝ) • (M.trace • (1 : HermitianMat (Fin 2) ℂ) +
      ∑ a : Fin 3, ⟪pauliHermitian a, M⟫_ℝ • pauliHermitian a) := by
  apply HermitianMat.ext
  have ht : ((M.trace : ℝ) : ℂ) = Matrix.trace M.mat := HermitianMat.trace_eq_trace M
  have hi : ∀ a : Fin 3, ((⟪pauliHermitian a, M⟫_ℝ : ℝ) : ℂ) =
      Matrix.trace (pauliMatrix a * M.mat) := fun a => HermitianMat.inner_eq_trace_rc (pauliHermitian a) M
  rw [matrix_two_pauli_expansion M.mat]
  simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
    HermitianMat.mat_finset_sum, pauliHermitian_mat, real_smul_matrix, ht, hi]

/-- The Pauli matrices are Hermitian. -/
theorem pauliMatrix_isHermitian (a : Fin 3) : (pauliMatrix a).IsHermitian :=
  pauliMatrix_conjTranspose a

/-- A real number is its own adjoint as a complex scalar. -/
theorem real_scalar_isSelfAdjoint (r : ℝ) : IsSelfAdjoint ((r : ℂ)) := by
  show star ((r : ℂ)) = ((r : ℂ))
  rw [Complex.star_def, Complex.conj_ofReal]

/-- The complex unit is its own adjoint. -/
theorem one_isSelfAdjoint : IsSelfAdjoint ((1 : ℂ)) := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num]
  exact real_scalar_isSelfAdjoint _

/-- Minus one is its own adjoint. -/
theorem neg_one_isSelfAdjoint : IsSelfAdjoint ((-1 : ℂ)) := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num]
  exact real_scalar_isSelfAdjoint _

/-- One half is its own adjoint. -/
theorem half_isSelfAdjoint : IsSelfAdjoint ((1 / 2 : ℂ)) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact real_scalar_isSelfAdjoint _

/-- One third is its own adjoint. -/
theorem one_third_isSelfAdjoint : IsSelfAdjoint ((1 / 3 : ℂ)) := by
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num]
  exact real_scalar_isSelfAdjoint _

/-- The Pauli outcome projectors are Hermitian. -/
theorem pauliProjector_isHermitian (a : Fin 3) (b : Bool) : (PauliProjector a b).IsHermitian := by
  have hs : IsSelfAdjoint ((if b then (1 : ℂ) else -1)) := by
    cases b
    · show IsSelfAdjoint (-1 : ℂ)
      exact neg_one_isSelfAdjoint
    · show IsSelfAdjoint (1 : ℂ)
      exact one_isSelfAdjoint
  unfold PauliProjector
  exact ((Matrix.isHermitian_one).add ((pauliMatrix_isHermitian a).smul hs)).smul half_isSelfAdjoint

/-- The classical shadows `3P - I` are Hermitian. -/
theorem pauliShadow_isHermitian (a : Fin 3) (b : Bool) : (PauliShadow b a).IsHermitian := by
  unfold PauliShadow
  exact ((pauliProjector_isHermitian a b).smul
    (show IsSelfAdjoint (3 : ℕ) from isSelfAdjoint_iff.mpr rfl)).sub (Matrix.isHermitian_one)

/-- The six effects `Π_{a,b} = P_{a,b}/3` of the single-qubit Pauli measurement. -/
noncomputable def pauliEffect (o : Fin 3 × Bool) : HermitianMat (Fin 2) ℂ :=
  ⟨(1 / 3 : ℂ) • PauliProjector o.1 o.2,
    (pauliProjector_isHermitian o.1 o.2).smul one_third_isSelfAdjoint⟩

/-- The matrix of a Pauli effect is a third of the outcome projector. -/
theorem pauliEffect_mat (o : Fin 3 × Bool) :
    (pauliEffect o).mat = (1 / 3 : ℂ) • PauliProjector o.1 o.2 := rfl

/-- Pauli outcome projectors have trace one. -/
theorem pauliProjector_trace (a : Fin 3) (b : Bool) : Matrix.trace (PauliProjector a b) = 1 := by
  rw [PauliProjector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_one, trace_pauliMatrix, mul_zero, add_zero]
  cases b <;> simp

/-- Each Pauli effect has trace `1/3`. -/
theorem pauliEffect_trace (o : Fin 3 × Bool) : (pauliEffect o).trace = 1 / 3 := by
  rw [HermitianMat.trace_eq_re_trace, pauliEffect_mat, Matrix.trace_smul, smul_eq_mul,
    pauliProjector_trace]
  norm_num

/-- Every Pauli effect has Born weight `1/6` on the maximally mixed state. -/
theorem pauliEffect_born_maximally_mixed (o : Fin 3 × Bool) :
    Matrix.trace ((pauliEffect o).mat * ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 1 / 6 := by
  rw [pauliEffect_mat, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_smul, smul_eq_mul, pauliProjector_trace]
  norm_num

/-- The six Pauli effects sum to the identity. -/
theorem pauliEffect_sum : (∑ o : Fin 3 × Bool, pauliEffect o) = (1 : HermitianMat (Fin 2) ℂ) := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  simp only [pauliEffect_mat, Fintype.sum_prod_type, sum_bool, Fin.sum_univ_three,
    HermitianMat.mat_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PauliProjector, pauliX, pauliY, pauliZ] <;>
    norm_num

/-- Pairing a Pauli effect with a Hermitian operator reads off its trace and its Pauli
coefficient along the outcome axis. -/
theorem pauliEffect_inner (o : Fin 3 × Bool) (M : HermitianMat (Fin 2) ℂ) :
    ⟪pauliEffect o, M⟫_ℝ =
      (M.trace + (if o.2 then (1 : ℝ) else -1) * ⟪pauliHermitian o.1, M⟫_ℝ) / 6 := by
  have hi : Complex.ofReal ⟪pauliHermitian o.1, M⟫_ℝ = Matrix.trace (pauliMatrix o.1 * M.mat) :=
    HermitianMat.inner_eq_trace_rc (pauliHermitian o.1) M
  have ht : Complex.ofReal M.trace = Matrix.trace M.mat := HermitianMat.trace_eq_trace M
  have h : Complex.ofReal ⟪pauliEffect o, M⟫_ℝ = Matrix.trace ((pauliEffect o).mat * M.mat) :=
    HermitianMat.inner_eq_trace_rc (pauliEffect o) M
  rw [pauliEffect_mat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, PauliProjector,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, ← ht, ← hi] at h
  refine Complex.ofReal_inj.mp ?_
  rw [h]
  rcases o with ⟨a, b⟩
  cases b <;> simp only [reduceIte] <;> push_cast <;> ring

/-- The Pauli effects are complete: an operator orthogonal to all of them vanishes. -/
theorem pauliEffect_complete (M : HermitianMat (Fin 2) ℂ)
    (hM : ∀ o : Fin 3 × Bool, ⟪pauliEffect o, M⟫_ℝ = 0) : M = 0 := by
  have ht : M.trace = 0 := by
    have h1 := hM (0, true)
    have h2 := hM (0, false)
    simp only [pauliEffect_inner] at h1 h2
    norm_num at h1 h2
    linarith
  have hp : ∀ a : Fin 3, ⟪pauliHermitian a, M⟫_ℝ = 0 := by
    intro a
    have h1 := hM (a, true)
    have h2 := hM (a, false)
    simp only [pauliEffect_inner] at h1 h2
    norm_num at h1 h2
    linarith
  rw [hermitian_two_pauli M, ht]
  simp [hp]

/-- The unweighted frame map of the Pauli effects on the identity. -/
theorem unweighted_frame_one :
    frame (fun _ : Fin 3 × Bool => (1 : ℝ)) pauliEffect 1 = (1 / 3 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
  show (∑ o, (⟪pauliEffect o, 1⟫_ℝ / 1) • pauliEffect o) = _
  simp only [div_one, HermitianMat.inner_one, pauliEffect_trace, ← Finset.smul_sum,
    pauliEffect_sum]

/-- Opposite outcomes of one axis differ by a third of the Pauli matrix. -/
theorem pauliEffect_difference (a : Fin 3) :
    pauliEffect (a, true) - pauliEffect (a, false) = (1 / 3 : ℝ) • pauliHermitian a := by
  apply HermitianMat.ext
  show ((1 / 3 : ℂ) • PauliProjector a true) - ((1 / 3 : ℂ) • PauliProjector a false) =
    ((1 / 3 : ℝ) • pauliHermitian a).mat
  rw [HermitianMat.mat_smul, pauliHermitian_mat]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [PauliProjector, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliY, pauliZ,
      smul_eq_mul, Complex.real_smul] <;>
    ring

/-- The unweighted frame map of the Pauli effects on a Pauli matrix. -/
theorem unweighted_frame_pauli (a : Fin 3) :
    frame (fun _ : Fin 3 × Bool => (1 : ℝ)) pauliEffect (pauliHermitian a) =
      (1 / 9 : ℝ) • pauliHermitian a := by
  show (∑ o, (⟪pauliEffect o, pauliHermitian a⟫_ℝ / 1) • pauliEffect o) = _
  simp only [div_one]
  have hi : ∀ o : Fin 3 × Bool, ⟪pauliEffect o, pauliHermitian a⟫_ℝ =
      (if o.2 then (1 : ℝ) else -1) * (if o.1 = a then 1 else 0) / 3 := by
    intro o
    rcases o with ⟨a', b⟩
    rw [pauliEffect_inner, pauliHermitian_trace, pauliHermitian_inner]
    cases b <;> by_cases h : a' = a <;> simp [h] <;> ring
  simp_rw [hi, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [sum_bool]
    have h1 : (if (true : Bool) then (1 : ℝ) else -1) * (if a = a then 1 else 0) / 3 = 1 / 3 := by
      norm_num
    have h2 : (if (false : Bool) then (1 : ℝ) else -1) * (if a = a then 1 else 0) / 3 = -(1 / 3) := by
      norm_num
    rw [h1, h2, neg_smul, neg_add_eq_sub, ← smul_sub, pauliEffect_difference, smul_smul]
    have hc : (1 / 3 : ℝ) * (1 / 3) = 1 / 9 := by norm_num
    rw [hc]
  · intro a' _ ha'
    simp [ha']
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The unweighted frame map of the Pauli effects is `X ↦ (X + tr(X) • 1) / 9`. -/
theorem unweighted_frame (M : HermitianMat (Fin 2) ℂ) :
    frame (fun _ : Fin 3 × Bool => (1 : ℝ)) pauliEffect M =
      (1 / 9 : ℝ) • (M + M.trace • (1 : HermitianMat (Fin 2) ℂ)) := by
  have hS : frame (fun _ : Fin 3 × Bool => (1 : ℝ)) pauliEffect
      (∑ a : Fin 3, ⟪pauliHermitian a, M⟫_ℝ • pauliHermitian a) =
      (1 / 9 : ℝ) • ∑ a : Fin 3, ⟪pauliHermitian a, M⟫_ℝ • pauliHermitian a := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, unweighted_frame_pauli, smul_smul, smul_smul, mul_comm]
  have hT : frame (fun _ : Fin 3 × Bool => (1 : ℝ)) pauliEffect
      (M.trace • (1 : HermitianMat (Fin 2) ℂ)) =
      (1 / 3 : ℝ) • (M.trace • (1 : HermitianMat (Fin 2) ℂ)) := by
    rw [map_smul, unweighted_frame_one, smul_smul, smul_smul, mul_comm]
  conv_lhs => rw [hermitian_two_pauli M]
  rw [map_smul, map_add, hT, hS]
  rw [show (1 / 9 : ℝ) • (M + M.trace • (1 : HermitianMat (Fin 2) ℂ)) =
    (1 / 9 : ℝ) • ((1 / 2 : ℝ) • (M.trace • (1 : HermitianMat (Fin 2) ℂ) +
      ∑ a : Fin 3, ⟪pauliHermitian a, M⟫_ℝ • pauliHermitian a) +
      M.trace • (1 : HermitianMat (Fin 2) ℂ)) from by rw [← hermitian_two_pauli M]]
  module

/-- A constant weight rescales the frame map. -/
theorem frame_const (w : ℝ) (M : HermitianMat (Fin 2) ℂ) :
    frame (fun _ : Fin 3 × Bool => w) pauliEffect M =
      w⁻¹ • frame (fun _ : Fin 3 × Bool => (1 : ℝ)) pauliEffect M := by
  show (∑ o, (⟪pauliEffect o, M⟫_ℝ / w) • pauliEffect o) =
    w⁻¹ • ∑ o, (⟪pauliEffect o, M⟫_ℝ / 1) • pauliEffect o
  simp_rw [div_one]
  simp_rw [div_eq_inv_mul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [smul_smul, mul_comm]

/-- The weighted frame map of the Pauli effects is injective for positive weights. -/
theorem frame_injective_pauli (w : ℝ) (hw : 0 < w) (M N : HermitianMat (Fin 2) ℂ)
    (h : frame (fun _ : Fin 3 × Bool => w) pauliEffect M =
      frame (fun _ : Fin 3 × Bool => w) pauliEffect N) : M = N := by
  have hsub : frame (fun _ : Fin 3 × Bool => w) pauliEffect (M - N) = 0 := by
    rw [map_sub, h, sub_self]
  have hform := frame_form (fun _ : Fin 3 × Bool => w) pauliEffect (M - N)
  rw [hsub, inner_zero_left] at hform
  have hz : ∀ o : Fin 3 × Bool, ⟪pauliEffect o, M - N⟫_ℝ = 0 := by
    intro o
    have ht := (Finset.sum_eq_zero_iff_of_nonneg
      (fun o _ => div_nonneg (sq_nonneg _) hw.le)).mp hform.symm o (Finset.mem_univ o)
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ht).resolve_right hw.ne')
  exact sub_eq_zero.mp (pauliEffect_complete _ hz)

/-- The printed canonical dual of Eq. (7): the preimage of each effect under the frame map
weighted by the effect traces `1/3`. -/
noncomputable def printedCanonical (o : Fin 3 × Bool) : HermitianMat (Fin 2) ℂ :=
  (3 : ℝ) • pauliEffect o - (1 / 3 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)

/-- The trace of the printed canonical operator. -/
theorem printedCanonical_trace (o : Fin 3 × Bool) : (printedCanonical o).trace = 1 / 3 := by
  rw [printedCanonical, HermitianMat.trace_sub, HermitianMat.trace_smul,
    HermitianMat.trace_smul, pauliEffect_trace, HermitianMat.trace_one]
  norm_num

/-- The printed canonical operator is the preimage of the effect under the frame map with
weights `1 / Tr[Π_m] = 3`. -/
theorem printedCanonical_preimage (o : Fin 3 × Bool) :
    frame (fun _ : Fin 3 × Bool => (1 / 3 : ℝ)) pauliEffect (printedCanonical o) = pauliEffect o := by
  rw [frame_const, unweighted_frame, printedCanonical_trace, printedCanonical, sub_add_cancel]
  have hc : (((1 / 3 : ℝ))⁻¹ * (1 / 9)) * 3 = 1 := by norm_num
  rw [smul_smul, smul_smul, hc, one_smul]

/-- The printed optimal dual of Eq. (9) on the maximally mixed state, whose Born weight of
every effect is `1/6`. -/
noncomputable def printedOptimal (o : Fin 3 × Bool) : HermitianMat (Fin 2) ℂ :=
  (3 / 2 : ℝ) • pauliEffect o - (1 / 6 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)

/-- The trace of the printed optimal operator. -/
theorem printedOptimal_trace (o : Fin 3 × Bool) : (printedOptimal o).trace = 1 / 6 := by
  rw [printedOptimal, HermitianMat.trace_sub, HermitianMat.trace_smul,
    HermitianMat.trace_smul, pauliEffect_trace, HermitianMat.trace_one]
  norm_num

/-- The printed optimal operator is the preimage of the effect under the frame map with
weights `1 / Tr[Π_m ρ] = 6` for the maximally mixed state. -/
theorem printedOptimal_preimage (o : Fin 3 × Bool) :
    frame (fun _ : Fin 3 × Bool => (1 / 6 : ℝ)) pauliEffect (printedOptimal o) = pauliEffect o := by
  rw [frame_const, unweighted_frame, printedOptimal_trace, printedOptimal, sub_add_cancel]
  have hc : (((1 / 6 : ℝ))⁻¹ * (1 / 9)) * (3 / 2) = 1 := by norm_num
  rw [smul_smul, smul_smul, hc, one_smul]

/-- The Pauli-Z observable. -/
noncomputable def zObservable : HermitianMat (Fin 2) ℂ := pauliHermitian 2

/-- Pairing a Pauli effect with `σ_z` reads off its `Z` component. -/
theorem pauliEffect_inner_z (o : Fin 3 × Bool) :
    ⟪pauliEffect o, zObservable⟫_ℝ =
      (if o.2 then (1 : ℝ) else -1) * (if o.1 = 2 then 1 else 0) / 3 := by
  show ⟪pauliEffect o, pauliHermitian 2⟫_ℝ = _
  rw [pauliEffect_inner, pauliHermitian_trace, pauliHermitian_inner]
  rcases o with ⟨a, b⟩
  cases b <;> by_cases h : a = 2 <;> simp [h] <;> ring

/-- Duals `c₁ • Π_o - c₂ • 1` reconstruct `σ_z` scaled by `c₁/9`; the identity shift drops
out of the reconstruction. -/
theorem reconstruction_z (c₁ c₂ : ℝ) :
    (∑ o : Fin 3 × Bool, ⟪((c₁ : ℝ) • pauliEffect o - (c₂ : ℝ) • (1 : HermitianMat (Fin 2) ℂ)), zObservable⟫_ℝ •
        pauliEffect o) = (c₁ / 9) • zObservable := by
  have hi : ∀ o : Fin 3 × Bool,
      ⟪((c₁ : ℝ) • pauliEffect o - (c₂ : ℝ) • (1 : HermitianMat (Fin 2) ℂ)), zObservable⟫_ℝ =
        c₁ * ((if o.2 then (1 : ℝ) else -1) * (if o.1 = 2 then 1 else 0) / 3) := by
    intro o
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, pauliEffect_inner_z,
      HermitianMat.one_inner, show zObservable.trace = 0 from pauliHermitian_trace 2]
    ring
  simp_rw [hi, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single 2]
  · rw [sum_bool]
    have h1 : c₁ * ((if (true : Bool) then (1 : ℝ) else -1) * (if (2 : Fin 3) = 2 then 1 else 0) / 3) =
        c₁ * (1 / 3) := by norm_num
    have h2 : c₁ * ((if (false : Bool) then (1 : ℝ) else -1) * (if (2 : Fin 3) = 2 then 1 else 0) / 3) =
        -(c₁ * (1 / 3)) := by norm_num
    rw [h1, h2, neg_smul, neg_add_eq_sub, ← smul_sub, pauliEffect_difference, smul_smul]
    have hc : (c₁ * (1 / 3 : ℝ)) * (1 / 3) = c₁ / 9 := by ring
    rw [hc]
    rfl
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ 2) h

/-- Erratum e002, Eq. (7): every family `D` satisfying the printed canonical formula
`F_can D_o = Π_o` reconstructs `σ_z` as `σ_z / 3`, so it is not a dual. -/
theorem printedCanonical_fails (D : Fin 3 × Bool → HermitianMat (Fin 2) ℂ)
    (hD : ∀ o : Fin 3 × Bool,
      frame (fun _ : Fin 3 × Bool => (1 / 3 : ℝ)) pauliEffect (D o) = pauliEffect o) :
    (∑ o : Fin 3 × Bool, ⟪D o, zObservable⟫_ℝ • pauliEffect o) = (1 / 3 : ℝ) • zObservable := by
  have hD' : ∀ o : Fin 3 × Bool, D o = printedCanonical o := fun o =>
    frame_injective_pauli (1 / 3) (by norm_num) _ _ ((hD o).trans (printedCanonical_preimage o).symm)
  simp_rw [hD']
  change (∑ o : Fin 3 × Bool, ⟪((3 : ℝ) • pauliEffect o - ((1 / 3 : ℝ) • (1 : HermitianMat (Fin 2) ℂ))), zObservable⟫_ℝ •
      pauliEffect o) = _
  rw [reconstruction_z 3 (1 / 3)]
  have hc : (3 / 9 : ℝ) = 1 / 3 := by norm_num
  rw [hc]

/-- Erratum e002, Eq. (9): on the maximally mixed state every family satisfying the printed
optimal formula `F_opt D_o = Π_o` reconstructs `σ_z` as `σ_z / 6`. -/
theorem printedOptimal_fails (D : Fin 3 × Bool → HermitianMat (Fin 2) ℂ)
    (hD : ∀ o : Fin 3 × Bool,
      frame (fun _ : Fin 3 × Bool => (1 / 6 : ℝ)) pauliEffect (D o) = pauliEffect o) :
    (∑ o : Fin 3 × Bool, ⟪D o, zObservable⟫_ℝ • pauliEffect o) = (1 / 6 : ℝ) • zObservable := by
  have hD' : ∀ o : Fin 3 × Bool, D o = printedOptimal o := fun o =>
    frame_injective_pauli (1 / 6) (by norm_num) _ _ ((hD o).trans (printedOptimal_preimage o).symm)
  simp_rw [hD']
  change (∑ o : Fin 3 × Bool, ⟪(((3 / 2 : ℝ)) • pauliEffect o - ((1 / 6 : ℝ) • (1 : HermitianMat (Fin 2) ℂ))), zObservable⟫_ℝ •
      pauliEffect o) = _
  rw [reconstruction_z (3 / 2) (1 / 6)]
  have hc : ((3 / 2 : ℝ) / 9) = 1 / 6 := by norm_num
  rw [hc]

/-- Dividing by the weight repairs both formulas: `F⁻¹(Π_o) / w` is `9Π_o - I` for the trace
weights and for the maximally mixed Born weights alike. -/
theorem corrected_canonical_div (o : Fin 3 × Bool) :
    (3 : ℝ) • printedCanonical o = (9 : ℝ) • pauliEffect o - (1 : HermitianMat (Fin 2) ℂ) := by
  rw [printedCanonical, smul_sub, smul_smul, smul_smul, show (3 : ℝ) * 3 = 9 from by norm_num,
    show (3 : ℝ) * (1 / 3) = 1 from by norm_num, one_smul]

/-- Dividing the printed optimal operator by its weight `6` gives the same corrected dual. -/
theorem corrected_optimal_div (o : Fin 3 × Bool) :
    (6 : ℝ) • printedOptimal o = (9 : ℝ) • pauliEffect o - (1 : HermitianMat (Fin 2) ℂ) := by
  rw [printedOptimal, smul_sub, smul_smul, smul_smul, show (6 : ℝ) * (3 / 2) = 9 from by norm_num,
    show (6 : ℝ) * (1 / 6) = 1 from by norm_num, one_smul]

/-- The corrected dual is the classical shadow `3P - I`. -/
theorem corrected_eq_shadow (o : Fin 3 × Bool) :
    (9 : ℝ) • pauliEffect o - (1 : HermitianMat (Fin 2) ℂ) =
      ⟨PauliShadow o.2 o.1, pauliShadow_isHermitian o.1 o.2⟩ := by
  apply HermitianMat.ext
  show ((9 : ℝ) • ((1 / 3 : ℂ) • PauliProjector o.1 o.2)) - (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    PauliShadow o.2 o.1
  rw [real_smul_matrix, smul_smul]
  have h9 : ((9 : ℝ) : ℂ) * ((1 / 3 : ℂ)) = ((3 : ℕ) : ℂ) := by norm_num
  rw [h9, PauliShadow, Nat.cast_smul_eq_nsmul]

/-- The corrected dual reconstructs `σ_z` exactly. -/
theorem corrected_reconstructs :
    (∑ o : Fin 3 × Bool, ⟪((9 : ℝ) • pauliEffect o - (1 : HermitianMat (Fin 2) ℂ)), zObservable⟫_ℝ •
        pauliEffect o) = zObservable := by
  have h1 : (1 : HermitianMat (Fin 2) ℂ) = (1 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) :=
    (one_smul _ _).symm
  rw [h1, reconstruction_z 9 1, show (9 / 9 : ℝ) = 1 from by norm_num, one_smul]

end Qatlib.Papers.LocalDualKor26.MainResults.NormalizationWitness
