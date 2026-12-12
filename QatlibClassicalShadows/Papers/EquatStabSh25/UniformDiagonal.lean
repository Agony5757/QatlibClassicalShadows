module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
public import QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Single-copy equatorial estimation for constant-diagonal observables

In [EquatStabSh25], Eq. (12) and the §IV graph-state discussion around Fig. 3,
the computational-basis acquisition contributes only the diagonal entry
`⟨p' | O | p'⟩`. Whenever `O` has a known constant computational diagonal (such
as a graph or cluster state projector with diagonal `2⁻ⁿ`), the second copy is
redundant and a single equatorial acquisition per trial preserves unbiasedness
and the variance certificate while halving the physical copy count.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix

namespace QatlibClassicalShadows.Papers.EquatStabSh25.UniformDiagonal

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem drop_second (p : FinDist X) (q : FinDist Y) (f : X → ℝ) :
    (p.independentPair q).expect (fun x => f x.1) = p.expect f := by
  simp only [FinDist.expect, FinDist.independentPair, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul, ← Finset.mul_sum, q.sum_one, mul_one]

private theorem drop_variance (p : FinDist X) (q : FinDist Y) (f : X → ℝ) :
    (p.independentPair q).variance (fun x => f x.1) = p.variance f := by
  classical
  rw [FinDist.variance_eq_expect_sq_sub, FinDist.variance_eq_expect_sq_sub,
    drop_second p q f, drop_second p q (fun x => f x ^ 2)]

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Single-copy complex score replacing the computational readout by a known constant diagonal. -/
def oneScore (A : Matrix (I → Bool) (I → Bool) ℂ) (d : ℝ) (s : ComplexSeed I) : ℝ :=
  phaseScore A s + d - A.trace.re

/-- Eq. (12) reduces pointwise to `oneScore` whenever the observable has constant real diagonal. -/
theorem one_score_eq (A : Matrix (I → Bool) (I → Bool) ℂ) {d : ℝ}
    (hd : ∀ i, (A i i).re = d) :
    complexScore A = fun x => oneScore A d x.1 := by
  funext x
  simp only [complexScore, pairedScore, oneScore, hd]

/-- Omitting the computational copy preserves unbiasedness and the complex variance certificate. -/
theorem one_score_moments (ρ A : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (hA : A.IsHermitian) {d : ℝ} (hd : ∀ i, (A i i).re = d) :
    (complexLabelLaw ρ hρ ht).expect (oneScore A d) = (ρ * A).trace.re ∧
      (complexLabelLaw ρ hρ ht).variance (oneScore A d) ≤
        19 * (complexCenter A * complexCenter A).trace.re := by
  have hm := complex_score_mean ρ A hρ ht hA
  have hv := complex_variance_le ρ A hρ ht hA
  rw [complexPair, one_score_eq _ hd, drop_second] at hm
  rw [complexPair, one_score_eq _ hd, drop_variance] at hv
  exact ⟨hm, hv⟩

/-- Simultaneous median-of-means confidence using one complex equatorial copy per record for a
finite family of Hermitian observables with known constant diagonals. -/
theorem one_copy_confidence {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℂ) (ha : ∀ z, (obs z).IsHermitian)
    (d : Z → ℝ) (hd : ∀ z i, (obs z i i).re = d z)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (he : ∀ z, (complexCenter (obs z) * complexCenter (obs z)).trace.re ≤ energy) :
    let m := medianBlockSize (19 * energy) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    medianFailure (complexLabelLaw ρ hρ ht) (fun z => oneScore (obs z) (d z))
      (fun z => (ρ * obs z).trace.re) r m ε ≤ δ :=
  shared_shot_median_confidence _ (fun z => oneScore (obs z) (d z)) (fun z => (ρ * obs z).trace.re)
    hε hδ (fun z => (one_score_moments ρ (obs z) hρ ht (ha z) (hd z)).1)
    (fun z => (one_score_moments ρ (obs z) hρ ht (ha z) (hd z)).2.trans
      (mul_le_mul_of_nonneg_left (he z) (by norm_num)))

/-- Single-copy real score replacing the computational readout by a known constant diagonal. -/
def oneRealScore (A : Matrix (I → Bool) (I → Bool) ℝ) (d : ℝ)
    (s : PhaseTerm I → Bool) : ℝ :=
  quad A (phaseBits s) / 2 + d - A.trace / 2

/-- RESPOVM needs no second copy for a real symmetric observable of known constant diagonal. -/
theorem one_real_moments (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Matrix (I → Bool) (I → Bool) ℝ)
    (hA : ∀ i j, A j i = A i j) {d : ℝ} (hd : ∀ i, A i i = d) :
    (physicalReadoutLaw ρ hρ ht).expect (oneRealScore A d) = (ρ * complexify A).trace.re ∧
      (physicalReadoutLaw ρ hρ ht).variance (oneRealScore A d) ≤
        10 * (centered A * centered A).trace := by
  have h : matrixScore A = fun x => oneRealScore A d x.1 := by
    funext x
    simp only [matrixScore, pairedScore, oneRealScore, hd]
  have hm := matrix_score_mean _ A (real_part_psd ρ hρ) (real_part_trace ρ ht) hA
  have hv := matrix_variance_le _ A (real_part_psd ρ hρ) (real_part_trace ρ ht) hA
  rw [h, drop_second] at hm
  rw [h, drop_variance] at hv
  rw [physical_readout_eq, real_trace_pairing]
  exact ⟨hm, hv⟩

/-- Simultaneous median-of-means confidence using one real equatorial copy per record for a
finite family of real symmetric observables with known constant diagonals. -/
theorem one_real_confidence {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℝ) (ha : ∀ z i j, obs z j i = obs z i j)
    (d : Z → ℝ) (hd : ∀ z i, obs z i i = d z)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (he : ∀ z, (centered (obs z) * centered (obs z)).trace ≤ energy) :
    let m := medianBlockSize (10 * energy) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    medianFailure (physicalReadoutLaw ρ hρ ht) (fun z => oneRealScore (obs z) (d z))
      (fun z => (ρ * complexify (obs z)).trace.re) r m ε ≤ δ :=
  shared_shot_median_confidence _ (fun z => oneRealScore (obs z) (d z))
    (fun z => (ρ * complexify (obs z)).trace.re) hε hδ
    (fun z => (one_real_moments ρ hρ ht (obs z) (ha z) (hd z)).1)
    (fun z => (one_real_moments ρ hρ ht (obs z) (ha z) (hd z)).2.trans
      (mul_le_mul_of_nonneg_left (he z) (by norm_num)))

/-- Single-copy records halve the physical copy count relative to paired acquisitions. -/
theorem one_copy_budget (M : ℕ) (v ε δ : ℝ) :
    2 * Fintype.card (Fin (2 * medianHalfWidth M δ + 1) × Fin (medianBlockSize v ε)) =
      pairedCopyBudget M v ε δ := by
  rw [pairedCopyBudget, median_shot_budget_eq_card]

/-- Rounded logarithmic copy bound for single-copy equatorial estimation. -/
theorem one_copy_budget_le {M : ℕ} (hM : 0 < M) {v ε δ : ℝ} (hv : 0 ≤ v)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    (medianShotBudget M v ε δ : ℝ) ≤
      6 * Real.logb 4 (2 * (M : ℝ) / δ) * (1 + 16 * v / ε ^ 2) := by
  have h := paired_budget_le (ε := ε) hM hv hδ hd
  simp only [pairedCopyBudget, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- Inverse-square logarithmic copy rate for single-copy equatorial estimation. -/
theorem one_copy_budget_rate {M : ℕ} (hM : 0 < M) {v ε δ : ℝ} (hε : 0 < ε)
    (hv : ε ^ 2 ≤ v) (hδ : 0 < δ) (hd : δ ≤ 1) :
    (medianShotBudget M v ε δ : ℝ) ≤
      102 * (v / ε ^ 2) * Real.logb 4 (2 * (M : ℝ) / δ) := by
  have h := paired_budget_rate hM hε hv hδ hd
  simp only [pairedCopyBudget, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- Any pure state with uniform computational-basis magnitudes (in particular any graph or
cluster state) has a Hermitian rank-one projector of trace one and constant diagonal `2⁻ⁿ`. -/
theorem uniform_amplitude_diagonal (ψ : (I → Bool) → ℂ)
    (hmag : ∀ w, ‖ψ w‖ ^ 2 = (Fintype.card (I → Bool) : ℝ)⁻¹) :
    let O := vecMulVec ψ (star ψ)
    O.IsHermitian ∧ O.trace = 1 ∧ ∀ w, (O w w).re = (Fintype.card (I → Bool) : ℝ)⁻¹ := by
  have hcard : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdiag (w : I → Bool) :
      vecMulVec ψ (star ψ) w w = (((Fintype.card (I → Bool) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, hmag w]
  refine ⟨?_, ?_, fun w => by rw [hdiag w, Complex.ofReal_re]⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  · simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hcard,
      Complex.ofReal_one]

/-- Any real pure state with uniform computational-basis magnitudes (such as a CZ graph state)
gives a symmetric real projector of trace one and constant diagonal `2⁻ⁿ`. -/
theorem real_uniform_amplitude_diagonal (ψ : (I → Bool) → ℝ)
    (hmag : ∀ w, ψ w ^ 2 = (Fintype.card (I → Bool) : ℝ)⁻¹) :
    let O := vecMulVec ψ ψ
    (∀ i j, O j i = O i j) ∧ O.trace = 1 ∧ ∀ w, O w w = (Fintype.card (I → Bool) : ℝ)⁻¹ := by
  have hcard : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdiag (w : I → Bool) : vecMulVec ψ ψ w w = (Fintype.card (I → Bool) : ℝ)⁻¹ := by
    rw [vecMulVec_apply, ← sq, hmag w]
  refine ⟨fun i j => by simp [vecMulVec_apply, mul_comm], ?_, hdiag⟩
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_inv_cancel₀ hcard]

end QatlibClassicalShadows.Papers.EquatStabSh25.UniformDiagonal
