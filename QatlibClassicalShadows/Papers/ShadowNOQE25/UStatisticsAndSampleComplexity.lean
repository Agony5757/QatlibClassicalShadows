/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibClassicalShadows.Papers.ShadowNOQE25.NOQEShadowsAndAuxiliary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Order Pure-State U-Statistic Classical Shadows, Bilinear Variance, and Protocol Separations

Formalizes Sections IV.C (Eqs. (25)–(31), Fig. 4), V (Tables I–II, Fig. 6), and Appendix D.3–D.5
(Eqs. (D9)–(D57)) of [Ren et al., *An Error Mitigated Non-Orthogonal Quantum Eigensolver via Shadow
Tomography*, arXiv:2504.16008v2](https://arxiv.org/pdf/2504.16008v2):

1. **Hilbert–Schmidt Contraction Engine from Lemma 1**:
   - Exact one-step weighted-3-design sandwich contraction
     `𝔼[‖L ρ̂ R‖_HS²] ≤ 3 ‖L‖_HS² ‖R‖_HS²` (`clifford_sandwich_hs_bound`, derived from
     `clifford_shadow_sandwich_exact`) and trace contraction
     `𝔼[|Tr(A ρ̂)|²] ≤ 4 ‖A‖_HS²` (`clifford_trace_sq_bound`, derived from
     `clifford_shadow_second_moment_lemma1`).
   - Universal recursive list-contraction bound (`factor_list_trace_sq_bound`) controlling EVERY
     overlap pattern of length-`L` mixed shadow/pure-projector products uniformly.
2. **Finite-Sample Tape `FinDist` Unbiasedness, Variance, and Median-of-Means Sample Complexity (`c003`)**:
   - **Order `m = 2` linear U-statistic** (Eqs. (25)–(26), (D25)): exact unbiasedness on pure states,
     non-asymptotic variance `O(M_op² / n + D B / n²)`, and simultaneous `K`-observable
     median-of-means bound with block size `O(M_op² / ε² + √(D B) / ε)` and `O(log(K / δ))` blocks.
   - **Order `m = 3` linear U-statistic** (Eqs. (27)–(28), App. D.4 Eq. (D49)): exact unbiasedness,
     non-asymptotic variance `O(M_op² / n + D² B / n³)` (absorbing `D / n²`), and simultaneous
     `K`-observable median-of-means bound with block size `O(M_op² / ε² + D^{2/3} B^{1/3} / ε^{2/3})`.
   - **Order `m = 1` bilinear U-statistic** (Eq. (29), App. D.3 Eqs. (D20)–(D21)): exact unbiasedness,
     non-asymptotic variance `8 M_op² / n + 12 D B / n²`, and simultaneous `K`-observable
     median-of-means bound with block size `O(M_op² / ε² + √(D B) / ε)`.
   - **Order `m = 3` bilinear U-statistic** (Eqs. (30)–(31), App. D.5 Eqs. (D55)–(D56)): exact
     unbiasedness, non-asymptotic variance `O(M_op² / n + D⁵ B / n⁶)` (absorbing all intermediate
     orders `1 ≤ k ≤ 5`), simultaneous `K`-observable median-of-means bound with block size
     `O(M_op² / ε² + D^{5/6} B^{1/6} / ε^{1/3})`, and worst-case `B ≤ D` simplification
     `O(1 / ε² + D / ε^{1/3})` (Eq. (31)).
3. **Precision Thresholds, Crossovers, and Asymptotic Protocol Separations (`c003`, `c004`)**:
   - Figure 4 precision regimes (`1/√(BD)`, `1/(B^{1/4} D^{1/2})`, `√(B/D)`).
   - Section V Table I & Fig. 6 Shadow-NOQE vs Original-NOQE crossover `ε ≤ (M P / D)^{3/5}` and
     `Filter.Tendsto` separations in `M → ∞`, `ε → 0⁺`, and `D → ∞`.
   - Section V Table II dominance of Shadow-NOQE and Original-NOQE over independent QST (`D³/ε²`)
     and joint QST (`D²/ε²`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.ShadowNOQE25.NOQEShadowsAndAuxiliary

namespace QatlibClassicalShadows.Papers.ShadowNOQE25.UStatisticsAndSampleComplexity

/-! ## Section 1: Hilbert–Schmidt Norm, Operator Bounds & Weighted-3-Design Contractions -/

/-- Squared Euclidean norm `‖v‖² = ∑_x |v_x|²` on `ℂ^D`. -/
def ketNormSq {D : ℕ} (v : Fin D → ℂ) : ℝ :=
  ∑ x : Fin D, Complex.normSq (v x)

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖A‖_HS² = ∑_{r,c} |A_{r,c}|²` on `ℂ^{D×D}`. -/
def hsNormSq {D : ℕ} (A : Operator D) : ℝ :=
  ∑ r : Fin D, ∑ c : Fin D, Complex.normSq (A r c)

/-- Spectral / operator-norm-squared bound `‖A‖_op² ≤ M2` witnessed directly on ket vectors
(both `A` and `A†`, which agree for Hermitian `A` and for all finite-dimensional matrices). -/
def OpNormSqBound {D : ℕ} (A : Operator D) (M2 : ℝ) : Prop :=
  (∀ v : Fin D → ℂ, ketNormSq (A *ᵥ v) ≤ M2 * ketNormSq v) ∧
  (∀ v : Fin D → ℂ, ketNormSq (Aᴴ *ᵥ v) ≤ M2 * ketNormSq v)

theorem ketNormSq_nonneg {D : ℕ} (v : Fin D → ℂ) : 0 ≤ ketNormSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem hsNormSq_nonneg {D : ℕ} (A : Operator D) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem ketNormSq_eq_ketInner {D : ℕ} (v : Fin D → ℂ) :
    (ketNormSq v : ℂ) = ketInner v v := by
  simp only [ketNormSq, ketInner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

theorem ketNormSq_unit {D : ℕ} {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) : ketNormSq ψ = 1 := by
  have hc : (ketNormSq ψ : ℂ) = 1 := by rw [ketNormSq_eq_ketInner, hψ]
  exact_mod_cast hc

theorem pureProj_isDensityOperator {D : ℕ} {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    IsDensityOperator (pureProj ψ) := by
  refine ⟨?_, by rw [pureProj_trace, hψ]⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨pureProj_isHermitian ψ, fun w => ?_⟩
  have hval : star w ⬝ᵥ (pureProj ψ *ᵥ w) =
      ketInner w ψ * star (ketInner w ψ) := by
    simp only [dotProduct, Matrix.mulVec, pureProj, ketBra, Matrix.of_apply, ketInner,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hval, Complex.star_def, Complex.mul_conj, Complex.zero_le_real]
  exact Complex.normSq_nonneg _

theorem hsNormSq_conjTranspose {D : ℕ} (A : Operator D) : hsNormSq Aᴴ = hsNormSq A := by
  simp only [hsNormSq, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  exact Finset.sum_comm

theorem hsNormSq_eq_trace_conjTranspose_mul {D : ℕ} (A : Operator D) :
    (Aᴴ * A).trace = (hsNormSq A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hsNormSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

theorem hsNormSq_eq_trace_mul_conjTranspose {D : ℕ} (A : Operator D) :
    (A * Aᴴ).trace = (hsNormSq A : ℂ) := by
  rw [Matrix.trace_mul_comm, hsNormSq_eq_trace_conjTranspose_mul]

theorem hsNormSq_one {D : ℕ} : hsNormSq (1 : Operator D) = (D : ℝ) := by
  have hc : (hsNormSq (1 : Operator D) : ℂ) = (D : ℂ) := by
    rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.trace_one, Fintype.card_fin]
  exact_mod_cast hc

theorem hsNormSq_pureProj {D : ℕ} {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    hsNormSq (pureProj ψ) = 1 := by
  have hc : (hsNormSq (pureProj ψ) : ℂ) = 1 := by
    rw [← hsNormSq_eq_trace_conjTranspose_mul, (pureProj_isHermitian ψ).eq,
      pureProj_mul_self hψ, pureProj_trace, hψ]
  exact_mod_cast hc

/-- Complex Cauchy–Schwarz on `Fin D`: `|⟨u | v⟩|² ≤ ‖u‖² ‖v‖²`. -/
theorem normSq_ketInner_le {D : ℕ} (u v : Fin D → ℂ) :
    Complex.normSq (ketInner u v) ≤ ketNormSq u * ketNormSq v := by
  have hnn : 0 ≤ ∑ x : Fin D, ∑ y : Fin D,
      Complex.normSq (u x * v y - u y * v x) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hlag : (∑ x : Fin D, ∑ y : Fin D,
      Complex.normSq (u x * v y - u y * v x)) =
      2 * (ketNormSq u * ketNormSq v - Complex.normSq (ketInner u v)) := by
    have hpt : ∀ x y : Fin D,
        (Complex.normSq (u x * v y - u y * v x) : ℂ) =
        (Complex.normSq (u x) : ℂ) * (Complex.normSq (v y) : ℂ) +
        (Complex.normSq (u y) : ℂ) * (Complex.normSq (v x) : ℂ) -
        (star (u x) * v x) * (u y * star (v y)) -
        (u x * star (v x)) * (star (u y) * v y) := by
      intro x y
      rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj,
        ← Complex.mul_conj, ← Complex.mul_conj]
      simp only [map_sub, map_mul, Complex.star_def]
      ring
    have hC : ((∑ x : Fin D, ∑ y : Fin D,
        Complex.normSq (u x * v y - u y * v x) : ℝ) : ℂ) =
        ((2 * (ketNormSq u * ketNormSq v - Complex.normSq (ketInner u v)) : ℝ) : ℂ) := by
      push_cast
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ x : Fin D, ∑ y : Fin D,
          (Complex.normSq (u x) : ℂ) * (Complex.normSq (v y) : ℂ)) =
          (ketNormSq u : ℂ) * (ketNormSq v : ℂ) := by
        simp only [ketNormSq, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      have h2 : (∑ x : Fin D, ∑ y : Fin D,
          (Complex.normSq (u y) : ℂ) * (Complex.normSq (v x) : ℂ)) =
          (ketNormSq u : ℂ) * (ketNormSq v : ℂ) := by
        rw [Finset.sum_comm]; exact h1
      have h3 : (∑ x : Fin D, ∑ y : Fin D, (star (u x) * v x) * (u y * star (v y))) =
          (Complex.normSq (ketInner u v) : ℂ) := by
        rw [← Complex.mul_conj, ← Complex.star_def, ketInner_conj_symm]
        simp only [ketInner, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have h4 : (∑ x : Fin D, ∑ y : Fin D, (u x * star (v x)) * (star (u y) * v y)) =
          (Complex.normSq (ketInner u v) : ℂ) := by
        rw [Finset.sum_comm]
        trans (∑ x : Fin D, ∑ y : Fin D, (star (u x) * v x) * (u y * star (v y)))
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        · exact h3
      rw [h1, h2, h3, h4]; ring
    exact_mod_cast hC
  linarith

/-- Matrix–vector Hilbert–Schmidt bound: `‖A v‖² ≤ ‖A‖_HS² ‖v‖²`. -/
theorem ketNormSq_mulVec_le_hsNormSq {D : ℕ} (A : Operator D) (v : Fin D → ℂ) :
    ketNormSq (A *ᵥ v) ≤ hsNormSq A * ketNormSq v := by
  simp only [ketNormSq, hsNormSq]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  have hrow : (A *ᵥ v) r = ketInner (fun c => star (A r c)) v := by
    simp [Matrix.mulVec, dotProduct, ketInner]
  rw [hrow]
  have hcs := normSq_ketInner_le (fun c => star (A r c)) v
  have hnr : ketNormSq (fun c => star (A r c)) = ∑ c : Fin D, Complex.normSq (A r c) := by
    simp [ketNormSq, Complex.normSq_conj]
  rw [hnr] at hcs
  exact hcs

/-- Every operator-norm-squared bound `M2` controls the Frobenius norm: `‖A‖_HS² ≤ D · M2`. -/
theorem hsNormSq_le_dim_mul_opSq {D : ℕ} {A : Operator D} {M2 : ℝ} (hM : OpNormSqBound A M2) :
    hsNormSq A ≤ (D : ℝ) * M2 := by
  have hcol : ∀ c : Fin D, (∑ r : Fin D, Complex.normSq (A r c)) ≤ M2 := by
    intro c
    let ec : Fin D → ℂ := fun j => if j = c then 1 else 0
    have hec : ketNormSq ec = 1 := by
      simp only [ketNormSq, ec]
      rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmul : A *ᵥ ec = fun r => A r c := by
      ext r
      simp only [Matrix.mulVec, dotProduct, ec]
      rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hb := hM.1 ec
    rw [hmul, hec, mul_one] at hb
    exact hb
  rw [hsNormSq, Finset.sum_comm]
  calc
    ∑ c : Fin D, ∑ r : Fin D, Complex.normSq (A r c)
        ≤ ∑ _c : Fin D, M2 := Finset.sum_le_sum fun c _ => hcol c
    _ = (D : ℝ) * M2 := by simp

theorem hsNormSq_mul_pureProj {D : ℕ} (A : Operator D) {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    hsNormSq (A * pureProj ψ) = ketNormSq (A *ᵥ ψ) := by
  have hC : (hsNormSq (A * pureProj ψ) : ℂ) = (ketNormSq (A *ᵥ ψ) : ℂ) := by
    rw [← hsNormSq_eq_trace_conjTranspose_mul, ketNormSq_eq_ketInner,
      Matrix.conjTranspose_mul, (pureProj_isHermitian ψ).eq]
    calc
      (pureProj ψ * Aᴴ * (A * pureProj ψ)).trace
          = (pureProj ψ * pureProj ψ * (Aᴴ * A)).trace := by
            rw [← Matrix.mul_assoc (pureProj ψ * Aᴴ), Matrix.trace_mul_comm]
            congr 1; simp [Matrix.mul_assoc]
      _ = (pureProj ψ * (Aᴴ * A)).trace := by rw [pureProj_mul_self hψ]
      _ = braKetOp ψ (Aᴴ * A) ψ := trace_pureProj_mul_op ψ (Aᴴ * A)
      _ = ketInner (A *ᵥ ψ) (A *ᵥ ψ) := by
            simp only [braKetOp, ketInner, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            trans (∑ z : Fin D, ∑ x : Fin D, ∑ y : Fin D,
                star (A z x) * star (ψ x) * (A z y * ψ y))
            · trans (∑ y : Fin D, ∑ x : Fin D, ∑ z : Fin D,
                  star (A z x) * star (ψ x) * (A z y * ψ y))
              · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
                  Finset.sum_congr rfl fun z _ => by ring
              · rw [Finset.sum_comm]
                trans (∑ x : Fin D, ∑ z : Fin D, ∑ y : Fin D,
                    star (A z x) * star (ψ x) * (A z y * ψ y))
                · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
                · rw [Finset.sum_comm]
            · refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
  exact_mod_cast hC

theorem hsNormSq_pureProj_mul {D : ℕ} {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (A : Operator D) :
    hsNormSq (pureProj ψ * A) = ketNormSq (Aᴴ *ᵥ ψ) := by
  have h1 : (pureProj ψ * A)ᴴ = Aᴴ * pureProj ψ := by
    rw [Matrix.conjTranspose_mul, (pureProj_isHermitian ψ).eq]
  rw [← hsNormSq_conjTranspose, h1, hsNormSq_mul_pureProj Aᴴ hψ]

theorem hsNormSq_mul_pureProj_le {D : ℕ} (A : Operator D) {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    hsNormSq (A * pureProj ψ) ≤ hsNormSq A := by
  rw [hsNormSq_mul_pureProj A hψ]
  calc
    ketNormSq (A *ᵥ ψ) ≤ hsNormSq A * ketNormSq ψ := ketNormSq_mulVec_le_hsNormSq A ψ
    _ = hsNormSq A := by rw [ketNormSq_unit hψ, mul_one]

theorem hsNormSq_pureProj_mul_le {D : ℕ} {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (A : Operator D) :
    hsNormSq (pureProj ψ * A) ≤ hsNormSq A := by
  rw [hsNormSq_pureProj_mul hψ A]
  calc
    ketNormSq (Aᴴ *ᵥ ψ) ≤ hsNormSq Aᴴ * ketNormSq ψ := ketNormSq_mulVec_le_hsNormSq Aᴴ ψ
    _ = hsNormSq A := by rw [hsNormSq_conjTranspose, ketNormSq_unit hψ, mul_one]

theorem hsNormSq_mul_pureProj_le_op {D : ℕ} {A : Operator D} {M2 : ℝ} (hM : OpNormSqBound A M2)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    hsNormSq (A * pureProj ψ) ≤ min M2 (hsNormSq A) := by
  refine le_min ?_ (hsNormSq_mul_pureProj_le A hψ)
  rw [hsNormSq_mul_pureProj A hψ]
  simpa [ketNormSq_unit hψ] using hM.1 ψ

theorem hsNormSq_pureProj_mul_le_op {D : ℕ} {A : Operator D} {M2 : ℝ} (hM : OpNormSqBound A M2)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    hsNormSq (pureProj ψ * A) ≤ min M2 (hsNormSq A) := by
  refine le_min ?_ (hsNormSq_pureProj_mul_le hψ A)
  rw [hsNormSq_pureProj_mul hψ A]
  simpa [ketNormSq_unit hψ] using hM.2 ψ

theorem normSq_trace_le_dim_mul_hsNormSq {D : ℕ} (A : Operator D) :
    Complex.normSq A.trace ≤ (D : ℝ) * hsNormSq A := by
  have h1 : A.trace = ketInner (fun _ : Fin D => (1 : ℂ)) (fun i => A i i) := by
    simp [Matrix.trace, Matrix.diag, ketInner]
  rw [h1]
  have hcs := normSq_ketInner_le (fun _ : Fin D => (1 : ℂ)) (fun i => A i i)
  have h1n : ketNormSq (fun _ : Fin D => (1 : ℂ)) = (D : ℝ) := by simp [ketNormSq]
  have hdiag : ketNormSq (fun i => A i i) ≤ hsNormSq A := by
    simp only [ketNormSq, hsNormSq]
    refine Finset.sum_le_sum fun r _ => ?_
    exact Finset.single_le_sum (fun c _ => Complex.normSq_nonneg (A r c)) (Finset.mem_univ r)
  calc
    Complex.normSq (ketInner (fun _ : Fin D => (1 : ℂ)) (fun i => A i i))
        ≤ (D : ℝ) * ketNormSq (fun i => A i i) := by rwa [h1n] at hcs
    _ ≤ (D : ℝ) * hsNormSq A := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg D)

/-- Real-valued Born probability `p_i = Tr(E_i ρ).re` agrees with `(E_i ρ).trace` in `ℂ`. -/
theorem povm_trace_ofReal {J : Type} [Fintype J] {D : ℕ} (E : FinitePOVM J D)
    {ρ : Operator D} (hρ : IsDensityOperator ρ) (i : J) :
    (((povmRecordLaw E ρ hρ).prob i : ℝ) : ℂ) = (E.effect i * ρ).trace := by
  have hre : (povmRecordLaw E ρ hρ).prob i = ((E.effect i * ρ).trace).re := rfl
  rw [hre]
  have hEh : (E.effect i)ᴴ = E.effect i := by
    rw [E.effect_eq_factor i, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  have hconj : star (E.effect i * ρ).trace = (E.effect i * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hEh,
      hρ.1.isHermitian.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp hconj

/-- **Master Contraction Lemma A (Weighted 3-Design Sandwich HS Bound)**:
For ANY weighted complex projective 3-design `R`, ANY pure state `ρ = |ψ⟩⟨ψ|`, and ANY matrices
`L, Rop : Operator D`, the Born-averaged Hilbert–Schmidt norm squared of `L ρ̂_i Rop` satisfies
`𝔼[‖L ρ̂ Rop‖_HS²] ≤ 3 ‖L‖_HS² ‖Rop‖_HS²`. -/
theorem clifford_sandwich_hs_bound {J : Type} [Fintype J] {D : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (L Rop : Operator D) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
        hsNormSq (L * cliffordShadowOp (R.proj i).mat * Rop)) ≤
      3 * hsNormSq L * hsNormSq Rop := by
  dsimp only
  let ρ : Operator D := pureProj ψ
  let hρ : IsDensityOperator ρ := pureProj_isDensityOperator hψ
  let A : Operator D := Lᴴ * L
  let B : Operator D := Rop * Ropᴴ
  have hρtr : ρ.trace = 1 := hρ.2
  have hsand := clifford_shadow_sandwich_exact hD R h3 ρ hρtr A
  -- Rewrite the LHS as the real part of Tr(B * cliffordSandwichOp ρ A)
  have hLHS_C : ((∑ i : J, (povmRecordLaw E ρ hρ).prob i *
      hsNormSq (L * cliffordShadowOp (R.proj i).mat * Rop) : ℝ) : ℂ) =
      (B * cliffordSandwichOp ρ A).trace := by
    rw [← hsand, Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, povm_trace_ofReal E hρ i, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [← hsNormSq_eq_trace_conjTranspose_mul]
    have hZ : (cliffordShadowOp (R.proj i).mat).IsHermitian :=
      cliffordShadowOp_isHermitian (R.proj i).H
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ.eq]
    calc
      (Ropᴴ * (cliffordShadowOp (R.proj i).mat * Lᴴ) *
          (L * cliffordShadowOp (R.proj i).mat * Rop)).trace
          = (Rop * (Ropᴴ * (cliffordShadowOp (R.proj i).mat * Lᴴ) *
              (L * cliffordShadowOp (R.proj i).mat))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (B * (cliffordShadowOp (R.proj i).mat * A * cliffordShadowOp (R.proj i).mat)).trace := by
            congr 1; simp only [A, B, Matrix.mul_assoc]
  have hLHS_re : (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
      hsNormSq (L * cliffordShadowOp (R.proj i).mat * Rop)) =
      ((B * cliffordSandwichOp ρ A).trace).re := by
    have := congr_arg Complex.re hLHS_C
    simpa using this
  rw [hLHS_re]
  -- Evaluate each of the 6 terms of Tr(B * cliffordSandwichOp ρ A)
  have hTrA : A.trace = (hsNormSq L : ℂ) := hsNormSq_eq_trace_conjTranspose_mul L
  have hTrB : B.trace = (hsNormSq Rop : ℂ) := hsNormSq_eq_trace_mul_conjTranspose Rop
  have hTrρA : (ρ * A).trace = (ketNormSq (L *ᵥ ψ) : ℂ) := by
    have h1 : (ρ * A).trace = (hsNormSq (L * ρ) : ℂ) := by
      rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
        (pureProj_isHermitian ψ).eq]
      calc
        (ρ * A).trace = (ρ * ρ * A).trace := by rw [pureProj_mul_self hψ]
        _ = (ρ * Lᴴ * (L * ρ)).trace := by
          rw [Matrix.mul_assoc ρ ρ A, Matrix.trace_mul_comm ρ (ρ * A)]
          congr 1; simp [A, Matrix.mul_assoc]
    rw [h1, hsNormSq_mul_pureProj L hψ]
  have hTrρB : (B * ρ).trace = (ketNormSq (Ropᴴ *ᵥ ψ) : ℂ) := by
    have h1 : (B * ρ).trace = (hsNormSq (Ropᴴ * ρ) : ℂ) := by
      rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
        (pureProj_isHermitian ψ).eq, Matrix.conjTranspose_conjTranspose]
      calc
        (B * ρ).trace = (B * (ρ * ρ)).trace := by rw [pureProj_mul_self hψ]
        _ = (ρ * Rop * (Ropᴴ * ρ)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; congr 1; simp [B, Matrix.mul_assoc]
    rw [h1, hsNormSq_mul_pureProj Ropᴴ hψ]
  have hTrBA : (B * A).trace = (hsNormSq (L * Rop) : ℂ) := by
    rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      (B * A).trace = (Rop * (Ropᴴ * (Lᴴ * L))).trace := by simp [A, B, Matrix.mul_assoc]
      _ = (Ropᴴ * (Lᴴ * L) * Rop).trace := Matrix.trace_mul_comm _ _
      _ = (Ropᴴ * Lᴴ * (L * Rop)).trace := by congr 1; simp [Matrix.mul_assoc]
  have hTrBAρ_conj : (B * (ρ * A)).trace = star (B * (A * ρ)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (pureProj_isHermitian ψ).eq]
    have hAh : Aᴴ = A := by simp [A, Matrix.conjTranspose_mul]
    have hBh : Bᴴ = B := by simp [B, Matrix.conjTranspose_mul]
    rw [hAh, hBh, Matrix.trace_mul_comm]
  -- Bound |Re(Tr(B A ρ))| ≤ hsNormSq L * hsNormSq Rop
  have hBAρ_bound : |((B * (A * ρ)).trace).re| ≤ hsNormSq L * hsNormSq Rop := by
    have hbk : (B * (A * ρ)).trace = ketInner (B *ᵥ ψ) (A *ᵥ ψ) := by
      have h1 : (B * (A * ρ)).trace = (ρ * (B * A)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [h1, trace_pureProj_mul_op]
      have hBh : Bᴴ = B := by simp [B, Matrix.conjTranspose_mul]
      simp only [braKetOp, ketInner, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      trans (∑ z : Fin D, ∑ x : Fin D, ∑ y : Fin D,
          star (B z x) * star (ψ x) * (A z y * ψ y))
      · trans (∑ x : Fin D, ∑ z : Fin D, ∑ y : Fin D,
            star (B z x) * star (ψ x) * (A z y * ψ y))
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          have hBzx : star (B z x) = B x z := by
            have := congr_fun (congr_fun hBh x) z
            simpa [Matrix.conjTranspose_apply] using this
          rw [hBzx]; ring
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
    have hA_ket : ketNormSq (A *ᵥ ψ) ≤ (hsNormSq L) ^ 2 := by
      have h1 : A *ᵥ ψ = Lᴴ *ᵥ (L *ᵥ ψ) := by simp [A, Matrix.mulVec_mulVec]
      rw [h1]
      calc
        ketNormSq (Lᴴ *ᵥ (L *ᵥ ψ)) ≤ hsNormSq Lᴴ * ketNormSq (L *ᵥ ψ) :=
          ketNormSq_mulVec_le_hsNormSq Lᴴ _
        _ ≤ hsNormSq L * (hsNormSq L * ketNormSq ψ) := by
          rw [hsNormSq_conjTranspose]
          exact mul_le_mul_of_nonneg_left (ketNormSq_mulVec_le_hsNormSq L ψ) (hsNormSq_nonneg L)
        _ = (hsNormSq L) ^ 2 := by rw [ketNormSq_unit hψ, mul_one, sq]
    have hB_ket : ketNormSq (B *ᵥ ψ) ≤ (hsNormSq Rop) ^ 2 := by
      have h1 : B *ᵥ ψ = Rop *ᵥ (Ropᴴ *ᵥ ψ) := by simp [B, Matrix.mulVec_mulVec]
      rw [h1]
      calc
        ketNormSq (Rop *ᵥ (Ropᴴ *ᵥ ψ)) ≤ hsNormSq Rop * ketNormSq (Ropᴴ *ᵥ ψ) :=
          ketNormSq_mulVec_le_hsNormSq Rop _
        _ ≤ hsNormSq Rop * (hsNormSq Ropᴴ * ketNormSq ψ) :=
          mul_le_mul_of_nonneg_left (ketNormSq_mulVec_le_hsNormSq Ropᴴ ψ) (hsNormSq_nonneg Rop)
        _ = (hsNormSq Rop) ^ 2 := by rw [hsNormSq_conjTranspose, ketNormSq_unit hψ, mul_one, sq]
    have hsq : (((B * (A * ρ)).trace).re) ^ 2 ≤ (hsNormSq L * hsNormSq Rop) ^ 2 := by
      calc
        (((B * (A * ρ)).trace).re) ^ 2
            ≤ Complex.normSq ((B * (A * ρ)).trace) := by
              rw [Complex.normSq_apply]; nlinarith [sq_nonneg ((B * (A * ρ)).trace).im]
        _ = Complex.normSq (ketInner (B *ᵥ ψ) (A *ᵥ ψ)) := by rw [hbk]
        _ ≤ ketNormSq (B *ᵥ ψ) * ketNormSq (A *ᵥ ψ) := normSq_ketInner_le _ _
        _ ≤ (hsNormSq Rop) ^ 2 * (hsNormSq L) ^ 2 :=
              mul_le_mul hB_ket hA_ket (ketNormSq_nonneg _) (sq_nonneg _)
        _ = (hsNormSq L * hsNormSq Rop) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (hsNormSq_nonneg L) (hsNormSq_nonneg Rop))
  -- Expand Tr(B * cliffordSandwichOp ρ A).re cleanly
  have hexpand : ((B * cliffordSandwichOp ρ A).trace).re =
      (((D : ℝ) + 1) / ((D : ℝ) + 2)) *
        (hsNormSq L * hsNormSq Rop + ketNormSq (L *ᵥ ψ) * hsNormSq Rop +
          hsNormSq L * ketNormSq (Ropᴴ *ᵥ ψ)) -
      (1 / ((D : ℝ) + 2)) *
        (hsNormSq (L * Rop) + 2 * ((B * (A * ρ)).trace).re) := by
    have hC : (B * cliffordSandwichOp ρ A).trace =
        ((((D : ℝ) + 1) / ((D : ℝ) + 2) : ℝ) : ℂ) *
          (A.trace * B.trace + (ρ * A).trace * B.trace + A.trace * (B * ρ).trace) -
        ((1 / ((D : ℝ) + 2) : ℝ) : ℂ) *
          ((B * A).trace + (B * (A * ρ)).trace + (B * (ρ * A)).trace) := by
      simp only [cliffordSandwichOp, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.mul_one, smul_eq_mul]
      push_cast; ring
    rw [hC, hTrA, hTrB, hTrρA, hTrρB, hTrBA, hTrBAρ_conj]
    have hadd : (B * (A * ρ)).trace + star (B * (A * ρ)).trace =
        ((2 * ((B * (A * ρ)).trace).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    have h2 : ((hsNormSq (L * Rop) : ℂ) + (B * (A * ρ)).trace + star (B * (A * ρ)).trace) =
        ((hsNormSq (L * Rop) + 2 * ((B * (A * ρ)).trace).re : ℝ) : ℂ) := by
      rw [add_assoc, hadd]; push_cast; rfl
    rw [h2]
    norm_cast
  rw [hexpand]
  have hDpos : (0 : ℝ) < (D : ℝ) + 2 := by positivity
  have hLψ : ketNormSq (L *ᵥ ψ) ≤ hsNormSq L := by
    simpa [ketNormSq_unit hψ] using ketNormSq_mulVec_le_hsNormSq L ψ
  have hRψ : ketNormSq (Ropᴴ *ᵥ ψ) ≤ hsNormSq Rop := by
    simpa [hsNormSq_conjTranspose, ketNormSq_unit hψ] using ketNormSq_mulVec_le_hsNormSq Ropᴴ ψ
  have hneg : -((B * (A * ρ)).trace).re ≤ hsNormSq L * hsNormSq Rop := by
    have := (abs_le.mp hBAρ_bound).1; linarith
  have h1 : hsNormSq L * hsNormSq Rop + ketNormSq (L *ᵥ ψ) * hsNormSq Rop +
      hsNormSq L * ketNormSq (Ropᴴ *ᵥ ψ) ≤ 3 * (hsNormSq L * hsNormSq Rop) := by
    nlinarith [hsNormSq_nonneg L, hsNormSq_nonneg Rop]
  have h2 : -(hsNormSq (L * Rop) + 2 * ((B * (A * ρ)).trace).re) ≤
      2 * (hsNormSq L * hsNormSq Rop) := by
    nlinarith [hsNormSq_nonneg (L * Rop)]
  have hcoef : (((D : ℝ) + 1) / ((D : ℝ) + 2)) * 3 + (1 / ((D : ℝ) + 2)) * 2 ≤ 3 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hDpos]
    linarith
  have hprod_nn : 0 ≤ hsNormSq L * hsNormSq Rop :=
    mul_nonneg (hsNormSq_nonneg L) (hsNormSq_nonneg Rop)
  calc
    (((D : ℝ) + 1) / ((D : ℝ) + 2)) *
        (hsNormSq L * hsNormSq Rop + ketNormSq (L *ᵥ ψ) * hsNormSq Rop +
          hsNormSq L * ketNormSq (Ropᴴ *ᵥ ψ)) -
      (1 / ((D : ℝ) + 2)) * (hsNormSq (L * Rop) + 2 * ((B * (A * ρ)).trace).re)
        ≤ (((D : ℝ) + 1) / ((D : ℝ) + 2)) * (3 * (hsNormSq L * hsNormSq Rop)) +
          (1 / ((D : ℝ) + 2)) * (2 * (hsNormSq L * hsNormSq Rop)) := by
          have ha : (((D : ℝ) + 1) / ((D : ℝ) + 2)) *
              (hsNormSq L * hsNormSq Rop + ketNormSq (L *ᵥ ψ) * hsNormSq Rop +
                hsNormSq L * ketNormSq (Ropᴴ *ᵥ ψ)) ≤
              (((D : ℝ) + 1) / ((D : ℝ) + 2)) * (3 * (hsNormSq L * hsNormSq Rop)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have hb : -(1 / ((D : ℝ) + 2)) * (hsNormSq (L * Rop) + 2 * ((B * (A * ρ)).trace).re) ≤
              (1 / ((D : ℝ) + 2)) * (2 * (hsNormSq L * hsNormSq Rop)) := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / ((D : ℝ) + 2))
            linarith
          linarith
    _ = ((((D : ℝ) + 1) / ((D : ℝ) + 2)) * 3 + (1 / ((D : ℝ) + 2)) * 2) *
          (hsNormSq L * hsNormSq Rop) := by ring
    _ ≤ 3 * (hsNormSq L * hsNormSq Rop) := mul_le_mul_of_nonneg_right hcoef hprod_nn
    _ = 3 * hsNormSq L * hsNormSq Rop := by ring

/-- **Master Contraction Lemma B (Weighted 3-Design Trace Contraction)**:
For ANY weighted complex projective 3-design `R`, ANY pure state `ρ = |ψ⟩⟨ψ|`, and ANY matrix
`A : Operator D` (not necessarily Hermitian or traceless),
`𝔼[|Tr(A ρ̂)|²] ≤ 4 ‖A‖_HS²`. -/
theorem clifford_trace_sq_bound {J : Type} [Fintype J] {D : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (A : Operator D) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
        Complex.normSq ((A * cliffordShadowOp (R.proj i).mat).trace)) ≤
      4 * hsNormSq A := by
  dsimp only
  let ρ : Operator D := pureProj ψ
  let hρ : IsDensityOperator ρ := pureProj_isDensityOperator hψ
  have hρtr : ρ.trace = 1 := hρ.2
  have hlem := clifford_shadow_second_moment_lemma1 hD R h3 ρ hρtr
  -- Evaluate LHS as Tr((Aᴴ ⊗ A) * 𝔼[ρ̂ ⊗ ρ̂])
  have hLHS_C : ((∑ i : J, (povmRecordLaw E ρ hρ).prob i *
      Complex.normSq ((A * cliffordShadowOp (R.proj i).mat).trace) : ℝ) : ℂ) =
      ((Aᴴ ⊗ₖ A) * (∑ i : J, (E.effect i * ρ).trace •
        (cliffordShadowOp (R.proj i).mat ⊗ₖ cliffordShadowOp (R.proj i).mat))).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, povm_trace_ofReal E hρ i, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hZ : (cliffordShadowOp (R.proj i).mat).IsHermitian :=
      cliffordShadowOp_isHermitian (R.proj i).H
    have hconj : star (A * cliffordShadowOp (R.proj i).mat).trace =
        (Aᴴ * cliffordShadowOp (R.proj i).mat).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hZ.eq, Matrix.trace_mul_comm]
    rw [← Complex.mul_conj, ← Complex.star_def, hconj, mul_comm,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  rw [hlem] at hLHS_C
  -- Evaluate Tr((X ⊗ Y) * W) = Tr(X * Y) and Tr((X ⊗ Y) * (I ⊗ I)) = Tr(X) * Tr(Y)
  have hTrW : ∀ X Y : Operator D, ((X ⊗ₖ Y) * swapOp (Fin D)).trace = (X * Y).trace := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply, swapOp,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single r₁]
      · simp
      · intro c₂ _ hc₂; simp [hc₂]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun c₂ _ => by simp [hc₁]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hTrI : ∀ X Y : Operator D,
      ((X ⊗ₖ Y) * ((1 : Operator D) ⊗ₖ (1 : Operator D))).trace = X.trace * Y.trace := by
    intro X Y
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.trace_kronecker]
  have hLHS_eval : ((Aᴴ ⊗ₖ A) *
      ((((1 : Operator D) ⊗ₖ (1 : Operator D)) +
        ((1 : Operator D) ⊗ₖ ρ) +
        (ρ ⊗ₖ (1 : Operator D))) *
       ((((D : ℂ) + 1) / ((D : ℂ) + 2)) • swapOp (Fin D) -
        ((1 : ℂ) / ((D : ℂ) + 2)) • ((1 : Operator D) ⊗ₖ (1 : Operator D))))).trace =
      (((D : ℂ) + 1) / ((D : ℂ) + 2)) *
        ((Aᴴ * A).trace + (Aᴴ * (A * ρ)).trace + ((Aᴴ * ρ) * A).trace) -
      ((1 : ℂ) / ((D : ℂ) + 2)) *
        (Aᴴ.trace * A.trace + Aᴴ.trace * (A * ρ).trace + (Aᴴ * ρ).trace * A.trace) := by
    have hmul : (Aᴴ ⊗ₖ A) *
        (((1 : Operator D) ⊗ₖ (1 : Operator D)) + ((1 : Operator D) ⊗ₖ ρ) + (ρ ⊗ₖ (1 : Operator D))) =
        (Aᴴ ⊗ₖ A) + (Aᴴ ⊗ₖ (A * ρ)) + ((Aᴴ * ρ) ⊗ₖ A) := by
      simp only [Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hmul]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, hTrW, hTrI]
  rw [hLHS_eval] at hLHS_C
  -- Identify every term in terms of real norms
  have h1 : (Aᴴ * A).trace = (hsNormSq A : ℂ) := hsNormSq_eq_trace_conjTranspose_mul A
  have h2 : (Aᴴ * (A * ρ)).trace = (ketNormSq (A *ᵥ ψ) : ℂ) := by
    have ha : (Aᴴ * (A * ρ)).trace = (hsNormSq (A * ρ) : ℂ) := by
      rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
        (pureProj_isHermitian ψ).eq]
      calc
        (Aᴴ * (A * ρ)).trace = (Aᴴ * (A * (ρ * ρ))).trace := by rw [pureProj_mul_self hψ]
        _ = (ρ * Aᴴ * (A * ρ)).trace := by
          rw [show Aᴴ * (A * (ρ * ρ)) = (Aᴴ * (A * ρ)) * ρ by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          congr 1; simp [Matrix.mul_assoc]
    rw [ha, hsNormSq_mul_pureProj A hψ]
  have h3t : ((Aᴴ * ρ) * A).trace = (ketNormSq (Aᴴ *ᵥ ψ) : ℂ) := by
    have ha : ((Aᴴ * ρ) * A).trace = (hsNormSq (Aᴴ * ρ) : ℂ) := by
      rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
        (pureProj_isHermitian ψ).eq, Matrix.conjTranspose_conjTranspose]
      calc
        ((Aᴴ * ρ) * A).trace = (Aᴴ * (ρ * ρ) * A).trace := by rw [pureProj_mul_self hψ]
        _ = (ρ * A * (Aᴴ * ρ)).trace := by
          rw [show Aᴴ * (ρ * ρ) * A = (Aᴴ * ρ) * (ρ * A) by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
    rw [ha, hsNormSq_mul_pureProj Aᴴ hψ]
  have h4 : Aᴴ.trace * A.trace = (Complex.normSq A.trace : ℂ) := by
    rw [Matrix.trace_conjTranspose, mul_comm, Complex.star_def, Complex.mul_conj]
  have h5 : Aᴴ.trace * (A * ρ).trace + (Aᴴ * ρ).trace * A.trace =
      ((2 * (star A.trace * (A * ρ).trace).re : ℝ) : ℂ) := by
    have hc : (Aᴴ * ρ).trace = star (A * ρ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (pureProj_isHermitian ψ).eq,
        Matrix.trace_mul_comm]
    rw [Matrix.trace_conjTranspose, hc]
    have hs : star (star A.trace * (A * ρ).trace) = star (A * ρ).trace * A.trace := by
      rw [star_mul', star_star, mul_comm]
    rw [← hs]
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im] <;> ring
  have hLHS_re : (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
      Complex.normSq ((A * cliffordShadowOp (R.proj i).mat).trace)) =
      (((D : ℝ) + 1) / ((D : ℝ) + 2)) *
        (hsNormSq A + ketNormSq (A *ᵥ ψ) + ketNormSq (Aᴴ *ᵥ ψ)) -
      (1 / ((D : ℝ) + 2)) *
        (Complex.normSq A.trace + 2 * (star A.trace * (A * ρ).trace).re) := by
    rw [h1, h2, h3t, h4] at hLHS_C
    rw [add_assoc (Complex.normSq A.trace : ℂ), h5] at hLHS_C
    have hcast :
        (((D : ℂ) + 1) / ((D : ℂ) + 2)) *
          ((hsNormSq A : ℂ) + (ketNormSq (A *ᵥ ψ) : ℂ) + (ketNormSq (Aᴴ *ᵥ ψ) : ℂ)) -
        ((1 : ℂ) / ((D : ℂ) + 2)) *
          ((Complex.normSq A.trace : ℂ) + ((2 * (star A.trace * (A * ρ).trace).re : ℝ) : ℂ)) =
        ((((D : ℝ) + 1) / ((D : ℝ) + 2) *
          (hsNormSq A + ketNormSq (A *ᵥ ψ) + ketNormSq (Aᴴ *ᵥ ψ)) -
        (1 / ((D : ℝ) + 2)) *
          (Complex.normSq A.trace + 2 * (star A.trace * (A * ρ).trace).re) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast] at hLHS_C
    exact_mod_cast hLHS_C
  rw [hLHS_re]
  -- Bound 2 * |Re(star Tr(A) * Tr(A ρ))| ≤ 2 * √D * hsNormSq A ≤ (D + 1) * hsNormSq A
  have hAρ_sq : Complex.normSq (A * ρ).trace ≤ hsNormSq A := by
    have htr : (A * ρ).trace = ketInner ψ (A *ᵥ ψ) := by
      rw [Matrix.trace_mul_comm, trace_pureProj_mul_op]
      simp only [braKetOp, ketInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [htr]
    calc
      Complex.normSq (ketInner ψ (A *ᵥ ψ))
          ≤ ketNormSq ψ * ketNormSq (A *ᵥ ψ) := normSq_ketInner_le _ _
      _ = ketNormSq (A *ᵥ ψ) := by rw [ketNormSq_unit hψ, one_mul]
      _ ≤ hsNormSq A * ketNormSq ψ := ketNormSq_mulVec_le_hsNormSq A ψ
      _ = hsNormSq A := by rw [ketNormSq_unit hψ, mul_one]
  have hcross : -2 * (star A.trace * (A * ρ).trace).re ≤ ((D : ℝ) + 1) * hsNormSq A := by
    have hsq : (2 * (star A.trace * (A * ρ).trace).re) ^ 2 ≤
        (((D : ℝ) + 1) * hsNormSq A) ^ 2 := by
      have h1' : ((star A.trace * (A * ρ).trace).re) ^ 2 ≤
          Complex.normSq (star A.trace * (A * ρ).trace) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (star A.trace * (A * ρ).trace).im]
      conv_rhs at h1' => rw [map_mul, Complex.star_def, Complex.normSq_conj]
      have hprod : Complex.normSq A.trace * Complex.normSq (A * ρ).trace ≤
          (D : ℝ) * hsNormSq A * hsNormSq A :=
        mul_le_mul (normSq_trace_le_dim_mul_hsNormSq A) hAρ_sq (Complex.normSq_nonneg _)
          (mul_nonneg (Nat.cast_nonneg D) (hsNormSq_nonneg A))
      calc
        (2 * (star A.trace * (A * ρ).trace).re) ^ 2
            = 4 * ((star A.trace * (A * ρ).trace).re) ^ 2 := by ring
        _ ≤ 4 * (Complex.normSq A.trace * Complex.normSq (A * ρ).trace) := by linarith
        _ ≤ 4 * ((D : ℝ) * hsNormSq A * hsNormSq A) := by linarith
        _ = (4 * (D : ℝ)) * (hsNormSq A) ^ 2 := by ring
        _ ≤ ((D : ℝ) + 1) ^ 2 * (hsNormSq A) ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((D : ℝ) - 1)]) (sq_nonneg _)
        _ = (((D : ℝ) + 1) * hsNormSq A) ^ 2 := by ring
    have habs : |2 * (star A.trace * (A * ρ).trace).re| ≤ ((D : ℝ) + 1) * hsNormSq A :=
      abs_le_of_sq_le_sq hsq (mul_nonneg (by positivity) (hsNormSq_nonneg A))
    linarith [(abs_le.mp habs).1]
  have hDpos : (0 : ℝ) < (D : ℝ) + 2 := by positivity
  have hAψ : ketNormSq (A *ᵥ ψ) ≤ hsNormSq A := by
    simpa [ketNormSq_unit hψ] using ketNormSq_mulVec_le_hsNormSq A ψ
  have hAhψ : ketNormSq (Aᴴ *ᵥ ψ) ≤ hsNormSq A := by
    simpa [hsNormSq_conjTranspose, ketNormSq_unit hψ] using ketNormSq_mulVec_le_hsNormSq Aᴴ ψ
  have hnum1 : hsNormSq A + ketNormSq (A *ᵥ ψ) + ketNormSq (Aᴴ *ᵥ ψ) ≤ 3 * hsNormSq A := by
    linarith
  have hnum2 : -(Complex.normSq A.trace + 2 * (star A.trace * (A * ρ).trace).re) ≤
      ((D : ℝ) + 1) * hsNormSq A := by
    nlinarith [Complex.normSq_nonneg A.trace]
  have hcoef : (((D : ℝ) + 1) / ((D : ℝ) + 2)) * 3 + (1 / ((D : ℝ) + 2)) * ((D : ℝ) + 1) ≤ 4 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hDpos]
    linarith
  calc
    (((D : ℝ) + 1) / ((D : ℝ) + 2)) * (hsNormSq A + ketNormSq (A *ᵥ ψ) + ketNormSq (Aᴴ *ᵥ ψ)) -
      (1 / ((D : ℝ) + 2)) * (Complex.normSq A.trace + 2 * (star A.trace * (A * ρ).trace).re)
        ≤ (((D : ℝ) + 1) / ((D : ℝ) + 2)) * (3 * hsNormSq A) +
          (1 / ((D : ℝ) + 2)) * (((D : ℝ) + 1) * hsNormSq A) := by
          have ha := mul_le_mul_of_nonneg_left hnum1 (by positivity : (0 : ℝ) ≤ ((D : ℝ) + 1) / ((D : ℝ) + 2))
          have hb := mul_le_mul_of_nonneg_left hnum2 (by positivity : (0 : ℝ) ≤ 1 / ((D : ℝ) + 2))
          linarith
    _ = ((((D : ℝ) + 1) / ((D : ℝ) + 2)) * 3 + (1 / ((D : ℝ) + 2)) * ((D : ℝ) + 1)) * hsNormSq A := by ring
    _ ≤ 4 * hsNormSq A := mul_le_mul_of_nonneg_right hcoef (hsNormSq_nonneg A)

/-! ## Section 2: Finite-Sample Product Tape `FinDist` & Universal List-Factor Contraction -/

/-- Product distribution of `n` i.i.d. POVM measurement outcomes on `ρ`. -/
def shadowTapeLaw {J : Type} [Fintype J] {D : ℕ} (E : FinitePOVM J D) (ρ : Operator D)
    (hρ : IsDensityOperator ρ) (n : ℕ) : FinDist (Fin n → J) where
  prob ω := ∏ t : Fin n, (povmRecordLaw E ρ hρ).prob (ω t)
  nonneg ω := Finset.prod_nonneg fun t _ => (povmRecordLaw E ρ hρ).nonneg (ω t)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp [(povmRecordLaw E ρ hρ).sum_one]

/-- Product of two independent finite distributions (used for two-tape bilinear shadows). -/
def prodFinDist {α β : Type} [Fintype α] [Fintype β] (p : FinDist α) (q : FinDist β) :
    FinDist (α × β) where
  prob ab := p.prob ab.1 * q.prob ab.2
  nonneg ab := mul_nonneg (p.nonneg ab.1) (q.nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.sum_one, mul_one, p.sum_one]

/-- Product law on a subtype subset of tape coordinates `S : Finset (Fin n)`. -/
def subTapeProb {J : Type} [Fintype J] (p : FinDist J) {n : ℕ} (S : Finset (Fin n))
    (η : {t : Fin n // t ∈ S} → J) : ℝ :=
  ∏ t : {t : Fin n // t ∈ S}, p.prob (η t)

theorem subTapeProb_nonneg {J : Type} [Fintype J] (p : FinDist J) {n : ℕ} (S : Finset (Fin n))
    (η : {t : Fin n // t ∈ S} → J) : 0 ≤ subTapeProb p S η :=
  Finset.prod_nonneg fun t _ => p.nonneg (η t)

theorem subTapeProb_sum_one {J : Type} [Fintype J] (p : FinDist J) {n : ℕ} (S : Finset (Fin n)) :
    (∑ η : {t : Fin n // t ∈ S} → J, subTapeProb p S η) = 1 := by
  simp only [subTapeProb]
  rw [← Fintype.prod_sum]
  simp [p.sum_one]

private theorem subTapeProb_eq_finset_prod {J : Type} [Fintype J] (p : FinDist J) {n : ℕ}
    (S : Finset (Fin n)) (η : {t : Fin n // t ∈ S} → J) (f : Fin n → J)
    (hf : ∀ t : {t : Fin n // t ∈ S}, η t = f t.val) :
    subTapeProb p S η = ∏ t ∈ S, p.prob (f t) := by
  rw [subTapeProb, ← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun t _ => by rw [hf t]

private theorem subTapeProb_congr_set {J : Type} [Fintype J] (p : FinDist J) {n : ℕ}
    {S T : Finset (Fin n)} (hST : S = T) (η : {t : Fin n // t ∈ S} → J)
    (η' : {t : Fin n // t ∈ T} → J) (hη : ∀ t (ht : t ∈ S), η ⟨t, ht⟩ = η' ⟨t, hST ▸ ht⟩) :
    subTapeProb p S η = subTapeProb p T η' := by
  subst hST
  simp only [subTapeProb]
  exact Finset.prod_congr rfl fun ⟨t, ht⟩ _ => by rw [hη t ht]

/-- Marginalization over any subset `S : Finset (Fin n)` of i.i.d. tape coordinates. -/
theorem tape_sum_marginal_subset {J : Type} [Fintype J] (p : FinDist J) {n : ℕ}
    (S : Finset (Fin n)) (f : ({t : Fin n // t ∈ S} → J) → ℂ) :
    (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * f (fun t => ω t.val)) =
      ∑ η : {t : Fin n // t ∈ S} → J, ((subTapeProb p S η : ℝ) : ℂ) * f η := by
  let e := Equiv.piEquivPiSubtypeProd (fun t : Fin n => t ∈ S) (fun _ => J)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hprod : ∀ ξ : {t : Fin n // t ∉ S} → J,
      (∏ t : Fin n, p.prob (e.symm (η, ξ) t)) =
      subTapeProb p S η * (∏ t : {t : Fin n // t ∉ S}, p.prob (ξ t)) := by
    intro ξ
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t : Fin n => t ∈ S)
      (fun t => p.prob (e.symm (η, ξ) t))]
    simp only [subTapeProb]
    have h1 : ∀ t : {t : Fin n // t ∈ S}, p.prob (e.symm (η, ξ) t.val) = p.prob (η t) :=
      fun t => by simp [e, Equiv.piEquivPiSubtypeProd, t.prop]
    have h2 : ∀ t : {t : Fin n // t ∉ S}, p.prob (e.symm (η, ξ) t.val) = p.prob (ξ t) :=
      fun t => by simp [e, Equiv.piEquivPiSubtypeProd, t.prop]
    simp_rw [h1, h2]
    convert rfl
  have hf : ∀ ξ : {t : Fin n // t ∉ S} → J,
      f (fun t => e.symm (η, ξ) t.val) = f η := by
    intro ξ; congr 1; ext t; simp [e, Equiv.piEquivPiSubtypeProd]
  simp_rw [hprod, hf, Complex.ofReal_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hcomp : (∑ ξ : {t : Fin n // t ∉ S} → J,
      ((∏ t : {t : Fin n // t ∉ S}, p.prob (ξ t) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, ← Fintype.prod_sum]
    simp [p.sum_one]
  rw [hcomp, mul_one]

/-- Real-valued version of `tape_sum_marginal_subset`. -/
theorem tape_sum_marginal_subset_real {J : Type} [Fintype J] (p : FinDist J) {n : ℕ}
    (S : Finset (Fin n)) (f : ({t : Fin n // t ∈ S} → J) → ℝ) :
    (∑ ω : Fin n → J, (∏ t : Fin n, p.prob (ω t)) * f (fun t => ω t.val)) =
      ∑ η : {t : Fin n // t ∈ S} → J, subTapeProb p S η * f η := by
  have hC := tape_sum_marginal_subset p S (fun η => (f η : ℂ))
  have hre := congr_arg Complex.re hC
  simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] using hre

/-- Clean self-contained conditional factorization (takes an explicit default `j₀ : J`):
if `f` depends only on `A` and `g` depends only on `B` (`I = A ∩ B`), then integrating out
`A \ I` and `B \ I` independently given `η : {t // t ∈ I} → J` yields exact factorization. -/
theorem tape_expect_cond_prod {J : Type} [Fintype J] (p : FinDist J) (j₀ : J) {n : ℕ}
    (A B : Finset (Fin n))
    (f g : (Fin n → J) → ℂ)
    (hf : ∀ ω₁ ω₂ : Fin n → J, (∀ t ∈ A, ω₁ t = ω₂ t) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂ : Fin n → J, (∀ t ∈ B, ω₁ t = ω₂ t) → g ω₁ = g ω₂) :
    let I := A ∩ B
    let extendA : ({t // t ∈ I} → J) → ({t // t ∈ A \ I} → J) → (Fin n → J) :=
      fun η ξ t => if hI : t ∈ I then η ⟨t, hI⟩ else if hA : t ∈ A \ I then ξ ⟨t, hA⟩ else j₀
    let extendB : ({t // t ∈ I} → J) → ({t // t ∈ B \ I} → J) → (Fin n → J) :=
      fun η ζ t => if hI : t ∈ I then η ⟨t, hI⟩ else if hB : t ∈ B \ I then ζ ⟨t, hB⟩ else j₀
    let condF : ({t // t ∈ I} → J) → ℂ :=
      fun η => ∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) * f (extendA η ξ)
    let condG : ({t // t ∈ I} → J) → ℂ :=
      fun η => ∑ ζ : {t // t ∈ B \ I} → J, ((subTapeProb p (B \ I) ζ : ℝ) : ℂ) * g (extendB η ζ)
    (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * (f ω * g ω)) =
      ∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ) * (condF η * condG η) := by
  dsimp only
  let I := A ∩ B
  let U := A ∪ B
  -- First marginalize to U = A ∪ B
  let extU : ({t // t ∈ U} → J) → (Fin n → J) :=
    fun u t => if hU : t ∈ U then u ⟨t, hU⟩ else j₀
  have hfgU : ∀ ω : Fin n → J, f ω * g ω = f (extU (fun t => ω t.val)) * g (extU (fun t => ω t.val)) := by
    intro ω
    congr 1
    · apply hf; intro t ht; simp [extU, U, ht]
    · apply hg; intro t ht; simp [extU, U, ht]
  trans (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) *
      (f (extU (fun t => ω t.val)) * g (extU (fun t => ω t.val))))
  · refine Finset.sum_congr rfl fun ω _ => by rw [hfgU ω]
  rw [tape_sum_marginal_subset p U (fun u => f (extU u) * g (extU u))]
  -- Partition U into I, A \ I, B \ I via an explicit equivalence
  let e3 : ({t // t ∈ U} → J) ≃
      ({t // t ∈ I} → J) × ({t // t ∈ A \ I} → J) × ({t // t ∈ B \ I} → J) :=
    { toFun := fun u =>
        (fun t => u ⟨t.val, Finset.mem_union_left B (Finset.mem_of_mem_inter_left t.prop)⟩,
         fun t => u ⟨t.val, Finset.mem_union_left B (Finset.mem_sdiff.mp t.prop).1⟩,
         fun t => u ⟨t.val, Finset.mem_union_right A (Finset.mem_sdiff.mp t.prop).1⟩)
      invFun := fun ⟨η, ξ, ζ⟩ t =>
        if hI : t.val ∈ I then η ⟨t.val, hI⟩
        else if hA : t.val ∈ A then ξ ⟨t.val, Finset.mem_sdiff.mpr ⟨hA, hI⟩⟩
        else ζ ⟨t.val, Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp t.prop).resolve_left hA, hI⟩⟩
      left_inv := by
        intro u; ext ⟨t, ht⟩
        by_cases hI : t ∈ I
        · simp [hI]
        · by_cases hA : t ∈ A <;> simp [hI, hA]
      right_inv := by
        rintro ⟨η, ξ, ζ⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext ⟨t, ht⟩; simp [ht]
        · ext ⟨t, ht⟩
          have hA : t ∈ A := (Finset.mem_sdiff.mp ht).1
          have hnI : t ∉ I := (Finset.mem_sdiff.mp ht).2
          simp [hnI, hA]
        · ext ⟨t, ht⟩
          have hB : t ∈ B := (Finset.mem_sdiff.mp ht).1
          have hnI : t ∉ I := (Finset.mem_sdiff.mp ht).2
          have hnA : t ∉ A := fun hA => hnI (Finset.mem_inter.mpr ⟨hA, hB⟩)
          simp [hnI, hnA] }
  rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Fintype.sum_prod_type]
  -- Show probability factors as subTapeProb I * subTapeProb (A\I) * subTapeProb (B\I)
  have hU_eq : U = I ∪ (A \ I) ∪ (B \ I) := by
    ext t; simp only [U, I, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hd1 : Disjoint I (A \ I) := Finset.disjoint_sdiff
  have hd2 : Disjoint (I ∪ (A \ I)) (B \ I) := by
    rw [Finset.disjoint_left]
    intro t ht hB
    have hnI : t ∉ I := (Finset.mem_sdiff.mp hB).2
    have hBt : t ∈ B := (Finset.mem_sdiff.mp hB).1
    rcases Finset.mem_union.mp ht with hI | hAI
    · exact hnI hI
    · exact hnI (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hAI).1, hBt⟩)
  have hpart : ∀ g : Fin n → ℝ,
      (∏ t ∈ U, g t) = (∏ t ∈ I, g t) * ((∏ t ∈ A \ I, g t) * (∏ t ∈ B \ I, g t)) := fun g => by
    rw [hU_eq, Finset.prod_union hd2, Finset.prod_union hd1, mul_assoc]
  have hprob : ∀ ξ ζ, subTapeProb p U (e3.symm (η, ξ, ζ)) =
      subTapeProb p I η * (subTapeProb p (A \ I) ξ * subTapeProb p (B \ I) ζ) := by
    intro ξ ζ
    let fext : Fin n → J := fun t => if hU : t ∈ U then e3.symm (η, ξ, ζ) ⟨t, hU⟩ else j₀
    rw [subTapeProb_eq_finset_prod p U (e3.symm (η, ξ, ζ)) fext (fun t => by simp [fext, t.prop]),
      hpart]
    congr 1
    · exact (subTapeProb_eq_finset_prod p I η fext (fun t => by
        have htU : t.val ∈ U := Finset.mem_union_left B (Finset.mem_of_mem_inter_left t.prop)
        simp [fext, htU, e3, t.prop])).symm
    · congr 1
      · exact (subTapeProb_eq_finset_prod p (A \ I) ξ fext (fun t => by
          have hA : t.val ∈ A := (Finset.mem_sdiff.mp t.prop).1
          have hnI : t.val ∉ I := (Finset.mem_sdiff.mp t.prop).2
          have htU : t.val ∈ U := Finset.mem_union_left B hA
          simp [fext, htU, e3, hnI, hA])).symm
      · exact (subTapeProb_eq_finset_prod p (B \ I) ζ fext (fun t => by
          have hB : t.val ∈ B := (Finset.mem_sdiff.mp t.prop).1
          have hnI : t.val ∉ I := (Finset.mem_sdiff.mp t.prop).2
          have hnA : t.val ∉ A := fun hA => hnI (Finset.mem_inter.mpr ⟨hA, hB⟩)
          have htU : t.val ∈ U := Finset.mem_union_right A hB
          simp [fext, htU, e3, hnI, hnA])).symm
  have hfe : ∀ ξ ζ, f (extU (e3.symm (η, ξ, ζ))) =
      f (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hA : t ∈ A \ I then ξ ⟨t, hA⟩ else j₀) := by
    intro ξ ζ
    apply hf
    intro t htA
    have htU : t ∈ U := Finset.mem_union_left B htA
    by_cases hI : t ∈ I
    · simp [extU, htU, e3, hI]
    · have hAI : t ∈ A \ I := Finset.mem_sdiff.mpr ⟨htA, hI⟩
      simp [extU, htU, e3, hI, htA, hAI]
  have hge : ∀ ξ ζ, g (extU (e3.symm (η, ξ, ζ))) =
      g (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hB : t ∈ B \ I then ζ ⟨t, hB⟩ else j₀) := by
    intro ξ ζ
    apply hg
    intro t htB
    have htU : t ∈ U := Finset.mem_union_right A htB
    by_cases hI : t ∈ I
    · simp [extU, htU, e3, hI]
    · have hnA : t ∉ A := fun hA => hI (Finset.mem_inter.mpr ⟨hA, htB⟩)
      have hBI : t ∈ B \ I := Finset.mem_sdiff.mpr ⟨htB, hI⟩
      simp [extU, htU, e3, hI, hnA, hBI]
  simp_rw [hprob, hfe, hge, Complex.ofReal_mul]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => by ring

/-- Pointwise covariance upper bound from conditional expectation:
if `f` depends only on `A` and `g` depends only on `B` (`I = A ∩ B`), both having mean `μ`:
- when `I = ∅`, `𝔼[(f - μ) star(g - μ)] = 0`;
- for any `I`, `Re(𝔼[(f - μ) star(g - μ)]) ≤ (𝔼[|condF|²] + 𝔼[|condG|²]) / 2`. -/
theorem tape_cov_re_le_cond {J : Type} [Fintype J] (p : FinDist J) (j₀ : J) {n : ℕ}
    (A B : Finset (Fin n)) (f g : (Fin n → J) → ℂ) (μ : ℂ)
    (hf : ∀ ω₁ ω₂ : Fin n → J, (∀ t ∈ A, ω₁ t = ω₂ t) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂ : Fin n → J, (∀ t ∈ B, ω₁ t = ω₂ t) → g ω₁ = g ω₂)
    (hfμ : (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * f ω) = μ)
    (hgμ : (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * g ω) = μ) :
    let I := A ∩ B
    let condF : ({t // t ∈ I} → J) → ℂ := fun η =>
      ∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
        f (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hA : t ∈ A \ I then ξ ⟨t, hA⟩ else j₀)
    let condG : ({t // t ∈ I} → J) → ℂ := fun η =>
      ∑ ζ : {t // t ∈ B \ I} → J, ((subTapeProb p (B \ I) ζ : ℝ) : ℂ) *
        g (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hB : t ∈ B \ I then ζ ⟨t, hB⟩ else j₀)
    (I = ∅ → (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) *
        ((f ω - μ) * star (g ω - μ))) = 0) ∧
    ((∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) *
        ((f ω - μ) * star (g ω - μ))).re ≤
      ((∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η)) +
       (∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condG η))) / 2) := by
  dsimp only
  let I := A ∩ B
  let condF : ({t // t ∈ I} → J) → ℂ := fun η =>
    ∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
      f (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hA : t ∈ A \ I then ξ ⟨t, hA⟩ else j₀)
  let condG : ({t // t ∈ I} → J) → ℂ := fun η =>
    ∑ ζ : {t // t ∈ B \ I} → J, ((subTapeProb p (B \ I) ζ : ℝ) : ℂ) *
      g (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hB : t ∈ B \ I then ζ ⟨t, hB⟩ else j₀)
  have hf' : ∀ ω₁ ω₂, (∀ t ∈ A, ω₁ t = ω₂ t) → (f ω₁ - μ) = (f ω₂ - μ) :=
    fun ω₁ ω₂ h => by rw [hf ω₁ ω₂ h]
  have hg' : ∀ ω₁ ω₂, (∀ t ∈ B, ω₁ t = ω₂ t) → star (g ω₁ - μ) = star (g ω₂ - μ) :=
    fun ω₁ ω₂ h => by rw [hg ω₁ ω₂ h]
  have hfac := tape_expect_cond_prod p j₀ A B (fun ω => f ω - μ) (fun ω => star (g ω - μ)) hf' hg'
  have hsubA : (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
  have hsubB : (∑ ζ : {t // t ∈ B \ I} → J, ((subTapeProb p (B \ I) ζ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
  have hcondF_sub : ∀ η, (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
      (f (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hA : t ∈ A \ I then ξ ⟨t, hA⟩ else j₀) - μ)) =
      condF η - μ := by
    intro η
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsubA, one_mul]; rfl
  have hcondG_sub : ∀ η, (∑ ζ : {t // t ∈ B \ I} → J, ((subTapeProb p (B \ I) ζ : ℝ) : ℂ) *
      star (g (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hB : t ∈ B \ I then ζ ⟨t, hB⟩ else j₀) - μ)) =
      star (condG η - μ) := by
    intro η
    have h1 : star (condG η - μ) =
        ∑ ζ : {t // t ∈ B \ I} → J, ((subTapeProb p (B \ I) ζ : ℝ) : ℂ) *
          star (g (fun t => if hI : t ∈ I then η ⟨t, hI⟩ else if hB : t ∈ B \ I then ζ ⟨t, hB⟩ else j₀)) -
        star μ := by
      simp only [condG, star_sub, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [h1]
    simp_rw [star_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsubB, one_mul]
  have hcov_eq : (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) *
      ((f ω - μ) * star (g ω - μ))) =
      ∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ) * ((condF η - μ) * star (condG η - μ)) := by
    rw [hfac]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hF' := hcondF_sub η
    have hG' := hcondG_sub η
    dsimp only [I] at hF' hG' ⊢
    rw [hF', hG']
  -- Also prove means of condF and condG equal μ
  have hmeanF : (∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ) * condF η) = μ := by
    have h1 := tape_expect_cond_prod p j₀ A B f (fun _ => (1 : ℂ)) hf (fun _ _ _ => rfl)
    simp only [mul_one] at h1
    rw [hfμ] at h1
    dsimp only [I, condF]
    rw [h1]
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1
    have hB' : (∑ ζ : {t // t ∈ B \ (A ∩ B)} → J, ((subTapeProb p (B \ (A ∩ B)) ζ : ℝ) : ℂ)) = 1 := hsubB
    rw [hB', mul_one]
  have hmeanG : (∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ) * condG η) = μ := by
    have h1 := tape_expect_cond_prod p j₀ A B (fun _ => (1 : ℂ)) g (fun _ _ _ => rfl) hg
    simp only [one_mul, mul_one] at h1
    rw [hgμ] at h1
    dsimp only [I, condG]
    rw [h1]
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1
    have hA' : (∑ ξ : {t // t ∈ A \ (A ∩ B)} → J, ((subTapeProb p (A \ (A ∩ B)) ξ : ℝ) : ℂ)) = 1 := hsubA
    rw [hA', one_mul]
  constructor
  · intro hIempty
    have hsub : Subsingleton ({t // t ∈ I} → J) := by
      refine ⟨fun η₁ η₂ => ?_⟩
      ext ⟨t, ht⟩
      have ht' : t ∈ A ∩ B := ht
      rw [hIempty] at ht'
      exact absurd ht' (Finset.notMem_empty t)
    have hη0 : ∀ η : {t // t ∈ I} → J, condF η = μ := by
      intro η
      have hsum1 : (∑ η' : {t // t ∈ I} → J, ((subTapeProb p I η' : ℝ) : ℂ) * condF η') =
          ((subTapeProb p I η : ℝ) : ℂ) * condF η :=
        Finset.sum_eq_single η (fun η' _ hne => absurd (Subsingleton.elim η' η) hne)
          (fun hm => absurd (Finset.mem_univ _) hm)
      have hprob1 : subTapeProb p I η = 1 := by
        have := subTapeProb_sum_one p I
        rw [Finset.sum_eq_single η (fun η' _ hne => absurd (Subsingleton.elim η' η) hne)
          (fun hm => absurd (Finset.mem_univ _) hm)] at this
        exact this
      rw [hsum1, hprob1] at hmeanF
      simpa using hmeanF
    rw [hcov_eq]
    exact Finset.sum_eq_zero fun η _ => by rw [hη0 η, sub_self, zero_mul, mul_zero]
  · rw [hcov_eq, Complex.re_sum]
    have hpt : ∀ η : {t // t ∈ I} → J,
        (((subTapeProb p I η : ℝ) : ℂ) * ((condF η - μ) * star (condG η - μ))).re ≤
        subTapeProb p I η * ((Complex.normSq (condF η - μ) + Complex.normSq (condG η - μ)) / 2) := by
      intro η
      rw [Complex.re_ofReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ (subTapeProb_nonneg p I η)
      have hsq : 0 ≤ Complex.normSq ((condF η - μ) - (condG η - μ)) := Complex.normSq_nonneg _
      have hexp : Complex.normSq ((condF η - μ) - (condG η - μ)) =
          Complex.normSq (condF η - μ) + Complex.normSq (condG η - μ) -
          2 * ((condF η - μ) * star (condG η - μ)).re := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      linarith
    have hvarF : (∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η - μ)) ≤
        ∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η) := by
      have hC : ((∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η - μ) : ℝ) : ℂ) =
          ((∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η) : ℝ) : ℂ) -
          (Complex.normSq μ : ℂ) := by
        push_cast
        have hterm : ∀ η, ((subTapeProb p I η : ℝ) : ℂ) * (Complex.normSq (condF η - μ) : ℂ) =
            ((subTapeProb p I η : ℝ) : ℂ) * (Complex.normSq (condF η) : ℂ) -
            star μ * (((subTapeProb p I η : ℝ) : ℂ) * condF η) -
            μ * (((subTapeProb p I η : ℝ) : ℂ) * star (condF η)) +
            ((subTapeProb p I η : ℝ) : ℂ) * (Complex.normSq μ : ℂ) := by
          intro η
          rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
          simp only [map_sub, Complex.star_def]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hmeanF]
        have hmeanF_conj : (∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ) * star (condF η)) = star μ := by
          rw [← hmeanF, star_sum]
          refine Finset.sum_congr rfl fun η _ => by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsumI : (∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
        rw [hmeanF_conj, hsumI, one_mul]
        have hμ : μ * star μ = (Complex.normSq μ : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
        have hμ' : star μ * μ = (Complex.normSq μ : ℂ) := by rw [mul_comm, hμ]
        rw [hμ, hμ']; ring
      have hre := congr_arg Complex.re hC
      simp only [Complex.ofReal_re, Complex.sub_re] at hre
      linarith [Complex.normSq_nonneg μ]
    have hvarG : (∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condG η - μ)) ≤
        ∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condG η) := by
      have hC : ((∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condG η - μ) : ℝ) : ℂ) =
          ((∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condG η) : ℝ) : ℂ) -
          (Complex.normSq μ : ℂ) := by
        push_cast
        have hterm : ∀ η, ((subTapeProb p I η : ℝ) : ℂ) * (Complex.normSq (condG η - μ) : ℂ) =
            ((subTapeProb p I η : ℝ) : ℂ) * (Complex.normSq (condG η) : ℂ) -
            star μ * (((subTapeProb p I η : ℝ) : ℂ) * condG η) -
            μ * (((subTapeProb p I η : ℝ) : ℂ) * star (condG η)) +
            ((subTapeProb p I η : ℝ) : ℂ) * (Complex.normSq μ : ℂ) := by
          intro η
          rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
          simp only [map_sub, Complex.star_def]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hmeanG]
        have hmeanG_conj : (∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ) * star (condG η)) = star μ := by
          rw [← hmeanG, star_sum]
          refine Finset.sum_congr rfl fun η _ => by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsumI : (∑ η : {t // t ∈ I} → J, ((subTapeProb p I η : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
        rw [hmeanG_conj, hsumI, one_mul]
        have hμ : μ * star μ = (Complex.normSq μ : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
        have hμ' : star μ * μ = (Complex.normSq μ : ℂ) := by rw [mul_comm, hμ]
        rw [hμ, hμ']; ring
      have hre := congr_arg Complex.re hC
      simp only [Complex.ofReal_re, Complex.sub_re] at hre
      linarith [Complex.normSq_nonneg μ]
    calc
      ∑ η : {t // t ∈ I} → J,
          (((subTapeProb p I η : ℝ) : ℂ) * ((condF η - μ) * star (condG η - μ))).re
          ≤ ∑ η : {t // t ∈ I} → J,
              subTapeProb p I η * ((Complex.normSq (condF η - μ) + Complex.normSq (condG η - μ)) / 2) :=
            Finset.sum_le_sum fun η _ => hpt η
      _ = ((∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η - μ)) +
           (∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condG η - μ))) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun η _ => by ring
      _ ≤ ((∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η)) +
           (∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condG η))) / 2 := by
            linarith

/-- One step in a mixed shadow / pure-projector product chain. -/
inductive FactorStep (D : ℕ) where
  /-- An independent weighted-3-design classical shadow of pure state `ψ`. -/
  | shadow (J : Type) [Fintype J] (E : FinitePOVM J D) (R : RankOneDecomp E)
      (h3 : IsWeighted3Design R) (ψ : Fin D → ℂ) (hψ : IsUnitKet ψ)
  /-- A deterministic pure-state projector `|ψ⟩⟨ψ|`. -/
  | proj (ψ : Fin D → ℂ) (hψ : IsUnitKet ψ)

/-- Count of random shadow factors in a list of steps. -/
def shadowCount {D : ℕ} : List (FactorStep D) → ℕ
  | [] => 0
  | @FactorStep.shadow _ _ _ _ _ _ _ _ :: xs => shadowCount xs + 1
  | .proj _ _ :: xs => shadowCount xs

/-- Recursively computes the exact expected `hsNormSq (M * prod xs)` over all shadow steps in `xs`. -/
def expectChainHS {D : ℕ} (M : Operator D) : List (FactorStep D) → ℝ
  | [] => hsNormSq M
  | .proj ψ _ :: xs => expectChainHS (M * pureProj ψ) xs
  | @FactorStep.shadow _ J _ E R _ ψ hψ :: xs =>
      let ρ := pureProj ψ
      let hρ := pureProj_isDensityOperator hψ
      ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
        expectChainHS (M * cliffordShadowOp (R.proj i).mat) xs

/-- Recursively computes the exact expected `|Tr(M * prod xs)|²` over all shadow steps in `xs`. -/
def expectChainTraceSq {D : ℕ} (M : Operator D) : List (FactorStep D) → ℝ
  | [] => Complex.normSq M.trace
  | .proj ψ _ :: xs => expectChainTraceSq (M * pureProj ψ) xs
  | @FactorStep.shadow _ J _ E R _ ψ hψ :: xs =>
      let ρ := pureProj ψ
      let hρ := pureProj_isDensityOperator hψ
      ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
        expectChainTraceSq (M * cliffordShadowOp (R.proj i).mat) xs

/-- Whether a list of factor steps contains an adjacent `(shadow, proj)` pair. -/
def hasShadowProjPair {D : ℕ} : List (FactorStep D) → Prop
  | [] => False
  | [_] => False
  | @FactorStep.shadow _ _ _ _ _ _ _ _ :: .proj _ _ :: _ => True
  | _ :: y :: xs => hasShadowProjPair (y :: xs)

theorem expectChainHS_bound {D : ℕ} (hD : 1 ≤ D) :
    ∀ (xs : List (FactorStep D)) (M : Operator D),
      expectChainHS M xs ≤ (3 * (D : ℝ)) ^ (shadowCount xs) * hsNormSq M
  | [], M => by simp [expectChainHS, shadowCount]
  | .proj ψ hψ :: xs, M => by
      simp only [expectChainHS, shadowCount]
      calc
        expectChainHS (M * pureProj ψ) xs
            ≤ (3 * (D : ℝ)) ^ (shadowCount xs) * hsNormSq (M * pureProj ψ) :=
              expectChainHS_bound hD xs (M * pureProj ψ)
        _ ≤ (3 * (D : ℝ)) ^ (shadowCount xs) * hsNormSq M :=
              mul_le_mul_of_nonneg_left (hsNormSq_mul_pureProj_le M hψ) (by positivity)
  | @FactorStep.shadow _ J _ E R h3 ψ hψ :: xs, M => by
      simp only [expectChainHS, shadowCount]
      let ρ := pureProj ψ
      let hρ := pureProj_isDensityOperator hψ
      have hstep : (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
          hsNormSq (M * cliffordShadowOp (R.proj i).mat)) ≤ 3 * (D : ℝ) * hsNormSq M := by
        have hsb := clifford_sandwich_hs_bound hD R h3 hψ M (1 : Operator D)
        simp only [Matrix.mul_one, hsNormSq_one] at hsb
        linarith
      calc
        ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
            expectChainHS (M * cliffordShadowOp (R.proj i).mat) xs
            ≤ ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
                ((3 * (D : ℝ)) ^ (shadowCount xs) *
                  hsNormSq (M * cliffordShadowOp (R.proj i).mat)) := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (expectChainHS_bound hD xs _) ((povmRecordLaw E ρ hρ).nonneg i)
        _ = (3 * (D : ℝ)) ^ (shadowCount xs) *
              (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
                hsNormSq (M * cliffordShadowOp (R.proj i).mat)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (3 * (D : ℝ)) ^ (shadowCount xs) * (3 * (D : ℝ) * hsNormSq M) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (3 * (D : ℝ)) ^ (shadowCount xs + 1) * hsNormSq M := by rw [pow_succ]; ring

/-- When a chain contains an adjacent `(shadow, proj)` pair, Master Lemma A with `Rop = pureProj ψ`
saves one full factor of `D`! -/
theorem expectChainHS_bound_with_pair {D : ℕ} (hD : 1 ≤ D) :
    ∀ (xs : List (FactorStep D)) (M : Operator D),
      hasShadowProjPair xs →
      expectChainHS M xs ≤ 3 ^ (shadowCount xs) * (D : ℝ) ^ (shadowCount xs - 1) * hsNormSq M
  | [], _, h => by simp [hasShadowProjPair] at h
  | [_], _, h => by simp [hasShadowProjPair] at h
  | @FactorStep.shadow _ J _ E R h3 ψ hψ :: .proj φ hφ :: xs, M, _ => by
      simp only [expectChainHS, shadowCount]
      let ρ := pureProj ψ
      let hρ := pureProj_isDensityOperator hψ
      have hsb := clifford_sandwich_hs_bound hD R h3 hψ M (pureProj φ)
      rw [hsNormSq_pureProj hφ, mul_one] at hsb
      have hsub : shadowCount xs + 1 - 1 = shadowCount xs := by omega
      rw [hsub]
      calc
        ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
            expectChainHS (M * cliffordShadowOp (R.proj i).mat * pureProj φ) xs
            ≤ ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
                ((3 * (D : ℝ)) ^ (shadowCount xs) *
                  hsNormSq (M * cliffordShadowOp (R.proj i).mat * pureProj φ)) := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (expectChainHS_bound hD xs _) ((povmRecordLaw E ρ hρ).nonneg i)
        _ = (3 * (D : ℝ)) ^ (shadowCount xs) *
              (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
                hsNormSq (M * cliffordShadowOp (R.proj i).mat * pureProj φ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (3 * (D : ℝ)) ^ (shadowCount xs) * (3 * hsNormSq M) :=
              mul_le_mul_of_nonneg_left hsb (by positivity)
        _ = 3 ^ (shadowCount xs + 1) * (D : ℝ) ^ (shadowCount xs) * hsNormSq M := by
              rw [mul_pow, pow_succ]; ring
  | .proj ψ hψ :: y :: xs, M, h => by
      simp only [hasShadowProjPair] at h
      simp only [expectChainHS, shadowCount]
      calc
        expectChainHS (M * pureProj ψ) (y :: xs)
            ≤ 3 ^ (shadowCount (y :: xs)) * (D : ℝ) ^ (shadowCount (y :: xs) - 1) *
                hsNormSq (M * pureProj ψ) :=
              expectChainHS_bound_with_pair hD (y :: xs) (M * pureProj ψ) h
        _ ≤ 3 ^ (shadowCount (y :: xs)) * (D : ℝ) ^ (shadowCount (y :: xs) - 1) * hsNormSq M :=
              mul_le_mul_of_nonneg_left (hsNormSq_mul_pureProj_le M hψ) (by positivity)
  | @FactorStep.shadow _ J _ E R h3 ψ hψ :: @FactorStep.shadow _ J' _ E' R' h3' ψ' hψ' :: xs, M, h => by
      simp only [hasShadowProjPair] at h
      simp only [expectChainHS, shadowCount]
      let ρ := pureProj ψ
      let hρ := pureProj_isDensityOperator hψ
      have hstep : (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
          hsNormSq (M * cliffordShadowOp (R.proj i).mat)) ≤ 3 * (D : ℝ) * hsNormSq M := by
        have hsb := clifford_sandwich_hs_bound hD R h3 hψ M (1 : Operator D)
        simp only [Matrix.mul_one, hsNormSq_one] at hsb
        linarith
      have hih := fun i => expectChainHS_bound_with_pair hD
        (.shadow J' E' R' h3' ψ' hψ' :: xs) (M * cliffordShadowOp (R.proj i).mat) h
      simp only [shadowCount] at hih
      have hsub1 : shadowCount xs + 1 - 1 = shadowCount xs := by omega
      have hsub2 : shadowCount xs + 1 + 1 - 1 = shadowCount xs + 1 := by omega
      rw [hsub1] at hih
      rw [hsub2]
      calc
        ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
            expectChainHS (M * cliffordShadowOp (R.proj i).mat)
              (.shadow J' E' R' h3' ψ' hψ' :: xs)
            ≤ ∑ i : J, (povmRecordLaw E ρ hρ).prob i *
                (3 ^ (shadowCount xs + 1) * (D : ℝ) ^ (shadowCount xs) *
                  hsNormSq (M * cliffordShadowOp (R.proj i).mat)) := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hih i) ((povmRecordLaw E ρ hρ).nonneg i)
        _ = 3 ^ (shadowCount xs + 1) * (D : ℝ) ^ (shadowCount xs) *
              (∑ i : J, (povmRecordLaw E ρ hρ).prob i *
                hsNormSq (M * cliffordShadowOp (R.proj i).mat)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 3 ^ (shadowCount xs + 1) * (D : ℝ) ^ (shadowCount xs) * (3 * (D : ℝ) * hsNormSq M) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 3 ^ (shadowCount xs + 1 + 1) * (D : ℝ) ^ (shadowCount xs + 1) * hsNormSq M := by
              rw [pow_succ (3 : ℝ), pow_succ (D : ℝ)]; ring

/-- Exact trace-squared contraction for ANY chain ending in a shadow step:
`expectChainTraceSq M (xs ++ [.shadow ...]) ≤ 4 * expectChainHS M xs`. -/
theorem expectChainTraceSq_snoc_shadow {D : ℕ} (hD : 1 ≤ D)
    {J : Type} [Fintype J] (E : FinitePOVM J D) (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    ∀ (xs : List (FactorStep D)) (M : Operator D),
      expectChainTraceSq M (xs ++ [.shadow J E R h3 ψ hψ]) ≤ 4 * expectChainHS M xs
  | [], M => by
      simp only [List.nil_append, expectChainTraceSq, expectChainHS]
      exact clifford_trace_sq_bound hD R h3 hψ M
  | .proj φ hφ :: xs, M => by
      simp only [List.cons_append, expectChainTraceSq, expectChainHS]
      exact expectChainTraceSq_snoc_shadow hD E R h3 hψ xs (M * pureProj φ)
  | @FactorStep.shadow _ J' _ E' R' h3' φ hφ :: xs, M => by
      simp only [List.cons_append, expectChainTraceSq, expectChainHS]
      let ρ' := pureProj φ
      let hρ' := pureProj_isDensityOperator hφ
      calc
        ∑ i : J', (povmRecordLaw E' ρ' hρ').prob i *
            expectChainTraceSq (M * cliffordShadowOp (R'.proj i).mat)
              (xs ++ [.shadow J E R h3 ψ hψ])
            ≤ ∑ i : J', (povmRecordLaw E' ρ' hρ').prob i *
                (4 * expectChainHS (M * cliffordShadowOp (R'.proj i).mat) xs) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left
                  (expectChainTraceSq_snoc_shadow hD E R h3 hψ xs _)
                  ((povmRecordLaw E' ρ' hρ').nonneg i)
        _ = 4 * ∑ i : J', (povmRecordLaw E' ρ' hρ').prob i *
              expectChainHS (M * cliffordShadowOp (R'.proj i).mat) xs := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

/-- Cyclic trace shift: moving a trailing deterministic projector `pureProj φ` to the left of `M`
preserves `expectChainTraceSq` identically! -/
theorem expectChainTraceSq_snoc_proj {D : ℕ} {φ : Fin D → ℂ} (hφ : IsUnitKet φ) :
    ∀ (xs : List (FactorStep D)) (M : Operator D),
      expectChainTraceSq M (xs ++ [.proj φ hφ]) = expectChainTraceSq (pureProj φ * M) xs
  | [], M => by
      simp only [List.nil_append, expectChainTraceSq]
      rw [Matrix.trace_mul_comm]
  | .proj ψ hψ :: xs, M => by
      simp only [List.cons_append, expectChainTraceSq]
      rw [expectChainTraceSq_snoc_proj hφ xs (M * pureProj ψ), Matrix.mul_assoc]
  | @FactorStep.shadow _ J _ E R h3 ψ hψ :: xs, M => by
      simp only [List.cons_append, expectChainTraceSq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expectChainTraceSq_snoc_proj hφ xs (M * cliffordShadowOp (R.proj i).mat), Matrix.mul_assoc]

/-- **Universal Factor-List Second-Moment Theorem**:
For ANY list `xs : List (FactorStep D)` with `k = shadowCount xs ≥ 1`:
1. Always `expectChainTraceSq O xs ≤ 4 * (3 * D)^(k - 1) * hsNormSq O`;
2. If `k < xs.length` (at least one deterministic pure-state projector appears anywhere in `xs`)
   and `OpNormSqBound O M2`, then
   `expectChainTraceSq O xs ≤ 4 * (3 * D)^(k - 1) * min M2 (hsNormSq O)`! -/
theorem factor_list_trace_sq_bound_general {D : ℕ} (hD : 1 ≤ D) :
    ∀ (xs : List (FactorStep D)) (M : Operator D),
      1 ≤ shadowCount xs →
      expectChainTraceSq M xs ≤ 4 * (3 * (D : ℝ)) ^ (shadowCount xs - 1) * hsNormSq M := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro M hk; simp [shadowCount] at hk
  | append_singleton xs last ih =>
      intro M hk
      cases last with
      | shadow J E R h3 ψ hψ =>
          have hsc : shadowCount (xs ++ [.shadow J E R h3 ψ hψ]) = shadowCount xs + 1 := by
            clear ih hk
            induction xs with
            | nil => rfl
            | cons a as iha => cases a <;> simp [shadowCount, iha]
          rw [hsc, Nat.add_sub_cancel]
          calc
            expectChainTraceSq M (xs ++ [.shadow J E R h3 ψ hψ])
                ≤ 4 * expectChainHS M xs := expectChainTraceSq_snoc_shadow hD E R h3 hψ xs M
            _ ≤ 4 * ((3 * (D : ℝ)) ^ (shadowCount xs) * hsNormSq M) :=
                mul_le_mul_of_nonneg_left (expectChainHS_bound hD xs M) (by norm_num)
            _ = 4 * (3 * (D : ℝ)) ^ (shadowCount xs) * hsNormSq M := by ring
      | proj φ hφ =>
          have hsc : shadowCount (xs ++ [.proj φ hφ]) = shadowCount xs := by
            clear ih hk
            induction xs with
            | nil => rfl
            | cons a as iha => cases a <;> simp [shadowCount, iha]
          rw [hsc] at hk ⊢
          rw [expectChainTraceSq_snoc_proj hφ xs M]
          calc
            expectChainTraceSq (pureProj φ * M) xs
                ≤ 4 * (3 * (D : ℝ)) ^ (shadowCount xs - 1) * hsNormSq (pureProj φ * M) :=
                  ih (pureProj φ * M) hk
            _ ≤ 4 * (3 * (D : ℝ)) ^ (shadowCount xs - 1) * hsNormSq M :=
                  mul_le_mul_of_nonneg_left (hsNormSq_pureProj_mul_le hφ M) (by positivity)

private theorem shadowCount_append {D : ℕ} (xs ys : List (FactorStep D)) :
    shadowCount (xs ++ ys) = shadowCount xs + shadowCount ys := by
  induction xs with
  | nil => simp [shadowCount]
  | cons a as ih =>
      cases a with
      | shadow _ _ _ _ _ _ => simp [shadowCount, ih]; omega
      | proj _ _ => simp [shadowCount, ih]

private theorem list_snoc_of_ne_nil {α : Type*} :
    ∀ (l : List α), l ≠ [] → ∃ pre last, l = pre ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: xs, _ => by
      obtain ⟨pre, last, h⟩ := list_snoc_of_ne_nil (y :: xs) (List.cons_ne_nil _ _)
      exact ⟨x :: pre, last, by rw [List.cons_append, ← h]⟩

private def headIsShadow {D : ℕ} : List (FactorStep D) → Prop
  | @FactorStep.shadow _ _ _ _ _ _ _ _ :: _ => True
  | _ => False

private theorem exists_shadowProjPair_of_head_shadow_and_lt {D : ℕ} :
    ∀ (xs : List (FactorStep D)),
      headIsShadow xs →
      shadowCount xs < xs.length →
      hasShadowProjPair xs
  | [], h, _ => False.elim h
  | [.proj _ _], h, _ => False.elim h
  | [@FactorStep.shadow _ _ _ _ _ _ _ _], _, hlt => by simp [shadowCount] at hlt
  | .proj _ _ :: _ :: _, h, _ => False.elim h
  | @FactorStep.shadow _ _ _ _ _ _ _ _ :: .proj _ _ :: _, _, _ => trivial
  | @FactorStep.shadow _ _ _ _ _ _ _ _ :: @FactorStep.shadow _ J2 _ E2 R2 h32 ψ2 hψ2 :: rest, _, hlt => by
      simp only [hasShadowProjPair]
      apply exists_shadowProjPair_of_head_shadow_and_lt
        (.shadow J2 E2 R2 h32 ψ2 hψ2 :: rest)
      · trivial
      · simp only [shadowCount, List.length_cons] at hlt ⊢; omega

/-- **Strict-Mixture Universal Bound**: Whenever a list `xs` has `1 ≤ shadowCount xs < xs.length`
(at least one shadow AND at least one deterministic pure projector), the factor `hsNormSq O`
drops to `min M2 (hsNormSq O)`! -/
theorem factor_list_trace_sq_bound_mixed {D : ℕ} (hD : 1 ≤ D)
    {O : Operator D} {M2 : ℝ} (hM : OpNormSqBound O M2)
    (xs : List (FactorStep D)) (hk : 1 ≤ shadowCount xs) (hlt : shadowCount xs < xs.length) :
    expectChainTraceSq O xs ≤
      4 * (3 * (D : ℝ)) ^ (shadowCount xs - 1) * min M2 (hsNormSq O) := by
  -- Inspect first element, then last element!
  cases xs with
  | nil => simp [shadowCount] at hk
  | cons a rest =>
      cases a with
      | proj ψ hψ =>
          -- First element is a projector: absorb into O * pureProj ψ!
          simp only [expectChainTraceSq, shadowCount] at hk ⊢
          calc
            expectChainTraceSq (O * pureProj ψ) rest
                ≤ 4 * (3 * (D : ℝ)) ^ (shadowCount rest - 1) * hsNormSq (O * pureProj ψ) :=
                  factor_list_trace_sq_bound_general hD rest (O * pureProj ψ) hk
            _ ≤ 4 * (3 * (D : ℝ)) ^ (shadowCount rest - 1) * min M2 (hsNormSq O) :=
                  mul_le_mul_of_nonneg_left (hsNormSq_mul_pureProj_le_op hM hψ) (by positivity)
      | shadow J₁ E₁ R₁ h3₁ ψ₁ hψ₁ =>
          -- Split off the last element of (.shadow ... :: rest)
          have hne : (.shadow J₁ E₁ R₁ h3₁ ψ₁ hψ₁ :: rest) ≠ [] := List.cons_ne_nil _ _
          obtain ⟨pre, last, hsplit⟩ := list_snoc_of_ne_nil _ hne
          rw [hsplit] at hk hlt ⊢
          cases last with
          | proj φ hφ =>
              -- Last element is a projector: move cyclically to pureProj φ * O!
              rw [shadowCount_append] at hk ⊢
              simp only [shadowCount, add_zero] at hk ⊢
              rw [expectChainTraceSq_snoc_proj hφ pre O]
              calc
                expectChainTraceSq (pureProj φ * O) pre
                    ≤ 4 * (3 * (D : ℝ)) ^ (shadowCount pre - 1) * hsNormSq (pureProj φ * O) :=
                      factor_list_trace_sq_bound_general hD pre (pureProj φ * O) hk
                _ ≤ 4 * (3 * (D : ℝ)) ^ (shadowCount pre - 1) * min M2 (hsNormSq O) :=
                      mul_le_mul_of_nonneg_left (hsNormSq_pureProj_mul_le_op hM hφ) (by positivity)
          | shadow J₂ E₂ R₂ h3₂ ψ₂ hψ₂ =>
              -- Both first and last elements are shadows, so `pre` starts with a shadow and has a proj!
              have hpre_ne : pre ≠ [] := by
                intro hpe; subst hpe
                simp [shadowCount] at hlt
              have hpre_head : headIsShadow pre := by
                cases pre with
                | nil => exact absurd rfl hpre_ne
                | cons b bs =>
                    simp only [List.cons_append, List.cons.injEq] at hsplit
                    rcases hsplit with ⟨rfl, _⟩
                    trivial
              have hpre_lt : shadowCount pre < pre.length := by
                rw [shadowCount_append, List.length_append] at hlt
                simp only [shadowCount, List.length_singleton] at hlt
                omega
              have hpair : hasShadowProjPair pre :=
                exists_shadowProjPair_of_head_shadow_and_lt pre hpre_head hpre_lt
              have hsc_tot : shadowCount (pre ++ [.shadow J₂ E₂ R₂ h3₂ ψ₂ hψ₂]) =
                  shadowCount pre + 1 := by
                rw [shadowCount_append]; simp [shadowCount]
              have hpre_pos : 1 ≤ shadowCount pre := by
                cases pre with
                | nil => exact absurd rfl hpre_ne
                | cons b bs =>
                    cases b with
                    | proj _ _ => exact False.elim hpre_head
                    | shadow _ _ _ _ _ _ => simp [shadowCount]
              have hhs_le : hsNormSq O ≤ (D : ℝ) * min M2 (hsNormSq O) := by
                by_cases hcmp : M2 ≤ hsNormSq O
                · rw [min_eq_left hcmp]; exact hsNormSq_le_dim_mul_opSq hM
                · rw [min_eq_right (le_of_not_ge hcmp)]
                  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
                  nlinarith [hsNormSq_nonneg O]
              rw [hsc_tot, Nat.add_sub_cancel]
              calc
                expectChainTraceSq O (pre ++ [.shadow J₂ E₂ R₂ h3₂ ψ₂ hψ₂])
                    ≤ 4 * expectChainHS O pre :=
                      expectChainTraceSq_snoc_shadow hD E₂ R₂ h3₂ hψ₂ pre O
                _ ≤ 4 * (3 ^ (shadowCount pre) * (D : ℝ) ^ (shadowCount pre - 1) * hsNormSq O) :=
                      mul_le_mul_of_nonneg_left
                        (expectChainHS_bound_with_pair hD pre O hpair) (by norm_num)
                _ ≤ 4 * (3 ^ (shadowCount pre) * (D : ℝ) ^ (shadowCount pre - 1) *
                      ((D : ℝ) * min M2 (hsNormSq O))) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hhs_le (by positivity)) (by norm_num)
                _ = 4 * (3 * (D : ℝ)) ^ (shadowCount pre) * min M2 (hsNormSq O) := by
                      have hpow : (D : ℝ) ^ (shadowCount pre - 1) * (D : ℝ) =
                          (D : ℝ) ^ (shadowCount pre) := by
                        conv_rhs => rw [← Nat.sub_add_cancel hpre_pos, pow_succ]
                      rw [mul_pow]
                      calc
                        4 * (3 ^ shadowCount pre * (D : ℝ) ^ (shadowCount pre - 1) *
                            ((D : ℝ) * min M2 (hsNormSq O)))
                            = 4 * (3 ^ shadowCount pre *
                                ((D : ℝ) ^ (shadowCount pre - 1) * (D : ℝ))) *
                                min M2 (hsNormSq O) := by ring
                        _ = 4 * (3 ^ shadowCount pre * (D : ℝ) ^ shadowCount pre) *
                              min M2 (hsNormSq O) := by rw [hpow]

/-! ## Section 3: Combinatorial Index Sets & Elementary Power Absorption -/

/-- Set of ordered pairs `(i, j)` of distinct indices in `Fin n` (`|distinctPairs n| = n (n - 1)`). -/
def distinctPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

/-- Set of ordered triples `(i, j, k)` of pairwise distinct indices in `Fin n`
(`|distinctTriples n| = n (n - 1) (n - 2)`). -/
def distinctTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

theorem card_distinctPairs (n : ℕ) : (distinctPairs n).card = n * (n - 1) := by
  have h : distinctPairs n =
      Finset.univ.biUnion fun i : Fin n =>
        (Finset.univ.erase i).map ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨i, j⟩
    simp only [distinctPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_erase]
    exact ⟨fun hij => ⟨i, j, ⟨hij.symm, trivial⟩, rfl⟩,
      fun ⟨_, _, ⟨hji, _⟩, heq⟩ => by cases heq; exact hji.symm⟩
  rw [h, Finset.card_biUnion]
  · simp [Finset.card_erase_of_mem]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [Finset.mem_map] at hpi hpj
    rcases hpi with ⟨_, _, rfl⟩
    rcases hpj with ⟨_, _, heq⟩
    exact hij (Prod.mk.inj heq).1.symm

theorem card_distinctTriples (n : ℕ) : (distinctTriples n).card = n * (n - 1) * (n - 2) := by
  have h : distinctTriples n =
      (distinctPairs n).biUnion fun p =>
        ((Finset.univ.erase p.1).erase p.2).map
          ⟨fun k => (p.1, p.2, k), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩ := by
    ext ⟨i, j, k⟩
    simp only [distinctTriples, distinctPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨hij, hik, hjk⟩
      exact ⟨(i, j), hij, k, ⟨hjk.symm, hik.symm, trivial⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, c, ⟨hcb, hca, _⟩, heq⟩
      cases heq
      exact ⟨hab, hca.symm, hcb.symm⟩
  rw [h, Finset.card_biUnion]
  · calc
      ∑ p ∈ distinctPairs n, (((Finset.univ.erase p.1).erase p.2).map _).card
          = ∑ _p ∈ distinctPairs n, (n - 2) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
      _ = (distinctPairs n).card * (n - 2) := by simp
      _ = n * (n - 1) * (n - 2) := by rw [card_distinctPairs]
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t htp htq
    simp only [Finset.mem_map] at htp htq
    rcases htp with ⟨_, _, rfl⟩
    rcases htq with ⟨_, _, heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
    exact hpq (Prod.ext h1.symm h2.symm)

/-- Elementary power absorption without `rpow`: for `t ≥ 0` and `j ≤ m`, `t^j ≤ 1 + t^m`. -/
theorem pow_le_one_add_pow {t : ℝ} (ht : 0 ≤ t) {j m : ℕ} (hjm : j ≤ m) :
    t ^ j ≤ 1 + t ^ m := by
  rcases le_total t 1 with h1 | h1
  · have : t ^ j ≤ 1 := pow_le_one₀ ht h1
    linarith [pow_nonneg ht m]
  · have : t ^ j ≤ t ^ m := pow_le_pow_right₀ h1 hjm
    linarith

/-- Uniform overlap count bound for ordered triples (`n ≥ 3`):
for every fixed `α ∈ distinctTriples n` and every `a ∈ {0, 1, 2, 3}`,
`# {β ∈ distinctTriples n | |{β.1, β.2.1, β.2.2} ∩ {α.1, α.2.1, α.2.2}| = a} / |distinctTriples n| ≤ 135 / n^a`. -/
theorem triple_overlap_ratio_le {n : ℕ} (hn : 3 ≤ n) (α : Fin n × Fin n × Fin n) (a : ℕ) :
    let A : Finset (Fin n) := {α.1, α.2.1, α.2.2}
    let S := (distinctTriples n).filter fun β => ({β.1, β.2.1, β.2.2} ∩ A).card = a
    (S.card : ℝ) / ((distinctTriples n).card : ℝ) ≤ 135 / ((n : ℝ) ^ a) := by
  dsimp only
  let A : Finset (Fin n) := {α.1, α.2.1, α.2.2}
  let S := (distinctTriples n).filter fun β => ({β.1, β.2.1, β.2.2} ∩ A).card = a
  have hA3 : A.card ≤ 3 := by
    calc A.card ≤ ({α.2.1, α.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({α.2.2} : Finset (Fin n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hcard_pos : (0 : ℝ) < ((distinctTriples n).card : ℝ) := by
    rw [card_distinctTriples]
    have : 0 < n * (n - 1) * (n - 2) := by
      have h1 : 0 < n := by omega
      have h2 : 0 < n - 1 := by omega
      have h3 : 0 < n - 2 := by omega
      positivity
    exact_mod_cast this
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_ge : (n : ℝ) ^ 3 ≤ 5 * ((distinctTriples n).card : ℝ) := by
    rw [card_distinctTriples]
    have h1 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      push_cast [hsub1, hsub2]; rfl
    rw [← h1]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 3)]
  -- Case split on a = 0, 1, 2, 3, or ≥ 4 (empty!)
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl | rfl | rfl | rfl | ha4
  · -- a = 0
    have hle : (S.card : ℝ) ≤ ((distinctTriples n).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [pow_zero, div_one, div_le_iff₀ hcard_pos]
    linarith
  · -- a = 1: at least one coordinate of β lies in A -> card ≤ 9 * n^2
    have hsub : S ⊆
        (A ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))) ∪
        ((Finset.univ : Finset (Fin n)) ×ˢ A ×ˢ (Finset.univ : Finset (Fin n))) ∪
        ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ A) := by
      intro β hβ
      have h1 := (Finset.mem_filter.mp hβ).2
      have hne : ({β.1, β.2.1, β.2.2} ∩ A).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxβ, hxA⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxβ
      rcases hxβ with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hxA]))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hxA]))
      · exact Finset.mem_union_right _ (by simp [hxA])
    have hcard : S.card ≤ 9 * n ^ 2 := by
      calc
        S.card ≤ _ := Finset.card_le_card hsub
        _ ≤ (A ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).card +
            ((Finset.univ : Finset (Fin n)) ×ˢ A ×ˢ (Finset.univ : Finset (Fin n))).card +
            ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ A).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ = 3 * (A.card * n * n) := by simp [Finset.card_product]; ring
        _ ≤ 3 * (3 * n * n) := by gcongr
        _ = 9 * n ^ 2 := by ring
    have hcardR : (S.card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by exact_mod_cast hcard
    rw [pow_one, div_le_div_iff₀ hcard_pos hnr]
    nlinarith
  · -- a = 2: at least two distinct coordinates of β lie in A -> card ≤ 27 * n
    have hsub : S ⊆
        (A ×ˢ A ×ˢ (Finset.univ : Finset (Fin n))) ∪
        (A ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ A) ∪
        ((Finset.univ : Finset (Fin n)) ×ˢ A ×ˢ A) := by
      intro β hβ
      have hcard2 := (Finset.mem_filter.mp hβ).2
      by_cases h1 : β.1 ∈ A <;> by_cases h2 : β.2.1 ∈ A <;> by_cases h3 : β.2.2 ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h1, h2]))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h1, h2]))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h1, h3]))
      · exfalso
        have hsub1 : ({β.1, β.2.1, β.2.2} ∩ A) ⊆ {β.1} := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxβ, hxA⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxβ ⊢
          rcases hxβ with rfl | rfl | rfl
          · rfl
          · exact absurd hxA h2
          · exact absurd hxA h3
        have := Finset.card_le_card hsub1; simp at this; omega
      · exact Finset.mem_union_right _ (by simp [h2, h3])
      · exfalso
        have hsub1 : ({β.1, β.2.1, β.2.2} ∩ A) ⊆ {β.2.1} := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxβ, hxA⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxβ ⊢
          rcases hxβ with rfl | rfl | rfl
          · exact absurd hxA h1
          · rfl
          · exact absurd hxA h3
        have := Finset.card_le_card hsub1; simp at this; omega
      · exfalso
        have hsub1 : ({β.1, β.2.1, β.2.2} ∩ A) ⊆ {β.2.2} := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxβ, hxA⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxβ ⊢
          rcases hxβ with rfl | rfl | rfl
          · exact absurd hxA h1
          · exact absurd hxA h2
          · rfl
        have := Finset.card_le_card hsub1; simp at this; omega
      · exfalso
        have hemp : ({β.1, β.2.1, β.2.2} ∩ A) = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl | rfl) <;> assumption
        rw [hemp] at hcard2; simp at hcard2
    have hcard : S.card ≤ 27 * n := by
      calc
        S.card ≤ _ := Finset.card_le_card hsub
        _ ≤ (A ×ˢ A ×ˢ (Finset.univ : Finset (Fin n))).card +
            (A ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ A).card +
            ((Finset.univ : Finset (Fin n)) ×ˢ A ×ˢ A).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ = 3 * (A.card * A.card * n) := by simp [Finset.card_product]; ring
        _ ≤ 3 * (3 * 3 * n) := by gcongr
        _ = 27 * n := by ring
    have hcardR : (S.card : ℝ) ≤ 27 * (n : ℝ) := by exact_mod_cast hcard
    rw [div_le_div_iff₀ hcard_pos (sq_pos_of_pos hnr)]
    nlinarith
  · -- a = 3: all three coordinates of β lie in A -> card ≤ 27
    have hsub : S ⊆ A ×ˢ A ×ˢ A := by
      intro β hβ
      have hmem := (Finset.mem_filter.mp hβ).1
      have hcard3 := (Finset.mem_filter.mp hβ).2
      have hdist := (Finset.mem_filter.mp hmem).2
      have hβ3 : ({β.1, β.2.1, β.2.2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hdist.2.2]
        · simp [hdist.1, hdist.2.1]
      have heq : ({β.1, β.2.1, β.2.2} ∩ A) = {β.1, β.2.1, β.2.2} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsubA : ({β.1, β.2.1, β.2.2} : Finset (Fin n)) ⊆ A := by
        rw [← heq]; exact Finset.inter_subset_right
      simp only [Finset.mem_product]
      exact ⟨hsubA (by simp), hsubA (by simp), hsubA (by simp)⟩
    have hcard : S.card ≤ 27 := by
      calc S.card ≤ (A ×ˢ A ×ˢ A).card := Finset.card_le_card hsub
        _ = A.card * A.card * A.card := by simp [Finset.card_product]; ring
        _ ≤ 3 * 3 * 3 := by nlinarith
    have hcardR : (S.card : ℝ) ≤ 27 := by exact_mod_cast hcard
    rw [div_le_div_iff₀ hcard_pos (pow_pos hnr 3)]
    nlinarith
  · -- a ≥ 4: impossible since A.card ≤ 3!
    have hemp : S = ∅ := by
      ext β
      simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hca
      have hle : ({β.1, β.2.1, β.2.2} ∩ A).card ≤ A.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    change (S.card : ℝ) / ((distinctTriples n).card : ℝ) ≤ 135 / ((n : ℝ) ^ a)
    rw [hemp]; simp; positivity

/-- Real variance of `Re(U)` is bounded by the complex second central moment `𝔼[|U - μ|²]`. -/
theorem finDist_variance_re_le {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (U : Ω → ℂ) (μ : ℂ) (hmean : (∑ ω : Ω, (p.prob ω : ℂ) * U ω) = μ) :
    p.expect (fun ω => (U ω).re) = μ.re ∧
    p.variance (fun ω => (U ω).re) ≤
      (∑ ω : Ω, (p.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))).re := by
  have hre_mean : p.expect (fun ω => (U ω).re) = μ.re := by
    have := congr_arg Complex.re hmean
    simpa [FinDist.expect] using this
  refine ⟨hre_mean, ?_⟩
  simp only [FinDist.variance, hre_mean, Complex.re_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (p.nonneg ω)
  have h1 : ((U ω - μ) * star (U ω - μ)).re =
      ((U ω).re - μ.re) ^ 2 + ((U ω).im - μ.im) ^ 2 := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]; nlinarith [sq_nonneg ((U ω).im - μ.im)]

/-! ## Section 4: Linear Pure-State U-Statistics (`m = 2`, Eq. (25)–(26) & `m = 3`, Eq. (27)–(28)) -/

/-- Order-`m = 2` linear U-statistic real estimator `Re(Tr(O ρ̂^{(U2)}))` (Eq. (25)–(26)). -/
def linearU2Est {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (O : Operator D) (ω : Fin n → J) : ℝ :=
  (((distinctPairs n).card : ℂ)⁻¹ *
    ∑ p ∈ distinctPairs n,
      (O * cliffordShadowOp (R.proj (ω p.1)).mat * cliffordShadowOp (R.proj (ω p.2)).mat).trace).re

/-- Order-`m = 3` linear U-statistic real estimator `Re(Tr(O ρ̂^{(U3)}))` (Eqs. (27)–(28), (D26)). -/
def linearU3Est {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (O : Operator D) (ω : Fin n → J) : ℝ :=
  (((distinctTriples n).card : ℂ)⁻¹ *
    ∑ t ∈ distinctTriples n,
      (O * cliffordShadowOp (R.proj (ω t.1)).mat *
        cliffordShadowOp (R.proj (ω t.2.1)).mat *
        cliffordShadowOp (R.proj (ω t.2.2)).mat).trace).re

/-- Bilinear order-`m = 1` shadow estimator `Re(Tr(O ρ̂^{(1)} σ̂^{(1)}))` (Eq. (29), App. D.3). -/
def bilinearU1Est {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {D n : ℕ}
    {E₁ : FinitePOVM J₁ D} {E₂ : FinitePOVM J₂ D}
    (R₁ : RankOneDecomp E₁) (R₂ : RankOneDecomp E₂) (O : Operator D)
    (ω : (Fin n → J₁) × (Fin n → J₂)) : ℝ :=
  ((((n : ℂ) ^ 2)⁻¹) *
    ∑ i : Fin n, ∑ k : Fin n,
      (O * cliffordShadowOp (R₁.proj (ω.1 i)).mat *
        cliffordShadowOp (R₂.proj (ω.2 k)).mat).trace).re

/-- Bilinear order-`m = 3` U-statistic estimator `Re(Tr(O ρ̂^{(U3)} σ̂^{(U3)}))` (Eq. (30), App. D.5). -/
def bilinearU3Est {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {D n : ℕ}
    {E₁ : FinitePOVM J₁ D} {E₂ : FinitePOVM J₂ D}
    (R₁ : RankOneDecomp E₁) (R₂ : RankOneDecomp E₂) (O : Operator D)
    (ω : (Fin n → J₁) × (Fin n → J₂)) : ℝ :=
  (((((distinctTriples n).card : ℂ) ^ 2)⁻¹) *
    ∑ t ∈ distinctTriples n, ∑ s ∈ distinctTriples n,
      (O * cliffordShadowOp (R₁.proj (ω.1 t.1)).mat *
        cliffordShadowOp (R₁.proj (ω.1 t.2.1)).mat *
        cliffordShadowOp (R₁.proj (ω.1 t.2.2)).mat *
        cliffordShadowOp (R₂.proj (ω.2 s.1)).mat *
        cliffordShadowOp (R₂.proj (ω.2 s.2.1)).mat *
        cliffordShadowOp (R₂.proj (ω.2 s.2.2)).mat).trace).re

-- Helper: integrating one independent coordinate out of a 2-design shadow replaces it with ρ!
private theorem shadow_mean_eq {J : Type} [Fintype J] {D : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h2 : IsWeighted2Design R)
    {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    (∑ i : J, ((povmRecordLaw E ρ hρ).prob i : ℂ) • cliffordShadowOp (R.proj i).mat) = ρ := by
  have hunb := (weighted2Design_clifford_channel_and_unbiased hD R h2 ρ).2.1
  convert hunb using 2 with i _
  rw [povm_trace_ofReal E hρ i]

-- Helper: expectation of a 2-factor product of distinct shadows on a tape of length n
private theorem pair_shadow_expect {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h2 : IsWeighted2Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (O : Operator D)
    {i j : Fin n} (hij : i ≠ j) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    (∑ ω : Fin n → J, ((shadowTapeLaw E ρ hρ n).prob ω : ℂ) *
      (O * cliffordShadowOp (R.proj (ω i)).mat * cliffordShadowOp (R.proj (ω j)).mat).trace) =
    (O * ρ).trace := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  let S : Finset (Fin n) := {i, j}
  have hiS : i ∈ S := by simp [S]
  have hjS : j ∈ S := by simp [S]
  have hm := tape_sum_marginal_subset p S (fun η =>
    (O * cliffordShadowOp (R.proj (η ⟨i, hiS⟩)).mat * cliffordShadowOp (R.proj (η ⟨j, hjS⟩)).mat).trace)
  change (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * _) = _
  rw [hm]
  let e : ({t : Fin n // t ∈ S} → J) ≃ J × J :=
    { toFun := fun η => (η ⟨i, hiS⟩, η ⟨j, hjS⟩)
      invFun := fun ⟨a, b⟩ t => if t.val = i then a else b
      left_inv := fun η => by
        ext ⟨t, ht⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp
        · have htj := Finset.mem_singleton.mp ht'; subst htj; simp [hij.symm]
      right_inv := fun ⟨a, b⟩ => by simp [hij.symm] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hpr : ∀ a b : J, subTapeProb p S (e.symm (a, b)) = p.prob a * p.prob b := by
    intro a b
    rw [subTapeProb_eq_finset_prod p S (e.symm (a, b)) (fun t => if t = i then a else b) (fun _ => rfl),
      Finset.prod_pair hij]
    simp [hij.symm]
  simp_rw [hpr, Complex.ofReal_mul]
  have hmean := shadow_mean_eq hD R h2 hρ
  calc
    ∑ a : J, ∑ b : J, ((p.prob a : ℂ) * (p.prob b : ℂ)) *
        (O * cliffordShadowOp (R.proj (e.symm (a, b) ⟨i, hiS⟩)).mat *
          cliffordShadowOp (R.proj (e.symm (a, b) ⟨j, hjS⟩)).mat).trace
        = (O * (∑ a : J, (p.prob a : ℂ) • cliffordShadowOp (R.proj a).mat) *
            (∑ b : J, (p.prob b : ℂ) • cliffordShadowOp (R.proj b).mat)).trace := by
          have hei : ∀ a b, e.symm (a, b) ⟨i, hiS⟩ = a := fun a b => by simp [e]
          have hej : ∀ a b, e.symm (a, b) ⟨j, hjS⟩ = b := fun a b => by simp [e, hij.symm]
          simp_rw [hei, hej]
          simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = (O * ρ * ρ).trace := by rw [hmean]
    _ = (O * ρ).trace := by rw [Matrix.mul_assoc, pureProj_mul_self hψ]

-- Helper: expectation of a 3-factor product of distinct shadows on a tape of length n
private theorem triple_shadow_expect {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h2 : IsWeighted2Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (O : Operator D)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    (∑ ω : Fin n → J, ((shadowTapeLaw E ρ hρ n).prob ω : ℂ) *
      (O * cliffordShadowOp (R.proj (ω i)).mat *
        cliffordShadowOp (R.proj (ω j)).mat *
        cliffordShadowOp (R.proj (ω k)).mat).trace) =
    (O * ρ).trace := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  let S : Finset (Fin n) := {i, j, k}
  have hiS : i ∈ S := by simp [S]
  have hjS : j ∈ S := by simp [S]
  have hkS : k ∈ S := by simp [S]
  have hm := tape_sum_marginal_subset p S (fun η =>
    (O * cliffordShadowOp (R.proj (η ⟨i, hiS⟩)).mat *
      cliffordShadowOp (R.proj (η ⟨j, hjS⟩)).mat *
      cliffordShadowOp (R.proj (η ⟨k, hkS⟩)).mat).trace)
  change (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * _) = _
  rw [hm]
  let e : ({t : Fin n // t ∈ S} → J) ≃ J × J × J :=
    { toFun := fun η => (η ⟨i, hiS⟩, η ⟨j, hjS⟩, η ⟨k, hkS⟩)
      invFun := fun ⟨a, b, c⟩ t => if t.val = i then a else if t.val = j then b else c
      left_inv := fun η => by
        ext ⟨t, ht⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simp [hij.symm, hik.symm, hjk.symm]
      right_inv := fun ⟨a, b, c⟩ => by simp [hij.symm, hik.symm, hjk.symm] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hpr : ∀ a b c : J, subTapeProb p S (e.symm (a, b, c)) = p.prob a * (p.prob b * p.prob c) := by
    intro a b c
    rw [subTapeProb_eq_finset_prod p S (e.symm (a, b, c))
      (fun t => if t = i then a else if t = j then b else c) (fun _ => rfl),
      Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk]
    simp [hij.symm, hik.symm, hjk.symm]
  have hmean := shadow_mean_eq hD R h2 hρ
  calc
    ∑ a : J, ∑ bc : J × J, ((subTapeProb p S (e.symm (a, bc)) : ℝ) : ℂ) *
        (O * cliffordShadowOp (R.proj (e.symm (a, bc) ⟨i, hiS⟩)).mat *
          cliffordShadowOp (R.proj (e.symm (a, bc) ⟨j, hjS⟩)).mat *
          cliffordShadowOp (R.proj (e.symm (a, bc) ⟨k, hkS⟩)).mat).trace
        = ∑ a : J, ∑ b : J, ∑ c : J, ((p.prob a : ℂ) * ((p.prob b : ℂ) * (p.prob c : ℂ))) *
            (O * cliffordShadowOp (R.proj a).mat *
              cliffordShadowOp (R.proj b).mat *
              cliffordShadowOp (R.proj c).mat).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hpr a b c, Complex.ofReal_mul, Complex.ofReal_mul]
          simp [e, hij.symm, hik.symm, hjk.symm]
    _ = (O * (∑ a : J, (p.prob a : ℂ) • cliffordShadowOp (R.proj a).mat) *
            (∑ b : J, (p.prob b : ℂ) • cliffordShadowOp (R.proj b).mat) *
            (∑ c : J, (p.prob c : ℂ) • cliffordShadowOp (R.proj c).mat)).trace := by
          simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by ring
    _ = (O * ρ * ρ * ρ).trace := by rw [hmean]
    _ = (O * ρ).trace := by
          rw [Matrix.mul_assoc (O * ρ), pureProj_mul_self hψ, Matrix.mul_assoc, pureProj_mul_self hψ]

-- Helper: conditional expectation of a 2-shadow trace given any subset I ⊆ {i, j}
-- equals the exact trace with non-I shadows replaced by ρ, whose squared norm is bounded by
-- expectChainTraceSq!
private theorem pair_cond_second_moment_le {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (O : Operator D) {M2 : ℝ} (hM : OpNormSqBound O M2)
    (j₀ : J) {i j : Fin n} (hij : i ≠ j) (I : Finset (Fin n)) (hIsub : I ⊆ ({i, j} : Finset (Fin n))) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let p := povmRecordLaw E ρ hρ
    let A : Finset (Fin n) := {i, j}
    let condF : ({t // t ∈ I} → J) → ℂ := fun η =>
      ∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
        (O * cliffordShadowOp (R.proj (if hI : i ∈ I then η ⟨i, hI⟩ else if hA : i ∈ A \ I then ξ ⟨i, hA⟩ else j₀)).mat *
          cliffordShadowOp (R.proj (if hI : j ∈ I then η ⟨j, hI⟩ else if hA : j ∈ A \ I then ξ ⟨j, hA⟩ else j₀)).mat).trace
    (I.card = 1 → (∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η)) ≤
        4 * min M2 (hsNormSq O)) ∧
    (I.card = 2 → (∑ η : {t // t ∈ I} → J, subTapeProb p I η * Complex.normSq (condF η)) ≤
        12 * (D : ℝ) * hsNormSq O) := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  let A : Finset (Fin n) := {i, j}
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have hmean := shadow_mean_eq hD R h2 hρ
  constructor
  · intro hc1
    -- Either I = {i} (so j ∈ A \ I) or I = {j} (so i ∈ A \ I)
    have hcases : (i ∈ I ∧ j ∉ I) ∨ (i ∉ I ∧ j ∈ I) := by
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · exfalso
        have h2c : ({i, j} : Finset (Fin n)) ⊆ I := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card h2c
        rw [Finset.card_pair hij] at this; omega
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr ⟨hi, hj⟩
      · exfalso
        have hemp : I = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
          have := hIsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
        rw [hemp] at hc1; simp at hc1
    rcases hcases with ⟨hiI, hjI⟩ | ⟨hiI, hjI⟩
    · -- I = {i}, A \ I = {j}
      have hIeq : I = {i} := by
        ext x; constructor
        · intro hx
          have := hIsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx hjI
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hiI
      have hAIeq : A \ I = {j} := by
        ext x; simp only [A, hIeq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hxi⟩ => hx.resolve_left hxi, fun h => by subst h; exact ⟨Or.inr rfl, hij.symm⟩⟩
      let eI : ({t // t ∈ I} → J) ≃ J :=
        { toFun := fun η => η ⟨i, hiI⟩
          invFun := fun a _ => a
          left_inv := fun η => by
            ext ⟨t, ht⟩; have ht' : t = i := Finset.mem_singleton.mp (hIeq ▸ ht); subst ht'; rfl
          right_inv := fun _ => rfl }
      let eAI : ({t // t ∈ A \ I} → J) ≃ J :=
        { toFun := fun ξ => ξ ⟨j, Finset.mem_sdiff.mpr ⟨by simp [A], hjI⟩⟩
          invFun := fun b _ => b
          left_inv := fun ξ => by
            ext ⟨t, ht⟩; have ht' : t = j := Finset.mem_singleton.mp (hAIeq ▸ ht); subst ht'; rfl
          right_inv := fun _ => rfl }
      have hcond_eq : ∀ a : J,
          (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
            (O * cliffordShadowOp (R.proj (if hI : i ∈ I then eI.symm a ⟨i, hI⟩
                else if hA : i ∈ A \ I then ξ ⟨i, hA⟩ else j₀)).mat *
              cliffordShadowOp (R.proj (if hI : j ∈ I then eI.symm a ⟨j, hI⟩
                else if hA : j ∈ A \ I then ξ ⟨j, hA⟩ else j₀)).mat).trace) =
          (O * cliffordShadowOp (R.proj a).mat * ρ).trace := by
        intro a
        rw [← Equiv.sum_comp eAI.symm]
        have hjAI : j ∈ A \ I := Finset.mem_sdiff.mpr ⟨by simp [A], hjI⟩
        have hpr : ∀ b : J, subTapeProb p (A \ I) (eAI.symm b) = p.prob b := by
          intro b
          rw [subTapeProb_eq_finset_prod p (A \ I) (eAI.symm b) (fun _ => b) (fun _ => rfl),
            hAIeq, Finset.prod_singleton]
        simp_rw [hpr, hiI, dite_true, hjI, dite_false, hjAI, dite_true]
        calc
          ∑ b : J, (p.prob b : ℂ) * (O * cliffordShadowOp (R.proj a).mat * cliffordShadowOp (R.proj b).mat).trace
              = (O * cliffordShadowOp (R.proj a).mat *
                  (∑ b : J, (p.prob b : ℂ) • cliffordShadowOp (R.proj b).mat)).trace := by
                simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          _ = (O * cliffordShadowOp (R.proj a).mat * ρ).trace := by rw [hmean]
      rw [← Equiv.sum_comp eI.symm]
      have hprI : ∀ a : J, subTapeProb p I (eI.symm a) = p.prob a := by
        intro a
        rw [subTapeProb_eq_finset_prod p I (eI.symm a) (fun _ => a) (fun _ => rfl),
          hIeq, Finset.prod_singleton]
      have hrew : (∑ a : J, subTapeProb p I (eI.symm a) * Complex.normSq
          (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
            (O * cliffordShadowOp (R.proj (if hI : i ∈ I then eI.symm a ⟨i, hI⟩
                else if hA : i ∈ A \ I then ξ ⟨i, hA⟩ else j₀)).mat *
              cliffordShadowOp (R.proj (if hI : j ∈ I then eI.symm a ⟨j, hI⟩
                else if hA : j ∈ A \ I then ξ ⟨j, hA⟩ else j₀)).mat).trace)) =
          ∑ a : J, p.prob a * Complex.normSq (O * cliffordShadowOp (R.proj a).mat * ρ).trace :=
        Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) (hprI a) (congrArg Complex.normSq (hcond_eq a))
      refine le_trans (le_of_eq hrew) ?_
      have hstep := factor_list_trace_sq_bound_mixed hD hM
        [.shadow J E R h3 ψ hψ, .proj ψ hψ] (by simp [shadowCount]) (by simp [shadowCount])
      simpa [expectChainTraceSq, shadowCount, p, ρ, hρ, Nat.sub_self, pow_zero, mul_one] using hstep
    · -- I = {j}, A \ I = {i}
      have hIeq : I = {j} := by
        ext x; constructor
        · intro hx
          have := hIsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · exact absurd hx hiI
          · rfl
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hjI
      have hAIeq : A \ I = {i} := by
        ext x; simp only [A, hIeq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hxj⟩ => hx.resolve_right hxj, fun h => by subst h; exact ⟨Or.inl rfl, hij⟩⟩
      let eI : ({t // t ∈ I} → J) ≃ J :=
        { toFun := fun η => η ⟨j, hjI⟩
          invFun := fun b _ => b
          left_inv := fun η => by
            ext ⟨t, ht⟩; have ht' : t = j := Finset.mem_singleton.mp (hIeq ▸ ht); subst ht'; rfl
          right_inv := fun _ => rfl }
      let eAI : ({t // t ∈ A \ I} → J) ≃ J :=
        { toFun := fun ξ => ξ ⟨i, Finset.mem_sdiff.mpr ⟨by simp [A], hiI⟩⟩
          invFun := fun a _ => a
          left_inv := fun ξ => by
            ext ⟨t, ht⟩; have ht' : t = i := Finset.mem_singleton.mp (hAIeq ▸ ht); subst ht'; rfl
          right_inv := fun _ => rfl }
      have hcond_eq : ∀ b : J,
          (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
            (O * cliffordShadowOp (R.proj (if hI : i ∈ I then eI.symm b ⟨i, hI⟩
                else if hA : i ∈ A \ I then ξ ⟨i, hA⟩ else j₀)).mat *
              cliffordShadowOp (R.proj (if hI : j ∈ I then eI.symm b ⟨j, hI⟩
                else if hA : j ∈ A \ I then ξ ⟨j, hA⟩ else j₀)).mat).trace) =
          (O * ρ * cliffordShadowOp (R.proj b).mat).trace := by
        intro b
        rw [← Equiv.sum_comp eAI.symm]
        have hiAI : i ∈ A \ I := Finset.mem_sdiff.mpr ⟨by simp [A], hiI⟩
        have hpr : ∀ a : J, subTapeProb p (A \ I) (eAI.symm a) = p.prob a := by
          intro a
          rw [subTapeProb_eq_finset_prod p (A \ I) (eAI.symm a) (fun _ => a) (fun _ => rfl),
            hAIeq, Finset.prod_singleton]
        simp_rw [hpr, hiI, dite_false, hiAI, dite_true, hjI, dite_true]
        calc
          ∑ a : J, (p.prob a : ℂ) * (O * cliffordShadowOp (R.proj a).mat * cliffordShadowOp (R.proj b).mat).trace
              = (O * (∑ a : J, (p.prob a : ℂ) • cliffordShadowOp (R.proj a).mat) *
                  cliffordShadowOp (R.proj b).mat).trace := by
                simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
                  Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          _ = (O * ρ * cliffordShadowOp (R.proj b).mat).trace := by rw [hmean]
      rw [← Equiv.sum_comp eI.symm]
      have hprI : ∀ b : J, subTapeProb p I (eI.symm b) = p.prob b := by
        intro b
        rw [subTapeProb_eq_finset_prod p I (eI.symm b) (fun _ => b) (fun _ => rfl),
          hIeq, Finset.prod_singleton]
      have hrew : (∑ b : J, subTapeProb p I (eI.symm b) * Complex.normSq
          (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
            (O * cliffordShadowOp (R.proj (if hI : i ∈ I then eI.symm b ⟨i, hI⟩
                else if hA : i ∈ A \ I then ξ ⟨i, hA⟩ else j₀)).mat *
              cliffordShadowOp (R.proj (if hI : j ∈ I then eI.symm b ⟨j, hI⟩
                else if hA : j ∈ A \ I then ξ ⟨j, hA⟩ else j₀)).mat).trace)) =
          ∑ b : J, p.prob b * Complex.normSq (O * ρ * cliffordShadowOp (R.proj b).mat).trace :=
        Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hprI b) (congrArg Complex.normSq (hcond_eq b))
      refine le_trans (le_of_eq hrew) ?_
      have hstep := factor_list_trace_sq_bound_mixed hD hM
        [.proj ψ hψ, .shadow J E R h3 ψ hψ] (by simp [shadowCount]) (by simp [shadowCount])
      simpa [expectChainTraceSq, shadowCount, p, ρ, hρ, Nat.sub_self, pow_zero, mul_one] using hstep
  · intro hc2
    -- I = {i, j}, A \ I = ∅
    have hIeq : I = A := Finset.eq_of_subset_of_card_le hIsub (by rw [Finset.card_pair hij]; omega)
    have hAIeq : A \ I = ∅ := by rw [hIeq, Finset.sdiff_self]
    have hiI : i ∈ I := hIeq ▸ (by simp [A])
    have hjI : j ∈ I := hIeq ▸ (by simp [A])
    let eI : ({t // t ∈ I} → J) ≃ J × J :=
      { toFun := fun η => (η ⟨i, hiI⟩, η ⟨j, hjI⟩)
        invFun := fun ⟨a, b⟩ t => if t.val = i then a else b
        left_inv := fun η => by
          ext ⟨t, ht⟩
          have htA : t ∈ A := hIeq ▸ ht
          rcases Finset.mem_insert.mp htA with rfl | ht'
          · simp
          · have htj := Finset.mem_singleton.mp ht'; subst htj; simp [hij.symm]
        right_inv := fun ⟨a, b⟩ => by simp [hij.symm] }
    rw [← Equiv.sum_comp eI.symm, Fintype.sum_prod_type]
    have hprI : ∀ a b : J, subTapeProb p I (eI.symm (a, b)) = p.prob a * p.prob b := by
      intro a b
      rw [subTapeProb_eq_finset_prod p I (eI.symm (a, b)) (fun t => if t = i then a else b) (fun _ => rfl),
        hIeq, Finset.prod_pair hij]
      simp [hij.symm]
    have hcond_eq : ∀ a b : J,
        (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
          (O * cliffordShadowOp (R.proj (if hI : i ∈ I then eI.symm (a, b) ⟨i, hI⟩
              else if hA : i ∈ A \ I then ξ ⟨i, hA⟩ else j₀)).mat *
            cliffordShadowOp (R.proj (if hI : j ∈ I then eI.symm (a, b) ⟨j, hI⟩
              else if hA : j ∈ A \ I then ξ ⟨j, hA⟩ else j₀)).mat).trace) =
        (O * cliffordShadowOp (R.proj a).mat * cliffordShadowOp (R.proj b).mat).trace := by
      intro a b
      simp_rw [hiI, dite_true, hjI, dite_true]
      rw [← Finset.sum_mul]
      have h1 : (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
      rw [h1, one_mul]; simp [eI, hij.symm]
    have hrew : (∑ a : J, ∑ b : J, subTapeProb p I (eI.symm (a, b)) * Complex.normSq
        (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
          (O * cliffordShadowOp (R.proj (if hI : i ∈ I then eI.symm (a, b) ⟨i, hI⟩
              else if hA : i ∈ A \ I then ξ ⟨i, hA⟩ else j₀)).mat *
            cliffordShadowOp (R.proj (if hI : j ∈ I then eI.symm (a, b) ⟨j, hI⟩
              else if hA : j ∈ A \ I then ξ ⟨j, hA⟩ else j₀)).mat).trace)) =
        ∑ a : J, ∑ b : J, p.prob a * p.prob b *
          Complex.normSq (O * cliffordShadowOp (R.proj a).mat * cliffordShadowOp (R.proj b).mat).trace :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        congrArg₂ (· * ·) (hprI a b) (congrArg Complex.normSq (hcond_eq a b))
    refine le_trans (le_of_eq hrew) ?_
    have hstep := factor_list_trace_sq_bound_general hD
      [.shadow J E R h3 ψ hψ, .shadow J E R h3 ψ hψ] O (by simp [shadowCount])
    simp only [expectChainTraceSq, shadowCount, Nat.zero_add, Nat.add_sub_cancel, pow_one] at hstep
    have hstep' : (∑ a : J, p.prob a * ∑ b : J, p.prob b *
        Complex.normSq (O * cliffordShadowOp (R.proj a).mat * cliffordShadowOp (R.proj b).mat).trace) ≤
        4 * (3 * (D : ℝ)) * hsNormSq O := hstep
    have hre : (∑ a : J, ∑ b : J, p.prob a * p.prob b *
        Complex.normSq (O * cliffordShadowOp (R.proj a).mat * cliffordShadowOp (R.proj b).mat).trace) =
        ∑ a : J, p.prob a * ∑ b : J, p.prob b *
          Complex.normSq (O * cliffordShadowOp (R.proj a).mat * cliffordShadowOp (R.proj b).mat).trace := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hre]; linarith

/-- **Eqs. (25)–(26) & Appendix D.4 Eq. (D25) (Order `m = 2` Linear U-Statistic Unbiasedness & Variance)**:
For EVERY weighted 3-design `R`, EVERY pure state `ρ = |ψ⟩⟨ψ|`, EVERY `n ≥ 2`, and EVERY observable `O`
with `OpNormSqBound O M2` and `hsNormSq O ≤ B`:
1. `𝔼[linearU2Est] = (O * ρ).trace.re` (unbiased!);
2. `Var[linearU2Est] ≤ 16 * M2 / n + 48 * D * B / n²`. -/
theorem linearU2_unbiased_and_variance {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D) (hn : 2 ≤ n)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (O : Operator D) {M2 B : ℝ}
    (hM : OpNormSqBound O M2) (hB : hsNormSq O ≤ B) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let law := shadowTapeLaw E ρ hρ n
    law.expect (linearU2Est R O) = (O * ρ).trace.re ∧
    law.variance (linearU2Est R O) ≤ 32 * M2 / (n : ℝ) + 48 * (D : ℝ) * B / ((n : ℝ) ^ 2) := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  let law := shadowTapeLaw E ρ hρ n
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have hJne : Nonempty J := by
    by_contra hemp
    have : IsEmpty J := not_nonempty_iff.mp hemp
    have h1 := p.sum_one
    simp at h1
  obtain ⟨j₀⟩ := hJne
  let μ : ℂ := (O * ρ).trace
  let S2 := distinctPairs n
  have hS2_pos : 0 < S2.card := by
    rw [card_distinctPairs]; exact Nat.mul_pos (by omega) (by omega)
  have hS2_ne : (S2.card : ℂ) ≠ 0 := by exact_mod_cast hS2_pos.ne'
  let X : Fin n × Fin n → (Fin n → J) → ℂ := fun q ω =>
    (O * cliffordShadowOp (R.proj (ω q.1)).mat * cliffordShadowOp (R.proj (ω q.2)).mat).trace
  let U : (Fin n → J) → ℂ := fun ω => ((S2.card : ℂ)⁻¹) * ∑ q ∈ S2, X q ω
  have hXmean : ∀ q ∈ S2, (∑ ω : Fin n → J, (law.prob ω : ℂ) * X q ω) = μ := fun q hq =>
    pair_shadow_expect hD R h2 hψ O (Finset.mem_filter.mp hq).2
  have hUmean : (∑ ω : Fin n → J, (law.prob ω : ℂ) * U ω) = μ := by
    simp only [U]
    calc
      ∑ ω : Fin n → J, (law.prob ω : ℂ) * (((S2.card : ℂ)⁻¹) * ∑ q ∈ S2, X q ω)
          = ((S2.card : ℂ)⁻¹) * ∑ q ∈ S2, ∑ ω : Fin n → J, (law.prob ω : ℂ) * X q ω := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun ω _ => by ring
      _ = ((S2.card : ℂ)⁻¹) * ∑ _q ∈ S2, μ := by
            congr 1; exact Finset.sum_congr rfl hXmean
      _ = μ := by simp [hS2_ne]
  have hvar0 := finDist_variance_re_le law U μ hUmean
  refine ⟨hvar0.1, ?_⟩
  -- Expand 𝔼[|U - μ|²] = (1 / |S2|²) ∑_{q₁, q₂ ∈ S2} Cov(X q₁, X q₂)
  have hU_sub : ∀ ω, U ω - μ = ((S2.card : ℂ)⁻¹) * ∑ q ∈ S2, (X q ω - μ) := by
    intro ω
    simp only [U, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hS2_ne, one_mul]
  have hexp_var : (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))).re =
      (1 / ((S2.card : ℝ) ^ 2)) *
        ∑ q₁ ∈ S2, ∑ q₂ ∈ S2,
          (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re := by
    have hC : (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))) =
        ((1 / ((S2.card : ℝ) ^ 2) : ℝ) : ℂ) *
          ∑ q₁ ∈ S2, ∑ q₂ ∈ S2,
            ∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ)) := by
      have hterm : ∀ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ)) =
          ((1 / ((S2.card : ℝ) ^ 2) : ℝ) : ℂ) *
            ∑ q₁ ∈ S2, ∑ q₂ ∈ S2, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ)) := by
        intro ω
        rw [hU_sub ω, star_mul', star_sum]
        have hst : star ((S2.card : ℂ)⁻¹) = (S2.card : ℂ)⁻¹ := by
          rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
        have hinv2 : ((1 / ((S2.card : ℝ) ^ 2) : ℝ) : ℂ) = (S2.card : ℂ)⁻¹ * (S2.card : ℂ)⁻¹ := by
          push_cast; rw [one_div, sq, mul_inv]
        rw [hst]
        calc
          (law.prob ω : ℂ) * (((S2.card : ℂ)⁻¹ * ∑ q ∈ S2, (X q ω - μ)) *
              ((S2.card : ℂ)⁻¹ * ∑ q ∈ S2, star (X q ω - μ)))
              = ((S2.card : ℂ)⁻¹ * (S2.card : ℂ)⁻¹) *
                  ((law.prob ω : ℂ) * ((∑ q ∈ S2, (X q ω - μ)) * (∑ q ∈ S2, star (X q ω - μ)))) := by ring
          _ = ((1 / ((S2.card : ℝ) ^ 2) : ℝ) : ℂ) *
                ∑ q₁ ∈ S2, ∑ q₂ ∈ S2, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ)) := by
              rw [← hinv2]; congr 1
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      exact Finset.sum_comm
    rw [hC, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun q₁ _ => Complex.re_sum _ _
  -- Bound each pair (q₁, q₂) by overlap size |{q₁.1, q₁.2} ∩ {q₂.1, q₂.2}| ∈ {0, 1, 2}
  have hcov_bound : ∀ q₁ ∈ S2, ∀ q₂ ∈ S2,
      let c := (({q₁.1, q₁.2} : Finset (Fin n)) ∩ {q₂.1, q₂.2}).card
      (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re ≤
        if c = 0 then 0 else if c = 1 then 4 * M2 else 12 * (D : ℝ) * B := by
    intro q₁ hq₁ q₂ hq₂
    dsimp only
    let A₁ : Finset (Fin n) := {q₁.1, q₁.2}
    let A₂ : Finset (Fin n) := {q₂.1, q₂.2}
    have hdep1 : ∀ ω₁ ω₂, (∀ t ∈ A₁, ω₁ t = ω₂ t) → X q₁ ω₁ = X q₁ ω₂ := fun ω₁ ω₂ h => by
      simp [X, h q₁.1 (by simp [A₁]), h q₁.2 (by simp [A₁])]
    have hdep2 : ∀ ω₁ ω₂, (∀ t ∈ A₂, ω₁ t = ω₂ t) → X q₂ ω₁ = X q₂ ω₂ := fun ω₁ ω₂ h => by
      simp [X, h q₂.1 (by simp [A₂]), h q₂.2 (by simp [A₂])]
    have hcov := tape_cov_re_le_cond p j₀ A₁ A₂ (X q₁) (X q₂) μ hdep1 hdep2 (hXmean q₁ hq₁) (hXmean q₂ hq₂)
    have hne1 : q₁.1 ≠ q₁.2 := (Finset.mem_filter.mp hq₁).2
    have hne2 : q₂.1 ≠ q₂.2 := (Finset.mem_filter.mp hq₂).2
    change (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re ≤
      if (A₁ ∩ A₂).card = 0 then 0 else if (A₁ ∩ A₂).card = 1 then 4 * M2 else 12 * (D : ℝ) * B
    by_cases hc0 : (A₁ ∩ A₂).card = 0
    · simp only [hc0, ite_true]
      have hemp : A₁ ∩ A₂ = ∅ := Finset.card_eq_zero.mp hc0
      have hz := hcov.1 hemp
      change (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * _).re ≤ 0
      rw [hz]; simp
    · simp only [hc0, ite_false]
      by_cases hc1 : (A₁ ∩ A₂).card = 1
      · simp only [hc1, ite_true]
        have hb1 := (pair_cond_second_moment_le hD R h3 hψ O hM j₀ hne1 (A₁ ∩ A₂) Finset.inter_subset_left).1 hc1
        have hb2 := (pair_cond_second_moment_le hD R h3 hψ O hM j₀ hne2 (A₁ ∩ A₂) Finset.inter_subset_right).1 hc1
        have hmin : min M2 (hsNormSq O) ≤ M2 := min_le_left _ _
        calc
          (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re
              ≤ _ := hcov.2
          _ ≤ (4 * min M2 (hsNormSq O) + 4 * min M2 (hsNormSq O)) / 2 := by linarith
          _ ≤ 4 * M2 := by linarith
      · simp only [hc1, ite_false]
        have hc2 : (A₁ ∩ A₂).card = 2 := by
          have hle : (A₁ ∩ A₂).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
          rw [Finset.card_pair hne1] at hle; omega
        have hb1 := (pair_cond_second_moment_le hD R h3 hψ O hM j₀ hne1 (A₁ ∩ A₂) Finset.inter_subset_left).2 hc2
        have hb2 := (pair_cond_second_moment_le hD R h3 hψ O hM j₀ hne2 (A₁ ∩ A₂) Finset.inter_subset_right).2 hc2
        calc
          (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re
              ≤ _ := hcov.2
          _ ≤ (12 * (D : ℝ) * hsNormSq O + 12 * (D : ℝ) * hsNormSq O) / 2 := by linarith
          _ ≤ 12 * (D : ℝ) * B := by nlinarith [hsNormSq_nonneg O]
  -- Count pairs q₂ ∈ S2 with overlap 1 (≤ 4 * (n - 1)) and overlap 2 (≤ 2) for each fixed q₁
  have hM2_nn : 0 ≤ M2 := by
    have h1 := hM.1 ψ
    rw [ketNormSq_unit hψ, mul_one] at h1
    exact (ketNormSq_nonneg _).trans h1
  have hB_nn : 0 ≤ B := (hsNormSq_nonneg O).trans hB
  have hper_q1 : ∀ q₁ ∈ S2,
      (∑ q₂ ∈ S2, (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re) ≤
        4 * (n : ℝ) * (4 * M2) + 2 * (12 * (D : ℝ) * B) := by
    intro q₁ hq₁
    let A₁ : Finset (Fin n) := {q₁.1, q₁.2}
    have hne1 : q₁.1 ≠ q₁.2 := (Finset.mem_filter.mp hq₁).2
    let P1 := S2.filter fun q₂ => (A₁ ∩ {q₂.1, q₂.2}).card = 1
    let P2 := S2.filter fun q₂ => (A₁ ∩ {q₂.1, q₂.2}).card = 2
    have hP1_card : P1.card ≤ 4 * n := by
      have hsub : P1 ⊆ (A₁ ×ˢ (Finset.univ : Finset (Fin n))) ∪ ((Finset.univ : Finset (Fin n)) ×ˢ A₁) := by
        intro q₂ hq₂
        have hc := (Finset.mem_filter.mp hq₂).2
        rcases Finset.card_pos.mp (by omega : 0 < (A₁ ∩ {q₂.1, q₂.2}).card) with ⟨x, hx⟩
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxq⟩
        rcases Finset.mem_insert.mp hxq with rfl | hxq'
        · exact Finset.mem_union_left _ (by simp [hxA])
        · have hxq'' := Finset.mem_singleton.mp hxq'; subst hxq''
          exact Finset.mem_union_right _ (by simp [hxA])
      calc
        P1.card ≤ ((A₁ ×ˢ (Finset.univ : Finset (Fin n))) ∪ ((Finset.univ : Finset (Fin n)) ×ˢ A₁)).card :=
          Finset.card_le_card hsub
        _ ≤ (A₁ ×ˢ (Finset.univ : Finset (Fin n))).card + ((Finset.univ : Finset (Fin n)) ×ˢ A₁).card :=
          Finset.card_union_le _ _
        _ = 4 * n := by simp [A₁, Finset.card_product, Finset.card_pair hne1]; ring
    have hP2_card : P2.card ≤ 2 := by
      have hsub : P2 ⊆ ({(q₁.1, q₁.2), (q₁.2, q₁.1)} : Finset (Fin n × Fin n)) := by
        intro q₂ hq₂
        have hmem := (Finset.mem_filter.mp hq₂).1
        have hc := (Finset.mem_filter.mp hq₂).2
        have hne2 : q₂.1 ≠ q₂.2 := (Finset.mem_filter.mp hmem).2
        have heq : A₁ ∩ {q₂.1, q₂.2} = {q₂.1, q₂.2} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair hne2]; omega)
        have hsubA : ({q₂.1, q₂.2} : Finset (Fin n)) ⊆ A₁ := by rw [← heq]; exact Finset.inter_subset_left
        have h1 : q₂.1 ∈ A₁ := hsubA (by simp)
        have h2 : q₂.2 ∈ A₁ := hsubA (by simp)
        simp only [A₁, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne2
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) hne2
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc
      ∑ q₂ ∈ S2, (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re
          ≤ ∑ q₂ ∈ S2, (if (A₁ ∩ {q₂.1, q₂.2}).card = 0 then (0 : ℝ)
              else if (A₁ ∩ {q₂.1, q₂.2}).card = 1 then 4 * M2 else 12 * (D : ℝ) * B) :=
            Finset.sum_le_sum fun q₂ hq₂ => hcov_bound q₁ hq₁ q₂ hq₂
      _ ≤ (∑ _q₂ ∈ P1, (4 * M2)) + (∑ _q₂ ∈ P2, (12 * (D : ℝ) * B)) := by
            have hpt : ∀ q₂ ∈ S2,
                (if (A₁ ∩ {q₂.1, q₂.2}).card = 0 then (0 : ℝ)
                  else if (A₁ ∩ {q₂.1, q₂.2}).card = 1 then 4 * M2 else 12 * (D : ℝ) * B) ≤
                (if q₂ ∈ P1 then 4 * M2 else 0) + (if q₂ ∈ P2 then 12 * (D : ℝ) * B else 0) := by
              intro q₂ hq₂
              by_cases hc0 : (A₁ ∩ {q₂.1, q₂.2}).card = 0
              · simp only [hc0, ite_true]
                have h1nn : 0 ≤ (if q₂ ∈ P1 then 4 * M2 else 0) := by split_ifs <;> positivity
                have h2nn : 0 ≤ (if q₂ ∈ P2 then 12 * (D : ℝ) * B else 0) := by split_ifs <;> positivity
                linarith
              · by_cases hc1 : (A₁ ∩ {q₂.1, q₂.2}).card = 1
                · have hm1 : q₂ ∈ P1 := Finset.mem_filter.mpr ⟨hq₂, hc1⟩
                  simp only [hc0, ite_false]
                  simp only [hc1, hm1, ite_true]
                  have h2nn : 0 ≤ (if q₂ ∈ P2 then 12 * (D : ℝ) * B else 0) := by split_ifs <;> positivity
                  linarith
                · have hc2 : (A₁ ∩ {q₂.1, q₂.2}).card = 2 := by
                    have hle : (A₁ ∩ {q₂.1, q₂.2}).card ≤ A₁.card :=
                      Finset.card_le_card Finset.inter_subset_left
                    rw [Finset.card_pair hne1] at hle; omega
                  have hm2 : q₂ ∈ P2 := Finset.mem_filter.mpr ⟨hq₂, hc2⟩
                  simp only [hc0, hc1, ite_false]
                  simp only [hm2, ite_true]
                  have h1nn : 0 ≤ (if q₂ ∈ P1 then 4 * M2 else 0) := by split_ifs <;> positivity
                  linarith
            calc
              _ ≤ ∑ q₂ ∈ S2, ((if q₂ ∈ P1 then 4 * M2 else 0) + (if q₂ ∈ P2 then 12 * (D : ℝ) * B else 0)) :=
                Finset.sum_le_sum hpt
              _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
                  Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                  Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      _ = (P1.card : ℝ) * (4 * M2) + (P2.card : ℝ) * (12 * (D : ℝ) * B) := by simp
      _ ≤ 4 * (n : ℝ) * (4 * M2) + 2 * (12 * (D : ℝ) * B) := by
            have h1 : (P1.card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hP1_card
            have h2' : (P2.card : ℝ) ≤ 2 := by exact_mod_cast hP2_card
            have hDB : 0 ≤ (D : ℝ) * B := mul_nonneg (Nat.cast_nonneg D) hB_nn
            nlinarith
  -- Finish algebraic bound using n ≥ 2 ⇒ 2 * (n * (n - 1)) ≥ n^2
  have hS2_ge : (n : ℝ) ^ 2 ≤ 2 * (S2.card : ℝ) := by
    rw [card_distinctPairs]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by push_cast [hsub]; rfl
    rw [hcast]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS2r : (0 : ℝ) < (S2.card : ℝ) := by exact_mod_cast hS2_pos
  calc
    law.variance (linearU2Est R O)
        ≤ (1 / ((S2.card : ℝ) ^ 2)) *
            ∑ q₁ ∈ S2, ∑ q₂ ∈ S2,
              (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X q₁ ω - μ) * star (X q₂ ω - μ))).re := by
          rw [← hexp_var]; exact hvar0.2
    _ ≤ (1 / ((S2.card : ℝ) ^ 2)) *
          ∑ _q₁ ∈ S2, (4 * (n : ℝ) * (4 * M2) + 2 * (12 * (D : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_q1) (by positivity)
    _ = (16 * (n : ℝ) * M2 + 24 * (D : ℝ) * B) / (S2.card : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hS2r.ne']; ring
    _ ≤ (16 * (n : ℝ) * M2 + 24 * (D : ℝ) * B) / ((n : ℝ) ^ 2 / 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith
    _ = 32 * M2 / (n : ℝ) + 48 * (D : ℝ) * B / ((n : ℝ) ^ 2) := by
          field_simp [hnr.ne']; ring

/-! ## Section 5: Universal `Nodup`-List Conditional Engine, `m = 3` Linear & `m = 1, 3` Bilinear U-Statistics -/

/-- Single conditional factor: keeps `cliffordShadowOp (R.proj (η u))` when `u ∈ I`, and replaces
any integrated-out shadow `u ∉ I` by the pure state `ρ`. -/
def condFactor {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (ρ : Operator D) (I : Finset (Fin n))
    (η : {t // t ∈ I} → J) (u : Fin n) : Operator D :=
  if hu : u ∈ I then cliffordShadowOp (R.proj (η ⟨u, hu⟩)).mat else ρ

/-- Product of `condFactor` along a list of tape indices. -/
def condProd {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (ρ : Operator D) (I : Finset (Fin n))
    (η : {t // t ∈ I} → J) : List (Fin n) → Operator D
  | [] => 1
  | u :: us => condFactor R ρ I η u * condProd R ρ I η us

/-- Product of raw classical shadows along a list of tape indices. -/
def rawShadowProd {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (ω : Fin n → J) : List (Fin n) → Operator D
  | [] => 1
  | u :: us => cliffordShadowOp (R.proj (ω u)).mat * rawShadowProd R ω us

/-- `FactorStep` list corresponding to keeping shadows in `I` and projecting others to `ψ`. -/
def stepListOf {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (h3 : IsWeighted3Design R) {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ)
    (I : Finset (Fin n)) : List (Fin n) → List (FactorStep D)
  | [] => []
  | u :: us =>
      (if u ∈ I then FactorStep.shadow J E R h3 ψ hψ else FactorStep.proj ψ hψ) ::
        stepListOf R h3 hψ I us

private theorem length_stepListOf {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (h3 : IsWeighted3Design R) {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ)
    (I : Finset (Fin n)) (us : List (Fin n)) :
    (stepListOf R h3 hψ I us).length = us.length := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [stepListOf, ih]

private theorem shadowCount_stepListOf {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (h3 : IsWeighted3Design R) {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ)
    (I : Finset (Fin n)) :
    ∀ (us : List (Fin n)), us.Nodup → I ⊆ us.toFinset →
      shadowCount (stepListOf R h3 hψ I us) = I.card
  | [], _, hsub => by
      have hemp : I = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [stepListOf, shadowCount, hemp]
  | u :: us, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hu_not, hnd'⟩
      by_cases hu : u ∈ I
      · have hsub' : I.erase u ⊆ us.toFinset := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxu, hxI⟩
          have hx' := hsub hxI
          simp only [List.toFinset_cons, Finset.mem_insert] at hx'
          exact hx'.resolve_left hxu
        have hstep_eq : stepListOf R h3 hψ I us = stepListOf R h3 hψ (I.erase u) us := by
          have : ∀ v ∈ us, (v ∈ I ↔ v ∈ I.erase u) := fun v hv => by
            have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
            simp [Finset.mem_erase, hvu]
          clear hu_not hsub hsub' hnd' hu
          induction us with
          | nil => rfl
          | cons v vs ih =>
              simp only [stepListOf]
              have hv := this v (by simp)
              rw [if_congr hv rfl rfl, ih (fun w hw => this w (by simp [hw]))]
        simp only [stepListOf, hu, ite_true, shadowCount, hstep_eq]
        rw [shadowCount_stepListOf R h3 hψ (I.erase u) us hnd' hsub',
          Finset.card_erase_add_one hu]
      · have hsub' : I ⊆ us.toFinset := by
          intro x hxI
          have hx' := hsub hxI
          simp only [List.toFinset_cons, Finset.mem_insert] at hx'
          exact hx'.resolve_left (fun h => hu (h ▸ hxI))
        simp only [stepListOf, hu, ite_false, shadowCount]
        exact shadowCount_stepListOf R h3 hψ I us hnd' hsub'

-- Peel a single element `u ∈ S` off `subTapeProb p S`!
private theorem subTape_sum_insert {J : Type} [Fintype J] (p : FinDist J) {n : ℕ}
    {u : Fin n} {S : Finset (Fin n)} (hu : u ∉ S)
    {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : ({t // t ∈ insert u S} → J) → M) :
    (∑ η : {t // t ∈ insert u S} → J, subTapeProb p (insert u S) η • f η) =
      ∑ a : J, p.prob a • ∑ η' : {t // t ∈ S} → J, subTapeProb p S η' •
        f (fun t => if ht : t.val = u then a else η' ⟨t.val, (Finset.mem_insert.mp t.prop).resolve_left ht⟩) := by
  let e : ({t // t ∈ insert u S} → J) ≃ J × ({t // t ∈ S} → J) :=
    { toFun := fun η => (η ⟨u, Finset.mem_insert_self u S⟩,
        fun t => η ⟨t.val, Finset.mem_insert_of_mem t.prop⟩)
      invFun := fun ⟨a, η'⟩ t =>
        if ht : t.val = u then a else η' ⟨t.val, (Finset.mem_insert.mp t.prop).resolve_left ht⟩
      left_inv := fun η => by
        ext ⟨t, ht⟩
        by_cases htu : t = u
        · subst htu; simp
        · simp [htu]
      right_inv := fun ⟨a, η'⟩ => by
        refine Prod.ext (by simp) ?_
        ext ⟨t, ht⟩
        have htu : t ≠ u := fun h => hu (h ▸ ht)
        simp [htu] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun η' _ => ?_
  have hpr : subTapeProb p (insert u S) (e.symm (a, η')) = p.prob a * subTapeProb p S η' := by
    let fext : Fin n → J := fun t => if h : t ∈ insert u S then e.symm (a, η') ⟨t, h⟩ else a
    rw [subTapeProb_eq_finset_prod p (insert u S) (e.symm (a, η')) fext (fun t => by
          dsimp only [fext]; simp [t.prop]),
      Finset.prod_insert hu]
    congr 1
    · simp [fext, e]
    · exact (subTapeProb_eq_finset_prod p S η' fext (fun t => by
        have htu : t.val ≠ u := fun h => hu (h ▸ t.prop)
        dsimp only [fext]; simp [e, Finset.mem_insert_of_mem t.prop, htu])).symm
  rw [hpr, mul_smul]; rfl

/-- Complex-scalar specialization of `subTape_sum_insert`. -/
private theorem subTape_sum_insert_complex {J : Type} [Fintype J] (p : FinDist J) {n : ℕ}
    {u : Fin n} {S : Finset (Fin n)} (hu : u ∉ S)
    {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : ({t // t ∈ insert u S} → J) → M) :
    (∑ η : {t // t ∈ insert u S} → J, (subTapeProb p (insert u S) η : ℂ) • f η) =
      ∑ a : J, (p.prob a : ℂ) • ∑ η' : {t // t ∈ S} → J, (subTapeProb p S η' : ℂ) •
        f (fun t => if ht : t.val = u then a else η' ⟨t.val, (Finset.mem_insert.mp t.prop).resolve_left ht⟩) :=
  @subTape_sum_insert J _ p n u S hu M _ (Module.compHom M (algebraMap ℝ ℂ)) f

private theorem rawShadowProd_congr {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) {ω₁ ω₂ : Fin n → J} {us : List (Fin n)}
    (h : ∀ v ∈ us, ω₁ v = ω₂ v) :
    rawShadowProd R ω₁ us = rawShadowProd R ω₂ us := by
  induction us with
  | nil => rfl
  | cons v vs ih =>
      simp only [rawShadowProd, h v (by simp)]
      rw [ih (fun w hw => h w (by simp [hw]))]

private theorem condProd_congr {J : Type} [Fintype J] {D n : ℕ} {E : FinitePOVM J D}
    (R : RankOneDecomp E) (ρ : Operator D) {I₁ I₂ : Finset (Fin n)}
    {η₁ : {t // t ∈ I₁} → J} {η₂ : {t // t ∈ I₂} → J} {us : List (Fin n)}
    (h : ∀ v ∈ us, condFactor R ρ I₁ η₁ v = condFactor R ρ I₂ η₂ v) :
    condProd R ρ I₁ η₁ us = condProd R ρ I₂ η₂ us := by
  induction us with
  | nil => rfl
  | cons v vs ih =>
      simp only [condProd, h v (by simp)]
      rw [ih (fun w hw => h w (by simp [hw]))]

/-- Conditional expectation of ANY `Nodup` list of classical shadows given `η` on `I ⊆ us.toFinset`
replaces every coordinate `u ∉ I` by `ρ` (`condProd`)! -/
theorem cond_expect_nodup_shadowProd {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h2 : IsWeighted2Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (j₀ : J) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let p := povmRecordLaw E ρ hρ
    ∀ (us : List (Fin n)) (_hnd : us.Nodup) (I : Finset (Fin n)) (_hsub : I ⊆ us.toFinset)
      (η : {t // t ∈ I} → J),
      (∑ ξ : {t // t ∈ us.toFinset \ I} → J, ((subTapeProb p (us.toFinset \ I) ξ : ℝ) : ℂ) •
        rawShadowProd R (fun t => if hI : t ∈ I then η ⟨t, hI⟩
          else if hA : t ∈ us.toFinset \ I then ξ ⟨t, hA⟩ else j₀) us) =
      condProd R ρ I η us := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  have hmean := shadow_mean_eq hD R h2 hρ
  intro us
  induction us with
  | nil =>
      intro _ I hsub η
      have hsum1 : (∑ ξ : {t // t ∈ ([] : List (Fin n)).toFinset \ I} → J,
          ((subTapeProb p (([] : List (Fin n)).toFinset \ I) ξ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
      simp only [rawShadowProd, condProd]
      rw [← Finset.sum_smul, hsum1, one_smul]
  | cons u us ih =>
      intro hnd I hsub η
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hu_not, hnd'⟩
      have hu_not_fin : u ∉ us.toFinset := by simpa using hu_not
      by_cases huI : u ∈ I
      · -- u ∈ I: u ∉ (u :: us).toFinset \ I, so the sdiff equals us.toFinset \ (I.erase u)!
        have hsdiff_eq : (u :: us).toFinset \ I = us.toFinset \ (I.erase u) := by
          ext x
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hx, hxI⟩
            · exact absurd huI hxI
            · exact ⟨hx, fun ⟨_, h⟩ => hxI h⟩
          · rintro ⟨hx, h⟩
            exact ⟨Or.inr hx, fun hxI => h ⟨fun hxu => hu_not_fin (hxu ▸ hx), hxI⟩⟩
        have hsub' : I.erase u ⊆ us.toFinset := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxu, hxI⟩
          have := hsub hxI
          simp only [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left hxu
        let η' : {t // t ∈ I.erase u} → J := fun t => η ⟨t.val, (Finset.mem_erase.mp t.prop).2⟩
        have hcp : condProd R ρ I η us = condProd R ρ (I.erase u) η' us :=
          condProd_congr R ρ fun v hv => by
            have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
            by_cases hvI : v ∈ I
            · have hvI' : v ∈ I.erase u := Finset.mem_erase.mpr ⟨hvu, hvI⟩
              simp [condFactor, hvI, hvI', η']
            · have hvI' : v ∉ I.erase u := fun h => hvI (Finset.mem_erase.mp h).2
              simp [condFactor, hvI, hvI']
        -- Reindex ξ along hsdiff_eq
        let eS : ({t // t ∈ (u :: us).toFinset \ I} → J) ≃ ({t // t ∈ us.toFinset \ (I.erase u)} → J) :=
          Equiv.arrowCongr (Equiv.subtypeEquivRight fun t => by rw [hsdiff_eq]) (Equiv.refl J)
        rw [← Equiv.sum_comp eS.symm]
        have hpr : ∀ ξ', subTapeProb p ((u :: us).toFinset \ I) (eS.symm ξ') =
            subTapeProb p (us.toFinset \ (I.erase u)) ξ' := fun ξ' =>
          subTapeProb_congr_set p hsdiff_eq (eS.symm ξ') ξ' (fun t ht => by
            dsimp [eS]; congr 1)
        have hraw_eq : ∀ ξ',
            rawShadowProd R (fun t => if hI : t ∈ I then η ⟨t, hI⟩
              else if hA : t ∈ (u :: us).toFinset \ I then eS.symm ξ' ⟨t, hA⟩ else j₀) us =
            rawShadowProd R (fun t => if hI : t ∈ I.erase u then η' ⟨t, hI⟩
              else if hA : t ∈ us.toFinset \ (I.erase u) then ξ' ⟨t, hA⟩ else j₀) us := fun ξ' =>
          rawShadowProd_congr R fun v hv => by
            have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
            by_cases hvI : v ∈ I
            · have hvI' : v ∈ I.erase u := Finset.mem_erase.mpr ⟨hvu, hvI⟩
              simp [hvI, hvI', η']
            · have hvI' : v ∉ I.erase u := fun h => hvI (Finset.mem_erase.mp h).2
              have hvA' : v ∈ us.toFinset \ (I.erase u) := Finset.mem_sdiff.mpr ⟨by simpa using hv, hvI'⟩
              have hvA : v ∈ (u :: us).toFinset \ I := hsdiff_eq.symm ▸ hvA'
              simp only [hvI, hvI', dite_false, hvA, hvA', dite_true]
              dsimp [eS]; congr 1
        simp only [rawShadowProd, condProd, condFactor, huI, dite_true]
        rw [hcp, ← ih hnd' (I.erase u) hsub' η', Matrix.mul_sum]
        refine Finset.sum_congr rfl fun ξ' _ => ?_
        rw [hpr ξ', hraw_eq ξ', Matrix.mul_smul]
      · -- u ∉ I: (u :: us).toFinset \ I = insert u (us.toFinset \ I)!
        have hsub' : I ⊆ us.toFinset := by
          intro x hxI
          have := hsub hxI
          simp only [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left (fun h => huI (h ▸ hxI))
        have hsdiff_eq : (u :: us).toFinset \ I = insert u (us.toFinset \ I) := by
          ext x
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxI⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxI⟩
          · rintro (rfl | ⟨hx, hxI⟩)
            · exact ⟨Or.inl rfl, huI⟩
            · exact ⟨Or.inr hx, hxI⟩
        have hu_not_sdiff : u ∉ us.toFinset \ I := fun h => hu_not_fin (Finset.mem_sdiff.mp h).1
        let eS : ({t // t ∈ (u :: us).toFinset \ I} → J) ≃ ({t // t ∈ insert u (us.toFinset \ I)} → J) :=
          Equiv.arrowCongr (Equiv.subtypeEquivRight fun t => by rw [hsdiff_eq]) (Equiv.refl J)
        rw [← Equiv.sum_comp eS.symm]
        have hpr : ∀ ξ', subTapeProb p ((u :: us).toFinset \ I) (eS.symm ξ') =
            subTapeProb p (insert u (us.toFinset \ I)) ξ' := fun ξ' =>
          subTapeProb_congr_set p hsdiff_eq (eS.symm ξ') ξ' (fun t ht => by
            dsimp [eS]; congr 1)
        have hrew : (∑ ξ' : {t // t ∈ insert u (us.toFinset \ I)} → J,
            ((subTapeProb p ((u :: us).toFinset \ I) (eS.symm ξ') : ℝ) : ℂ) •
              rawShadowProd R (fun t => if hI : t ∈ I then η ⟨t, hI⟩
                else if hA : t ∈ (u :: us).toFinset \ I then eS.symm ξ' ⟨t, hA⟩ else j₀) (u :: us)) =
            ∑ ξ' : {t // t ∈ insert u (us.toFinset \ I)} → J,
              ((subTapeProb p (insert u (us.toFinset \ I)) ξ' : ℝ) : ℂ) •
                (cliffordShadowOp (R.proj (ξ' ⟨u, Finset.mem_insert_self _ _⟩)).mat *
                  rawShadowProd R (fun t => if hI : t ∈ I then η ⟨t, hI⟩
                    else if hA : t ∈ insert u (us.toFinset \ I) then ξ' ⟨t, hA⟩ else j₀) us) := by
          refine Finset.sum_congr rfl fun ξ' _ => ?_
          rw [hpr ξ']
          congr 1
          simp only [rawShadowProd, huI, dite_false]
          have huA : u ∈ (u :: us).toFinset \ I := hsdiff_eq.symm ▸ Finset.mem_insert_self _ _
          simp only [huA, dite_true]
          refine congrArg₂ (· * ·) rfl (rawShadowProd_congr R fun v _ => by
            by_cases hvI : v ∈ I
            · simp [hvI]
            · by_cases hvA : v ∈ insert u (us.toFinset \ I)
              · have hvA' : v ∈ (u :: us).toFinset \ I := hsdiff_eq.symm ▸ hvA
                simp only [hvI, dite_false, hvA, hvA', dite_true]
                dsimp [eS]; congr 1
              · have hvA' : v ∉ (u :: us).toFinset \ I := fun hm => hvA (hsdiff_eq ▸ hm)
                simp only [hvI, hvA, hvA', dite_false])
        rw [hrew, subTape_sum_insert_complex p hu_not_sdiff]
        have hinner : ∀ a : J,
            (∑ ξ'' : {t // t ∈ us.toFinset \ I} → J, ((subTapeProb p (us.toFinset \ I) ξ'' : ℝ) : ℂ) •
              (cliffordShadowOp (R.proj a).mat *
                rawShadowProd R (fun t => if hI : t ∈ I then η ⟨t, hI⟩
                  else if hA : t ∈ insert u (us.toFinset \ I) then
                    (if ht : t = u then a else ξ'' ⟨t, (Finset.mem_insert.mp hA).resolve_left ht⟩)
                  else j₀) us)) =
            cliffordShadowOp (R.proj a).mat * condProd R ρ I η us := by
          intro a
          rw [← ih hnd' I hsub' η, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun ξ'' _ => ?_
          rw [Matrix.mul_smul]
          congr 2
          exact rawShadowProd_congr R fun v hv => by
            have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
            by_cases hvI : v ∈ I
            · simp [hvI]
            · by_cases hvA : v ∈ us.toFinset \ I
              · simp [hvI, hvA, Finset.mem_insert_of_mem hvA, hvu]
              · have hvA' : v ∉ insert u (us.toFinset \ I) := by simp [hvu, hvA]
                simp [hvI, hvA, hvA']
        simp only [dite_true]
        simp_rw [hinner]
        simp only [condProd, condFactor, huI, dite_false]
        calc
          ∑ a : J, (p.prob a : ℂ) • (cliffordShadowOp (R.proj a).mat * condProd R ρ I η us)
              = (∑ a : J, (p.prob a : ℂ) • cliffordShadowOp (R.proj a).mat) * condProd R ρ I η us := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (smul_mul_assoc _ _ _).symm
          _ = ρ * condProd R ρ I η us := by rw [hmean]

private theorem cond_expect_nodup_shadowProd_eq {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h2 : IsWeighted2Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (j₀ : J)
    (us : List (Fin n)) (hnd : us.Nodup) (A I : Finset (Fin n)) (hA : us.toFinset = A) (hsub : I ⊆ A)
    (η : {t // t ∈ I} → J) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let p := povmRecordLaw E ρ hρ
    (∑ ξ : {t // t ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) •
      rawShadowProd R (fun t => if hI : t ∈ I then η ⟨t, hI⟩
        else if hA' : t ∈ A \ I then ξ ⟨t, hA'⟩ else j₀) us) =
    condProd R ρ I η us := by
  subst hA
  exact cond_expect_nodup_shadowProd hD R h2 hψ j₀ us hnd I hsub η

/-- Exact link between `subTapeProb`-expectation of `condProd` and `expectChainTraceSq` (with arbitrary
continuation `tail` — immediately handles BOTH single-tape linear AND two-tape bilinear U-statistics!). -/
theorem subTape_expectChainTraceSq_nodup {J : Type} [Fintype J] {D n : ℕ}
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let p := povmRecordLaw E ρ hρ
    ∀ (us : List (Fin n)) (_hnd : us.Nodup) (I : Finset (Fin n)) (_hsub : I ⊆ us.toFinset)
      (M : Operator D) (tail : List (FactorStep D)),
      (∑ η : {t // t ∈ I} → J, subTapeProb p I η *
        expectChainTraceSq (M * condProd R ρ I η us) tail) =
      expectChainTraceSq M (stepListOf R h3 hψ I us ++ tail) := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  intro us
  induction us with
  | nil =>
      intro _ I hsub M tail
      have hsum1 : (∑ η : {t // t ∈ I} → J, subTapeProb p I η) = 1 := subTapeProb_sum_one p I
      simp only [condProd, Matrix.mul_one, stepListOf, List.nil_append]
      rw [← Finset.sum_mul, hsum1, one_mul]
  | cons u us ih =>
      intro hnd I hsub M tail
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hu_not, hnd'⟩
      by_cases huI : u ∈ I
      · have hIeq : I = insert u (I.erase u) := (Finset.insert_erase huI).symm
        have hu_not_er : u ∉ I.erase u := Finset.notMem_erase u I
        have hsub' : I.erase u ⊆ us.toFinset := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxu, hxI⟩
          have := hsub hxI
          simp only [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left hxu
        have hstep_eq : stepListOf R h3 hψ I us = stepListOf R h3 hψ (I.erase u) us := by
          have : ∀ v ∈ us, (v ∈ I ↔ v ∈ I.erase u) := fun v hv => by
            have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
            simp [Finset.mem_erase, hvu]
          clear ih hu_not hsub hsub' hnd' hIeq huI hu_not_er
          induction us with
          | nil => rfl
          | cons v vs ihv =>
              simp only [stepListOf]
              rw [if_congr (this v (by simp)) rfl rfl, ihv (fun w hw => this w (by simp [hw]))]
        -- Reindex η along hIeq = insert u (I.erase u)
        let eI : ({t // t ∈ I} → J) ≃ ({t // t ∈ insert u (I.erase u)} → J) :=
          Equiv.arrowCongr (Equiv.subtypeEquivRight fun t => by rw [← hIeq]) (Equiv.refl J)
        rw [← Equiv.sum_comp eI.symm]
        have hpr : ∀ η', subTapeProb p I (eI.symm η') = subTapeProb p (insert u (I.erase u)) η' := fun η' =>
          subTapeProb_congr_set p hIeq (eI.symm η') η' (fun t ht => by
            dsimp [eI]; congr 1)
        have hrew : (∑ η' : {t // t ∈ insert u (I.erase u)} → J,
            subTapeProb p I (eI.symm η') * expectChainTraceSq (M * condProd R ρ I (eI.symm η') (u :: us)) tail) =
            ∑ η' : {t // t ∈ insert u (I.erase u)} → J,
              subTapeProb p (insert u (I.erase u)) η' •
                expectChainTraceSq (M * cliffordShadowOp (R.proj (η' ⟨u, Finset.mem_insert_self _ _⟩)).mat *
                  condProd R ρ (I.erase u) (fun t => η' ⟨t.val, Finset.mem_insert_of_mem t.prop⟩) us) tail := by
          refine Finset.sum_congr rfl fun η' _ => ?_
          rw [hpr η', smul_eq_mul]
          congr 2
          simp only [condProd, condFactor, huI, dite_true, ← Matrix.mul_assoc]
          refine congrArg₂ (· * ·) rfl (condProd_congr R ρ fun v hv => by
            have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
            by_cases hvI : v ∈ I
            · have hvI' : v ∈ I.erase u := Finset.mem_erase.mpr ⟨hvu, hvI⟩
              simp only [condFactor, hvI, hvI', dite_true]
              dsimp [eI]; congr 1
            · have hvI' : v ∉ I.erase u := fun h => hvI (Finset.mem_erase.mp h).2
              simp [condFactor, hvI, hvI'])
        rw [hrew, subTape_sum_insert p hu_not_er]
        simp only [stepListOf, huI, ite_true, List.cons_append, expectChainTraceSq, hstep_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_eq_mul]
        congr 1
        rw [← ih hnd' (I.erase u) hsub' (M * cliffordShadowOp (R.proj a).mat) tail]
        refine Finset.sum_congr rfl fun η'' _ => ?_
        rw [smul_eq_mul]
        congr 2
        simp only [dite_true]
        refine congrArg (M * cliffordShadowOp (R.proj a).mat * ·) (condProd_congr R ρ fun v hv => by
          have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
          by_cases hvI : v ∈ I.erase u <;> simp [condFactor, hvI, hvu])
      · -- u ∉ I
        have hsub' : I ⊆ us.toFinset := by
          intro x hxI
          have := hsub hxI
          simp only [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left (fun h => huI (h ▸ hxI))
        simp only [condProd, condFactor, huI, dite_false, ← Matrix.mul_assoc,
          stepListOf, ite_false, List.cons_append, expectChainTraceSq]
        exact ih hnd' I hsub' (M * ρ) tail

/-- **Eqs. (27)–(28) & Appendix D.4 Eq. (D49) (Order `m = 3` Linear U-Statistic Unbiasedness & Variance)**:
For EVERY weighted 3-design `R`, EVERY pure state `ρ = |ψ⟩⟨ψ|`, EVERY `n ≥ 3`, and EVERY observable `O`
with `OpNormSqBound O M2` and `hsNormSq O ≤ B`:
1. `𝔼[linearU3Est] = (O * ρ).trace.re` (unbiased!);
2. `Var[linearU3Est] ≤ 2160 * M2 / n + 6480 * D² * B / n³` (absorbing the intermediate `D / n²` term!). -/
theorem linearU3_unbiased_and_variance {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D) (hn : 3 ≤ n)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (O : Operator D) {M2 B : ℝ}
    (hM : OpNormSqBound O M2) (hB : hsNormSq O ≤ B) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let law := shadowTapeLaw E ρ hρ n
    law.expect (linearU3Est R O) = (O * ρ).trace.re ∧
    law.variance (linearU3Est R O) ≤ 2160 * M2 / (n : ℝ) + 6480 * (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3) := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  let law := shadowTapeLaw E ρ hρ n
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have hJne : Nonempty J := by
    by_contra hemp; have : IsEmpty J := not_nonempty_iff.mp hemp
    have h1 := p.sum_one; simp at h1
  obtain ⟨j₀⟩ := hJne
  let μ : ℂ := (O * ρ).trace
  let S3 := distinctTriples n
  have hS3_pos : 0 < S3.card := by
    rw [card_distinctTriples]
    have h1 : 0 < n := by omega
    have h2' : 0 < n - 1 := by omega
    have h3' : 0 < n - 2 := by omega
    positivity
  have hS3_ne : (S3.card : ℂ) ≠ 0 := by exact_mod_cast hS3_pos.ne'
  let X : Fin n × Fin n × Fin n → (Fin n → J) → ℂ := fun t ω =>
    (O * rawShadowProd R ω [t.1, t.2.1, t.2.2]).trace
  have hXeq : ∀ t ω, X t ω =
      (O * cliffordShadowOp (R.proj (ω t.1)).mat *
        cliffordShadowOp (R.proj (ω t.2.1)).mat *
        cliffordShadowOp (R.proj (ω t.2.2)).mat).trace := fun t ω => by
    simp [X, rawShadowProd, Matrix.mul_assoc]
  let U : (Fin n → J) → ℂ := fun ω => ((S3.card : ℂ)⁻¹) * ∑ t ∈ S3, X t ω
  have hU_re : ∀ ω, (U ω).re = linearU3Est R O ω := fun ω => by
    simp only [U, linearU3Est, hXeq]; rfl
  have hXmean : ∀ t ∈ S3, (∑ ω : Fin n → J, (law.prob ω : ℂ) * X t ω) = μ := fun t ht => by
    have hd := (Finset.mem_filter.mp ht).2
    simp_rw [hXeq]
    exact triple_shadow_expect hD R h2 hψ O hd.1 hd.2.1 hd.2.2
  have hUmean : (∑ ω : Fin n → J, (law.prob ω : ℂ) * U ω) = μ := by
    simp only [U]
    calc
      ∑ ω : Fin n → J, (law.prob ω : ℂ) * (((S3.card : ℂ)⁻¹) * ∑ t ∈ S3, X t ω)
          = ((S3.card : ℂ)⁻¹) * ∑ t ∈ S3, ∑ ω : Fin n → J, (law.prob ω : ℂ) * X t ω := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω _ => by ring
      _ = ((S3.card : ℂ)⁻¹) * ∑ _t ∈ S3, μ := by congr 1; exact Finset.sum_congr rfl hXmean
      _ = μ := by simp [hS3_ne]
  have hvar0 := finDist_variance_re_le law U μ hUmean
  have hEqFun : (fun ω => (U ω).re) = linearU3Est R O := funext hU_re
  rw [hEqFun] at hvar0
  refine ⟨hvar0.1, ?_⟩
  -- Expand complex variance as double sum over S3
  have hU_sub : ∀ ω, U ω - μ = ((S3.card : ℂ)⁻¹) * ∑ t ∈ S3, (X t ω - μ) := by
    intro ω
    simp only [U, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hS3_ne, one_mul]
  have hexp_var : (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))).re =
      (1 / ((S3.card : ℝ) ^ 2)) *
        ∑ t₁ ∈ S3, ∑ t₂ ∈ S3,
          (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re := by
    have hC : (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))) =
        ((1 / ((S3.card : ℝ) ^ 2) : ℝ) : ℂ) *
          ∑ t₁ ∈ S3, ∑ t₂ ∈ S3,
            ∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ)) := by
      have hterm : ∀ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ)) =
          ((1 / ((S3.card : ℝ) ^ 2) : ℝ) : ℂ) *
            ∑ t₁ ∈ S3, ∑ t₂ ∈ S3, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ)) := by
        intro ω
        rw [hU_sub ω, star_mul', star_sum]
        have hst : star ((S3.card : ℂ)⁻¹) = (S3.card : ℂ)⁻¹ := by
          rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
        have hinv2 : ((1 / ((S3.card : ℝ) ^ 2) : ℝ) : ℂ) = (S3.card : ℂ)⁻¹ * (S3.card : ℂ)⁻¹ := by
          push_cast; rw [one_div, sq, mul_inv]
        rw [hst]
        calc
          (law.prob ω : ℂ) * (((S3.card : ℂ)⁻¹ * ∑ t ∈ S3, (X t ω - μ)) *
              ((S3.card : ℂ)⁻¹ * ∑ t ∈ S3, star (X t ω - μ)))
              = ((S3.card : ℂ)⁻¹ * (S3.card : ℂ)⁻¹) *
                  ((law.prob ω : ℂ) * ((∑ t ∈ S3, (X t ω - μ)) * (∑ t ∈ S3, star (X t ω - μ)))) := by ring
          _ = ((1 / ((S3.card : ℝ) ^ 2) : ℝ) : ℂ) *
                ∑ t₁ ∈ S3, ∑ t₂ ∈ S3, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ)) := by
              rw [← hinv2]; congr 1
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hterm]; rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₁ _ => ?_; exact Finset.sum_comm
    rw [hC, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun t₁ _ => Complex.re_sum _ _
  -- Universal conditional second-moment bound for any triple t ∈ S3 and subset I ⊆ {t.1, t.2.1, t.2.2}
  let Meff := min M2 (hsNormSq O)
  have hMeff_nn : 0 ≤ Meff := le_min (by
    have h1 := hM.1 ψ; rw [ketNormSq_unit hψ, mul_one] at h1; exact (ketNormSq_nonneg _).trans h1)
    (hsNormSq_nonneg O)
  have hMeff_M2 : Meff ≤ M2 := min_le_left _ _
  have hMeff_B : Meff ≤ B := (min_le_right _ _).trans hB
  have hcond_triple : ∀ t ∈ S3, ∀ (I : Finset (Fin n)), I ⊆ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) →
      let A : Finset (Fin n) := {t.1, t.2.1, t.2.2}
      let condX : ({u // u ∈ I} → J) → ℂ := fun η =>
        ∑ ξ : {u // u ∈ A \ I} → J, ((subTapeProb p (A \ I) ξ : ℝ) : ℂ) *
          X t (fun u => if hI : u ∈ I then η ⟨u, hI⟩ else if hA : u ∈ A \ I then ξ ⟨u, hA⟩ else j₀)
      (I.card = 1 → (∑ η : {u // u ∈ I} → J, subTapeProb p I η * Complex.normSq (condX η)) ≤ 4 * Meff) ∧
      (I.card = 2 → (∑ η : {u // u ∈ I} → J, subTapeProb p I η * Complex.normSq (condX η)) ≤ 12 * (D : ℝ) * Meff) ∧
      (I.card = 3 → (∑ η : {u // u ∈ I} → J, subTapeProb p I η * Complex.normSq (condX η)) ≤ 36 * (D : ℝ) ^ 2 * B) := by
    intro t ht I hIsub
    dsimp only
    have hd := (Finset.mem_filter.mp ht).2
    have hnd : ([t.1, t.2.1, t.2.2] : List (Fin n)).Nodup := by
      simp [List.nodup_cons, hd.1, hd.2.1, hd.2.2]
    have htf : ([t.1, t.2.1, t.2.2] : List (Fin n)).toFinset = {t.1, t.2.1, t.2.2} := by ext x; simp
    have hcond_eq : ∀ η : {u // u ∈ I} → J,
        (∑ ξ : {u // u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I} → J,
          ((subTapeProb p (({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I) ξ : ℝ) : ℂ) *
            X t (fun u => if hI : u ∈ I then η ⟨u, hI⟩
              else if hA : u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I then ξ ⟨u, hA⟩ else j₀)) =
        (O * condProd R ρ I η [t.1, t.2.1, t.2.2]).trace := by
      intro η
      have hc := cond_expect_nodup_shadowProd_eq hD R h2 hψ j₀ [t.1, t.2.1, t.2.2] hnd
        {t.1, t.2.1, t.2.2} I htf hIsub η
      rw [← hc, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hmom_eq : (∑ η : {u // u ∈ I} → J, subTapeProb p I η *
        Complex.normSq (O * condProd R ρ I η [t.1, t.2.1, t.2.2]).trace) =
        expectChainTraceSq O (stepListOf R h3 hψ I [t.1, t.2.1, t.2.2]) := by
      have h1 := subTape_expectChainTraceSq_nodup R h3 hψ [t.1, t.2.1, t.2.2] hnd I (htf.symm ▸ hIsub) O []
      simpa [expectChainTraceSq, List.append_nil] using h1
    have hsc : shadowCount (stepListOf R h3 hψ I [t.1, t.2.1, t.2.2]) = I.card :=
      shadowCount_stepListOf R h3 hψ I [t.1, t.2.1, t.2.2] hnd (htf.symm ▸ hIsub)
    have hlen : (stepListOf R h3 hψ I [t.1, t.2.1, t.2.2]).length = 3 := by
      rw [length_stepListOf]; rfl
    simp_rw [hcond_eq, hmom_eq]
    refine ⟨fun hc1 => ?_, fun hc2 => ?_, fun hc3 => ?_⟩
    · have hb := factor_list_trace_sq_bound_mixed hD hM (stepListOf R h3 hψ I [t.1, t.2.1, t.2.2])
        (by omega) (by omega)
      rw [hsc, hc1] at hb; simpa [Meff] using hb
    · have hb := factor_list_trace_sq_bound_mixed hD hM (stepListOf R h3 hψ I [t.1, t.2.1, t.2.2])
        (by omega) (by omega)
      rw [hsc, hc2] at hb
      have h12 : 4 * (3 * (D : ℝ)) ^ (2 - 1) * min M2 (hsNormSq O) = 12 * (D : ℝ) * Meff := by
        dsimp only [Meff]; ring
      rwa [h12] at hb
    · have hb := factor_list_trace_sq_bound_general hD (stepListOf R h3 hψ I [t.1, t.2.1, t.2.2]) O (by omega)
      rw [hsc, hc3] at hb
      have h36 : 4 * (3 * (D : ℝ)) ^ (3 - 1) * hsNormSq O = 36 * (D : ℝ) ^ 2 * hsNormSq O := by ring
      rw [h36] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hB (by positivity))
  -- Sum over t₂ ∈ S3 for each fixed t₁ ∈ S3 by partitioning on overlap card ∈ {0, 1, 2, 3}
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS3r : (0 : ℝ) < (S3.card : ℝ) := by exact_mod_cast hS3_pos
  have hper_t1 : ∀ t₁ ∈ S3,
      (∑ t₂ ∈ S3, (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re) / (S3.card : ℝ) ≤
        2160 * M2 / (n : ℝ) + 6480 * (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3) := by
    intro t₁ ht₁
    let A₁ : Finset (Fin n) := {t₁.1, t₁.2.1, t₁.2.2}
    let Q1 := S3.filter fun t₂ => ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card = 1
    let Q2 := S3.filter fun t₂ => ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card = 2
    let Q3 := S3.filter fun t₂ => ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card = 3
    have hterm_le : ∀ t₂ ∈ S3,
        (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re ≤
          (if t₂ ∈ Q1 then 4 * Meff else 0) +
          (if t₂ ∈ Q2 then 12 * (D : ℝ) * Meff else 0) +
          (if t₂ ∈ Q3 then 36 * (D : ℝ) ^ 2 * B else 0) := by
      intro t₂ ht₂
      let A₂ : Finset (Fin n) := {t₂.1, t₂.2.1, t₂.2.2}
      have hdep1 : ∀ ω₁ ω₂, (∀ u ∈ A₁, ω₁ u = ω₂ u) → X t₁ ω₁ = X t₁ ω₂ := fun ω₁ ω₂ h => by
        simp [X, rawShadowProd, h t₁.1 (by simp [A₁]), h t₁.2.1 (by simp [A₁]), h t₁.2.2 (by simp [A₁])]
      have hdep2 : ∀ ω₁ ω₂, (∀ u ∈ A₂, ω₁ u = ω₂ u) → X t₂ ω₁ = X t₂ ω₂ := fun ω₁ ω₂ h => by
        simp [X, rawShadowProd, h t₂.1 (by simp [A₂]), h t₂.2.1 (by simp [A₂]), h t₂.2.2 (by simp [A₂])]
      have hcov := tape_cov_re_le_cond p j₀ A₁ A₂ (X t₁) (X t₂) μ hdep1 hdep2 (hXmean t₁ ht₁) (hXmean t₂ ht₂)
      have hcard_comm : (A₂ ∩ A₁).card = (A₁ ∩ A₂).card := by rw [Finset.inter_comm]
      have hcard_le3 : (A₁ ∩ A₂).card ≤ 3 := by
        calc (A₁ ∩ A₂).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ 3 := by
            calc A₁.card ≤ ({t₁.2.1, t₁.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({t₁.2.2} : Finset (Fin n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
      have hB_nn : 0 ≤ B := (hsNormSq_nonneg O).trans hB
      rcases (show (A₁ ∩ A₂).card = 0 ∨ (A₁ ∩ A₂).card = 1 ∨ (A₁ ∩ A₂).card = 2 ∨ (A₁ ∩ A₂).card = 3 by omega)
        with hc0 | hc1 | hc2 | hc3
      · have hz := hcov.1 (Finset.card_eq_zero.mp hc0)
        change (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * _).re ≤ _
        rw [hz]; simp only [Complex.zero_re]; positivity
      · have hq1 : t₂ ∈ Q1 := Finset.mem_filter.mpr ⟨ht₂, by rw [hcard_comm]; exact hc1⟩
        have hb1 := (hcond_triple t₁ ht₁ (A₁ ∩ A₂) Finset.inter_subset_left).1 hc1
        have hb2 := (hcond_triple t₂ ht₂ (A₁ ∩ A₂) Finset.inter_subset_right).1 hc1
        have h1' : (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re ≤ 4 * Meff := by
          have hc := hcov.2
          dsimp only at hb1 hb2 hc
          change (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re ≤ 4 * Meff
          linarith
        simp only [hq1, ite_true]
        have h2nn : 0 ≤ (if t₂ ∈ Q2 then 12 * (D : ℝ) * Meff else 0) := by split_ifs <;> positivity
        have h3nn : 0 ≤ (if t₂ ∈ Q3 then 36 * (D : ℝ) ^ 2 * B else 0) := by split_ifs <;> positivity
        linarith
      · have hq2 : t₂ ∈ Q2 := Finset.mem_filter.mpr ⟨ht₂, by rw [hcard_comm]; exact hc2⟩
        have hb1 := (hcond_triple t₁ ht₁ (A₁ ∩ A₂) Finset.inter_subset_left).2.1 hc2
        have hb2 := (hcond_triple t₂ ht₂ (A₁ ∩ A₂) Finset.inter_subset_right).2.1 hc2
        have h2' : (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re ≤ 12 * (D : ℝ) * Meff := by
          have hc := hcov.2
          dsimp only at hb1 hb2 hc
          change (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re ≤ 12 * (D : ℝ) * Meff
          linarith
        simp only [hq2, ite_true]
        have h1nn : 0 ≤ (if t₂ ∈ Q1 then 4 * Meff else 0) := by split_ifs <;> positivity
        have h3nn : 0 ≤ (if t₂ ∈ Q3 then 36 * (D : ℝ) ^ 2 * B else 0) := by split_ifs <;> positivity
        linarith
      · have hq3 : t₂ ∈ Q3 := Finset.mem_filter.mpr ⟨ht₂, by rw [hcard_comm]; exact hc3⟩
        have hb1 := (hcond_triple t₁ ht₁ (A₁ ∩ A₂) Finset.inter_subset_left).2.2 hc3
        have hb2 := (hcond_triple t₂ ht₂ (A₁ ∩ A₂) Finset.inter_subset_right).2.2 hc3
        have h3' : (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re ≤ 36 * (D : ℝ) ^ 2 * B := by
          have hc := hcov.2
          dsimp only at hb1 hb2 hc
          change (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re ≤ 36 * (D : ℝ) ^ 2 * B
          linarith
        simp only [hq3, ite_true]
        have h1nn : 0 ≤ (if t₂ ∈ Q1 then 4 * Meff else 0) := by split_ifs <;> positivity
        have h2nn : 0 ≤ (if t₂ ∈ Q2 then 12 * (D : ℝ) * Meff else 0) := by split_ifs <;> positivity
        linarith
    have hr1 := triple_overlap_ratio_le hn t₁ 1
    have hr2 := triple_overlap_ratio_le hn t₁ 2
    have hr3 := triple_overlap_ratio_le hn t₁ 3
    have habs : (D : ℝ) * Meff / ((n : ℝ) ^ 2) ≤ M2 / (n : ℝ) + (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3) := by
      have hp := pow_le_one_add_pow (by positivity : (0 : ℝ) ≤ (D : ℝ) / (n : ℝ)) (by norm_num : 1 ≤ 2)
      rw [pow_one, div_pow] at hp
      have h1 : (D : ℝ) * Meff / ((n : ℝ) ^ 2) = (Meff / (n : ℝ)) * ((D : ℝ) / (n : ℝ)) := by ring
      rw [h1]
      calc
        (Meff / (n : ℝ)) * ((D : ℝ) / (n : ℝ))
            ≤ (Meff / (n : ℝ)) * (1 + (D : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
        _ = Meff / (n : ℝ) + (D : ℝ) ^ 2 * Meff / ((n : ℝ) ^ 3) := by ring
        _ ≤ M2 / (n : ℝ) + (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3) := by
              have ha := div_le_div_of_nonneg_right hMeff_M2 hnr.le
              have hb := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMeff_B (sq_nonneg (D : ℝ))) (pow_nonneg hnr.le 3)
              linarith
    calc
      (∑ t₂ ∈ S3, (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re) / (S3.card : ℝ)
          ≤ ((∑ t₂ ∈ S3, ((if t₂ ∈ Q1 then 4 * Meff else 0) +
              (if t₂ ∈ Q2 then 12 * (D : ℝ) * Meff else 0) +
              (if t₂ ∈ Q3 then 36 * (D : ℝ) ^ 2 * B else 0)))) / (S3.card : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm_le) hS3r.le
      _ = ((Q1.card : ℝ) / (S3.card : ℝ)) * (4 * Meff) +
          ((Q2.card : ℝ) / (S3.card : ℝ)) * (12 * (D : ℝ) * Meff) +
          ((Q3.card : ℝ) / (S3.card : ℝ)) * (36 * (D : ℝ) ^ 2 * B) := by
            have hQ1 : S3 ∩ Q1 = Q1 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
            have hQ2 : S3 ∩ Q2 = Q2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
            have hQ3 : S3 ∩ Q3 = Q3 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
              hQ1, hQ2, hQ3]
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ (135 / (n : ℝ) ^ 1) * (4 * Meff) +
          (135 / (n : ℝ) ^ 2) * (12 * (D : ℝ) * Meff) +
          (135 / (n : ℝ) ^ 3) * (36 * (D : ℝ) ^ 2 * B) := by
            have hB_nn : 0 ≤ B := (hsNormSq_nonneg O).trans hB
            have h1 := mul_le_mul_of_nonneg_right hr1 (by positivity : (0 : ℝ) ≤ 4 * Meff)
            have h2 := mul_le_mul_of_nonneg_right hr2 (by positivity : (0 : ℝ) ≤ 12 * (D : ℝ) * Meff)
            have h3 := mul_le_mul_of_nonneg_right hr3 (by positivity : (0 : ℝ) ≤ 36 * (D : ℝ) ^ 2 * B)
            linarith
      _ = 540 * (Meff / (n : ℝ)) + 1620 * ((D : ℝ) * Meff / ((n : ℝ) ^ 2)) +
          4860 * ((D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3)) := by ring
      _ ≤ 540 * (M2 / (n : ℝ)) + 1620 * (M2 / (n : ℝ) + (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3)) +
          4860 * ((D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3)) := by
            have h1 := div_le_div_of_nonneg_right hMeff_M2 hnr.le
            linarith
      _ = 2160 * M2 / (n : ℝ) + 6480 * (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3) := by ring
  calc
    law.variance (linearU3Est R O)
        ≤ (1 / ((S3.card : ℝ) ^ 2)) *
            ∑ t₁ ∈ S3, ∑ t₂ ∈ S3,
              (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re := by
          rw [← hexp_var]; exact hvar0.2
    _ = (1 / (S3.card : ℝ)) *
          ∑ t₁ ∈ S3, ((∑ t₂ ∈ S3, (∑ ω : Fin n → J, (law.prob ω : ℂ) * ((X t₁ ω - μ) * star (X t₂ ω - μ))).re) / (S3.card : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ _ => by ring
    _ ≤ (1 / (S3.card : ℝ)) *
          ∑ _t₁ ∈ S3, (2160 * M2 / (n : ℝ) + 6480 * (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_t1) (by positivity)
    _ = 2160 * M2 / (n : ℝ) + 6480 * (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hS3r.ne']

private theorem twoTape_expect_cond_prod {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    (p₁ : FinDist J₁) (p₂ : FinDist J₂) (j₁ : J₁) (j₂ : J₂) {n : ℕ}
    (A₁ B₁ A₂ B₂ : Finset (Fin n)) (F G : (Fin n → J₁) × (Fin n → J₂) → ℂ)
    (hF : ∀ ω₁ ω₁' ω₂ ω₂', (∀ t ∈ A₁, ω₁ t = ω₁' t) → (∀ t ∈ A₂, ω₂ t = ω₂' t) → F (ω₁, ω₂) = F (ω₁', ω₂'))
    (hG : ∀ ω₁ ω₁' ω₂ ω₂', (∀ t ∈ B₁, ω₁ t = ω₁' t) → (∀ t ∈ B₂, ω₂ t = ω₂' t) → G (ω₁, ω₂) = G (ω₁', ω₂')) :
    let I₁ := A₁ ∩ B₁
    let I₂ := A₂ ∩ B₂
    let extA₁ : ({t // t ∈ I₁} → J₁) → ({t // t ∈ A₁ \ I₁} → J₁) → (Fin n → J₁) :=
      fun η₁ ξ₁ t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hA : t ∈ A₁ \ I₁ then ξ₁ ⟨t, hA⟩ else j₁
    let extB₁ : ({t // t ∈ I₁} → J₁) → ({t // t ∈ B₁ \ I₁} → J₁) → (Fin n → J₁) :=
      fun η₁ ζ₁ t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hB : t ∈ B₁ \ I₁ then ζ₁ ⟨t, hB⟩ else j₁
    let extA₂ : ({t // t ∈ I₂} → J₂) → ({t // t ∈ A₂ \ I₂} → J₂) → (Fin n → J₂) :=
      fun η₂ ξ₂ t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hA : t ∈ A₂ \ I₂ then ξ₂ ⟨t, hA⟩ else j₂
    let extB₂ : ({t // t ∈ I₂} → J₂) → ({t // t ∈ B₂ \ I₂} → J₂) → (Fin n → J₂) :=
      fun η₂ ζ₂ t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hB : t ∈ B₂ \ I₂ then ζ₂ ⟨t, hB⟩ else j₂
    (∑ ω : (Fin n → J₁) × (Fin n → J₂),
      (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) * (F ω * G ω)) =
    ∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
      ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) *
        ((∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ∑ ξ₂ : {t // t ∈ A₂ \ I₂} → J₂,
            ((subTapeProb p₁ (A₁ \ I₁) ξ₁ * subTapeProb p₂ (A₂ \ I₂) ξ₂ : ℝ) : ℂ) * F (extA₁ η₁ ξ₁, extA₂ η₂ ξ₂)) *
         (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ∑ ζ₂ : {t // t ∈ B₂ \ I₂} → J₂,
            ((subTapeProb p₁ (B₁ \ I₁) ζ₁ * subTapeProb p₂ (B₂ \ I₂) ζ₂ : ℝ) : ℂ) * G (extB₁ η₁ ζ₁, extB₂ η₂ ζ₂))) := by
  dsimp only
  let I₁ := A₁ ∩ B₁
  let I₂ := A₂ ∩ B₂
  let extA₁ : ({t // t ∈ I₁} → J₁) → ({t // t ∈ A₁ \ I₁} → J₁) → (Fin n → J₁) :=
    fun η₁ ξ₁ t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hA : t ∈ A₁ \ I₁ then ξ₁ ⟨t, hA⟩ else j₁
  let extB₁ : ({t // t ∈ I₁} → J₁) → ({t // t ∈ B₁ \ I₁} → J₁) → (Fin n → J₁) :=
    fun η₁ ζ₁ t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hB : t ∈ B₁ \ I₁ then ζ₁ ⟨t, hB⟩ else j₁
  let extA₂ : ({t // t ∈ I₂} → J₂) → ({t // t ∈ A₂ \ I₂} → J₂) → (Fin n → J₂) :=
    fun η₂ ξ₂ t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hA : t ∈ A₂ \ I₂ then ξ₂ ⟨t, hA⟩ else j₂
  let extB₂ : ({t // t ∈ I₂} → J₂) → ({t // t ∈ B₂ \ I₂} → J₂) → (Fin n → J₂) :=
    fun η₂ ζ₂ t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hB : t ∈ B₂ \ I₂ then ζ₂ ⟨t, hB⟩ else j₂
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ ω₂ : Fin n → J₂,
      (∑ ω₁ : Fin n → J₁, (((∏ t : Fin n, p₁.prob (ω₁ t)) * (∏ t : Fin n, p₂.prob (ω₂ t)) : ℝ) : ℂ) *
        (F (ω₁, ω₂) * G (ω₁, ω₂))) =
      ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) *
        ∑ η₁ : {t // t ∈ I₁} → J₁, ((subTapeProb p₁ I₁ η₁ : ℝ) : ℂ) *
          ((∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ((subTapeProb p₁ (A₁ \ I₁) ξ₁ : ℝ) : ℂ) * F (extA₁ η₁ ξ₁, ω₂)) *
           (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ((subTapeProb p₁ (B₁ \ I₁) ζ₁ : ℝ) : ℂ) * G (extB₁ η₁ ζ₁, ω₂))) := by
    intro ω₂
    have hf1 := tape_expect_cond_prod p₁ j₁ A₁ B₁ (fun ω₁ => F (ω₁, ω₂)) (fun ω₁ => G (ω₁, ω₂))
      (fun a b h => hF a b ω₂ ω₂ h (fun _ _ => rfl))
      (fun a b h => hG a b ω₂ ω₂ h (fun _ _ => rfl))
    rw [← hf1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ => by rw [Complex.ofReal_mul]; ring
  simp_rw [h1]
  have hpush : ∀ ω₂ : Fin n → J₂,
      ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) *
        ∑ η₁ : {t // t ∈ I₁} → J₁, ((subTapeProb p₁ I₁ η₁ : ℝ) : ℂ) *
          ((∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ((subTapeProb p₁ (A₁ \ I₁) ξ₁ : ℝ) : ℂ) * F (extA₁ η₁ ξ₁, ω₂)) *
           (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ((subTapeProb p₁ (B₁ \ I₁) ζ₁ : ℝ) : ℂ) * G (extB₁ η₁ ζ₁, ω₂))) =
      ∑ η₁ : {t // t ∈ I₁} → J₁,
        ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) *
          (((subTapeProb p₁ I₁ η₁ : ℝ) : ℂ) *
            ((∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ((subTapeProb p₁ (A₁ \ I₁) ξ₁ : ℝ) : ℂ) * F (extA₁ η₁ ξ₁, ω₂)) *
             (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ((subTapeProb p₁ (B₁ \ I₁) ζ₁ : ℝ) : ℂ) * G (extB₁ η₁ ζ₁, ω₂)))) :=
    fun ω₂ => Finset.mul_sum _ _ _
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η₁ _ => ?_
  let f1 : (Fin n → J₂) → ℂ := fun ω₂ =>
    ∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ((subTapeProb p₁ (A₁ \ I₁) ξ₁ : ℝ) : ℂ) * F (extA₁ η₁ ξ₁, ω₂)
  let g1 : (Fin n → J₂) → ℂ := fun ω₂ =>
    ∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ((subTapeProb p₁ (B₁ \ I₁) ζ₁ : ℝ) : ℂ) * G (extB₁ η₁ ζ₁, ω₂)
  have hf2 := tape_expect_cond_prod p₂ j₂ A₂ B₂ f1 g1
    (fun a b h => Finset.sum_congr rfl fun ξ₁ _ => by rw [hF _ _ a b (fun _ _ => rfl) h])
    (fun a b h => Finset.sum_congr rfl fun ζ₁ _ => by rw [hG _ _ a b (fun _ _ => rfl) h])
  have hstep1 : (∑ ω₂ : Fin n → J₂, ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) *
      (((subTapeProb p₁ I₁ η₁ : ℝ) : ℂ) * (f1 ω₂ * g1 ω₂))) =
      ((subTapeProb p₁ I₁ η₁ : ℝ) : ℂ) *
        ∑ ω₂ : Fin n → J₂, ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) * (f1 ω₂ * g1 ω₂) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₂ _ => by ring
  change (∑ ω₂ : Fin n → J₂, ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) *
      (((subTapeProb p₁ I₁ η₁ : ℝ) : ℂ) * (f1 ω₂ * g1 ω₂))) = _
  rw [hstep1, hf2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η₂ _ => ?_
  rw [Complex.ofReal_mul, mul_assoc]
  refine congrArg _ (congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · dsimp only [f1]
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => by
      rw [Complex.ofReal_mul]; ring
  · dsimp only [g1]
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ₁ _ => Finset.sum_congr rfl fun ζ₂ _ => by
      rw [Complex.ofReal_mul]; ring

/-- Two-tape conditional covariance bound: if `f(ω₁, ω₂)` depends on `(A₁, A₂)` and `g(ω₁, ω₂)`
depends on `(B₁, B₂)` with `I₁ = A₁ ∩ B₁` and `I₂ = A₂ ∩ B₂`, both having mean `μ`:
- when `I₁ = ∅ ∧ I₂ = ∅`, `Cov(f, g) = 0`;
- always `Re(Cov(f, g)) ≤ (𝔼[|condF|²] + 𝔼[|condG|²]) / 2`! -/
theorem twoTape_cov_re_le_cond {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    (p₁ : FinDist J₁) (p₂ : FinDist J₂) (j₁ : J₁) (j₂ : J₂) {n : ℕ}
    (A₁ B₁ A₂ B₂ : Finset (Fin n)) (f g : (Fin n → J₁) × (Fin n → J₂) → ℂ) (μ : ℂ)
    (hf : ∀ ω₁ ω₁' ω₂ ω₂', (∀ t ∈ A₁, ω₁ t = ω₁' t) → (∀ t ∈ A₂, ω₂ t = ω₂' t) → f (ω₁, ω₂) = f (ω₁', ω₂'))
    (hg : ∀ ω₁ ω₁' ω₂ ω₂', (∀ t ∈ B₁, ω₁ t = ω₁' t) → (∀ t ∈ B₂, ω₂ t = ω₂' t) → g (ω₁, ω₂) = g (ω₁', ω₂'))
    (hfμ : (∑ ω : (Fin n → J₁) × (Fin n → J₂),
      (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) * f ω) = μ)
    (hgμ : (∑ ω : (Fin n → J₁) × (Fin n → J₂),
      (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) * g ω) = μ) :
    let I₁ := A₁ ∩ B₁
    let I₂ := A₂ ∩ B₂
    let condF : ({t // t ∈ I₁} → J₁) → ({t // t ∈ I₂} → J₂) → ℂ := fun η₁ η₂ =>
      ∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ∑ ξ₂ : {t // t ∈ A₂ \ I₂} → J₂,
        ((subTapeProb p₁ (A₁ \ I₁) ξ₁ * subTapeProb p₂ (A₂ \ I₂) ξ₂ : ℝ) : ℂ) *
          f (fun t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hA : t ∈ A₁ \ I₁ then ξ₁ ⟨t, hA⟩ else j₁,
             fun t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hA : t ∈ A₂ \ I₂ then ξ₂ ⟨t, hA⟩ else j₂)
    let condG : ({t // t ∈ I₁} → J₁) → ({t // t ∈ I₂} → J₂) → ℂ := fun η₁ η₂ =>
      ∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ∑ ζ₂ : {t // t ∈ B₂ \ I₂} → J₂,
        ((subTapeProb p₁ (B₁ \ I₁) ζ₁ * subTapeProb p₂ (B₂ \ I₂) ζ₂ : ℝ) : ℂ) *
          g (fun t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hB : t ∈ B₁ \ I₁ then ζ₁ ⟨t, hB⟩ else j₁,
             fun t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hB : t ∈ B₂ \ I₂ then ζ₂ ⟨t, hB⟩ else j₂)
    (I₁ = ∅ ∧ I₂ = ∅ →
      (∑ ω : (Fin n → J₁) × (Fin n → J₂),
        (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) *
          ((f ω - μ) * star (g ω - μ))) = 0) ∧
    ((∑ ω : (Fin n → J₁) × (Fin n → J₂),
        (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) *
          ((f ω - μ) * star (g ω - μ))).re ≤
      ((∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
          subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condF η₁ η₂)) +
       (∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
          subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condG η₁ η₂))) / 2) := by
  dsimp only
  let I₁ := A₁ ∩ B₁
  let I₂ := A₂ ∩ B₂
  let extA₁ : ({t // t ∈ I₁} → J₁) → ({t // t ∈ A₁ \ I₁} → J₁) → (Fin n → J₁) :=
    fun η₁ ξ₁ t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hA : t ∈ A₁ \ I₁ then ξ₁ ⟨t, hA⟩ else j₁
  let extB₁ : ({t // t ∈ I₁} → J₁) → ({t // t ∈ B₁ \ I₁} → J₁) → (Fin n → J₁) :=
    fun η₁ ζ₁ t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hB : t ∈ B₁ \ I₁ then ζ₁ ⟨t, hB⟩ else j₁
  let extA₂ : ({t // t ∈ I₂} → J₂) → ({t // t ∈ A₂ \ I₂} → J₂) → (Fin n → J₂) :=
    fun η₂ ξ₂ t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hA : t ∈ A₂ \ I₂ then ξ₂ ⟨t, hA⟩ else j₂
  let extB₂ : ({t // t ∈ I₂} → J₂) → ({t // t ∈ B₂ \ I₂} → J₂) → (Fin n → J₂) :=
    fun η₂ ζ₂ t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hB : t ∈ B₂ \ I₂ then ζ₂ ⟨t, hB⟩ else j₂
  let condF : ({t // t ∈ I₁} → J₁) → ({t // t ∈ I₂} → J₂) → ℂ := fun η₁ η₂ =>
    ∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ∑ ξ₂ : {t // t ∈ A₂ \ I₂} → J₂,
      ((subTapeProb p₁ (A₁ \ I₁) ξ₁ * subTapeProb p₂ (A₂ \ I₂) ξ₂ : ℝ) : ℂ) * f (extA₁ η₁ ξ₁, extA₂ η₂ ξ₂)
  let condG : ({t // t ∈ I₁} → J₁) → ({t // t ∈ I₂} → J₂) → ℂ := fun η₁ η₂ =>
    ∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ∑ ζ₂ : {t // t ∈ B₂ \ I₂} → J₂,
      ((subTapeProb p₁ (B₁ \ I₁) ζ₁ * subTapeProb p₂ (B₂ \ I₂) ζ₂ : ℝ) : ℂ) * g (extB₁ η₁ ζ₁, extB₂ η₂ ζ₂)
  have hsub1A : (∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ((subTapeProb p₁ (A₁ \ I₁) ξ₁ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
  have hsub2A : (∑ ξ₂ : {t // t ∈ A₂ \ I₂} → J₂, ((subTapeProb p₂ (A₂ \ I₂) ξ₂ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
  have hsub1B : (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ((subTapeProb p₁ (B₁ \ I₁) ζ₁ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
  have hsub2B : (∑ ζ₂ : {t // t ∈ B₂ \ I₂} → J₂, ((subTapeProb p₂ (B₂ \ I₂) ζ₂ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
  have hsumAB1 : (∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ∑ ξ₂ : {t // t ∈ A₂ \ I₂} → J₂,
      ((subTapeProb p₁ (A₁ \ I₁) ξ₁ * subTapeProb p₂ (A₂ \ I₂) ξ₂ : ℝ) : ℂ)) = 1 := by
    simp_rw [Complex.ofReal_mul, ← Finset.mul_sum, hsub2A, mul_one, hsub1A]
  have hsumAB2 : (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ∑ ζ₂ : {t // t ∈ B₂ \ I₂} → J₂,
      ((subTapeProb p₁ (B₁ \ I₁) ζ₁ * subTapeProb p₂ (B₂ \ I₂) ζ₂ : ℝ) : ℂ)) = 1 := by
    simp_rw [Complex.ofReal_mul, ← Finset.mul_sum, hsub2B, mul_one, hsub1B]
  -- Apply twoTape_expect_cond_prod to (f - μ) and star (g - μ)
  have hcov_eq : (∑ ω : (Fin n → J₁) × (Fin n → J₂),
      (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) *
        ((f ω - μ) * star (g ω - μ))) =
      ∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
        ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) *
          ((condF η₁ η₂ - μ) * star (condG η₁ η₂ - μ)) := by
    rw [twoTape_expect_cond_prod p₁ p₂ j₁ j₂ A₁ B₁ A₂ B₂ (fun ω => f ω - μ) (fun ω => star (g ω - μ))
      (fun a b c d h1 h2 => by rw [hf a b c d h1 h2])
      (fun a b c d h1 h2 => by rw [hg a b c d h1 h2])]
    refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => ?_
    refine congrArg _ (congrArg₂ (· * ·) ?_ ?_)
    · change (∑ ξ₁ : {t // t ∈ A₁ \ I₁} → J₁, ∑ ξ₂ : {t // t ∈ A₂ \ I₂} → J₂,
        ((subTapeProb p₁ (A₁ \ I₁) ξ₁ * subTapeProb p₂ (A₂ \ I₂) ξ₂ : ℝ) : ℂ) *
          (f (extA₁ η₁ ξ₁, extA₂ η₂ ξ₂) - μ)) = condF η₁ η₂ - μ
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsumAB1, one_mul]
    · change (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ∑ ζ₂ : {t // t ∈ B₂ \ I₂} → J₂,
        ((subTapeProb p₁ (B₁ \ I₁) ζ₁ * subTapeProb p₂ (B₂ \ I₂) ζ₂ : ℝ) : ℂ) *
          star (g (extB₁ η₁ ζ₁, extB₂ η₂ ζ₂) - μ)) = star (condG η₁ η₂ - μ)
      have hst : star (condG η₁ η₂ - μ) =
          (∑ ζ₁ : {t // t ∈ B₁ \ I₁} → J₁, ∑ ζ₂ : {t // t ∈ B₂ \ I₂} → J₂,
            ((subTapeProb p₁ (B₁ \ I₁) ζ₁ * subTapeProb p₂ (B₂ \ I₂) ζ₂ : ℝ) : ℂ) *
              star (g (extB₁ η₁ ζ₁, extB₂ η₂ ζ₂))) - star μ := by
        simp only [condG, star_sub, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      simp_rw [star_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsumAB2, one_mul]
  -- Means of condF and condG equal μ
  have hmeanF : (∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
      ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * condF η₁ η₂) = μ := by
    have h1 := twoTape_expect_cond_prod p₁ p₂ j₁ j₂ A₁ B₁ A₂ B₂ f (fun _ => (1 : ℂ)) hf (fun _ _ _ _ _ _ => rfl)
    simp only [mul_one] at h1; rw [hfμ] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => ?_
    change _ = _ * (condF η₁ η₂ * _)
    rw [hsumAB2, mul_one]
  have hmeanG : (∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
      ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * condG η₁ η₂) = μ := by
    have h1 := twoTape_expect_cond_prod p₁ p₂ j₁ j₂ A₁ B₁ A₂ B₂ (fun _ => (1 : ℂ)) g (fun _ _ _ _ _ _ => rfl) hg
    simp only [one_mul, mul_one] at h1; rw [hgμ] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => ?_
    change _ = _ * (_ * condG η₁ η₂)
    rw [hsumAB1, one_mul]
  have hsumI : (∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
      ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ)) = 1 := by
    have h1 : (∑ η₁ : {t // t ∈ I₁} → J₁, ((subTapeProb p₁ I₁ η₁ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
    have h2 : (∑ η₂ : {t // t ∈ I₂} → J₂, ((subTapeProb p₂ I₂ η₂ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, subTapeProb_sum_one]; simp
    simp_rw [Complex.ofReal_mul, ← Finset.mul_sum, h2, mul_one, h1]
  constructor
  · rintro ⟨hI1, hI2⟩
    have hsub1 : Subsingleton ({t // t ∈ I₁} → J₁) := ⟨fun a b => by
      ext ⟨t, ht⟩; have ht' : t ∈ A₁ ∩ B₁ := ht; rw [hI1] at ht'; exact absurd ht' (Finset.notMem_empty t)⟩
    have hsub2 : Subsingleton ({t // t ∈ I₂} → J₂) := ⟨fun a b => by
      ext ⟨t, ht⟩; have ht' : t ∈ A₂ ∩ B₂ := ht; rw [hI2] at ht'; exact absurd ht' (Finset.notMem_empty t)⟩
    have hη0 : ∀ η₁ η₂, condF η₁ η₂ = μ := by
      intro η₁ η₂
      have hs : (∑ a : {t // t ∈ I₁} → J₁, ∑ b : {t // t ∈ I₂} → J₂,
          ((subTapeProb p₁ I₁ a * subTapeProb p₂ I₂ b : ℝ) : ℂ) * condF a b) =
          ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * condF η₁ η₂ := by
        rw [Finset.sum_eq_single η₁ (fun a _ h => absurd (Subsingleton.elim a η₁) h) (fun m => absurd (Finset.mem_univ _) m),
            Finset.sum_eq_single η₂ (fun b _ h => absurd (Subsingleton.elim b η₂) h) (fun m => absurd (Finset.mem_univ _) m)]
      have hp1 : ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) = 1 := by
        rw [← hsumI,
          Finset.sum_eq_single η₁ (fun a _ h => absurd (Subsingleton.elim a η₁) h) (fun m => absurd (Finset.mem_univ _) m),
          Finset.sum_eq_single η₂ (fun b _ h => absurd (Subsingleton.elim b η₂) h) (fun m => absurd (Finset.mem_univ _) m)]
      rw [hs, hp1, one_mul] at hmeanF; exact hmeanF
    rw [hcov_eq]
    exact Finset.sum_eq_zero fun η₁ _ => Finset.sum_eq_zero fun η₂ _ => by
      rw [hη0 η₁ η₂, sub_self, zero_mul, mul_zero]
  · rw [hcov_eq, Complex.re_sum]
    have hpt : ∀ η₁ η₂,
        (((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) *
          ((condF η₁ η₂ - μ) * star (condG η₁ η₂ - μ))).re ≤
        subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ *
          ((Complex.normSq (condF η₁ η₂ - μ) + Complex.normSq (condG η₁ η₂ - μ)) / 2) := by
      intro η₁ η₂
      rw [Complex.re_ofReal_mul]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (subTapeProb_nonneg p₁ I₁ η₁) (subTapeProb_nonneg p₂ I₂ η₂))
      have hsq : 0 ≤ Complex.normSq ((condF η₁ η₂ - μ) - (condG η₁ η₂ - μ)) := Complex.normSq_nonneg _
      have hexp : Complex.normSq ((condF η₁ η₂ - μ) - (condG η₁ η₂ - μ)) =
          Complex.normSq (condF η₁ η₂ - μ) + Complex.normSq (condG η₁ η₂ - μ) -
          2 * ((condF η₁ η₂ - μ) * star (condG η₁ η₂ - μ)).re := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      linarith
    have hdrop : ∀ (H : ({t // t ∈ I₁} → J₁) → ({t // t ∈ I₂} → J₂) → ℂ),
        (∑ η₁, ∑ η₂, ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * H η₁ η₂) = μ →
        (∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (H η₁ η₂ - μ)) ≤
          ∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (H η₁ η₂) := by
      intro H hH
      have hC : ((∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (H η₁ η₂ - μ) : ℝ) : ℂ) =
          ((∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (H η₁ η₂) : ℝ) : ℂ) -
          (Complex.normSq μ : ℂ) := by
        push_cast
        have hterm : ∀ η₁ η₂,
            ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * (Complex.normSq (H η₁ η₂ - μ) : ℂ) =
            ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * (Complex.normSq (H η₁ η₂) : ℂ) -
            star μ * (((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * H η₁ η₂) -
            μ * (((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * star (H η₁ η₂)) +
            ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * (Complex.normSq μ : ℂ) := by
          intro η₁ η₂
          rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
          simp only [map_sub, Complex.star_def]; ring
        have hsum_step : ∀ (a b c d : ({t // t ∈ I₁} → J₁) → ({t // t ∈ I₂} → J₂) → ℂ),
            (∑ η₁, ∑ η₂, (a η₁ η₂ - b η₁ η₂ - c η₁ η₂ + d η₁ η₂)) =
            (∑ η₁, ∑ η₂, a η₁ η₂) - (∑ η₁, ∑ η₂, b η₁ η₂) - (∑ η₁, ∑ η₂, c η₁ η₂) + (∑ η₁, ∑ η₂, d η₁ η₂) := by
          intro a b c d
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hrew : (∑ η₁, ∑ η₂, ((subTapeProb p₁ I₁ η₁ : ℂ) * (subTapeProb p₂ I₂ η₂ : ℂ)) *
            (Complex.normSq (H η₁ η₂ - μ) : ℂ)) =
            (∑ η₁, ∑ η₂, ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * (Complex.normSq (H η₁ η₂) : ℂ)) -
            star μ * (∑ η₁, ∑ η₂, ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * H η₁ η₂) -
            μ * (∑ η₁, ∑ η₂, ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * star (H η₁ η₂)) +
            (∑ η₁, ∑ η₂, ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ)) * (Complex.normSq μ : ℂ) := by
          trans (∑ η₁, ∑ η₂, (((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * (Complex.normSq (H η₁ η₂) : ℂ) -
              star μ * (((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * H η₁ η₂) -
              μ * (((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * star (H η₁ η₂)) +
              ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * (Complex.normSq μ : ℂ)))
          · refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => ?_
            rw [← Complex.ofReal_mul]; exact hterm η₁ η₂
          · rw [hsum_step]
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
        have hHconj : (∑ η₁, ∑ η₂, ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) * star (H η₁ η₂)) = star μ := by
          rw [← hH, star_sum]
          refine Finset.sum_congr rfl fun η₁ _ => ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun η₂ _ => by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [hrew, hH, hHconj, hsumI, one_mul]
        have hμ : μ * star μ = (Complex.normSq μ : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
        have hμ' : star μ * μ = (Complex.normSq μ : ℂ) := by rw [mul_comm, hμ]
        simp_rw [Complex.ofReal_mul]
        rw [hμ, hμ']; ring
      have hre := congr_arg Complex.re hC
      simp only [Complex.ofReal_re, Complex.sub_re] at hre
      linarith [Complex.normSq_nonneg μ]
    have hvarF := hdrop condF hmeanF
    have hvarG := hdrop condG hmeanG
    calc
      ∑ η₁, (∑ η₂, ((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) *
          ((condF η₁ η₂ - μ) * star (condG η₁ η₂ - μ))).re
          = ∑ η₁, ∑ η₂, (((subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ : ℝ) : ℂ) *
              ((condF η₁ η₂ - μ) * star (condG η₁ η₂ - μ))).re :=
            Finset.sum_congr rfl fun η₁ _ => Complex.re_sum _ _
      _ ≤ ∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ *
            ((Complex.normSq (condF η₁ η₂ - μ) + Complex.normSq (condG η₁ η₂ - μ)) / 2) :=
            Finset.sum_le_sum fun η₁ _ => Finset.sum_le_sum fun η₂ _ => hpt η₁ η₂
      _ = ((∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condF η₁ η₂ - μ)) +
           (∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condG η₁ η₂ - μ))) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun η₁ _ => ?_
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun η₂ _ => by ring
      _ ≤ _ := by linarith

private theorem single_shadow_expect {J : Type} [Fintype J] {D n : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h2 : IsWeighted2Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (A B : Operator D) (i : Fin n) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let p := povmRecordLaw E ρ hρ
    (∑ ω : Fin n → J, ((∏ t : Fin n, p.prob (ω t) : ℝ) : ℂ) *
      (A * cliffordShadowOp (R.proj (ω i)).mat * B).trace) =
    (A * ρ * B).trace := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let p := povmRecordLaw E ρ hρ
  have hm := tape_sum_marginal_subset p ({i} : Finset (Fin n)) (fun η =>
    (A * cliffordShadowOp (R.proj (η ⟨i, Finset.mem_singleton_self i⟩)).mat * B).trace)
  rw [hm]
  let e : ({t // t ∈ ({i} : Finset (Fin n))} → J) ≃ J :=
    { toFun := fun η => η ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun a _ => a
      left_inv := fun η => by ext ⟨t, ht⟩; have hti := Finset.mem_singleton.mp ht; subst hti; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  have hpr : ∀ a : J, subTapeProb p ({i} : Finset (Fin n)) (e.symm a) = p.prob a := fun a => by
    rw [subTapeProb_eq_finset_prod p ({i} : Finset (Fin n)) (e.symm a) (fun _ => a) (fun _ => rfl),
      Finset.prod_singleton]
  simp_rw [hpr]
  calc
    ∑ a : J, (p.prob a : ℂ) * (A * cliffordShadowOp (R.proj a).mat * B).trace
        = (A * (∑ a : J, (p.prob a : ℂ) • cliffordShadowOp (R.proj a).mat) * B).trace := by
          simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (A * ρ * B).trace := by rw [shadow_mean_eq hD R h2 hρ]

private theorem bilinearU1_cond_second_moment {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    {D n : ℕ} (hD : 1 ≤ D)
    {E₁ : FinitePOVM J₁ D} (R₁ : RankOneDecomp E₁) (h3₁ : IsWeighted3Design R₁)
    {E₂ : FinitePOVM J₂ D} (R₂ : RankOneDecomp E₂) (h3₂ : IsWeighted3Design R₂)
    {ψ φ : Fin D → ℂ} (hψ : IsUnitKet ψ) (hφ : IsUnitKet φ) (O : Operator D) {M2 B : ℝ}
    (hM : OpNormSqBound O M2) (hB : hsNormSq O ≤ B) (j₁ : J₁) (j₂ : J₂)
    (ik : Fin n × Fin n) (I₁ I₂ : Finset (Fin n))
    (hI1 : I₁ ⊆ ({ik.1} : Finset (Fin n))) (hI2 : I₂ ⊆ ({ik.2} : Finset (Fin n))) :
    let ρ := pureProj ψ
    let σ := pureProj φ
    let hρ := pureProj_isDensityOperator hψ
    let hσ := pureProj_isDensityOperator hφ
    let p₁ := povmRecordLaw E₁ ρ hρ
    let p₂ := povmRecordLaw E₂ σ hσ
    let X : (Fin n → J₁) × (Fin n → J₂) → ℂ := fun ω =>
      (O * rawShadowProd R₁ ω.1 [ik.1] * rawShadowProd R₂ ω.2 [ik.2]).trace
    let condX : ({t // t ∈ I₁} → J₁) → ({t // t ∈ I₂} → J₂) → ℂ := fun η₁ η₂ =>
      ∑ ξ₁ : {t // t ∈ ({ik.1} : Finset (Fin n)) \ I₁} → J₁,
      ∑ ξ₂ : {t // t ∈ ({ik.2} : Finset (Fin n)) \ I₂} → J₂,
        ((subTapeProb p₁ (({ik.1} : Finset (Fin n)) \ I₁) ξ₁ *
          subTapeProb p₂ (({ik.2} : Finset (Fin n)) \ I₂) ξ₂ : ℝ) : ℂ) *
          X (fun t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hA : t ∈ ({ik.1} : Finset (Fin n)) \ I₁ then ξ₁ ⟨t, hA⟩ else j₁,
             fun t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hA : t ∈ ({ik.2} : Finset (Fin n)) \ I₂ then ξ₂ ⟨t, hA⟩ else j₂)
    (I₁.card + I₂.card = 1 →
      (∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condX η₁ η₂)) ≤ 4 * M2) ∧
    (I₁.card + I₂.card = 2 →
      (∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condX η₁ η₂)) ≤ 12 * (D : ℝ) * B) := by
  rcases ik with ⟨i, k⟩
  dsimp only
  let ρ := pureProj ψ; let σ := pureProj φ
  let hρ := pureProj_isDensityOperator hψ; let hσ := pureProj_isDensityOperator hφ
  let p₁ := povmRecordLaw E₁ ρ hρ; let p₂ := povmRecordLaw E₂ σ hσ
  have h2₁ := weighted3Design_isWeighted2Design R₁ h3₁
  have h2₂ := weighted3Design_isWeighted2Design R₂ h3₂
  have hnd1 : ([i] : List (Fin n)).Nodup := List.nodup_singleton i
  have hnd2 : ([k] : List (Fin n)).Nodup := List.nodup_singleton k
  have htf1 : ([i] : List (Fin n)).toFinset = {i} := by simp
  have htf2 : ([k] : List (Fin n)).toFinset = {k} := by simp
  have hcond_eq : ∀ η₁ η₂,
      (∑ ξ₁ : {t // t ∈ ({i} : Finset (Fin n)) \ I₁} → J₁,
       ∑ ξ₂ : {t // t ∈ ({k} : Finset (Fin n)) \ I₂} → J₂,
        ((subTapeProb p₁ (({i} : Finset (Fin n)) \ I₁) ξ₁ *
          subTapeProb p₂ (({k} : Finset (Fin n)) \ I₂) ξ₂ : ℝ) : ℂ) *
          (O * rawShadowProd R₁ (fun t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hA : t ∈ ({i} : Finset (Fin n)) \ I₁ then ξ₁ ⟨t, hA⟩ else j₁) [i] *
               rawShadowProd R₂ (fun t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hA : t ∈ ({k} : Finset (Fin n)) \ I₂ then ξ₂ ⟨t, hA⟩ else j₂) [k]).trace) =
      (O * condProd R₁ ρ I₁ η₁ [i] * condProd R₂ σ I₂ η₂ [k]).trace := by
    intro η₁ η₂
    have hc1 := cond_expect_nodup_shadowProd_eq hD R₁ h2₁ hψ j₁ [i] hnd1 {i} I₁ htf1 hI1 η₁
    have hc2 := cond_expect_nodup_shadowProd_eq hD R₂ h2₂ hφ j₂ [k] hnd2 {k} I₂ htf2 hI2 η₂
    rw [← hc1, ← hc2]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hmom_eq : (∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
      subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ *
        Complex.normSq (O * condProd R₁ ρ I₁ η₁ [i] * condProd R₂ σ I₂ η₂ [k]).trace) =
      expectChainTraceSq O (stepListOf R₁ h3₁ hψ I₁ [i] ++ stepListOf R₂ h3₂ hφ I₂ [k]) := by
    have hs2 : ∀ η₁, (∑ η₂ : {t // t ∈ I₂} → J₂, subTapeProb p₂ I₂ η₂ *
        Complex.normSq (O * condProd R₁ ρ I₁ η₁ [i] * condProd R₂ σ I₂ η₂ [k]).trace) =
        expectChainTraceSq (O * condProd R₁ ρ I₁ η₁ [i]) (stepListOf R₂ h3₂ hφ I₂ [k]) := by
      intro η₁
      have h := subTape_expectChainTraceSq_nodup R₂ h3₂ hφ [k] hnd2 I₂ (htf2.symm ▸ hI2)
        (O * condProd R₁ ρ I₁ η₁ [i]) []
      simpa [expectChainTraceSq, List.append_nil] using h
    calc
      ∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ *
          Complex.normSq (O * condProd R₁ ρ I₁ η₁ [i] * condProd R₂ σ I₂ η₂ [k]).trace
          = ∑ η₁, subTapeProb p₁ I₁ η₁ * ∑ η₂, subTapeProb p₂ I₂ η₂ *
              Complex.normSq (O * condProd R₁ ρ I₁ η₁ [i] * condProd R₂ σ I₂ η₂ [k]).trace := by
            refine Finset.sum_congr rfl fun η₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η₂ _ => by ring
      _ = ∑ η₁, subTapeProb p₁ I₁ η₁ *
            expectChainTraceSq (O * condProd R₁ ρ I₁ η₁ [i]) (stepListOf R₂ h3₂ hφ I₂ [k]) := by
            refine Finset.sum_congr rfl fun η₁ _ => by rw [hs2 η₁]
      _ = expectChainTraceSq O (stepListOf R₁ h3₁ hψ I₁ [i] ++ stepListOf R₂ h3₂ hφ I₂ [k]) :=
            subTape_expectChainTraceSq_nodup R₁ h3₁ hψ [i] hnd1 I₁ (htf1.symm ▸ hI1) O
              (stepListOf R₂ h3₂ hφ I₂ [k])
  let xs := stepListOf R₁ h3₁ hψ I₁ [i] ++ stepListOf R₂ h3₂ hφ I₂ [k]
  have hsc : shadowCount xs = I₁.card + I₂.card := by
    dsimp only [xs]
    rw [shadowCount_append,
      shadowCount_stepListOf R₁ h3₁ hψ I₁ [i] hnd1 (htf1.symm ▸ hI1),
      shadowCount_stepListOf R₂ h3₂ hφ I₂ [k] hnd2 (htf2.symm ▸ hI2)]
  have hlen : xs.length = 2 := by
    dsimp only [xs]
    rw [List.length_append, length_stepListOf, length_stepListOf]; rfl
  have hrew : (∑ η₁ : {t // t ∈ I₁} → J₁, ∑ η₂ : {t // t ∈ I₂} → J₂,
      subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ *
        Complex.normSq (∑ ξ₁ : {t // t ∈ ({i} : Finset (Fin n)) \ I₁} → J₁,
          ∑ ξ₂ : {t // t ∈ ({k} : Finset (Fin n)) \ I₂} → J₂,
            ((subTapeProb p₁ (({i} : Finset (Fin n)) \ I₁) ξ₁ *
              subTapeProb p₂ (({k} : Finset (Fin n)) \ I₂) ξ₂ : ℝ) : ℂ) *
              (O * rawShadowProd R₁ (fun t => if hI : t ∈ I₁ then η₁ ⟨t, hI⟩ else if hA : t ∈ ({i} : Finset (Fin n)) \ I₁ then ξ₁ ⟨t, hA⟩ else j₁) [i] *
                   rawShadowProd R₂ (fun t => if hI : t ∈ I₂ then η₂ ⟨t, hI⟩ else if hA : t ∈ ({k} : Finset (Fin n)) \ I₂ then ξ₂ ⟨t, hA⟩ else j₂) [k]).trace)) =
      expectChainTraceSq O xs := by
    rw [← hmom_eq]
    exact Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ =>
      congrArg _ (congrArg Complex.normSq (hcond_eq η₁ η₂))
  refine ⟨fun hc1 => le_trans (le_of_eq hrew) ?_, fun hc2 => le_trans (le_of_eq hrew) ?_⟩
  · have hb := factor_list_trace_sq_bound_mixed hD hM xs (by omega) (by omega)
    rw [hsc, hc1] at hb
    have hmin : min M2 (hsNormSq O) ≤ M2 := min_le_left _ _
    simp only [Nat.sub_self, pow_zero, mul_one] at hb; linarith
  · have hb := factor_list_trace_sq_bound_general hD xs O (by omega)
    rw [hsc, hc2] at hb
    have h12 : 4 * (3 * (D : ℝ)) ^ (2 - 1) * hsNormSq O = 12 * (D : ℝ) * hsNormSq O := by ring
    rw [h12] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hB (by positivity))

/-- **Eq. (29) & Appendix D.3 Eqs. (D20)–(D21) (Order `m = 1` Bilinear Shadow Unbiasedness & Variance)**:
For ANY two independent weighted 3-design ensembles on pure states `ρ = |ψ⟩⟨ψ|` and `σ = |φ⟩⟨φ|`,
`n ≥ 1`, and observable `O` with `OpNormSqBound O M2` and `hsNormSq O ≤ B`:
1. `𝔼[bilinearU1Est] = (O * ρ * σ).trace.re` (unbiased!);
2. `Var[bilinearU1Est] ≤ 8 * M2 / n + 12 * D * B / n²`. -/
theorem bilinearU1_unbiased_and_variance {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n)
    {E₁ : FinitePOVM J₁ D} (R₁ : RankOneDecomp E₁) (h3₁ : IsWeighted3Design R₁)
    {E₂ : FinitePOVM J₂ D} (R₂ : RankOneDecomp E₂) (h3₂ : IsWeighted3Design R₂)
    {ψ φ : Fin D → ℂ} (hψ : IsUnitKet ψ) (hφ : IsUnitKet φ) (O : Operator D) {M2 B : ℝ}
    (hM : OpNormSqBound O M2) (hB : hsNormSq O ≤ B) :
    let ρ := pureProj ψ
    let σ := pureProj φ
    let hρ := pureProj_isDensityOperator hψ
    let hσ := pureProj_isDensityOperator hφ
    let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
    law.expect (bilinearU1Est R₁ R₂ O) = (O * ρ * σ).trace.re ∧
    law.variance (bilinearU1Est R₁ R₂ O) ≤ 8 * M2 / (n : ℝ) + 12 * (D : ℝ) * B / ((n : ℝ) ^ 2) := by
  dsimp only
  let ρ := pureProj ψ
  let σ := pureProj φ
  let hρ := pureProj_isDensityOperator hψ
  let hσ := pureProj_isDensityOperator hφ
  let p₁ := povmRecordLaw E₁ ρ hρ
  let p₂ := povmRecordLaw E₂ σ hσ
  let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
  have h2₁ := weighted3Design_isWeighted2Design R₁ h3₁
  have h2₂ := weighted3Design_isWeighted2Design R₂ h3₂
  have hJ1 : Nonempty J₁ := by
    by_contra h; have : IsEmpty J₁ := not_nonempty_iff.mp h; have := p₁.sum_one; simp at this
  have hJ2 : Nonempty J₂ := by
    by_contra h; have : IsEmpty J₂ := not_nonempty_iff.mp h; have := p₂.sum_one; simp at this
  obtain ⟨j₁⟩ := hJ1; obtain ⟨j₂⟩ := hJ2
  let μ : ℂ := (O * ρ * σ).trace
  let X : Fin n × Fin n → (Fin n → J₁) × (Fin n → J₂) → ℂ := fun ik ω =>
    (O * rawShadowProd R₁ ω.1 [ik.1] * rawShadowProd R₂ ω.2 [ik.2]).trace
  have hXeq : ∀ ik ω, X ik ω =
      (O * cliffordShadowOp (R₁.proj (ω.1 ik.1)).mat *
        cliffordShadowOp (R₂.proj (ω.2 ik.2)).mat).trace := fun ik ω => by
    simp [X, rawShadowProd, Matrix.mul_assoc]
  let U : (Fin n → J₁) × (Fin n → J₂) → ℂ := fun ω =>
    (((n : ℂ) ^ 2)⁻¹) * ∑ ik : Fin n × Fin n, X ik ω
  have hU_re : ∀ ω, (U ω).re = bilinearU1Est R₁ R₂ O ω := fun ω => by
    simp only [U, bilinearU1Est, Fintype.sum_prod_type, hXeq]
  have hXmean : ∀ ik : Fin n × Fin n, (∑ ω, (law.prob ω : ℂ) * X ik ω) = μ := by
    intro ⟨i, k⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ ω₂ : Fin n → J₂, ∑ ω₁ : Fin n → J₁, (law.prob (ω₁, ω₂) : ℂ) * X (i, k) (ω₁, ω₂)
          = ∑ ω₂ : Fin n → J₂, ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) *
              ∑ ω₁ : Fin n → J₁, ((∏ t : Fin n, p₁.prob (ω₁ t) : ℝ) : ℂ) *
                (O * cliffordShadowOp (R₁.proj (ω₁ i)).mat * cliffordShadowOp (R₂.proj (ω₂ k)).mat).trace := by
            refine Finset.sum_congr rfl fun ω₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω₁ _ => ?_
            rw [hXeq]; simp only [law, prodFinDist, shadowTapeLaw, Complex.ofReal_mul]; ring
      _ = ∑ ω₂ : Fin n → J₂, ((∏ t : Fin n, p₂.prob (ω₂ t) : ℝ) : ℂ) *
            ((O * ρ) * cliffordShadowOp (R₂.proj (ω₂ k)).mat * (1 : Operator D)).trace := by
            refine Finset.sum_congr rfl fun ω₂ _ => by
              rw [single_shadow_expect hD R₁ h2₁ hψ O (cliffordShadowOp (R₂.proj (ω₂ k)).mat) i, Matrix.mul_one]
      _ = μ := by
            rw [single_shadow_expect hD R₂ h2₂ hφ (O * ρ) (1 : Operator D) k, Matrix.mul_one]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hUmean : (∑ ω, (law.prob ω : ℂ) * U ω) = μ := by
    simp only [U]
    calc
      ∑ ω, (law.prob ω : ℂ) * ((((n : ℂ) ^ 2)⁻¹) * ∑ ik : Fin n × Fin n, X ik ω)
          = (((n : ℂ) ^ 2)⁻¹) * ∑ ik : Fin n × Fin n, ∑ ω, (law.prob ω : ℂ) * X ik ω := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ik _ => Finset.sum_congr rfl fun ω _ => by ring
      _ = (((n : ℂ) ^ 2)⁻¹) * ∑ _ik : Fin n × Fin n, μ := by
            congr 1; refine Finset.sum_congr rfl fun ik _ => hXmean ik
      _ = μ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hnC]
  have hvar0 := finDist_variance_re_le law U μ hUmean
  rw [show (fun ω => (U ω).re) = bilinearU1Est R₁ R₂ O from funext hU_re] at hvar0
  refine ⟨hvar0.1, ?_⟩
  -- Expand variance over pairs ((i₁, k₁), (i₂, k₂))
  have hU_sub : ∀ ω, U ω - μ = (((n : ℂ) ^ 2)⁻¹) * ∑ ik : Fin n × Fin n, (X ik ω - μ) := by
    intro ω
    simp only [U, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]
    have h1 : (((n : ℂ) ^ 2)⁻¹) * (((n * n : ℕ) : ℂ) * μ) = μ := by
      push_cast; field_simp [hnC]
    rw [h1]
  have hexp_var : (∑ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))).re =
      (1 / ((n : ℝ) ^ 4)) *
        ∑ p₁' : Fin n × Fin n, ∑ p₂' : Fin n × Fin n,
          (∑ ω, (law.prob ω : ℂ) * ((X p₁' ω - μ) * star (X p₂' ω - μ))).re := by
    have hC : (∑ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))) =
        ((1 / ((n : ℝ) ^ 4) : ℝ) : ℂ) *
          ∑ p₁' : Fin n × Fin n, ∑ p₂' : Fin n × Fin n,
            ∑ ω, (law.prob ω : ℂ) * ((X p₁' ω - μ) * star (X p₂' ω - μ)) := by
      have hterm : ∀ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ)) =
          ((1 / ((n : ℝ) ^ 4) : ℝ) : ℂ) *
            ∑ p₁' : Fin n × Fin n, ∑ p₂' : Fin n × Fin n,
              (law.prob ω : ℂ) * ((X p₁' ω - μ) * star (X p₂' ω - μ)) := by
        intro ω
        rw [hU_sub ω, star_mul', star_sum]
        have hst : star (((n : ℂ) ^ 2)⁻¹) = ((n : ℂ) ^ 2)⁻¹ := by
          rw [star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast]
        have hinv4 : ((1 / ((n : ℝ) ^ 4) : ℝ) : ℂ) = ((n : ℂ) ^ 2)⁻¹ * ((n : ℂ) ^ 2)⁻¹ := by
          push_cast; rw [one_div, ← mul_inv]; ring_nf
        rw [hst]
        calc
          (law.prob ω : ℂ) * ((((n : ℂ) ^ 2)⁻¹ * ∑ ik : Fin n × Fin n, (X ik ω - μ)) *
              (((n : ℂ) ^ 2)⁻¹ * ∑ ik : Fin n × Fin n, star (X ik ω - μ)))
              = (((n : ℂ) ^ 2)⁻¹ * ((n : ℂ) ^ 2)⁻¹) *
                  ((law.prob ω : ℂ) * ((∑ ik, (X ik ω - μ)) * (∑ ik, star (X ik ω - μ)))) := by ring
          _ = ((1 / ((n : ℝ) ^ 4) : ℝ) : ℂ) *
                ∑ p₁' : Fin n × Fin n, ∑ p₂' : Fin n × Fin n,
                  (law.prob ω : ℂ) * ((X p₁' ω - μ) * star (X p₂' ω - μ)) := by
              rw [← hinv4]; congr 1
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p₁' _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hterm]; rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁' _ => ?_; exact Finset.sum_comm
    rw [hC, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun p₁' _ => Complex.re_sum _ _
  have hcond_u1 := bilinearU1_cond_second_moment (n := n) hD R₁ h3₁ R₂ h3₂ hψ hφ O hM hB j₁ j₂
  -- Sum over all pairs ((i₁, k₁), (i₂, k₂))
  have hM2_nn : 0 ≤ M2 := by
    have h1 := hM.1 ψ; rw [ketNormSq_unit hψ, mul_one] at h1; exact (ketNormSq_nonneg _).trans h1
  have hB_nn : 0 ≤ B := (hsNormSq_nonneg O).trans hB
  have hpair_le : ∀ p₁' p₂' : Fin n × Fin n,
      (∑ ω, (law.prob ω : ℂ) * ((X p₁' ω - μ) * star (X p₂' ω - μ))).re ≤
        (if p₁'.1 = p₂'.1 ∧ p₁'.2 = p₂'.2 then 12 * (D : ℝ) * B
         else if p₁'.1 = p₂'.1 ∨ p₁'.2 = p₂'.2 then 4 * M2 else 0) := by
    intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    have hcov := twoTape_cov_re_le_cond p₁ p₂ j₁ j₂ {i₁} {i₂} {k₁} {k₂} (X (i₁, k₁)) (X (i₂, k₂)) μ
      (fun a b c d h1 h2 => by simp [hXeq, h1 i₁ (by simp), h2 k₁ (by simp)])
      (fun a b c d h1 h2 => by simp [hXeq, h1 i₂ (by simp), h2 k₂ (by simp)])
      (hXmean (i₁, k₁)) (hXmean (i₂, k₂))
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂
    · subst hi; subst hk
      simp only [and_self, ite_true]
      have h1 := (hcond_u1 (i₁, k₁) ({i₁} ∩ {i₁}) ({k₁} ∩ {k₁}) Finset.inter_subset_left Finset.inter_subset_left).2 (by simp)
      change (∑ ω : (Fin n → J₁) × (Fin n → J₂),
        (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) *
          ((X (i₁, k₁) ω - μ) * star (X (i₁, k₁) ω - μ))).re ≤ 12 * (D : ℝ) * B
      exact hcov.2.trans ((div_le_div_of_nonneg_right (add_le_add h1 h1) (by norm_num)).trans (le_of_eq (by ring)))
    · subst hi
      simp only [hk, and_false, ite_false, true_or, ite_true]
      have hI2 : ({k₁} ∩ {k₂} : Finset (Fin n)) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, rfl⟩; exact hk rfl
      have h1 := (hcond_u1 (i₁, k₁) ({i₁} ∩ {i₁}) ({k₁} ∩ {k₂}) Finset.inter_subset_left Finset.inter_subset_left).1 (by simp [hI2])
      have h2 := (hcond_u1 (i₁, k₂) ({i₁} ∩ {i₁}) ({k₁} ∩ {k₂}) Finset.inter_subset_right Finset.inter_subset_right).1 (by simp [hI2])
      change (∑ ω : (Fin n → J₁) × (Fin n → J₂),
        (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) *
          ((X (i₁, k₁) ω - μ) * star (X (i₁, k₂) ω - μ))).re ≤ 4 * M2
      exact hcov.2.trans ((div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)).trans (le_of_eq (by ring)))
    · subst hk
      simp only [hi, false_and, ite_false, or_true, ite_true]
      have hI1 : ({i₁} ∩ {i₂} : Finset (Fin n)) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, rfl⟩; exact hi rfl
      have h1 := (hcond_u1 (i₁, k₁) ({i₁} ∩ {i₂}) ({k₁} ∩ {k₁}) Finset.inter_subset_left Finset.inter_subset_left).1 (by simp [hI1])
      have h2 := (hcond_u1 (i₂, k₁) ({i₁} ∩ {i₂}) ({k₁} ∩ {k₁}) Finset.inter_subset_right Finset.inter_subset_right).1 (by simp [hI1])
      change (∑ ω : (Fin n → J₁) × (Fin n → J₂),
        (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) *
          ((X (i₁, k₁) ω - μ) * star (X (i₂, k₁) ω - μ))).re ≤ 4 * M2
      exact hcov.2.trans ((div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)).trans (le_of_eq (by ring)))
    · simp only [hi, hk, and_false, or_self, ite_false]
      have hI1 : ({i₁} ∩ {i₂} : Finset (Fin n)) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, rfl⟩; exact hi rfl
      have hI2 : ({k₁} ∩ {k₂} : Finset (Fin n)) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, rfl⟩; exact hk rfl
      have hz := hcov.1 ⟨hI1, hI2⟩
      change (∑ ω : (Fin n → J₁) × (Fin n → J₂),
        (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) * _).re ≤ 0
      rw [hz]; simp
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_bound : ∀ p₁' : Fin n × Fin n,
      (∑ p₂' : Fin n × Fin n,
        (if p₁'.1 = p₂'.1 ∧ p₁'.2 = p₂'.2 then 12 * (D : ℝ) * B
         else if p₁'.1 = p₂'.1 ∨ p₁'.2 = p₂'.2 then 4 * M2 else 0)) ≤
      8 * (n : ℝ) * M2 + 12 * (D : ℝ) * B := by
    intro ⟨i₁, k₁⟩
    rw [Fintype.sum_prod_type]
    have hpt : ∀ i₂ k₂ : Fin n,
        (if i₁ = i₂ ∧ k₁ = k₂ then 12 * (D : ℝ) * B
         else if i₁ = i₂ ∨ k₁ = k₂ then 4 * M2 else 0) ≤
        (if i₁ = i₂ ∧ k₁ = k₂ then 12 * (D : ℝ) * B else 0) +
        (if i₁ = i₂ then 4 * M2 else 0) + (if k₁ = k₂ then 4 * M2 else 0) := by
      intro i₂ k₂
      by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
      linarith
    calc
      _ ≤ ∑ i₂ : Fin n, ∑ k₂ : Fin n,
            ((if i₁ = i₂ ∧ k₁ = k₂ then 12 * (D : ℝ) * B else 0) +
             (if i₁ = i₂ then 4 * M2 else 0) + (if k₁ = k₂ then 4 * M2 else 0)) :=
          Finset.sum_le_sum fun i₂ _ => Finset.sum_le_sum fun k₂ _ => hpt i₂ k₂
      _ = 12 * (D : ℝ) * B + (n : ℝ) * (4 * M2) + (n : ℝ) * (4 * M2) := by
          simp only [Finset.sum_add_distrib]
          have hs1 : (∑ i₂ : Fin n, ∑ k₂ : Fin n, if i₁ = i₂ ∧ k₁ = k₂ then 12 * (D : ℝ) * B else 0) =
              12 * (D : ℝ) * B := by
            rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single k₁]
              · simp
              · intro k₂ _ hk; simp [hk.symm]
              · intro m; exact absurd (Finset.mem_univ _) m
            · intro i₂ _ hi; exact Finset.sum_eq_zero fun k₂ _ => by simp [hi.symm]
            · intro m; exact absurd (Finset.mem_univ _) m
          have hs2 : (∑ i₂ : Fin n, ∑ _k₂ : Fin n, if i₁ = i₂ then 4 * M2 else 0) = (n : ℝ) * (4 * M2) := by
            rw [Finset.sum_eq_single i₁]
            · simp
            · intro i₂ _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi.symm]
            · intro m; exact absurd (Finset.mem_univ _) m
          have hs3 : (∑ _i₂ : Fin n, ∑ k₂ : Fin n, if k₁ = k₂ then 4 * M2 else 0) = (n : ℝ) * (4 * M2) := by
            have hin : (∑ k₂ : Fin n, if k₁ = k₂ then 4 * M2 else 0) = 4 * M2 := by
              rw [Finset.sum_eq_single k₁]
              · simp
              · intro k₂ _ hk; simp [hk.symm]
              · intro m; exact absurd (Finset.mem_univ _) m
            simp [hin]
          rw [hs1, hs2, hs3]
      _ = 8 * (n : ℝ) * M2 + 12 * (D : ℝ) * B := by ring
  calc
    law.variance (bilinearU1Est R₁ R₂ O)
        ≤ (1 / ((n : ℝ) ^ 4)) *
            ∑ p₁' : Fin n × Fin n, ∑ p₂' : Fin n × Fin n,
              (∑ ω, (law.prob ω : ℂ) * ((X p₁' ω - μ) * star (X p₂' ω - μ))).re := by
          rw [← hexp_var]; exact hvar0.2
    _ ≤ (1 / ((n : ℝ) ^ 4)) *
          ∑ _p₁' : Fin n × Fin n, (8 * (n : ℝ) * M2 + 12 * (D : ℝ) * B) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p₁' _ =>
              (Finset.sum_le_sum fun p₂' _ => hpair_le p₁' p₂').trans (hsum_bound p₁'))
            (by positivity)
    _ = 8 * M2 / (n : ℝ) + 12 * (D : ℝ) * B / ((n : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          field_simp [hnr.ne']

private theorem bilinearU3_cond_second_moment {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    {D n : ℕ} (hD : 1 ≤ D)
    {E₁ : FinitePOVM J₁ D} (R₁ : RankOneDecomp E₁) (h3₁ : IsWeighted3Design R₁)
    {E₂ : FinitePOVM J₂ D} (R₂ : RankOneDecomp E₂) (h3₂ : IsWeighted3Design R₂)
    {ψ φ : Fin D → ℂ} (hψ : IsUnitKet ψ) (hφ : IsUnitKet φ) (O : Operator D) {M2 B : ℝ}
    (hM : OpNormSqBound O M2) (hB : hsNormSq O ≤ B) (j₁ : J₁) (j₂ : J₂)
    (ts : (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n))
    (hts : ts ∈ distinctTriples n ×ˢ distinctTriples n)
    (I₁ I₂ : Finset (Fin n))
    (hI1 : I₁ ⊆ ({ts.1.1, ts.1.2.1, ts.1.2.2} : Finset (Fin n)))
    (hI2 : I₂ ⊆ ({ts.2.1, ts.2.2.1, ts.2.2.2} : Finset (Fin n))) :
    let ρ := pureProj ψ
    let σ := pureProj φ
    let hρ := pureProj_isDensityOperator hψ
    let hσ := pureProj_isDensityOperator hφ
    let p₁ := povmRecordLaw E₁ ρ hρ
    let p₂ := povmRecordLaw E₂ σ hσ
    let A₁ : Finset (Fin n) := {ts.1.1, ts.1.2.1, ts.1.2.2}
    let A₂ : Finset (Fin n) := {ts.2.1, ts.2.2.1, ts.2.2.2}
    let X : (Fin n → J₁) × (Fin n → J₂) → ℂ := fun ω =>
      (O * rawShadowProd R₁ ω.1 [ts.1.1, ts.1.2.1, ts.1.2.2] *
        rawShadowProd R₂ ω.2 [ts.2.1, ts.2.2.1, ts.2.2.2]).trace
    let condX : ({u // u ∈ I₁} → J₁) → ({u // u ∈ I₂} → J₂) → ℂ := fun η₁ η₂ =>
      ∑ ξ₁ : {u // u ∈ A₁ \ I₁} → J₁, ∑ ξ₂ : {u // u ∈ A₂ \ I₂} → J₂,
        ((subTapeProb p₁ (A₁ \ I₁) ξ₁ * subTapeProb p₂ (A₂ \ I₂) ξ₂ : ℝ) : ℂ) *
          X (fun u => if hI : u ∈ I₁ then η₁ ⟨u, hI⟩ else if hA : u ∈ A₁ \ I₁ then ξ₁ ⟨u, hA⟩ else j₁,
             fun u => if hI : u ∈ I₂ then η₂ ⟨u, hI⟩ else if hA : u ∈ A₂ \ I₂ then ξ₂ ⟨u, hA⟩ else j₂)
    (1 ≤ I₁.card + I₂.card → I₁.card + I₂.card ≤ 5 →
      (∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condX η₁ η₂)) ≤
        4 * (3 * (D : ℝ)) ^ (I₁.card + I₂.card - 1) * min M2 (hsNormSq O)) ∧
    (I₁.card + I₂.card = 6 →
      (∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ * Complex.normSq (condX η₁ η₂)) ≤
        972 * (D : ℝ) ^ 5 * B) := by
  rcases ts with ⟨t, s⟩
  dsimp only
  let ρ := pureProj ψ; let σ := pureProj φ
  let hρ := pureProj_isDensityOperator hψ; let hσ := pureProj_isDensityOperator hφ
  let p₁ := povmRecordLaw E₁ ρ hρ; let p₂ := povmRecordLaw E₂ σ hσ
  have h2₁ := weighted3Design_isWeighted2Design R₁ h3₁
  have h2₂ := weighted3Design_isWeighted2Design R₂ h3₂
  rcases Finset.mem_product.mp hts with ⟨ht, hs⟩
  have hdt := (Finset.mem_filter.mp ht).2
  have hds := (Finset.mem_filter.mp hs).2
  have hnd1 : ([t.1, t.2.1, t.2.2] : List (Fin n)).Nodup := by
    simp [List.nodup_cons, hdt.1, hdt.2.1, hdt.2.2]
  have hnd2 : ([s.1, s.2.1, s.2.2] : List (Fin n)).Nodup := by
    simp [List.nodup_cons, hds.1, hds.2.1, hds.2.2]
  have htf1 : ([t.1, t.2.1, t.2.2] : List (Fin n)).toFinset = {t.1, t.2.1, t.2.2} := by ext x; simp
  have htf2 : ([s.1, s.2.1, s.2.2] : List (Fin n)).toFinset = {s.1, s.2.1, s.2.2} := by ext x; simp
  have hcond_eq : ∀ η₁ η₂,
      (∑ ξ₁ : {u // u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I₁} → J₁,
       ∑ ξ₂ : {u // u ∈ ({s.1, s.2.1, s.2.2} : Finset (Fin n)) \ I₂} → J₂,
        ((subTapeProb p₁ (({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I₁) ξ₁ *
          subTapeProb p₂ (({s.1, s.2.1, s.2.2} : Finset (Fin n)) \ I₂) ξ₂ : ℝ) : ℂ) *
          (O * rawShadowProd R₁ (fun u => if hI : u ∈ I₁ then η₁ ⟨u, hI⟩ else if hA : u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I₁ then ξ₁ ⟨u, hA⟩ else j₁) [t.1, t.2.1, t.2.2] *
               rawShadowProd R₂ (fun u => if hI : u ∈ I₂ then η₂ ⟨u, hI⟩ else if hA : u ∈ ({s.1, s.2.1, s.2.2} : Finset (Fin n)) \ I₂ then ξ₂ ⟨u, hA⟩ else j₂) [s.1, s.2.1, s.2.2]).trace) =
      (O * condProd R₁ ρ I₁ η₁ [t.1, t.2.1, t.2.2] * condProd R₂ σ I₂ η₂ [s.1, s.2.1, s.2.2]).trace := by
    intro η₁ η₂
    have hc1 := cond_expect_nodup_shadowProd_eq hD R₁ h2₁ hψ j₁ [t.1, t.2.1, t.2.2] hnd1 {t.1, t.2.1, t.2.2} I₁ htf1 hI1 η₁
    have hc2 := cond_expect_nodup_shadowProd_eq hD R₂ h2₂ hφ j₂ [s.1, s.2.1, s.2.2] hnd2 {s.1, s.2.1, s.2.2} I₂ htf2 hI2 η₂
    rw [← hc1, ← hc2]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hmom_eq : (∑ η₁, ∑ η₂, subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ *
      Complex.normSq (O * condProd R₁ ρ I₁ η₁ [t.1, t.2.1, t.2.2] *
        condProd R₂ σ I₂ η₂ [s.1, s.2.1, s.2.2]).trace) =
      expectChainTraceSq O (stepListOf R₁ h3₁ hψ I₁ [t.1, t.2.1, t.2.2] ++
        stepListOf R₂ h3₂ hφ I₂ [s.1, s.2.1, s.2.2]) := by
    have hs2 : ∀ η₁, (∑ η₂, subTapeProb p₂ I₂ η₂ *
        Complex.normSq (O * condProd R₁ ρ I₁ η₁ [t.1, t.2.1, t.2.2] *
          condProd R₂ σ I₂ η₂ [s.1, s.2.1, s.2.2]).trace) =
        expectChainTraceSq (O * condProd R₁ ρ I₁ η₁ [t.1, t.2.1, t.2.2])
          (stepListOf R₂ h3₂ hφ I₂ [s.1, s.2.1, s.2.2]) := by
      intro η₁
      have h := subTape_expectChainTraceSq_nodup R₂ h3₂ hφ [s.1, s.2.1, s.2.2] hnd2 I₂ (htf2.symm ▸ hI2)
        (O * condProd R₁ ρ I₁ η₁ [t.1, t.2.1, t.2.2]) []
      simpa [expectChainTraceSq, List.append_nil] using h
    calc
      _ = ∑ η₁, subTapeProb p₁ I₁ η₁ * ∑ η₂, subTapeProb p₂ I₂ η₂ *
            Complex.normSq (O * condProd R₁ ρ I₁ η₁ [t.1, t.2.1, t.2.2] *
              condProd R₂ σ I₂ η₂ [s.1, s.2.1, s.2.2]).trace := by
            refine Finset.sum_congr rfl fun η₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η₂ _ => by ring
      _ = ∑ η₁, subTapeProb p₁ I₁ η₁ *
            expectChainTraceSq (O * condProd R₁ ρ I₁ η₁ [t.1, t.2.1, t.2.2])
              (stepListOf R₂ h3₂ hφ I₂ [s.1, s.2.1, s.2.2]) :=
            Finset.sum_congr rfl fun η₁ _ => by rw [hs2 η₁]
      _ = _ := subTape_expectChainTraceSq_nodup R₁ h3₁ hψ [t.1, t.2.1, t.2.2] hnd1 I₁ (htf1.symm ▸ hI1) O
            (stepListOf R₂ h3₂ hφ I₂ [s.1, s.2.1, s.2.2])
  let xs := stepListOf R₁ h3₁ hψ I₁ [t.1, t.2.1, t.2.2] ++
    stepListOf R₂ h3₂ hφ I₂ [s.1, s.2.1, s.2.2]
  have hsc : shadowCount xs = I₁.card + I₂.card := by
    dsimp only [xs]
    rw [shadowCount_append,
      shadowCount_stepListOf R₁ h3₁ hψ I₁ [t.1, t.2.1, t.2.2] hnd1 (htf1.symm ▸ hI1),
      shadowCount_stepListOf R₂ h3₂ hφ I₂ [s.1, s.2.1, s.2.2] hnd2 (htf2.symm ▸ hI2)]
  have hlen : xs.length = 6 := by
    dsimp only [xs]
    rw [List.length_append, length_stepListOf, length_stepListOf]; rfl
  have hrew : (∑ η₁ : {u // u ∈ I₁} → J₁, ∑ η₂ : {u // u ∈ I₂} → J₂,
      subTapeProb p₁ I₁ η₁ * subTapeProb p₂ I₂ η₂ *
        Complex.normSq (∑ ξ₁ : {u // u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I₁} → J₁,
          ∑ ξ₂ : {u // u ∈ ({s.1, s.2.1, s.2.2} : Finset (Fin n)) \ I₂} → J₂,
            ((subTapeProb p₁ (({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I₁) ξ₁ *
              subTapeProb p₂ (({s.1, s.2.1, s.2.2} : Finset (Fin n)) \ I₂) ξ₂ : ℝ) : ℂ) *
              (O * rawShadowProd R₁ (fun u => if hI : u ∈ I₁ then η₁ ⟨u, hI⟩ else if hA : u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) \ I₁ then ξ₁ ⟨u, hA⟩ else j₁) [t.1, t.2.1, t.2.2] *
                   rawShadowProd R₂ (fun u => if hI : u ∈ I₂ then η₂ ⟨u, hI⟩ else if hA : u ∈ ({s.1, s.2.1, s.2.2} : Finset (Fin n)) \ I₂ then ξ₂ ⟨u, hA⟩ else j₂) [s.1, s.2.1, s.2.2]).trace)) =
      expectChainTraceSq O xs := by
    rw [← hmom_eq]
    exact Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ =>
      congrArg _ (congrArg Complex.normSq (hcond_eq η₁ η₂))
  refine ⟨fun h1 h5 => le_trans (le_of_eq hrew) ?_, fun h6 => le_trans (le_of_eq hrew) ?_⟩
  · have hb := factor_list_trace_sq_bound_mixed hD hM xs (by omega) (by omega)
    rwa [hsc] at hb
  · have hb := factor_list_trace_sq_bound_general hD xs O (by omega)
    rw [hsc, h6] at hb
    have h972 : 4 * (3 * (D : ℝ)) ^ (6 - 1) * hsNormSq O = 972 * (D : ℝ) ^ 5 * hsNormSq O := by ring
    rw [h972] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hB (by positivity))

/-- **Eqs. (30)–(31) & Appendix D.5 Eqs. (D55)–(D56) (Order `m = 3` Bilinear U-Statistic Unbiasedness & Variance)**:
For ANY two independent weighted 3-design ensembles on pure states `ρ = |ψ⟩⟨ψ|` and `σ = |φ⟩⟨φ|`,
`n ≥ 3`, and observable `O` with `OpNormSqBound O M2` and `hsNormSq O ≤ B`:
1. `𝔼[bilinearU3Est] = (O * ρ * σ).trace.re` (unbiased!);
2. `Var[bilinearU3Est] ≤ C₁ * M2 / n + C₂ * D⁵ * B / n⁶` (with explicit non-asymptotic constants
   `C₁ = 46656000` and `C₂ = 64371600`, absorbing ALL intermediate overlap orders `1 ≤ a + b ≤ 5`!). -/
theorem bilinearU3_unbiased_and_variance {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    {D n : ℕ} (hD : 1 ≤ D) (hn : 3 ≤ n)
    {E₁ : FinitePOVM J₁ D} (R₁ : RankOneDecomp E₁) (h3₁ : IsWeighted3Design R₁)
    {E₂ : FinitePOVM J₂ D} (R₂ : RankOneDecomp E₂) (h3₂ : IsWeighted3Design R₂)
    {ψ φ : Fin D → ℂ} (hψ : IsUnitKet ψ) (hφ : IsUnitKet φ) (O : Operator D) {M2 B : ℝ}
    (hM : OpNormSqBound O M2) (hB : hsNormSq O ≤ B) :
    let ρ := pureProj ψ
    let σ := pureProj φ
    let hρ := pureProj_isDensityOperator hψ
    let hσ := pureProj_isDensityOperator hφ
    let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
    law.expect (bilinearU3Est R₁ R₂ O) = (O * ρ * σ).trace.re ∧
    law.variance (bilinearU3Est R₁ R₂ O) ≤
      (84000000 : ℝ) * M2 / (n : ℝ) + (102000000 : ℝ) * (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) := by
  dsimp only
  let ρ := pureProj ψ
  let σ := pureProj φ
  let hρ := pureProj_isDensityOperator hψ
  let hσ := pureProj_isDensityOperator hφ
  let p₁ := povmRecordLaw E₁ ρ hρ
  let p₂ := povmRecordLaw E₂ σ hσ
  let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
  have h2₁ := weighted3Design_isWeighted2Design R₁ h3₁
  have h2₂ := weighted3Design_isWeighted2Design R₂ h3₂
  have hJ1 : Nonempty J₁ := by
    by_contra h; have : IsEmpty J₁ := not_nonempty_iff.mp h; have := p₁.sum_one; simp at this
  have hJ2 : Nonempty J₂ := by
    by_contra h; have : IsEmpty J₂ := not_nonempty_iff.mp h; have := p₂.sum_one; simp at this
  obtain ⟨j₁⟩ := hJ1; obtain ⟨j₂⟩ := hJ2
  let μ : ℂ := (O * ρ * σ).trace
  let S3 := distinctTriples n
  have hS3_pos : 0 < S3.card := by
    rw [card_distinctTriples]
    have h1 : 0 < n := by omega
    have h2' : 0 < n - 1 := by omega
    have h3' : 0 < n - 2 := by omega
    positivity
  have hS3_ne : (S3.card : ℂ) ≠ 0 := by exact_mod_cast hS3_pos.ne'
  let X : (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n) → (Fin n → J₁) × (Fin n → J₂) → ℂ :=
    fun ts ω => (O * rawShadowProd R₁ ω.1 [ts.1.1, ts.1.2.1, ts.1.2.2] *
      rawShadowProd R₂ ω.2 [ts.2.1, ts.2.2.1, ts.2.2.2]).trace
  have hXeq : ∀ ts ω, X ts ω =
      (O * cliffordShadowOp (R₁.proj (ω.1 ts.1.1)).mat *
        cliffordShadowOp (R₁.proj (ω.1 ts.1.2.1)).mat *
        cliffordShadowOp (R₁.proj (ω.1 ts.1.2.2)).mat *
        cliffordShadowOp (R₂.proj (ω.2 ts.2.1)).mat *
        cliffordShadowOp (R₂.proj (ω.2 ts.2.2.1)).mat *
        cliffordShadowOp (R₂.proj (ω.2 ts.2.2.2)).mat).trace := fun ts ω => by
    simp [X, rawShadowProd, Matrix.mul_assoc]
  let S3p := S3 ×ˢ S3
  let U : (Fin n → J₁) × (Fin n → J₂) → ℂ := fun ω =>
    (((S3.card : ℂ) ^ 2)⁻¹) * ∑ ts ∈ S3p, X ts ω
  have hU_re : ∀ ω, (U ω).re = bilinearU3Est R₁ R₂ O ω := fun ω => by
    simp only [U, bilinearU3Est, S3p, S3, Finset.sum_product, hXeq]
  have hXmean : ∀ ts ∈ S3p, (∑ ω, (law.prob ω : ℂ) * X ts ω) = μ := by
    rintro ⟨t, s⟩ hts
    rcases Finset.mem_product.mp hts with ⟨ht, hs⟩
    have hdt := (Finset.mem_filter.mp ht).2
    have hds := (Finset.mem_filter.mp hs).2
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have ht1 : ∀ ω₂ : Fin n → J₂, (∑ ω₁ : Fin n → J₁, ((shadowTapeLaw E₁ ρ hρ n).prob ω₁ : ℂ) *
        X (t, s) (ω₁, ω₂)) = (O * ρ * rawShadowProd R₂ ω₂ [s.1, s.2.1, s.2.2]).trace := by
      intro ω₂
      let M₂ := rawShadowProd R₂ ω₂ [s.1, s.2.1, s.2.2]
      have hcyc : ∀ ω₁, X (t, s) (ω₁, ω₂) =
          ((M₂ * O) * cliffordShadowOp (R₁.proj (ω₁ t.1)).mat *
            cliffordShadowOp (R₁.proj (ω₁ t.2.1)).mat *
            cliffordShadowOp (R₁.proj (ω₁ t.2.2)).mat).trace := by
        intro ω₁
        simp only [X, M₂, rawShadowProd]
        rw [Matrix.trace_mul_comm]
        congr 1; simp [Matrix.mul_assoc]
      simp_rw [hcyc]
      rw [triple_shadow_expect hD R₁ h2₁ hψ (M₂ * O) hdt.1 hdt.2.1 hdt.2.2,
        Matrix.mul_assoc, Matrix.trace_mul_comm]
    calc
      ∑ ω₂, ∑ ω₁, (law.prob (ω₁, ω₂) : ℂ) * X (t, s) (ω₁, ω₂)
          = ∑ ω₂, ((shadowTapeLaw E₂ σ hσ n).prob ω₂ : ℂ) *
              ∑ ω₁, ((shadowTapeLaw E₁ ρ hρ n).prob ω₁ : ℂ) * X (t, s) (ω₁, ω₂) := by
            refine Finset.sum_congr rfl fun ω₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω₁ _ => ?_
            simp only [law, prodFinDist, Complex.ofReal_mul]; ring
      _ = ∑ ω₂, ((shadowTapeLaw E₂ σ hσ n).prob ω₂ : ℂ) *
            ((O * ρ) * cliffordShadowOp (R₂.proj (ω₂ s.1)).mat *
              cliffordShadowOp (R₂.proj (ω₂ s.2.1)).mat *
              cliffordShadowOp (R₂.proj (ω₂ s.2.2)).mat).trace := by
            refine Finset.sum_congr rfl fun ω₂ _ => by
              rw [ht1 ω₂]; simp [rawShadowProd, Matrix.mul_assoc]
      _ = μ := triple_shadow_expect hD R₂ h2₂ hφ (O * ρ) hds.1 hds.2.1 hds.2.2
  have hS3p_card : (S3p.card : ℂ) = (S3.card : ℂ) ^ 2 := by
    simp [S3p, Finset.card_product, sq]
  have hUmean : (∑ ω, (law.prob ω : ℂ) * U ω) = μ := by
    simp only [U]
    calc
      ∑ ω, (law.prob ω : ℂ) * ((((S3.card : ℂ) ^ 2)⁻¹) * ∑ ts ∈ S3p, X ts ω)
          = (((S3.card : ℂ) ^ 2)⁻¹) * ∑ ts ∈ S3p, ∑ ω, (law.prob ω : ℂ) * X ts ω := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ts _ => Finset.sum_congr rfl fun ω _ => by ring
      _ = (((S3.card : ℂ) ^ 2)⁻¹) * ∑ _ts ∈ S3p, μ := by congr 1; exact Finset.sum_congr rfl hXmean
      _ = μ := by simp [hS3p_card, hS3_ne]
  have hvar0 := finDist_variance_re_le law U μ hUmean
  rw [show (fun ω => (U ω).re) = bilinearU3Est R₁ R₂ O from funext hU_re] at hvar0
  refine ⟨hvar0.1, ?_⟩
  -- Expand variance as double sum over S3p
  have hU_sub : ∀ ω, U ω - μ = (((S3.card : ℂ) ^ 2)⁻¹) * ∑ ts ∈ S3p, (X ts ω - μ) := by
    intro ω
    simp only [U, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS3p_card, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hS3_ne), one_mul]
  have hexp_var : (∑ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))).re =
      (1 / ((S3.card : ℝ) ^ 4)) *
        ∑ ts₁ ∈ S3p, ∑ ts₂ ∈ S3p,
          (∑ ω, (law.prob ω : ℂ) * ((X ts₁ ω - μ) * star (X ts₂ ω - μ))).re := by
    have hC : (∑ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ))) =
        ((1 / ((S3.card : ℝ) ^ 4) : ℝ) : ℂ) *
          ∑ ts₁ ∈ S3p, ∑ ts₂ ∈ S3p,
            ∑ ω, (law.prob ω : ℂ) * ((X ts₁ ω - μ) * star (X ts₂ ω - μ)) := by
      have hterm : ∀ ω, (law.prob ω : ℂ) * ((U ω - μ) * star (U ω - μ)) =
          ((1 / ((S3.card : ℝ) ^ 4) : ℝ) : ℂ) *
            ∑ ts₁ ∈ S3p, ∑ ts₂ ∈ S3p, (law.prob ω : ℂ) * ((X ts₁ ω - μ) * star (X ts₂ ω - μ)) := by
        intro ω
        rw [hU_sub ω, star_mul', star_sum]
        have hst : star (((S3.card : ℂ) ^ 2)⁻¹) = ((S3.card : ℂ) ^ 2)⁻¹ := by
          rw [star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast]
        have hinv4 : ((1 / ((S3.card : ℝ) ^ 4) : ℝ) : ℂ) = ((S3.card : ℂ) ^ 2)⁻¹ * ((S3.card : ℂ) ^ 2)⁻¹ := by
          push_cast; rw [one_div, ← mul_inv]; ring_nf
        rw [hst]
        calc
          (law.prob ω : ℂ) * ((((S3.card : ℂ) ^ 2)⁻¹ * ∑ ts ∈ S3p, (X ts ω - μ)) *
              (((S3.card : ℂ) ^ 2)⁻¹ * ∑ ts ∈ S3p, star (X ts ω - μ)))
              = (((S3.card : ℂ) ^ 2)⁻¹ * ((S3.card : ℂ) ^ 2)⁻¹) *
                  ((law.prob ω : ℂ) * ((∑ ts ∈ S3p, (X ts ω - μ)) * (∑ ts ∈ S3p, star (X ts ω - μ)))) := by ring
          _ = ((1 / ((S3.card : ℝ) ^ 4) : ℝ) : ℂ) *
                ∑ ts₁ ∈ S3p, ∑ ts₂ ∈ S3p, (law.prob ω : ℂ) * ((X ts₁ ω - μ) * star (X ts₂ ω - μ)) := by
              rw [← hinv4]; congr 1
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ts₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hterm]; rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ts₁ _ => ?_; exact Finset.sum_comm
    rw [hC, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun ts₁ _ => Complex.re_sum _ _
  -- Universal conditional second moment for ANY (t, s) ∈ S3 × S3 and ANY (I₁, I₂) with k = I₁.card + I₂.card!
  let Meff := min M2 (hsNormSq O)
  have hMeff_nn : 0 ≤ Meff := le_min (by
    have h1 := hM.1 ψ; rw [ketNormSq_unit hψ, mul_one] at h1; exact (ketNormSq_nonneg _).trans h1)
    (hsNormSq_nonneg O)
  have hMeff_M2 : Meff ≤ M2 := min_le_left _ _
  have hMeff_B : Meff ≤ B := (min_le_right _ _).trans hB
  have hB_nn : 0 ≤ B := (hsNormSq_nonneg O).trans hB
  have hcond_b3 := bilinearU3_cond_second_moment (n := n) hD R₁ h3₁ R₂ h3₂ hψ hφ O hM hB j₁ j₂
  -- Partition ts₂ ∈ S3 × S3 by (a, b) ∈ Fin 4 × Fin 4 for each fixed ts₁ ∈ S3 × S3!
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS3r : (0 : ℝ) < (S3.card : ℝ) := by exact_mod_cast hS3_pos
  have hper_ts1 : ∀ ts₁ ∈ S3p,
      (∑ ts₂ ∈ S3p, (∑ ω, (law.prob ω : ℂ) * ((X ts₁ ω - μ) * star (X ts₂ ω - μ))).re) / ((S3.card : ℝ) ^ 2) ≤
        (84000000 : ℝ) * M2 / (n : ℝ) + (102000000 : ℝ) * (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) := by
    rintro ⟨t₁, s₁⟩ hts₁
    let A₁ : Finset (Fin n) := {t₁.1, t₁.2.1, t₁.2.2}
    let A₂ : Finset (Fin n) := {s₁.1, s₁.2.1, s₁.2.2}
    let w : ℕ → ℕ → ℝ := fun a b =>
      if a + b = 0 then 0
      else if a + b ≤ 5 then 4 * (3 * (D : ℝ)) ^ (a + b - 1) * Meff
      else 972 * (D : ℝ) ^ 5 * B
    have hw_nn : ∀ a b, 0 ≤ w a b := fun a b => by
      dsimp only [w]; split_ifs <;> positivity
    have hcov_ts : ∀ ts₂ ∈ S3p,
        (∑ ω, (law.prob ω : ℂ) * ((X (t₁, s₁) ω - μ) * star (X ts₂ ω - μ))).re ≤
          w ({ts₂.1.1, ts₂.1.2.1, ts₂.1.2.2} ∩ A₁).card ({ts₂.2.1, ts₂.2.2.1, ts₂.2.2.2} ∩ A₂).card := by
      rintro ⟨t₂, s₂⟩ hts₂
      let B₁ : Finset (Fin n) := {t₂.1, t₂.2.1, t₂.2.2}
      let B₂ : Finset (Fin n) := {s₂.1, s₂.2.1, s₂.2.2}
      have hcov := twoTape_cov_re_le_cond p₁ p₂ j₁ j₂ A₁ B₁ A₂ B₂ (X (t₁, s₁)) (X (t₂, s₂)) μ
        (fun a b c d h1 h2 => by
          simp [X, rawShadowProd, h1 t₁.1 (by simp [A₁]), h1 t₁.2.1 (by simp [A₁]),
            h1 t₁.2.2 (by simp [A₁]), h2 s₁.1 (by simp [A₂]), h2 s₁.2.1 (by simp [A₂]),
            h2 s₁.2.2 (by simp [A₂])])
        (fun a b c d h1 h2 => by
          simp [X, rawShadowProd, h1 t₂.1 (by simp [B₁]), h1 t₂.2.1 (by simp [B₁]),
            h1 t₂.2.2 (by simp [B₁]), h2 s₂.1 (by simp [B₂]), h2 s₂.2.1 (by simp [B₂]),
            h2 s₂.2.2 (by simp [B₂])])
        (hXmean (t₁, s₁) hts₁) (hXmean (t₂, s₂) hts₂)
      have hc1 : (B₁ ∩ A₁).card = (A₁ ∩ B₁).card := by rw [Finset.inter_comm]
      have hc2 : (B₂ ∩ A₂).card = (A₂ ∩ B₂).card := by rw [Finset.inter_comm]
      change (∑ ω : (Fin n → J₁) × (Fin n → J₂),
        (((∏ t : Fin n, p₁.prob (ω.1 t)) * (∏ t : Fin n, p₂.prob (ω.2 t)) : ℝ) : ℂ) *
          ((X (t₁, s₁) ω - μ) * star (X (t₂, s₂) ω - μ))).re ≤ w (B₁ ∩ A₁).card (B₂ ∩ A₂).card
      rw [hc1, hc2]
      have hle1 : (A₁ ∩ B₁).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by
          calc A₁.card ≤ ({t₁.2.1, t₁.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({t₁.2.2} : Finset (Fin n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp)
      have hle2 : (A₂ ∩ B₂).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by
          calc A₂.card ≤ ({s₁.2.1, s₁.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({s₁.2.2} : Finset (Fin n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp)
      dsimp only [w]
      by_cases hk0 : (A₁ ∩ B₁).card + (A₂ ∩ B₂).card = 0
      · simp only [hk0, ite_true]
        have hI1 : A₁ ∩ B₁ = ∅ := Finset.card_eq_zero.mp (by omega)
        have hI2 : A₂ ∩ B₂ = ∅ := Finset.card_eq_zero.mp (by omega)
        have hz := hcov.1 ⟨hI1, hI2⟩
        rw [hz]; simp
      · simp only [hk0, ite_false]
        by_cases hk5 : (A₁ ∩ B₁).card + (A₂ ∩ B₂).card ≤ 5
        · simp only [hk5, ite_true]
          have hb1 := (hcond_b3 (t₁, s₁) hts₁ (A₁ ∩ B₁) (A₂ ∩ B₂)
            Finset.inter_subset_left Finset.inter_subset_left).1 (by omega) hk5
          have hb2 := (hcond_b3 (t₂, s₂) hts₂ (A₁ ∩ B₁) (A₂ ∩ B₂)
            Finset.inter_subset_right Finset.inter_subset_right).1 (by omega) hk5
          exact hcov.2.trans ((div_le_div_of_nonneg_right (add_le_add hb1 hb2) (by norm_num)).trans (le_of_eq (by ring)))
        · simp only [hk5, ite_false]
          have hk6 : (A₁ ∩ B₁).card + (A₂ ∩ B₂).card = 6 := by omega
          have hb1 := (hcond_b3 (t₁, s₁) hts₁ (A₁ ∩ B₁) (A₂ ∩ B₂)
            Finset.inter_subset_left Finset.inter_subset_left).2 hk6
          have hb2 := (hcond_b3 (t₂, s₂) hts₂ (A₁ ∩ B₁) (A₂ ∩ B₂)
            Finset.inter_subset_right Finset.inter_subset_right).2 hk6
          exact hcov.2.trans ((div_le_div_of_nonneg_right (add_le_add hb1 hb2) (by norm_num)).trans (le_of_eq (by ring)))
    -- Group sum over ts₂ ∈ S3 × S3 by (a, b) ∈ Fin 4 × Fin 4
    let fiberA : Fin 4 → Finset (Fin n × Fin n × Fin n) :=
      fun a => S3.filter fun t₂ => ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card = a.val
    let fiberB : Fin 4 → Finset (Fin n × Fin n × Fin n) :=
      fun b => S3.filter fun s₂ => ({s₂.1, s₂.2.1, s₂.2.2} ∩ A₂).card = b.val
    have hsum_group : (∑ ts₂ ∈ S3p,
        w ({ts₂.1.1, ts₂.1.2.1, ts₂.1.2.2} ∩ A₁).card ({ts₂.2.1, ts₂.2.2.1, ts₂.2.2.2} ∩ A₂).card) =
        ∑ a : Fin 4, ∑ b : Fin 4, ((fiberA a).card : ℝ) * ((fiberB b).card : ℝ) * w a.val b.val := by
      have hcard_lt : ∀ t₂ : Fin n × Fin n × Fin n, ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card < 4 := fun t₂ => by
        have hle : ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card ≤ A₁.card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 : A₁.card ≤ 3 := by
          calc A₁.card ≤ ({t₁.2.1, t₁.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({t₁.2.2} : Finset (Fin n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
        omega
      have hcard_lt2 : ∀ s₂ : Fin n × Fin n × Fin n, ({s₂.1, s₂.2.1, s₂.2.2} ∩ A₂).card < 4 := fun s₂ => by
        have hle : ({s₂.1, s₂.2.1, s₂.2.2} ∩ A₂).card ≤ A₂.card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 : A₂.card ≤ 3 := by
          calc A₂.card ≤ ({s₁.2.1, s₁.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({s₁.2.2} : Finset (Fin n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
        omega
      rw [show S3p = S3 ×ˢ S3 from rfl, Finset.sum_product]
      have hpt : ∀ t₂ ∈ S3, ∀ s₂ ∈ S3,
          w ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card ({s₂.1, s₂.2.1, s₂.2.2} ∩ A₂).card =
          ∑ a : Fin 4, ∑ b : Fin 4,
            if t₂ ∈ fiberA a ∧ s₂ ∈ fiberB b then w a.val b.val else 0 := by
        intro t₂ ht₂ s₂ hs₂
        let a₀ : Fin 4 := ⟨({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card, hcard_lt t₂⟩
        let b₀ : Fin 4 := ⟨({s₂.1, s₂.2.1, s₂.2.2} ∩ A₂).card, hcard_lt2 s₂⟩
        rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single b₀]
          · simp [a₀, b₀, fiberA, fiberB, ht₂, hs₂]
          · intro b _ hb
            have : s₂ ∉ fiberB b := fun hm => hb (Fin.ext (Finset.mem_filter.mp hm).2.symm)
            simp [this]
          · intro m; exact absurd (Finset.mem_univ _) m
        · intro a _ ha
          exact Finset.sum_eq_zero fun b _ => by
            have : t₂ ∉ fiberA a := fun hm => ha (Fin.ext (Finset.mem_filter.mp hm).2.symm)
            simp [this]
        · intro m; exact absurd (Finset.mem_univ _) m
      calc
        ∑ t₂ ∈ S3, ∑ s₂ ∈ S3, w ({t₂.1, t₂.2.1, t₂.2.2} ∩ A₁).card ({s₂.1, s₂.2.1, s₂.2.2} ∩ A₂).card
            = ∑ t₂ ∈ S3, ∑ s₂ ∈ S3, ∑ a : Fin 4, ∑ b : Fin 4,
                if t₂ ∈ fiberA a ∧ s₂ ∈ fiberB b then w a.val b.val else 0 :=
              Finset.sum_congr rfl fun t₂ ht₂ => Finset.sum_congr rfl fun s₂ hs₂ => hpt t₂ ht₂ s₂ hs₂
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ t₂ ∈ S3, ∑ s₂ ∈ S3,
              if t₂ ∈ fiberA a ∧ s₂ ∈ fiberB b then w a.val b.val else 0 := by
              trans (∑ t₂ ∈ S3, ∑ a : Fin 4, ∑ b : Fin 4, ∑ s₂ ∈ S3,
                  if t₂ ∈ fiberA a ∧ s₂ ∈ fiberB b then w a.val b.val else 0)
              · refine Finset.sum_congr rfl fun t₂ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ((fiberA a).card : ℝ) * ((fiberB b).card : ℝ) * w a.val b.val := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              have hA_inter : S3 ∩ fiberA a = fiberA a := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
              have hB_inter : S3 ∩ fiberB b = fiberB b := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
              have hinner : ∀ t₂ ∈ S3,
                  (∑ s₂ ∈ S3, if t₂ ∈ fiberA a ∧ s₂ ∈ fiberB b then w a.val b.val else 0) =
                  if t₂ ∈ fiberA a then ((fiberB b).card : ℝ) * w a.val b.val else 0 := by
                intro t₂ _
                by_cases ht : t₂ ∈ fiberA a
                · simp only [ht, true_and, ite_true, Finset.sum_ite_mem, hB_inter, Finset.sum_const, nsmul_eq_mul]
                · simp [ht]
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_mem, hA_inter]
              simp only [Finset.sum_const, nsmul_eq_mul]
              ring
    have hM2_nn : 0 ≤ M2 := hMeff_nn.trans hMeff_M2
    have hterm_ab : ∀ a b : Fin 4,
        (135 / (n : ℝ) ^ a.val) * (135 / (n : ℝ) ^ b.val) * w a.val b.val ≤
          if a.val + b.val = 0 then 0
          else if a.val + b.val ≤ 5 then
            5904900 * (M2 / (n : ℝ) + (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6))
          else 17714700 * ((D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6)) := by
      intro a b
      dsimp only [w]
      by_cases h0 : a.val + b.val = 0
      · simp [h0]
      · simp only [h0, ite_false]
        by_cases h5 : a.val + b.val ≤ 5
        · simp only [h5, ite_true]
          have hp := pow_le_one_add_pow (by positivity : (0 : ℝ) ≤ (D : ℝ) / (n : ℝ))
            (by omega : a.val + b.val - 1 ≤ 5)
          have h3p : (3 : ℝ) ^ (a.val + b.val - 1) ≤ (3 : ℝ) ^ 4 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hpow_n : (n : ℝ) ^ a.val * (n : ℝ) ^ b.val = (n : ℝ) * (n : ℝ) ^ (a.val + b.val - 1) := by
            rw [← pow_add]
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a.val + b.val), pow_succ']
          have h1 : (135 / (n : ℝ) ^ a.val) * (135 / (n : ℝ) ^ b.val) *
              (4 * (3 * (D : ℝ)) ^ (a.val + b.val - 1) * Meff) =
              72900 * (3 : ℝ) ^ (a.val + b.val - 1) *
                ((Meff / (n : ℝ)) * ((D : ℝ) / (n : ℝ)) ^ (a.val + b.val - 1)) := by
            rw [mul_pow, div_pow]
            calc
              (135 / (n : ℝ) ^ a.val) * (135 / (n : ℝ) ^ b.val) *
                  (4 * ((3 : ℝ) ^ (a.val + b.val - 1) * (D : ℝ) ^ (a.val + b.val - 1)) * Meff)
                  = 72900 * (3 : ℝ) ^ (a.val + b.val - 1) *
                      (Meff * (D : ℝ) ^ (a.val + b.val - 1) / ((n : ℝ) ^ a.val * (n : ℝ) ^ b.val)) := by ring
              _ = 72900 * (3 : ℝ) ^ (a.val + b.val - 1) *
                    (Meff * (D : ℝ) ^ (a.val + b.val - 1) / ((n : ℝ) * (n : ℝ) ^ (a.val + b.val - 1))) := by
                  rw [hpow_n]
              _ = _ := by ring
          rw [h1]
          have h2 : (Meff / (n : ℝ)) * ((D : ℝ) / (n : ℝ)) ^ (a.val + b.val - 1) ≤
              M2 / (n : ℝ) + (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) := by
            calc
              (Meff / (n : ℝ)) * ((D : ℝ) / (n : ℝ)) ^ (a.val + b.val - 1)
                  ≤ (Meff / (n : ℝ)) * (1 + ((D : ℝ) / (n : ℝ)) ^ 5) :=
                    mul_le_mul_of_nonneg_left hp (by positivity)
              _ = Meff / (n : ℝ) + (D : ℝ) ^ 5 * Meff / ((n : ℝ) ^ 6) := by rw [div_pow]; ring
              _ ≤ M2 / (n : ℝ) + (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) := by
                    have ha := div_le_div_of_nonneg_right hMeff_M2 hnr.le
                    have hb := div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hMeff_B (pow_nonneg (Nat.cast_nonneg D) 5)) (pow_nonneg hnr.le 6)
                    linarith
          have hc : 72900 * (3 : ℝ) ^ (a.val + b.val - 1) ≤ 5904900 := by
            have : (3 : ℝ) ^ 4 = 81 := by norm_num
            nlinarith
          have h2nn : 0 ≤ M2 / (n : ℝ) + (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) := by positivity
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
            (mul_le_mul_of_nonneg_right hc h2nn)
        · simp only [h5, ite_false]
          have h6 : a.val + b.val = 6 := by omega
          have hpow6 : (n : ℝ) ^ a.val * (n : ℝ) ^ b.val = (n : ℝ) ^ 6 := by rw [← pow_add, h6]
          calc
            (135 / (n : ℝ) ^ a.val) * (135 / (n : ℝ) ^ b.val) * (972 * (D : ℝ) ^ 5 * B)
                = 17714700 * ((D : ℝ) ^ 5 * B / ((n : ℝ) ^ a.val * (n : ℝ) ^ b.val)) := by ring
            _ = 17714700 * ((D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6)) := by rw [hpow6]
            _ ≤ _ := le_rfl
    -- Conclude by summing hterm_ab over Fin 4 × Fin 4 (14 intermediate + 1 top term:
    -- 14 * 5904900 = 82668600 ≤ 84000000, and 82668600 + 17714700 = 100383300 ≤ 102000000!)
    have hsum_ab : (∑ a : Fin 4, ∑ b : Fin 4,
        (if a.val + b.val = 0 then (0 : ℝ)
         else if a.val + b.val ≤ 5 then 5904900 * (M2 / (n : ℝ) + (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6))
         else 17714700 * ((D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6)))) ≤
        (84000000 : ℝ) * M2 / (n : ℝ) + (102000000 : ℝ) * (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) := by
      simp only [Fin.sum_univ_four]
      norm_num
      have h1 : 0 ≤ M2 / (n : ℝ) := div_nonneg hM2_nn hnr.le
      have h2 : 0 ≤ (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) :=
        div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg D) 5) hB_nn) (pow_nonneg hnr.le 6)
      have hrew : (84000000 : ℝ) * M2 / (n : ℝ) + (102000000 : ℝ) * (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) =
          84000000 * (M2 / (n : ℝ)) + 102000000 * ((D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6)) := by ring
      rw [hrew]
      linarith
    calc
      (∑ ts₂ ∈ S3p, (∑ ω, (law.prob ω : ℂ) * ((X (t₁, s₁) ω - μ) * star (X ts₂ ω - μ))).re) / ((S3.card : ℝ) ^ 2)
          ≤ (∑ ts₂ ∈ S3p, w ({ts₂.1.1, ts₂.1.2.1, ts₂.1.2.2} ∩ A₁).card ({ts₂.2.1, ts₂.2.2.1, ts₂.2.2.2} ∩ A₂).card) / ((S3.card : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hcov_ts) (sq_nonneg _)
      _ = ∑ a : Fin 4, ∑ b : Fin 4,
            (((fiberA a).card : ℝ) / (S3.card : ℝ)) * (((fiberB b).card : ℝ) / (S3.card : ℝ)) * w a.val b.val := by
            rw [hsum_group, Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (135 / (n : ℝ) ^ a.val) * (135 / (n : ℝ) ^ b.val) * w a.val b.val := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (hw_nn a.val b.val)
            exact mul_le_mul (triple_overlap_ratio_le hn t₁ a.val) (triple_overlap_ratio_le hn s₁ b.val)
              (div_nonneg (Nat.cast_nonneg _) hS3r.le) (div_nonneg (by norm_num) (pow_nonneg hnr.le _))
      _ ≤ _ := (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm_ab a b).trans hsum_ab
  calc
    law.variance (bilinearU3Est R₁ R₂ O)
        ≤ (1 / ((S3.card : ℝ) ^ 4)) *
            ∑ ts₁ ∈ S3p, ∑ ts₂ ∈ S3p,
              (∑ ω, (law.prob ω : ℂ) * ((X ts₁ ω - μ) * star (X ts₂ ω - μ))).re := by
          rw [← hexp_var]; exact hvar0.2
    _ = (1 / ((S3.card : ℝ) ^ 2)) *
          ∑ ts₁ ∈ S3p, ((∑ ts₂ ∈ S3p, (∑ ω, (law.prob ω : ℂ) * ((X ts₁ ω - μ) * star (X ts₂ ω - μ))).re) / ((S3.card : ℝ) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ts₁ _ => by ring
    _ ≤ (1 / ((S3.card : ℝ) ^ 2)) *
          ∑ _ts₁ ∈ S3p, ((84000000 : ℝ) * M2 / (n : ℝ) + (102000000 : ℝ) * (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_ts1) (by positivity)
    _ = (84000000 : ℝ) * M2 / (n : ℝ) + (102000000 : ℝ) * (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) := by
          simp only [Finset.sum_const, nsmul_eq_mul, S3p, Finset.card_product, Nat.cast_mul]
          field_simp [hS3r.ne']

/-! ## Section 6: Simultaneous `K`-Observable Median-of-Means Sample Complexities (Eqs. (26), (28)–(31)) -/

/-- Whenever a block estimator already achieves `Var ≤ ε² / 16`, `medianBlockSize (ε² / 16) ε = 1`,
so `shared_shot_median_confidence` requires only `2 * medianHalfWidth K δ + 1 = O(log(K / δ))`
independent blocks of `n` shadows each! -/
theorem medianBlockSize_quarter_sq {ε : ℝ} (hε : 0 < ε) :
    medianBlockSize (ε ^ 2 / 16) ε = 1 := by
  simp only [medianBlockSize]
  have h1 : 16 * (ε ^ 2 / 16) / ε ^ 2 = 1 := by field_simp [hε.ne']
  rw [h1]
  have hc : ⌈(1 : ℝ)⌉₊ = 1 := by norm_num
  rw [hc, max_self]

/-- **Eq. (26) & Eq. (D25) (Simultaneous `K`-Observable Median-of-Means for `m = 2` Linear U-Statistics)**:
Using `2 * medianHalfWidth K δ + 1 = O(log(K / δ))` independent blocks of
`n ≥ max(2, 1024 M2 / ε², ⌈40 √(D B) / ε⌉)` global Clifford shadows, `linearU2Est` estimates all `K`
observables simultaneously within additive error `ε` with failure probability `≤ δ`. -/
theorem linearU2_median_sample_complexity {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {D n : ℕ} (hD : 1 ≤ D) (hn : 2 ≤ n)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (Os : Z → Operator D) {M2 B ε δ : ℝ}
    (hM : ∀ z, OpNormSqBound (Os z) M2) (hB : ∀ z, hsNormSq (Os z) ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn1 : 1024 * M2 / ε ^ 2 ≤ (n : ℝ))
    (hn2 : 40 * Real.sqrt ((D : ℝ) * B) / ε ≤ (n : ℝ)) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let law := shadowTapeLaw E ρ hρ n
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (linearU2Est R (Os z)) r 1 record - (Os z * ρ).trace.re|),
      (sharedShotLaw law r 1).prob record) ≤ δ := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let law := shadowTapeLaw E ρ hρ n
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_nn : 0 ≤ B := (hsNormSq_nonneg (Os (Classical.arbitrary Z))).trans (hB _)
  have hmean : ∀ z, law.expect (linearU2Est R (Os z)) = (Os z * ρ).trace.re := fun z =>
    (linearU2_unbiased_and_variance hD hn R h3 hψ (Os z) (hM z) (hB z)).1
  have hvar : ∀ z, law.variance (linearU2Est R (Os z)) ≤ ε ^ 2 / 16 := by
    intro z
    have hv := (linearU2_unbiased_and_variance hD hn R h3 hψ (Os z) (hM z) (hB z)).2
    have ht1 : 32 * M2 / (n : ℝ) ≤ ε ^ 2 / 32 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hn1
      rw [div_le_iff₀ hnr]; linarith
    have ht2 : 48 * (D : ℝ) * B / ((n : ℝ) ^ 2) ≤ ε ^ 2 / 32 := by
      have h1 := (div_le_iff₀ hε).mp hn2
      have hsq : (40 * Real.sqrt ((D : ℝ) * B)) ^ 2 ≤ ((n : ℝ) * ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hrt : (Real.sqrt ((D : ℝ) * B)) ^ 2 = (D : ℝ) * B :=
        Real.sq_sqrt (by positivity)
      rw [mul_pow, hrt] at hsq
      rw [div_le_iff₀ (sq_pos_of_pos hnr)]
      nlinarith [sq_nonneg ((n : ℝ) * ε)]
    linarith
  have hm1 : medianBlockSize (ε ^ 2 / 16) ε = 1 := medianBlockSize_quarter_sq hε
  have hconf := shared_shot_median_confidence law (fun z => linearU2Est R (Os z))
    (fun z => (Os z * ρ).trace.re) hε hδ hmean hvar
  generalize hb : medianBlockSize (ε ^ 2 / 16) ε = b at hconf
  have hb1 : b = 1 := hb.symm.trans hm1
  subst hb1
  exact hconf

/-- **Eq. (28) & Appendix D.4 Eq. (D49) (Simultaneous `K`-Observable Median-of-Means for `m = 3` Linear U-Statistics)**:
Using `2 * medianHalfWidth K δ + 1 = O(log(K / δ))` independent blocks of
`n ≥ max(3, 69120 M2 / ε², 60 D^{2/3} B^{1/3} / ε^{2/3})` global Clifford shadows, `linearU3Est`
estimates all `K` observables simultaneously within additive error `ε` with failure probability `≤ δ`. -/
theorem linearU3_median_sample_complexity {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {D n : ℕ} (hD : 1 ≤ D) (hn : 3 ≤ n)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) (Os : Z → Operator D) {M2 B ε δ : ℝ}
    (hM : ∀ z, OpNormSqBound (Os z) M2) (hB : ∀ z, hsNormSq (Os z) ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn1 : 69120 * M2 / ε ^ 2 ≤ (n : ℝ))
    (hn2 : 60 * ((D : ℝ) ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3)) / (ε ^ ((2 : ℝ) / 3)) ≤ (n : ℝ)) :
    let ρ := pureProj ψ
    let hρ := pureProj_isDensityOperator hψ
    let law := shadowTapeLaw E ρ hρ n
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (linearU3Est R (Os z)) r 1 record - (Os z * ρ).trace.re|),
      (sharedShotLaw law r 1).prob record) ≤ δ := by
  dsimp only
  let ρ := pureProj ψ
  let hρ := pureProj_isDensityOperator hψ
  let law := shadowTapeLaw E ρ hρ n
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_nn : 0 ≤ B := (hsNormSq_nonneg (Os (Classical.arbitrary Z))).trans (hB _)
  have hmean : ∀ z, law.expect (linearU3Est R (Os z)) = (Os z * ρ).trace.re := fun z =>
    (linearU3_unbiased_and_variance hD hn R h3 hψ (Os z) (hM z) (hB z)).1
  have hvar : ∀ z, law.variance (linearU3Est R (Os z)) ≤ ε ^ 2 / 16 := by
    intro z
    have hv := (linearU3_unbiased_and_variance hD hn R h3 hψ (Os z) (hM z) (hB z)).2
    have ht1 : 2160 * M2 / (n : ℝ) ≤ ε ^ 2 / 32 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hn1
      rw [div_le_iff₀ hnr]; linarith
    have ht2 : 6480 * (D : ℝ) ^ 2 * B / ((n : ℝ) ^ 3) ≤ ε ^ 2 / 32 := by
      have hεp : 0 < ε ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
      have h1 := (div_le_iff₀ hεp).mp hn2
      have hcub : (60 * ((D : ℝ) ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3))) ^ 3 ≤
          ((n : ℝ) * ε ^ ((2 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have hDpow : ((D : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (D : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D)]; norm_num
      have hBpow : (B ^ ((1 : ℝ) / 3)) ^ 3 = B := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]; norm_num
      have hεpow : (ε ^ ((2 : ℝ) / 3)) ^ 3 = ε ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
      rw [mul_pow, mul_pow, mul_pow, hDpow, hBpow, hεpow] at hcub
      rw [div_le_iff₀ (pow_pos hnr 3)]
      nlinarith
    linarith
  have hm1 : medianBlockSize (ε ^ 2 / 16) ε = 1 := medianBlockSize_quarter_sq hε
  have hconf := shared_shot_median_confidence law (fun z => linearU3Est R (Os z))
    (fun z => (Os z * ρ).trace.re) hε hδ hmean hvar
  generalize hb : medianBlockSize (ε ^ 2 / 16) ε = b at hconf
  have hb1 : b = 1 := hb.symm.trans hm1
  subst hb1
  exact hconf

/-- **Eq. (29) & Appendix D.3 Eq. (D21) (Simultaneous `K`-Observable Median-of-Means for `m = 1` Bilinear Shadows)**:
Using `2 * medianHalfWidth K δ + 1 = O(log(K / δ))` independent blocks of
`n ≥ max(1, 256 M2 / ε², 20 √(D B) / ε)` shadows per state, `bilinearU1Est` estimates all `K`
bilinear functionals `Tr(O_z ρ σ)` simultaneously within error `ε` with failure probability `≤ δ`. -/
theorem bilinearU1_median_sample_complexity {J₁ J₂ Z : Type}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n)
    {E₁ : FinitePOVM J₁ D} (R₁ : RankOneDecomp E₁) (h3₁ : IsWeighted3Design R₁)
    {E₂ : FinitePOVM J₂ D} (R₂ : RankOneDecomp E₂) (h3₂ : IsWeighted3Design R₂)
    {ψ φ : Fin D → ℂ} (hψ : IsUnitKet ψ) (hφ : IsUnitKet φ) (Os : Z → Operator D) {M2 B ε δ : ℝ}
    (hM : ∀ z, OpNormSqBound (Os z) M2) (hB : ∀ z, hsNormSq (Os z) ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn1 : 256 * M2 / ε ^ 2 ≤ (n : ℝ))
    (hn2 : 20 * Real.sqrt ((D : ℝ) * B) / ε ≤ (n : ℝ)) :
    let ρ := pureProj ψ
    let σ := pureProj φ
    let hρ := pureProj_isDensityOperator hψ
    let hσ := pureProj_isDensityOperator hφ
    let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (bilinearU1Est R₁ R₂ (Os z)) r 1 record - (Os z * ρ * σ).trace.re|),
      (sharedShotLaw law r 1).prob record) ≤ δ := by
  dsimp only
  let ρ := pureProj ψ; let σ := pureProj φ
  let hρ := pureProj_isDensityOperator hψ; let hσ := pureProj_isDensityOperator hφ
  let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_nn : 0 ≤ B := (hsNormSq_nonneg (Os (Classical.arbitrary Z))).trans (hB _)
  have hmean : ∀ z, law.expect (bilinearU1Est R₁ R₂ (Os z)) = (Os z * ρ * σ).trace.re := fun z =>
    (bilinearU1_unbiased_and_variance hD hn R₁ h3₁ R₂ h3₂ hψ hφ (Os z) (hM z) (hB z)).1
  have hvar : ∀ z, law.variance (bilinearU1Est R₁ R₂ (Os z)) ≤ ε ^ 2 / 16 := by
    intro z
    have hv := (bilinearU1_unbiased_and_variance hD hn R₁ h3₁ R₂ h3₂ hψ hφ (Os z) (hM z) (hB z)).2
    have ht1 : 8 * M2 / (n : ℝ) ≤ ε ^ 2 / 32 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hn1
      rw [div_le_iff₀ hnr]; linarith
    have ht2 : 12 * (D : ℝ) * B / ((n : ℝ) ^ 2) ≤ ε ^ 2 / 32 := by
      have h1 := (div_le_iff₀ hε).mp hn2
      have hsq : (20 * Real.sqrt ((D : ℝ) * B)) ^ 2 ≤ ((n : ℝ) * ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hrt : (Real.sqrt ((D : ℝ) * B)) ^ 2 = (D : ℝ) * B := Real.sq_sqrt (by positivity)
      rw [mul_pow, hrt] at hsq
      rw [div_le_iff₀ (sq_pos_of_pos hnr)]
      nlinarith
    linarith
  have hm1 : medianBlockSize (ε ^ 2 / 16) ε = 1 := medianBlockSize_quarter_sq hε
  have hconf := shared_shot_median_confidence law (fun z => bilinearU1Est R₁ R₂ (Os z))
    (fun z => (Os z * ρ * σ).trace.re) hε hδ hmean hvar
  generalize hb : medianBlockSize (ε ^ 2 / 16) ε = b at hconf
  have hb1 : b = 1 := hb.symm.trans hm1
  subst hb1
  exact hconf

/-- **Eqs. (30)–(31) & Appendix D.5 Eq. (D56) (Simultaneous `K`-Observable Median-of-Means for `m = 3` Bilinear U-Statistics)**:
Using `2 * medianHalfWidth K δ + 1 = O(log(K / δ))` independent blocks of
`n ≥ max(3, C₁ M2 / ε², C₂ D^{5/6} B^{1/6} / ε^{1/3})` shadows per state, `bilinearU3Est`
estimates all `K` bilinear functionals `Tr(O_z ρ σ)` simultaneously within error `ε` with failure
probability `≤ δ`. In the worst-case regime `B ≤ D` (Eq. (31)), `D^{5/6} B^{1/6} / ε^{1/3} ≤ D / ε^{1/3}`. -/
theorem bilinearU3_median_sample_complexity {J₁ J₂ Z : Type}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {D n : ℕ} (hD : 1 ≤ D) (hn : 3 ≤ n)
    {E₁ : FinitePOVM J₁ D} (R₁ : RankOneDecomp E₁) (h3₁ : IsWeighted3Design R₁)
    {E₂ : FinitePOVM J₂ D} (R₂ : RankOneDecomp E₂) (h3₂ : IsWeighted3Design R₂)
    {ψ φ : Fin D → ℂ} (hψ : IsUnitKet ψ) (hφ : IsUnitKet φ) (Os : Z → Operator D) {M2 B ε δ : ℝ}
    (hM : ∀ z, OpNormSqBound (Os z) M2) (hB : ∀ z, hsNormSq (Os z) ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn1 : (2688000000 : ℝ) * M2 / ε ^ 2 ≤ (n : ℝ))
    (hn2 : (40 : ℝ) * ((D : ℝ) ^ ((5 : ℝ) / 6) * B ^ ((1 : ℝ) / 6)) / (ε ^ ((1 : ℝ) / 3)) ≤ (n : ℝ)) :
    let ρ := pureProj ψ
    let σ := pureProj φ
    let hρ := pureProj_isDensityOperator hψ
    let hσ := pureProj_isDensityOperator hφ
    let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (bilinearU3Est R₁ R₂ (Os z)) r 1 record - (Os z * ρ * σ).trace.re|),
      (sharedShotLaw law r 1).prob record) ≤ δ ∧
    (B ≤ (D : ℝ) → ((D : ℝ) ^ ((5 : ℝ) / 6) * B ^ ((1 : ℝ) / 6)) / (ε ^ ((1 : ℝ) / 3)) ≤
      (D : ℝ) / (ε ^ ((1 : ℝ) / 3))) := by
  dsimp only
  let ρ := pureProj ψ; let σ := pureProj φ
  let hρ := pureProj_isDensityOperator hψ; let hσ := pureProj_isDensityOperator hφ
  let law := prodFinDist (shadowTapeLaw E₁ ρ hρ n) (shadowTapeLaw E₂ σ hσ n)
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_nn : 0 ≤ B := (hsNormSq_nonneg (Os (Classical.arbitrary Z))).trans (hB _)
  have hmean : ∀ z, law.expect (bilinearU3Est R₁ R₂ (Os z)) = (Os z * ρ * σ).trace.re := fun z =>
    (bilinearU3_unbiased_and_variance hD hn R₁ h3₁ R₂ h3₂ hψ hφ (Os z) (hM z) (hB z)).1
  have hvar : ∀ z, law.variance (bilinearU3Est R₁ R₂ (Os z)) ≤ ε ^ 2 / 16 := by
    intro z
    have hv := (bilinearU3_unbiased_and_variance hD hn R₁ h3₁ R₂ h3₂ hψ hφ (Os z) (hM z) (hB z)).2
    have ht1 : (84000000 : ℝ) * M2 / (n : ℝ) ≤ ε ^ 2 / 32 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hn1
      rw [div_le_iff₀ hnr]; linarith
    have ht2 : (102000000 : ℝ) * (D : ℝ) ^ 5 * B / ((n : ℝ) ^ 6) ≤ ε ^ 2 / 32 := by
      have hεp : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
      have h1 := (div_le_iff₀ hεp).mp hn2
      have hsix : ((40 : ℝ) * ((D : ℝ) ^ ((5 : ℝ) / 6) * B ^ ((1 : ℝ) / 6))) ^ 6 ≤
          ((n : ℝ) * ε ^ ((1 : ℝ) / 3)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) h1 6
      have hDpow : ((D : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (D : ℝ) ^ 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D)]; norm_num
      have hBpow : (B ^ ((1 : ℝ) / 6)) ^ 6 = B := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]; norm_num
      have hεpow : (ε ^ ((1 : ℝ) / 3)) ^ 6 = ε ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
      rw [mul_pow, mul_pow, mul_pow, hDpow, hBpow, hεpow] at hsix
      have h40 : (40 : ℝ) ^ 6 = 4096000000 := by norm_num
      rw [h40] at hsix
      rw [div_le_iff₀ (pow_pos hnr 6)]
      nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg D) 5) hB_nn]
    linarith
  have hm1 : medianBlockSize (ε ^ 2 / 16) ε = 1 := medianBlockSize_quarter_sq hε
  have hconf := shared_shot_median_confidence law (fun z => bilinearU3Est R₁ R₂ (Os z))
    (fun z => (Os z * ρ * σ).trace.re) hε hδ hmean hvar
  have hconf1 :
      (∑ record ∈ Finset.univ.filter (fun record =>
          ∃ z, ε < |sharedShotMedian (bilinearU3Est R₁ R₂ (Os z)) (medianHalfWidth (Fintype.card Z) δ) 1 record -
            (Os z * ρ * σ).trace.re|),
        (sharedShotLaw law (medianHalfWidth (Fintype.card Z) δ) 1).prob record) ≤ δ := by
    generalize hb : medianBlockSize (ε ^ 2 / 16) ε = b at hconf
    have hb1 : b = 1 := hb.symm.trans hm1
    subst hb1
    exact hconf
  refine ⟨hconf1, fun hBD => ?_⟩
  have hεp : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
  apply div_le_div_of_nonneg_right _ hεp.le
  calc
    (D : ℝ) ^ ((5 : ℝ) / 6) * B ^ ((1 : ℝ) / 6)
        ≤ (D : ℝ) ^ ((5 : ℝ) / 6) * (D : ℝ) ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hB_nn hBD (by norm_num)) (by positivity)
    _ = (D : ℝ) ^ (((5 : ℝ) / 6) + ((1 : ℝ) / 6)) :=
          (Real.rpow_add (by exact_mod_cast (by omega : 0 < D)) _ _).symm
    _ = (D : ℝ) := by norm_num

/-! ## Section 7: Precision Regimes (Fig. 4), Crossovers (Table I / Fig. 6) & QST Separations (Table II) -/

/-- **Figure 4 Precision Thresholds (`c003`, §IV.C p. 7)**:
1. For `m = 2` (`1/ε² + √(B D)/ε`), the `B, D`-independent `1/ε²` term dominates iff `ε ≤ 1 / √(B D)`;
2. For `m = 3` (`1/ε² + D^{2/3} B^{1/3}/ε^{2/3}`), the `1/ε²` term dominates iff
   `ε ≤ 1 / (B^{1/4} D^{1/2})` — strictly LARGER threshold than `1 / √(B D)` whenever `B > 1`!
3. For `ε ≤ √(B / D)` (with `B ≥ 1`), both `m = 2` and `m = 3` improve on standard `m = 1` (`B / ε²`):
   `√(B D) / ε ≤ B / ε²` and `D^{2/3} B^{1/3} / ε^{2/3} ≤ B / ε²`! -/
theorem ustat_fig4_precision_regimes {B D ε : ℝ} (hB : 0 < B) (hD : 0 < D) (hε : 0 < ε) :
    (Real.sqrt (B * D) / ε ≤ 1 / ε ^ 2 ↔ ε ≤ 1 / Real.sqrt (B * D)) ∧
    (D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) / (ε ^ ((2 : ℝ) / 3)) ≤ 1 / ε ^ 2 ↔
      ε ≤ 1 / (B ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 2))) ∧
    (Real.sqrt (B * D) / ε ≤ B / ε ^ 2 ↔ ε ≤ Real.sqrt (B / D)) ∧
    (1 < B → 1 / Real.sqrt (B * D) < 1 / (B ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 2))) := by
  have hBD : 0 < B * D := mul_pos hB hD
  have hrtBD : 0 < Real.sqrt (B * D) := Real.sqrt_pos.mpr hBD
  have hden3 : 0 < B ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hD _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- √(BD)/ε ≤ 1/ε² ↔ ε ≤ 1/√(BD)
    rw [div_le_div_iff₀ hε (sq_pos_of_pos hε), le_div_iff₀ hrtBD]
    constructor <;> intro h
    · nlinarith
    · nlinarith
  · -- D^{2/3} B^{1/3} / ε^{2/3} ≤ 1/ε² ↔ ε ≤ 1 / (B^{1/4} D^{1/2})
    have hε23 : 0 < ε ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
    rw [div_le_div_iff₀ hε23 (sq_pos_of_pos hε), le_div_iff₀ hden3]
    have hpow43 : ε ^ ((4 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) = ε ^ 2 := by
      rw [← Real.rpow_add hε]; norm_num
    have hD3 : (D ^ ((1 : ℝ) / 2)) ^ ((4 : ℝ) / 3) = D ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul hD.le]; norm_num
    have hB3 : (B ^ ((1 : ℝ) / 4)) ^ ((4 : ℝ) / 3) = B ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_mul hB.le]; norm_num
    have hlhs : (ε * (B ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 2))) ^ ((4 : ℝ) / 3) =
        D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3) := by
      rw [Real.mul_rpow hε.le hden3.le,
        Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hD.le _), hB3, hD3]
      ring
    constructor <;> intro h
    · have h1 : D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3) ≤ 1 := by
        have h2 : D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) ≤
            1 * ε ^ ((2 : ℝ) / 3) := by
          calc _ = D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * (ε ^ ((4 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3)) := by ring
            _ = D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * ε ^ 2 := by rw [hpow43]
            _ ≤ 1 * ε ^ ((2 : ℝ) / 3) := h
        exact le_of_mul_le_mul_right h2 hε23
      rw [← hlhs] at h1
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 4)
      rw [← Real.rpow_mul (by positivity), Real.one_rpow] at h3
      norm_num at h3
      exact h3
    · have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ (4 : ℝ) / 3)
      rw [hlhs, Real.one_rpow] at h1
      calc
        D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * ε ^ 2
            = D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * (ε ^ ((4 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3)) := by
              rw [hpow43]
        _ = (D ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) * ε ^ ((2 : ℝ) / 3) := by ring
        _ ≤ 1 * ε ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right h1 hε23.le
  · -- √(BD)/ε ≤ B/ε² ↔ ε ≤ √(B/D)
    rw [div_le_div_iff₀ hε (sq_pos_of_pos hε)]
    have hrt : Real.sqrt (B / D) = B / Real.sqrt (B * D) := by
      rw [eq_div_iff hrtBD.ne', ← Real.sqrt_mul (div_nonneg hB.le hD.le)]
      have h1 : B / D * (B * D) = B ^ 2 := by field_simp [hD.ne']
      rw [h1, Real.sqrt_sq hB.le]
    rw [hrt, le_div_iff₀ hrtBD]
    constructor <;> intro h <;> nlinarith
  · -- B > 1 ⇒ 1/√(BD) < 1/(B^{1/4} D^{1/2})
    intro hB1
    apply one_div_lt_one_div_of_lt hden3
    have hsq : Real.sqrt (B * D) = B ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hB.le hD.le]
    rw [hsq]
    apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hD _)
    exact Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num)

/-- **§V Table I & Fig. 6 (Shadow-NOQE vs Original-NOQE Sample-Complexity Crossover & Separations)**:
Comparing Shadow-NOQE `S(M, D, ε) = M (1/ε² + D / ε^{1/3})` against Original-NOQE
`O(M, D, P, ε) = M² P / ε²` (where `P = polylog(D) ≥ 1`):
1. **Exact crossover (§V p. 8)**: whenever `M * P ≥ 2` and `ε ≤ ((M * P - 1) / D)^{3/5}`
   (asymptotically `ε ≲ (M P / D)^{3/5}`), Shadow-NOQE strictly improves on Original-NOQE:
   `M (1/ε² + D / ε^{1/3}) ≤ M² P / ε²`;
2. **Large-`M` separation (Fig. 6(a))**: for fixed `D, P, ε > 0`, `S(M, D, ε) / O(M, D, P, ε) → 0`
   as `M → ∞`;
3. **High-precision `ε → 0⁺` separation (Fig. 6(a))**: for fixed `M, D, P > 0`,
   `S(M, D, ε) / O(M, D, P, ε) → 1 / (M * P)` as `ε → 0⁺` (strictly `< 1` whenever `M * P > 1`);
4. **Large-`D` crossover (Fig. 6(b))**: for fixed `M, ε > 0` and any polylogarithmic `P(D)` with
   `P(D) / D → 0` as `D → ∞`, `O(M, D, P(D), ε) / S(M, D, ε) → 0` as `D → ∞` (original NOQE wins at
   large qubit counts). -/
theorem shadow_vs_original_noqe_crossover :
    (∀ {M D P ε : ℝ}, 0 < M → 0 < D → 0 < P → 0 < ε → 1 < M * P →
      ε ≤ ((M * P - 1) / D) ^ ((3 : ℝ) / 5) →
      M * (1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3)) ≤ M ^ 2 * P / ε ^ 2) ∧
    (∀ {D P ε : ℝ}, 0 < D → 0 < P → 0 < ε →
      Filter.Tendsto
        (fun M : ℕ => ((M : ℝ) * (1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3))) /
          ((M : ℝ) ^ 2 * P / ε ^ 2))
        Filter.atTop (nhds 0)) ∧
    (∀ {M D P : ℝ}, 0 < M → 0 < D → 0 < P →
      Filter.Tendsto
        (fun ε : ℝ => (M * (1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3))) / (M ^ 2 * P / ε ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (M * P)))) ∧
    (∀ {M ε : ℝ} {P : ℕ → ℝ}, 0 < M → 0 < ε →
      (∀ D : ℕ, 0 ≤ P D) →
      Filter.Tendsto (fun D : ℕ => P D / (D : ℝ)) Filter.atTop (nhds 0) →
      Filter.Tendsto
        (fun D : ℕ => (M ^ 2 * P D / ε ^ 2) / (M * (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3))))
        Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Exact crossover
    intro M D P ε hM hD hP hε hMP hεle
    have hε13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
    have hpow53 : ε ^ ((5 : ℝ) / 3) ≤ (M * P - 1) / D := by
      have h1 := Real.rpow_le_rpow hε.le hεle (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 3)
      rw [← Real.rpow_mul (div_nonneg (by linarith) hD.le)] at h1
      norm_num at h1
      exact h1
    have hDε : D * ε ^ ((5 : ℝ) / 3) ≤ M * P - 1 := (le_div_iff₀' hD).mp hpow53
    have hmul : ε ^ ((5 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) = ε ^ 2 := by
      rw [← Real.rpow_add hε]; norm_num
    have h2 : 1 + D * ε ^ ((5 : ℝ) / 3) ≤ M * P := by linarith
    have h3 : 1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3) ≤ M * P / ε ^ 2 := by
      have hrewrite : 1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3) = (1 + D * ε ^ ((5 : ℝ) / 3)) / ε ^ 2 := by
        rw [add_div]; congr 1
        rw [div_eq_div_iff hε13.ne' (sq_pos_of_pos hε).ne']
        calc D * ε ^ 2 = D * (ε ^ ((5 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)) := by rw [hmul]
          _ = D * ε ^ ((5 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) := by ring
      rw [hrewrite]
      exact div_le_div_of_nonneg_right h2 (sq_nonneg ε)
    calc
      M * (1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3))
          ≤ M * (M * P / ε ^ 2) := mul_le_mul_of_nonneg_left h3 hM.le
      _ = M ^ 2 * P / ε ^ 2 := by ring
  · -- 2. M → ∞ separation
    intro D P ε hD hP hε
    let C : ℝ := (1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3)) * ε ^ 2 / P
    have hev : ∀ᶠ M : ℕ in Filter.atTop,
        ((M : ℝ) * (1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3))) / ((M : ℝ) ^ 2 * P / ε ^ 2) =
        C * ((M : ℝ)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [C]; field_simp [hMr, hP.ne', hε.ne']
    have hlim : Filter.Tendsto (fun M : ℕ => C * (M : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  · -- 3. ε → 0⁺ separation
    intro M D P hM hD hP
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (M * (1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3))) / (M ^ 2 * P / ε ^ 2) =
        (1 + D * ε ^ ((5 : ℝ) / 3)) / (M * P) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hε13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
      have hmul : ε ^ ((5 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) = ε ^ 2 := by
        rw [← Real.rpow_add hε]; norm_num
      have hrewrite : 1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3) = (1 + D * ε ^ ((5 : ℝ) / 3)) / ε ^ 2 := by
        rw [add_div]; congr 1
        rw [div_eq_div_iff hε13.ne' (sq_pos_of_pos hε).ne']
        calc D * ε ^ 2 = D * (ε ^ ((5 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)) := by rw [hmul]
          _ = D * ε ^ ((5 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) := by ring
      rw [hrewrite]
      field_simp [hM.ne', hP.ne', hε.ne']
    have hrpow : Filter.Tendsto (fun ε : ℝ => ε ^ ((5 : ℝ) / 3)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun ε : ℝ => ε ^ ((5 : ℝ) / 3)) :=
        Real.continuous_rpow_const (by norm_num)
      have h0 : (0 : ℝ) ^ ((5 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
      simpa [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto (fun ε : ℝ => (1 + D * ε ^ ((5 : ℝ) / 3)) / (M * P))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (M * P))) := by
      have h1 := ((hrpow.const_mul D).const_add 1).div_const (M * P)
      simpa using h1
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  · -- 4. D → ∞ separation (Original NOQE beats Shadow NOQE for large D)
    intro M ε P hM hε hPnn hPoverD
    have hε13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
    have hbound : ∀ᶠ D : ℕ in Filter.atTop,
        0 ≤ (M ^ 2 * P D / ε ^ 2) / (M * (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3))) ∧
        (M ^ 2 * P D / ε ^ 2) / (M * (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3))) ≤
          (M * ε ^ ((1 : ℝ) / 3) / ε ^ 2) * (P D / (D : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hPD : 0 ≤ P D := hPnn D
      have hden_ge : M * ((D : ℝ) / ε ^ ((1 : ℝ) / 3)) ≤ M * (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) := by
        apply mul_le_mul_of_nonneg_left _ hM.le
        linarith [div_nonneg zero_le_one (sq_nonneg ε)]
      have hden_pos : 0 < M * ((D : ℝ) / ε ^ ((1 : ℝ) / 3)) := by positivity
      constructor
      · positivity
      · calc
          (M ^ 2 * P D / ε ^ 2) / (M * (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)))
              ≤ (M ^ 2 * P D / ε ^ 2) / (M * ((D : ℝ) / ε ^ ((1 : ℝ) / 3))) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
          _ = (M * ε ^ ((1 : ℝ) / 3) / ε ^ 2) * (P D / (D : ℝ)) := by
                field_simp [hM.ne', hDr.ne', hε.ne', hε13.ne']
    refine squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) ?_
    simpa using hPoverD.const_mul (M * ε ^ ((1 : ℝ) / 3) / ε ^ 2)

/-- **§V Table II (Dominance of Shadow-NOQE over Independent QST `D³/ε²` and Joint QST `D²/ε²`)**:
For every dimension `D ≥ 2` and precision `ε ∈ (0, 1]`:
1. `1/ε² + D / ε^{1/3} ≤ 2 D² / ε² ≤ 2 D³ / ε²`;
2. As `D → ∞` (fixed `ε > 0`), both `(1/ε² + D / ε^{1/3}) / (D² / ε²) → 0` and
   `(1/ε² + D / ε^{1/3}) / (D³ / ε²) → 0`. -/
theorem shadow_noqe_vs_qst_table2 :
    (∀ {D ε : ℝ}, 1 ≤ D → 0 < ε → ε ≤ 1 →
      1 / ε ^ 2 + D / ε ^ ((1 : ℝ) / 3) ≤ 2 * (D ^ 2 / ε ^ 2) ∧
      D ^ 2 / ε ^ 2 ≤ D ^ 3 / ε ^ 2) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun D : ℕ => (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 2 / ε ^ 2))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun D : ℕ => (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 3 / ε ^ 2))
        Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_⟩
  · intro D ε hD hε hε1
    have hε13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
    have hεsq_le : ε ^ 2 ≤ ε ^ ((1 : ℝ) / 3) := by
      have h1 : ε ^ ((2 : ℝ)) ≤ ε ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
      simpa using h1
    have hterm1 : 1 / ε ^ 2 ≤ D ^ 2 / ε ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg ε)
    have hterm2 : D / ε ^ ((1 : ℝ) / 3) ≤ D ^ 2 / ε ^ 2 := by
      calc
        D / ε ^ ((1 : ℝ) / 3) ≤ D / ε ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hε) hεsq_le
        _ ≤ D ^ 2 / ε ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg ε)
    refine ⟨by linarith, div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg ε)⟩
  · intro ε hε
    have hε13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
    have hinv : Filter.Tendsto (fun D : ℕ => (D : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim2 : Filter.Tendsto
        (fun D : ℕ => (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 2 / ε ^ 2))
        Filter.atTop (nhds 0) := by
      have hbound : ∀ᶠ D : ℕ in Filter.atTop,
          0 ≤ (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 2 / ε ^ 2) ∧
          (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 2 / ε ^ 2) ≤
            (1 + ε ^ 2 / ε ^ ((1 : ℝ) / 3)) * ((D : ℝ)⁻¹) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with D hD
        have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
        constructor
        · positivity
        · have heq : (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 2 / ε ^ 2) =
              ((D : ℝ)⁻¹) ^ 2 + (ε ^ 2 / ε ^ ((1 : ℝ) / 3)) * ((D : ℝ)⁻¹) := by
            field_simp [hDpos.ne', hε.ne', hε13.ne']
          rw [heq]
          have hinv_le : ((D : ℝ)⁻¹) ^ 2 ≤ (D : ℝ)⁻¹ := by
            have h1 : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDr
            nlinarith [inv_nonneg.mpr hDpos.le]
          linarith
      refine squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) ?_
      simpa using hinv.const_mul (1 + ε ^ 2 / ε ^ ((1 : ℝ) / 3))
    refine ⟨hlim2, ?_⟩
    have hbound3 : ∀ᶠ D : ℕ in Filter.atTop,
        0 ≤ (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 3 / ε ^ 2) ∧
        (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 3 / ε ^ 2) ≤
          (1 / ε ^ 2 + (D : ℝ) / ε ^ ((1 : ℝ) / 3)) / ((D : ℝ) ^ 2 / ε ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      constructor
      · positivity
      · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg ε)
    exact squeeze_zero' (hbound3.mono fun _ h => h.1) (hbound3.mono fun _ h => h.2) hlim2

end QatlibClassicalShadows.Papers.ShadowNOQE25.UStatisticsAndSampleComplexity
