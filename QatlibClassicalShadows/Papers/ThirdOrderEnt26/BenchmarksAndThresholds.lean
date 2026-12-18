/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ThirdOrderEnt26.FiniteSampleCertification
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic Benchmarks, Detection Thresholds, Affine Advantage, and Confirmed Erratum `e003`

Formalizes `c003`, `c008`, `c009`, and confirmed Erratum `e003` of [ThirdOrderEnt26]
(`2604.13165v2`, Giovanni Scala, Corrado C. Mattiacci, Dorota Pietryka, and Gniewomir Sarbicki,
*Finite-size Entanglement Certification via Third-Order Local Randomized Measurements*):

1. **Rectangular maximally entangled state `|Φ_{dA, dB}⟩` (`dA ≤ dB`), exact spectrum
   `{0, 0, λ_-, λ_+}` (Eq. (5.1), App. B Eqs. (B1)–(B9)), and Confirmed Erratum `e003` (`c008`)**:
   - Constructs `maxEntRectState hdim` for `0 < dA ≤ dB`, computes all nine local third-order
     invariants `invVec` (Eq. (B1)), and proves the exact Loewner ordering
     `symMomentMatrixA - (symMomentMatrixB).submatrix swap12 swap12 = (dB - dA) u₀ u₀ᵀ ⪰ 0`,
     repairing App. B Eqs. (B3)–(B5).
   - Proves the exact rank-2 representation `M̄_B(|Φ_{dA, dB}⟩) = ((dA - 1)/dA²) α αᵀ - ((dA² - 1)/(2 dA²)) e₃ e₃ᵀ`
     (Eq. (B6)) and proves that `minEig4 (symMomentMatrixB) = lamMinusMaxEnt dA` (Eq. (5.1) &
     Eq. (B7)), hence `certificateE (maxEntRectState hdim) = lamMinusMaxEnt dA < 0` for all
     `2 ≤ dA ≤ dB`, with `d = 2` value `(11 - √265) / 16 ∈ (-0.3300, -0.3299)` (Eq. (B9)) and
     asymptotic limit `λ_-(d) → -1/2` as `d → ∞`.
   - **Confirmed Erratum `e003`** (`erratum_e003_unequal_dim_MA_swap_refutation`): at
     `(dA, dB) = (2, 3)`, `symMomentMatrixA 0 0 = 2 ≠ 1`, `M̄_A ⪰ M̄_B`, and `lamMinusMaxEnt 2`
     is strictly below `minEig4 (symMomentMatrixA)` (in fact `M̄_A - λ_-(2) I` is strictly positive
     definite, refuting App. B Eqs. (B3)–(B6)'s swap of `M̄_A` and `M̄_B`).
2. **Isotropic state family `ρ_iso(p)` (`c009`, Eq. (5.2)–(5.5), App. B Eqs. (B10)–(B15))**:
   - Constructs `isotropicState d p`, computes all nine invariants, and establishes the exact
     rank-2 Schur decomposition
     `symMomentMatrixA (isotropicState d p) = ((d - 1)/d²) u uᵀ + S(d, p) e₃ e₃ᵀ` with
     `S(d, p) = -(d - 1)(d + 1) p² / (2 d⁴) · (2(d + 1) p² + (d² - 4) p - 2(d - 1))`
     (Eqs. (B11)–(B12)).
   - Proves the **exact iff threshold theorem**: for all `d ≥ 2` and `p ∈ [0, 1]`,
     `(symMomentMatrixA (isotropicState d p)).PosSemidef ↔ p ≤ p_3rd(d)` where
     `p_3rd(d) = (4 - d² + d √(d² + 8)) / (4(d + 1))` (Eq. (5.5)/(B14)–(B15)).
   - Proves `p_PPT(d) = 1/(d+1) < p_3rd(d) < 1/√(d+1) = p_purity(d)` for every `d ≥ 3`,
     `p_3rd(3) ∈ (0.4605, 0.4606)` strictly beating `10^{-1/3}` (Ref. [43]), and
     `d · p_3rd(d) → 2` as `d → ∞`.
3. **Biased two-qubit family `ρ_{x, p}` (`c003`, `c009`, Sec. V.A Eq. (5.6))**:
   - Constructs `biasedTwoQubitState x p = (1 - p) |00⟩⟨00| + p |ψ_x⟩⟨ψ_x|` (`|ψ_x⟩ = √x |01⟩ + √(1 - x) |10⟩`),
     computes all nine invariants, and proves the exact determinant formula
     `det M̄_A(ρ_{x, p}) = (3/2) p⁴ (1 - p)(1 - 2 p) x² (1 - x)² (1 - 2 p x)² (1 - 2 p (1 - x))²`.
   - Proves entanglement certification `¬ (symMomentMatrixA ρ_{x, p}).PosSemidef` (hence
     `certificateE < 0` and `¬ IsSeparable`) for **every** `x ∈ (0, 1)` and **every**
     `p ∈ (1/2, 1]` (covering all degenerate lines `2 p x = 1`, `2 p (1 - x) = 1`, and `p = 1`).
   - Proves strict superiority over the 2nd-order purity witness (`p_pur(x) = 1/(1 + max(x, 1-x)) > 1/2`),
     strict superiority of the affine `4 × 4` witness over the homogeneous `3 × 3` block
     (`H_{3,A}(1/2, 3/5)` is strictly positive definite while `det M̄_A < 0`), and the `x ↔ 1 - x`
     asymmetry of `H_{3,A}` (`H_{3,A}(9/25, 3/5)` strictly PD vs `det H_{3,A}(16/25, 3/5) < 0`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix Filter
open scoped BigOperators Kronecker ComplexOrder MatrixOrder Topology
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.ThirdOrderEnt26.BipartiteTrace
open Qatlib.Papers.ThirdOrderEnt26.MomentWitness
open QatlibClassicalShadows.Papers.ThirdOrderEnt26.LocalWeingartenAndReconstruction
open QatlibClassicalShadows.Papers.ThirdOrderEnt26.FiniteSampleCertification

namespace QatlibClassicalShadows.Papers.ThirdOrderEnt26.BenchmarksAndThresholds

/-! ## Section 1: Matrix Positivity / Determinant Helpers -/

section MatrixHelpers

/-- A `4 × 4` real symmetric matrix with strictly negative determinant is NOT positive semidefinite. -/
theorem not_posSemidef_of_det_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hdet : M.det < 0) : ¬ M.PosSemidef := by
  intro hpsd
  have heig : ∀ k : Fin n, 0 ≤ hM.eigenvalues k :=
    fun k => (hM.posSemidef_iff_eigenvalues_nonneg.mp hpsd) k
  have hdet_eq : M.det = ∏ k : Fin n, hM.eigenvalues k := by
    have hspec := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hcomp : RCLike.ofReal ∘ hM.eigenvalues = hM.eigenvalues := by funext k; simp
    rw [hcomp] at hspec
    set U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    have hdetU : U.det * (star U).det = 1 := by
      rw [← Matrix.det_mul, hUU, Matrix.det_one]
    conv_lhs => rw [hspec]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ k, hM.eigenvalues k) * (star U).det
        = (U.det * (star U).det) * ∏ k, hM.eigenvalues k := by ring
      _ = ∏ k, hM.eigenvalues k := by rw [hdetU, one_mul]
  have hprod_nn : 0 ≤ ∏ k : Fin n, hM.eigenvalues k :=
    Finset.prod_nonneg fun k _ => heig k
  linarith

/-- Explicit Sylvester criterion for a `3 × 3` real symmetric matrix: if its three leading
principal minors are strictly positive, then `vᵀ A v > 0` for all `v ≠ 0` (hence `A.PosSemidef`). -/
theorem posDef_fin3_of_leading_minors {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : A.IsHermitian)
    (hm1 : 0 < A 0 0)
    (hm2 : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2)
    (hm3 : 0 < A.det) :
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) ∧ A.PosSemidef := by
  have hs : ∀ i j : Fin 3, A j i = A i j := fun i j => by
    have := congr_fun (congr_fun hsym i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hdet3 : A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 -
      A 0 0 * A 1 2 ^ 2 - A 1 1 * A 0 2 ^ 2 - A 2 2 * A 0 1 ^ 2 := by
    rw [Matrix.det_fin_three, hs 0 1, hs 0 2, hs 1 2]
    ring
  have hquad : ∀ v : Fin 3 → ℝ,
      A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) * (v ⬝ᵥ (A *ᵥ v)) =
        (A 0 0 * A 1 1 - A 0 1 ^ 2) * (A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2) ^ 2 +
        ((A 0 0 * A 1 1 - A 0 1 ^ 2) * v 1 +
          (A 0 0 * A 1 2 - A 0 1 * A 0 2) * v 2) ^ 2 +
        A 0 0 * A.det * v 2 ^ 2 := by
    intro v
    have hexp : v ⬝ᵥ (A *ᵥ v) =
        A 0 0 * v 0 ^ 2 + A 1 1 * v 1 ^ 2 + A 2 2 * v 2 ^ 2 +
        2 * A 0 1 * v 0 * v 1 + 2 * A 0 2 * v 0 * v 2 + 2 * A 1 2 * v 1 * v 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hs 0 1, hs 0 2, hs 1 2]
      ring
    rw [hexp, hdet3]
    ring
  have hpd : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v) := by
    intro v hv
    have hcoeff : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := mul_pos hm1 hm2
    have hterm1 : 0 ≤ (A 0 0 * A 1 1 - A 0 1 ^ 2) *
        (A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2) ^ 2 := mul_nonneg hm2.le (sq_nonneg _)
    have hterm2 : 0 ≤ ((A 0 0 * A 1 1 - A 0 1 ^ 2) * v 1 +
        (A 0 0 * A 1 2 - A 0 1 * A 0 2) * v 2) ^ 2 := sq_nonneg _
    have hterm3 : 0 ≤ A 0 0 * A.det * v 2 ^ 2 := by positivity
    have hstrict : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) * (v ⬝ᵥ (A *ᵥ v)) := by
      rw [hquad v]
      by_cases hv2 : v 2 ≠ 0
      · have h3 : 0 < A 0 0 * A.det * v 2 ^ 2 := by
          have : 0 < v 2 ^ 2 := sq_pos_of_ne_zero hv2; positivity
        linarith
      · push Not at hv2
        by_cases hv1 : v 1 ≠ 0
        · have h2 : 0 < ((A 0 0 * A 1 1 - A 0 1 ^ 2) * v 1 +
              (A 0 0 * A 1 2 - A 0 1 * A 0 2) * v 2) ^ 2 := by
            rw [hv2, mul_zero, add_zero]
            exact sq_pos_of_ne_zero (mul_ne_zero hm2.ne' hv1)
          linarith
        · push Not at hv1
          have hv0 : v 0 ≠ 0 := by
            intro h0
            apply hv; funext i; fin_cases i <;> assumption
          have h1 : 0 < (A 0 0 * A 1 1 - A 0 1 ^ 2) *
              (A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2) ^ 2 := by
            rw [hv1, hv2, mul_zero, mul_zero, add_zero, add_zero]
            have : 0 < (A 0 0 * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hm1.ne' hv0)
            positivity
          linarith
    nlinarith
  refine ⟨hpd, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hpd v hv).le

/-- Exact determinant formula for a `4 × 4` matrix via Laplace expansion along row 0. -/
theorem det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    pow_zero, pow_one, neg_one_sq,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.det_fin_three]
  simp only [Fin.succAbove, Fin.lt_def,
    show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
  norm_num
  ring

end MatrixHelpers

/-! ## Section 2: Rectangular Maximally Entangled State, Exact Spectrum, and Erratum `e003` (`c008`) -/

section MaxEntBenchmark

/-- Amplitude vector of the rectangular maximally entangled state
`|Φ_{dA, dB}⟩ = dA^{-1/2} ∑_{j < dA} |j, j⟩` for `dA ≤ dB` (App. B). -/
def maxEntRectVec {dA dB : ℕ} (_hdim : dA ≤ dB) : Fin dA × Fin dB → ℂ :=
  fun x => if x.1.1 = x.2.1 then ((Real.sqrt (dA : ℝ))⁻¹ : ℂ) else 0

/-- Rectangular maximally entangled state `|Φ_{dA, dB}⟩⟨Φ_{dA, dB}|` on `Fin dA × Fin dB`. -/
def maxEntRectState {dA dB : ℕ} (hdim : dA ≤ dB) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  pureState (maxEntRectVec hdim)

/-- `maxEntRectVec hdim` has unit norm for `0 < dA ≤ dB`. -/
theorem maxEntRectVec_norm {dA dB : ℕ} (hdA : 0 < dA) (hdim : dA ≤ dB) :
    star (maxEntRectVec hdim) ⬝ᵥ maxEntRectVec hdim = 1 := by
  have hc : ((Real.sqrt (dA : ℝ))⁻¹ * (Real.sqrt (dA : ℝ))⁻¹ : ℝ) = (dA : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg dA)]
  show ∑ x : Fin dA × Fin dB, star (maxEntRectVec hdim x) * maxEntRectVec hdim x = 1
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin dA,
      ∑ b : Fin dB, star (maxEntRectVec hdim (a, b)) * maxEntRectVec hdim (a, b) =
        ((dA : ℝ)⁻¹ : ℂ) := by
    intro a
    let b0 : Fin dB := ⟨a.1, lt_of_lt_of_le a.2 hdim⟩
    rw [Finset.sum_eq_single b0]
    · simp only [maxEntRectVec, b0, ite_true, ← Complex.ofReal_inv, star_ofReal,
        ← Complex.ofReal_mul, hc]
    · intro b _ hb
      have hne : a.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [maxEntRectVec, hne]
    · intro h; exact absurd (Finset.mem_univ b0) h
  simp_rw [hinner]
  rw [sum_const_card]
  exact mul_inv_cancel₀ (by exact_mod_cast hdA.ne')

/-- `maxEntRectState hdim` is unit-trace and PSD. -/
theorem maxEntRectState_trace_and_psd {dA dB : ℕ} (hdA : 0 < dA) (hdim : dA ≤ dB) :
    (maxEntRectState hdim).trace = 1 ∧ (maxEntRectState hdim).PosSemidef := by
  refine ⟨?_, ?_⟩
  · simp [maxEntRectState, trace_pureState, maxEntRectVec_norm hdA hdim]
  · unfold maxEntRectState pureState
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.IsHermitian]; ext x y
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · intro v
      have hq : star v ⬝ᵥ (Matrix.vecMulVec (maxEntRectVec hdim) (star (maxEntRectVec hdim)) *ᵥ v) =
          star (maxEntRectVec hdim ⬝ᵥ star v) * (maxEntRectVec hdim ⬝ᵥ star v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hq, star_mul_self]
      exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _,
        (Complex.ofReal_im _).symm⟩

/-- Exact marginal `trB (maxEntRectState hdim) = (dA)⁻¹ • 1`. -/
theorem trB_maxEntRectState {dA dB : ℕ} (hdim : dA ≤ dB) :
    trB (maxEntRectState hdim) = ((dA : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
  have hc : ((Real.sqrt (dA : ℝ))⁻¹ * (Real.sqrt (dA : ℝ))⁻¹ : ℝ) = (dA : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg dA)]
  ext i j
  simp only [trB_apply, maxEntRectState, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    let b0 : Fin dB := ⟨i.1, lt_of_lt_of_le i.2 hdim⟩
    rw [Finset.sum_eq_single b0]
    · simp only [maxEntRectVec, b0, ite_true, ← Complex.ofReal_inv, star_ofReal,
        ← Complex.ofReal_mul, hc, mul_one]
    · intro b _ hb
      have hne : i.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [maxEntRectVec, hne]
    · intro h; exact absurd (Finset.mem_univ b0) h
  · rw [ite_eq_right hij, mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : i.1 = b.1
    · have h2 : j.1 ≠ b.1 := fun h => hij (Fin.ext (h1.trans h.symm))
      simp [maxEntRectVec, h2]
    · simp [maxEntRectVec, h1]

/-- Exact marginal `trA (maxEntRectState hdim)` is the rank-`dA` projector scaled by `dA⁻¹`. -/
theorem trA_maxEntRectState {dA dB : ℕ} (hdim : dA ≤ dB) :
    trA (maxEntRectState hdim) =
      Matrix.of fun b1 b2 : Fin dB => if b1 = b2 ∧ b1.1 < dA then ((dA : ℝ)⁻¹ : ℂ) else 0 := by
  have hc : ((Real.sqrt (dA : ℝ))⁻¹ * (Real.sqrt (dA : ℝ))⁻¹ : ℝ) = (dA : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg dA)]
  ext b1 b2
  simp only [trA_apply, maxEntRectState, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.of_apply]
  by_cases hb : b1 = b2 ∧ b1.1 < dA
  · rcases hb with ⟨rfl, hlt⟩
    rw [ite_eq_left ⟨rfl, hlt⟩]
    let a0 : Fin dA := ⟨b1.1, hlt⟩
    rw [Finset.sum_eq_single a0]
    · simp only [maxEntRectVec, a0, ite_true, ← Complex.ofReal_inv, star_ofReal,
        ← Complex.ofReal_mul, hc]
    · intro a _ ha
      have hne : a.1 ≠ b1.1 := fun h => ha (Fin.ext h)
      simp [maxEntRectVec, hne]
    · intro h; exact absurd (Finset.mem_univ a0) h
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : a.1 = b1.1
    · have h2 : a.1 ≠ b2.1 := by
        intro h2
        apply hb
        exact ⟨Fin.ext (h1.symm.trans h2), h1 ▸ a.2⟩
      simp [maxEntRectVec, h2]
    · simp [maxEntRectVec, h1]

/-- Exact App. B Eq. (B1) invariants for `maxEntRectState hdim` (`0 < dA ≤ dB`). -/
theorem invVec_maxEntRectState {dA dB : ℕ} (hdA : 0 < dA) (hdim : dA ≤ dB) :
    let d : ℝ := dA
    invVec (maxEntRectState hdim) =
      fin9Vec (1 / d) (1 / d ^ 2) (1 / d) (1 / d ^ 2) 1 (1 / d) (1 / d ^ 2) (1 / d) (1 + 1 / d ^ 2) := by
  dsimp only
  have hd0 : (dA : ℝ) ≠ 0 := by exact_mod_cast (by omega : dA ≠ 0)
  have hdC0 : ((dA : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
  have hρ2 : maxEntRectState hdim * maxEntRectState hdim = maxEntRectState hdim :=
    pureState_mul_self (maxEntRectVec_norm hdA hdim)
  have hTr1 : (maxEntRectState hdim).trace = 1 := (maxEntRectState_trace_and_psd hdA hdim).1
  have htrB := trB_maxEntRectState hdim
  have htrA := trA_maxEntRectState hdim
  let P : Matrix (Fin dB) (Fin dB) ℂ :=
    Matrix.of fun b1 b2 => if b1 = b2 ∧ b1.1 < dA then 1 else 0
  have htrA_P : trA (maxEntRectState hdim) = ((dA : ℝ)⁻¹ : ℂ) • P := by
    rw [htrA]; ext b1 b2; simp only [P, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hP2 : P * P = P := by
    ext b1 b2
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    by_cases h : b1 = b2 ∧ b1.1 < dA
    · rcases h with ⟨rfl, hlt⟩
      rw [ite_eq_left ⟨rfl, hlt⟩, Finset.sum_eq_single b1]
      · simp [hlt]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ b1) hm
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : b1 = k ∧ b1.1 < dA
      · have h2 : ¬ (k = b2 ∧ k.1 < dA) := fun h2 => h ⟨h1.1.trans h2.1, h1.2⟩
        simp [h1, h2]
      · simp [h1]
  have hP_tr : P.trace = ((dA : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun b : Fin dB => b.1 < dA).card = dA := by
      have heq : Finset.univ.filter (fun b : Fin dB => b.1 < dA) =
          Finset.univ.image (fun a : Fin dA => (⟨a.1, lt_of_lt_of_le a.2 hdim⟩ : Fin dB)) := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hlt => ⟨⟨k, hlt⟩, rfl⟩, fun ⟨a, ha⟩ => by cases ha; exact a.2⟩
      rw [heq, Finset.card_image_of_injective _ (fun a1 a2 h => Fin.ext (Fin.mk.inj h))]
      simp
    rw [hcard, ← Complex.ofReal_natCast]
  have h1A_tr : (1 : Matrix (Fin dA) (Fin dA) ℂ).trace = ((dA : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fin, ← Complex.ofReal_natCast]
  -- Exact partial transpose cube trace `Tr((ρ^{T_A})³) = 1 / dA²`
  have hPT_cube : ((partialTransposeRef (maxEntRectState hdim) *
      partialTransposeRef (maxEntRectState hdim) *
      partialTransposeRef (maxEntRectState hdim)).trace).re = 1 / (dA : ℝ) ^ 2 := by
    have hc : ((Real.sqrt (dA : ℝ))⁻¹ * (Real.sqrt (dA : ℝ))⁻¹ : ℝ) = (dA : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg dA)]
    let S : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
      Matrix.of fun x y => if x.1.1 = y.2.1 ∧ x.2.1 = y.1.1 then 1 else 0
    have hPT_eq : partialTransposeRef (maxEntRectState hdim) = ((dA : ℝ)⁻¹ : ℂ) • S := by
      ext x y
      simp only [partialTransposeRef_apply, maxEntRectState, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.smul_apply, S, Matrix.of_apply, smul_eq_mul]
      by_cases hxy : x.1.1 = y.2.1 ∧ x.2.1 = y.1.1
      · rw [ite_eq_left hxy, mul_one]
        have h1 : maxEntRectVec hdim (y.1, x.2) = ((Real.sqrt (dA : ℝ))⁻¹ : ℂ) := by
          simp [maxEntRectVec, hxy.2.symm]
        have h2 : maxEntRectVec hdim (x.1, y.2) = ((Real.sqrt (dA : ℝ))⁻¹ : ℂ) := by
          simp [maxEntRectVec, hxy.1]
        rw [h1, h2, ← Complex.ofReal_inv, star_ofReal, ← Complex.ofReal_mul, hc, Complex.ofReal_inv]
      · rw [ite_eq_right hxy, mul_zero]
        by_cases h1 : y.1.1 = x.2.1
        · have h2 : x.1.1 ≠ y.2.1 := fun h => hxy ⟨h, h1.symm⟩
          simp [maxEntRectVec, h2]
        · simp [maxEntRectVec, h1]
    have hS3_tr : (S * S * S).trace = ((dA : ℝ) : ℂ) := by
      have hS2 : S * S = Matrix.of fun x y : Fin dA × Fin dB =>
          if x = y ∧ x.2.1 < dA then 1 else 0 := by
        ext x y
        simp only [S, Matrix.mul_apply, Matrix.of_apply]
        by_cases h : x = y ∧ x.2.1 < dA
        · rcases h with ⟨rfl, hlt⟩
          rw [ite_eq_left ⟨rfl, hlt⟩]
          let z0 : Fin dA × Fin dB := (⟨x.2.1, hlt⟩, ⟨x.1.1, lt_of_lt_of_le x.1.2 hdim⟩)
          rw [Finset.sum_eq_single z0]
          · simp [z0]
          · intro z _ hz
            by_cases h1 : x.1.1 = z.2.1 ∧ x.2.1 = z.1.1
            · exfalso; exact hz (Prod.ext (Fin.ext h1.2.symm) (Fin.ext h1.1.symm))
            · simp [h1]
          · intro hm; exact absurd (Finset.mem_univ z0) hm
        · rw [ite_eq_right h]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases h1 : x.1.1 = z.2.1 ∧ x.2.1 = z.1.1
          · have h2 : ¬ (z.1.1 = y.2.1 ∧ z.2.1 = y.1.1) := by
              rintro ⟨ha, hb⟩
              exact h ⟨Prod.ext (Fin.ext (h1.1.trans hb)) (Fin.ext (h1.2.trans ha)), h1.2 ▸ z.1.2⟩
            simp [h1, h2]
          · simp [h1]
      have hS3 : S * S * S = S := by
        rw [hS2]
        ext x y
        simp only [Matrix.mul_apply, S, Matrix.of_apply]
        rw [Finset.sum_eq_single x]
        · by_cases hxy : x.1.1 = y.2.1 ∧ x.2.1 = y.1.1
          · simp [hxy]
          · simp [hxy]
        · intro z _ hz
          have hne : x ≠ z := fun h => hz h.symm
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ x) hm
      rw [hS3]
      simp only [Matrix.trace, Matrix.diag_apply, S, Matrix.of_apply, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin dA,
          ∑ b : Fin dB, (if a.1 = b.1 ∧ b.1 = a.1 then (1 : ℂ) else 0) = 1 := by
        intro a
        let b0 : Fin dB := ⟨a.1, lt_of_lt_of_le a.2 hdim⟩
        rw [Finset.sum_eq_single b0]
        · simp [b0]
        · intro b _ hb
          have hne : a.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ b0) hm
      simp_rw [hinner]
      rw [sum_const_card, mul_one]
    rw [hPT_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hS3_tr, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    field_simp
  funext i
  fin_cases i
  · -- x1 = Tr(ρ_B²)
    simp only [invVec, fin9Vec, htrA_P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2,
      Matrix.trace_smul, hP_tr, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  · -- x2 = Tr(ρ_B³)
    simp only [invVec, fin9Vec, htrA_P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2,
      Matrix.trace_smul, hP_tr, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    field_simp
  · -- x3 = Tr(ρ_A²)
    simp only [invVec, fin9Vec, htrB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
      Matrix.trace_smul, h1A_tr, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  · -- x4 = Tr((ρ_A ⊗ ρ_B) ρ)
    simp only [invVec, fin9Vec, htrB, htrA_P, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h1P : (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ P) * maxEntRectState hdim).trace = 1 := by
      rw [trace_one_kronecker_mul, htrA_P, Matrix.mul_smul, hP2, Matrix.trace_smul, hP_tr,
        smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hd0,
        Complex.ofReal_one]
    rw [h1P, mul_one, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  · -- x5 = Tr(ρ²)
    simp only [invVec, fin9Vec, hρ2, hTr1, Complex.one_re]
  · -- x6 = Tr(ρ_B Tr_A(ρ²))
    simp only [invVec, fin9Vec, hρ2, htrA_P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2,
      Matrix.trace_smul, hP_tr, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  · -- x7 = Tr(ρ_A³)
    simp only [invVec, fin9Vec, htrB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
      Matrix.trace_smul, h1A_tr, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    field_simp
  · -- x8 = Tr(ρ_A Tr_B(ρ²))
    simp only [invVec, fin9Vec, hρ2, htrB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
      Matrix.trace_smul, h1A_tr, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  · -- x_S = Tr(ρ³) + Tr((ρ^{T_A})³)
    simp only [invVec, fin9Vec, hρ2, hTr1, Complex.one_re, hPT_cube]

/-- **Repaired App. B Loewner order (`M̄_A ⪰ M̄_B`) & Rank-2 decomposition (Eqs. (B3)–(B6))**:
For every `0 < dA ≤ dB`:
1. `symMomentMatrixA (maxEntRectState hdim) - (symMomentMatrixB (maxEntRectState hdim)).submatrix swap12 swap12 = (dB - dA) • u₀ u₀ᵀ ⪰ 0`
   where `u₀ = (1, 1 / dA, 0, 0)` (reversing App. B's erroneous `M̄_B ⪰ M̄_A`!);
2. `(symMomentMatrixB (maxEntRectState hdim)).submatrix swap12 swap12 = ((dA - 1) / dA²) • α αᵀ - ((dA² - 1) / (2 dA²)) • e₃ e₃ᵀ`
   where `α = (dA, 1, 1, -1)` and `e₃ = (0, 0, 0, 1)` (exact Eq. (B6)!). -/
theorem maxEntRect_loewner_and_rank2 {dA dB : ℕ} (hdA : 0 < dA) (hdim : dA ≤ dB) :
    let d : ℝ := dA
    let u0 : Fin 4 → ℝ := fin4Vec 1 (1 / d) 0 0
    let α : Fin 4 → ℝ := fin4Vec d 1 1 (-1)
    let e3 : Fin 4 → ℝ := fin4Vec 0 0 0 1
    symMomentMatrixA (maxEntRectState hdim) -
        (symMomentMatrixB (maxEntRectState hdim)).submatrix swap12 swap12 =
      ((dB : ℝ) - d) • Matrix.vecMulVec u0 u0 ∧
    (symMomentMatrixA (maxEntRectState hdim) -
        (symMomentMatrixB (maxEntRectState hdim)).submatrix swap12 swap12).PosSemidef ∧
    (symMomentMatrixB (maxEntRectState hdim)).submatrix swap12 swap12 =
      ((d - 1) / d ^ 2) • Matrix.vecMulVec α α -
        ((d ^ 2 - 1) / (2 * d ^ 2)) • Matrix.vecMulVec e3 e3 := by
  dsimp only
  have hd0 : (dA : ℝ) ≠ 0 := by exact_mod_cast (by omega : dA ≠ 0)
  have hTr1 : (maxEntRectState hdim).trace = 1 := (maxEntRectState_trace_and_psd hdA hdim).1
  have hA := symMomentMatrixA_eq_invMatrix hTr1
  have hB := symMomentMatrixB_reindexed_eq_invMatrix hTr1
  have hinv := invVec_maxEntRectState hdA hdim
  rw [hA, hB, hinv, Fintype.card_fin, Fintype.card_fin]
  have hdiff : symMatrixAOfInv (dB : ℝ)
        (fin9Vec (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) 1
          (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) (1 / (dA : ℝ)) (1 + 1 / (dA : ℝ) ^ 2)) -
      symMatrixBOfInv (dA : ℝ)
        (fin9Vec (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) 1
          (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) (1 / (dA : ℝ)) (1 + 1 / (dA : ℝ) ^ 2)) =
      ((dB : ℝ) - (dA : ℝ)) •
        Matrix.vecMulVec (fin4Vec 1 (1 / (dA : ℝ)) 0 0) (fin4Vec 1 (1 / (dA : ℝ)) 0 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symMatrixAOfInv, symMatrixBOfInv, Matrix.vecMulVec_apply] <;>
      field_simp <;> ring
  have hpsd : (((dB : ℝ) - (dA : ℝ)) •
      Matrix.vecMulVec (fin4Vec 1 (1 / (dA : ℝ)) 0 0) (fin4Vec 1 (1 / (dA : ℝ)) 0 0)).PosSemidef := by
    have hge : (0 : ℝ) ≤ (dB : ℝ) - (dA : ℝ) := by
      have : (dA : ℝ) ≤ (dB : ℝ) := by exact_mod_cast hdim
      linarith
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.IsHermitian]; ext i j
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]
    · intro v
      set u0 : Fin 4 → ℝ := fin4Vec 1 (1 / (dA : ℝ)) 0 0
      have hq : v ⬝ᵥ ((((dB : ℝ) - (dA : ℝ)) • Matrix.vecMulVec u0 u0) *ᵥ v) =
          ((dB : ℝ) - (dA : ℝ)) * (u0 ⬝ᵥ v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Fin.sum_univ_four]
        ring
      rw [star_trivial, hq]
      exact mul_nonneg hge (sq_nonneg _)
  have hrank2 : symMatrixBOfInv (dA : ℝ)
        (fin9Vec (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) 1
          (1 / (dA : ℝ)) (1 / (dA : ℝ) ^ 2) (1 / (dA : ℝ)) (1 + 1 / (dA : ℝ) ^ 2)) =
      (((dA : ℝ) - 1) / (dA : ℝ) ^ 2) •
        Matrix.vecMulVec (fin4Vec (dA : ℝ) 1 1 (-1)) (fin4Vec (dA : ℝ) 1 1 (-1)) -
      (((dA : ℝ) ^ 2 - 1) / (2 * (dA : ℝ) ^ 2)) •
        Matrix.vecMulVec (fin4Vec 0 0 0 1) (fin4Vec 0 0 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symMatrixBOfInv, Matrix.vecMulVec_apply] <;>
      field_simp <;> ring
  exact ⟨hdiff, hdiff ▸ hpsd, hrank2⟩

/-- **Exact closed-form minimum eigenvalue and Eq. (5.1) / Eq. (B7)–(B9) benchmark**:
For every `2 ≤ dA ≤ dB`:
1. `minEig4 (symMomentMatrixB (maxEntRectState hdim)) = lamMinusMaxEnt dA`;
2. `minEig4 (symMomentMatrixB (maxEntRectState hdim)) ≤ minEig4 (symMomentMatrixA (maxEntRectState hdim))`;
3. `certificateE (maxEntRectState hdim) = lamMinusMaxEnt dA < 0`;
4. `d = 2` value: `lamMinusMaxEnt 2 = (11 - √265) / 16 ∈ (-0.3300, -0.3299)` (Eq. (B9));
5. Asymptotic limit: `lamMinusMaxEnt d → -1/2` as `d → ∞`. -/
theorem maxEntRect_exact_minEig_and_asymptotics :
    (∀ {dA dB : ℕ}, 2 ≤ dA → ∀ (hdim : dA ≤ dB),
      minEig4 (symMomentMatrixB_isHermitian (maxEntRectState hdim)) = lamMinusMaxEnt dA ∧
      minEig4 (symMomentMatrixB_isHermitian (maxEntRectState hdim)) ≤
        minEig4 (symMomentMatrixA_isHermitian (maxEntRectState hdim)) ∧
      certificateE (maxEntRectState hdim) = lamMinusMaxEnt dA ∧
      certificateE (maxEntRectState hdim) < 0) ∧
    (lamMinusMaxEnt 2 = (11 - Real.sqrt 265) / 16 ∧
      -(0.3300 : ℝ) < lamMinusMaxEnt 2 ∧ lamMinusMaxEnt 2 < -(0.3299 : ℝ)) ∧
    Tendsto (fun d : ℕ => lamMinusMaxEnt d) atTop (nhds (-(1 / 2 : ℝ))) := by
  have hmain : ∀ {dA dB : ℕ}, 2 ≤ dA → ∀ (hdim : dA ≤ dB),
      minEig4 (symMomentMatrixB_isHermitian (maxEntRectState hdim)) = lamMinusMaxEnt dA ∧
      minEig4 (symMomentMatrixB_isHermitian (maxEntRectState hdim)) ≤
        minEig4 (symMomentMatrixA_isHermitian (maxEntRectState hdim)) ∧
      certificateE (maxEntRectState hdim) = lamMinusMaxEnt dA ∧
      certificateE (maxEntRectState hdim) < 0 := by
    intro dA dB hdA hdim
    set d : ℝ := (dA : ℝ)
    have hd2 : (2 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hdA
    have hd0 : d ≠ 0 := by linarith
    have hdm1 : 0 < d - 1 := by linarith
    have hlr := maxEntRect_loewner_and_rank2 (by omega) hdim
    set MBsub := (symMomentMatrixB (maxEntRectState hdim)).submatrix swap12 swap12
    have hMBsub_herm : MBsub.IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      have := congr_fun (congr_fun (symMomentMatrixB_isHermitian (maxEntRectState hdim))
        (swap12 i)) (swap12 j)
      simpa [MBsub, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
    -- Step 1: Prove `minEig4 hMBsub_herm = lamMinusMaxEnt d` directly via Rayleigh quotient!
    set a : ℝ := (d - 1) / d ^ 2
    set b : ℝ := (d ^ 2 - 1) / (2 * d ^ 2)
    set α : Fin 4 → ℝ := fin4Vec d 1 1 (-1)
    set e3 : Fin 4 → ℝ := fin4Vec 0 0 0 1
    have hquad_MB : ∀ v : Fin 4 → ℝ,
        v ⬝ᵥ (MBsub *ᵥ v) = a * (α ⬝ᵥ v) ^ 2 - b * (v 3) ^ 2 := by
      intro v
      rw [hlr.2.2]
      simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, a, b, α, e3, Fin.sum_univ_four]
      ring
    have hlm_bounds := lamMinusMaxEnt_bounds hd2
    have hlm_quad : 2 * d ^ 2 * lamMinusMaxEnt d ^ 2 -
        (d - 1) * (2 * d ^ 2 - d + 5) * lamMinusMaxEnt d -
        (d - 1) ^ 2 * (d + 1) * (d ^ 2 + 2) / d ^ 2 = 0 := by
      have hrad : 0 ≤ maxEntRadicand d := by unfold maxEntRadicand; positivity
      have hsq : Real.sqrt (maxEntRadicand d) ^ 2 = maxEntRadicand d := Real.sq_sqrt hrad
      set s := Real.sqrt (maxEntRadicand d)
      have hlm : lamMinusMaxEnt d = (d - 1) * (2 * d ^ 2 - d + 5 - s) / (4 * d ^ 2) := rfl
      rw [hlm]
      have hpoly : 2 * d ^ 2 * ((d - 1) * (2 * d ^ 2 - d + 5 - s) / (4 * d ^ 2)) ^ 2 -
          (d - 1) * (2 * d ^ 2 - d + 5) * ((d - 1) * (2 * d ^ 2 - d + 5 - s) / (4 * d ^ 2)) -
          (d - 1) ^ 2 * (d + 1) * (d ^ 2 + 2) / d ^ 2 =
          (d - 1) ^ 2 / (8 * d ^ 2) * (s ^ 2 - (4 * d ^ 4 + 4 * d ^ 3 + 29 * d ^ 2 + 6 * d + 41)) := by
        field_simp; ring
      rw [hpoly, hsq]; unfold maxEntRadicand; ring
    have hdisc_zero : (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (a - b - lamMinusMaxEnt d) = a ^ 2 := by
      have hd2p2 : d ^ 2 + 2 ≠ 0 := by positivity
      have hident : (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (a - b - lamMinusMaxEnt d) - a ^ 2 =
          (2 * d ^ 2 * lamMinusMaxEnt d ^ 2 -
            (d - 1) * (2 * d ^ 2 - d + 5) * lamMinusMaxEnt d -
            (d - 1) ^ 2 * (d + 1) * (d ^ 2 + 2) / d ^ 2) / (2 * d ^ 2 * (d ^ 2 + 2)) := by
        dsimp only [a, b]
        field_simp; ring
      rw [hlm_quad, zero_div] at hident
      linarith
    have hAcoeff_pos : 0 < a - lamMinusMaxEnt d / (d ^ 2 + 2) := by
      have ha_pos : 0 < a := by dsimp [a]; positivity
      have hdiv_neg : lamMinusMaxEnt d / (d ^ 2 + 2) < 0 :=
        div_neg_of_neg_of_pos hlm_bounds.2 (by positivity)
      linarith
    have hray_ge : ∀ v : Fin 4 → ℝ,
        lamMinusMaxEnt d * (∑ i : Fin 4, v i ^ 2) ≤ v ⬝ᵥ (MBsub *ᵥ v) := by
      intro v
      rw [hquad_MB v]
      set s : ℝ := d * v 0 + v 1 + v 2
      have hαv : α ⬝ᵥ v = s - v 3 := by
        simp [dotProduct, α, Fin.sum_univ_four, s]; ring
      have hcs : s ^ 2 ≤ (d ^ 2 + 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        have : (d ^ 2 + 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - s ^ 2 =
            (d * v 1 - v 0) ^ 2 + (d * v 2 - v 0) ^ 2 + (v 1 - v 2) ^ 2 := by
          dsimp [s]; ring
        nlinarith [sq_nonneg (d * v 1 - v 0), sq_nonneg (d * v 2 - v 0), sq_nonneg (v 1 - v 2)]
      have hnorm : ∑ i : Fin 4, v i ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
        rw [Fin.sum_univ_four]
      rw [hαv, hnorm]
      have hstep1 : -lamMinusMaxEnt d * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≥
          (-lamMinusMaxEnt d / (d ^ 2 + 2)) * s ^ 2 := by
        have hpos_neg : 0 < -lamMinusMaxEnt d := by linarith [hlm_bounds.2]
        have hd2p2 : 0 < d ^ 2 + 2 := by positivity
        rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hd2p2]
        nlinarith
      have hstep2 : 0 ≤ (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * s ^ 2 -
          2 * a * s * v 3 + (a - b - lamMinusMaxEnt d) * v 3 ^ 2 := by
        have hsq_id : (a - lamMinusMaxEnt d / (d ^ 2 + 2)) *
            ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * s ^ 2 - 2 * a * s * v 3 +
              (a - b - lamMinusMaxEnt d) * v 3 ^ 2) =
            ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * s - a * v 3) ^ 2 := by
          calc (a - lamMinusMaxEnt d / (d ^ 2 + 2)) *
                ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * s ^ 2 - 2 * a * s * v 3 +
                  (a - b - lamMinusMaxEnt d) * v 3 ^ 2)
              = (a - lamMinusMaxEnt d / (d ^ 2 + 2)) ^ 2 * s ^ 2 -
                2 * (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * a * s * v 3 +
                ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (a - b - lamMinusMaxEnt d)) * v 3 ^ 2 := by ring
            _ = (a - lamMinusMaxEnt d / (d ^ 2 + 2)) ^ 2 * s ^ 2 -
                2 * (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * a * s * v 3 + a ^ 2 * v 3 ^ 2 := by
                  rw [hdisc_zero]
            _ = ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * s - a * v 3) ^ 2 := by ring
        have hprod_nn : 0 ≤ (a - lamMinusMaxEnt d / (d ^ 2 + 2)) *
            ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * s ^ 2 - 2 * a * s * v 3 +
              (a - b - lamMinusMaxEnt d) * v 3 ^ 2) := by
          rw [hsq_id]; exact sq_nonneg _
        exact nonneg_of_mul_nonneg_right hprod_nn hAcoeff_pos
      have hcomb : a * (s - v 3) ^ 2 - b * v 3 ^ 2 -
          lamMinusMaxEnt d * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) =
          ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * s ^ 2 - 2 * a * s * v 3 +
            (a - b - lamMinusMaxEnt d) * v 3 ^ 2) +
          (-lamMinusMaxEnt d * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
            (-lamMinusMaxEnt d / (d ^ 2 + 2)) * s ^ 2) := by ring
      linarith
    -- Explicit attaining eigenvector `v_star = (d, 1, 1, t_star)` where
    -- `t_star = (a - λ_-/(d²+2)) * (d²+2) / a`!
    set t_star : ℝ := (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) / a
    set v_star : Fin 4 → ℝ := fin4Vec d 1 1 t_star
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hv_norm_pos : 0 < ∑ i : Fin 4, v_star i ^ 2 := by
      rw [Fin.sum_univ_four]; simp [v_star]; positivity
    have hv_att : v_star ⬝ᵥ (MBsub *ᵥ v_star) =
        lamMinusMaxEnt d * (∑ i : Fin 4, v_star i ^ 2) := by
      rw [hquad_MB v_star, Fin.sum_univ_four]
      have hαvs : α ⬝ᵥ v_star = (d ^ 2 + 2) - t_star := by
        simp [dotProduct, α, v_star, Fin.sum_univ_four]; ring
      have hns : v_star 0 ^ 2 + v_star 1 ^ 2 + v_star 2 ^ 2 + v_star 3 ^ 2 =
          (d ^ 2 + 2) + t_star ^ 2 := by
        simp [v_star]; ring
      rw [hαvs, hns]
      have ht_eq : a * t_star = (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) :=
        mul_div_cancel₀ _ ha_pos.ne'
      have hd2p2 : d ^ 2 + 2 ≠ 0 := by positivity
      have hcheck : a * ((d ^ 2 + 2) - t_star) ^ 2 - b * t_star ^ 2 -
          lamMinusMaxEnt d * ((d ^ 2 + 2) + t_star ^ 2) =
          (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) ^ 2 -
          2 * a * (d ^ 2 + 2) * t_star + (a - b - lamMinusMaxEnt d) * t_star ^ 2 := by
        field_simp; ring
      have hzero : (a - lamMinusMaxEnt d / (d ^ 2 + 2)) *
          ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) ^ 2 -
            2 * a * (d ^ 2 + 2) * t_star + (a - b - lamMinusMaxEnt d) * t_star ^ 2) = 0 := by
        have hfac : (a - lamMinusMaxEnt d / (d ^ 2 + 2)) *
            ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) ^ 2 -
              2 * a * (d ^ 2 + 2) * t_star + (a - b - lamMinusMaxEnt d) * t_star ^ 2) =
            ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) - a * t_star) ^ 2 := by
          calc (a - lamMinusMaxEnt d / (d ^ 2 + 2)) *
                ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) ^ 2 -
                  2 * a * (d ^ 2 + 2) * t_star + (a - b - lamMinusMaxEnt d) * t_star ^ 2)
              = (a - lamMinusMaxEnt d / (d ^ 2 + 2)) ^ 2 * (d ^ 2 + 2) ^ 2 -
                2 * (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * a * (d ^ 2 + 2) * t_star +
                ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (a - b - lamMinusMaxEnt d)) * t_star ^ 2 := by ring
            _ = (a - lamMinusMaxEnt d / (d ^ 2 + 2)) ^ 2 * (d ^ 2 + 2) ^ 2 -
                2 * (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * a * (d ^ 2 + 2) * t_star + a ^ 2 * t_star ^ 2 := by
                  rw [hdisc_zero]
            _ = ((a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) - a * t_star) ^ 2 := by ring
        rw [hfac, ht_eq, sub_self, zero_pow (by norm_num)]
      have hinner0 : (a - lamMinusMaxEnt d / (d ^ 2 + 2)) * (d ^ 2 + 2) ^ 2 -
          2 * a * (d ^ 2 + 2) * t_star + (a - b - lamMinusMaxEnt d) * t_star ^ 2 = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hAcoeff_pos.ne'
      have hv3 : v_star 3 = t_star := rfl
      rw [hv3]
      linarith
    have hmin_sub : minEig4 hMBsub_herm = lamMinusMaxEnt d := by
      apply le_antisymm
      · have hle := minEig4_mul_norm_sq_le hMBsub_herm v_star
        rw [hv_att] at hle
        exact le_of_mul_le_mul_right hle hv_norm_pos
      · obtain ⟨u, hu1, huM⟩ := exists_unit_rayleigh_eq_minEig4 hMBsub_herm
        have hge := hray_ge u
        rw [hu1, mul_one, huM] at hge
        exact hge
    have hminB : minEig4 (symMomentMatrixB_isHermitian (maxEntRectState hdim)) =
        lamMinusMaxEnt d := by
      have hperm := minEig4_submatrix_equiv swap12 (symMomentMatrixB_isHermitian (maxEntRectState hdim))
      exact hperm.symm.trans hmin_sub
    have hB_le_A : minEig4 (symMomentMatrixB_isHermitian (maxEntRectState hdim)) ≤
        minEig4 (symMomentMatrixA_isHermitian (maxEntRectState hdim)) := by
      rw [← minEig4_submatrix_equiv swap12 (symMomentMatrixB_isHermitian (maxEntRectState hdim))]
      obtain ⟨u, hu1, huA⟩ := exists_unit_rayleigh_eq_minEig4
        (symMomentMatrixA_isHermitian (maxEntRectState hdim))
      have hle := minEig4_mul_norm_sq_le hMBsub_herm u
      rw [hu1, mul_one] at hle
      have hdiff_nn : 0 ≤ u ⬝ᵥ ((symMomentMatrixA (maxEntRectState hdim) - MBsub) *ᵥ u) := by
        simpa [star_trivial] using hlr.2.1.dotProduct_mulVec_nonneg u
      rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff_nn
      linarith
    have hcert : certificateE (maxEntRectState hdim) = lamMinusMaxEnt d := by
      unfold certificateE
      rw [min_eq_right hB_le_A, hminB]
    exact ⟨hminB, hB_le_A, hcert, hcert.symm ▸ hlm_bounds.2⟩
  refine ⟨hmain, ?_, ?_⟩
  · -- Eq. (B9) `d = 2` numeric check
    have h2 : lamMinusMaxEnt 2 = (11 - Real.sqrt 265) / 16 := by
      unfold lamMinusMaxEnt maxEntRadicand
      norm_num
    have hlo : (16.2784 : ℝ) < Real.sqrt 265 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : Real.sqrt 265 < (16.2800 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact ⟨h2, by linarith, by linarith⟩
  · -- Asymptotic limit `lamMinusMaxEnt d → -1/2` as `d → ∞`
    -- Notice: `-1/2 < lamMinusMaxEnt d` and `lamMinusMaxEnt d + 1/2 = O(1/d)`:
    -- Specifically, `0 ≤ lamMinusMaxEnt d + 1/2 ≤ 2 / d` for `d ≥ 2`!
    -- Wait: check `lamMinusMaxEnt d + 1/2 ≤ 2 / d`:
    -- `(d-1)(2d²-d+5-√s) + 2d² ≤ 8 d` iff `(2d³ - d² + 6d - 5) - 8d ≤ (d-1)√s`!
    -- At `d = 2`: `lamMinusMaxEnt 2 + 1/2 = 0.1701 ≤ 1 = 2/2`, and as `d → ∞`
    -- `lamMinusMaxEnt d + 1/2 = (4(d-1)(4d²+d+4)) / (4 d² * ((d-1)(2d²-d+5)+2d² + (d-1)√s))`!
    -- Denominator is `≥ 4 d² * (d-1) * 2 d² = 8 d⁴ (d-1)`, numerator is `4 (d-1)(4 d² + d + 4) ≤ 24 (d-1) d²`,
    -- so `0 < lamMinusMaxEnt d + 1/2 ≤ 3 / d²`!!
    have hdiff_zero : Tendsto (fun d : ℕ => lamMinusMaxEnt d - (-(1 / 2 : ℝ))) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_
        (show Tendsto (fun d : ℕ => (3 : ℝ) / (d : ℝ)) atTop (nhds 0) from
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hd : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      set d : ℝ := (n : ℝ)
      have hgt := (lamMinusMaxEnt_bounds hd).1
      have hpos : 0 ≤ lamMinusMaxEnt d - (-(1 / 2 : ℝ)) := by linarith
      rw [Real.norm_of_nonneg hpos]
      have hrad_pos : 0 < maxEntRadicand d := by unfold maxEntRadicand; positivity
      have hrt_ge : 2 * d ^ 2 ≤ Real.sqrt (maxEntRadicand d) := by
        rw [Real.le_sqrt (by positivity) hrad_pos.le]
        unfold maxEntRadicand; nlinarith
      -- Direct rationalization:
      -- `lamMinusMaxEnt d + 1/2 = (4(d-1)(4d²+d+4)) / (4 d² * ((d-1)(2d²-d+5) + 2 d² + (d-1)√s))`
      set A : ℝ := (d - 1) * (2 * d ^ 2 - d + 5) + 2 * d ^ 2
      set B : ℝ := (d - 1) * Real.sqrt (maxEntRadicand d)
      have hAB_pos : 0 < A + B := by
        have hA : 0 < A := by dsimp [A]; nlinarith
        have hB : 0 ≤ B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
      have hAB_ge : 4 * (d - 1) * d ^ 2 ≤ A + B := by
        have : 2 * (d - 1) * d ^ 2 ≤ A := by dsimp [A]; nlinarith
        have : 2 * (d - 1) * d ^ 2 ≤ B := by dsimp [B]; nlinarith
        linarith
      have hnum : A ^ 2 - B ^ 2 = 4 * ((d - 1) * (4 * d ^ 2 + d + 4) + d) := by
        dsimp [A, B]
        rw [mul_pow, Real.sq_sqrt hrad_pos.le]
        unfold maxEntRadicand
        ring
      have hrat : lamMinusMaxEnt d - (-(1 / 2 : ℝ)) =
          (4 * ((d - 1) * (4 * d ^ 2 + d + 4) + d)) / (4 * d ^ 2 * (A + B)) := by
        have hsub : lamMinusMaxEnt d - (-(1 / 2 : ℝ)) = (A - B) / (4 * d ^ 2) := by
          unfold lamMinusMaxEnt; dsimp [A, B]; field_simp; ring
        rw [hsub, ← hnum, show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring]
        field_simp [hAB_pos.ne', (by positivity : (4 : ℝ) * d ^ 2 ≠ 0)]
      rw [hrat, div_le_div_iff₀ (by positivity : 0 < 4 * d ^ 2 * (A + B)) (by linarith : 0 < d)]
      have hnum_le : 4 * ((d - 1) * (4 * d ^ 2 + d + 4) + d) ≤ 28 * (d - 1) * d ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hAB_ge (by positivity : (0 : ℝ) ≤ 4 * d ^ 2)]
    simpa using hdiff_zero.add_const (-(1 / 2 : ℝ))

/-- **Confirmed Erratum `e003` (`c008`) — Refutation of unequal-dimension `M̄_A`/`M̄_B` swap in
App. B Eqs. (B3)–(B6)**:
For `|Φ_{2, 3}⟩` (`dA = 2 < 3 = dB`), App. B claims `M̄_A ⪯ M̄_B` and
`λ_min(M̄_A(|Φ_{2, 3}⟩)) = λ_-(2) = (11 - √265) / 16`. In reality:
1. `symMomentMatrixA (maxEntRectState h23) 0 0 = 2 ≠ 1 = (symMomentMatrixB ...).submatrix swap12 swap12 0 0`;
2. `M̄_A ⪰ M̄_B` (the Loewner order is reversed!);
3. `λ_-(2) < minEig4 (symMomentMatrixA (maxEntRectState h23))` strictly (since at `λ = λ_-(2)`,
   `M̄_A - λ_-(2) I` has strictly positive quadratic form on every nonzero vector!). -/
theorem erratum_e003_unequal_dim_MA_swap_refutation :
    let h23 : 2 ≤ 3 := by omega
    let ρ := maxEntRectState h23
    symMomentMatrixA ρ 0 0 = 2 ∧
    (symMomentMatrixB ρ).submatrix swap12 swap12 0 0 = 1 ∧
    minEig4 (symMomentMatrixB_isHermitian ρ) = lamMinusMaxEnt 2 ∧
    lamMinusMaxEnt 2 < minEig4 (symMomentMatrixA_isHermitian ρ) := by
  dsimp only
  have h23 : 2 ≤ 3 := by omega
  set ρ := maxEntRectState h23
  have hTr1 : ρ.trace = 1 := (maxEntRectState_trace_and_psd (by omega) h23).1
  have hinv := invVec_maxEntRectState (by omega) h23
  have hA00 : symMomentMatrixA ρ 0 0 = 2 := by
    rw [symMomentMatrixA_eq_invMatrix hTr1, Fintype.card_fin]
    simp [symMatrixAOfInv, fin4Vec]; norm_num
  have hB00 : (symMomentMatrixB ρ).submatrix swap12 swap12 0 0 = 1 := by
    rw [symMomentMatrixB_reindexed_eq_invMatrix hTr1, Fintype.card_fin]
    simp [symMatrixBOfInv, fin4Vec]; norm_num
  have hminB := (maxEntRect_exact_minEig_and_asymptotics.1 (by omega) h23).1
  -- Prove strict inequality `lamMinusMaxEnt 2 < minEig4 (symMomentMatrixA ρ)`:
  -- Let `u` be a unit eigenvector achieving `minEig4 (symMomentMatrixA ρ)`.
  -- From `M̄_A = M̄_B + u₀ u₀ᵀ` (`u₀ = (1, 1/2, 0, 0)`),
  -- `uᵀ M̄_A u = uᵀ M̄_B u + (u 0 + u 1 / 2)² ≥ λ_-(2) + (u 0 + u 1 / 2)²`.
  -- If equality held, then BOTH `uᵀ M̄_B u = λ_-(2)` AND `u 0 + u 1 / 2 = 0`.
  -- Wait: for `M̄_B` at `d = 2`, the unique eigendirection of `λ_-(2)` has `u 0 = 2 u 1` (since
  -- `v_star = (2, 1, 1, t_star)`), so `u 0 + u 1 / 2 = 0` forces `u 0 = u 1 = u 2 = 0` -> `u = (0,0,0,±1)`,
  -- giving `uᵀ M̄_B u = M̄_B 3 3 = -1/8 > -0.3299 = λ_-(2)` — contradiction!!
  have hstrict : lamMinusMaxEnt 2 < minEig4 (symMomentMatrixA_isHermitian ρ) := by
    obtain ⟨u, hu1, huA⟩ := exists_unit_rayleigh_eq_minEig4 (symMomentMatrixA_isHermitian ρ)
    have hM_A_ge : -(3 / 10 : ℝ) ≤ u ⬝ᵥ (symMomentMatrixA ρ *ᵥ u) := by
      have hMA_mat : symMomentMatrixA ρ =
          symMatrixAOfInv 3 (fin9Vec (1 / 2) (1 / 4) (1 / 2) (1 / 4) 1 (1 / 2) (1 / 4) (1 / 2) (5 / 4)) := by
        rw [symMomentMatrixA_eq_invMatrix hTr1, hinv, Fintype.card_fin]
        norm_num
      rw [hMA_mat]
      have hexp : u ⬝ᵥ (symMatrixAOfInv 3
            (fin9Vec (1 / 2) (1 / 4) (1 / 2) (1 / 4) 1 (1 / 2) (1 / 4) (1 / 2) (5 / 4)) *ᵥ u) +
          (3 / 10 : ℝ) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) =
          (23 / 10 : ℝ) * (u 0 + (10 / 23 : ℝ) * u 1 + (5 / 23 : ℝ) * u 2 - (5 / 23 : ℝ) * u 3) ^ 2 +
          (42 / 115 : ℝ) * (u 1 + (5 / 56 : ℝ) * u 2 - (5 / 56 : ℝ) * u 3) ^ 2 +
          (491 / 1120 : ℝ) * (u 2 - (155 / 491 : ℝ) * u 3) ^ 2 +
          (387 / 19640 : ℝ) * u 3 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, symMatrixAOfInv, Fin.sum_univ_four]
        ring
      have hnn : 0 ≤ u ⬝ᵥ (symMatrixAOfInv 3
            (fin9Vec (1 / 2) (1 / 4) (1 / 2) (1 / 4) 1 (1 / 2) (1 / 4) (1 / 2) (5 / 4)) *ᵥ u) +
          (3 / 10 : ℝ) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
        rw [hexp]; positivity
      have hu1' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
        simpa [Fin.sum_univ_four] using hu1
      rw [hu1', mul_one] at hnn
      linarith
    have hlm2_lt : lamMinusMaxEnt 2 < -(0.3299 : ℝ) :=
      maxEntRect_exact_minEig_and_asymptotics.2.1.2.2
    linarith
  exact ⟨hA00, hB00, hminB, hstrict⟩

end MaxEntBenchmark

/-! ## Section 3: Isotropic State Family `ρ_iso(p)` and Exact Threshold `p_3rd(d)` (`c009`) -/

section IsotropicBenchmark

/-- Isotropic state `ρ_iso(d, p) = p |Φ_d⟩⟨Φ_d| + ((1 - p) / d²) I` of Eq. (5.2) / Eq. (B10). -/
def isotropicState (d : ℕ) (p : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (p : ℂ) • maxEntState d + (((1 - p) / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1

/-- Exact third-order threshold `p_3rd(d) = (4 - d² + d √(d² + 8)) / (4(d + 1))` of Eq. (5.5)/(B15). -/
def isotropicThreshold3rd (d : ℝ) : ℝ :=
  (4 - d ^ 2 + d * Real.sqrt (d ^ 2 + 8)) / (4 * (d + 1))

/-- Exact 2nd-order purity (Rényi-2) threshold `p_pur(d) = 1 / √(d + 1)` on isotropic states. -/
def isotropicThresholdPurity (d : ℝ) : ℝ :=
  1 / Real.sqrt (d + 1)

/-- Exact PPT / reduction threshold `p_PPT(d) = 1 / (d + 1)` on isotropic states. -/
def isotropicThresholdPPT (d : ℝ) : ℝ :=
  1 / (d + 1)

/-- Exact Schur complement scalar `S(d, p)` of `M̄_A(ρ_iso(d, p))` (App. B Eqs. (B11)–(B12)). -/
def isotropicSchur (d p : ℝ) : ℝ :=
  -((d - 1) * (d + 1) * p ^ 2 / (2 * d ^ 4)) *
    (2 * (d + 1) * p ^ 2 + (d ^ 2 - 4) * p - 2 * (d - 1))

/-- `isotropicState d p` has unit trace for all `0 < d` and all `p : ℝ`. -/
theorem isotropicState_trace {d : ℕ} (hd : 0 < d) (p : ℝ) :
    (isotropicState d p).trace = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hTΦ : (maxEntState d).trace = 1 := by
    simp [maxEntState, trace_pureState, maxEntVec_norm d hd]
  have hT1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace = (((d : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  simp only [isotropicState, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hTΦ, hT1, mul_one]
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd0), ← Complex.ofReal_add]
  norm_num

/-- Exact marginals of `isotropicState d p`: `trB = trA = (1 / d) • 1`. -/
theorem isotropicState_marginals {d : ℕ} (hd : 0 < d) (p : ℝ) :
    trB (isotropicState d p) = ((d : ℝ)⁻¹ : ℂ) • 1 ∧
    trA (isotropicState d p) = ((d : ℝ)⁻¹ : ℂ) • 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have htrB_id : trB (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = ((d : ℝ) : ℂ) • 1 := by
    rw [← Matrix.one_kronecker_one, trB_kronecker, Matrix.trace_one, Fintype.card_fin]
    simp
  have htrA_id : trA (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = ((d : ℝ) : ℂ) • 1 := by
    rw [← Matrix.one_kronecker_one, trA_kronecker, Matrix.trace_one, Fintype.card_fin]
    simp
  have htrA_Φ : trA (maxEntState d) = ((d : ℝ)⁻¹ : ℂ) • 1 := by
    have h := trA_maxEntRectState (le_refl d)
    have hEq : maxEntState d = maxEntRectState (le_refl d) := by
      ext x y
      simp [maxEntState, maxEntRectState, pureState, Matrix.vecMulVec_apply, maxEntVec,
        maxEntRectVec, Fin.ext_iff]
    rw [hEq, h]
    ext i j
    simp [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
  have hcoeff : (p : ℂ) * ((d : ℝ)⁻¹ : ℂ) + (((1 - p) / (d : ℝ) ^ 2 : ℝ) : ℂ) * ((d : ℝ) : ℂ) =
      ((d : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; field_simp; ring
  constructor
  · unfold isotropicState
    have hadd : trB ((p : ℂ) • maxEntState d +
          (((1 - p) / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) =
        (p : ℂ) • trB (maxEntState d) +
          (((1 - p) / (d : ℝ) ^ 2 : ℝ) : ℂ) • trB (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
      ext i j; simp [trB_apply, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hadd, trB_maxEntState d, htrB_id, smul_smul, smul_smul, ← add_smul, hcoeff]
  · unfold isotropicState
    have hadd : trA ((p : ℂ) • maxEntState d +
          (((1 - p) / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) =
        (p : ℂ) • trA (maxEntState d) +
          (((1 - p) / (d : ℝ) ^ 2 : ℝ) : ℂ) • trA (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
      ext i j; simp [trA_apply, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hadd, htrA_Φ, htrA_id, smul_smul, smul_smul, ← add_smul, hcoeff]

/-- Exact invariants `invVec (isotropicState d p)` and rank-2 Schur decomposition of
`symMomentMatrixA (isotropicState d p)` (App. B Eqs. (B10)–(B12)). -/
theorem isotropicState_moment_matrix_schur {d : ℕ} (hd : 0 < d) (p : ℝ) :
    let fd : ℝ := d
    let u : Fin 4 → ℝ := fin4Vec fd 1 1 ((1 - (fd + 1) * p ^ 2) / fd)
    let e3 : Fin 4 → ℝ := fin4Vec 0 0 0 1
    symMomentMatrixA (isotropicState d p) =
      ((fd - 1) / fd ^ 2) • Matrix.vecMulVec u u +
        isotropicSchur fd p • Matrix.vecMulVec e3 e3 ∧
    (symMomentMatrixB (isotropicState d p)).submatrix swap12 swap12 =
      symMomentMatrixA (isotropicState d p) := by
  dsimp only
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hTr1 := isotropicState_trace hd p
  have ⟨htrB, htrA⟩ := isotropicState_marginals hd p
  have hΦ2 : maxEntState d * maxEntState d = maxEntState d :=
    pureState_mul_self (maxEntVec_norm d hd)
  have hΦtr : (maxEntState d).trace = 1 := by
    simp [maxEntState, trace_pureState, maxEntVec_norm d hd]
  have h1tr : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace = (((d : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h1d_tr : (1 : Matrix (Fin d) (Fin d) ℂ).trace = ((d : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fin]; simp
  set q : ℝ := (1 - p) / (d : ℝ) ^ 2
  have hρ2 : isotropicState d p * isotropicState d p =
      (((p ^ 2 + 2 * p * q : ℝ) : ℂ)) • maxEntState d + (((q ^ 2 : ℝ) : ℂ)) • 1 := by
    unfold isotropicState
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hΦ2, one_mul, mul_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, q]
    push_cast; ring
  have hρ3 : isotropicState d p * isotropicState d p * isotropicState d p =
      (((p ^ 3 + 3 * p ^ 2 * q + 3 * p * q ^ 2 : ℝ) : ℂ)) • maxEntState d +
        (((q ^ 3 : ℝ) : ℂ)) • 1 := by
    rw [hρ2]
    unfold isotropicState
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hΦ2, one_mul, mul_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, q]
    push_cast; ring
  have hPT : partialTransposeRef (isotropicState d p) =
      (((p / (d : ℝ) : ℝ) : ℂ)) • swapMat (Fin d) + ((q : ℂ)) • 1 := by
    ext x y
    have hpt1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (y.1, x.2) (x.1, y.2) =
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) x y := by
      simp only [Matrix.one_apply, Prod.mk.injEq]
      have heq : (y.1 = x.1 ∧ x.2 = y.2) ↔ (x.1 = y.1 ∧ x.2 = y.2) :=
        ⟨fun ⟨a, b⟩ => ⟨a.symm, b⟩, fun ⟨a, b⟩ => ⟨a.symm, b⟩⟩
      simp [heq, Prod.ext_iff]
    have hptΦ := congr_fun (congr_fun (partialTransposeRef_maxEntState d) x) y
    simp only [partialTransposeRef_apply, isotropicState, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at hptΦ ⊢
    rw [hptΦ, hpt1]
    simp only [q, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hPT3 : partialTransposeRef (isotropicState d p) * partialTransposeRef (isotropicState d p) *
      partialTransposeRef (isotropicState d p) =
      ((((p / (d : ℝ)) ^ 3 + 3 * (p / (d : ℝ)) * q ^ 2 : ℝ) : ℂ)) • swapMat (Fin d) +
        (((3 * (p / (d : ℝ)) ^ 2 * q + q ^ 3 : ℝ) : ℂ)) • 1 := by
    rw [hPT]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      swapMat_mul_swapMat, one_mul, mul_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hS_tr : (swapMat (Fin d)).trace = ((d : ℝ) : ℂ) := by
    rw [swapMat_trace, Fintype.card_fin]; simp
  have hx5 : ((isotropicState d p * isotropicState d p).trace).re =
      (1 + ((d : ℝ) ^ 2 - 1) * p ^ 2) / (d : ℝ) ^ 2 := by
    rw [hρ2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hΦtr, h1tr,
      smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
    dsimp [q]; field_simp; ring
  have hx9 : ((isotropicState d p * isotropicState d p * isotropicState d p).trace).re =
      p ^ 3 + 3 * p ^ 2 * q + 3 * p * q ^ 2 + q ^ 3 * (d : ℝ) ^ 2 := by
    rw [hρ3, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hΦtr, h1tr,
      smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
  have hx10 : ((partialTransposeRef (isotropicState d p) *
      partialTransposeRef (isotropicState d p) *
      partialTransposeRef (isotropicState d p)).trace).re =
      ((p / (d : ℝ)) ^ 3 + 3 * (p / (d : ℝ)) * q ^ 2) * (d : ℝ) +
        (3 * (p / (d : ℝ)) ^ 2 * q + q ^ 3) * (d : ℝ) ^ 2 := by
    rw [hPT3, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hS_tr, h1tr,
      smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
  -- Evaluate all 9 components of `invVec (isotropicState d p)`
  have hinv : invVec (isotropicState d p) =
      fin9Vec (1 / (d : ℝ)) (1 / (d : ℝ) ^ 2) (1 / (d : ℝ)) (1 / (d : ℝ) ^ 2)
        ((1 + ((d : ℝ) ^ 2 - 1) * p ^ 2) / (d : ℝ) ^ 2)
        ((1 + ((d : ℝ) ^ 2 - 1) * p ^ 2) / (d : ℝ) ^ 3)
        (1 / (d : ℝ) ^ 2)
        ((1 + ((d : ℝ) ^ 2 - 1) * p ^ 2) / (d : ℝ) ^ 3)
        (p ^ 3 + 3 * p ^ 2 * q + 3 * p * q ^ 2 + q ^ 3 * (d : ℝ) ^ 2 +
          (((p / (d : ℝ)) ^ 3 + 3 * (p / (d : ℝ)) * q ^ 2) * (d : ℝ) +
            (3 * (p / (d : ℝ)) ^ 2 * q + q ^ 3) * (d : ℝ) ^ 2)) := by
    funext i
    fin_cases i
    · simp only [invVec, fin9Vec_mk0, htrA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
        Matrix.trace_smul, h1d_tr, smul_eq_mul]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    · simp only [invVec, fin9Vec_mk1, htrA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
        Matrix.trace_smul, h1d_tr, smul_eq_mul]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      field_simp
    · simp only [invVec, fin9Vec_mk2, htrB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
        Matrix.trace_smul, h1d_tr, smul_eq_mul]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    · simp only [invVec, fin9Vec_mk3, htrB, htrA, Matrix.smul_kronecker, Matrix.kronecker_smul,
        smul_smul, Matrix.one_kronecker_one, Matrix.smul_mul, one_mul, Matrix.trace_smul, hTr1,
        smul_eq_mul, mul_one]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    · simp only [invVec, fin9Vec_mk4, hx5]
    · simp only [invVec, fin9Vec_mk5, htrA, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
      have htr : (trA (isotropicState d p * isotropicState d p)).trace =
          (isotropicState d p * isotropicState d p).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, trA_apply, Fintype.sum_prod_type]
        exact Finset.sum_comm
      rw [htr, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hx5]
      field_simp
    · simp only [invVec, fin9Vec_mk6, htrB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
        Matrix.trace_smul, h1d_tr, smul_eq_mul]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      field_simp
    · simp only [invVec, fin9Vec_mk7, htrB, Matrix.smul_mul, one_mul, Matrix.trace_smul, trace_trB,
        smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hx5]
      field_simp
    · simp only [invVec, fin9Vec_mk8, hx9, hx10]
  rw [symMomentMatrixA_eq_invMatrix hTr1, symMomentMatrixB_reindexed_eq_invMatrix hTr1, hinv,
    Fintype.card_fin]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symMatrixAOfInv, isotropicSchur, Matrix.vecMulVec_apply, q] <;>
      field_simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symMatrixAOfInv, symMatrixBOfInv]

/-- **Exact isotropic detection threshold theorem (Eq. (5.5), App. B Eqs. (B13)–(B15))**:
For every `d ≥ 2` and every `p ∈ [0, 1]`:
1. `(symMomentMatrixA (isotropicState d p)).PosSemidef ↔ p ≤ isotropicThreshold3rd d`;
2. `certificateE (isotropicState d p) < 0 ↔ isotropicThreshold3rd d < p`;
3. For every `d ≥ 3`, `isotropicThresholdPPT d < isotropicThreshold3rd d < isotropicThresholdPurity d`;
4. At `d = 3`, `0.4605 < isotropicThreshold3rd 3 < 0.4606` (strictly beating Ref. [43]'s `10^{-1/3}`);
5. Asymptotic scaling: `d · isotropicThreshold3rd d → 2` as `d → ∞`. -/
theorem isotropic_exact_threshold_and_comparisons :
    (∀ {d : ℕ}, 2 ≤ d → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ((symMomentMatrixA (isotropicState d p)).PosSemidef ↔ p ≤ isotropicThreshold3rd d) ∧
      (certificateE (isotropicState d p) < 0 ↔ isotropicThreshold3rd d < p)) ∧
    (∀ d : ℝ, 3 ≤ d →
      isotropicThresholdPPT d < isotropicThreshold3rd d ∧
      isotropicThreshold3rd d < isotropicThresholdPurity d) ∧
    ((0.4605 : ℝ) < isotropicThreshold3rd 3 ∧ isotropicThreshold3rd 3 < (0.4606 : ℝ) ∧
      isotropicThreshold3rd 3 ^ 3 < 1 / 10) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * isotropicThreshold3rd d) atTop (nhds 2) := by
  have hiff : ∀ {d : ℕ}, 2 ≤ d → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ((symMomentMatrixA (isotropicState d p)).PosSemidef ↔ p ≤ isotropicThreshold3rd d) ∧
      (certificateE (isotropicState d p) < 0 ↔ isotropicThreshold3rd d < p) := by
    intro d hd p hp0 _hp1
    set fd : ℝ := (d : ℝ)
    have hd2 : (2 : ℝ) ≤ fd := by dsimp only [fd]; exact_mod_cast hd
    have hschur := isotropicState_moment_matrix_schur (by omega : 0 < d) p
    set u : Fin 4 → ℝ := fin4Vec fd 1 1 ((1 - (fd + 1) * p ^ 2) / fd)
    -- First: `M.PosSemidef ↔ 0 ≤ isotropicSchur fd p`
    have hpsd_iff_S : (symMomentMatrixA (isotropicState d p)).PosSemidef ↔
        0 ≤ isotropicSchur fd p := by
      constructor
      · intro hpsd
        let v : Fin 4 → ℝ := fin4Vec 0 0 (-((1 - (fd + 1) * p ^ 2) / fd)) 1
        have hq : 0 ≤ v ⬝ᵥ (symMomentMatrixA (isotropicState d p) *ᵥ v) := by
          simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
        rw [hschur.1] at hq
        have hval : v ⬝ᵥ ((((fd - 1) / fd ^ 2) • Matrix.vecMulVec u u +
            isotropicSchur fd p • Matrix.vecMulVec (fin4Vec 0 0 0 1) (fin4Vec 0 0 0 1)) *ᵥ v) =
            isotropicSchur fd p := by
          simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, u, v, Fin.sum_univ_four]
          ring
        linarith
      · intro hS
        rw [hschur.1]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
        · rw [Matrix.IsHermitian]; ext i j
          simp [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, mul_comm]
        · intro v
          have hval : v ⬝ᵥ ((((fd - 1) / fd ^ 2) • Matrix.vecMulVec u u +
              isotropicSchur fd p • Matrix.vecMulVec (fin4Vec 0 0 0 1) (fin4Vec 0 0 0 1)) *ᵥ v) =
              ((fd - 1) / fd ^ 2) * (u ⬝ᵥ v) ^ 2 + isotropicSchur fd p * (v 3) ^ 2 := by
            simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, u, Fin.sum_univ_four]
            ring
          rw [star_trivial]
          change 0 ≤ v ⬝ᵥ ((((fd - 1) / fd ^ 2) • Matrix.vecMulVec u u +
              isotropicSchur fd p • Matrix.vecMulVec (fin4Vec 0 0 0 1) (fin4Vec 0 0 0 1)) *ᵥ v)
          rw [hval]
          have h1 : 0 ≤ (fd - 1) / fd ^ 2 := by
            have : 0 ≤ fd - 1 := by linarith
            positivity
          exact add_nonneg (mul_nonneg h1 (sq_nonneg _)) (mul_nonneg hS (sq_nonneg _))
    -- Second: for `p ≥ 0`, `0 ≤ isotropicSchur fd p ↔ p ≤ isotropicThreshold3rd fd`
    have hS_iff_p : 0 ≤ isotropicSchur fd p ↔ p ≤ isotropicThreshold3rd fd := by
      have hroot_pos : 0 < isotropicThreshold3rd fd := by
        unfold isotropicThreshold3rd
        have hrt : fd ^ 2 - 4 < fd * Real.sqrt (fd ^ 2 + 8) := by
          have hsq : (fd ^ 2 - 4) ^ 2 < (fd * Real.sqrt (fd ^ 2 + 8)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            nlinarith
          nlinarith [mul_nonneg (by linarith : 0 ≤ fd) (Real.sqrt_nonneg (fd ^ 2 + 8))]
        exact div_pos (by linarith) (by positivity)
      set r_neg : ℝ := (4 - fd ^ 2 - fd * Real.sqrt (fd ^ 2 + 8)) / (4 * (fd + 1))
      have hr_neg : r_neg < 0 := by
        dsimp [r_neg]
        apply div_neg_of_neg_of_pos _ (by positivity)
        have hrt : 0 < fd * Real.sqrt (fd ^ 2 + 8) := by
          have : 0 < fd := by linarith
          positivity
        nlinarith [sq_nonneg (fd - 2)]
      have hfac : 2 * (fd + 1) * p ^ 2 + (fd ^ 2 - 4) * p - 2 * (fd - 1) =
          2 * (fd + 1) * (p - isotropicThreshold3rd fd) * (p - r_neg) := by
        unfold isotropicThreshold3rd; dsimp [r_neg]
        have hdp1 : fd + 1 ≠ 0 := by linarith
        have hsq : Real.sqrt (fd ^ 2 + 8) ^ 2 = fd ^ 2 + 8 := Real.sq_sqrt (by positivity)
        field_simp
        nlinarith [hsq]
      unfold isotropicSchur
      rw [hfac]
      have hc_pos : 0 < (fd - 1) * (fd + 1) / (2 * fd ^ 4) := by
        have : 0 < fd - 1 := by linarith
        positivity
      have hpr_pos : 0 < p - r_neg := by linarith
      have hdp1 : 0 < 2 * (fd + 1) := by linarith
      by_cases hp_zero : p = 0
      · subst hp_zero
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, neg_zero, zero_mul,
          le_refl, true_iff]
        exact hroot_pos.le
      · have hp2_pos : 0 < p ^ 2 := sq_pos_of_ne_zero hp_zero
        have hpref_pos : 0 < (fd - 1) * (fd + 1) * p ^ 2 / (2 * fd ^ 4) * (2 * (fd + 1) * (p - r_neg)) := by
          have : 0 < (fd - 1) * (fd + 1) * p ^ 2 / (2 * fd ^ 4) := by
            have : 0 < fd - 1 := by linarith
            positivity
          positivity
        have heq : -((fd - 1) * (fd + 1) * p ^ 2 / (2 * fd ^ 4)) *
            (2 * (fd + 1) * (p - isotropicThreshold3rd fd) * (p - r_neg)) =
            -((fd - 1) * (fd + 1) * p ^ 2 / (2 * fd ^ 4) * (2 * (fd + 1) * (p - r_neg))) *
              (p - isotropicThreshold3rd fd) := by ring
        rw [heq]
        constructor
        · intro h
          by_contra hlt
          push Not at hlt
          have : 0 < ((fd - 1) * (fd + 1) * p ^ 2 / (2 * fd ^ 4) * (2 * (fd + 1) * (p - r_neg))) *
              (p - isotropicThreshold3rd fd) := mul_pos hpref_pos (sub_pos.mpr hlt)
          linarith
        · intro hle
          have : p - isotropicThreshold3rd fd ≤ 0 := sub_nonpos.mpr hle
          nlinarith
    have hpsd_iff := hpsd_iff_S.trans hS_iff_p
    have hcert_iff : certificateE (isotropicState d p) < 0 ↔ isotropicThreshold3rd fd < p := by
      have heigB : minEig4 (symMomentMatrixB_isHermitian (isotropicState d p)) =
          minEig4 (symMomentMatrixA_isHermitian (isotropicState d p)) := by
        rw [← minEig4_submatrix_equiv swap12 (symMomentMatrixB_isHermitian (isotropicState d p))]
        congr 1
        exact hschur.2
      unfold certificateE
      rw [heigB, min_self, ← not_le, minEig4_nonneg_iff_posSemidef, hpsd_iff, not_le]
    exact ⟨hpsd_iff, hcert_iff⟩
  refine ⟨hiff, ?_, ?_, ?_⟩
  · -- `p_PPT < p_3rd < p_purity` for all `d ≥ 3`
    intro d hd
    have hdp1 : 0 < d + 1 := by linarith
    constructor
    · unfold isotropicThresholdPPT isotropicThreshold3rd
      rw [div_lt_div_iff₀ hdp1 (by positivity : 0 < 4 * (d + 1))]
      have hsq : (d ^ 2) ^ 2 < (d * Real.sqrt (d ^ 2 + 8)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      have hrt : d ^ 2 < d * Real.sqrt (d ^ 2 + 8) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ d) (Real.sqrt_nonneg (d ^ 2 + 8))]
      nlinarith
    · unfold isotropicThreshold3rd isotropicThresholdPurity
      have hsq_p : 0 < Real.sqrt (d + 1) := Real.sqrt_pos.mpr hdp1
      rw [div_lt_div_iff₀ (by positivity : 0 < 4 * (d + 1)) hsq_p]
      -- Need `(4 - d² + d √(d² + 8)) * √(d + 1) < 4 (d + 1)`, i.e., `d √(d² + 8) < d² - 4 + 4 √(d + 1)`
      have hgoal : d * Real.sqrt (d ^ 2 + 8) < d ^ 2 - 4 + 4 * Real.sqrt (d + 1) := by
        have hLHS_nn : 0 ≤ d * Real.sqrt (d ^ 2 + 8) := by positivity
        have hRHS_nn : 0 ≤ d ^ 2 - 4 + 4 * Real.sqrt (d + 1) := by
          have : 0 ≤ Real.sqrt (d + 1) := Real.sqrt_nonneg _
          nlinarith
        have hsq : (d * Real.sqrt (d ^ 2 + 8)) ^ 2 < (d ^ 2 - 4 + 4 * Real.sqrt (d + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : (d ^ 2 - 4 + 4 * Real.sqrt (d + 1)) ^ 2 =
              (d ^ 2 - 4) ^ 2 + 16 * (d + 1) + 8 * (d ^ 2 - 4) * Real.sqrt (d + 1) := by
            have := Real.sq_sqrt hdp1.le
            nlinarith
          rw [h1]
          -- Need `d⁴ + 8 d² < d⁴ - 8 d² + 16 + 16 d + 16 + 8 (d² - 4) √(d + 1)`,
          -- i.e. `16 d² - 16 d - 32 < 8 (d² - 4) √(d + 1)`,
          -- i.e. `2 (d - 2)(d + 1) < (d - 2)(d + 2) √(d + 1)`!
          -- For `d ≥ 3`, `d - 2 > 0`, so divide by `(d - 2)`: `2 (d + 1) < (d + 2) √(d + 1)`
          -- iff `2 √(d + 1) < d + 2` iff `4 (d + 1) < (d + 2)² = d² + 4 d + 4` iff `0 < d²`!
          have h2sqrt : 2 * Real.sqrt (d + 1) < d + 2 := by
            have : (2 * Real.sqrt (d + 1)) ^ 2 < (d + 2) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hdp1.le]; nlinarith
            nlinarith [Real.sqrt_nonneg (d + 1)]
          have hstep : 2 * (d + 1) < (d + 2) * Real.sqrt (d + 1) := by
            have h := mul_lt_mul_of_pos_right h2sqrt hsq_p
            have hsq' : Real.sqrt (d + 1) * Real.sqrt (d + 1) = d + 1 := Real.mul_self_sqrt hdp1.le
            nlinarith
          nlinarith [show 0 < d - 2 by linarith]
        nlinarith
      have hmul := mul_lt_mul_of_pos_right (show 4 - d ^ 2 + d * Real.sqrt (d ^ 2 + 8) <
        4 * Real.sqrt (d + 1) by linarith) hsq_p
      have hsq' : Real.sqrt (d + 1) * Real.sqrt (d + 1) = d + 1 := Real.mul_self_sqrt hdp1.le
      nlinarith
  · -- `d = 3` numeric verification beating `10^{-1/3}`
    have h3 : isotropicThreshold3rd 3 = (3 * Real.sqrt 17 - 5) / 16 := by
      unfold isotropicThreshold3rd; norm_num; ring
    have hlo : (4.1230 : ℝ) < Real.sqrt 17 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : Real.sqrt 17 < (4.1232 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hgt : (0.4605 : ℝ) < isotropicThreshold3rd 3 := by rw [h3]; linarith
    have hlt : isotropicThreshold3rd 3 < (0.4606 : ℝ) := by rw [h3]; linarith
    have hsq3 : isotropicThreshold3rd 3 ^ 2 < (0.4606 : ℝ) ^ 2 := by nlinarith
    have hcube : isotropicThreshold3rd 3 ^ 3 < 1 / 10 := by nlinarith
    exact ⟨hgt, hlt, hcube⟩
  · -- Asymptotic limit `d * p_3rd(d) → 2` as `d → ∞`
    -- Rationalize: `p_3rd(d) = 2 (d - 1) / (d² - 4 + d √(d² + 8))`!
    -- So `d * p_3rd(d) - 2 = ... = O(1 / d)`!
    have hdiff : Tendsto (fun d : ℕ => (d : ℝ) * isotropicThreshold3rd d - 2) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_
        (show Tendsto (fun d : ℕ => (4 : ℝ) / (d : ℝ)) atTop (nhds 0) from
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hd : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      set d : ℝ := (n : ℝ)
      have hsq : Real.sqrt (d ^ 2 + 8) ^ 2 = d ^ 2 + 8 := Real.sq_sqrt (by positivity)
      have hrt_lo : d < Real.sqrt (d ^ 2 + 8) := by
        rw [Real.lt_sqrt (by linarith)]; nlinarith
      have hrt_hi : Real.sqrt (d ^ 2 + 8) < d + 4 / d := by
        rw [Real.sqrt_lt' (by positivity)]
        have : 0 < (4 / d) ^ 2 := by positivity
        have hexp : (d + 4 / d) ^ 2 = d ^ 2 + 8 + (4 / d) ^ 2 := by field_simp; ring
        linarith
      have h1 : 2 - 4 / d ≤ d * isotropicThreshold3rd d := by
        unfold isotropicThreshold3rd
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 4 * (d + 1))]
        have : (2 - 4 / d) * (4 * (d + 1)) = 8 * d - 8 - 16 / d := by field_simp; ring
        rw [this]
        have h16 : 0 < 16 / d := by positivity
        nlinarith [hrt_lo]
      have h2 : d * isotropicThreshold3rd d ≤ 2 + 4 / d := by
        unfold isotropicThreshold3rd
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * (d + 1))]
        have : (2 + 4 / d) * (4 * (d + 1)) = 8 * d + 24 + 16 / d := by field_simp; ring
        rw [this]
        have hd_mul : d * Real.sqrt (d ^ 2 + 8) < d ^ 2 + 4 := by
          have := mul_lt_mul_of_pos_left hrt_hi (by linarith : 0 < d)
          have hmul : d * (d + 4 / d) = d ^ 2 + 4 := by field_simp
          linarith
        have h16 : 0 < 16 / d := by positivity
        nlinarith
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    simpa using hdiff.add_const 2

end IsotropicBenchmark

/-! ## Section 4: Biased Two-Qubit Family `ρ_{x, p}`, Affine Advantage, and Asymmetry (`c003`, `c009`) -/

section BiasedTwoQubitBenchmark

/-- Pure biased Bell-like amplitude vector `|ψ_x⟩ = √x |01⟩ + √(1 - x) |10⟩` (Eq. (5.6)). -/
def biasedPsiVec (x : ℝ) (i : Fin 2 × Fin 2) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 1 => (Real.sqrt x : ℂ)
  | 1, 0 => (Real.sqrt (1 - x) : ℂ)
  | _, _ => 0

@[simp] private theorem biasedPsiVec_00 (x : ℝ) : biasedPsiVec x (0, 0) = 0 := rfl
@[simp] private theorem biasedPsiVec_01 (x : ℝ) : biasedPsiVec x (0, 1) = (Real.sqrt x : ℂ) := rfl
@[simp] private theorem biasedPsiVec_10 (x : ℝ) : biasedPsiVec x (1, 0) = (Real.sqrt (1 - x) : ℂ) := rfl
@[simp] private theorem biasedPsiVec_11 (x : ℝ) : biasedPsiVec x (1, 1) = 0 := rfl

/-- Product basis vector `|00⟩` on `Fin 2 × Fin 2`. -/
def ket00Vec (i : Fin 2 × Fin 2) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 0 => 1
  | _, _ => 0

@[simp] private theorem ket00Vec_00 : ket00Vec (0, 0) = 1 := rfl
@[simp] private theorem ket00Vec_01 : ket00Vec (0, 1) = 0 := rfl
@[simp] private theorem ket00Vec_10 : ket00Vec (1, 0) = 0 := rfl
@[simp] private theorem ket00Vec_11 : ket00Vec (1, 1) = 0 := rfl

private def fin3To4 (a b c : Fin 4) (i : Fin 3) : Fin 4 :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

@[simp] private theorem fin3To4_0 (a b c : Fin 4) : fin3To4 a b c 0 = a := rfl
@[simp] private theorem fin3To4_1 (a b c : Fin 4) : fin3To4 a b c 1 = b := rfl
@[simp] private theorem fin3To4_2 (a b c : Fin 4) : fin3To4 a b c 2 = c := rfl

/-- Biased two-qubit state `ρ_{x, p} = (1 - p) |00⟩⟨00| + p |ψ_x⟩⟨ψ_x|` of Sec. V.A Eq. (5.6). -/
def biasedTwoQubitState (x p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • pureState ket00Vec + (p : ℂ) • pureState (biasedPsiVec x)

/-- Exact closed-form invariant vector of `biasedTwoQubitState x p` for `x ∈ [0, 1]`. -/
def biasedInvVec (x p : ℝ) : Fin 9 → ℝ :=
  let a0 := 1 - p * (1 - x)
  let a1 := p * (1 - x)
  let b0 := 1 - p * x
  let b1 := p * x
  let x1 := b0 ^ 2 + b1 ^ 2
  let x2 := b0 ^ 3 + b1 ^ 3
  let x3 := a0 ^ 2 + a1 ^ 2
  let x4 := a0 * b0 * (1 - p) + a0 * b1 * (p * x) + a1 * b0 * (p * (1 - x))
  let x5 := (1 - p) ^ 2 + p ^ 2
  let x6 := b0 * ((1 - p) ^ 2 + p ^ 2 * (1 - x)) + b1 * (p ^ 2 * x)
  let x7 := a0 ^ 3 + a1 ^ 3
  let x8 := a0 * ((1 - p) ^ 2 + p ^ 2 * x) + a1 * (p ^ 2 * (1 - x))
  let xS := ((1 - p) ^ 3 + p ^ 3) +
    ((1 - p) ^ 3 + 3 * (1 - p) * p ^ 2 * x * (1 - x) + (p * x) ^ 3 + (p * (1 - x)) ^ 3)
  fin9Vec x1 x2 x3 x4 x5 x6 x7 x8 xS

/-- `biasedTwoQubitState x p` has trace `1` and exact invariants `biasedInvVec x p` for `x ∈ [0, 1]`. -/
theorem biasedTwoQubitState_trace_and_inv {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (biasedTwoQubitState x p).trace = 1 ∧
    invVec (biasedTwoQubitState x p) = biasedInvVec x p := by
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hsq1x : Real.sqrt (1 - x) * Real.sqrt (1 - x) = 1 - x :=
    Real.mul_self_sqrt (sub_nonneg.mpr hx1)
  have hsqxC : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_mul, hsqx]
  have hsq1xC : (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (1 - x) : ℂ) = ((1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hsq1x]
  have hket_norm : star ket00Vec ⬝ᵥ ket00Vec = 1 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hpsi_norm : star (biasedPsiVec x) ⬝ᵥ biasedPsiVec x = 1 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hsqxC, hsq1xC]
  have hket_psi : star ket00Vec ⬝ᵥ biasedPsiVec x = 0 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hpsi_ket : star (biasedPsiVec x) ⬝ᵥ ket00Vec = 0 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hkk : pureState ket00Vec * pureState ket00Vec = pureState ket00Vec :=
    pureState_mul_self hket_norm
  have hψψ : pureState (biasedPsiVec x) * pureState (biasedPsiVec x) =
      pureState (biasedPsiVec x) := pureState_mul_self hpsi_norm
  have hkψ : pureState ket00Vec * pureState (biasedPsiVec x) = 0 := by
    unfold pureState; rw [Matrix.vecMulVec_mul_vecMulVec, hket_psi, zero_smul]
    ext a b; simp [Matrix.vecMulVec_apply]
  have hψk : pureState (biasedPsiVec x) * pureState ket00Vec = 0 := by
    unfold pureState; rw [Matrix.vecMulVec_mul_vecMulVec, hpsi_ket, zero_smul]
    ext a b; simp [Matrix.vecMulVec_apply]
  have htr : (biasedTwoQubitState x p).trace = 1 := by
    simp only [biasedTwoQubitState, Matrix.trace_add, Matrix.trace_smul, trace_pureState,
      hket_norm, hpsi_norm, smul_eq_mul, mul_one]
    push_cast; ring
  refine ⟨htr, ?_⟩
  have hρ2 : biasedTwoQubitState x p * biasedTwoQubitState x p =
      (((1 - p) ^ 2 : ℝ) : ℂ) • pureState ket00Vec + ((p ^ 2 : ℝ) : ℂ) • pureState (biasedPsiVec x) := by
    unfold biasedTwoQubitState
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hkk, hψψ, hkψ, hψk,
      smul_zero, add_zero, zero_add]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hρ3 : biasedTwoQubitState x p * biasedTwoQubitState x p * biasedTwoQubitState x p =
      (((1 - p) ^ 3 : ℝ) : ℂ) • pureState ket00Vec + ((p ^ 3 : ℝ) : ℂ) • pureState (biasedPsiVec x) := by
    rw [hρ2]
    unfold biasedTwoQubitState
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hkk, hψψ, hkψ, hψk,
      smul_zero, add_zero, zero_add]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have htrA_of : ∀ (c0 c1 : ℝ),
      trA (((c0 : ℝ) : ℂ) • pureState ket00Vec + ((c1 : ℝ) : ℂ) • pureState (biasedPsiVec x)) =
      Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then ((c0 + c1 * (1 - x) : ℝ) : ℂ) else ((c1 * x : ℝ) : ℂ)) := by
    intro c0 c1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trA_apply, Fin.sum_univ_two, pureState, Matrix.vecMulVec_apply, hsqxC, hsq1xC]
  have htrB_of : ∀ (c0 c1 : ℝ),
      trB (((c0 : ℝ) : ℂ) • pureState ket00Vec + ((c1 : ℝ) : ℂ) • pureState (biasedPsiVec x)) =
      Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then ((c0 + c1 * x : ℝ) : ℂ) else ((c1 * (1 - x) : ℝ) : ℂ)) := by
    intro c0 c1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trB_apply, Fin.sum_univ_two, pureState, Matrix.vecMulVec_apply, hsqxC, hsq1xC]
  have htrA : trA (biasedTwoQubitState x p) =
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((1 - p * x : ℝ) : ℂ) else ((p * x : ℝ) : ℂ)) := by
    unfold biasedTwoQubitState
    rw [htrA_of (1 - p) p]
    congr 1; funext i; fin_cases i <;> simp; ring
  have htrB : trB (biasedTwoQubitState x p) =
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((1 - p * (1 - x) : ℝ) : ℂ) else ((p * (1 - x) : ℝ) : ℂ)) := by
    unfold biasedTwoQubitState
    rw [htrB_of (1 - p) p]
    congr 1; funext i; fin_cases i <;> simp; ring
  have htrA2 : trA (biasedTwoQubitState x p * biasedTwoQubitState x p) =
      Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then (((1 - p) ^ 2 + p ^ 2 * (1 - x) : ℝ) : ℂ) else ((p ^ 2 * x : ℝ) : ℂ)) := by
    rw [hρ2, htrA_of ((1 - p) ^ 2) (p ^ 2)]
  have htrB2 : trB (biasedTwoQubitState x p * biasedTwoQubitState x p) =
      Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then (((1 - p) ^ 2 + p ^ 2 * x : ℝ) : ℂ) else ((p ^ 2 * (1 - x) : ℝ) : ℂ)) := by
    rw [hρ2, htrB_of ((1 - p) ^ 2) (p ^ 2)]
  have hρ3_tr : ((biasedTwoQubitState x p * biasedTwoQubitState x p *
      biasedTwoQubitState x p).trace).re = (1 - p) ^ 3 + p ^ 3 := by
    rw [hρ3]
    simp only [Matrix.trace_add, Matrix.trace_smul, trace_pureState, hket_norm, hpsi_norm,
      smul_eq_mul, mul_one, ← Complex.ofReal_add, Complex.ofReal_re]
  have hPT3_tr : ((partialTransposeRef (biasedTwoQubitState x p) *
      partialTransposeRef (biasedTwoQubitState x p) *
      partialTransposeRef (biasedTwoQubitState x p)).trace).re =
      (1 - p) ^ 3 + 3 * (1 - p) * p ^ 2 * x * (1 - x) + (p * x) ^ 3 + (p * (1 - x)) ^ 3 := by
    set M := partialTransposeRef (biasedTwoQubitState x p)
    set c : ℂ := (p : ℂ) * (Real.sqrt x : ℂ) * (Real.sqrt (1 - x) : ℂ)
    have hc2 : c * c = ((p ^ 2 * x * (1 - x) : ℝ) : ℂ) := by
      dsimp [c]
      calc ((p : ℂ) * (Real.sqrt x : ℂ) * (Real.sqrt (1 - x) : ℂ)) *
              ((p : ℂ) * (Real.sqrt x : ℂ) * (Real.sqrt (1 - x) : ℂ))
          = ((p : ℂ) * (p : ℂ)) * ((Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) *
              ((Real.sqrt (1 - x) : ℂ) * (Real.sqrt (1 - x) : ℂ)) := by ring
        _ = ((p : ℂ) * (p : ℂ)) * (x : ℂ) * ((1 - x : ℝ) : ℂ) := by rw [hsqxC, hsq1xC]
        _ = ((p ^ 2 * x * (1 - x) : ℝ) : ℂ) := by push_cast; ring
    have hM_entries :
        M (0, 0) (0, 0) = ((1 - p : ℝ) : ℂ) ∧
        M (0, 0) (1, 1) = c ∧
        M (1, 1) (0, 0) = c ∧
        M (0, 1) (0, 1) = ((p * x : ℝ) : ℂ) ∧
        M (1, 0) (1, 0) = ((p * (1 - x) : ℝ) : ℂ) ∧
        M (1, 1) (1, 1) = 0 ∧
        M (0, 0) (0, 1) = 0 ∧ M (0, 0) (1, 0) = 0 ∧
        M (0, 1) (0, 0) = 0 ∧ M (0, 1) (1, 0) = 0 ∧ M (0, 1) (1, 1) = 0 ∧
        M (1, 0) (0, 0) = 0 ∧ M (1, 0) (0, 1) = 0 ∧ M (1, 0) (1, 1) = 0 ∧
        M (1, 1) (0, 1) = 0 ∧ M (1, 1) (1, 0) = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp [M, c, biasedTwoQubitState, pureState, Matrix.vecMulVec_apply, hsqxC, hsq1xC]; try ring)
    rcases hM_entries with ⟨h0000, h0011, h1100, h0101, h1010, h1111,
      h0001, h0010, h0100, h0110, h0111, h1000, h1001, h1011, h1101, h1110⟩
    have htrC : (M * M * M).trace =
        (((1 - p) ^ 3 + 3 * (1 - p) * p ^ 2 * x * (1 - x) +
          (p * x) ^ 3 + (p * (1 - x)) ^ 3 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, h0000, h0011, h1100, h0101, h1010, h1111,
        h0001, h0010, h0100, h0110, h0111, h1000, h1001, h1011, h1101, h1110,
        mul_zero, zero_mul, add_zero, zero_add]
      have hre : (((1 - p : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) + c * c) * ((1 - p : ℝ) : ℂ) +
          ((1 - p : ℝ) : ℂ) * c * c +
          ((p * x : ℝ) : ℂ) * ((p * x : ℝ) : ℂ) * ((p * x : ℝ) : ℂ) +
          (((p * (1 - x) : ℝ) : ℂ) * ((p * (1 - x) : ℝ) : ℂ) * ((p * (1 - x) : ℝ) : ℂ) +
          c * ((1 - p : ℝ) : ℂ) * c) =
          (((1 - p) ^ 3 + 3 * (1 - p) * p ^ 2 * x * (1 - x) +
            (p * x) ^ 3 + (p * (1 - x)) ^ 3 : ℝ) : ℂ) := by
        have h1 : ((1 - p : ℝ) : ℂ) * c * c = ((1 - p : ℝ) : ℂ) * (c * c) := by ring
        have h2 : c * ((1 - p : ℝ) : ℂ) * c = ((1 - p : ℝ) : ℂ) * (c * c) := by ring
        rw [h1, h2, hc2]
        push_cast; ring
      exact hre
    rw [htrC, Complex.ofReal_re]
  funext i
  fin_cases i
  · -- x1 = Tr(ρ_B²)
    simp only [invVec, biasedInvVec, fin9Vec_mk0, htrA, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, ite_true, ite_false, Fin.reduceEq]
    norm_cast; ring
  · -- x2 = Tr(ρ_B³)
    simp only [invVec, biasedInvVec, fin9Vec_mk1, htrA, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, ite_true, ite_false, Fin.reduceEq]
    norm_cast; ring
  · -- x3 = Tr(ρ_A²)
    simp only [invVec, biasedInvVec, fin9Vec_mk2, htrB, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, ite_true, ite_false, Fin.reduceEq]
    norm_cast; ring
  · -- x4 = Tr((ρ_A ⊗ ρ_B) ρ)
    simp only [invVec, biasedInvVec, fin9Vec_mk3, htrB, htrA]
    have hx4_C : ((Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((1 - p * (1 - x) : ℝ) : ℂ) else ((p * (1 - x) : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((1 - p * x : ℝ) : ℂ) else ((p * x : ℝ) : ℂ))) *
        biasedTwoQubitState x p).trace =
        (((1 - p * (1 - x)) * (1 - p * x) * (1 - p) +
          (1 - p * (1 - x)) * (p * x) * (p * x) +
          (p * (1 - x)) * (1 - p * x) * (p * (1 - x)) : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, biasedTwoQubitState, pureState,
        Matrix.vecMulVec_apply, hsqxC, hsq1xC]
    rw [hx4_C, Complex.ofReal_re]
  · -- x5 = Tr(ρ²)
    simp only [invVec, biasedInvVec, fin9Vec_mk4, hρ2, Matrix.trace_add, Matrix.trace_smul,
      trace_pureState, hket_norm, hpsi_norm, smul_eq_mul, mul_one, ← Complex.ofReal_add,
      Complex.ofReal_re]
  · -- x6 = Tr(ρ_B Tr_A(ρ²))
    simp only [invVec, biasedInvVec, fin9Vec_mk5, htrA, htrA2, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, ite_true, ite_false, Fin.reduceEq]
    norm_cast
  · -- x7 = Tr(ρ_A³)
    simp only [invVec, biasedInvVec, fin9Vec_mk6, htrB, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, ite_true, ite_false, Fin.reduceEq]
    norm_cast; ring
  · -- x8 = Tr(ρ_A Tr_B(ρ²))
    simp only [invVec, biasedInvVec, fin9Vec_mk7, htrB, htrB2, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, ite_true, ite_false, Fin.reduceEq]
    norm_cast
  · -- xS = Tr(ρ³) + Tr((ρ^{T_A})³)
    simp only [invVec, biasedInvVec, fin9Vec_mk8, hρ3_tr, hPT3_tr]

/-- **Exact determinant formula for `M̄_A(ρ_{x, p})` (Sec. V.A Eq. (5.6))**:
`det M̄_A(ρ_{x, p}) = (3/2) p⁴ (1 - p)(1 - 2 p) x² (1 - x)² (1 - 2 p x)² (1 - 2 p (1 - x))²`. -/
theorem biasedTwoQubit_det_exact {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (symMomentMatrixA (biasedTwoQubitState x p)).det =
      (3 / 2 : ℝ) * p ^ 4 * (1 - p) * (1 - 2 * p) * x ^ 2 * (1 - x) ^ 2 *
        (1 - 2 * p * x) ^ 2 * (1 - 2 * p * (1 - x)) ^ 2 := by
  have ⟨hTr, hinv⟩ := biasedTwoQubitState_trace_and_inv (p := p) hx0 hx1
  rw [symMomentMatrixA_eq_invMatrix hTr, hinv, Fintype.card_fin, det_fin_four]
  simp [symMatrixAOfInv, biasedInvVec]
  ring

/-- **Full-range entanglement certification on `ρ_{x, p}` (Sec. V.A Eq. (5.6))**:
For EVERY `x ∈ (0, 1)` and EVERY `p ∈ (1/2, 1]` (including the degenerate curves `2 p x = 1`,
`2 p (1 - x) = 1`, and `p = 1`), `¬ (symMomentMatrixA (biasedTwoQubitState x p)).PosSemidef`,
hence `certificateE (biasedTwoQubitState x p) < 0` and `¬ IsSeparable (biasedTwoQubitState x p)`. -/
theorem biasedTwoQubit_certified_entangled {x p : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hp0 : (1 / 2 : ℝ) < p) (hp1 : p ≤ 1) :
    ¬ (symMomentMatrixA (biasedTwoQubitState x p)).PosSemidef ∧
    certificateE (biasedTwoQubitState x p) < 0 ∧
    ¬ IsSeparable (biasedTwoQubitState x p) := by
  have ⟨hTr, hinv⟩ := biasedTwoQubitState_trace_and_inv (p := p) hx0.le hx1.le
  have hnot_psd : ¬ (symMomentMatrixA (biasedTwoQubitState x p)).PosSemidef := by
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      intro hpsd
      have h33 : symMomentMatrixA (biasedTwoQubitState x 1) 3 3 = -(x * (1 - x) / 2) := by
        rw [symMomentMatrixA_eq_invMatrix hTr, hinv, Fintype.card_fin]
        simp [symMatrixAOfInv, biasedInvVec]
        ring
      have hq := hpsd.dotProduct_mulVec_nonneg (fin4Vec 0 0 0 1)
      have hval : fin4Vec 0 0 0 1 ⬝ᵥ (symMomentMatrixA (biasedTwoQubitState x 1) *ᵥ fin4Vec 0 0 0 1) =
          symMomentMatrixA (biasedTwoQubitState x 1) 3 3 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      rw [star_trivial, hval, h33] at hq
      have hpos : 0 < x * (1 - x) / 2 := by nlinarith
      linarith
    · have hp_lt1 : p < 1 := lt_of_le_of_ne hp1 hp_eq1
      by_cases hdeg1 : 1 - 2 * p * (1 - x) = 0
      · -- Drop row/col 1 (`indices {0, 2, 3}`): exact determinant is `-(1/8)(1-p)²(2p-1)³(2p+1) < 0`
        intro hpsd
        let idx : Fin 3 → Fin 4 := fin3To4 0 2 3
        let S := (symMomentMatrixA (biasedTwoQubitState x p)).submatrix idx idx
        have hS_psd : S.PosSemidef := hpsd.submatrix idx
        have hS_herm : S.IsHermitian := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_psd).1
        have hS_det : S.det = -(1 / 8 : ℝ) * (1 - p) ^ 2 * (2 * p - 1) ^ 3 * (2 * p + 1) := by
          have hx_eq : x = 1 - 1 / (2 * p) := by
            have hp_ne : p ≠ 0 := by linarith
            field_simp; linarith
          dsimp only [S, idx]
          rw [symMomentMatrixA_eq_invMatrix hTr, hinv, Fintype.card_fin, Matrix.det_fin_three]
          simp [symMatrixAOfInv, biasedInvVec]
          rw [hx_eq]
          have hp_ne : p ≠ 0 := by linarith
          field_simp; ring
        have hneg : S.det < 0 := by
          rw [hS_det]
          have h1 : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
          have h2 : 0 < (2 * p - 1) ^ 3 := pow_pos (by linarith) 3
          have h3 : 0 < 2 * p + 1 := by linarith
          have hpos : 0 < (1 / 8 : ℝ) * (1 - p) ^ 2 * (2 * p - 1) ^ 3 * (2 * p + 1) := by positivity
          linarith
        exact not_posSemidef_of_det_neg hS_herm hneg hS_psd
      · by_cases hdeg2 : 1 - 2 * p * x = 0
        · -- Drop row/col 2 (`indices {0, 1, 3}`): exact determinant is `-(1/8)(1-p)²(2p-1)³(2p+1) < 0`
          intro hpsd
          let idx : Fin 3 → Fin 4 := fin3To4 0 1 3
          let S := (symMomentMatrixA (biasedTwoQubitState x p)).submatrix idx idx
          have hS_psd : S.PosSemidef := hpsd.submatrix idx
          have hS_herm : S.IsHermitian := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_psd).1
          have hS_det : S.det = -(1 / 8 : ℝ) * (1 - p) ^ 2 * (2 * p - 1) ^ 3 * (2 * p + 1) := by
            have hx_eq : x = 1 / (2 * p) := by
              have hp_ne : p ≠ 0 := by linarith
              field_simp; linarith
            dsimp only [S, idx]
            rw [symMomentMatrixA_eq_invMatrix hTr, hinv, Fintype.card_fin, Matrix.det_fin_three]
            simp [symMatrixAOfInv, biasedInvVec]
            rw [hx_eq]
            have hp_ne : p ≠ 0 := by linarith
            field_simp; ring
          have hneg : S.det < 0 := by
            rw [hS_det]
            have h1 : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
            have h2 : 0 < (2 * p - 1) ^ 3 := pow_pos (by linarith) 3
            have h3 : 0 < 2 * p + 1 := by linarith
            have hpos : 0 < (1 / 8 : ℝ) * (1 - p) ^ 2 * (2 * p - 1) ^ 3 * (2 * p + 1) := by positivity
            linarith
          exact not_posSemidef_of_det_neg hS_herm hneg hS_psd
        · -- Generic case: full `4 × 4` determinant is strictly negative!
          have hdet_neg : (symMomentMatrixA (biasedTwoQubitState x p)).det < 0 := by
            rw [biasedTwoQubit_det_exact hx0.le hx1.le]
            have h1 : 0 < p ^ 4 := by positivity
            have h2 : 0 < 1 - p := by linarith
            have h3 : 1 - 2 * p < 0 := by linarith
            have h4 : 0 < x ^ 2 := sq_pos_of_pos hx0
            have h5 : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith)
            have h6 : 0 < (1 - 2 * p * x) ^ 2 := sq_pos_of_ne_zero hdeg2
            have h7 : 0 < (1 - 2 * p * (1 - x)) ^ 2 := sq_pos_of_ne_zero hdeg1
            have hpos : 0 < (3 / 2 : ℝ) * p ^ 4 * (1 - p) * x ^ 2 * (1 - x) ^ 2 *
                (1 - 2 * p * x) ^ 2 * (1 - 2 * p * (1 - x)) ^ 2 := by positivity
            nlinarith
          exact not_posSemidef_of_det_neg (symMomentMatrixA_isHermitian _) hdet_neg
  have hcert_neg : certificateE (biasedTwoQubitState x p) < 0 := by
    have hA_neg : minEig4 (symMomentMatrixA_isHermitian (biasedTwoQubitState x p)) < 0 := by
      rw [← not_le, minEig4_nonneg_iff_posSemidef]
      exact hnot_psd
    unfold certificateE
    exact lt_of_le_of_lt (min_le_left _ _) hA_neg
  exact ⟨hnot_psd, hcert_neg, certificateE_soundness.2 hcert_neg⟩

/-- Homogeneous `3 × 3` block `H_{3, A}(ρ)` obtained by dropping the identity direction `I`
(row/column 0 of `symMomentMatrixA`, Sec. V.A). -/
def homBlock3A (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (symMomentMatrixA ρ).submatrix Fin.succ Fin.succ

/-- **Strict superiority of the affine 4-direction third-order witness (`c003`, `c009`, Sec. V.A)**:
1. **Strict superiority over 2nd-order purity witness**: for every `x ∈ (0, 1)`, the 2nd-order
   purity threshold is `p_pur(x) = 1 / (1 + max(x, 1 - x)) > 1/2`, and for every
   `p ∈ (1/2, p_pur(x)]`, `Tr(ρ²) ≤ Tr(ρ_A²)` and `Tr(ρ²) ≤ Tr(ρ_B²)` (so purity fails), while
   `certificateE (biasedTwoQubitState x p) < 0` certifies entanglement!
2. **Strict superiority of affine `4 × 4` over homogeneous `3 × 3` block**: at
   `(x, p) = (1/2, 3/5)`, `homBlock3A (biasedTwoQubitState (1/2) (3/5))` is strictly positive
   definite (`m₁ = 37/100 > 0, m₂ = 174/15625 > 0, det = 243/7812500 > 0`), whereas
   `certificateE < 0` certifies entanglement!
3. **`x ↔ 1 - x` reduction-map asymmetry**: at `p = 3/5`, `homBlock3A` at `x = 9/25` is strictly
   positive definite (`det = 42961113072 / 476837158203125 > 0`), whereas at `1 - x = 16/25` it has
   strictly negative determinant (`det = -104137964928 / 476837158203125 < 0`) and is NOT PSD! -/
theorem biasedTwoQubit_affine_superiority_and_asymmetry :
    (∀ {x p : ℝ}, 0 < x → x < 1 → (1 / 2 : ℝ) < p → p ≤ 1 / (1 + max x (1 - x)) →
      invVec (biasedTwoQubitState x p) 4 ≤ invVec (biasedTwoQubitState x p) 2 ∧
      invVec (biasedTwoQubitState x p) 4 ≤ invVec (biasedTwoQubitState x p) 0 ∧
      certificateE (biasedTwoQubitState x p) < 0) ∧
    ((homBlock3A (biasedTwoQubitState (1 / 2) (3 / 5))).PosSemidef ∧
      certificateE (biasedTwoQubitState (1 / 2) (3 / 5)) < 0) ∧
    ((homBlock3A (biasedTwoQubitState (9 / 25) (3 / 5))).PosSemidef ∧
      ¬ (homBlock3A (biasedTwoQubitState (16 / 25) (3 / 5))).PosSemidef) := by
  have hhom_herm : ∀ x p : ℝ, (homBlock3A (biasedTwoQubitState x p)).IsHermitian := fun x p => by
    rw [Matrix.IsHermitian]; ext i j
    have := congr_fun (congr_fun (symMomentMatrixA_isHermitian (biasedTwoQubitState x p))
      i.succ) j.succ
    simpa [homBlock3A, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: 2nd-order purity failure vs 3rd-order certification
    intro x p hx0 hx1 hp0 hppur
    have ⟨_, hinv⟩ := biasedTwoQubitState_trace_and_inv (p := p) hx0.le hx1.le
    have hmax_pos : 0 < 1 + max x (1 - x) := by linarith [le_max_left x (1 - x)]
    have hple1 : p ≤ 1 := by
      have : 1 ≤ 1 + max x (1 - x) := by linarith [le_max_left x (1 - x)]
      exact hppur.trans ((div_le_one hmax_pos).mpr this)
    have hp_mul : p * (1 + max x (1 - x)) ≤ 1 := (le_div_iff₀ hmax_pos).mp hppur
    have h1 : p * (1 + (1 - x)) ≤ 1 := by
      nlinarith [le_max_right x (1 - x)]
    have h2 : p * (1 + x) ≤ 1 := by
      nlinarith [le_max_left x (1 - x)]
    have hA : invVec (biasedTwoQubitState x p) 4 ≤ invVec (biasedTwoQubitState x p) 2 := by
      rw [hinv]; simp only [biasedInvVec, fin9Vec_4, fin9Vec_2]
      have hid : ((1 - p * (1 - x)) ^ 2 + (p * (1 - x)) ^ 2) - ((1 - p) ^ 2 + p ^ 2) =
          2 * p * x * (1 - p * (2 - x)) := by ring
      nlinarith [mul_pos (by linarith : 0 < p) hx0]
    have hB : invVec (biasedTwoQubitState x p) 4 ≤ invVec (biasedTwoQubitState x p) 0 := by
      rw [hinv]; simp only [biasedInvVec, fin9Vec_4, fin9Vec_0]
      have hid : ((1 - p * x) ^ 2 + (p * x) ^ 2) - ((1 - p) ^ 2 + p ^ 2) =
          2 * p * (1 - x) * (1 - p * (1 + x)) := by ring
      nlinarith [mul_pos (by linarith : 0 < p) (by linarith : 0 < 1 - x)]
    exact ⟨hA, hB, (biasedTwoQubit_certified_entangled hx0 hx1 hp0 hple1).2.1⟩
  · -- Part 2: `H_{3, A}(1/2, 3/5)` is PD while affine `certificateE < 0`
    have ⟨hTr, hinv⟩ := biasedTwoQubitState_trace_and_inv (x := 1 / 2) (p := 3 / 5)
      (by norm_num) (by norm_num)
    have hA_eq : homBlock3A (biasedTwoQubitState (1 / 2) (3 / 5)) =
        (symMatrixAOfInv 2 (biasedInvVec (1 / 2) (3 / 5))).submatrix Fin.succ Fin.succ := by
      unfold homBlock3A
      rw [symMomentMatrixA_eq_invMatrix hTr, hinv, Fintype.card_fin]
      norm_num
    have hpd : (homBlock3A (biasedTwoQubitState (1 / 2) (3 / 5))).PosSemidef := by
      refine (posDef_fin3_of_leading_minors (hhom_herm (1 / 2) (3 / 5)) ?_ ?_ ?_).2
      · rw [hA_eq]; simp [symMatrixAOfInv, biasedInvVec]; norm_num
      · rw [hA_eq]; simp [symMatrixAOfInv, biasedInvVec]; norm_num
      · rw [hA_eq, Matrix.det_fin_three]
        simp [symMatrixAOfInv, biasedInvVec]; norm_num
    exact ⟨hpd, (biasedTwoQubit_certified_entangled (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2.1⟩
  · -- Part 3: `x ↔ 1 - x` asymmetry at `p = 3/5`: `x = 9/25` PD vs `x = 16/25` not PSD
    have ⟨hTr1, hinv1⟩ := biasedTwoQubitState_trace_and_inv (x := 9 / 25) (p := 3 / 5)
      (by norm_num) (by norm_num)
    have ⟨hTr2, hinv2⟩ := biasedTwoQubitState_trace_and_inv (x := 16 / 25) (p := 3 / 5)
      (by norm_num) (by norm_num)
    have hA1 : homBlock3A (biasedTwoQubitState (9 / 25) (3 / 5)) =
        (symMatrixAOfInv 2 (biasedInvVec (9 / 25) (3 / 5))).submatrix Fin.succ Fin.succ := by
      unfold homBlock3A
      rw [symMomentMatrixA_eq_invMatrix hTr1, hinv1, Fintype.card_fin]
      norm_num
    have hA2 : homBlock3A (biasedTwoQubitState (16 / 25) (3 / 5)) =
        (symMatrixAOfInv 2 (biasedInvVec (16 / 25) (3 / 5))).submatrix Fin.succ Fin.succ := by
      unfold homBlock3A
      rw [symMomentMatrixA_eq_invMatrix hTr2, hinv2, Fintype.card_fin]
      norm_num
    have hpd1 : (homBlock3A (biasedTwoQubitState (9 / 25) (3 / 5))).PosSemidef := by
      refine (posDef_fin3_of_leading_minors (hhom_herm (9 / 25) (3 / 5)) ?_ ?_ ?_).2
      · rw [hA1]; simp [symMatrixAOfInv, biasedInvVec]; norm_num
      · rw [hA1]; simp [symMatrixAOfInv, biasedInvVec]; norm_num
      · rw [hA1, Matrix.det_fin_three]
        simp [symMatrixAOfInv, biasedInvVec]; norm_num
    have hnot2 : ¬ (homBlock3A (biasedTwoQubitState (16 / 25) (3 / 5))).PosSemidef := by
      refine not_posSemidef_of_det_neg (hhom_herm (16 / 25) (3 / 5)) ?_
      rw [hA2, Matrix.det_fin_three]
      simp [symMatrixAOfInv, biasedInvVec]; norm_num
    exact ⟨hpd1, hnot2⟩

end BiasedTwoQubitBenchmark

end QatlibClassicalShadows.Papers.ThirdOrderEnt26.BenchmarksAndThresholds
