/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ThirdOrderEnt26.LocalWeingartenAndReconstruction
public import Qatlib.Concepts.Linear.Sketches.SketchArith.SketchBuild.FiniteBoundedDifferences
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-Sample Entanglement Certification, McDiarmid Concentration, and Confirmed Erratum `e002`

Formalizes `c006`, `c007`, and confirmed Erratum `e002` of [ThirdOrderEnt26] (`2604.13165v2`,
Giovanni Scala, Corrado C. Mattiacci, Dorota Pietryka, and Gniewomir Sarbicki, *Finite-size
Entanglement Certification via Third-Order Local Randomized Measurements*):

1. **Euclidean / Hilbert–Schmidt norms, spectral operator norm `C_α = ‖B_{α,d}‖_op`, and Weyl's
   inequality (`c006`, Eqs. (4.4)–(4.6), (4.13))**:
   - Constructs the exact real Rayleigh-quotient spectral bounds (`rayleigh_eq_sum_eigenvalues`,
     `minEig_rayleigh_le`, `maxEig_rayleigh_ge`, `rayleigh_attained_eigenvalue`), proving Weyl's
     Hilbert–Schmidt perturbation inequality `|minEig4 hA - minEig4 hB| ≤ hsNorm4 (A - B)`.
   - Defines the exact spectral operator norm `opNorm10 B = √(λ_max(Bᵀ B))` and Lipschitz
     constants `lipConstA dA dB = opNorm10 (B_map_A dA dB)`,
     `lipConstB dA dB = opNorm10 (B_map_B dA dB)` (Eq. (4.4)), proving
     `l2Norm10 (B *ᵥ v) ≤ opNorm10 B * l2Norm10 v`, entrywise lower bound
     `|B i j| ≤ opNorm10 B`, and tightness on a unit vector.
   - Constructs the inverse `svec4` map `unSvec4`, reconstructed normalized moment matrices
     `normReconMatrixA` / `normReconMatrixB` (Eq. (4.5)), and normalized certificate
     `normCertificateE` (Eq. (4.6)), proving exact 1-Lipschitz Hilbert–Schmidt continuity,
     sign preservation, separable soundness, and the deterministic spectral perturbation bound
     `|Ẽ(Y₁) - Ẽ(Y₂)| ≤ ‖Y₁ - Y₂‖₂` (Eq. (4.13)).
2. **Appendix C variance bounds, Law of Total Variance, and Chebyshev complexity (`c007`,
   Eqs. (4.14)–(4.27), (C1)–(C3), (D2))**:
   - Proves Appendix C Proposition 1 (`Var(X) ≤ μ(1 - μ) ≤ 1/4` with exact Bernoulli equality
     characterization), the Law of Total Variance for hierarchical setting-shot sampling,
     Eq. (4.24) (`Tr Σ_tot ≤ 5 / NU`), and the sharp simplex trace-covariance bound Eq. (D2)
     (`E[‖Ŷ - Y‖₂²] = Tr Σ_tot ≤ 1 / NU`).
   - Derives the finite-sample Chebyshev bounds Eqs. (4.25)–(4.26) (`N_tot ≥ 15 / (ε² δ)`,
     sharpened to `3 / (ε² δ)` via Eq. (D2)) and the observed-data false-positive certificate
     Eq. (4.27) (`N_tot ≥ 15 / (2 δ τ²)` gives false-positive probability `≤ (2 / 5) δ ≤ δ`).
3. **Appendix D McDiarmid exponential concentration and dimension-independent sample complexity
   (`c007`, Eqs. (4.30)–(4.31), (D3)–(D6))**:
   - Proves the simplex `ℓ₂`-diameter bound `‖u - v‖₂ ≤ √2`, bounded-differences constant
     `c_s = √2 / NU` (Eq. (D3)), Jensen's bound `E[‖Ŷ - Y‖₂] ≤ 1 / √NU`, McDiarmid's tail
     `P(‖Ŷ - Y‖₂ ≥ E[‖Ŷ - Y‖₂] + t) ≤ exp(-NU t²)` (Eq. (D4), reusing Qatlib's
     `finite_product_bounded_differences_tail`), and the exact dimension-independent sample
     complexity `N_tot ≥ (3 / ε²) (1 + √ln(1 / δ))²` (Eqs. (4.30), (4.31), (D6)).
4. **Machine-checked Confirmed Erratum `e002` (`c006`, `c007`, `c008`)**:
   - `erratum_e002_lip_vs_lamPlus_d3_refutation`: at `d = 3`, `lipConstA 3 3 ≥ 10 > 3 > λ_+(3)`,
     dividing `B_map_A 3 3` by `λ_+(3)` violates the 1-Lipschitz condition Eq. (4.5) by more than
     a factor of `3`, and the true normalized margin is strictly smaller than `|λ_-(3) / λ_+(3)|`.
   - `erratum_e002_eq429_asymptotic_and_ppt_comparison_refutation`: for all `d ≥ 2`,
     `|λ_-(d) / lipConstA d d| ≤ 2 / ((d² + 1)(d - 1)²) = O(d⁻⁴)`, hence
     `d · |Ẽ(|Φ_d⟩)| → 0 ≠ 1/2` (refuting Eq. (4.29) & Eq. (B8)), and the resulting shot count
     `15 / (Ẽ² δ) = Ω(d⁸ δ⁻¹)` diverges relative to `N_PPT = d⁶ / δ` (`N_tot / N_PPT → ∞`),
     refuting the claimed `N_tot ~ 4 d² δ⁻¹ ≪ N_PPT` advantage on `|Φ_d⟩`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.ThirdOrderEnt26.BipartiteTrace
open Qatlib.Papers.ThirdOrderEnt26.MomentWitness
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SketchArith.SketchBuild
open QatlibClassicalShadows.Papers.ThirdOrderEnt26.LocalWeingartenAndReconstruction

namespace QatlibClassicalShadows.Papers.ThirdOrderEnt26.FiniteSampleCertification

/-! ## Section 1: Euclidean / Hilbert–Schmidt Norms, Spectral Operator Norm, and Weyl's Inequality -/

section NormsAndSpectrum

/-- Event probability mass `P(E)` under a finite distribution `p`. -/
def eventProb {X : Type*} [Fintype X] (p : FinDist X) (E : X → Prop) [DecidablePred E] : ℝ :=
  ∑ x ∈ Finset.univ.filter E, p.prob x

/-- Event probability is monotone with respect to event implication. -/
theorem eventProb_mono {X : Type*} [Fintype X] (p : FinDist X) {E₁ E₂ : X → Prop}
    [DecidablePred E₁] [DecidablePred E₂] (h : ∀ x, E₁ x → E₂ x) :
    eventProb p E₁ ≤ eventProb p E₂ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => p.nonneg x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

/-- Markov's inequality for nonnegative observables on a finite distribution. -/
theorem finDist_markov {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    eventProb p (fun x => a ≤ f x) ≤ p.expect f / a := by
  rw [le_div_iff₀ ha, eventProb, Finset.sum_mul]
  calc ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x), p.prob x * a
      ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x), p.prob x * f x :=
        Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 (p.nonneg x)
    _ ≤ ∑ x : X, p.prob x * f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => mul_nonneg (p.nonneg x) (hf x))

/-- Euclidean `ℓ₂` norm on `ℝ¹⁰`. -/
def l2Norm10 (v : Fin 10 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 10, v i ^ 2)

/-- `l2Norm10 v ≥ 0`. -/
theorem l2Norm10_nonneg (v : Fin 10 → ℝ) : 0 ≤ l2Norm10 v :=
  Real.sqrt_nonneg _

/-- `l2Norm10 v ^ 2 = ∑ i, v i ^ 2`. -/
theorem l2Norm10_sq (v : Fin 10 → ℝ) : l2Norm10 v ^ 2 = ∑ i : Fin 10, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `l2Norm10` is symmetric under negation of differences. -/
theorem l2Norm10_sub_comm (u v : Fin 10 → ℝ) : l2Norm10 (u - v) = l2Norm10 (v - u) := by
  unfold l2Norm10
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- `l2Norm10 (c • v) = |c| * l2Norm10 v`. -/
theorem l2Norm10_smul (c : ℝ) (v : Fin 10 → ℝ) : l2Norm10 (c • v) = |c| * l2Norm10 v := by
  unfold l2Norm10
  have hsum : ∑ i : Fin 10, (c • v) i ^ 2 = c ^ 2 * ∑ i : Fin 10, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `l2Norm10`. -/
theorem l2Norm10_add_le (u v : Fin 10 → ℝ) : l2Norm10 (u + v) ≤ l2Norm10 u + l2Norm10 v := by
  have hcs : (∑ i : Fin 10, u i * v i) ^ 2 ≤
      (∑ i : Fin 10, u i ^ 2) * (∑ i : Fin 10, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hprod : ∑ i : Fin 10, u i * v i ≤ l2Norm10 u * l2Norm10 v := by
    have hsq : (∑ i : Fin 10, u i * v i) ^ 2 ≤ (l2Norm10 u * l2Norm10 v) ^ 2 := by
      rw [mul_pow, l2Norm10_sq, l2Norm10_sq]
      exact hcs
    have hnn : 0 ≤ l2Norm10 u * l2Norm10 v := mul_nonneg (l2Norm10_nonneg _) (l2Norm10_nonneg _)
    nlinarith [sq_abs (∑ i : Fin 10, u i * v i), le_abs_self (∑ i : Fin 10, u i * v i)]
  have hsq : l2Norm10 (u + v) ^ 2 ≤ (l2Norm10 u + l2Norm10 v) ^ 2 := by
    rw [l2Norm10_sq]
    have hexp : ∑ i : Fin 10, (u + v) i ^ 2 =
        (∑ i : Fin 10, u i ^ 2) + 2 * (∑ i : Fin 10, u i * v i) + (∑ i : Fin 10, v i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]
      ring
    rw [hexp, ← l2Norm10_sq u, ← l2Norm10_sq v]
    nlinarith
  have hnn : 0 ≤ l2Norm10 u + l2Norm10 v := add_nonneg (l2Norm10_nonneg _) (l2Norm10_nonneg _)
  nlinarith [l2Norm10_nonneg (u + v)]

/-- Reverse triangle inequality `|l2Norm10 u - l2Norm10 v| ≤ l2Norm10 (u - v)`. -/
theorem abs_l2Norm10_sub_le (u v : Fin 10 → ℝ) :
    |l2Norm10 u - l2Norm10 v| ≤ l2Norm10 (u - v) := by
  have h1 : l2Norm10 u ≤ l2Norm10 (u - v) + l2Norm10 v := by
    simpa [sub_add_cancel] using l2Norm10_add_le (u - v) v
  have h2 : l2Norm10 v ≤ l2Norm10 (v - u) + l2Norm10 u := by
    simpa [sub_add_cancel] using l2Norm10_add_le (v - u) u
  rw [l2Norm10_sub_comm v u] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Hilbert–Schmidt (Frobenius) norm of a real `4 × 4` matrix. -/
def hsNorm4 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2)

/-- `hsNorm4 M ≥ 0`. -/
theorem hsNorm4_nonneg (M : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ hsNorm4 M :=
  Real.sqrt_nonneg _

/-- `hsNorm4 M ^ 2 = ∑ i, ∑ j, M i j ^ 2`. -/
theorem hsNorm4_sq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    hsNorm4 M ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact isometry `l2Norm10 (svec4 M) = hsNorm4 M` for symmetric `4 × 4` matrices (Eq. (4.1)). -/
theorem svec4_l2Norm_eq_hsNorm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) :
    l2Norm10 (svec4 M) = hsNorm4 M := by
  unfold l2Norm10 hsNorm4
  rw [svec4_norm_sq_eq_hs hM]

/-- Helper: Rayleigh quotient diagonalization for any real symmetric `n × n` matrix. -/
theorem rayleigh_eq_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Fin n → ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let w : Fin n → ℝ := Uᵀ *ᵥ v
    v ⬝ᵥ (A *ᵥ v) = ∑ k : Fin n, hA.eigenvalues k * w k ^ 2 ∧
    ∑ k : Fin n, w k ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  dsimp only
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hcomp : RCLike.ofReal ∘ hA.eigenvalues = hA.eigenvalues := by
      funext k; simp
    rw [hcomp] at hs
    simpa [U, hstar] using hs
  constructor
  · calc v ⬝ᵥ (A *ᵥ v)
        = v ⬝ᵥ ((U * (Matrix.diagonal hA.eigenvalues * Uᵀ)) *ᵥ v) := by
          conv_lhs => rw [hspec]
          rw [Matrix.mul_assoc]
      _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec]
          congr 1
          ext k
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ k : Fin n, hA.eigenvalues k * (Uᵀ *ᵥ v) k ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun k _ => by ring
  · calc ∑ k : Fin n, (Uᵀ *ᵥ v) k ^ 2
        = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
          simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = v ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          exact dotProduct_comm _ _
      _ = v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      _ = ∑ i : Fin n, v i ^ 2 := by
          simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring

/-- Every eigenvalue `hA.eigenvalues k` is attained as the Rayleigh quotient of a unit vector. -/
theorem rayleigh_attained_eigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (k : Fin n) :
    ∃ u : Fin n → ℝ, (∑ i : Fin n, u i ^ 2 = 1) ∧ u ⬝ᵥ (A *ᵥ u) = hA.eigenvalues k := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  refine ⟨U *ᵥ Pi.single k 1, ?_, ?_⟩
  · have h := (rayleigh_eq_sum_eigenvalues hA (U *ᵥ Pi.single k 1)).2
    have hUt : Uᵀ *ᵥ (U *ᵥ Pi.single k 1) = Pi.single k 1 := by
      rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    rw [← h, hUt]
    simp [Pi.single_apply]
  · have h := (rayleigh_eq_sum_eigenvalues hA (U *ᵥ Pi.single k 1)).1
    have hUt : Uᵀ *ᵥ (U *ᵥ Pi.single k 1) = Pi.single k 1 := by
      rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    rw [h, hUt]
    simp [Pi.single_apply]

/-- Minimum-eigenvalue Rayleigh lower bound for symmetric `4 × 4` matrices. -/
theorem minEig4_mul_norm_sq_le {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsHermitian)
    (v : Fin 4 → ℝ) :
    minEig4 hA * (∑ i : Fin 4, v i ^ 2) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have ⟨hray, hnorm⟩ := rayleigh_eq_sum_eigenvalues hA v
  rw [hray, ← hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg _)

/-- Attainment of `minEig4 hA` by a unit eigenvector. -/
theorem exists_unit_rayleigh_eq_minEig4 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsHermitian) :
    ∃ u : Fin 4 → ℝ, (∑ i : Fin 4, u i ^ 2 = 1) ∧ u ⬝ᵥ (A *ᵥ u) = minEig4 hA := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  obtain ⟨u, hu1, huray⟩ := rayleigh_attained_eigenvalue hA k
  exact ⟨u, hu1, huray.trans hk.symm⟩

/-- **Weyl's Hilbert–Schmidt perturbation inequality** for `minEig4`:
`|λ_min(A) - λ_min(B)| ≤ ‖A - B‖_HS`. -/
theorem minEig4_weyl_hs {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |minEig4 hA - minEig4 hB| ≤ hsNorm4 (A - B) := by
  have hquad_le : ∀ (D : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ),
      (∑ i : Fin 4, u i ^ 2 = 1) → |u ⬝ᵥ (D *ᵥ u)| ≤ hsNorm4 D := by
    intro D u hu
    have hdot : u ⬝ᵥ (D *ᵥ u) = ∑ p : Fin 4 × Fin 4, D p.1 p.2 * (u p.1 * u p.2) := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
      (fun p => D p.1 p.2) (fun p => u p.1 * u p.2)
    have hsumD : ∑ p : Fin 4 × Fin 4, D p.1 p.2 ^ 2 = hsNorm4 D ^ 2 := by
      rw [Fintype.sum_prod_type, hsNorm4_sq]
    have hsumU : ∑ p : Fin 4 × Fin 4, (u p.1 * u p.2) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have hfac : ∑ i : Fin 4, ∑ j : Fin 4, (u i * u j) ^ 2 =
          (∑ i : Fin 4, u i ^ 2) * (∑ j : Fin 4, u j ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hu, mul_one]
    rw [← hdot, hsumD, hsumU, mul_one] at hcs
    have hnn := hsNorm4_nonneg D
    nlinarith [sq_abs (u ⬝ᵥ (D *ᵥ u)), abs_nonneg (u ⬝ᵥ (D *ᵥ u))]
  have hone : ∀ {X Y : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      minEig4 hX - minEig4 hY ≤ hsNorm4 (X - Y) := by
    intro X Y hX hY
    obtain ⟨u, hu1, huY⟩ := exists_unit_rayleigh_eq_minEig4 hY
    have hle : minEig4 hX ≤ u ⬝ᵥ (X *ᵥ u) := by
      simpa [hu1] using minEig4_mul_norm_sq_le hX u
    have hsplit : u ⬝ᵥ (X *ᵥ u) = u ⬝ᵥ (Y *ᵥ u) + u ⬝ᵥ ((X - Y) *ᵥ u) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hq := hquad_le (X - Y) u hu1
    linarith [le_abs_self (u ⬝ᵥ ((X - Y) *ᵥ u))]
  have hsym : hsNorm4 (B - A) = hsNorm4 (A - B) := by
    unfold hsNorm4
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply]
    ring
  exact abs_le.mpr ⟨by linarith [hone hB hA, hsym], hone hA hB⟩

/-- `Bᵀ * B` is real symmetric for any `10 × 10` real matrix `B`. -/
theorem transpose_mul_self_isHermitian (B : Matrix (Fin 10) (Fin 10) ℝ) :
    (Bᵀ * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Exact spectral operator norm `‖B‖_op = √(λ_max(Bᵀ B))` of a `10 × 10` real matrix (Eq. (4.4)). -/
def opNorm10 (B : Matrix (Fin 10) (Fin 10) ℝ) : ℝ :=
  Real.sqrt (Finset.sup' Finset.univ Finset.univ_nonempty
    (transpose_mul_self_isHermitian B).eigenvalues)

/-- `opNorm10 B ≥ 0`. -/
theorem opNorm10_nonneg (B : Matrix (Fin 10) (Fin 10) ℝ) : 0 ≤ opNorm10 B :=
  Real.sqrt_nonneg _

/-- Every eigenvalue of `Bᵀ * B` is nonnegative. -/
theorem transpose_mul_self_eigenvalues_nonneg (B : Matrix (Fin 10) (Fin 10) ℝ) (k : Fin 10) :
    0 ≤ (transpose_mul_self_isHermitian B).eigenvalues k := by
  obtain ⟨u, _, hu⟩ := rayleigh_attained_eigenvalue (transpose_mul_self_isHermitian B) k
  rw [← hu, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- `opNorm10 B ^ 2 = λ_max(Bᵀ B)`. -/
theorem opNorm10_sq (B : Matrix (Fin 10) (Fin 10) ℝ) :
    opNorm10 B ^ 2 = Finset.sup' Finset.univ Finset.univ_nonempty
      (transpose_mul_self_isHermitian B).eigenvalues := by
  unfold opNorm10
  refine Real.sq_sqrt ?_
  exact le_trans (transpose_mul_self_eigenvalues_nonneg B 0)
    (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 10)))

/-- **Operator-norm bound**: `‖B v‖₂ ≤ ‖B‖_op · ‖v‖₂` for all `v ∈ ℝ¹⁰`. -/
theorem opNorm10_mulVec_le (B : Matrix (Fin 10) (Fin 10) ℝ) (v : Fin 10 → ℝ) :
    l2Norm10 (B *ᵥ v) ≤ opNorm10 B * l2Norm10 v := by
  have ⟨hray, hnorm⟩ := rayleigh_eq_sum_eigenvalues (transpose_mul_self_isHermitian B) v
  have hBv_sq : l2Norm10 (B *ᵥ v) ^ 2 = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
    rw [l2Norm10_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hle : v ⬝ᵥ ((Bᵀ * B) *ᵥ v) ≤ opNorm10 B ^ 2 * l2Norm10 v ^ 2 := by
    rw [hray, opNorm10_sq, l2Norm10_sq, ← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ k)) (sq_nonneg _)
  have hsq : l2Norm10 (B *ᵥ v) ^ 2 ≤ (opNorm10 B * l2Norm10 v) ^ 2 := by
    rw [mul_pow, hBv_sq]; exact hle
  have hnn : 0 ≤ opNorm10 B * l2Norm10 v := mul_nonneg (opNorm10_nonneg _) (l2Norm10_nonneg _)
  nlinarith [l2Norm10_nonneg (B *ᵥ v)]

/-- Tightness of `opNorm10`: there exists a unit vector `u` with `‖B u‖₂ = ‖B‖_op`. -/
theorem exists_unit_l2Norm10_eq_opNorm10 (B : Matrix (Fin 10) (Fin 10) ℝ) :
    ∃ u : Fin 10 → ℝ, l2Norm10 u = 1 ∧ l2Norm10 (B *ᵥ u) = opNorm10 B := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (transpose_mul_self_isHermitian B).eigenvalues
  obtain ⟨u, hu1, huray⟩ := rayleigh_attained_eigenvalue (transpose_mul_self_isHermitian B) k
  refine ⟨u, ?_, ?_⟩
  · unfold l2Norm10; rw [hu1, Real.sqrt_one]
  · have hsq : l2Norm10 (B *ᵥ u) ^ 2 = opNorm10 B ^ 2 := by
      rw [l2Norm10_sq, opNorm10_sq, hk, ← huray, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => by ring
    nlinarith [l2Norm10_nonneg (B *ᵥ u), opNorm10_nonneg B]

/-- Every matrix entry is bounded in magnitude by the spectral operator norm: `|B i j| ≤ ‖B‖_op`. -/
theorem abs_entry_le_opNorm10 (B : Matrix (Fin 10) (Fin 10) ℝ) (i j : Fin 10) :
    |B i j| ≤ opNorm10 B := by
  let ej : Fin 10 → ℝ := Pi.single j (1 : ℝ)
  have hej : l2Norm10 ej = 1 := by
    unfold l2Norm10 ej
    have hsum : ∑ k : Fin 10, (Pi.single (M := fun _ : Fin 10 => ℝ) j (1 : ℝ) k) ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [hsum, Real.sqrt_one]
  have hcol : (B *ᵥ ej) i = B i j := by
    dsimp [ej]
    rw [Matrix.mulVec_single_one]
    rfl
  have h1 : |B i j| ≤ l2Norm10 (B *ᵥ ej) := by
    have hsq : |B i j| ^ 2 ≤ l2Norm10 (B *ᵥ ej) ^ 2 := by
      rw [sq_abs, l2Norm10_sq, ← hcol]
      exact Finset.single_le_sum (f := fun k => (B *ᵥ ej) k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [abs_nonneg (B i j), l2Norm10_nonneg (B *ᵥ ej)]
  exact h1.trans (by simpa [hej] using opNorm10_mulVec_le B ej)

/-- Inverse of `svec4`: reconstructs a symmetric `4 × 4` matrix from `v ∈ ℝ¹⁰`. -/
def unSvec4 (v : Fin 10 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := (Real.sqrt 2)⁻¹
  Matrix.of <| fin4Vec
    (fin4Vec (v 0) (s * v 1) (s * v 2) (s * v 3))
    (fin4Vec (s * v 1) (v 4) (s * v 5) (s * v 6))
    (fin4Vec (s * v 2) (s * v 5) (v 7) (s * v 8))
    (fin4Vec (s * v 3) (s * v 6) (s * v 8) (v 9))

/-- `unSvec4 v` is always real symmetric. -/
theorem unSvec4_isHermitian (v : Fin 10 → ℝ) : (unSvec4 v).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, unSvec4, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- `svec4 (unSvec4 v) = v`. -/
theorem svec4_unSvec4 (v : Fin 10 → ℝ) : svec4 (unSvec4 v) = v := by
  funext k
  fin_cases k <;> simp [svec4, unSvec4]

/-- `unSvec4 (svec4 M) = M` for every symmetric `4 × 4` matrix. -/
theorem unSvec4_svec4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) :
    unSvec4 (svec4 M) = M := by
  have hsym : ∀ i j : Fin 4, M j i = M i j := fun i j => by
    have := congr_fun (congr_fun hM i) j
    simpa [Matrix.conjTranspose_apply] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unSvec4, svec4, hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]

/-- `unSvec4` is linear (`unSvec4 (u - v) = unSvec4 u - unSvec4 v`). -/
theorem unSvec4_sub (u v : Fin 10 → ℝ) : unSvec4 (u - v) = unSvec4 u - unSvec4 v := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [unSvec4]; try ring)

/-- `unSvec4` commutes with scalar multiplication. -/
theorem unSvec4_smul (c : ℝ) (v : Fin 10 → ℝ) : unSvec4 (c • v) = c • unSvec4 v := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [unSvec4]; try ring)

/-- Exact Eq. (4.4) Lipschitz constant `C_A(dA, dB) = ‖B_{A, d}‖_op`. -/
def lipConstA (dA dB : ℝ) : ℝ := opNorm10 (B_map_A dA dB)

/-- Exact Eq. (4.4) Lipschitz constant `C_B(dA, dB) = ‖B_{B, d}‖_op`. -/
def lipConstB (dA dB : ℝ) : ℝ := opNorm10 (B_map_B dA dB)

/-- Lower bound `C_A(dA, dB) ≥ (dA² + 1)(dB - 1)² / 4` from entry `(9, 9)` of `B_{A, d}`. -/
theorem lipConstA_ge_entry99 (dA dB : ℝ) :
    (dA ^ 2 + 1) * (dB - 1) ^ 2 / 4 ≤ lipConstA dA dB := by
  have h := abs_entry_le_opNorm10 (B_map_A dA dB) 9 9
  rw [B_map_A_entry99, abs_neg, abs_of_nonneg (by positivity)] at h
  exact h

/-- Lower bound `C_B(dA, dB) ≥ (dB² + 1)(dA - 1)² / 4` from entry `(9, 9)` of `B_{B, d}`. -/
theorem lipConstB_ge_entry99 (dA dB : ℝ) :
    (dB ^ 2 + 1) * (dA - 1) ^ 2 / 4 ≤ lipConstB dA dB := by
  have h := abs_entry_le_opNorm10 (B_map_B dA dB) 9 9
  rw [B_map_B_entry99, abs_neg, abs_of_nonneg (by positivity)] at h
  exact h

/-- `C_A(dA, dB) > 0` for all `dB > 1`. -/
theorem lipConstA_pos {dA dB : ℝ} (hdB : 1 < dB) : 0 < lipConstA dA dB := by
  have hpos : 0 < (dA ^ 2 + 1) * (dB - 1) ^ 2 / 4 := by
    have h1 : 0 < dB - 1 := sub_pos.mpr hdB
    positivity
  exact lt_of_lt_of_le hpos (lipConstA_ge_entry99 dA dB)

/-- `C_B(dA, dB) > 0` for all `dA > 1`. -/
theorem lipConstB_pos {dA dB : ℝ} (hdA : 1 < dA) : 0 < lipConstB dA dB := by
  have hpos : 0 < (dB ^ 2 + 1) * (dA - 1) ^ 2 / 4 := by
    have h1 : 0 < dA - 1 := sub_pos.mpr hdA
    positivity
  exact lt_of_lt_of_le hpos (lipConstB_ge_entry99 dA dB)

/-- Reconstructed `A`-moment matrix `M̄_A(Y)` from a class-probability vector `Y ∈ ℝ¹⁰`. -/
def reconMatrixA (dA dB : ℝ) (Y : Fin 10 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  unSvec4 (B_map_A dA dB *ᵥ Y + bVecA dB)

/-- Reconstructed `B`-moment matrix `M̄_B(Y)` (in Eq. (3.12) basis order) from `Y ∈ ℝ¹⁰`. -/
def reconMatrixB (dA dB : ℝ) (Y : Fin 10 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  unSvec4 (B_map_B dA dB *ᵥ Y + bVecB dA)

/-- Normalized moment matrix `M̃_A(Y) = M̄_A(Y) / C_A(dA, dB)` of Eq. (4.5). -/
def normReconMatrixA (dA dB : ℝ) (Y : Fin 10 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (lipConstA dA dB)⁻¹ • reconMatrixA dA dB Y

/-- Normalized moment matrix `M̃_B(Y) = M̄_B(Y) / C_B(dA, dB)` of Eq. (4.5). -/
def normReconMatrixB (dA dB : ℝ) (Y : Fin 10 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (lipConstB dA dB)⁻¹ • reconMatrixB dA dB Y

/-- Helper: scalar multiple of a real symmetric matrix is symmetric. -/
theorem isHermitian_smul_real {n : ℕ} (c : ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM]

/-- `reconMatrixA` is symmetric. -/
theorem reconMatrixA_isHermitian (dA dB : ℝ) (Y : Fin 10 → ℝ) :
    (reconMatrixA dA dB Y).IsHermitian :=
  unSvec4_isHermitian _

/-- `reconMatrixB` is symmetric. -/
theorem reconMatrixB_isHermitian (dA dB : ℝ) (Y : Fin 10 → ℝ) :
    (reconMatrixB dA dB Y).IsHermitian :=
  unSvec4_isHermitian _

/-- `normReconMatrixA` is symmetric. -/
theorem normReconMatrixA_isHermitian (dA dB : ℝ) (Y : Fin 10 → ℝ) :
    (normReconMatrixA dA dB Y).IsHermitian :=
  isHermitian_smul_real _ (reconMatrixA_isHermitian dA dB Y)

/-- `normReconMatrixB` is symmetric. -/
theorem normReconMatrixB_isHermitian (dA dB : ℝ) (Y : Fin 10 → ℝ) :
    (normReconMatrixB dA dB Y).IsHermitian :=
  isHermitian_smul_real _ (reconMatrixB_isHermitian dA dB Y)

/-- Normalized spectral entanglement certificate
`Ẽ(Y) = min(λ_min(M̃_A(Y)), λ_min(M̃_B(Y)))` of Eq. (4.6). -/
def normCertificateE (dA dB : ℝ) (Y : Fin 10 → ℝ) : ℝ :=
  min (minEig4 (normReconMatrixA_isHermitian dA dB Y))
      (minEig4 (normReconMatrixB_isHermitian dA dB Y))

/-- Positive scalar homogeneity of `minEig4`: `λ_min(c • M) = c * λ_min(M)` for `c > 0`. -/
theorem minEig4_smul_pos {c : ℝ} (hc : 0 < c) {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) :
    minEig4 (isHermitian_smul_real c hM) = c * minEig4 hM := by
  apply le_antisymm
  · obtain ⟨u, hu1, huM⟩ := exists_unit_rayleigh_eq_minEig4 hM
    have hle : minEig4 (isHermitian_smul_real c hM) ≤ u ⬝ᵥ ((c • M) *ᵥ u) := by
      simpa [hu1] using minEig4_mul_norm_sq_le (isHermitian_smul_real c hM) u
    have hsc : u ⬝ᵥ ((c • M) *ᵥ u) = c * (u ⬝ᵥ (M *ᵥ u)) := by
      simp [Matrix.smul_mulVec, dotProduct_smul]
    rw [huM] at hsc
    linarith
  · obtain ⟨u, hu1, hucM⟩ := exists_unit_rayleigh_eq_minEig4 (isHermitian_smul_real c hM)
    have hle : minEig4 hM ≤ u ⬝ᵥ (M *ᵥ u) := by
      simpa [hu1] using minEig4_mul_norm_sq_le hM u
    have hsc : u ⬝ᵥ ((c • M) *ᵥ u) = c * (u ⬝ᵥ (M *ᵥ u)) := by
      simp [Matrix.smul_mulVec, dotProduct_smul]
    nlinarith

/-- Permutation congruence preserves `minEig4`: `λ_min(M.submatrix σ σ) = λ_min(M)`. -/
theorem minEig4_submatrix_equiv (σ : Equiv.Perm (Fin 4)) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsHermitian) :
    have hMσ : (M.submatrix σ σ).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      have := congr_fun (congr_fun hM (σ i)) (σ j)
      simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
    minEig4 hMσ = minEig4 hM := by
  intro hMσ
  have hquad : ∀ v : Fin 4 → ℝ,
      v ⬝ᵥ ((M.submatrix σ σ) *ᵥ v) = (v ∘ σ.symm) ⬝ᵥ (M *ᵥ (v ∘ σ.symm)) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    refine (Fintype.sum_equiv σ _ _ fun i => ?_)
    simp only [Equiv.symm_apply_apply]
    congr 1
    exact Fintype.sum_equiv σ _ _ fun j => by simp
  have hnorm : ∀ v : Fin 4 → ℝ, ∑ i : Fin 4, (v ∘ σ.symm) i ^ 2 = ∑ i : Fin 4, v i ^ 2 := fun v =>
    Fintype.sum_equiv σ.symm (fun i => v (σ.symm i) ^ 2) (fun i => v i ^ 2) (fun _ => rfl)
  apply le_antisymm
  · obtain ⟨u, hu1, huM⟩ := exists_unit_rayleigh_eq_minEig4 hM
    let v : Fin 4 → ℝ := u ∘ σ
    have hv1 : ∑ i : Fin 4, v i ^ 2 = 1 := by
      dsimp only [v, Function.comp_apply]
      rw [Fintype.sum_equiv σ (fun i => u (σ i) ^ 2) (fun i => u i ^ 2) (fun _ => rfl), hu1]
    have hle : minEig4 hMσ ≤ v ⬝ᵥ ((M.submatrix σ σ) *ᵥ v) := by
      simpa [hv1] using minEig4_mul_norm_sq_le hMσ v
    have hvcomp : v ∘ σ.symm = u := by funext i; simp [v]
    rw [hquad v, hvcomp, huM] at hle
    exact hle
  · obtain ⟨v, hv1, hvσ⟩ := exists_unit_rayleigh_eq_minEig4 hMσ
    have hle : minEig4 hM ≤ (v ∘ σ.symm) ⬝ᵥ (M *ᵥ (v ∘ σ.symm)) := by
      have h1 := minEig4_mul_norm_sq_le hM (v ∘ σ.symm)
      rw [hnorm v, hv1, mul_one] at h1
      exact h1
    rw [← hquad v, hvσ] at hle
    exact hle

/-- **Eq. (4.5) 1-Lipschitz Hilbert–Schmidt perturbation for `M̃_A`**:
`‖M̃_A(Y₁) - M̃_A(Y₂)‖_HS ≤ ‖Y₁ - Y₂‖₂`. -/
theorem normReconMatrixA_hs_lipschitz {dA dB : ℝ} (hdB : 1 < dB) (Y₁ Y₂ : Fin 10 → ℝ) :
    hsNorm4 (normReconMatrixA dA dB Y₁ - normReconMatrixA dA dB Y₂) ≤ l2Norm10 (Y₁ - Y₂) := by
  have hCA : 0 < lipConstA dA dB := lipConstA_pos hdB
  have hdiff : normReconMatrixA dA dB Y₁ - normReconMatrixA dA dB Y₂ =
      unSvec4 ((lipConstA dA dB)⁻¹ • (B_map_A dA dB *ᵥ (Y₁ - Y₂))) := by
    simp only [normReconMatrixA, reconMatrixA, ← smul_sub, ← unSvec4_sub, ← unSvec4_smul]
    congr 2
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  rw [hdiff, ← svec4_l2Norm_eq_hsNorm (unSvec4_isHermitian _), svec4_unSvec4, l2Norm10_smul,
    abs_of_pos (inv_pos.mpr hCA)]
  have hmul := opNorm10_mulVec_le (B_map_A dA dB) (Y₁ - Y₂)
  calc (lipConstA dA dB)⁻¹ * l2Norm10 (B_map_A dA dB *ᵥ (Y₁ - Y₂))
      ≤ (lipConstA dA dB)⁻¹ * (lipConstA dA dB * l2Norm10 (Y₁ - Y₂)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hCA.le)
    _ = l2Norm10 (Y₁ - Y₂) := by rw [← mul_assoc, inv_mul_cancel₀ hCA.ne', one_mul]

/-- **Eq. (4.5) 1-Lipschitz Hilbert–Schmidt perturbation for `M̃_B`**:
`‖M̃_B(Y₁) - M̃_B(Y₂)‖_HS ≤ ‖Y₁ - Y₂‖₂`. -/
theorem normReconMatrixB_hs_lipschitz {dA dB : ℝ} (hdA : 1 < dA) (Y₁ Y₂ : Fin 10 → ℝ) :
    hsNorm4 (normReconMatrixB dA dB Y₁ - normReconMatrixB dA dB Y₂) ≤ l2Norm10 (Y₁ - Y₂) := by
  have hCB : 0 < lipConstB dA dB := lipConstB_pos hdA
  have hdiff : normReconMatrixB dA dB Y₁ - normReconMatrixB dA dB Y₂ =
      unSvec4 ((lipConstB dA dB)⁻¹ • (B_map_B dA dB *ᵥ (Y₁ - Y₂))) := by
    simp only [normReconMatrixB, reconMatrixB, ← smul_sub, ← unSvec4_sub, ← unSvec4_smul]
    congr 2
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  rw [hdiff, ← svec4_l2Norm_eq_hsNorm (unSvec4_isHermitian _), svec4_unSvec4, l2Norm10_smul,
    abs_of_pos (inv_pos.mpr hCB)]
  have hmul := opNorm10_mulVec_le (B_map_B dA dB) (Y₁ - Y₂)
  calc (lipConstB dA dB)⁻¹ * l2Norm10 (B_map_B dA dB *ᵥ (Y₁ - Y₂))
      ≤ (lipConstB dA dB)⁻¹ * (lipConstB dA dB * l2Norm10 (Y₁ - Y₂)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hCB.le)
    _ = l2Norm10 (Y₁ - Y₂) := by rw [← mul_assoc, inv_mul_cancel₀ hCB.ne', one_mul]

/-- **Eq. (4.6) exact rescaling and sign preservation**:
`Ẽ(Y) = min(λ_min(M̄_A(Y)) / C_A, λ_min(M̄_B(Y)) / C_B)`, preserving strict negativity and
nonnegativity of `E`. -/
theorem normCertificateE_sign_preserving {dA dB : ℝ} (hdA : 1 < dA) (hdB : 1 < dB)
    (Y : Fin 10 → ℝ) :
    let eA := minEig4 (reconMatrixA_isHermitian dA dB Y)
    let eB := minEig4 (reconMatrixB_isHermitian dA dB Y)
    normCertificateE dA dB Y = min (eA / lipConstA dA dB) (eB / lipConstB dA dB) ∧
    (normCertificateE dA dB Y < 0 ↔ min eA eB < 0) ∧
    (0 ≤ normCertificateE dA dB Y ↔ 0 ≤ min eA eB) := by
  have hCA : 0 < lipConstA dA dB := lipConstA_pos hdB
  have hCB : 0 < lipConstB dA dB := lipConstB_pos hdA
  have hA : minEig4 (normReconMatrixA_isHermitian dA dB Y) =
      minEig4 (reconMatrixA_isHermitian dA dB Y) / lipConstA dA dB := by
    change minEig4 (isHermitian_smul_real (lipConstA dA dB)⁻¹ (reconMatrixA_isHermitian dA dB Y)) = _
    rw [minEig4_smul_pos (inv_pos.mpr hCA), div_eq_inv_mul]
  have hB : minEig4 (normReconMatrixB_isHermitian dA dB Y) =
      minEig4 (reconMatrixB_isHermitian dA dB Y) / lipConstB dA dB := by
    change minEig4 (isHermitian_smul_real (lipConstB dA dB)⁻¹ (reconMatrixB_isHermitian dA dB Y)) = _
    rw [minEig4_smul_pos (inv_pos.mpr hCB), div_eq_inv_mul]
  have hEq : normCertificateE dA dB Y =
      min (minEig4 (reconMatrixA_isHermitian dA dB Y) / lipConstA dA dB)
          (minEig4 (reconMatrixB_isHermitian dA dB Y) / lipConstB dA dB) := by
    unfold normCertificateE; rw [hA, hB]
  have hdiv_neg : ∀ x c : ℝ, 0 < c → (x / c < 0 ↔ x < 0) := fun x c hc =>
    ⟨fun h => by have := (div_lt_iff₀ hc).mp h; linarith, fun h => div_neg_of_neg_of_pos h hc⟩
  have hdiv_nn : ∀ x c : ℝ, 0 < c → (0 ≤ x / c ↔ 0 ≤ x) := fun x c hc =>
    ⟨fun h => by have := (le_div_iff₀ hc).mp h; linarith, fun h => div_nonneg h hc.le⟩
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq, min_lt_iff, min_lt_iff, hdiv_neg _ _ hCA, hdiv_neg _ _ hCB]
  · rw [hEq, le_min_iff, le_min_iff, hdiv_nn _ _ hCA, hdiv_nn _ _ hCB]

/-- **Exact bridge between `normCertificateE` and `certificateE ρ`** under local 3-design
moments: `normCertificateE dA dB Y ≥ 0` on every separable state, so `normCertificateE < 0`
certifies entanglement. -/
theorem normCertificateE_eq_on_haar {G : Type} [Fintype G] {dA dB : ℕ}
    (hdA : 2 ≤ dA) (hdB : 2 ≤ dB)
    {μU : FinDist G}
    {uA : G → Matrix.unitaryGroup (Fin dA) ℂ} {uB : G → Matrix.unitaryGroup (Fin dB) ℂ}
    (hHaar : HasLocalHaar3rdMoments μU uA uB)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1) :
    let Y := ensembleClassProb μU uA uB ρ
    reconMatrixA dA dB Y = symMomentMatrixA ρ ∧
    reconMatrixB dA dB Y = (symMomentMatrixB ρ).submatrix swap12 swap12 ∧
    (IsSeparable ρ → 0 ≤ normCertificateE dA dB Y) ∧
    (normCertificateE dA dB Y < 0 → ¬ IsSeparable ρ) := by
  dsimp only
  have hdA1 : (1 : ℝ) < (dA : ℝ) := by exact_mod_cast (by omega : 1 < dA)
  have hdB1 : (1 : ℝ) < (dB : ℝ) := by exact_mod_cast (by omega : 1 < dB)
  have hrec := local_third_order_reconstruction (by omega) (by omega) hHaar hρ hTr
  have hMA : reconMatrixA dA dB (ensembleClassProb μU uA uB ρ) = symMomentMatrixA ρ := by
    unfold reconMatrixA
    rw [← hrec.2.2.1, unSvec4_svec4 (symMomentMatrixA_isHermitian ρ)]
  have hMB : reconMatrixB dA dB (ensembleClassProb μU uA uB ρ) =
      (symMomentMatrixB ρ).submatrix swap12 swap12 := by
    unfold reconMatrixB
    have hHermB : ((symMomentMatrixB ρ).submatrix swap12 swap12).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      have := congr_fun (congr_fun (symMomentMatrixB_isHermitian ρ) (swap12 i)) (swap12 j)
      simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
    rw [← hrec.2.2.2.1, unSvec4_svec4 hHermB]
  have hsign := normCertificateE_sign_preserving hdA1 hdB1 (ensembleClassProb μU uA uB ρ)
  have heigA : minEig4 (reconMatrixA_isHermitian dA dB (ensembleClassProb μU uA uB ρ)) =
      minEig4 (symMomentMatrixA_isHermitian ρ) := by
    congr 1
  have heigB : minEig4 (reconMatrixB_isHermitian dA dB (ensembleClassProb μU uA uB ρ)) =
      minEig4 (symMomentMatrixB_isHermitian ρ) := by
    have hsub := minEig4_submatrix_equiv swap12 (symMomentMatrixB_isHermitian ρ)
    have hcong : minEig4 (reconMatrixB_isHermitian dA dB (ensembleClassProb μU uA uB ρ)) =
        minEig4 (by
          rw [Matrix.IsHermitian]; ext i j
          have := congr_fun (congr_fun (symMomentMatrixB_isHermitian ρ) (swap12 i)) (swap12 j)
          simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this :
          ((symMomentMatrixB ρ).submatrix swap12 swap12).IsHermitian) := by
      congr 1
    exact hcong.trans hsub
  have hsep : IsSeparable ρ → 0 ≤ normCertificateE dA dB (ensembleClassProb μU uA uB ρ) := by
    intro hs
    rw [hsign.2.2, heigA, heigB]
    exact (certificateE_soundness.1 hs)
  refine ⟨hMA, hMB, hsep, fun hneg hs => absurd (hsep hs) (not_le.mpr hneg)⟩

/-- **Eq. (4.13) deterministic spectral error bound**:
`|Ẽ(Y₁) - Ẽ(Y₂)| ≤ ‖Y₁ - Y₂‖₂` for all `dA, dB > 1` and all `Y₁, Y₂ ∈ ℝ¹⁰`. -/
theorem normCertificateE_lipschitz {dA dB : ℝ} (hdA : 1 < dA) (hdB : 1 < dB)
    (Y₁ Y₂ : Fin 10 → ℝ) :
    |normCertificateE dA dB Y₁ - normCertificateE dA dB Y₂| ≤ l2Norm10 (Y₁ - Y₂) := by
  have hA : |minEig4 (normReconMatrixA_isHermitian dA dB Y₁) -
      minEig4 (normReconMatrixA_isHermitian dA dB Y₂)| ≤ l2Norm10 (Y₁ - Y₂) :=
    (minEig4_weyl_hs _ _).trans (normReconMatrixA_hs_lipschitz hdB Y₁ Y₂)
  have hB : |minEig4 (normReconMatrixB_isHermitian dA dB Y₁) -
      minEig4 (normReconMatrixB_isHermitian dA dB Y₂)| ≤ l2Norm10 (Y₁ - Y₂) :=
    (minEig4_weyl_hs _ _).trans (normReconMatrixB_hs_lipschitz hdA Y₁ Y₂)
  have hmin : ∀ a₁ b₁ a₂ b₂ r : ℝ, |a₁ - a₂| ≤ r → |b₁ - b₂| ≤ r →
      |min a₁ b₁ - min a₂ b₂| ≤ r := by
    intro a₁ b₁ a₂ b₂ r ha hb
    rw [abs_le] at ha hb ⊢
    constructor
    · rcases le_total a₁ b₁ with h | h
      · rw [min_eq_left h]; linarith [min_le_left a₂ b₂]
      · rw [min_eq_right h]; linarith [min_le_right a₂ b₂]
    · rcases le_total a₂ b₂ with h | h
      · rw [min_eq_left h]; linarith [min_le_left a₁ b₁]
      · rw [min_eq_right h]; linarith [min_le_right a₁ b₁]
  exact hmin _ _ _ _ _ hA hB

end NormsAndSpectrum

/-! ## Section 2: Appendix C Variance Bounds, Law of Total Variance, and Chebyshev Bounds (`c007`) -/

section VarianceAndChebyshev

/-- Helper: second-moment expansion `Var(f) = E[f²] - E[f]²`. -/
theorem finDist_variance_eq_expect_sq_sub {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    p.variance f = p.expect (fun x => f x ^ 2) - p.expect f ^ 2 := by
  unfold FinDist.variance FinDist.expect
  have hexp : ∀ m : ℝ, ∑ x : X, p.prob x * (f x - m) ^ 2 =
      (∑ x : X, p.prob x * f x ^ 2) - 2 * m * (∑ x : X, p.prob x * f x) +
        m ^ 2 * (∑ x : X, p.prob x) := fun m => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hexp (∑ y : X, p.prob y * f y), p.sum_one]
  ring

/-- **Appendix C Proposition 1 (Popoviciu / Bernoulli variance bound, Eqs. (C1)–(C3))**:
If `0 ≤ f x ≤ 1` for all `x`, then `Var(f) ≤ E[f](1 - E[f]) ≤ 1/4`, with equality `Var(f) = 1/4`
if and only if `E[f] = 1/2` and `f` takes values in `{0, 1}` on the support of `p`. -/
theorem popoviciu_unit_interval {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    p.variance f ≤ p.expect f * (1 - p.expect f) ∧
    p.expect f * (1 - p.expect f) ≤ 1 / 4 ∧
    (p.variance f = 1 / 4 ↔
      p.expect f = 1 / 2 ∧ ∀ x, p.prob x ≠ 0 → f x = 0 ∨ f x = 1) := by
  have hsq : ∀ x, f x ^ 2 ≤ f x := fun x => by
    have ⟨h0, h1⟩ := hf x; nlinarith
  have hgap : p.expect f * (1 - p.expect f) - p.variance f =
      ∑ x : X, p.prob x * (f x * (1 - f x)) := by
    rw [finDist_variance_eq_expect_sq_sub]
    unfold FinDist.expect
    have hsum : ∑ x : X, p.prob x * (f x * (1 - f x)) =
        (∑ x : X, p.prob x * f x) - ∑ x : X, p.prob x * f x ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]; ring
  have hnn : 0 ≤ ∑ x : X, p.prob x * (f x * (1 - f x)) :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (p.nonneg x) (mul_nonneg (hf x).1 (sub_nonneg.mpr (hf x).2))
  have h1 : p.variance f ≤ p.expect f * (1 - p.expect f) := by linarith
  have h2 : p.expect f * (1 - p.expect f) ≤ 1 / 4 := by
    have : 0 ≤ (p.expect f - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  refine ⟨h1, h2, ?_⟩
  constructor
  · intro heq
    have hmean : p.expect f = 1 / 2 := by
      have : (p.expect f - 1 / 2) ^ 2 ≤ 0 := by linarith
      nlinarith
    have hsum0 : ∑ x : X, p.prob x * (f x * (1 - f x)) = 0 := by linarith
    refine ⟨hmean, fun x hx => ?_⟩
    have hterm0 : p.prob x * (f x * (1 - f x)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg (p.nonneg y) (mul_nonneg (hf y).1 (sub_nonneg.mpr (hf y).2))).mp
        hsum0 x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hterm0 with hp0 | hf0
    · exact absurd hp0 hx
    · rcases mul_eq_zero.mp hf0 with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (by linarith)
  · rintro ⟨hmean, hbin⟩
    have hsum0 : ∑ x : X, p.prob x * (f x * (1 - f x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : p.prob x = 0
      · simp [hx]
      · rcases hbin x hx with h0 | h1'
        · simp [h0]
        · simp [h1']
    rw [hmean] at hgap
    linarith

/-- **Sharp simplex sum-of-variances bound (Eq. (D2))**: for ANY simplex-valued random vector
`Z : X → Fin 10 → ℝ`, `∑_μ Var(Z_μ) ≤ 1 - ∑_μ E[Z_μ]² ≤ 1`. -/
theorem simplex_sum_variance_le_one {X : Type*} [Fintype X] (p : FinDist X)
    (Z : X → Fin 10 → ℝ)
    (hZ0 : ∀ x μ, 0 ≤ Z x μ) (hZ1 : ∀ x, ∑ μ : Fin 10, Z x μ = 1) :
    ∑ μ : Fin 10, p.variance (fun x => Z x μ) ≤ 1 - ∑ μ : Fin 10, p.expect (fun x => Z x μ) ^ 2 ∧
    ∑ μ : Fin 10, p.variance (fun x => Z x μ) ≤ 1 := by
  have hle1 : ∀ x μ, Z x μ ≤ 1 := fun x μ => by
    have h := Finset.single_le_sum (f := fun ν => Z x ν) (fun ν _ => hZ0 x ν) (Finset.mem_univ μ)
    linarith [hZ1 x]
  have hsum_var : ∑ μ : Fin 10, p.variance (fun x => Z x μ) =
      p.expect (fun x => ∑ μ : Fin 10, Z x μ ^ 2) -
        ∑ μ : Fin 10, p.expect (fun x => Z x μ) ^ 2 := by
    simp_rw [finDist_variance_eq_expect_sq_sub, Finset.sum_sub_distrib]
    congr 1
    unfold FinDist.expect
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hexp_le : p.expect (fun x => ∑ μ : Fin 10, Z x μ ^ 2) ≤ 1 := by
    unfold FinDist.expect
    calc ∑ x : X, p.prob x * ∑ μ : Fin 10, Z x μ ^ 2
        ≤ ∑ x : X, p.prob x * ∑ μ : Fin 10, Z x μ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg x)
          refine Finset.sum_le_sum fun μ _ => ?_
          nlinarith [hZ0 x μ, hle1 x μ]
      _ = ∑ x : X, p.prob x * 1 := Finset.sum_congr rfl fun x _ => by rw [hZ1 x]
      _ = 1 := by simp [p.sum_one]
  have h1 : ∑ μ : Fin 10, p.variance (fun x => Z x μ) ≤
      1 - ∑ μ : Fin 10, p.expect (fun x => Z x μ) ^ 2 := by linarith
  have hsq_nn : 0 ≤ ∑ μ : Fin 10, p.expect (fun x => Z x μ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨h1, by linarith⟩

/-- **Law of Total Variance** for the hierarchical single-setting distribution (Eqs. (4.14)–(4.21)):
`Var(Ŷ_{NS}) = Var_U(Y(U)) + E_U[Var(Ŷ_{NS} | U)]`. -/
theorem law_of_total_variance_singleSetting {G : Type} [Fintype G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NS : ℕ} (hNS : 3 ≤ NS) (μ : Fin 10) :
    (singleSettingLaw μU uA uB hρ hTr NS).variance (fun w => settingEst NS w.2 μ) =
      μU.variance (fun g => condClassProb (uA g) (uB g) ρ μ) +
      μU.expect (fun g =>
        (iidLaw (localOutcomeDist (uA g) (uB g) hρ hTr) NS).variance
          (fun shots => settingEst NS shots μ)) := by
  have hmean_single : (singleSettingLaw μU uA uB hρ hTr NS).expect (fun w => settingEst NS w.2 μ) =
      μU.expect (fun g => condClassProb (uA g) (uB g) ρ μ) := by
    unfold FinDist.expect singleSettingLaw
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact settingEst_cond_unbiased hNS (uA g) (uB g) hρ hTr μ
  rw [finDist_variance_eq_expect_sq_sub, finDist_variance_eq_expect_sq_sub, hmean_single]
  have hcond_var : ∀ g : G,
      (iidLaw (localOutcomeDist (uA g) (uB g) hρ hTr) NS).variance
        (fun shots => settingEst NS shots μ) =
      (iidLaw (localOutcomeDist (uA g) (uB g) hρ hTr) NS).expect
        (fun shots => settingEst NS shots μ ^ 2) -
      condClassProb (uA g) (uB g) ρ μ ^ 2 := fun g => by
    rw [finDist_variance_eq_expect_sq_sub, settingEst_cond_unbiased hNS (uA g) (uB g) hρ hTr μ]
  simp_rw [hcond_var]
  have htot_sq : (singleSettingLaw μU uA uB hρ hTr NS).expect
      (fun w => settingEst NS w.2 μ ^ 2) =
      μU.expect (fun g =>
        (iidLaw (localOutcomeDist (uA g) (uB g) hρ hTr) NS).expect
          (fun shots => settingEst NS shots μ ^ 2)) := by
    unfold FinDist.expect singleSettingLaw
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [htot_sq]
  have hsplit : μU.expect (fun g =>
      (iidLaw (localOutcomeDist (uA g) (uB g) hρ hTr) NS).expect
        (fun shots => settingEst NS shots μ ^ 2) - condClassProb (uA g) (uB g) ρ μ ^ 2) =
      μU.expect (fun g =>
        (iidLaw (localOutcomeDist (uA g) (uB g) hρ hTr) NS).expect
          (fun shots => settingEst NS shots μ ^ 2)) -
      μU.expect (fun g => condClassProb (uA g) (uB g) ρ μ ^ 2) := by
    simp only [FinDist.expect]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hsplit]
  ring

/-- **Exact trace-covariance & MSE bounds (Eq. (4.24) and Eq. (D2))**:
For `NU ≥ 1` and `NS ≥ 3`:
1. `E[‖Ŷ_{NU, NS} - Y‖₂²] = ∑_μ Var(Ŷ_μ)`;
2. Sharp simplex bound (Eq. (D2)): `E[‖Ŷ_{NU, NS} - Y‖₂²] ≤ 1 / NU`;
3. Componentwise Popoviciu / Law-of-Total-Variance bound (Eq. (4.24)): `≤ 5 / NU`. -/
theorem globalEst_mse_bounds {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NU NS : ℕ} (hNU : 1 ≤ NU) (hNS : 3 ≤ NS) :
    let law := globalExpLaw μU uA uB hρ hTr NU NS
    let Y := ensembleClassProb μU uA uB ρ
    law.expect (fun W => l2Norm10 (globalEst NU NS W - Y) ^ 2) =
      ∑ μ : Fin 10, law.variance (fun W => globalEst NU NS W μ) ∧
    law.expect (fun W => l2Norm10 (globalEst NU NS W - Y) ^ 2) ≤ (NU : ℝ)⁻¹ ∧
    law.expect (fun W => l2Norm10 (globalEst NU NS W - Y) ^ 2) ≤ 5 / (NU : ℝ) := by
  dsimp only
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hNU_ne : (NU : ℝ) ≠ 0 := hNU_pos.ne'
  have hEq : (globalExpLaw μU uA uB hρ hTr NU NS).expect
      (fun W => l2Norm10 (globalEst NU NS W - ensembleClassProb μU uA uB ρ) ^ 2) =
      ∑ μ : Fin 10, (globalExpLaw μU uA uB hρ hTr NU NS).variance
        (fun W => globalEst NU NS W μ) := by
    simp_rw [l2Norm10_sq]
    have hmean : ∀ μ : Fin 10,
        (globalExpLaw μU uA uB hρ hTr NU NS).expect (fun W => globalEst NU NS W μ) =
          ensembleClassProb μU uA uB ρ μ :=
      fun μ => globalEst_unbiased μU uA uB hρ hTr hNU hNS μ
    unfold FinDist.variance
    simp_rw [hmean, Pi.sub_apply]
    unfold FinDist.expect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => Finset.mul_sum _ _ _
  have hvar_comp : ∀ μ : Fin 10,
      (globalExpLaw μU uA uB hρ hTr NU NS).variance (fun W => globalEst NU NS W μ) =
        (NU : ℝ)⁻¹ * (singleSettingLaw μU uA uB hρ hTr NS).variance
          (fun w => settingEst NS w.2 μ) := by
    intro μ
    have hwg : (fun W : Fin NU → G × (Fin NS → Fin dA × Fin dB) => globalEst NU NS W μ) =
        weightedSampleSum (fun _ : Fin NU => (NU : ℝ)⁻¹) (fun _ w => settingEst NS w.2 μ) := by
      funext W; simp [globalEst, weightedSampleSum, Finset.mul_sum]
    rw [hwg]
    unfold globalExpLaw
    rw [independent_weighted_variance]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hD2 : ∑ μ : Fin 10, (singleSettingLaw μU uA uB hρ hTr NS).variance
      (fun w => settingEst NS w.2 μ) ≤ 1 :=
    (simplex_sum_variance_le_one (singleSettingLaw μU uA uB hρ hTr NS)
      (fun w => settingEst NS w.2)
      (fun w => (settingEst_in_simplex hNS w.2).1)
      (fun w => (settingEst_in_simplex hNS w.2).2)).2
  have hle_inv : (globalExpLaw μU uA uB hρ hTr NU NS).expect
      (fun W => l2Norm10 (globalEst NU NS W - ensembleClassProb μU uA uB ρ) ^ 2) ≤
      (NU : ℝ)⁻¹ := by
    rw [hEq]
    simp_rw [hvar_comp, ← Finset.mul_sum]
    calc (NU : ℝ)⁻¹ * ∑ μ : Fin 10,
            (singleSettingLaw μU uA uB hρ hTr NS).variance (fun w => settingEst NS w.2 μ)
        ≤ (NU : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hD2 (inv_nonneg.mpr hNU_pos.le)
      _ = (NU : ℝ)⁻¹ := mul_one _
  have hle_five : (NU : ℝ)⁻¹ ≤ 5 / (NU : ℝ) := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hNU_pos.le
  exact ⟨hEq, hle_inv, hle_inv.trans hle_five⟩

/-- **Chebyshev tail bound for `‖Ŷ - Y‖₂` (Eq. (4.25) and Eq. (D2))**:
`P(‖Ŷ - Y‖₂ ≥ ε) ≤ 1 / (NU ε²) ≤ 5 / (NU ε²)`. -/
theorem globalEst_chebyshev_l2 {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NU NS : ℕ} (hNU : 1 ≤ NU) (hNS : 3 ≤ NS) {ε : ℝ} (hε : 0 < ε) :
    let law := globalExpLaw μU uA uB hρ hTr NU NS
    let Y := ensembleClassProb μU uA uB ρ
    eventProb law (fun W => ε ≤ l2Norm10 (globalEst NU NS W - Y)) ≤
      1 / ((NU : ℝ) * ε ^ 2) ∧
    eventProb law (fun W => ε ≤ l2Norm10 (globalEst NU NS W - Y)) ≤
      5 / ((NU : ℝ) * ε ^ 2) := by
  dsimp only
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hmono : eventProb (globalExpLaw μU uA uB hρ hTr NU NS)
      (fun W => ε ≤ l2Norm10 (globalEst NU NS W - ensembleClassProb μU uA uB ρ)) ≤
      eventProb (globalExpLaw μU uA uB hρ hTr NU NS)
      (fun W => ε ^ 2 ≤ l2Norm10 (globalEst NU NS W - ensembleClassProb μU uA uB ρ) ^ 2) :=
    eventProb_mono _ fun W hW => by nlinarith [l2Norm10_nonneg (globalEst NU NS W - ensembleClassProb μU uA uB ρ)]
  have hmarkov := finDist_markov (globalExpLaw μU uA uB hρ hTr NU NS)
    (fun W => l2Norm10 (globalEst NU NS W - ensembleClassProb μU uA uB ρ) ^ 2)
    (fun _ => sq_nonneg _) hε2
  have hmse := (globalEst_mse_bounds μU uA uB hρ hTr hNU hNS).2.1
  have h1 : eventProb (globalExpLaw μU uA uB hρ hTr NU NS)
      (fun W => ε ≤ l2Norm10 (globalEst NU NS W - ensembleClassProb μU uA uB ρ)) ≤
      1 / ((NU : ℝ) * ε ^ 2) := by
    calc _ ≤ (globalExpLaw μU uA uB hρ hTr NU NS).expect
              (fun W => l2Norm10 (globalEst NU NS W - ensembleClassProb μU uA uB ρ) ^ 2) / ε ^ 2 :=
          hmono.trans hmarkov
      _ ≤ (NU : ℝ)⁻¹ / ε ^ 2 := div_le_div_of_nonneg_right hmse hε2.le
      _ = 1 / ((NU : ℝ) * ε ^ 2) := by rw [inv_eq_one_div, div_div]
  refine ⟨h1, h1.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩

/-- **Chebyshev finite-sample complexity (Eq. (4.26))**: with `NS = 3` (`N_tot = 3 NU`),
whenever `N_tot ≥ 15 / (ε² δ)` (in fact already `N_tot ≥ 3 / (ε² δ)` suffices!), the normalized
certificate error `|Ễ - Ẽ|` exceeds `ε` with probability at most `δ`. -/
theorem chebyshev_sample_complexity_eq426 {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (hdA : 2 ≤ dA) (hdB : 2 ≤ dB)
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NU : ℕ} (hNU : 1 ≤ NU) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hNtot : 15 / (ε ^ 2 * δ) ≤ (3 * NU : ℝ)) :
    let law := globalExpLaw μU uA uB hρ hTr NU 3
    let Y := ensembleClassProb μU uA uB ρ
    eventProb law (fun W => ε ≤ |normCertificateE dA dB (globalEst NU 3 W) -
      normCertificateE dA dB Y|) ≤ δ := by
  dsimp only
  have hdA1 : (1 : ℝ) < (dA : ℝ) := by exact_mod_cast (by omega : 1 < dA)
  have hdB1 : (1 : ℝ) < (dB : ℝ) := by exact_mod_cast (by omega : 1 < dB)
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hmono : eventProb (globalExpLaw μU uA uB hρ hTr NU 3)
      (fun W => ε ≤ |normCertificateE dA dB (globalEst NU 3 W) -
        normCertificateE dA dB (ensembleClassProb μU uA uB ρ)|) ≤
      eventProb (globalExpLaw μU uA uB hρ hTr NU 3)
      (fun W => ε ≤ l2Norm10 (globalEst NU 3 W - ensembleClassProb μU uA uB ρ)) :=
    eventProb_mono _ fun W hW => hW.trans (normCertificateE_lipschitz hdA1 hdB1 _ _)
  have hcheb := (globalEst_chebyshev_l2 μU uA uB hρ hTr (NS := 3) hNU (le_refl 3) hε).2
  have hbound : 5 / ((NU : ℝ) * ε ^ 2) ≤ δ := by
    have h1 : 15 ≤ (3 * (NU : ℝ)) * (ε ^ 2 * δ) := by
      exact (div_le_iff₀ (by positivity : 0 < ε ^ 2 * δ)).mp hNtot
    rw [div_le_iff₀ (by positivity : 0 < (NU : ℝ) * ε ^ 2)]
    linarith
  exact (hmono.trans hcheb).trans hbound

/-- **Chebyshev observed-data entanglement certificate (Eq. (4.27))**:
On ANY separable state `ρ` under a local 3-design, with `NS = 3` and `N_tot = 3 NU ≥ 15 / (2 δ τ²)`
for a decision threshold `τ > 0`, the false-positive probability `P(Ễ ≤ -τ)` is at most
`(2 / 5) δ ≤ δ` (validating Eq. (4.27) via the sharp simplex bound Eq. (D2)!). -/
theorem chebyshev_observed_certificate_eq427 {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (hdA : 2 ≤ dA) (hdB : 2 ≤ dB)
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    (hHaar : HasLocalHaar3rdMoments μU uA uB)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hsep : IsSeparable ρ) (hTr : ρ.trace = 1)
    {NU : ℕ} (hNU : 1 ≤ NU) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hNtot : 15 / (2 * δ * τ ^ 2) ≤ (3 * NU : ℝ)) :
    let law := globalExpLaw μU uA uB hsep.posSemidef hTr NU 3
    eventProb law (fun W => normCertificateE dA dB (globalEst NU 3 W) ≤ -τ) ≤ (2 / 5) * δ ∧
    eventProb law (fun W => normCertificateE dA dB (globalEst NU 3 W) ≤ -τ) ≤ δ := by
  dsimp only
  have hdA1 : (1 : ℝ) < (dA : ℝ) := by exact_mod_cast (by omega : 1 < dA)
  have hdB1 : (1 : ℝ) < (dB : ℝ) := by exact_mod_cast (by omega : 1 < dB)
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hE_nn : 0 ≤ normCertificateE dA dB (ensembleClassProb μU uA uB ρ) :=
    (normCertificateE_eq_on_haar hdA hdB hHaar hsep.posSemidef hTr).2.2.1 hsep
  have hmono : eventProb (globalExpLaw μU uA uB hsep.posSemidef hTr NU 3)
      (fun W => normCertificateE dA dB (globalEst NU 3 W) ≤ -τ) ≤
      eventProb (globalExpLaw μU uA uB hsep.posSemidef hTr NU 3)
      (fun W => τ ≤ l2Norm10 (globalEst NU 3 W - ensembleClassProb μU uA uB ρ)) := by
    refine eventProb_mono _ fun W hW => ?_
    have hdev : τ ≤ |normCertificateE dA dB (globalEst NU 3 W) -
        normCertificateE dA dB (ensembleClassProb μU uA uB ρ)| := by
      have : τ ≤ -(normCertificateE dA dB (globalEst NU 3 W) -
          normCertificateE dA dB (ensembleClassProb μU uA uB ρ)) := by linarith
      exact this.trans (neg_le_abs _)
    exact hdev.trans (normCertificateE_lipschitz hdA1 hdB1 _ _)
  have hcheb := (globalEst_chebyshev_l2 μU uA uB hsep.posSemidef hTr (NS := 3) hNU (le_refl 3) hτ).1
  have hbound : 1 / ((NU : ℝ) * τ ^ 2) ≤ (2 / 5) * δ := by
    have h1 : 15 ≤ (3 * (NU : ℝ)) * (2 * δ * τ ^ 2) :=
      (div_le_iff₀ (by positivity : 0 < 2 * δ * τ ^ 2)).mp hNtot
    rw [div_le_iff₀ (by positivity : 0 < (NU : ℝ) * τ ^ 2)]
    linarith
  have hres := (hmono.trans hcheb).trans hbound
  exact ⟨hres, hres.trans (by linarith)⟩

end VarianceAndChebyshev

/-! ## Section 3: Appendix D McDiarmid Exponential Concentration & Dimension-Independent Complexity -/

section McDiarmidConcentration

/-- **Simplex `ℓ₂`-diameter bound (Eq. (D3))**: any two points in the 10-dimensional probability
simplex have Euclidean distance at most `√2`. -/
theorem simplex_l2_diff_le_sqrt_two {u v : Fin 10 → ℝ}
    (hu0 : ∀ μ, 0 ≤ u μ) (hu1 : ∑ μ : Fin 10, u μ = 1)
    (hv0 : ∀ μ, 0 ≤ v μ) (hv1 : ∑ μ : Fin 10, v μ = 1) :
    l2Norm10 (u - v) ≤ Real.sqrt 2 := by
  have hu_le1 : ∀ μ, u μ ≤ 1 := fun μ => by
    linarith [Finset.single_le_sum (f := u) (fun ν _ => hu0 ν) (Finset.mem_univ μ), hu1]
  have hv_le1 : ∀ μ, v μ ≤ 1 := fun μ => by
    linarith [Finset.single_le_sum (f := v) (fun ν _ => hv0 ν) (Finset.mem_univ μ), hv1]
  have hsum_le : ∑ μ : Fin 10, (u - v) μ ^ 2 ≤ 2 := by
    calc ∑ μ : Fin 10, (u μ - v μ) ^ 2
        ≤ ∑ μ : Fin 10, (u μ ^ 2 + v μ ^ 2) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          nlinarith [mul_nonneg (hu0 μ) (hv0 μ)]
      _ ≤ ∑ μ : Fin 10, (u μ + v μ) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          nlinarith [hu0 μ, hu_le1 μ, hv0 μ, hv_le1 μ]
      _ = (∑ μ : Fin 10, u μ) + (∑ μ : Fin 10, v μ) := Finset.sum_add_distrib
      _ = 2 := by rw [hu1, hv1]; norm_num
  unfold l2Norm10
  exact Real.sqrt_le_sqrt hsum_le

/-- **Bounded-differences property (Eq. (D3))**: changing a single measurement setting `s`
changes `F(W) = ‖Ŷ_{NU, NS}(W) - Y‖₂` by at most `c_s = √2 / NU`. -/
theorem globalEst_err_bounded_diff {G : Type} {dA dB : ℕ} {NU NS : ℕ}
    (hNU : 1 ≤ NU) (hNS : 3 ≤ NS) (Y : Fin 10 → ℝ)
    (s : Fin NU) (W W' : Fin NU → G × (Fin NS → Fin dA × Fin dB))
    (hagree : ∀ j : Fin NU, j ≠ s → W j = W' j) :
    |l2Norm10 (globalEst NU NS W - Y) - l2Norm10 (globalEst NU NS W' - Y)| ≤
      Real.sqrt 2 / (NU : ℝ) := by
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hdiff : (globalEst NU NS W - Y) - (globalEst NU NS W' - Y) =
      (NU : ℝ)⁻¹ • (settingEst NS (W s).2 - settingEst NS (W' s).2) := by
    funext μ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, globalEst]
    have hsub : (NU : ℝ)⁻¹ * ∑ j : Fin NU, settingEst NS (W j).2 μ - Y μ -
        ((NU : ℝ)⁻¹ * ∑ j : Fin NU, settingEst NS (W' j).2 μ - Y μ) =
        (NU : ℝ)⁻¹ * ∑ j : Fin NU, (settingEst NS (W j).2 μ - settingEst NS (W' j).2 μ) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    congr 1
    refine Finset.sum_eq_single s (fun j _ hjs => ?_) (fun hs => absurd (Finset.mem_univ s) hs)
    rw [hagree j hjs, sub_self]
  calc |l2Norm10 (globalEst NU NS W - Y) - l2Norm10 (globalEst NU NS W' - Y)|
      ≤ l2Norm10 ((globalEst NU NS W - Y) - (globalEst NU NS W' - Y)) := abs_l2Norm10_sub_le _ _
    _ = (NU : ℝ)⁻¹ * l2Norm10 (settingEst NS (W s).2 - settingEst NS (W' s).2) := by
        rw [hdiff, l2Norm10_smul, abs_of_pos (inv_pos.mpr hNU_pos)]
    _ ≤ (NU : ℝ)⁻¹ * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left
          (simplex_l2_diff_le_sqrt_two
            (settingEst_in_simplex hNS (W s).2).1 (settingEst_in_simplex hNS (W s).2).2
            (settingEst_in_simplex hNS (W' s).2).1 (settingEst_in_simplex hNS (W' s).2).2)
          (inv_nonneg.mpr hNU_pos.le)
    _ = Real.sqrt 2 / (NU : ℝ) := by rw [div_eq_inv_mul]

/-- **Jensen / Cauchy–Schwarz expectation bound (Eq. (D2))**:
`E[‖Ŷ_{NU, NS} - Y‖₂] ≤ 1 / √NU`. -/
theorem globalEst_expect_l2_le_inv_sqrt {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NU NS : ℕ} (hNU : 1 ≤ NU) (hNS : 3 ≤ NS) :
    let law := globalExpLaw μU uA uB hρ hTr NU NS
    let Y := ensembleClassProb μU uA uB ρ
    law.expect (fun W => l2Norm10 (globalEst NU NS W - Y)) ≤ 1 / Real.sqrt (NU : ℝ) := by
  dsimp only
  set law := globalExpLaw μU uA uB hρ hTr NU NS
  set Y := ensembleClassProb μU uA uB ρ
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun W => Real.sqrt (law.prob W))
    (fun W => Real.sqrt (law.prob W) * l2Norm10 (globalEst NU NS W - Y))
  have hL : ∑ W, Real.sqrt (law.prob W) *
      (Real.sqrt (law.prob W) * l2Norm10 (globalEst NU NS W - Y)) =
      law.expect (fun W => l2Norm10 (globalEst NU NS W - Y)) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (law.nonneg W)]
  have hR1 : ∑ W, Real.sqrt (law.prob W) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (law.nonneg _)]
    exact law.sum_one
  have hR2 : ∑ W, (Real.sqrt (law.prob W) * l2Norm10 (globalEst NU NS W - Y)) ^ 2 =
      law.expect (fun W => l2Norm10 (globalEst NU NS W - Y) ^ 2) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [mul_pow, Real.sq_sqrt (law.nonneg W)]
  rw [hL, hR1, hR2, one_mul] at hcs
  have hmse := (globalEst_mse_bounds μU uA uB hρ hTr hNU hNS).2.1
  have hsq : law.expect (fun W => l2Norm10 (globalEst NU NS W - Y)) ^ 2 ≤
      (1 / Real.sqrt (NU : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hNU_pos.le, ← inv_eq_one_div]
    exact hcs.trans hmse
  have hexp_nn : 0 ≤ law.expect (fun W => l2Norm10 (globalEst NU NS W - Y)) :=
    Finset.sum_nonneg fun W _ => mul_nonneg (law.nonneg W) (l2Norm10_nonneg _)
  have hrhs_nn : 0 ≤ 1 / Real.sqrt (NU : ℝ) := by positivity
  nlinarith

/-- **Appendix D McDiarmid exponential tail bound (Eqs. (D4)–(D5))**:
For `NU ≥ 1`, `NS ≥ 3`, and `t > 0`,
1. `P(‖Ŷ - Y‖₂ ≥ E[‖Ŷ - Y‖₂] + t) ≤ exp(-NU · t²)`;
2. Hence for any `ε > 1 / √NU`, `P(‖Ŷ - Y‖₂ ≥ ε) ≤ exp(-NU · (ε - 1 / √NU)²)`. -/
theorem globalEst_mcdiarmid_tail {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NU NS : ℕ} (hNU : 1 ≤ NU) (hNS : 3 ≤ NS) :
    let law := globalExpLaw μU uA uB hρ hTr NU NS
    let Y := ensembleClassProb μU uA uB ρ
    let F := fun W => l2Norm10 (globalEst NU NS W - Y)
    (∀ t : ℝ, 0 < t →
      eventProb law (fun W => law.expect F + t ≤ F W) ≤ Real.exp (-(NU : ℝ) * t ^ 2)) ∧
    (∀ ε : ℝ, 1 / Real.sqrt (NU : ℝ) < ε →
      eventProb law (fun W => ε ≤ F W) ≤
        Real.exp (-(NU : ℝ) * (ε - 1 / Real.sqrt (NU : ℝ)) ^ 2)) := by
  dsimp only
  set law := globalExpLaw μU uA uB hρ hTr NU NS
  set Y := ensembleClassProb μU uA uB ρ
  set F := fun W => l2Norm10 (globalEst NU NS W - Y)
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hpart1 : ∀ t : ℝ, 0 < t →
      eventProb law (fun W => law.expect F + t ≤ F W) ≤ Real.exp (-(NU : ℝ) * t ^ 2) := by
    intro t ht
    let c : Fin NU → ℝ := fun _ => Real.sqrt 2 / (NU : ℝ)
    have hc : ∀ i : Fin NU, 0 ≤ c i := fun _ => by dsimp [c]; positivity
    have hsum_c : ∑ i : Fin NU, (c i) ^ 2 = 2 / (NU : ℝ) := by
      simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have hS_pos : 0 < ∑ i : Fin NU, (c i) ^ 2 := by rw [hsum_c]; positivity
    have hbd := (finite_product_bounded_differences_tail
      (G × (Fin NS → Fin dA × Fin dB)) NU
      (fun _ => singleSettingLaw μU uA uB hρ hTr NS) F c t hc hS_pos ht
      (fun s W W' hagree => globalEst_err_bounded_diff hNU hNS Y s W W' hagree)).1
    have hexp_eq : -2 * t ^ 2 / (∑ i : Fin NU, (c i) ^ 2) = -(NU : ℝ) * t ^ 2 := by
      rw [hsum_c]; field_simp
    rw [hexp_eq] at hbd
    exact hbd
  refine ⟨hpart1, fun ε hε => ?_⟩
  have hE := globalEst_expect_l2_le_inv_sqrt μU uA uB hρ hTr hNU hNS
  have ht : 0 < ε - 1 / Real.sqrt (NU : ℝ) := sub_pos.mpr hε
  have hmono : eventProb law (fun W => ε ≤ F W) ≤
      eventProb law (fun W => law.expect F + (ε - 1 / Real.sqrt (NU : ℝ)) ≤ F W) :=
    eventProb_mono _ fun W hW => by linarith
  exact hmono.trans (hpart1 (ε - 1 / Real.sqrt (NU : ℝ)) ht)

/-- **Main Finite-Sample Theorem (Eq. (4.30) & Eq. (D6))**:
For EVERY `dA, dB ≥ 2`, `ε > 0`, `0 < δ < 1`, `NU ≥ 1`, `NS = 3` (`N_tot = 3 NU`), if
`N_tot ≥ (3 / ε²) · (1 + √ln(1 / δ))²` (a threshold completely independent of `dA, dB`!), then
`P(|Ễ - Ẽ| ≥ ε) ≤ δ`. -/
theorem mcdiarmid_sample_complexity_eq430 {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (hdA : 2 ≤ dA) (hdB : 2 ≤ dB)
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NU : ℕ} (hNU : 1 ≤ NU) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hNtot : (3 / ε ^ 2) * (1 + Real.sqrt (Real.log (1 / δ))) ^ 2 ≤ (3 * NU : ℝ)) :
    let law := globalExpLaw μU uA uB hρ hTr NU 3
    let Y := ensembleClassProb μU uA uB ρ
    eventProb law (fun W => ε ≤ |normCertificateE dA dB (globalEst NU 3 W) -
      normCertificateE dA dB Y|) ≤ δ := by
  dsimp only
  have hdA1 : (1 : ℝ) < (dA : ℝ) := by exact_mod_cast (by omega : 1 < dA)
  have hdB1 : (1 : ℝ) < (dB : ℝ) := by exact_mod_cast (by omega : 1 < dB)
  have hNU_pos : (0 : ℝ) < (NU : ℝ) := by exact_mod_cast (by omega : 0 < NU)
  have hsqNU : 0 < Real.sqrt (NU : ℝ) := Real.sqrt_pos.mpr hNU_pos
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  have hsqlog_pos : 0 < Real.sqrt (Real.log (1 / δ)) := Real.sqrt_pos.mpr hlog_pos
  have hNU_ge : ((1 + Real.sqrt (Real.log (1 / δ))) / ε) ^ 2 ≤ (NU : ℝ) := by
    rw [div_pow]
    have : (1 + Real.sqrt (Real.log (1 / δ))) ^ 2 / ε ^ 2 ≤ (NU : ℝ) := by
      have h3 : (3 / ε ^ 2) * (1 + Real.sqrt (Real.log (1 / δ))) ^ 2 =
          3 * ((1 + Real.sqrt (Real.log (1 / δ))) ^ 2 / ε ^ 2) := by ring
      linarith
    exact this
  have hsqrt_ge : (1 + Real.sqrt (Real.log (1 / δ))) / ε ≤ Real.sqrt (NU : ℝ) := by
    have hnn : 0 ≤ (1 + Real.sqrt (Real.log (1 / δ))) / ε := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hNU_ge
  have hmul_ge : 1 + Real.sqrt (Real.log (1 / δ)) ≤ ε * Real.sqrt (NU : ℝ) := by
    have := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  have hε_gt : 1 / Real.sqrt (NU : ℝ) < ε := by
    rw [div_lt_iff₀ hsqNU]
    linarith
  have hdiff_ge : Real.sqrt (Real.log (1 / δ)) ≤
      Real.sqrt (NU : ℝ) * (ε - 1 / Real.sqrt (NU : ℝ)) := by
    have h1 : Real.sqrt (NU : ℝ) * (ε - 1 / Real.sqrt (NU : ℝ)) = ε * Real.sqrt (NU : ℝ) - 1 := by
      rw [mul_sub, mul_one_div_cancel hsqNU.ne', mul_comm]
    linarith
  have hexp_le : Real.exp (-(NU : ℝ) * (ε - 1 / Real.sqrt (NU : ℝ)) ^ 2) ≤ δ := by
    have hsq_ge : Real.log (1 / δ) ≤ (NU : ℝ) * (ε - 1 / Real.sqrt (NU : ℝ)) ^ 2 := by
      have hsq : Real.sqrt (Real.log (1 / δ)) ^ 2 ≤
          (Real.sqrt (NU : ℝ) * (ε - 1 / Real.sqrt (NU : ℝ))) ^ 2 := by
        nlinarith [hsqlog_pos]
      rw [Real.sq_sqrt hlog_pos.le, mul_pow, Real.sq_sqrt hNU_pos.le] at hsq
      exact hsq
    calc Real.exp (-(NU : ℝ) * (ε - 1 / Real.sqrt (NU : ℝ)) ^ 2)
        ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / δ), one_div, inv_inv]
  have hmono : eventProb (globalExpLaw μU uA uB hρ hTr NU 3)
      (fun W => ε ≤ |normCertificateE dA dB (globalEst NU 3 W) -
        normCertificateE dA dB (ensembleClassProb μU uA uB ρ)|) ≤
      eventProb (globalExpLaw μU uA uB hρ hTr NU 3)
      (fun W => ε ≤ l2Norm10 (globalEst NU 3 W - ensembleClassProb μU uA uB ρ)) :=
    eventProb_mono _ fun W hW => hW.trans (normCertificateE_lipschitz hdA1 hdB1 _ _)
  exact (hmono.trans ((globalEst_mcdiarmid_tail μU uA uB hρ hTr hNU (by omega)).2 ε hε_gt)).trans
    hexp_le

/-- **Observed-data exponential entanglement certificate (Eq. (4.31))**:
On ANY separable state `ρ` under a local 3-design, for any decision margin `τ > 0` and
`0 < δ < 1`, once `N_tot = 3 NU ≥ (3 / τ²) (1 + √ln(1 / δ))²`, the false-positive probability
`P(Ễ ≤ -τ)` is at most `δ`. -/
theorem mcdiarmid_observed_certificate_eq431 {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (hdA : 2 ≤ dA) (hdB : 2 ≤ dB)
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    (hHaar : HasLocalHaar3rdMoments μU uA uB)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hsep : IsSeparable ρ) (hTr : ρ.trace = 1)
    {NU : ℕ} (hNU : 1 ≤ NU) {τ δ : ℝ} (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hNtot : (3 / τ ^ 2) * (1 + Real.sqrt (Real.log (1 / δ))) ^ 2 ≤ (3 * NU : ℝ)) :
    let law := globalExpLaw μU uA uB hsep.posSemidef hTr NU 3
    eventProb law (fun W => normCertificateE dA dB (globalEst NU 3 W) ≤ -τ) ≤ δ := by
  dsimp only
  have hE_nn : 0 ≤ normCertificateE dA dB (ensembleClassProb μU uA uB ρ) :=
    (normCertificateE_eq_on_haar hdA hdB hHaar hsep.posSemidef hTr).2.2.1 hsep
  have hmono : eventProb (globalExpLaw μU uA uB hsep.posSemidef hTr NU 3)
      (fun W => normCertificateE dA dB (globalEst NU 3 W) ≤ -τ) ≤
      eventProb (globalExpLaw μU uA uB hsep.posSemidef hTr NU 3)
      (fun W => τ ≤ |normCertificateE dA dB (globalEst NU 3 W) -
        normCertificateE dA dB (ensembleClassProb μU uA uB ρ)|) := by
    refine eventProb_mono _ fun W hW => ?_
    have : τ ≤ -(normCertificateE dA dB (globalEst NU 3 W) -
        normCertificateE dA dB (ensembleClassProb μU uA uB ρ)) := by linarith
    exact this.trans (neg_le_abs _)
  exact hmono.trans (mcdiarmid_sample_complexity_eq430 hdA hdB μU uA uB hsep.posSemidef hTr
    hNU hτ hδ0 hδ1 hNtot)

end McDiarmidConcentration

/-! ## Section 4: Machine-Checked Confirmed Erratum `e002` (`c006`, `c007`, `c008`) -/

section ErratumE002

/-- Radicand `s(d) = 4 d⁴ + 4 d³ + 29 d² + 6 d + 41` of Eq. (5.1) / Eq. (B7). -/
def maxEntRadicand (d : ℝ) : ℝ :=
  4 * d ^ 4 + 4 * d ^ 3 + 29 * d ^ 2 + 6 * d + 41

/-- Analytic negative eigenvalue `λ_-(d)` of `M̄(|Φ_d⟩)` from Eq. (5.1) / Eq. (B7). -/
def lamMinusMaxEnt (d : ℝ) : ℝ :=
  (d - 1) * (2 * d ^ 2 - d + 5 - Real.sqrt (maxEntRadicand d)) / (4 * d ^ 2)

/-- Analytic positive eigenvalue `λ_+(d)` of `M̄(|Φ_d⟩)` from Eq. (B7). -/
def lamPlusMaxEnt (d : ℝ) : ℝ :=
  (d - 1) * (2 * d ^ 2 - d + 5 + Real.sqrt (maxEntRadicand d)) / (4 * d ^ 2)

/-- For every `d ≥ 2`, `-1/2 < lamMinusMaxEnt d < 0` (hence `|lamMinusMaxEnt d| < 1/2`). -/
theorem lamMinusMaxEnt_bounds {d : ℝ} (hd : 2 ≤ d) :
    -(1 / 2 : ℝ) < lamMinusMaxEnt d ∧ lamMinusMaxEnt d < 0 := by
  have hd_pos : 0 < d := by linarith
  have hdm1 : 0 < d - 1 := by linarith
  have h4d2 : 0 < 4 * d ^ 2 := by positivity
  have hrad_pos : 0 < maxEntRadicand d := by
    unfold maxEntRadicand; positivity
  have hsq_gt : (2 * d ^ 2 - d + 5) ^ 2 < Real.sqrt (maxEntRadicand d) ^ 2 := by
    rw [Real.sq_sqrt hrad_pos.le]
    unfold maxEntRadicand
    have hid : 4 * d ^ 4 + 4 * d ^ 3 + 29 * d ^ 2 + 6 * d + 41 - (2 * d ^ 2 - d + 5) ^ 2 =
        8 * (d + 1) * (d ^ 2 + 2) := by ring
    have hpos : 0 < 8 * (d + 1) * (d ^ 2 + 2) := by positivity
    linarith
  have hrt_gt : 2 * d ^ 2 - d + 5 < Real.sqrt (maxEntRadicand d) := by
    have hnn : 0 ≤ 2 * d ^ 2 - d + 5 := by nlinarith
    nlinarith [Real.sqrt_nonneg (maxEntRadicand d)]
  have hsq_lt : ((d - 1) * Real.sqrt (maxEntRadicand d)) ^ 2 <
      ((d - 1) * (2 * d ^ 2 - d + 5) + 2 * d ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    unfold maxEntRadicand
    have hid : ((d - 1) * (2 * d ^ 2 - d + 5) + 2 * d ^ 2) ^ 2 -
        (d - 1) ^ 2 * (4 * d ^ 4 + 4 * d ^ 3 + 29 * d ^ 2 + 6 * d + 41) =
        4 * ((d - 1) * (4 * d ^ 2 + d + 4) + d) := by ring
    have hpos : 0 < 4 * ((d - 1) * (4 * d ^ 2 + d + 4) + d) := by positivity
    linarith
  have hrt_lt : (d - 1) * Real.sqrt (maxEntRadicand d) <
      (d - 1) * (2 * d ^ 2 - d + 5) + 2 * d ^ 2 := by
    have hnn : 0 ≤ (d - 1) * (2 * d ^ 2 - d + 5) + 2 * d ^ 2 := by nlinarith
    nlinarith [mul_nonneg hdm1.le (Real.sqrt_nonneg (maxEntRadicand d))]
  constructor
  · unfold lamMinusMaxEnt
    rw [lt_div_iff₀ h4d2]
    linarith
  · unfold lamMinusMaxEnt
    rw [div_lt_iff₀ h4d2]
    nlinarith

/-- **Confirmed Erratum `e002` (Part 1 — concrete refutation at `d = 3`)**:
In App. B Eq. (B8), the paper sets `Ẽ(|Φ_d⟩) = λ_-(d) / λ_+(d)` instead of normalizing by
`C_A(d, d) = ‖B_{A, d}‖_op` (Eqs. (4.4)–(4.6)). At `d = 3`:
1. `10 ≤ lipConstA 3 3` (from `B_map_A 3 3 9 9 = -10`);
2. `0 < lamPlusMaxEnt 3 < 3`, so `lamPlusMaxEnt 3 < lipConstA 3 3`;
3. Dividing `B_map_A 3 3` by `lamPlusMaxEnt 3` violates the 1-Lipschitz condition Eq. (4.5):
   on the unit basis vector `e₉ = Pi.single 9 1`,
   `‖(λ_+(3))⁻¹ • (B_map_A 3 3 *ᵥ e₉)‖₂ > 3 > 1 = ‖e₉‖₂`;
4. The true normalized margin `|λ_-(3) / C_A(3, 3)|` is strictly smaller than `|λ_-(3) / λ_+(3)|`. -/
theorem erratum_e002_lip_vs_lamPlus_d3_refutation :
    let e9 : Fin 10 → ℝ := Pi.single 9 1
    10 ≤ lipConstA 3 3 ∧
    0 < lamPlusMaxEnt 3 ∧
    lamPlusMaxEnt 3 < 3 ∧
    lamPlusMaxEnt 3 < lipConstA 3 3 ∧
    l2Norm10 e9 = 1 ∧
    3 < l2Norm10 ((lamPlusMaxEnt 3)⁻¹ • (B_map_A 3 3 *ᵥ e9)) ∧
    |lamMinusMaxEnt 3 / lipConstA 3 3| < |lamMinusMaxEnt 3 / lamPlusMaxEnt 3| := by
  dsimp only
  have hC10 : 10 ≤ lipConstA 3 3 := by
    have := lipConstA_ge_entry99 3 3
    norm_num at this
    exact this
  have h752 : maxEntRadicand 3 = 752 := by unfold maxEntRadicand; norm_num
  have hrt752_lt : Real.sqrt 752 < 28 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlp_pos : 0 < lamPlusMaxEnt 3 := by
    unfold lamPlusMaxEnt
    rw [h752]
    have : 0 ≤ Real.sqrt 752 := Real.sqrt_nonneg _
    linarith
  have hlp_lt3 : lamPlusMaxEnt 3 < 3 := by
    unfold lamPlusMaxEnt
    rw [h752]
    linarith
  have he9 : l2Norm10 (Pi.single (9 : Fin 10) (1 : ℝ)) = 1 := by
    unfold l2Norm10
    have hsum : ∑ k : Fin 10, (Pi.single (M := fun _ : Fin 10 => ℝ) (9 : Fin 10) (1 : ℝ) k) ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [hsum, Real.sqrt_one]
  have hBe9_ge : 10 ≤ l2Norm10 (B_map_A 3 3 *ᵥ Pi.single (9 : Fin 10) (1 : ℝ)) := by
    have h9 : (B_map_A 3 3 *ᵥ Pi.single (9 : Fin 10) (1 : ℝ)) 9 = -10 := by
      rw [Matrix.mulVec_single_one]
      change B_map_A 3 3 9 9 = -10
      rw [B_map_A_entry99]; norm_num
    have hsq : (10 : ℝ) ^ 2 ≤ l2Norm10 (B_map_A 3 3 *ᵥ Pi.single 9 1) ^ 2 := by
      rw [l2Norm10_sq]
      have hmem := Finset.single_le_sum (f := fun k => (B_map_A 3 3 *ᵥ Pi.single 9 1) k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ (9 : Fin 10))
      rw [h9] at hmem
      linarith
    nlinarith [l2Norm10_nonneg (B_map_A 3 3 *ᵥ Pi.single 9 1)]
  have hviol : 3 < l2Norm10 ((lamPlusMaxEnt 3)⁻¹ • (B_map_A 3 3 *ᵥ Pi.single 9 1)) := by
    rw [l2Norm10_smul, abs_of_pos (inv_pos.mpr hlp_pos), ← div_eq_inv_mul, lt_div_iff₀ hlp_pos]
    linarith
  have hlm_neg : lamMinusMaxEnt 3 < 0 := (lamMinusMaxEnt_bounds (by norm_num)).2
  have hratio : |lamMinusMaxEnt 3 / lipConstA 3 3| < |lamMinusMaxEnt 3 / lamPlusMaxEnt 3| := by
    rw [abs_div, abs_div, abs_of_pos (by linarith : 0 < lipConstA 3 3), abs_of_pos hlp_pos]
    exact div_lt_div_of_pos_left (abs_pos.mpr hlm_neg.ne) hlp_pos (by linarith)
  exact ⟨hC10, hlp_pos, hlp_lt3, by linarith, he9, hviol, hratio⟩

/-- **Confirmed Erratum `e002` (Part 2 — asymptotic refutation of Eq. (4.29), Eq. (B8), and
the `N_tot ~ 4 d² δ⁻¹ ≪ N_PPT` comparison on `|Φ_d⟩`)**:
Under the paper's own Eq. (4.4)–(4.6) normalization `C_A(d, d) = ‖B_{A, d}‖_op`:
1. For every `d ≥ 2`, `|λ_-(d) / C_A(d, d)| ≤ 2 / ((d² + 1)(d - 1)²) = O(d⁻⁴)`;
2. `d · |λ_-(d) / C_A(d, d)| → 0` as `d → ∞` (refuting Eq. (4.29)'s `-1 / (2 d)` scaling);
3. For every `δ > 0`, the ratio `(15 / ((λ_-(d) / C_A(d, d))² δ)) / (d⁶ / δ) → +∞` as `d → ∞`,
   showing that the true Eq. (4.26) shot count `Ω(d⁸ δ⁻¹) = Ω(D⁴ δ⁻¹)` grows strictly faster
   than PPT tomography's `N_PPT ~ D² d² δ⁻¹ = d⁶ δ⁻¹`. -/
theorem erratum_e002_eq429_asymptotic_and_ppt_comparison_refutation :
    (∀ d : ℝ, 2 ≤ d →
      |lamMinusMaxEnt d / lipConstA d d| ≤ 2 / ((d ^ 2 + 1) * (d - 1) ^ 2)) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * |lamMinusMaxEnt d / lipConstA d d|) atTop (nhds 0) ∧
    (∀ δ : ℝ, 0 < δ →
      Tendsto (fun d : ℕ =>
        (15 / ((lamMinusMaxEnt d / lipConstA d d) ^ 2 * δ)) / ((d : ℝ) ^ 6 / δ))
        atTop atTop) := by
  have hbound : ∀ d : ℝ, 2 ≤ d →
      |lamMinusMaxEnt d / lipConstA d d| ≤ 2 / ((d ^ 2 + 1) * (d - 1) ^ 2) := by
    intro d hd
    have ⟨hgt, hlt⟩ := lamMinusMaxEnt_bounds hd
    have habs : |lamMinusMaxEnt d| ≤ 1 / 2 := by
      rw [abs_of_neg hlt]; linarith
    have hC : (d ^ 2 + 1) * (d - 1) ^ 2 / 4 ≤ lipConstA d d := lipConstA_ge_entry99 d d
    have hden_pos : 0 < (d ^ 2 + 1) * (d - 1) ^ 2 / 4 := by
      have : 0 < d - 1 := by linarith
      positivity
    have hC_pos : 0 < lipConstA d d := lt_of_lt_of_le hden_pos hC
    rw [abs_div, abs_of_pos hC_pos]
    calc |lamMinusMaxEnt d| / lipConstA d d
        ≤ (1 / 2) / ((d ^ 2 + 1) * (d - 1) ^ 2 / 4) :=
          div_le_div₀ (by positivity) habs hden_pos hC
      _ = 2 / ((d ^ 2 + 1) * (d - 1) ^ 2) := by
          have : (d ^ 2 + 1) * (d - 1) ^ 2 ≠ 0 := by linarith
          field_simp; ring
  refine ⟨hbound, ?_, ?_⟩
  · refine squeeze_zero_norm' ?_ (show Tendsto (fun d : ℕ => (2 : ℝ) / (d : ℝ)) atTop (nhds 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnn : 0 ≤ (d : ℝ) * |lamMinusMaxEnt d / lipConstA d d| :=
      mul_nonneg (Nat.cast_nonneg d) (abs_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    calc (d : ℝ) * |lamMinusMaxEnt d / lipConstA d d|
        ≤ (d : ℝ) * (2 / (((d : ℝ) ^ 2 + 1) * ((d : ℝ) - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbound d hdR) (Nat.cast_nonneg d)
      _ ≤ 2 / (d : ℝ) := by
          have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
          have hden : (0 : ℝ) < ((d : ℝ) ^ 2 + 1) * ((d : ℝ) - 1) ^ 2 := by
            have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
            positivity
          rw [← mul_div_assoc, div_le_div_iff₀ hden hdpos]
          nlinarith [sq_nonneg ((d : ℝ) - 2)]
  · intro δ hδ
    have hlim : Tendsto (fun d : ℕ => ((d : ℝ) - 1) ^ 4 / (d : ℝ) ^ 2) atTop atTop := by
      have hge : ∀ᶠ d : ℕ in atTop, (d : ℝ) / 4 ≤ ((d : ℝ) - 1) ^ 4 / (d : ℝ) ^ 2 := by
        filter_upwards [Filter.eventually_ge_atTop 3] with d hd
        have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hd2]
        nlinarith [sq_nonneg ((d : ℝ) - 3)]
      have hlin : Tendsto (fun d : ℕ => (d : ℝ) / 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)
      exact tendsto_atTop_mono' atTop hge hlin
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlm_neg : lamMinusMaxEnt d < 0 := (lamMinusMaxEnt_bounds hdR).2
    have hC_pos : 0 < lipConstA d d := lipConstA_pos (by linarith)
    have hr_pos : 0 < |lamMinusMaxEnt d / lipConstA d d| :=
      abs_pos.mpr (div_ne_zero hlm_neg.ne hC_pos.ne')
    have hle := hbound d hdR
    have hsq_le : (lamMinusMaxEnt d / lipConstA d d) ^ 2 ≤
        (2 / (((d : ℝ) ^ 2 + 1) * ((d : ℝ) - 1) ^ 2)) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hsq_pos : 0 < (lamMinusMaxEnt d / lipConstA d d) ^ 2 := by
      rw [← sq_abs]; exact sq_pos_of_pos hr_pos
    have hsimp : (15 / ((lamMinusMaxEnt d / lipConstA d d) ^ 2 * δ)) / ((d : ℝ) ^ 6 / δ) =
        15 / ((lamMinusMaxEnt d / lipConstA d d) ^ 2 * (d : ℝ) ^ 6) := by
      field_simp [hδ.ne', hsq_pos.ne', (by positivity : (d : ℝ) ^ 6 ≠ 0)]
    rw [hsimp]
    have h1 : 15 / ((2 / (((d : ℝ) ^ 2 + 1) * ((d : ℝ) - 1) ^ 2)) ^ 2 * (d : ℝ) ^ 6) ≤
        15 / ((lamMinusMaxEnt d / lipConstA d d) ^ 2 * (d : ℝ) ^ 6) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right hsq_le (by positivity)
    have h2 : ((d : ℝ) - 1) ^ 4 / (d : ℝ) ^ 2 ≤
        15 / ((2 / (((d : ℝ) ^ 2 + 1) * ((d : ℝ) - 1) ^ 2)) ^ 2 * (d : ℝ) ^ 6) := by
      have hden_pos : (0 : ℝ) < (2 / (((d : ℝ) ^ 2 + 1) * ((d : ℝ) - 1) ^ 2)) ^ 2 * (d : ℝ) ^ 6 := by
        have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        positivity
      have hEq2 : 15 / ((2 / (((d : ℝ) ^ 2 + 1) * ((d : ℝ) - 1) ^ 2)) ^ 2 * (d : ℝ) ^ 6) =
          15 * ((d : ℝ) ^ 2 + 1) ^ 2 * ((d : ℝ) - 1) ^ 4 / (4 * (d : ℝ) ^ 6) := by
        have hdm1 : ((d : ℝ) - 1) ≠ 0 := by linarith
        have hdp1 : ((d : ℝ) ^ 2 + 1) ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := by linarith
        field_simp; norm_num
      rw [hEq2, div_le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)
        (by positivity : (0 : ℝ) < 4 * (d : ℝ) ^ 6)]
      have hpoly : 4 * (d : ℝ) ^ 6 ≤ 15 * ((d : ℝ) ^ 2 + 1) ^ 2 * (d : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((d : ℝ) ^ 2)]
      nlinarith [sq_nonneg (((d : ℝ) - 1) ^ 2)]
    exact h2.trans h1

end ErratumE002

end QatlibClassicalShadows.Papers.ThirdOrderEnt26.FiniteSampleCertification
