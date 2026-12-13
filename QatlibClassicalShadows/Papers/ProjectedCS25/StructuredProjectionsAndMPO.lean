/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ProjectedCS25.RestrictedNetConcentration
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Structured projections: Simplex, Low-Rank PCS, MPO covering numbers, and Theorems 3–4

This module formalizes Section III (General physical states, Low-rank states, MPO states;
Eqs. (11)–(18), Corollary 1, Theorems 3–4, Tables I–II), Appendix C (Eqs. (C1)–(C6)),
Appendix D (Eqs. (D1)–(D6)), and Appendix E Lemmas 2–3 (Eqs. (E2)–(E7)) of
Qin, Lukens, Kirby, and Zhu, *Enhancing Quantum State Reconstruction with Structured Classical
Shadows* (`arXiv:2501.03144v2`).

* **Part 1 (Simplex PCS & Schatten-1/Frobenius inequality)**: Proves convexity of `X_simplex`
  (Eq. (11)), exact factor-1 projection nonexpansiveness, the Hermitian spectral identity
  `SchattenOne A = ∑ |λ_i|` and `A.rank = #{i | λ_i ≠ 0}`, the rank-dependent trace-to-Frobenius
  inequality `‖A‖_1 ≤ √(rank A) ‖A‖_F`, Corollary 1 (Eq. (12)) with `O(√(4^n / M))` Frobenius
  error, and Table I `Ω(8^n / ξ²)` trace-distance copy complexity.
* **Part 2 (Low-rank PCS, Appendix C & Theorem 3)**: Formalizes rank-`r` density matrices `X_r`,
  explicit Hermitian eigenvalue truncation `hermRankTruncate`, the two-step estimator
  `ρ_LR-PCS = P_simplex(P_rank-r(ρ_CS))` (Eq. (13)), the Appendix C Eq. (C3) restricted-norm bound,
  the Eq. (C4) covering-number logarithm bound, Theorem 3 (Eq. (14)) with `O(√(2^n r / M))`
  Frobenius error and `O(√(2^n r² / M))` trace error, and Table I `Ω(2^n r² / ξ²)` copy complexity.
* **Part 3 (Appendix E Lemmas 2–3 & MPO covering numbers)**: Proves Lemma 2 (Eq. (E2)) exact
  telescoping for arbitrary rectangular matrix chains and square products, formalizes `n`-qubit
  MPO contraction (Eqs. (15)–(16), (D4)) and left-unfolding operator norms, proves the MPO
  submultiplicative contraction bound and telescoping perturbation bound (`[30, Eq. (47)]`), and
  constructs the explicit product `ε`-net of Lemma 3 (Eqs. (E3)–(E7)) with cardinality at most
  `((4 n + ε) / ε)^(4 n D²)`.
* **Part 4 (Appendix D, Theorem 4 & Tables I–II asymptotics)**: Proves the Appendix D Eq. (D3)
  two-step TT-SVD + simplex bound, Eq. (D5) log-covering bound `21 n D² log n`, Theorem 4
  (Eq. (18)) with `O(√(n² D² log n / M))` Frobenius error and Table II `Ω(n² D² log n / ζ²)`
  copies, the optimal MPO projection bound `Ω(n D² log n / ζ²)`, and `Filter.Tendsto` asymptotic
  comparisons matching Tables I–II.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace QatlibClassicalShadows.Papers.ProjectedCS25.StructuredProjectionsAndMPO

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
open QatlibClassicalShadows.Papers.ProjectedCS25.RestrictedNetConcentration
open scoped BigOperators ComplexOrder MatrixOrder Classical

noncomputable section

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga ih' hfs (hfa.trans hga)

private theorem finset_prod_le_one_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod_nonneg s f (fun _ => 1) hf0 hf1

/-! ### Part 1: Simplex `X_simplex`, Hermitian Schatten-1 vs Frobenius, and Corollary 1 -/

/-- Equation (11): the simplex of all physical quantum states `X_simplex = {ρ ⪰ 0, Tr(ρ) = 1}`. -/
def simplexSet (d : ℕ) : Set (Operator d) :=
  {ρ : Operator d | IsDensityOperator ρ}

/-- `X_simplex` is a convex subset of `Operator d`. -/
theorem simplexSet_convex (d : ℕ) : Convex ℝ (simplexSet d) := by
  intro ρ hρ σ hσ a b ha hb hab
  have hsmul : ∀ (c : ℝ) (M : Operator d), 0 ≤ c → M.PosSemidef → (c • M).PosSemidef := by
    intro c M hc hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, Complex.real_smul, hM.1.apply]
    · have hvec : (c • M) *ᵥ x = ((c : ℂ)) • (M *ᵥ x) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc]
      rw [hvec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (Complex.zero_le_real.mpr hc) (hM.2 x)
  refine ⟨(hsmul a ρ ha hρ.1).add (hsmul b σ hb hσ.1), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.2, hσ.2]
  simp only [Complex.real_smul, mul_one]
  exact_mod_cast hab

/-- Exact factor-1 projection nonexpansiveness on `X_simplex` (special case of convex Eq. (B2)). -/
theorem simplex_projection_nonexpansive {d : ℕ} {P : Operator d → Operator d}
    (hP : IsFrobProjection (simplexSet d) P) (A : Operator d) {ρ : Operator d}
    (hρ : IsDensityOperator ρ) :
    frobNorm (P A - ρ) ≤ restrictedFrobNorm (normalizedDiffSet (simplexSet d)) (A - ρ) ∧
    frobNorm (P A - ρ) ≤ frobNorm (A - ρ) :=
  convex_projection_restricted_le (simplexSet_convex d) hP A hρ

/-- Spectral formula for the Schatten 1-norm of a Hermitian operator:
`‖A‖_1 = ∑ i, |λ_i(A)|`. -/
theorem hermitian_schattenOne_eq_sum_abs_eigenvalues {d : ℕ} {A : Operator d}
    (hH : A.IsHermitian) :
    SchattenOne A = ∑ i : Fin d, |hH.eigenvalues i| := by
  let U : Operator d := (hH.eigenvectorUnitary : Operator d)
  have hUhU : Uᴴ * U = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using hmem
  have hspec : A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  let Dabs : Operator d := Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ))
  let B : Operator d := U * Dabs * Uᴴ
  have hB_psd : B.PosSemidef := by
    have hD_psd : Dabs.PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (abs_nonneg _)
    simpa [B] using hD_psd.mul_mul_conjTranspose_same U
  have hBB : B * B = Aᴴ * A := by
    rw [hH.eq]
    conv_rhs => rw [hspec]
    calc
      (U * Dabs * Uᴴ) * (U * Dabs * Uᴴ)
          = U * Dabs * (Uᴴ * U) * Dabs * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Dabs * Dabs) * Uᴴ := by rw [hUhU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          simp only [← Complex.ofReal_mul, abs_mul_abs_self]
      _ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) := by
          simp [Matrix.mul_assoc]
  have hAA_psd : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hAA_nn : (0 : Operator d) ≤ Aᴴ * A := Matrix.nonneg_iff_posSemidef.mpr hAA_psd
  have hB_nn : (0 : Operator d) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB_psd
  have hsqrt_eq : cfc Real.sqrt (Aᴴ * A) = B := by
    have h1 : CFC.sqrt (Aᴴ * A) = cfc Real.sqrt (Aᴴ * A) := by
      rw [CFC.sqrt_eq_real_sqrt (Aᴴ * A) hAA_nn, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    rw [← h1]
    exact (CFC.sqrt_eq_iff (Aᴴ * A) B hAA_nn hB_nn).mpr hBB
  unfold SchattenOne
  rw [hsqrt_eq]
  dsimp only [B, Dabs]
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- Spectral formula for the squared Frobenius norm of any Hermitian operator:
`‖A‖_F² = ∑ i, λ_i(A)²`. -/
theorem hermitian_frobNormSq_eq_sum_sq_eigenvalues {d : ℕ} {A : Operator d}
    (hH : A.IsHermitian) :
    frobNormSq A = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
  let U : Operator d := (hH.eigenvectorUnitary : Operator d)
  have hUhU : Uᴴ * U = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using hmem
  have hspec : A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  unfold frobNormSq hsInner
  rw [hH.eq]
  conv_lhs => rw [hspec]
  have hmul :
      U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
    calc
      U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i
          simp [sq]
  rw [hmul, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by norm_cast

/-- For any Hermitian operator `A`, `A.rank` equals the number of nonzero eigenvalues. -/
theorem hermitian_rank_eq_nonzero_eig_card {d : ℕ} {A : Operator d} (hH : A.IsHermitian) :
    A.rank = (Finset.univ.filter fun i : Fin d => hH.eigenvalues i ≠ 0).card := by
  let U : Operator d := (hH.eigenvectorUnitary : Operator d)
  have hUhU : Uᴴ * U = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using hmem
  have hspec : A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hdiag_eq : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) = Uᴴ * A * U := by
    conv_rhs => rw [hspec]
    symm
    calc
      Uᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by rw [hUhU]; simp
  have hle1 : A.rank ≤ (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).rank := by
    conv_lhs => rw [hspec]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle2 : (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).rank ≤ A.rank := by
    rw [hdiag_eq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrank_eq : A.rank = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).rank :=
    le_antisymm hle1 hle2
  rw [hrank_eq, Matrix.rank_diagonal]
  rw [Fintype.card_subtype]
  congr 1
  ext i
  simp [Complex.ofReal_eq_zero]

/-- Subadditivity of matrix rank: `(A - B).rank ≤ A.rank + B.rank`. -/
theorem rank_sub_le {d : ℕ} (A B : Operator d) : (A - B).rank ≤ A.rank + B.rank := by
  have hrange : LinearMap.range (A - B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    change (A - B) *ᵥ x ∈ _
    rw [Matrix.sub_mulVec]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  unfold Matrix.rank
  have hmono := Submodule.finrank_mono hrange
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

/-- Frobenius-to-trace-norm inequality for Hermitian matrices of rank `≤ k` (p. 4 line 460, [6]):
`‖A‖_1 ≤ √k · ‖A‖_F`. -/
theorem schattenOne_le_sqrt_rank_mul_frobNorm {d : ℕ} {A : Operator d}
    (hH : A.IsHermitian) {k : ℕ} (hrank : A.rank ≤ k) :
    SchattenOne A ≤ Real.sqrt (k : ℝ) * frobNorm A := by
  rw [hermitian_schattenOne_eq_sum_abs_eigenvalues hH]
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d => hH.eigenvalues i ≠ 0
  have hcard : S.card ≤ k := (hermitian_rank_eq_nonzero_eig_card hH).symm.trans_le hrank
  have hsum_abs : ∑ i : Fin d, |hH.eigenvalues i| = ∑ i ∈ S, |hH.eigenvalues i| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hsum_sq : ∑ i ∈ S, (hH.eigenvalues i) ^ 2 = frobNormSq A := by
    rw [hermitian_frobNormSq_eq_sum_sq_eigenvalues hH]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hsum_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |hH.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  rw [hsum_sq] at hcs
  have hcard_r : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
  have hsq : (∑ i ∈ S, |hH.eigenvalues i|) ^ 2 ≤ (Real.sqrt (k : ℝ) * frobNorm A) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), frobNorm_sq]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard_r (frobNormSq_nonneg A))
  have hnonneg1 : 0 ≤ ∑ i ∈ S, |hH.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnonneg2 : 0 ≤ Real.sqrt (k : ℝ) * frobNorm A :=
    mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg A)
  nlinarith

/-- Full-dimension Frobenius-to-trace-norm inequality: `‖A‖_1 ≤ √d · ‖A‖_F` for any Hermitian `A`. -/
theorem schattenOne_le_sqrt_dim_mul_frobNorm {d : ℕ} {A : Operator d} (hH : A.IsHermitian) :
    SchattenOne A ≤ Real.sqrt (d : ℝ) * frobNorm A :=
  schattenOne_le_sqrt_rank_mul_frobNorm hH (Matrix.rank_le_width A)

/-- Rank-`r` difference Frobenius-to-trace-norm inequality (p. 4 line 460):
for Hermitian `A, B` of rank `≤ r`, `‖A - B‖_1 ≤ √(2 r) · ‖A - B‖_F`. -/
theorem schattenOne_sub_le_sqrt_two_rank_mul_frobNorm {d r : ℕ} {A B : Operator d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hrA : A.rank ≤ r) (hrB : B.rank ≤ r) :
    SchattenOne (A - B) ≤ Real.sqrt ((2 * r : ℕ) : ℝ) * frobNorm (A - B) :=
  schattenOne_le_sqrt_rank_mul_frobNorm (hA.sub hB)
    ((rank_sub_le A B).trans (by omega))

/-- Corollary 1 (Eq. (12)): Frobenius recovery guarantee for simplex-projected classical shadows
`P_simplex(ρ_CS)` on `n`-qubit physical states. Because `X_simplex` is convex, the exact factor-1
projection inequality applies, yielding `‖P_simplex(ρ_CS) - ρ⋆‖_F ≤ √(112 (c+1) (log 2 + 4^n log C) / M)`
with probability `≥ 1 - exp(-c log(2 |N_half|))`. -/
theorem corollary_1_simplex_pcs_recovery {n : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_simplex : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    {ρ : Operator (2 ^ n)} (hρ : IsDensityOperator ρ)
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet (simplexSet (2 ^ n)),
      ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet (simplexSet (2 ^ n)), ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet (simplexSet (2 ^ n)))
    {C_net : ℝ}
    (hN_card : (N_half.card : ℝ) ≤ C_net ^ (4 ^ n))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (hM_ge : 112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        frobNorm (P_simplex (csEstimator S_snap z) - ρ) ≤
          Real.sqrt (112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) / (M : ℝ))) := by
  have hcard_pos : (0 : ℝ) < (N_half.card : ℝ) := Nat.cast_pos.mpr hN_nonempty.card_pos
  have hlog_le : Real.log (2 * (N_half.card : ℝ)) ≤ Real.log 2 + (4 : ℝ) ^ n * Real.log C_net := by
    rw [Real.log_mul (by norm_num) hcard_pos.ne']
    have hpow : Real.log (N_half.card : ℝ) ≤ (4 : ℝ) ^ n * Real.log C_net := by
      calc
        Real.log (N_half.card : ℝ) ≤ Real.log (C_net ^ (4 ^ n)) :=
          Real.log_le_log hcard_pos hN_card
        _ = ((4 ^ n : ℕ) : ℝ) * Real.log C_net := Real.log_pow C_net (4 ^ n)
        _ = (4 : ℝ) ^ n * Real.log C_net := by push_cast; rfl
    linarith
  have hM_ge' : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤ (M : ℝ) := by
    have hmul : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤
        112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    exact hmul.trans hM_ge
  have hconc := restricted_frobNorm_concentration p S_snap ρ (normalizedDiffSet (simplexSet (2 ^ n)))
    (Or.inl rfl) (fun _ hZ => frobNorm_le_one_of_mem_normalizedDiffSet hZ)
    hN_nonempty hcover hcone hunbiased hmom hc hM hM_ge'
  refine hconc.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hproj := (simplex_projection_nonexpansive hP (csEstimator S_snap z) hρ).1
    have hsqrt_le :
        Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) ≤
          Real.sqrt (112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) / (M : ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
    exact hproj.trans (hz.trans hsqrt_le)
  · intro z _ _; exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Table I (row 1, col 1): simplex-PCS trace-distance copy complexity `M ≥ Ω(8^n / ξ²)`.
Converting Corollary 1's `O(√(4^n / M))` Frobenius bound to trace norm via
`‖Δ‖_1 ≤ √(2^n) ‖Δ‖_F` multiplies the copy requirement by `2^n`, giving `2^n · 4^n = 8^n`. -/
theorem corollary_1_simplex_trace_copies {n : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_simplex : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    {ρ : Operator (2 ^ n)} (hρ : IsDensityOperator ρ)
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet (simplexSet (2 ^ n)),
      ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet (simplexSet (2 ^ n)), ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet (simplexSet (2 ^ n)))
    {C_net : ℝ} (hC : 1 < C_net)
    (hN_card : (N_half.card : ℝ) ≤ C_net ^ (4 ^ n))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (hξ_le : ξ ≤ Real.sqrt ((2 ^ n : ℕ) : ℝ))
    {M : ℕ} (hM : 0 < M)
    (hbudget :
      112 * (c + 1) * ((2 : ℝ) ^ n * Real.log 2 + (8 : ℝ) ^ n * Real.log C_net) / ξ ^ 2 ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        SchattenOne (P_simplex (csEstimator S_snap z) - ρ) ≤ ξ) := by
  have h8 : (2 : ℝ) ^ n * (4 : ℝ) ^ n = (8 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have hfact : (2 : ℝ) ^ n * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) =
      (2 : ℝ) ^ n * Real.log 2 + (8 : ℝ) ^ n * Real.log C_net := by
    rw [mul_add, ← mul_assoc, h8]
  have hlog_pos : 0 < Real.log 2 + (4 : ℝ) ^ n * Real.log C_net := by
    have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log C_net := Real.log_pos hC
    positivity
  have hξsq_le : ξ ^ 2 ≤ (2 : ℝ) ^ n := by
    have h1 := pow_le_pow_left₀ hξ.le hξ_le 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    exact_mod_cast h1
  have hM_ge : 112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) ≤ (M : ℝ) := by
    have h1 : 112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) ≤
        112 * (c + 1) * ((2 : ℝ) ^ n * Real.log 2 + (8 : ℝ) ^ n * Real.log C_net) / ξ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hξ), ← hfact]
      have hpos : 0 < 112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hξsq_le hpos.le
      linarith
    exact h1.trans hbudget
  have hcor := corollary_1_simplex_pcs_recovery p S_snap hP hρ hN_nonempty hcover hcone hN_card
    hunbiased hmom hc hM hM_ge
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbound :
      Real.sqrt ((2 ^ n : ℕ) : ℝ) *
        Real.sqrt (112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) / (M : ℝ)) ≤ ξ := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    have hsq :
        ((2 ^ n : ℕ) : ℝ) *
          (112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) / (M : ℝ)) ≤ ξ ^ 2 := by
      have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [hcast, mul_div_assoc', div_le_iff₀ hMpos]
      have hmul := mul_le_mul_of_nonneg_left hbudget (sq_nonneg ξ)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hξ).ne'] at hmul
      have hrew : (2 : ℝ) ^ n * (112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net)) =
          112 * (c + 1) * ((2 : ℝ) ^ n * Real.log 2 + (8 : ℝ) ^ n * Real.log C_net) := by
        rw [← hfact]; ring
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hξ.le])
  refine hcor.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hP_dens : IsDensityOperator (P_simplex (csEstimator S_snap z)) := (hP _).1
    have hH : (P_simplex (csEstimator S_snap z) - ρ).IsHermitian :=
      hP_dens.1.isHermitian.sub hρ.1.isHermitian
    calc
      SchattenOne (P_simplex (csEstimator S_snap z) - ρ)
          ≤ Real.sqrt ((2 ^ n : ℕ) : ℝ) * frobNorm (P_simplex (csEstimator S_snap z) - ρ) :=
        schattenOne_le_sqrt_dim_mul_frobNorm hH
      _ ≤ Real.sqrt ((2 ^ n : ℕ) : ℝ) *
            Real.sqrt (112 * (c + 1) * (Real.log 2 + (4 : ℝ) ^ n * Real.log C_net) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
      _ ≤ ξ := hbound
  · intro z _ _; exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-! ### Part 2: Low-rank projected classical shadows (LR-PCS), Appendix C, and Theorem 3 -/

/-- Set of physical states of rank at most `r` (Section III "Low-rank states", p. 4). -/
def lowRankDensitySet (d r : ℕ) : Set (Operator d) :=
  {ρ : Operator d | IsDensityOperator ρ ∧ ρ.rank ≤ r}

/-- Set of Hermitian operators of rank at most `r`. -/
def hermRankLeSet (d r : ℕ) : Set (Operator d) :=
  {A : Operator d | A.IsHermitian ∧ A.rank ≤ r}

/-- Explicit Hermitian rank-`r` spectral truncation retaining only eigenvalues indexed by `S`
with `S.card ≤ r` (modeling `P_{rank-r}` in Eq. (13)). -/
def hermSpectralTruncate {d : ℕ} (A : Operator d) (hH : A.IsHermitian) (S : Finset (Fin d)) :
    Operator d :=
  let U : Operator d := (hH.eigenvectorUnitary : Operator d)
  U * Matrix.diagonal (fun i => if i ∈ S then (hH.eigenvalues i : ℂ) else 0) * Uᴴ

theorem hermSpectralTruncate_isHermitian {d : ℕ} (A : Operator d) (hH : A.IsHermitian)
    (S : Finset (Fin d)) : (hermSpectralTruncate A hH S).IsHermitian := by
  unfold hermSpectralTruncate
  have hD : (Matrix.diagonal (fun i : Fin d =>
      if i ∈ S then (hH.eigenvalues i : ℂ) else 0)).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ S <;> simp [Matrix.conjTranspose_apply, hi]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    congrArg (fun M => (hH.eigenvectorUnitary : Operator d) * M * (hH.eigenvectorUnitary : Operator d)ᴴ) hD.eq

theorem hermSpectralTruncate_rank_le {d : ℕ} (A : Operator d) (hH : A.IsHermitian)
    (S : Finset (Fin d)) : (hermSpectralTruncate A hH S).rank ≤ S.card := by
  unfold hermSpectralTruncate
  have hle :
      ((hH.eigenvectorUnitary : Operator d) *
        Matrix.diagonal (fun i => if i ∈ S then (hH.eigenvalues i : ℂ) else 0) *
        (hH.eigenvectorUnitary : Operator d)ᴴ).rank ≤
      (Matrix.diagonal (fun i => if i ∈ S then (hH.eigenvalues i : ℂ) else 0)).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine hle.trans ?_
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hnot
  exact hi (by simp [hnot])

/-- Equation (13): two-step low-rank projected classical shadow estimator
`ρ_LR-PCS = P_simplex(P_rank-r(ρ_CS))`. -/
def lrpcsEstimator {d : ℕ} (P_simplex P_rank : Operator d → Operator d) (A : Operator d) :
    Operator d :=
  P_simplex (P_rank A)

/-- Appendix C Eq. (C3): deterministic two-step error reduction for LR-PCS.
Convex nonexpansiveness of `P_simplex` plus the universal factor-2 bound for the optimal
rank-`r` projection `P_rank` gives
`‖ρ_LR-PCS - ρ⋆‖_F ≤ ‖P_rank(A) - ρ⋆‖_F ≤ 2 ‖A - ρ⋆‖_{F, X̂_r}`. -/
theorem lrpcs_two_step_restricted_bound {d r : ℕ}
    {P_simplex P_rank : Operator d → Operator d}
    (hP_simplex : IsFrobProjection (simplexSet d) P_simplex)
    (hP_rank : IsFrobProjection (hermRankLeSet d r) P_rank)
    (A : Operator d) {ρ : Operator d} (hρ : ρ ∈ lowRankDensitySet d r) :
    frobNorm (lrpcsEstimator P_simplex P_rank A - ρ) ≤
      2 * restrictedFrobNorm (normalizedDiffSet (hermRankLeSet d r)) (A - ρ) := by
  have hρ_simplex : IsDensityOperator ρ := hρ.1
  have hρ_rank : ρ ∈ hermRankLeSet d r := ⟨hρ.1.1.isHermitian, hρ.2⟩
  have hstep1 : frobNorm (lrpcsEstimator P_simplex P_rank A - ρ) ≤ frobNorm (P_rank A - ρ) :=
    (simplex_projection_nonexpansive hP_simplex (P_rank A) hρ_simplex).2
  have hstep2 : frobNorm (P_rank A - ρ) ≤
      2 * restrictedFrobNorm (normalizedDiffSet (hermRankLeSet d r)) (A - ρ) :=
    general_projection_restricted_le hP_rank A hρ_rank
  exact hstep1.trans hstep2

/-- Appendix C Eq. (C4)–(C5) covering-number logarithm bound at `ε = 1/2`:
for `|N_half| ≤ 18^((2^(n+2) + 2) * r)` and `r ≥ 1`,
`log(2 |N_half|) ≤ (1 + 6 log 18) * (2^n * r)`. -/
theorem eqC4_covering_log_bound {n r : ℕ} (hr : 1 ≤ r) {N : ℕ} (hN_pos : 0 < N)
    (hN : (N : ℝ) ≤ (18 : ℝ) ^ ((2 ^ (n + 2) + 2) * r)) :
    Real.log (2 * (N : ℝ)) ≤ (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2nr_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (r : ℝ) := by nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2e
    simpa [Real.log_exp] using this
  have hlog18_pos : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hexp_le : (((2 ^ (n + 2) + 2) * r : ℕ) : ℝ) ≤ 6 * ((2 : ℝ) ^ n * (r : ℝ)) := by
    have hpow : ((2 ^ (n + 2) : ℕ) : ℝ) = 4 * (2 : ℝ) ^ n := by
      rw [pow_add]
      push_cast
      ring
    push_cast
    rw [show (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n by rw [pow_add]; ring]
    nlinarith
  rw [Real.log_mul (by norm_num) hN_rpos.ne']
  have hlogN : Real.log (N : ℝ) ≤ 6 * Real.log 18 * ((2 : ℝ) ^ n * (r : ℝ)) := by
    calc
      Real.log (N : ℝ) ≤ Real.log ((18 : ℝ) ^ ((2 ^ (n + 2) + 2) * r)) :=
        Real.log_le_log hN_rpos hN
      _ = (((2 ^ (n + 2) + 2) * r : ℕ) : ℝ) * Real.log 18 := Real.log_pow 18 _
      _ ≤ (6 * ((2 : ℝ) ^ n * (r : ℝ))) * Real.log 18 :=
        mul_le_mul_of_nonneg_right hexp_le hlog18_pos.le
      _ = 6 * Real.log 18 * ((2 : ℝ) ^ n * (r : ℝ)) := by ring
  nlinarith

/-- Theorem 3 (Eq. (14) & Appendix C Eq. (C6)): Frobenius recovery guarantee for two-step LR-PCS
`ρ_LR-PCS = P_simplex(P_rank-r(ρ_CS))`, proving `‖ρ_LR-PCS - ρ⋆‖_F ≤ O(√(2^n r / M))`
with probability `≥ 1 - exp(-c log(2 |N_half|))`. -/
theorem theorem_3_lrpcs_recovery {n r : ℕ} (hr : 1 ≤ r) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_simplex P_rank : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP_simplex : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    (hP_rank : IsFrobProjection (hermRankLeSet (2 ^ n) r) P_rank)
    {ρ : Operator (2 ^ n)} (hρ : ρ ∈ lowRankDensitySet (2 ^ n) r)
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r),
      ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r), ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r))
    (hN_card : (N_half.card : ℝ) ≤ (18 : ℝ) ^ ((2 ^ (n + 2) + 2) * r))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (hM_ge : 112 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        frobNorm (lrpcsEstimator P_simplex P_rank (csEstimator S_snap z) - ρ) ≤
          2 * Real.sqrt (112 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / (M : ℝ))) := by
  have hlog_le := eqC4_covering_log_bound hr hN_nonempty.card_pos hN_card
  have hM_ge' : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤ (M : ℝ) := by
    have hmul : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤
        112 * (c + 1) * ((1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    linarith
  have hconc := restricted_frobNorm_concentration p S_snap ρ (normalizedDiffSet (hermRankLeSet (2 ^ n) r))
    (Or.inl rfl) (fun _ hZ => frobNorm_le_one_of_mem_normalizedDiffSet hZ)
    hN_nonempty hcover hcone hunbiased hmom hc hM hM_ge'
  refine hconc.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have htwo := lrpcs_two_step_restricted_bound hP_simplex hP_rank (csEstimator S_snap z) hρ
    have hsqrt_le :
        Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) ≤
          Real.sqrt (112 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / (M : ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      have hmul := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 112 * (c + 1) by linarith)
      linarith
    exact htwo.trans (mul_le_mul_of_nonneg_left (hz.trans hsqrt_le) (by norm_num))
  · intro z _ _; exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Theorem 3 Frobenius copy complexity: `M ≥ Ω(2^n r / ξ²)` suffices for
`‖ρ_LR-PCS - ρ⋆‖_F ≤ ξ`. -/
theorem theorem_3_lrpcs_frob_copies {n r : ℕ} (hr : 1 ≤ r) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_simplex P_rank : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP_simplex : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    (hP_rank : IsFrobProjection (hermRankLeSet (2 ^ n) r) P_rank)
    {ρ : Operator (2 ^ n)} (hρ : ρ ∈ lowRankDensitySet (2 ^ n) r)
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r),
      ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r), ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r))
    (hN_card : (N_half.card : ℝ) ≤ (18 : ℝ) ^ ((2 ^ (n + 2) + 2) * r))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (hξ2 : ξ ≤ 2) {M : ℕ} (hM : 0 < M)
    (hbudget :
      448 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / ξ ^ 2 ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        frobNorm (lrpcsEstimator P_simplex P_rank (csEstimator S_snap z) - ρ) ≤ ξ) := by
  have hlog18_pos : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) := by positivity
  have hξsq_le4 : ξ ^ 2 ≤ 4 := by nlinarith
  have hM_ge : 112 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) ≤ (M : ℝ) := by
    have h1 : 112 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) ≤
        448 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / ξ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hξ)]
      nlinarith
    exact h1.trans hbudget
  have hthm := theorem_3_lrpcs_recovery hr p S_snap hP_simplex hP_rank hρ hN_nonempty hcover hcone
    hN_card hunbiased hmom hc hM hM_ge
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbound_le :
      2 * Real.sqrt (112 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / (M : ℝ)) ≤ ξ := by
    have hdiv : 112 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / (M : ℝ) ≤ (ξ / 2) ^ 2 := by
      rw [div_le_iff₀ hMpos]
      have hmul := mul_le_mul_of_nonneg_left hbudget (sq_nonneg ξ)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hξ).ne'] at hmul
      linarith [show (ξ / 2) ^ 2 * (M : ℝ) = (ξ ^ 2 * (M : ℝ)) / 4 by ring]
    have hsqrt := (Real.sqrt_le_sqrt hdiv).trans (by rw [Real.sqrt_sq (by linarith)])
    linarith
  refine hthm.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hbound_le
  · intro z _ _; exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Theorem 3 trace-norm conversion and Table I (row 1, col 2) copy complexity `Ω(2^n r² / ξ²)`:
whenever the LR-PCS output has rank `≤ r`, `‖ρ_LR-PCS - ρ⋆‖_1 ≤ √(2r) ‖ρ_LR-PCS - ρ⋆‖_F`,
yielding `O(√(2^n r² / M))` trace-norm error and `M ≥ Ω(2^n r² / ξ²)` trace-distance copies. -/
theorem theorem_3_lrpcs_trace_copies {n r : ℕ} (hr : 1 ≤ r) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_simplex P_rank : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP_simplex : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    (hP_rank : IsFrobProjection (hermRankLeSet (2 ^ n) r) P_rank)
    (hout_rank : ∀ A : Operator (2 ^ n), (lrpcsEstimator P_simplex P_rank A).rank ≤ r)
    {ρ : Operator (2 ^ n)} (hρ : ρ ∈ lowRankDensitySet (2 ^ n) r)
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r),
      ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r), ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet (hermRankLeSet (2 ^ n) r))
    (hN_card : (N_half.card : ℝ) ≤ (18 : ℝ) ^ ((2 ^ (n + 2) + 2) * r))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (hξ_le : ξ ≤ 2 * Real.sqrt ((2 * r : ℕ) : ℝ))
    {M : ℕ} (hM : 0 < M)
    (hbudget :
      896 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ) ^ 2) / ξ ^ 2 ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        SchattenOne (lrpcsEstimator P_simplex P_rank (csEstimator S_snap z) - ρ) ≤ ξ) := by
  have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * r by omega)
  have hsqrt_pos : 0 < Real.sqrt ((2 * r : ℕ) : ℝ) := Real.sqrt_pos.mpr h2r_pos
  let ξ_F : ℝ := ξ / Real.sqrt ((2 * r : ℕ) : ℝ)
  have hξF_pos : 0 < ξ_F := div_pos hξ hsqrt_pos
  have hξF_le2 : ξ_F ≤ 2 := (div_le_iff₀ hsqrt_pos).mpr hξ_le
  have hbudget_F :
      448 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / ξ_F ^ 2 ≤ (M : ℝ) := by
    have hrew :
        448 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ)) / ξ_F ^ 2 =
          896 * (c + 1) * (1 + 6 * Real.log 18) * ((2 : ℝ) ^ n * (r : ℝ) ^ 2) / ξ ^ 2 := by
      dsimp only [ξ_F]
      rw [div_pow, Real.sq_sqrt h2r_pos.le]
      push_cast
      field_simp [hξ.ne']
      ring
    rw [hrew]
    exact hbudget
  have hthm := theorem_3_lrpcs_frob_copies hr p S_snap hP_simplex hP_rank hρ hN_nonempty hcover hcone
    hN_card hunbiased hmom hc hξF_pos hξF_le2 hM hbudget_F
  refine hthm.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hP_dens : IsDensityOperator (lrpcsEstimator P_simplex P_rank (csEstimator S_snap z)) :=
      (hP_simplex _).1
    have h1 := schattenOne_sub_le_sqrt_two_rank_mul_frobNorm
      hP_dens.1.isHermitian hρ.1.1.isHermitian (hout_rank _) hρ.2
    calc
      SchattenOne (lrpcsEstimator P_simplex P_rank (csEstimator S_snap z) - ρ)
          ≤ Real.sqrt ((2 * r : ℕ) : ℝ) *
              frobNorm (lrpcsEstimator P_simplex P_rank (csEstimator S_snap z) - ρ) := h1
      _ ≤ Real.sqrt ((2 * r : ℕ) : ℝ) * ξ_F := mul_le_mul_of_nonneg_left hz hsqrt_pos.le
      _ = ξ := mul_div_cancel₀ ξ hsqrt_pos.ne'
  · intro z _ _; exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-! ### Part 3: Appendix E Lemma 2 (Matrix chain telescoping), MPOs, and Lemma 3 (Covering number) -/

/-- Prefix matrix-chain product `A_0 A_1 ⋯ A_{m-1} ∈ ℂ^{r(0) × r(m)}` for arbitrary compatible
rectangular dimensions `r : ℕ → ℕ`. -/
def rectChainProd (r : ℕ → ℕ) (A : ∀ k : ℕ, Matrix (Fin (r k)) (Fin (r (k + 1))) ℂ) :
    (m : ℕ) → Matrix (Fin (r 0)) (Fin (r m)) ℂ
  | 0 => 1
  | m + 1 => rectChainProd r A m * A m

/-- The `k`-th telescoping summand `B_0 ⋯ B_{k-1} (A_k - B_k) A_{k+1} ⋯ A_{m-1}` in
Appendix E Lemma 2 (Eq. (E2)) for arbitrary rectangular dimensions `r : ℕ → ℕ`. -/
def rectTelescopeTerm (r : ℕ → ℕ)
    (A B : ∀ k : ℕ, Matrix (Fin (r k)) (Fin (r (k + 1))) ℂ) :
    (m : ℕ) → Fin m → Matrix (Fin (r 0)) (Fin (r m)) ℂ
  | 0, k => Fin.elim0 k
  | m + 1, k =>
      Fin.lastCases
        (rectChainProd r B m * (A m - B m))
        (fun j => rectTelescopeTerm r A B m j * A m)
        k

/-- Appendix E, Lemma 2 (Eq. (E2), `[30, Lemma 10]`): exact telescoping identity for arbitrary
compatible rectangular matrix chains `A_0, …, A_{N-1}` and `B_0, …, B_{N-1}`:
`A_0 ⋯ A_{N-1} - B_0 ⋯ B_{N-1} = ∑_{k=0}^{N-1} B_0 ⋯ B_{k-1} (A_k - B_k) A_{k+1} ⋯ A_{N-1}`. -/
theorem lemma_2_matrix_chain_telescoping (r : ℕ → ℕ)
    (A B : ∀ k : ℕ, Matrix (Fin (r k)) (Fin (r (k + 1))) ℂ) (N : ℕ) :
    rectChainProd r A N - rectChainProd r B N =
      ∑ k : Fin N, rectTelescopeTerm r A B N k := by
  induction N with
  | zero =>
    simp [rectChainProd]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [rectChainProd, rectTelescopeTerm, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [← Matrix.sum_mul, ← ih, Matrix.sub_mul, Matrix.mul_sub]
    abel

/-- Ordered square-matrix chain product `A_0 A_1 ⋯ A_{m-1}` over `Matrix (Fin D) (Fin D) ℂ`. -/
def squareChainProd {D : ℕ} (A : ℕ → Matrix (Fin D) (Fin D) ℂ) : ℕ → Matrix (Fin D) (Fin D) ℂ
  | 0 => 1
  | m + 1 => squareChainProd A m * A m

/-- Explicit hybrid-chain form of Lemma 2 for square `D × D` matrices:
replacing the `k`-th factor with `A_k - B_k`, taking `B_ℓ` for `ℓ < k` and `A_ℓ` for `ℓ > k`. -/
def hybridChain {D : ℕ} (A B : ℕ → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    ℕ → Matrix (Fin D) (Fin D) ℂ :=
  fun ℓ => if ℓ < k then B ℓ else if ℓ = k then A k - B k else A ℓ

theorem lemma_2_square_chain_telescoping {D : ℕ} (A B : ℕ → Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    squareChainProd A N - squareChainProd B N =
      ∑ k : Fin N, squareChainProd (hybridChain A B k.val) N := by
  induction N with
  | zero =>
    simp [squareChainProd]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : squareChainProd (hybridChain A B N) (N + 1) =
        squareChainProd B N * (A N - B N) := by
      simp only [squareChainProd, hybridChain, lt_irrefl, ite_false, ite_true]
      congr 1
      have hagree : ∀ m : ℕ, m ≤ N →
          squareChainProd (hybridChain A B N) m = squareChainProd B m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [squareChainProd, ihm (by omega), hybridChain,
            show m < N by omega, ite_true]
      exact hagree N le_rfl
    have hprev : ∀ j : Fin N,
        squareChainProd (hybridChain A B j.val) (N + 1) =
          squareChainProd (hybridChain A B j.val) N * A N := by
      intro j
      simp only [squareChainProd, hybridChain,
        show ¬ N < j.val by omega, show N ≠ j.val by omega, ite_false]
    simp only [Fin.val_castSucc, Fin.val_last]
    simp_rw [hprev]
    rw [hlast, ← Finset.sum_mul, ← ih]
    dsimp only [squareChainProd]
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel

/-- Single-site MPO core `X_ℓ^{i_ℓ, j_ℓ} ∈ ℂ^{D × D}` for `i_ℓ, j_ℓ ∈ Fin 2` (Eq. (15)). -/
abbrev MPOCore (D : ℕ) := Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ

/-- Left-unfolding `L(X_ℓ) ∈ ℂ^{4 D × D}` of an MPO core `X_ℓ` (Eq. (D4)):
row index `(i, j, α) : Fin 2 × Fin 2 × Fin D`, column index `β : Fin D`. -/
def mpoLeftUnfold {D : ℕ} (X : MPOCore D) : Matrix (Fin 2 × Fin 2 × Fin D) (Fin D) ℂ :=
  Matrix.of fun r β => X r.1 r.2.1 r.2.2 β

/-- Rightmost-site unfolding `L(X_n) ∈ ℂ^{4 D × 1}` (column `0` of `mpoLeftUnfold`, Eq. (D4)). -/
def mpoLastUnfold {D : ℕ} (hD : 0 < D) (X : MPOCore D) : (Fin 2 × Fin 2 × Fin D) → ℂ :=
  fun r => X r.1 r.2.1 r.2.2 ⟨0, hD⟩

/-- Spectral (Euclidean `ℓ₂ → ℓ₂`) operator norm of a rectangular complex matrix `M ∈ ℂ^{m × n}`. -/
def rectOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap M‖

theorem rectOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) : 0 ≤ rectOpNorm M :=
  norm_nonneg _

theorem rectOpNorm_mulVec_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (v : n → ℂ) :
    ∑ a : m, ‖(M *ᵥ v) a‖ ^ 2 ≤ rectOpNorm M ^ 2 * ∑ b : n, ‖v b‖ ^ 2 := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap M
  have hle : ‖T (WithLp.toLp 2 v)‖ ≤ rectOpNorm M * ‖WithLp.toLp 2 v‖ := T.le_opNorm _
  have hsq : ‖T (WithLp.toLp 2 v)‖ ^ 2 ≤ (rectOpNorm M * ‖WithLp.toLp 2 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hlhs : ‖T (WithLp.toLp 2 v)‖ ^ 2 = ∑ a : m, ‖(M *ᵥ v) a‖ ^ 2 := by
    have hval : T (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := rfl
    rw [hval, EuclideanSpace.norm_sq_eq]
  have hrhs : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ b : n, ‖v b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [hlhs, mul_pow, hrhs] at hsq
  exact hsq

/-- Frobenius (Euclidean `ℓ₂`) norm of a complex vector `v : ι → ℂ`. -/
def vecFrobNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (∑ a : ι, ‖v a‖ ^ 2)

theorem vecFrobNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecFrobNorm v :=
  Real.sqrt_nonneg _

theorem vecFrobNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecFrobNorm v ^ 2 = ∑ a : ι, ‖v a‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Left-to-right matrix-product contraction of `n` MPO cores indexed by `Fin n → Fin 2 × Fin 2`
to a `D × D` bond matrix. -/
def mpoBondChain {D : ℕ} : (n : ℕ) → (Fin n → MPOCore D) → (Fin n → Fin 2 × Fin 2) →
    Matrix (Fin D) (Fin D) ℂ
  | 0, _, _ => 1
  | n + 1, X, idx =>
      X 0 (idx 0).1 (idx 0).2 *
        mpoBondChain n (fun ℓ => X ℓ.succ) (fun ℓ => idx ℓ.succ)

/-- Squared Frobenius norm of the `(α_0, 0)` column slice across all physical index strings
`idx : Fin n → Fin 2 × Fin 2`, i.e., `∑_{idx, α} |(mpoBondChain n X idx) α 0|²`. -/
def mpoColSliceNormSq {D : ℕ} (hD : 0 < D) (n : ℕ) (X : Fin n → MPOCore D) : ℝ :=
  ∑ idx : Fin n → Fin 2 × Fin 2, ∑ α : Fin D, ‖mpoBondChain n X idx α ⟨0, hD⟩‖ ^ 2

/-- Core right-to-left MPO contraction bound (`[30, Eq. (47)]` foundation):
for `n ≥ 1` sites and `D ≥ 1`,
`∑_{idx, α} |(X_0 ⋯ X_{n-1})_{α, 0}|² ≤ (∏_{ℓ=0}^{n-2} ‖L(X_ℓ)‖_op²) · ‖L(X_{n-1})‖_F²`. -/
theorem mpoColSliceNormSq_le {D : ℕ} (hD : 0 < D) :
    ∀ (m : ℕ) (X : Fin (m + 1) → MPOCore D),
      mpoColSliceNormSq hD (m + 1) X ≤
        (∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc)) ^ 2) *
          vecFrobNorm (mpoLastUnfold hD (X (Fin.last m))) ^ 2
  | 0, X => by
    unfold mpoColSliceNormSq
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, vecFrobNorm_sq]
    have hchain : ∀ idx : Fin 1 → Fin 2 × Fin 2, ∀ α : Fin D,
        mpoBondChain 1 X idx α ⟨0, hD⟩ = X 0 (idx 0).1 (idx 0).2 α ⟨0, hD⟩ := by
      intro idx α
      simp [mpoBondChain]
    simp_rw [hchain]
    have hsplit :
        (∑ idx : Fin 1 → Fin 2 × Fin 2, ∑ α : Fin D, ‖X 0 (idx 0).1 (idx 0).2 α ⟨0, hD⟩‖ ^ 2) =
        ∑ ab : Fin 2 × Fin 2, ∑ α : Fin D, ‖X 0 ab.1 ab.2 α ⟨0, hD⟩‖ ^ 2 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2 × Fin 2)) _ _ ?_
      intro idx
      rfl
    rw [hsplit]
    have hlast :
        (∑ r : Fin 2 × Fin 2 × Fin D, ‖mpoLastUnfold hD (X (Fin.last 0)) r‖ ^ 2) =
        ∑ ab : Fin 2 × Fin 2, ∑ α : Fin D, ‖X 0 ab.1 ab.2 α ⟨0, hD⟩‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      rfl
    rw [hlast]
  | m + 1, X => by
    have ih := mpoColSliceNormSq_le hD m (fun ℓ => X ℓ.succ)
    have hstep :
        mpoColSliceNormSq hD (m + 2) X ≤
          rectOpNorm (mpoLeftUnfold (X 0)) ^ 2 *
            mpoColSliceNormSq hD (m + 1) (fun ℓ => X ℓ.succ) := by
      unfold mpoColSliceNormSq
      let e : (Fin (m + 2) → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin (m + 1) → Fin 2 × Fin 2) :=
        Fin.consEquiv (fun _ => Fin 2 × Fin 2) |>.symm
      have he_eq :
          (∑ idx : Fin (m + 2) → Fin 2 × Fin 2, ∑ α : Fin D,
              ‖mpoBondChain (m + 2) X idx α ⟨0, hD⟩‖ ^ 2) =
          ∑ tail : Fin (m + 1) → Fin 2 × Fin 2,
            ∑ r : Fin 2 × Fin 2 × Fin D,
              ‖(mpoLeftUnfold (X 0) *ᵥ
                  (fun β => mpoBondChain (m + 1) (fun ℓ => X ℓ.succ) tail β ⟨0, hD⟩)) r‖ ^ 2 := by
        have hstep_e :
            (∑ idx : Fin (m + 2) → Fin 2 × Fin 2, ∑ α : Fin D,
                ‖mpoBondChain (m + 2) X idx α ⟨0, hD⟩‖ ^ 2) =
            ∑ p : (Fin 2 × Fin 2) × (Fin (m + 1) → Fin 2 × Fin 2), ∑ α : Fin D,
              ‖mpoBondChain (m + 2) X (e.symm p) α ⟨0, hD⟩‖ ^ 2 := by
          refine Fintype.sum_equiv e _ _ ?_
          intro idx
          simp
        rw [hstep_e, Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro tail _
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro α _
        have hcons : e.symm ((i, j), tail) = Fin.cons (i, j) tail := rfl
        rw [hcons]
        simp [mpoBondChain, mpoLeftUnfold, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [he_eq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro tail _
      exact rectOpNorm_mulVec_sq_le (mpoLeftUnfold (X 0))
        (fun β => mpoBondChain (m + 1) (fun ℓ => X ℓ.succ) tail β ⟨0, hD⟩)
    calc
      mpoColSliceNormSq hD (m + 2) X
          ≤ rectOpNorm (mpoLeftUnfold (X 0)) ^ 2 *
              mpoColSliceNormSq hD (m + 1) (fun ℓ => X ℓ.succ) := hstep
      _ ≤ rectOpNorm (mpoLeftUnfold (X 0)) ^ 2 *
            ((∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.succ.castSucc)) ^ 2) *
              vecFrobNorm (mpoLastUnfold hD (X (Fin.last m).succ)) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (∏ ℓ : Fin (m + 1), rectOpNorm (mpoLeftUnfold (X ℓ.castSucc)) ^ 2) *
            vecFrobNorm (mpoLastUnfold hD (X (Fin.last (m + 1)))) ^ 2 := by
          rw [Fin.prod_univ_succ]
          simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last]
          ring

/-- Canonical bijection between `Fin (2 ^ n)` and `n`-bit strings `Fin n → Fin 2`
(corresponding to the binary row/column indexing `i_1 ⋯ i_n` in p. 5 & footnote [47]). -/
def finPowTwoEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
  Fintype.equivOfCardEq (by simp)

/-- Equation (15): the `2^n × 2^n` operator contracted from `n` MPO cores `X : Fin n → MPOCore D`
via the `(0, 0)` boundary entry `(X_0^{i_0, j_0} ⋯ X_{n-1}^{i_{n-1}, j_{n-1}})_{0, 0}`
(identifying `X_0 ∈ ℂ^{1 × D}` with row `0` and `X_{n-1} ∈ ℂ^{D × 1}` with column `0`). -/
def mpoOperator {n D : ℕ} (hD : 0 < D) (X : Fin n → MPOCore D) : Operator (2 ^ n) :=
  Matrix.of fun r c =>
    let bi := finPowTwoEquiv n r
    let bj := finPowTwoEquiv n c
    mpoBondChain n X (fun ℓ => (bi ℓ, bj ℓ)) ⟨0, hD⟩ ⟨0, hD⟩

/-- The Frobenius norm squared of `mpoOperator hD X` is bounded by `mpoColSliceNormSq hD n X`. -/
theorem mpoOperator_frobNormSq_le_colSlice {n D : ℕ} (hD : 0 < D) (X : Fin n → MPOCore D) :
    frobNormSq (mpoOperator hD X) ≤ mpoColSliceNormSq hD n X := by
  rw [frobNormSq_eq_sum_normSq]
  unfold mpoOperator mpoColSliceNormSq
  let e : (Fin (2 ^ n) × Fin (2 ^ n)) ≃ (Fin n → Fin 2 × Fin 2) :=
    (Equiv.prodCongr (finPowTwoEquiv n) (finPowTwoEquiv n)).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  calc
    ∑ r : Fin (2 ^ n), ∑ c : Fin (2 ^ n),
        ‖mpoBondChain n X (fun ℓ => (finPowTwoEquiv n r ℓ, finPowTwoEquiv n c ℓ)) ⟨0, hD⟩ ⟨0, hD⟩‖ ^ 2
        = ∑ p : Fin (2 ^ n) × Fin (2 ^ n),
            ‖mpoBondChain n X (e p) ⟨0, hD⟩ ⟨0, hD⟩‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          rfl
    _ = ∑ idx : Fin n → Fin 2 × Fin 2, ‖mpoBondChain n X idx ⟨0, hD⟩ ⟨0, hD⟩‖ ^ 2 :=
          e.sum_comp (fun idx => ‖mpoBondChain n X idx ⟨0, hD⟩ ⟨0, hD⟩‖ ^ 2)
    _ ≤ ∑ idx : Fin n → Fin 2 × Fin 2, ∑ α : Fin D, ‖mpoBondChain n X idx α ⟨0, hD⟩‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro idx _
          exact Finset.single_le_sum
            (f := fun α : Fin D => ‖mpoBondChain n X idx α ⟨0, hD⟩‖ ^ 2)
            (fun α _ => sq_nonneg _) (Finset.mem_univ (⟨0, hD⟩ : Fin D))

/-- Submultiplicative MPO Frobenius norm bound:
`‖mpoOperator hD X‖_F ≤ (∏_{ℓ=0}^{m-1} ‖L(X_ℓ)‖_op) · ‖L(X_m)‖_F`. -/
theorem mpoOperator_frobNorm_le {m D : ℕ} (hD : 0 < D) (X : Fin (m + 1) → MPOCore D) :
    frobNorm (mpoOperator hD X) ≤
      (∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc))) *
        vecFrobNorm (mpoLastUnfold hD (X (Fin.last m))) := by
  have hsq : frobNormSq (mpoOperator hD X) ≤
      ((∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc))) *
        vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)))) ^ 2 := by
    rw [mul_pow, ← Finset.prod_pow]
    exact (mpoOperator_frobNormSq_le_colSlice hD X).trans (mpoColSliceNormSq_le hD m X)
  have hnn : 0 ≤ (∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc))) *
      vecFrobNorm (mpoLastUnfold hD (X (Fin.last m))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => rectOpNorm_nonneg _) (vecFrobNorm_nonneg _)
  rw [frobNorm]
  exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hnn])

/-- Hybrid MPO core sequence substituting `X_k - Y_k` at site `k`, `Y_ℓ` for `ℓ < k`,
and `X_ℓ` for `ℓ > k`. -/
def mpoHybridCores {n D : ℕ} (X Y : Fin n → MPOCore D) (k : Fin n) : Fin n → MPOCore D :=
  fun ℓ a b =>
    if ℓ.val < k.val then Y ℓ a b
    else if ℓ = k then X k a b - Y k a b
    else X ℓ a b

/-- Telescoping identity for `mpoBondChain` (MPO specialization of Appendix E Lemma 2). -/
theorem mpoBondChain_sub_eq_sum {D : ℕ} :
    ∀ (n : ℕ) (X Y : Fin n → MPOCore D) (idx : Fin n → Fin 2 × Fin 2),
      mpoBondChain n X idx - mpoBondChain n Y idx =
        ∑ k : Fin n, mpoBondChain n (mpoHybridCores X Y k) idx
  | 0, _, _, _ => by simp [mpoBondChain]
  | n + 1, X, Y, idx => by
    rw [Fin.sum_univ_succ]
    have hzero :
        mpoBondChain (n + 1) (mpoHybridCores X Y 0) idx =
          (X 0 (idx 0).1 (idx 0).2 - Y 0 (idx 0).1 (idx 0).2) *
            mpoBondChain n (fun ℓ => X ℓ.succ) (fun ℓ => idx ℓ.succ) := by
      simp only [mpoBondChain]
      have h0 : mpoHybridCores X Y 0 0 (idx 0).1 (idx 0).2 =
          X 0 (idx 0).1 (idx 0).2 - Y 0 (idx 0).1 (idx 0).2 := by
        simp [mpoHybridCores]
      have htail : (fun ℓ : Fin n => mpoHybridCores X Y 0 ℓ.succ) = (fun ℓ => X ℓ.succ) := by
        funext ℓ a b
        simp [mpoHybridCores, Fin.succ_ne_zero]
      rw [h0, htail]
    have hsucc : ∀ j : Fin n,
        mpoBondChain (n + 1) (mpoHybridCores X Y j.succ) idx =
          Y 0 (idx 0).1 (idx 0).2 *
            mpoBondChain n (mpoHybridCores (fun ℓ => X ℓ.succ) (fun ℓ => Y ℓ.succ) j)
              (fun ℓ => idx ℓ.succ) := by
      intro j
      simp only [mpoBondChain]
      have h0 : mpoHybridCores X Y j.succ 0 (idx 0).1 (idx 0).2 = Y 0 (idx 0).1 (idx 0).2 := by
        simp [mpoHybridCores]
      have htail :
          (fun ℓ : Fin n => mpoHybridCores X Y j.succ ℓ.succ) =
            mpoHybridCores (fun ℓ => X ℓ.succ) (fun ℓ => Y ℓ.succ) j := by
        funext ℓ a b
        simp [mpoHybridCores, Fin.val_succ, Fin.succ_inj]
      rw [h0, htail]
    simp_rw [hsucc]
    rw [hzero, ← Finset.mul_sum, ← mpoBondChain_sub_eq_sum n (fun ℓ => X ℓ.succ) (fun ℓ => Y ℓ.succ)]
    simp [mpoBondChain, Matrix.sub_mul, Matrix.mul_sub]

/-- Operator-level telescoping for MPOs:
`mpoOperator X - mpoOperator Y = ∑ k, mpoOperator (mpoHybridCores X Y k)`. -/
theorem mpoOperator_sub_eq_sum {n D : ℕ} (hD : 0 < D) (X Y : Fin n → MPOCore D) :
    mpoOperator hD X - mpoOperator hD Y =
      ∑ k : Fin n, mpoOperator hD (mpoHybridCores X Y k) := by
  ext r c
  simp only [Matrix.sub_apply, Matrix.sum_apply, mpoOperator, Matrix.of_apply]
  have h := mpoBondChain_sub_eq_sum n X Y (fun ℓ => (finPowTwoEquiv n r ℓ, finPowTwoEquiv n c ℓ))
  have hent := congrFun (congrFun h ⟨0, hD⟩) ⟨0, hD⟩
  simpa [Matrix.sub_apply, Matrix.sum_apply] using hent

/-- Left-contractive normalized MPO core predicate (Eq. (D4)):
`‖L(X_ℓ)‖_op ≤ 1` for `ℓ < n - 1` and `‖L(X_{n-1})‖_F ≤ 1`. -/
def IsLeftContractiveMPO {m D : ℕ} (hD : 0 < D) (X : Fin (m + 1) → MPOCore D) : Prop :=
  (∀ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc)) ≤ 1) ∧
  vecFrobNorm (mpoLastUnfold hD (X (Fin.last m))) ≤ 1

/-- Appendix E Eq. (E6)–(E7) & `[30, Eq. (47)]` MPO perturbation bound:
for any two left-contractive MPO core tuples `X, Y` on `m + 1` qubits,
`‖mpoOperator X - mpoOperator Y‖_F ≤ ∑_{ℓ=0}^{m-1} ‖L(X_ℓ) - L(Y_ℓ)‖_op + ‖L(X_m) - L(Y_m)‖_F`. -/
theorem mpo_perturbation_bound {m D : ℕ} (hD : 0 < D) (X Y : Fin (m + 1) → MPOCore D)
    (hX : IsLeftContractiveMPO hD X) (hY : IsLeftContractiveMPO hD Y) :
    frobNorm (mpoOperator hD X - mpoOperator hD Y) ≤
      (∑ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc) - mpoLeftUnfold (Y ℓ.castSucc))) +
        vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m))) := by
  rw [mpoOperator_sub_eq_sum hD X Y]
  have htri : ∀ (s : Finset (Fin (m + 1))) (F : Fin (m + 1) → Operator (2 ^ (m + 1))),
      frobNorm (∑ k ∈ s, F k) ≤ ∑ k ∈ s, frobNorm (F k) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [frobNorm_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)
  refine (htri Finset.univ _).trans ?_
  rw [Fin.sum_univ_castSucc]
  have hterm_lt : ∀ k : Fin m,
      frobNorm (mpoOperator hD (mpoHybridCores X Y k.castSucc)) ≤
        rectOpNorm (mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc)) := by
    intro k
    have hmain := mpoOperator_frobNorm_le hD (mpoHybridCores X Y k.castSucc)
    have hlast_eq : mpoLastUnfold hD (mpoHybridCores X Y k.castSucc (Fin.last m)) =
        mpoLastUnfold hD (X (Fin.last m)) := by
      funext r
      have hgt : ¬ m < k.val := by omega
      have hne : Fin.last m ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
      simp [mpoLastUnfold, mpoHybridCores, hgt, hne]
    have hlast_le1 : vecFrobNorm (mpoLastUnfold hD (mpoHybridCores X Y k.castSucc (Fin.last m))) ≤ 1 := by
      rw [hlast_eq]; exact hX.2
    have hprod_le :
        (∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (mpoHybridCores X Y k.castSucc ℓ.castSucc))) ≤
          rectOpNorm (mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk_eq : mpoLeftUnfold (mpoHybridCores X Y k.castSucc k.castSucc) =
          mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc) := by
        ext r β
        simp [mpoLeftUnfold, mpoHybridCores]
      rw [hk_eq]
      have hrest_le1 :
          (∏ ℓ ∈ Finset.univ.erase k,
            rectOpNorm (mpoLeftUnfold (mpoHybridCores X Y k.castSucc ℓ.castSucc))) ≤ 1 := by
        apply finset_prod_le_one_nonneg
        · intro ℓ _; exact rectOpNorm_nonneg _
        · intro ℓ hℓ
          have hne : ℓ ≠ k := (Finset.mem_erase.mp hℓ).1
          by_cases hlt : ℓ.val < k.val
          · have heq : mpoLeftUnfold (mpoHybridCores X Y k.castSucc ℓ.castSucc) =
                mpoLeftUnfold (Y ℓ.castSucc) := by
              ext r β; simp [mpoLeftUnfold, mpoHybridCores, hlt]
            rw [heq]; exact hY.1 ℓ
          · have hne' : ℓ.castSucc ≠ k.castSucc := fun h => hne (Fin.castSucc_inj.mp h)
            have heq : mpoLeftUnfold (mpoHybridCores X Y k.castSucc ℓ.castSucc) =
                mpoLeftUnfold (X ℓ.castSucc) := by
              ext r β; simp [mpoLeftUnfold, mpoHybridCores, hlt, hne']
            rw [heq]; exact hX.1 ℓ
      calc
        rectOpNorm (mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc)) *
            (∏ ℓ ∈ Finset.univ.erase k,
              rectOpNorm (mpoLeftUnfold (mpoHybridCores X Y k.castSucc ℓ.castSucc)))
            ≤ rectOpNorm (mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc)) * 1 :=
          mul_le_mul_of_nonneg_left hrest_le1 (rectOpNorm_nonneg _)
        _ = rectOpNorm (mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc)) := mul_one _
    calc
      frobNorm (mpoOperator hD (mpoHybridCores X Y k.castSucc))
          ≤ (∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (mpoHybridCores X Y k.castSucc ℓ.castSucc))) *
              vecFrobNorm (mpoLastUnfold hD (mpoHybridCores X Y k.castSucc (Fin.last m))) := hmain
      _ ≤ rectOpNorm (mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc)) * 1 :=
          mul_le_mul hprod_le hlast_le1 (vecFrobNorm_nonneg _) (rectOpNorm_nonneg _)
      _ = rectOpNorm (mpoLeftUnfold (X k.castSucc) - mpoLeftUnfold (Y k.castSucc)) := mul_one _
  have hterm_last :
      frobNorm (mpoOperator hD (mpoHybridCores X Y (Fin.last m))) ≤
        vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m))) := by
    have hmain := mpoOperator_frobNorm_le hD (mpoHybridCores X Y (Fin.last m))
    have hlast_eq : mpoLastUnfold hD (mpoHybridCores X Y (Fin.last m) (Fin.last m)) =
        mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m)) := by
      funext r
      simp [mpoLastUnfold, mpoHybridCores]
    have hprod_le1 :
        (∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (mpoHybridCores X Y (Fin.last m) ℓ.castSucc))) ≤ 1 := by
      apply finset_prod_le_one_nonneg
      · intro ℓ _; exact rectOpNorm_nonneg _
      · intro ℓ _
        have heq : mpoLeftUnfold (mpoHybridCores X Y (Fin.last m) ℓ.castSucc) =
            mpoLeftUnfold (Y ℓ.castSucc) := by
          ext r β; simp [mpoLeftUnfold, mpoHybridCores]
        rw [heq]; exact hY.1 ℓ
    rw [hlast_eq] at hmain
    calc
      frobNorm (mpoOperator hD (mpoHybridCores X Y (Fin.last m)))
          ≤ (∏ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (mpoHybridCores X Y (Fin.last m) ℓ.castSucc))) *
              vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m))) := hmain
      _ ≤ 1 * vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m))) :=
          mul_le_mul_of_nonneg_right hprod_le1 (vecFrobNorm_nonneg _)
      _ = vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m))) := one_mul _
  exact add_le_add (Finset.sum_le_sum fun k _ => hterm_lt k) hterm_last

/-- Appendix E, Lemma 3 (Eqs. (E3)–(E7)): explicit product `ε`-net construction for left-contractive
`n`-qubit MPOs of bond dimension `D ≥ 1`.
Given site-level `(ε / n)`-nets `net_ℓ` (`ℓ < n - 1`) obeying Eq. (E4) with
`|net_ℓ| ≤ ((4 + ε / n) / (ε / n))^(4 D²)` and a rightmost `(ε / n)`-net `net_last` obeying
Eq. (E5) with `|net_last| ≤ ((2 + ε / n) / (ε / n))^(4 D)`, their contracted product forms a finite
`ε`-net `N_MPO` of all left-contractive MPOs with cardinality at most `((4 n + ε) / ε)^(4 n D²)`. -/
theorem lemma_3_mpo_covering_number {m D : ℕ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε)
    (siteNets : Fin (m + 1) → Finset (MPOCore D))
    (hsite_contr : ∀ ℓ : Fin m, ∀ Y ∈ siteNets ℓ.castSucc, rectOpNorm (mpoLeftUnfold Y) ≤ 1)
    (hlast_contr : ∀ Y ∈ siteNets (Fin.last m), vecFrobNorm (mpoLastUnfold hD Y) ≤ 1)
    (hcover_site : ∀ ℓ : Fin m, ∀ X : MPOCore D, rectOpNorm (mpoLeftUnfold X) ≤ 1 →
      ∃ Y ∈ siteNets ℓ.castSucc,
        rectOpNorm (mpoLeftUnfold X - mpoLeftUnfold Y) ≤ ε / ((m + 1 : ℕ) : ℝ))
    (hcover_last : ∀ X : MPOCore D, vecFrobNorm (mpoLastUnfold hD X) ≤ 1 →
      ∃ Y ∈ siteNets (Fin.last m),
        vecFrobNorm (mpoLastUnfold hD X - mpoLastUnfold hD Y) ≤ ε / ((m + 1 : ℕ) : ℝ))
    (hcard_site : ∀ ℓ : Fin m,
      ((siteNets ℓ.castSucc).card : ℝ) ≤
        ((4 + ε / ((m + 1 : ℕ) : ℝ)) / (ε / ((m + 1 : ℕ) : ℝ))) ^ (4 * D ^ 2))
    (hcard_last :
      ((siteNets (Fin.last m)).card : ℝ) ≤
        ((2 + ε / ((m + 1 : ℕ) : ℝ)) / (ε / ((m + 1 : ℕ) : ℝ))) ^ (4 * D)) :
    ∃ N_MPO : Finset (Operator (2 ^ (m + 1))),
      (N_MPO.card : ℝ) ≤ ((4 * ((m + 1 : ℕ) : ℝ) + ε) / ε) ^ (4 * (m + 1) * D ^ 2) ∧
      ∀ X : Fin (m + 1) → MPOCore D, IsLeftContractiveMPO hD X →
        ∃ ρ_net ∈ N_MPO, frobNorm (mpoOperator hD X - ρ_net) ≤ ε := by
  let prodCores : Finset (Fin (m + 1) → MPOCore D) := Fintype.piFinset siteNets
  let N_MPO : Finset (Operator (2 ^ (m + 1))) := prodCores.image (mpoOperator hD)
  refine ⟨N_MPO, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    let ξ : ℝ := ε / ((m + 1 : ℕ) : ℝ)
    have hξ_pos : 0 < ξ := div_pos hε hn_pos
    have hbase_eq : (4 + ξ) / ξ = (4 * ((m + 1 : ℕ) : ℝ) + ε) / ε := by
      dsimp only [ξ]
      field_simp [hn_pos.ne', hε.ne']
    have hbase_ge1 : (1 : ℝ) ≤ (4 + ξ) / ξ := by
      rw [one_le_div hξ_pos]; linarith
    have hlast_le :
        ((siteNets (Fin.last m)).card : ℝ) ≤ ((4 + ξ) / ξ) ^ (4 * D ^ 2) := by
      have h1 : (2 + ξ) / ξ ≤ (4 + ξ) / ξ := div_le_div_of_nonneg_right (by linarith) hξ_pos.le
      have hD_le : 4 * D ≤ 4 * D ^ 2 := by nlinarith
      calc
        ((siteNets (Fin.last m)).card : ℝ) ≤ ((2 + ξ) / ξ) ^ (4 * D) := hcard_last
        _ ≤ ((4 + ξ) / ξ) ^ (4 * D) := pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ ((4 + ξ) / ξ) ^ (4 * D ^ 2) := pow_le_pow_right₀ hbase_ge1 hD_le
    have hcard_img : (N_MPO.card : ℝ) ≤ (prodCores.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hcard_prod : (prodCores.card : ℝ) = ∏ ℓ : Fin (m + 1), ((siteNets ℓ).card : ℝ) := by
      dsimp only [prodCores]
      rw [Fintype.card_piFinset]
      push_cast
      rfl
    calc
      (N_MPO.card : ℝ) ≤ ∏ ℓ : Fin (m + 1), ((siteNets ℓ).card : ℝ) := by
        rw [← hcard_prod]; exact hcard_img
      _ = (∏ ℓ : Fin m, ((siteNets ℓ.castSucc).card : ℝ)) * ((siteNets (Fin.last m)).card : ℝ) :=
        Fin.prod_univ_castSucc _
      _ ≤ (∏ _ℓ : Fin m, ((4 + ξ) / ξ) ^ (4 * D ^ 2)) * ((4 + ξ) / ξ) ^ (4 * D ^ 2) := by
        apply mul_le_mul _ hlast_le (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
        apply finset_prod_le_prod_nonneg
        · intro ℓ _; exact Nat.cast_nonneg _
        · intro ℓ _; exact hcard_site ℓ
      _ = (((4 + ξ) / ξ) ^ (4 * D ^ 2)) ^ (m + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ]
      _ = ((4 * ((m + 1 : ℕ) : ℝ) + ε) / ε) ^ (4 * (m + 1) * D ^ 2) := by
        rw [← pow_mul, hbase_eq]
        congr 1
        ring
  · intro X hX
    have hex_site : ∀ ℓ : Fin m, ∃ Y ∈ siteNets ℓ.castSucc,
        rectOpNorm (mpoLeftUnfold (X ℓ.castSucc) - mpoLeftUnfold Y) ≤ ε / ((m + 1 : ℕ) : ℝ) :=
      fun ℓ => hcover_site ℓ (X ℓ.castSucc) (hX.1 ℓ)
    have hex_last := hcover_last (X (Fin.last m)) hX.2
    choose Y_site hY_site_mem hY_site_err using hex_site
    obtain ⟨Y_last, hY_last_mem, hY_last_err⟩ := hex_last
    let Y : Fin (m + 1) → MPOCore D := Fin.lastCases Y_last Y_site
    have hY_mem : Y ∈ prodCores := by
      rw [Fintype.mem_piFinset]
      intro ℓ
      refine Fin.lastCases ?_ (fun j => ?_) ℓ
      · simpa [Y] using hY_last_mem
      · simpa [Y] using hY_site_mem j
    have hY_contr : IsLeftContractiveMPO hD Y := by
      refine ⟨fun ℓ => ?_, ?_⟩
      · have : Y ℓ.castSucc = Y_site ℓ := by simp [Y]
        rw [this]; exact hsite_contr ℓ _ (hY_site_mem ℓ)
      · have : Y (Fin.last m) = Y_last := by simp [Y]
        rw [this]; exact hlast_contr _ hY_last_mem
    refine ⟨mpoOperator hD Y, Finset.mem_image_of_mem _ hY_mem, ?_⟩
    have hpert := mpo_perturbation_bound hD X Y hX hY_contr
    have hsum_le :
        (∑ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc) - mpoLeftUnfold (Y ℓ.castSucc))) +
          vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m))) ≤ ε := by
      have h1 :
          (∑ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc) - mpoLeftUnfold (Y ℓ.castSucc))) ≤
            (m : ℝ) * (ε / ((m + 1 : ℕ) : ℝ)) := by
        calc
          ∑ ℓ : Fin m, rectOpNorm (mpoLeftUnfold (X ℓ.castSucc) - mpoLeftUnfold (Y ℓ.castSucc))
              ≤ ∑ _ℓ : Fin m, (ε / ((m + 1 : ℕ) : ℝ)) := by
                apply Finset.sum_le_sum
                intro ℓ _
                have : Y ℓ.castSucc = Y_site ℓ := by simp [Y]
                rw [this]; exact hY_site_err ℓ
          _ = (m : ℝ) * (ε / ((m + 1 : ℕ) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 :
          vecFrobNorm (mpoLastUnfold hD (X (Fin.last m)) - mpoLastUnfold hD (Y (Fin.last m))) ≤
            ε / ((m + 1 : ℕ) : ℝ) := by
        have : Y (Fin.last m) = Y_last := by simp [Y]
        rw [this]; exact hY_last_err
      have htot : (m : ℝ) * (ε / ((m + 1 : ℕ) : ℝ)) + ε / ((m + 1 : ℕ) : ℝ) = ε := by
        have hn_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        push_cast
        field_simp [hn_ne]
      linarith
    exact hpert.trans hsum_le

/-! ### Part 4: Appendix D, Theorem 4 (MPO-PCS), Optimal MPO-PCS, and Tables I–II asymptotics -/

/-- Equation (16): the set of `n`-qubit physical MPO states of bond dimension `D`. -/
def mpoDensitySet (n D : ℕ) (hD : 0 < D) : Set (Operator (2 ^ n)) :=
  {ρ : Operator (2 ^ n) | IsDensityOperator ρ ∧ ∃ X : Fin n → MPOCore D, mpoOperator hD X = ρ}

/-- Equation (17): two-step MPO projected classical shadow estimator
`ρ_MPO-PCS = P_simplex(SVD_D^{tt}(ρ_CS))`. -/
def mpopcsEstimator {d : ℕ} (P_simplex SVD_tt : Operator d → Operator d) (A : Operator d) :
    Operator d :=
  P_simplex (SVD_tt A)

/-- Affine hyperplane of unit-trace operators `{ρ : Tr(ρ) = 1}` (Appendix D, p. 12). -/
def traceOneSet (d : ℕ) : Set (Operator d) :=
  {ρ : Operator d | Matrix.trace ρ = 1}

theorem traceOneSet_convex (d : ℕ) : Convex ℝ (traceOneSet d) := by
  intro ρ hρ σ hσ a b _ _ hab
  show Matrix.trace (a • ρ + b • σ) = 1
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ, hσ]
  simp only [Complex.real_smul, mul_one]
  exact_mod_cast hab

/-- Appendix D Eq. (D3): two-step deterministic reduction for MPO-PCS.
Convex nonexpansiveness of `P_simplex` plus TT-SVD restricted-norm `(1 + √(n - 1))`-quasi-optimality
gives `‖ρ_MPO-PCS - ρ⋆‖_F ≤ (1 + √(n - 1)) ‖ρ_CS - ρ⋆‖_{F, S}`. -/
theorem mpopcs_two_step_restricted_bound {n : ℕ}
    {P_simplex SVD_tt : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP_simplex : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    (S_2D : Set (Operator (2 ^ n)))
    (A : Operator (2 ^ n)) {ρ : Operator (2 ^ n)} (hρ : IsDensityOperator ρ)
    (htt_quasi : frobNorm (SVD_tt A - ρ) ≤
      (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) * restrictedFrobNorm S_2D (A - ρ)) :
    frobNorm (mpopcsEstimator P_simplex SVD_tt A - ρ) ≤
      (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) * restrictedFrobNorm S_2D (A - ρ) :=
  ((simplex_projection_nonexpansive hP_simplex (SVD_tt A) hρ).2).trans htt_quasi

/-- Appendix D Eq. (D5) covering-number logarithm bound at `ε = 1/2`:
for every `n ≥ 2` and `D ≥ 1`, `((4 n + 1/2) / (1/2))^(4 n D²) = (8 n + 1)^(4 n D²)` obeys
`log(2 · |N_half|) ≤ 21 · n · D² · log n`. -/
theorem eqD5_mpo_covering_log_bound {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {N : ℕ} (hN_pos : 0 < N)
    (hN : (N : ℝ) ≤ ((4 * (n : ℝ) + 1 / 2) / (1 / 2)) ^ (4 * n * D ^ 2)) :
    Real.log (2 * (N : ℝ)) ≤ 21 * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsimp : (4 * (n : ℝ) + 1 / 2) / (1 / 2) = 8 * (n : ℝ) + 1 := by ring
  rw [hsimp] at hN
  have h8n_le : 8 * (n : ℝ) + 1 ≤ (n : ℝ) ^ 5 := by
    have h2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
    have h5 : 16 * (n : ℝ) ≤ (n : ℝ) ^ 5 := by
      have : (n : ℝ) ^ 5 = (n : ℝ) ^ 4 * (n : ℝ) := by ring
      nlinarith
    linarith
  have hlog_8n : Real.log (8 * (n : ℝ) + 1) ≤ 5 * Real.log (n : ℝ) := by
    calc
      Real.log (8 * (n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 5) :=
        Real.log_le_log (by linarith) h8n_le
      _ = 5 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_r
  have h1_le_nD2 : (1 : ℝ) ≤ (n : ℝ) * (D : ℝ) ^ 2 := by nlinarith
  rw [Real.log_mul (by norm_num) hN_rpos.ne']
  have hlogN : Real.log (N : ℝ) ≤ 20 * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) := by
    calc
      Real.log (N : ℝ) ≤ Real.log ((8 * (n : ℝ) + 1) ^ (4 * n * D ^ 2)) :=
        Real.log_le_log hN_rpos hN
      _ = ((4 * n * D ^ 2 : ℕ) : ℝ) * Real.log (8 * (n : ℝ) + 1) := Real.log_pow _ _
      _ ≤ ((4 * n * D ^ 2 : ℕ) : ℝ) * (5 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_8n (Nat.cast_nonneg _)
      _ = 20 * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) := by push_cast; ring
  nlinarith

/-- Theorem 4 (Eq. (18) & Appendix D Eq. (D6)): Frobenius recovery guarantee for two-step MPO-PCS
`ρ_MPO-PCS = P_simplex(SVD_D^{tt}(ρ_CS))` on `n ≥ 2` qubits with bond dimension `D ≥ 1`.
Combines the Lemma 3 `1/2`-net size `((4n + 1/2)/(1/2))^(4 n D²)` with the TT-SVD `(1 + √(n-1))`
factor to prove `‖ρ_MPO-PCS - ρ⋆‖_F ≤ 2 √(2352 (c + 1) n² D² log n / M)` with probability
`≥ 1 - exp(-c log(2 |N_half|))`. -/
theorem theorem_4_mpopcs_recovery {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_simplex SVD_tt : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP_simplex : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    (S_2D : Set (Operator (2 ^ n))) (h0 : (0 : Operator (2 ^ n)) ∈ S_2D)
    (hS : ∀ Z ∈ S_2D, frobNorm Z ≤ 1)
    {ρ : Operator (2 ^ n)} (hρ : IsDensityOperator ρ)
    (htt_quasi : ∀ A : Operator (2 ^ n),
      frobNorm (SVD_tt A - ρ) ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) * restrictedFrobNorm S_2D (A - ρ))
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ S_2D, ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ S_2D, ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ S_2D)
    (hN_card : (N_half.card : ℝ) ≤ ((4 * (n : ℝ) + 1 / 2) / (1 / 2)) ^ (4 * n * D ^ 2))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (hM_ge : 2352 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        frobNorm (mpopcsEstimator P_simplex SVD_tt (csEstimator S_snap z) - ρ) ≤
          2 * Real.sqrt (2352 * (c + 1) * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ))) := by
  have hlog_le := eqD5_mpo_covering_log_bound hn hD hN_nonempty.card_pos hN_card
  have hM_ge' : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤ (M : ℝ) := by
    have hmul : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤
        112 * (c + 1) * (21 * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    linarith
  have hconc := restricted_frobNorm_concentration p S_snap ρ S_2D h0 hS
    hN_nonempty hcover hcone hunbiased hmom hc hM hM_ge'
  have hfactor : 1 + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact (by norm_num : (1 : ℝ) = Real.sqrt 1).trans_le (Real.sqrt_le_sqrt this)
    have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show n - 1 ≤ n by omega))
    linarith
  refine hconc.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have htwo := mpopcs_two_step_restricted_bound hP_simplex S_2D (csEstimator S_snap z) hρ (htt_quasi _)
    have hsqrt_le :
        Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) ≤
          Real.sqrt (2352 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      have hmul := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 112 * (c + 1) by linarith)
      linarith
    have hcomb :
        2 * Real.sqrt (n : ℝ) *
          Real.sqrt (2352 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ)) =
        2 * Real.sqrt (2352 * (c + 1) * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ)) := by
      rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg n)]
      congr 2
      ring
    calc
      frobNorm (mpopcsEstimator P_simplex SVD_tt (csEstimator S_snap z) - ρ)
          ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              restrictedFrobNorm S_2D (csEstimator S_snap z - ρ) := htwo
      _ ≤ (2 * Real.sqrt (n : ℝ)) *
            Real.sqrt (2352 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ)) :=
          mul_le_mul hfactor (hz.trans hsqrt_le)
            (restrictedFrobNorm_nonneg h0 hS _) (by positivity)
      _ = 2 * Real.sqrt (2352 * (c + 1) * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ)) :=
          hcomb
  · intro z _ _; exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Table II (row 1): approximate MPO-PCS Frobenius copy complexity `M ≥ Ω(n² D² log n / ζ²)`. -/
theorem theorem_4_mpopcs_copies {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_simplex SVD_tt : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP_simplex : IsFrobProjection (simplexSet (2 ^ n)) P_simplex)
    (S_2D : Set (Operator (2 ^ n))) (h0 : (0 : Operator (2 ^ n)) ∈ S_2D)
    (hS : ∀ Z ∈ S_2D, frobNorm Z ≤ 1)
    {ρ : Operator (2 ^ n)} (hρ : IsDensityOperator ρ)
    (htt_quasi : ∀ A : Operator (2 ^ n),
      frobNorm (SVD_tt A - ρ) ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) * restrictedFrobNorm S_2D (A - ρ))
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ S_2D, ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ S_2D, ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ S_2D)
    (hN_card : (N_half.card : ℝ) ≤ ((4 * (n : ℝ) + 1 / 2) / (1 / 2)) ^ (4 * n * D ^ 2))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c ζ : ℝ} (hc : 0 < c) (hζ : 0 < ζ) (hζ_le : ζ ≤ 2 * Real.sqrt (n : ℝ))
    {M : ℕ} (hM : 0 < M)
    (hbudget :
      9408 * (c + 1) * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2 ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        frobNorm (mpopcsEstimator P_simplex SVD_tt (csEstimator S_snap z) - ρ) ≤ ζ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hζsq_le : ζ ^ 2 ≤ 4 * (n : ℝ) := by
    have h1 := pow_le_pow_left₀ hζ.le hζ_le 2
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at h1
    linarith
  have hM_ge : 2352 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (M : ℝ) := by
    have h1 : 2352 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) ≤
        9408 * (c + 1) * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hζ)]
      have hpos : 0 < 2352 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hζsq_le hpos.le
      nlinarith
    exact h1.trans hbudget
  have hthm := theorem_4_mpopcs_recovery hn hD p S_snap hP_simplex S_2D h0 hS hρ htt_quasi
    hN_nonempty hcover hcone hN_card hunbiased hmom hc hM hM_ge
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbound_le :
      2 * Real.sqrt (2352 * (c + 1) * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ)) ≤ ζ := by
    have hdiv :
        2352 * (c + 1) * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / (M : ℝ) ≤ (ζ / 2) ^ 2 := by
      rw [div_le_iff₀ hMpos]
      have hmul := mul_le_mul_of_nonneg_left hbudget (sq_nonneg ζ)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hζ).ne'] at hmul
      linarith [show (ζ / 2) ^ 2 * (M : ℝ) = (ζ ^ 2 * (M : ℝ)) / 4 by ring]
    have hsqrt := (Real.sqrt_le_sqrt hdiv).trans (by rw [Real.sqrt_sq (by linarith)])
    linarith
  refine hthm.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hbound_le
  · intro z _ _; exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Optimal MPO-PCS (p. 5 lines 538–542 & Table II row 2): using the exact optimal MPO projection
`P_{X_D}` removes the TT-SVD `√n` factor, yielding `O(√(n D² log n / M))` Frobenius error and
`M ≥ Ω(n D² log n / ζ²)` copies. -/
theorem optimal_mpopcs_copies {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hD0 : 0 < D)
    {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator (2 ^ n))
    {P_mpo : Operator (2 ^ n) → Operator (2 ^ n)}
    (hP_mpo : IsFrobProjection (mpoDensitySet n D hD0) P_mpo)
    {ρ : Operator (2 ^ n)} (hρ : ρ ∈ mpoDensitySet n D hD0)
    {N_half : Finset (Operator (2 ^ n))} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet (mpoDensitySet n D hD0),
      ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet (mpoDensitySet n D hD0), ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet (mpoDensitySet n D hD0))
    (hN_card : (N_half.card : ℝ) ≤ ((4 * (n : ℝ) + 1 / 2) / (1 / 2)) ^ (4 * n * D ^ 2))
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c ζ : ℝ} (hc : 0 < c) (hζ : 0 < ζ) (hζ2 : ζ ≤ 2) {M : ℕ} (hM : 0 < M)
    (hbudget :
      9408 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2 ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω => frobNorm (P_mpo (csEstimator S_snap z) - ρ) ≤ ζ) := by
  have hlog_le := eqD5_mpo_covering_log_bound hn hD hN_nonempty.card_pos hN_card
  have hbudget' : 448 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / ζ ^ 2 ≤ (M : ℝ) := by
    have h1 : 448 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤
        9408 * (c + 1) * (n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 448 * (c + 1) by linarith)
      linarith
    exact (div_le_div_of_nonneg_right h1 (sq_nonneg ζ)).trans hbudget
  exact theorem_1_pcs_sample_complexity p S_snap hP_mpo hρ hN_nonempty hcover hcone
    hunbiased hmom hc hζ hζ2 hM hbudget'

/-! ### Tables I–II Asymptotic Comparisons (`Filter.Tendsto`) -/

/-- Table II comparison: approximate MPO-PCS `n² D² log n / ζ²` strictly improves upon
previous Haar-random MPO QST `[30]` `n³ D² log n / ζ²` by an asymptotic factor `1 / n → 0`. -/
theorem mpopcs_beats_haar_qst_asymptotic {D : ℕ} (hD : 1 ≤ D) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2) /
          ((n : ℝ) ^ 3 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2))
      atTop (𝓝 0) := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev : (fun n : ℕ =>
      ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2) /
        ((n : ℝ) ^ 3 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2)) =ᶠ[atTop]
      (fun n : ℕ => ((n : ℝ))⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    field_simp [hn_pos.ne', hD_ne, hlog_ne, hζ.ne']
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.congr' hev.symm

/-- Table II comparison: optimal MPO-PCS `n D² log n / ζ²` improves upon approximate TT-SVD
MPO-PCS `n² D² log n / ζ²` by a further factor `1 / n → 0`. -/
theorem optimal_mpopcs_beats_approx_mpopcs_asymptotic {D : ℕ} (hD : 1 ≤ D) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2) /
          ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2))
      atTop (𝓝 0) := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev : (fun n : ℕ =>
      ((n : ℝ) * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2) /
        ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) / ζ ^ 2)) =ᶠ[atTop]
      (fun n : ℕ => ((n : ℝ))⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    field_simp [hn_pos.ne', hD_ne, hlog_ne, hζ.ne']
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.congr' hev.symm

/-- Table I comparison: low-rank PCS `2^n r` exponentially improves upon general/simplex PCS `4^n`
at fixed rank `r`, with ratio `r / 2^n → 0`. -/
theorem lrpcs_exponentially_beats_simplex_asymptotic (r : ℕ) :
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ n * (r : ℝ)) / (4 : ℝ) ^ n) atTop (𝓝 0) := by
  have heq : (fun n : ℕ => ((2 : ℝ) ^ n * (r : ℝ)) / (4 : ℝ) ^ n) =
      fun n : ℕ => (r : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [h4, one_div, inv_pow]
    field_simp [h2ne]
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (r : ℝ)

/-- Section III / Fig. 5 comparison: polynomial MPO-PCS scaling `n² D² log n` exponentially beats
low-rank PCS scaling `2^n r` as `n → ∞` for any fixed bond dimension `D` and rank `r ≥ 1`. -/
theorem mpopcs_exponentially_beats_lrpcs_asymptotic (D : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ)) / ((2 : ℝ) ^ n * (r : ℝ)))
      atTop (𝓝 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpoly : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
    exact hbase
  have hscaled : Tendsto (fun n : ℕ => ((D : ℝ) ^ 2 / (r : ℝ)) * (((n : ℝ) ^ 3) / (2 : ℝ) ^ n))
      atTop (𝓝 0) := by
    simpa using hpoly.const_mul ((D : ℝ) ^ 2 / (r : ℝ))
  refine squeeze_zero' ?_ ?_ hscaled
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have h1 : (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 * (D : ℝ) ^ 2 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.log (n : ℝ)) / ((2 : ℝ) ^ n * (r : ℝ)) ≤
        ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * (n : ℝ)) / ((2 : ℝ) ^ n * (r : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    refine h2.trans_eq ?_
    ring

end

end QatlibClassicalShadows.Papers.ProjectedCS25.StructuredProjectionsAndMPO
