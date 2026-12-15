/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.BatchMedianConfidence
public import QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
public import QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized-Measurement Unitary 2-Design Estimators, Collective Observables, and Resource Scaling

Formalizes Supplementary Material S.1 Eqs. (S.1)–(S.18) (pp. 7–9), Main Text p. 3
`F(t) = 6 ⟨p(t) p(0)⟩ - 1`, and the measurement-budget & tomography comparison (pp. 2, 4, Fig. 3(a))
of Yu et al., *Experimental estimation of the quantum Fisher information from randomized measurements*
(`arXiv:2104.00519v1`), directly reusing `BrickShad23.PauliFrame.{IsUnitary2Design, clifford1_isUnitary2Design}`,
`ElbenRandMeas19.UnitaryDesignsAndTwirls`, and
`Qatlib.Concepts.MonteCarloMean.FinDistBounds.BatchMedianConfidence`.

* **Part 1 (Eqs. (S.1)–(S.5) CUE / Unitary 2-Design Matrix-Element Moments)**:
  Proves unitary row normalization Eq. (S.2), first-order design moment Eqs. (S.3)–(S.4)
  `⟨U_{kl} U_{mn}^*⟩ = δ_{km} δ_{ln} / N`, and both forward (`twirl2`) and backward (`backTwirl2`)
  fourth-order Weingarten/Isserlis identities Eq. (S.5) directly from any finite unitary 2-design.
* **Part 2 (Eqs. (S.6)–(S.12) Born-Probability Overlap/Purity Estimators & Erratum `e002b`)**:
  Proves Eq. (S.8) `⟨P₁(k)⟩ = 1/N`, Eq. (S.11) `⟨P₁(k) P₂(k)⟩ = (1 + Tr(ρ₁ ρ₂)) / (N(N+1))`,
  distinct-outcome correlation `⟨P₁(k) P₂(k')⟩ = (N - Tr(ρ₁ ρ₂)) / (N(N²-1))` (`k ≠ k'`),
  unbiased inverse formula Eq. (S.12) `Tr(ρ₁ ρ₂) = N(N+1) ⟨P₁(k) P₂(k)⟩ - 1`, the single-qubit
  formula `F(t) = 6 ⟨p(t) p(0)⟩ - 1` (instantiated assumption-free on the 24-element Clifford group),
  and **Erratum `e002b`**: disproves the S.1 p. 7 assertion that Eqs. (S.5)/(S.12) apply verbatim
  to local product random unitaries via an explicit two-qubit (`N = 4`) orthogonal-state counterexample
  (`4·5·(1/36) - 1 = -4/9 ≠ 0`), bridging to `ElbenRandMeas19.local_2design_measured_overlap` for
  the valid local Hamming-kernel recovery.
* **Part 3 (Eqs. (S.13)–(S.18) Many-Body Collective Observable `ŝ_α`)**:
  Proves the binomial multiplicity identities for `N_A^m = C(K, m) (d - 1)^{K - m}`, Eq. (S.15)
  `⟨P₁(ŝ_α)⟩ = 1 / d`, closed forms for `C₁ = N(K + d - 1) / (K d²)`, `C₁ + C₂ = (N / d)²`,
  strict denominator positivity `C₁ N - (C₁ + C₂) = N² (d - 1) / (K d²) > 0`, Eq. (S.16a)
  cross-correlation, the exact inverse overlap formula Eq. (S.17), and the 8-ion (`K = 8, d = 2, N = 256`)
  specialization Eq. (S.18).
* **Part 4 (Finite-Sample Variance, Median-of-Means Confidence & `2^{2N}` Tomography Resource Comparison)**:
  Proves unbiasedness, range `[-1, N(N+1)-1]`, Popoviciu variance bound, Chebyshev sample-mean
  guarantee, and `BatchMedianConfidence` exponential confidence bound for `n = W · B` random settings
  (specializing to the NV single-qubit experiment `N = 2, n = 400`), plus the full state-tomography
  parameter count `4^N - 1 = 2^{2N} - 1` and exact asymptotic exponential separation
  `2^{a + b N} / 2^{2N} → 0` for every `b < 2` (covering the Fig. 3(a) empirical fits `b = 0.54 ± 0.19`
  and `b = 0.29 ± 0.15` with explicit crossover thresholds `N ≥ 5` and `N ≥ 4`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
open QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI

namespace QatlibClassicalShadows.Papers.RandomQFI21.RandomUnitaryEstimators

/-! ## Part 1: S.1 Eqs. (S.1)–(S.5) Unitary 1/2-Design Matrix-Element Moments -/

/-- S.1 Eqs. (S.1)–(S.2): a finite unitary matrix (`Uᴴ * U = 1`, hence `U * Uᴴ = 1`)
satisfies row normalization `∑_n U_{mn} U_{mn}^* = 1`. -/
theorem unitary_row_norm_eq_one {N : ℕ} {U : Operator N} (hU : Uᴴ * U = 1) (m : Fin N) :
    ∑ n : Fin N, U m n * star (U m n) = 1 := by
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (unitary_mem_unitaryGroup U hU)
  have h := congrFun (congrFun hUr m) m
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

/-- S.1 Eq. (S.4) (and diagonal case Eq. (S.3)): for any unitary 1-design `(μ, U)` on `Fin N`,
`⟨U_{kl} U_{mn}^*⟩ = δ_{km} δ_{ln} / N`. -/
theorem unitary1Design_moment_eqS4 {G : Type} [Fintype G] {N : ℕ}
    {μ : FinDist G} {U : G → Operator N} (h1 : IsUnitary1Design μ U)
    (k l m n : Fin N) :
    (∑ g : G, (μ.prob g : ℂ) * (U g k l * star (U g m n))) =
      (if k = m ∧ l = n then (1 : ℂ) else 0) / (N : ℂ) := by
  let E : Operator N := Matrix.single k m (1 : ℂ)
  have htw := congrFun (congrFun (h1.2 E) l) n
  have hlhs : twirl1 μ U E l n = ∑ g : G, (μ.prob g : ℂ) * (star (U g k l) * U g m n) := by
    simp only [twirl1, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, E]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single k]
      · simp [Matrix.single]
      · intro a _ ha; simp [Matrix.single, ha.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro b _ hb
      have h0 : ∀ a : Fin N, Matrix.single k m (1 : ℂ) a b = 0 := fun a => by
        simp [Matrix.single, hb.symm]
      simp [h0]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have htrE : E.trace = if k = m then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, E, Matrix.single]
    by_cases hkm : k = m
    · subst hkm
      rw [Finset.sum_eq_single k]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp only [hkm, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hak : k = a
      · subst hak; simp [Ne.symm hkm]
      · simp [hak]
  have hrhs : ((E.trace / (Fintype.card (Fin N) : ℂ)) • (1 : Operator N)) l n =
      (if k = m ∧ l = n then (1 : ℂ) else 0) / (N : ℂ) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fintype.card_fin, htrE]
    by_cases hkm : k = m <;> by_cases hln : l = n <;> simp [hkm, hln]
  rw [hlhs, hrhs] at htw
  have hconj := congrArg star htw
  have hstar_lhs :
      star (∑ g : G, (μ.prob g : ℂ) * (star (U g k l) * U g m n)) =
      ∑ g : G, (μ.prob g : ℂ) * (U g k l * star (U g m n)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  have hstar_rhs :
      star ((if k = m ∧ l = n then (1 : ℂ) else 0) / (N : ℂ)) =
      (if k = m ∧ l = n then (1 : ℂ) else 0) / (N : ℂ) := by
    rw [star_div₀]
    have hN : star (N : ℂ) = (N : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.star_def, Complex.conj_ofReal]
    rw [hN]
    split_ifs <;> simp
  rw [hstar_lhs, hstar_rhs] at hconj
  exact hconj

/-- S.1 Eq. (S.3): diagonal specialization `⟨|U_{mn}|²⟩ = 1 / N`. -/
theorem unitary1Design_diag_moment_eqS3 {G : Type} [Fintype G] {N : ℕ}
    {μ : FinDist G} {U : G → Operator N} (h1 : IsUnitary1Design μ U) (m n : Fin N) :
    (∑ g : G, (μ.prob g : ℂ) * (U g m n * star (U g m n))) = 1 / (N : ℂ) := by
  simpa using unitary1Design_moment_eqS4 h1 m n m n

/-- Helper: trace of `E_{mn} ⊗ E_{m'n'}` equals `δ_{mn} δ_{m'n'}`. -/
private theorem trace_single_kron_single {N : ℕ} (m n m' n' : Fin N) :
    (Matrix.single m n (1 : ℂ) ⊗ₖ Matrix.single m' n' (1 : ℂ)).trace =
      if m = n ∧ m' = n' then 1 else 0 := by
  rw [Matrix.trace_kronecker]
  have hsingle : ∀ a b : Fin N, (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
    intro a b
    simp only [Matrix.trace, Matrix.diag, Matrix.single]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxa : a = x
      · subst hxa; simp [Ne.symm hab]
      · simp [hxa]
  rw [hsingle m n, hsingle m' n']
  by_cases h1 : m = n <;> by_cases h2 : m' = n' <;> simp [h1, h2]

/-- Helper: `swapTrace (E_{mn} ⊗ E_{m'n'})` equals `δ_{m n'} δ_{m' n}`. -/
private theorem swapTrace_single_kron_single {N : ℕ} (m n m' n' : Fin N) :
    swapTrace (Matrix.single m n (1 : ℂ) ⊗ₖ Matrix.single m' n' (1 : ℂ)) =
      if m = n' ∧ m' = n then 1 else 0 := by
  unfold swapTrace
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Prod.swap_prod_mk, Matrix.single]
  by_cases h : m = n' ∧ m' = n
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single m']
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm'; exact absurd (Finset.mem_univ m') hm'
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : m = a ∧ n = b
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬(m' = n ∧ n' = m) := fun ⟨ha, hb⟩ => h ⟨hb.symm, ha⟩
      simp [h2]
    · simp [h1]

/-- **S.1 Eq. (S.5) (forward form used in Eq. (S.10))**: for any finite unitary 2-design `(μ, U)`
on `Fin N` (`2 ≤ N`),
`⟨U_{km} U_{kn}^* U_{k'm'} U_{k'n'}^*⟩ =
  (δ_{mn} δ_{m'n'} + δ_{kk'} δ_{mn'} δ_{m'n}) / (N² - 1) -
  (δ_{mn'} δ_{m'n} + δ_{kk'} δ_{mn} δ_{m'n'}) / (N (N² - 1))`. -/
theorem unitary2Design_fourth_moment_forward {G : Type} [Fintype G] {N : ℕ} (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    (k k' m n m' n' : Fin N) :
    (∑ g : G, (μ.prob g : ℂ) *
        (U g k m * star (U g k n) * U g k' m' * star (U g k' n'))) =
      ((if m = n ∧ m' = n' then (1 : ℂ) else 0) +
        (if k = k' ∧ m = n' ∧ m' = n then (1 : ℂ) else 0)) / ((N : ℂ) ^ 2 - 1) -
      ((if m = n' ∧ m' = n then (1 : ℂ) else 0) +
        (if k = k' ∧ m = n ∧ m' = n' then (1 : ℂ) else 0)) / ((N : ℂ) * ((N : ℂ) ^ 2 - 1)) := by
  let A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    Matrix.single m n (1 : ℂ) ⊗ₖ Matrix.single m' n' (1 : ℂ)
  have htw := congrFun (congrFun (h2.2 A) (k, k')) (k, k')
  have hlhs : twirl2 μ U A (k, k') (k, k') =
      ∑ g : G, (μ.prob g : ℂ) * (U g k m * star (U g k n) * U g k' m' * star (U g k' n')) := by
    simp only [twirl2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, A]
    rw [Finset.sum_eq_single (n, n')]
    · rw [Finset.sum_eq_single (m, m')]
      · simp [Matrix.single, star_mul']; ring
      · intro ⟨a, b⟩ _ hab
        have hcond : m ≠ a ∨ m' ≠ b := by
          by_contra hc; push Not at hc
          exact hab (Prod.ext hc.1.symm hc.2.symm)
        rcases hcond with ha | hb
        · simp [Matrix.single, ha]
        · simp [Matrix.single, hb]
      · intro hmem; exact absurd (Finset.mem_univ (m, m')) hmem
    · intro ⟨c, d⟩ _ hcd
      have hzero : ∀ p : Fin N × Fin N,
          Matrix.single m n (1 : ℂ) p.1 c * Matrix.single m' n' (1 : ℂ) p.2 d = 0 := by
        intro ⟨a, b⟩
        have hcond : ¬(n = c) ∨ ¬(n' = d) := by
          by_contra hc; push Not at hc
          exact hcd (Prod.ext hc.1.symm hc.2.symm)
        rcases hcond with h1 | h2'
        · simp [Matrix.single, h1]
        · simp [Matrix.single, h2']
      simp [hzero]
    · intro hmem; exact absurd (Finset.mem_univ (n, n')) hmem
  rw [hlhs] at htw
  rw [htw]
  unfold haarTwirl2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, swapOp,
    Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, ↓reduceIte, Fintype.card_fin,
    A, trace_single_kron_single, swapTrace_single_kron_single]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (N : ℂ) ^ 2 - 1 ≠ 0 := by
    have hge : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hre : ((N : ℂ) ^ 2 - 1).re = (N : ℝ) ^ 2 - 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.ofReal_re]
    intro hz
    have := congrArg Complex.re hz
    rw [hre, Complex.zero_re] at this
    linarith
  by_cases hkk : k = k'
  · subst hkk
    simp only [↓reduceIte, true_and, mul_one]
    field_simp [hN0, hN2]; ring
  · simp only [hkk, show k' ≠ k from Ne.symm hkk, false_and, ↓reduceIte, mul_one, mul_zero, add_zero]
    field_simp [hN0, hN2]

/-- **S.1 Eq. (S.5) (exact printed index ordering)**: for any finite unitary 2-design `(μ, U)` on
`Fin N` (`2 ≤ N`),
`⟨U_{mk} U_{nk}^* U_{m'k'} U_{n'k'}^*⟩ =
  (δ_{mn} δ_{m'n'} + δ_{kk'} δ_{mn'} δ_{m'n}) / (N² - 1) -
  (δ_{mn'} δ_{m'n} + δ_{kk'} δ_{mn} δ_{m'n'}) / (N (N² - 1))`. -/
theorem unitary2Design_fourth_moment_eqS5 {G : Type} [Fintype G] {N : ℕ} (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    (m n k m' n' k' : Fin N) :
    (∑ g : G, (μ.prob g : ℂ) *
        (U g m k * star (U g n k) * U g m' k' * star (U g n' k'))) =
      ((if m = n ∧ m' = n' then (1 : ℂ) else 0) +
        (if k = k' ∧ m = n' ∧ m' = n then (1 : ℂ) else 0)) / ((N : ℂ) ^ 2 - 1) -
      ((if m = n' ∧ m' = n then (1 : ℂ) else 0) +
        (if k = k' ∧ m = n ∧ m' = n' then (1 : ℂ) else 0)) / ((N : ℂ) * ((N : ℂ) ^ 2 - 1)) := by
  have h2H : IsUnitary2Design μ (fun g => (U g)ᴴ) := by
    refine ⟨fun g => ?_, fun A => ?_⟩
    · rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp (unitary_mem_unitaryGroup (U g) (h2.1 g))
    · have hbt := unitary2Design_backTwirl2 μ U h2 A
      have heq : twirl2 μ (fun g => (U g)ᴴ) A = backTwirl2 μ U A := by
        unfold twirl2 backTwirl2
        refine Finset.sum_congr rfl fun g _ => ?_
        congr 2
        ext ⟨a, b⟩ ⟨c, d⟩
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [heq, hbt]
  have hfwd := unitary2Design_fourth_moment_forward hN h2H k k' m n m' n'
  have hconj := congrArg star hfwd
  have hlhs :
      star (∑ g : G, (μ.prob g : ℂ) *
          ((U g)ᴴ k m * star ((U g)ᴴ k n) * (U g)ᴴ k' m' * star ((U g)ᴴ k' n'))) =
      ∑ g : G, (μ.prob g : ℂ) *
          (U g m k * star (U g n k) * U g m' k' * star (U g n' k')) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
  have hrhs_real : ∀ (P : Prop) [Decidable P],
      star (if P then (1 : ℂ) else 0) = if P then (1 : ℂ) else 0 := by
    intro P _; split_ifs <;> simp
  have hN_star : star (N : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.star_def, Complex.conj_ofReal]
  have hrhs :
      star (((if m = n ∧ m' = n' then (1 : ℂ) else 0) +
          (if k = k' ∧ m = n' ∧ m' = n then (1 : ℂ) else 0)) / ((N : ℂ) ^ 2 - 1) -
        ((if m = n' ∧ m' = n then (1 : ℂ) else 0) +
          (if k = k' ∧ m = n ∧ m' = n' then (1 : ℂ) else 0)) / ((N : ℂ) * ((N : ℂ) ^ 2 - 1))) =
      ((if m = n ∧ m' = n' then (1 : ℂ) else 0) +
          (if k = k' ∧ m = n' ∧ m' = n then (1 : ℂ) else 0)) / ((N : ℂ) ^ 2 - 1) -
        ((if m = n' ∧ m' = n then (1 : ℂ) else 0) +
          (if k = k' ∧ m = n ∧ m' = n' then (1 : ℂ) else 0)) / ((N : ℂ) * ((N : ℂ) ^ 2 - 1)) := by
    simp only [star_sub, star_div₀, star_add, star_mul', star_pow, star_one, hN_star, hrhs_real]
  rw [hlhs, hrhs] at hconj
  exact hconj

/-! ## Part 2: S.1 Eqs. (S.6)–(S.12) Born-Probability Estimators, Qubit `6⟨p(t)p(0)⟩ - 1`, & Erratum `e002b` -/

/-- S.1 Eq. (S.7): Born outcome probability `P(k | U, ρ) = Tr(|k⟩⟨k| U ρ U†) = Re ((U ρ U†)_{kk})`. -/
def bornProb {N : ℕ} (U ρ : Operator N) (k : Fin N) : ℝ :=
  ((U * ρ * Uᴴ) k k).re

/-- S.1 Eq. (S.7) explicit expansion: `(U ρ U†)_{kk} = ∑_{m,n} ρ_{mn} U_{km} U_{kn}^*`. -/
theorem bornProb_complex_eqS7 {N : ℕ} (U ρ : Operator N) (k : Fin N) :
    (U * ρ * Uᴴ) k k = ∑ m : Fin N, ∑ n : Fin N, ρ m n * U k m * star (U k n) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

/-- For any positive semidefinite `ρ`, the diagonal entry `(U ρ U†)_{kk}` is real and nonnegative,
and `bornProb U ρ k ≤ 1` when `ρ` is a density operator and `U` is unitary. -/
theorem bornProb_bounds {N : ℕ} {U ρ : Operator N} (hU : Uᴴ * U = 1)
    (hρ : IsDensityOperator ρ) (k : Fin N) :
    0 ≤ bornProb U ρ k ∧ bornProb U ρ k ≤ 1 ∧ ((U * ρ * Uᴴ) k k).im = 0 := by
  have hpsd : (U * ρ * Uᴴ).PosSemidef := hρ.1.mul_mul_conjTranspose_same U
  have hdiag : 0 ≤ (U * ρ * Uᴴ) k k := hpsd.diag_nonneg (i := k)
  have ⟨hre_nn, him0⟩ := Complex.nonneg_iff.mp hdiag
  refine ⟨hre_nn, ?_, him0.symm⟩
  have htr : (U * ρ * Uᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hρ.2]
  have hsum : ∑ j : Fin N, bornProb U ρ j = 1 := by
    have h := congrArg Complex.re htr
    simpa [bornProb, Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have hall : ∀ j : Fin N, 0 ≤ bornProb U ρ j := fun j =>
    (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := j))).1
  calc bornProb U ρ k ≤ ∑ j : Fin N, bornProb U ρ j :=
        Finset.single_le_sum (fun j _ => hall j) (Finset.mem_univ k)
    _ = 1 := hsum

/-- **S.1 Eq. (S.8)**: for any unitary 1-design `(μ, U)` and density operator `ρ`,
`⟨P₁(k)⟩ = 1 / N`. -/
theorem expect_bornProb_eqS8 {G : Type} [Fintype G] {N : ℕ}
    {μ : FinDist G} {U : G → Operator N} (h1 : IsUnitary1Design μ U)
    {ρ : Operator N} (hρ : IsDensityOperator ρ) (k : Fin N) :
    (∑ g : G, μ.prob g * bornProb (U g) ρ k) = 1 / (N : ℝ) := by
  have hcomplex :
      (∑ g : G, (μ.prob g : ℂ) * (U g * ρ * (U g)ᴴ) k k) = 1 / (N : ℂ) := by
    simp_rw [bornProb_complex_eqS7, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin N,
        (∑ g : G, ∑ n : Fin N, (μ.prob g : ℂ) * (ρ m n * U g k m * star (U g k n))) =
        ∑ n : Fin N, ρ m n * ∑ g : G, (μ.prob g : ℂ) * (U g k m * star (U g k n)) := fun m => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    simp_rw [hinner]
    have hmom : ∀ m n : Fin N,
        ρ m n * (∑ g : G, (μ.prob g : ℂ) * (U g k m * star (U g k n))) =
        if m = n then ρ m m / (N : ℂ) else 0 := fun m n => by
      rw [unitary1Design_moment_eqS4 h1 k m k n]
      by_cases hmn : m = n
      · subst hmn; simp [div_eq_mul_inv]
      · simp [hmn]
    simp_rw [hmom]
    have hdiag : ∀ m : Fin N, (∑ n : Fin N, if m = n then ρ m m / (N : ℂ) else 0) =
        ρ m m / (N : ℂ) := fun m => by
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; simp [hnm.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    simp_rw [hdiag, ← Finset.sum_div]
    change ρ.trace / (N : ℂ) = 1 / (N : ℂ)
    rw [hρ.2]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.re_ofReal_mul] at hre
  have h1N : (1 / (N : ℂ)).re = 1 / (N : ℝ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [h1N] at hre
  exact hre

/-- General two-outcome Born-probability correlation for any unitary 2-design `(μ, U)` on
`Fin N` (`2 ≤ N`):
- if `k = k'`: `⟨P₁(k) P₂(k)⟩ = (1 + Re Tr(ρ₁ ρ₂)) / (N (N + 1))` (S.1 Eq. (S.11));
- if `k ≠ k'`: `⟨P₁(k) P₂(k')⟩ = (N - Re Tr(ρ₁ ρ₂)) / (N (N² - 1))` (used in S.1 Eq. (S.16a)). -/
theorem expect_bornProb_prod_general {G : Type} [Fintype G] {N : ℕ} (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂)
    (k k' : Fin N) :
    (∑ g : G, μ.prob g * (bornProb (U g) ρ₁ k * bornProb (U g) ρ₂ k')) =
      if k = k' then (1 + (ρ₁ * ρ₂).trace.re) / ((N : ℝ) * ((N : ℝ) + 1))
      else ((N : ℝ) - (ρ₁ * ρ₂).trace.re) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) := by
  have hcomplex :
      (∑ g : G, (μ.prob g : ℂ) * ((U g * ρ₁ * (U g)ᴴ) k k * (U g * ρ₂ * (U g)ᴴ) k' k')) =
      if k = k' then (1 + (ρ₁ * ρ₂).trace) / ((N : ℂ) * ((N : ℂ) + 1))
      else ((N : ℂ) - (ρ₁ * ρ₂).trace) / ((N : ℂ) * ((N : ℂ) ^ 2 - 1)) := by
    have hexpand : ∀ g : G,
        (μ.prob g : ℂ) * ((U g * ρ₁ * (U g)ᴴ) k k * (U g * ρ₂ * (U g)ᴴ) k' k') =
        ∑ m : Fin N, ∑ n : Fin N, ∑ m' : Fin N, ∑ n' : Fin N,
          ρ₁ m n * ρ₂ m' n' *
            ((μ.prob g : ℂ) * (U g k m * star (U g k n) * U g k' m' * star (U g k' n'))) := fun g => by
      rw [bornProb_complex_eqS7, bornProb_complex_eqS7]
      set B : ℂ := ∑ m' : Fin N, ∑ n' : Fin N, ρ₂ m' n' * U g k' m' * star (U g k' n')
      calc (μ.prob g : ℂ) * ((∑ m : Fin N, ∑ n : Fin N, ρ₁ m n * U g k m * star (U g k n)) * B)
          = ∑ m : Fin N, (μ.prob g : ℂ) * ((∑ n : Fin N, ρ₁ m n * U g k m * star (U g k n)) * B) := by
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ m : Fin N, ∑ n : Fin N, (μ.prob g : ℂ) * ((ρ₁ m n * U g k m * star (U g k n)) * B) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ m : Fin N, ∑ n : Fin N, ∑ m' : Fin N, ∑ n' : Fin N,
              ρ₁ m n * ρ₂ m' n' *
                ((μ.prob g : ℂ) * (U g k m * star (U g k n) * U g k' m' * star (U g k' n'))) := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
              simp only [B, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun n' _ => by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap1 : ∀ m : Fin N,
        (∑ g : G, ∑ n : Fin N, ∑ m' : Fin N, ∑ n' : Fin N,
          ρ₁ m n * ρ₂ m' n' *
            ((μ.prob g : ℂ) * (U g k m * star (U g k n) * U g k' m' * star (U g k' n')))) =
        ∑ n : Fin N, ∑ m' : Fin N, ∑ n' : Fin N,
          ρ₁ m n * ρ₂ m' n' *
            ∑ g : G, (μ.prob g : ℂ) * (U g k m * star (U g k n) * U g k' m' * star (U g k' n')) := by
      intro m
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n' _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [hswap1, unitary2Design_fourth_moment_forward hN h2 k k']
    have hC_diag :
        (∑ m : Fin N, ∑ n : Fin N, ∑ m' : Fin N, ∑ n' : Fin N,
          ρ₁ m n * ρ₂ m' n' * (if m = n ∧ m' = n' then (1 : ℂ) else 0)) = 1 := by
      have hs1 : ∀ m n m' : Fin N,
          (∑ n' : Fin N, ρ₁ m n * ρ₂ m' n' * (if m = n ∧ m' = n' then (1 : ℂ) else 0)) =
          if m = n then ρ₁ m m * ρ₂ m' m' else 0 := fun m n m' => by
        by_cases hmn : m = n
        · subst hmn
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_eq_single m']
          · simp
          · intro n' _ hn'; simp [hn'.symm]
          · intro hm'; exact absurd (Finset.mem_univ m') hm'
        · simp [hmn]
      simp_rw [hs1]
      have h2' : ∀ m : Fin N,
          (∑ n : Fin N, ∑ m' : Fin N, if m = n then ρ₁ m m * ρ₂ m' m' else 0) =
          ρ₁ m m * ρ₂.trace := fun m => by
        rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, ← Finset.mul_sum]; rfl
        · intro n _ hn; simp [hn.symm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      simp_rw [h2', ← Finset.sum_mul, h2ρ.2, mul_one]
      exact h1.2
    have hC_swap :
        (∑ m : Fin N, ∑ n : Fin N, ∑ m' : Fin N, ∑ n' : Fin N,
          ρ₁ m n * ρ₂ m' n' * (if m = n' ∧ m' = n then (1 : ℂ) else 0)) = (ρ₁ * ρ₂).trace := by
      have hs1 : ∀ m n m' : Fin N,
          (∑ n' : Fin N, ρ₁ m n * ρ₂ m' n' * (if m = n' ∧ m' = n then (1 : ℂ) else 0)) =
          if m' = n then ρ₁ m n * ρ₂ n m else 0 := fun m n m' => by
        by_cases h' : m' = n
        · subst h'
          simp only [and_true, ↓reduceIte]
          rw [Finset.sum_eq_single m]
          · simp
          · intro n' _ hn'; simp [hn'.symm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        · simp [h']
      simp_rw [hs1]
      have h2' : ∀ m n : Fin N,
          (∑ m' : Fin N, if m' = n then ρ₁ m n * ρ₂ n m else 0) = ρ₁ m n * ρ₂ n m := fun m n => by
        rw [Finset.sum_eq_single n]
        · simp
        · intro m' _ hm'; simp [hm']
        · intro hn; exact absurd (Finset.mem_univ n) hn
      simp_rw [h2']
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNp1 : (N : ℂ) + 1 ≠ 0 := by
      have hre : ((N : ℂ) + 1).re = (N : ℝ) + 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]
      intro hz
      have h0 := congrArg Complex.re hz
      rw [hre, Complex.zero_re] at h0
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hN2 : (N : ℂ) ^ 2 - 1 ≠ 0 := by
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hre : ((N : ℂ) ^ 2 - 1).re = (N : ℝ) ^ 2 - 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.ofReal_re]
      intro hz; have h0 := congrArg Complex.re hz; rw [hre, Complex.zero_re] at h0; nlinarith
    by_cases hkk : k = k'
    · subst hkk
      simp only [true_and, ↓reduceIte]
      have hterm : ∀ m n m' n' : Fin N,
          ρ₁ m n * ρ₂ m' n' *
            (((if m = n ∧ m' = n' then (1 : ℂ) else 0) + (if m = n' ∧ m' = n then (1 : ℂ) else 0)) /
              ((N : ℂ) ^ 2 - 1) -
            ((if m = n' ∧ m' = n then (1 : ℂ) else 0) + (if m = n ∧ m' = n' then (1 : ℂ) else 0)) /
              ((N : ℂ) * ((N : ℂ) ^ 2 - 1))) =
          ((ρ₁ m n * ρ₂ m' n' * (if m = n ∧ m' = n' then (1 : ℂ) else 0)) +
           (ρ₁ m n * ρ₂ m' n' * (if m = n' ∧ m' = n then (1 : ℂ) else 0))) /
            ((N : ℂ) * ((N : ℂ) + 1)) := fun m n m' n' => by
        field_simp [hN0, hNp1, hN2]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [hC_diag, hC_swap]
    · simp only [hkk, false_and, ↓reduceIte, add_zero]
      have hterm : ∀ m n m' n' : Fin N,
          ρ₁ m n * ρ₂ m' n' *
            ((if m = n ∧ m' = n' then (1 : ℂ) else 0) / ((N : ℂ) ^ 2 - 1) -
             (if m = n' ∧ m' = n then (1 : ℂ) else 0) / ((N : ℂ) * ((N : ℂ) ^ 2 - 1))) =
          ((N : ℂ) * (ρ₁ m n * ρ₂ m' n' * (if m = n ∧ m' = n' then (1 : ℂ) else 0)) -
           (ρ₁ m n * ρ₂ m' n' * (if m = n' ∧ m' = n then (1 : ℂ) else 0))) /
            ((N : ℂ) * ((N : ℂ) ^ 2 - 1)) := fun m n m' n' => by
        field_simp [hN0, hN2]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hC_diag, hC_swap, mul_one]
  -- Extract real part using `Im((U ρ U†)_{kk}) = 0`.
  have hlhs_re :
      (∑ g : G, (μ.prob g : ℂ) * ((U g * ρ₁ * (U g)ᴴ) k k * (U g * ρ₂ * (U g)ᴴ) k' k')).re =
      ∑ g : G, μ.prob g * (bornProb (U g) ρ₁ k * bornProb (U g) ρ₂ k') := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have him1 := (bornProb_bounds (h2.1 g) h1 k).2.2
    have him2 := (bornProb_bounds (h2.1 g) h2ρ k').2.2
    rw [Complex.re_ofReal_mul, Complex.mul_re, him1, him2, mul_zero, sub_zero]
    rfl
  have hre := congrArg Complex.re hcomplex
  rw [hlhs_re] at hre
  rw [hre]
  by_cases hkk : k = k'
  · simp only [hkk, ↓reduceIte]
    have hd : ((N : ℂ) * ((N : ℂ) + 1)) = ((((N : ℝ) * ((N : ℝ) + 1) : ℝ)) : ℂ) := by push_cast; ring
    rw [hd, Complex.div_ofReal_re, Complex.add_re, Complex.one_re]
  · simp only [hkk, ↓reduceIte]
    have hd : ((N : ℂ) * ((N : ℂ) ^ 2 - 1)) = ((((N : ℝ) * ((N : ℝ) ^ 2 - 1) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hd, Complex.div_ofReal_re, Complex.sub_re]
    have hNre : (N : ℂ).re = (N : ℝ) := by rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    rw [hNre]

/-- **S.1 Eq. (S.11)**: same-outcome Born correlation
`⟨P₁(k) P₂(k)⟩ = (1 + Re Tr(ρ₁ ρ₂)) / (N (N + 1))`. -/
theorem expect_bornProb_prod_eqS11 {G : Type} [Fintype G] {N : ℕ} (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂)
    (k : Fin N) :
    (∑ g : G, μ.prob g * (bornProb (U g) ρ₁ k * bornProb (U g) ρ₂ k)) =
      (1 + (ρ₁ * ρ₂).trace.re) / ((N : ℝ) * ((N : ℝ) + 1)) := by
  simpa using expect_bornProb_prod_general hN h2 h1 h2ρ k k

/-- **S.1 Eq. (S.12)**: unbiased randomized-measurement overlap estimator
`Re Tr(ρ₁ ρ₂) = N (N + 1) ⟨P₁(k) P₂(k)⟩ - 1`. -/
theorem overlap_from_bornProb_eqS12 {G : Type} [Fintype G] {N : ℕ} (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂)
    (k : Fin N) :
    (ρ₁ * ρ₂).trace.re =
      (N : ℝ) * ((N : ℝ) + 1) *
        (∑ g : G, μ.prob g * (bornProb (U g) ρ₁ k * bornProb (U g) ρ₂ k)) - 1 := by
  rw [expect_bornProb_prod_eqS11 hN h2 h1 h2ρ k]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  field_simp [hNpos.ne', hNp1.ne']; ring

/-- **S.1 Eq. (S.12) purity specialization**: `Re Tr(ρ²) = N (N + 1) ⟨P(k)²⟩ - 1`. -/
theorem purity_from_bornProb_eqS12 {G : Type} [Fintype G] {N : ℕ} (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ : Operator N} (hρ : IsDensityOperator ρ) (k : Fin N) :
    (ρ * ρ).trace.re =
      (N : ℝ) * ((N : ℝ) + 1) *
        (∑ g : G, μ.prob g * (bornProb (U g) ρ k ^ 2)) - 1 := by
  simpa [sq] using overlap_from_bornProb_eqS12 hN h2 hρ hρ k

/-- **Main Text p. 3 single-qubit fidelity formula**: for `N = 2` and any single-qubit 2-design,
`F(t) = Re Tr(ρ(t) ρ(0)) = 6 ⟨p(t) p(0)⟩ - 1`. -/
theorem qubit_fidelity_six_avg_sub_one {G : Type} [Fintype G]
    {μ : FinDist G} {U : G → Operator 2} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator 2} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂) :
    (ρ₁ * ρ₂).trace.re =
      6 * (∑ g : G, μ.prob g * (bornProb (U g) ρ₁ 0 * bornProb (U g) ρ₂ 0)) - 1 := by
  have h := overlap_from_bornProb_eqS12 (by omega : 2 ≤ 2) h2 h1 h2ρ 0
  norm_num at h
  exact h

/-- Assumption-free instantiation of Main Text p. 3 `F(t) = 6 ⟨p(t) p(0)⟩ - 1` on the concrete
24-element single-qubit Clifford group (`BrickShad23.PauliFrame.clifford1_isUnitary2Design`). -/
theorem clifford1_qubit_fidelity_six_avg_sub_one
    {ρ₁ ρ₂ : Operator 2} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂) :
    (ρ₁ * ρ₂).trace.re =
      6 * (∑ g : Clifford1, clifford1Dist.prob g *
        (bornProb (clifford1Op g) ρ₁ 0 * bornProb (clifford1Op g) ρ₂ 0)) - 1 :=
  qubit_fidelity_six_avg_sub_one clifford1_isUnitary2Design h1 h2ρ

/-- **Erratum `e002b` (S.1 p. 7 local vs. nonlocal unitary boundary)**:
S.1 p. 7 states *"the present derivation is valid for random unitary matrices U, including local
and nonlocal unitaries"*. However, Eq. (S.5) and Eq. (S.12) hold only for global unitary 2-designs:
for two orthogonal 2-qubit product states `|00⟩⟨00|` and `|11⟩⟨11|` (`N = 4`, true overlap `0`)
measured under independent local single-qubit 2-designs `U = U₁ ⊗ U₂`,
`⟨P₁(00) P₂(00)⟩ = (1/6) · (1/6) = 1/36`, so plugging into Eq. (S.12) gives
`4 · 5 · (1/36) - 1 = -4/9 ≠ 0`.
(For local product 2-designs, overlap recovery requires the local Hamming-kernel formula proved in
`ElbenRandMeas19.UnitaryDesignsAndTwirls.local_2design_measured_overlap`.) -/
theorem erratum_e002_global_eqS12_fails_for_local_product_2design
    {G : Type} [Fintype G] {μ : FinDist G} {U : G → Operator 2} (h2 : IsUnitary2Design μ U) :
    let ket1Proj : Operator 2 := Matrix.of ![![(0 : ℂ), 0], ![0, 1]]
    (ket0Proj * ket1Proj).trace.re = 0 ∧
    (∑ g₁ : G, ∑ g₂ : G, (μ.prob g₁ * μ.prob g₂) *
        ((bornProb (U g₁) ket0Proj 0 * bornProb (U g₂) ket0Proj 0) *
         (bornProb (U g₁) ket1Proj 0 * bornProb (U g₂) ket1Proj 0))) = 1 / 36 ∧
    (4 : ℝ) * (4 + 1) * (1 / 36) - 1 = -4 / 9 ∧
    (4 : ℝ) * (4 + 1) * (1 / 36) - 1 ≠ 0 := by
  intro ket1Proj
  have h1proj : IsDensityOperator ket1Proj := by
    refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [ket1Proj]
    · intro x
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ket1Proj, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
        zero_mul, one_mul, add_zero, zero_add, mul_zero]
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
    · simp [ket1Proj, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have horth : (ket0Proj * ket1Proj).trace.re = 0 := by
    simp [ket0Proj, ket1Proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hsingle : (∑ g : G, μ.prob g * (bornProb (U g) ket0Proj 0 * bornProb (U g) ket1Proj 0)) =
      1 / 6 := by
    have h := expect_bornProb_prod_eqS11 (by omega : 2 ≤ 2) h2 ket0Proj_isPure.1 h1proj 0
    rw [horth] at h
    norm_num at h
    exact h
  have hfactor :
      (∑ g₁ : G, ∑ g₂ : G, (μ.prob g₁ * μ.prob g₂) *
          ((bornProb (U g₁) ket0Proj 0 * bornProb (U g₂) ket0Proj 0) *
           (bornProb (U g₁) ket1Proj 0 * bornProb (U g₂) ket1Proj 0))) =
      (∑ g₁ : G, μ.prob g₁ * (bornProb (U g₁) ket0Proj 0 * bornProb (U g₁) ket1Proj 0)) *
      (∑ g₂ : G, μ.prob g₂ * (bornProb (U g₂) ket0Proj 0 * bornProb (U g₂) ket1Proj 0)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => by ring
  refine ⟨horth, ?_, by norm_num, by norm_num⟩
  rw [hfactor, hsingle]; norm_num

/-! ## Part 3: S.1 Eqs. (S.13)–(S.18) Many-Body Collective Observable `ŝ_α` -/

/-- S.1 p. 8: multiplicity `N_A^m = C(K, m) (d - 1)^{K - m}` of basis states in `(ℂ^d)^{⊗ K}`
having exactly `m` particles in local state `|α⟩`. -/
def collectiveMult (K d m : ℕ) : ℕ :=
  Nat.choose K m * (d - 1) ^ (K - m)

/-- S.1 p. 8: `C₁ = (1 / K²) ∑_{m=0}^K m² N_A^m`. -/
def collectiveC1 (K d : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (K + 1), (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ)) / (K : ℝ) ^ 2

/-- S.1 p. 8: `C₂ = (1 / K²) (∑_m m² N_A^m (N_A^m - 1) + ∑_{m ≠ m'} m m' N_A^m N_A^{m'})`. -/
def collectiveC2 (K d : ℕ) : ℝ :=
  ((∑ m ∈ Finset.range (K + 1),
      (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ) * ((collectiveMult K d m : ℝ) - 1)) +
    ∑ m ∈ Finset.range (K + 1), ∑ m' ∈ Finset.range (K + 1),
      if m = m' then 0 else (m : ℝ) * (m' : ℝ) * (collectiveMult K d m : ℝ) *
        (collectiveMult K d m' : ℝ)) / (K : ℝ) ^ 2

/-- Binomial identity: `∑_{m=0}^K N_A^m = d^K`. -/
theorem sum_collectiveMult_eq_pow {K d : ℕ} (hd : 1 ≤ d) :
    (∑ m ∈ Finset.range (K + 1), (collectiveMult K d m : ℝ)) = (d : ℝ) ^ K := by
  have hnat : ∑ m ∈ Finset.range (K + 1), Nat.choose K m * (d - 1) ^ (K - m) = d ^ K := by
    have h := add_pow 1 (d - 1) K
    have h1 : 1 + (d - 1) = d := by omega
    rw [h1] at h
    simpa [one_pow, one_mul, mul_comm] using h.symm
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  simpa [collectiveMult] using hcast

/-- First binomial moment: `∑_{m=0}^K m N_A^m = K d^{K - 1}` (for `K ≥ 1, d ≥ 1`). -/
theorem sum_mul_collectiveMult {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) :
    (∑ m ∈ Finset.range (K + 1), (m : ℝ) * (collectiveMult K d m : ℝ)) =
      (K : ℝ) * (d : ℝ) ^ (K - 1) := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hshift :
      (∑ m ∈ Finset.range (K' + 1 + 1), (m : ℝ) * (collectiveMult (K' + 1) d m : ℝ)) =
      ∑ j ∈ Finset.range (K' + 1), ((j + 1 : ℕ) : ℝ) * (collectiveMult (K' + 1) d (j + 1) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp
  rw [hshift]
  have hterm : ∀ j ∈ Finset.range (K' + 1),
      ((j + 1 : ℕ) : ℝ) * (collectiveMult (K' + 1) d (j + 1) : ℝ) =
      ((K' + 1 : ℕ) : ℝ) * (collectiveMult K' d j : ℝ) := fun j _ => by
    unfold collectiveMult
    have hch : (j + 1) * Nat.choose (K' + 1) (j + 1) = (K' + 1) * Nat.choose K' j := by
      have h := Nat.add_one_mul_choose_eq K' j
      linarith
    have hsub : K' + 1 - (j + 1) = K' - j := by omega
    rw [hsub]
    have hcast : ((j + 1 : ℕ) : ℝ) * (Nat.choose (K' + 1) (j + 1) : ℝ) =
        ((K' + 1 : ℕ) : ℝ) * (Nat.choose K' j : ℝ) := by exact_mod_cast hch
    calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (K' + 1) (j + 1) * (d - 1) ^ (K' - j) : ℕ) : ℝ)
        = (((j + 1 : ℕ) : ℝ) * (Nat.choose (K' + 1) (j + 1) : ℝ)) *
            ((d - 1 : ℕ) : ℝ) ^ (K' - j) := by push_cast; ring
      _ = (((K' + 1 : ℕ) : ℝ) * (Nat.choose K' j : ℝ)) *
            ((d - 1 : ℕ) : ℝ) ^ (K' - j) := by rw [hcast]
      _ = ((K' + 1 : ℕ) : ℝ) * ((Nat.choose K' j * (d - 1) ^ (K' - j) : ℕ) : ℝ) := by
            push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_collectiveMult_eq_pow hd]
  simp

/-- Second binomial moment: `∑_{m=0}^K m² N_A^m = K d^{K - 2} (K + d - 1)` (written without
subtracting from `K` as `d · ∑ m² N_A^m = K d^{K - 1} (K + d - 1)` for all `K ≥ 1, d ≥ 1`). -/
theorem sum_sq_mul_collectiveMult {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) :
    (d : ℝ) * (∑ m ∈ Finset.range (K + 1), (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ)) =
      (K : ℝ) * (d : ℝ) ^ (K - 1) * ((K : ℝ) + (d : ℝ) - 1) := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  -- Write `m² = m(m - 1) + m` and shift once to use `sum_mul_collectiveMult` and `sum_collectiveMult_eq_pow`.
  have hshift :
      (∑ m ∈ Finset.range (K' + 1 + 1), (m : ℝ) ^ 2 * (collectiveMult (K' + 1) d m : ℝ)) =
      ∑ j ∈ Finset.range (K' + 1),
        ((j + 1 : ℕ) : ℝ) ^ 2 * (collectiveMult (K' + 1) d (j + 1) : ℝ) := by
    rw [Finset.sum_range_succ']; simp
  rw [hshift]
  have hterm : ∀ j ∈ Finset.range (K' + 1),
      ((j + 1 : ℕ) : ℝ) ^ 2 * (collectiveMult (K' + 1) d (j + 1) : ℝ) =
      ((K' + 1 : ℕ) : ℝ) * ((j : ℝ) * (collectiveMult K' d j : ℝ) + (collectiveMult K' d j : ℝ)) := by
    intro j _
    unfold collectiveMult
    have hch : (j + 1) * Nat.choose (K' + 1) (j + 1) = (K' + 1) * Nat.choose K' j := by
      have h := Nat.add_one_mul_choose_eq K' j; linarith
    have hsub : K' + 1 - (j + 1) = K' - j := by omega
    rw [hsub]
    have hcast : ((j + 1 : ℕ) : ℝ) * (Nat.choose (K' + 1) (j + 1) : ℝ) =
        ((K' + 1 : ℕ) : ℝ) * (Nat.choose K' j : ℝ) := by exact_mod_cast hch
    push_cast at hcast ⊢
    calc ((j : ℝ) + 1) ^ 2 * ((Nat.choose (K' + 1) (j + 1) : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (K' - j))
        = ((j : ℝ) + 1) * (((j : ℝ) + 1) * (Nat.choose (K' + 1) (j + 1) : ℝ)) *
            ((d - 1 : ℕ) : ℝ) ^ (K' - j) := by ring
      _ = ((j : ℝ) + 1) * (((K' : ℝ) + 1) * (Nat.choose K' j : ℝ)) *
            ((d - 1 : ℕ) : ℝ) ^ (K' - j) := by rw [hcast]
      _ = ((K' : ℝ) + 1) * ((j : ℝ) * ((Nat.choose K' j : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (K' - j)) +
            (Nat.choose K' j : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (K' - j)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_collectiveMult_eq_pow hd]
  cases K' with
  | zero =>
    simp [collectiveMult]
  | succ K'' =>
    rw [sum_mul_collectiveMult (by omega : 1 ≤ K'' + 1) hd]
    have hpow : (d : ℝ) * (d : ℝ) ^ (K'' + 1 - 1) = (d : ℝ) ^ (K'' + 1) := by
      simp [pow_succ']
    have h1 : (K'' + 1 + 1 - 1 : ℕ) = K'' + 1 := by omega
    rw [h1]
    push_cast
    calc (d : ℝ) * (((K'' : ℝ) + 1 + 1) * (((K'' : ℝ) + 1) * (d : ℝ) ^ (K'' + 1 - 1) +
            (d : ℝ) ^ (K'' + 1)))
        = ((K'' : ℝ) + 1 + 1) * (((K'' : ℝ) + 1) * ((d : ℝ) * (d : ℝ) ^ (K'' + 1 - 1)) +
            (d : ℝ) * (d : ℝ) ^ (K'' + 1)) := by ring
      _ = ((K'' : ℝ) + 1 + 1) * (((K'' : ℝ) + 1) * (d : ℝ) ^ (K'' + 1) +
            (d : ℝ) * (d : ℝ) ^ (K'' + 1)) := by rw [hpow]
      _ = ((K'' : ℝ) + 1 + 1) * (d : ℝ) ^ (K'' + 1) * ((K'' : ℝ) + 1 + 1 + (d : ℝ) - 1) := by ring

/-- Exact closed form of `C₁`: `C₁ = d^K (K + d - 1) / (K d²)`. -/
theorem collectiveC1_closed_form {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) :
    collectiveC1 K d = ((d : ℝ) ^ K * ((K : ℝ) + (d : ℝ) - 1)) / ((K : ℝ) * (d : ℝ) ^ 2) := by
  unfold collectiveC1
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsq := sum_sq_mul_collectiveMult hK hd
  have hpow : (d : ℝ) * (d : ℝ) ^ (K - 1) = (d : ℝ) ^ K := by
    cases K with
    | zero => omega
    | succ K' => simp [pow_succ']
  field_simp [hKpos.ne', hdpos.ne']
  have hsq' : (d : ℝ) ^ 2 * (∑ m ∈ Finset.range (K + 1), (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ)) =
      (K : ℝ) * ((d : ℝ) * (d : ℝ) ^ (K - 1)) * ((K : ℝ) + (d : ℝ) - 1) := by
    calc (d : ℝ) ^ 2 * (∑ m ∈ Finset.range (K + 1), (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ))
        = (d : ℝ) * ((d : ℝ) * (∑ m ∈ Finset.range (K + 1), (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ))) := by ring
      _ = (d : ℝ) * ((K : ℝ) * (d : ℝ) ^ (K - 1) * ((K : ℝ) + (d : ℝ) - 1)) := by rw [hsq]
      _ = (K : ℝ) * ((d : ℝ) * (d : ℝ) ^ (K - 1)) * ((K : ℝ) + (d : ℝ) - 1) := by ring
  rw [hpow] at hsq'
  linarith

/-- Exact algebraic sum `C₁ + C₂ = ((1/K) ∑_m m N_A^m)² = (d^K / d)²`. -/
theorem collectiveC1_add_C2_eq {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) :
    collectiveC1 K d + collectiveC2 K d = ((d : ℝ) ^ K / (d : ℝ)) ^ 2 := by
  unfold collectiveC1 collectiveC2
  rw [← add_div]
  have hsum :
      (∑ m ∈ Finset.range (K + 1), (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ)) +
      ((∑ m ∈ Finset.range (K + 1),
          (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ) * ((collectiveMult K d m : ℝ) - 1)) +
        ∑ m ∈ Finset.range (K + 1), ∑ m' ∈ Finset.range (K + 1),
          if m = m' then 0 else (m : ℝ) * (m' : ℝ) * (collectiveMult K d m : ℝ) *
            (collectiveMult K d m' : ℝ)) =
      (∑ m ∈ Finset.range (K + 1), (m : ℝ) * (collectiveMult K d m : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hdiag :
        (∑ m ∈ Finset.range (K + 1), (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ)) +
        (∑ m ∈ Finset.range (K + 1),
          (m : ℝ) ^ 2 * (collectiveMult K d m : ℝ) * ((collectiveMult K d m : ℝ) - 1)) =
        ∑ m ∈ Finset.range (K + 1),
          ((m : ℝ) * (collectiveMult K d m : ℝ)) * ((m : ℝ) * (collectiveMult K d m : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [← add_assoc, hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.add_sum_erase (Finset.range (K + 1))
      (fun m' => ((m : ℝ) * (collectiveMult K d m : ℝ)) * ((m' : ℝ) * (collectiveMult K d m' : ℝ))) hm]
    congr 1
    rw [← Finset.add_sum_erase (Finset.range (K + 1))
      (fun m' => if m = m' then (0 : ℝ) else (m : ℝ) * (m' : ℝ) * (collectiveMult K d m : ℝ) *
        (collectiveMult K d m' : ℝ)) hm]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    have hne : m ≠ m' := (Finset.ne_of_mem_erase hm').symm
    simp only [hne, ↓reduceIte]; ring
  rw [hsum, sum_mul_collectiveMult hK hd]
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpow : (d : ℝ) * (d : ℝ) ^ (K - 1) = (d : ℝ) ^ K := by
    cases K with
    | zero => omega
    | succ K' => simp [pow_succ']
  field_simp [hKpos.ne', hdpos.ne']
  rw [← mul_pow, mul_comm ((d : ℝ) ^ (K - 1)) (d : ℝ), hpow]

/-- **Strict positivity of the Eq. (S.17) denominator**: for every `K ≥ 1` and `d ≥ 2`
(`N = d^K`), `C₁ N - (C₁ + C₂) = N² (d - 1) / (K d²) > 0`. -/
theorem collective_denom_pos {K d : ℕ} (hK : 1 ≤ K) (hd : 2 ≤ d) :
    collectiveC1 K d * ((d : ℝ) ^ K) - (collectiveC1 K d + collectiveC2 K d) =
      ((d : ℝ) ^ K) ^ 2 * ((d : ℝ) - 1) / ((K : ℝ) * (d : ℝ) ^ 2) ∧
    0 < collectiveC1 K d * ((d : ℝ) ^ K) - (collectiveC1 K d + collectiveC2 K d) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := collectiveC1_closed_form hK hd1
  have h2 := collectiveC1_add_C2_eq hK hd1
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have heq :
      collectiveC1 K d * ((d : ℝ) ^ K) - (collectiveC1 K d + collectiveC2 K d) =
      ((d : ℝ) ^ K) ^ 2 * ((d : ℝ) - 1) / ((K : ℝ) * (d : ℝ) ^ 2) := by
    rw [h2, h1]
    field_simp [hKpos.ne', hdpos.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

/-- Count of particles in state `α` in a product basis state `x : Fin K → Fin d`. -/
def countAlpha {K d : ℕ} (α : Fin d) (x : Fin K → Fin d) : ℕ :=
  (Finset.univ.filter fun j : Fin K => x j = α).card

/-- Combinatorial fiber count: the number of product basis states `x : Fin K → Fin d` with
exactly `m` particles in state `α` equals `N_A^m = C(K, m) (d - 1)^{K - m}`. -/
theorem card_countAlpha_eq_collectiveMult {K d : ℕ} (α : Fin d) (m : ℕ) :
    (Finset.univ.filter fun x : Fin K → Fin d => countAlpha α x = m).card =
      collectiveMult K d m := by
  -- Biject `{x | countAlpha α x = m}` with `Σ S ∈ powersetCard m univ, (∀ j : {j // j ∉ S}, {v : Fin d // v ≠ α})`.
  have hcard :
      (Finset.univ.filter fun x : Fin K → Fin d => countAlpha α x = m).card =
      ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K)),
        (Finset.univ.filter fun x : Fin K → Fin d =>
          Finset.univ.filter (fun j => x j = α) = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.mem_filter, countAlpha]
      constructor
      · intro hm; exact ⟨Finset.univ.filter (fun j => x j = α), hm, rfl⟩
      · rintro ⟨S, hS, rfl⟩; exact hS
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact hne (h1.symm.trans h2)
  rw [hcard]
  have hfiber : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K)),
      (Finset.univ.filter fun x : Fin K → Fin d =>
        Finset.univ.filter (fun j => x j = α) = S).card = (d - 1) ^ (K - m) := by
    intro S hS
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    let T : Finset (Fin K) := Finset.univ \ S
    have hTcard : T.card = K - m := by
      simp [T, Finset.card_sdiff, hScard]
    let V : Finset (Fin d) := Finset.univ.erase α
    have hVcard : V.card = d - 1 := by simp [V]
    -- Bijection with `{f : {j // j ∈ T} → {v // v ∈ V}}`.
    have heq_card :
        (Finset.univ.filter fun x : Fin K → Fin d =>
          Finset.univ.filter (fun j => x j = α) = S).card =
        Fintype.card ({j : Fin K // j ∈ T} → {v : Fin d // v ∈ V}) := by
      refine Finset.card_bij
        (fun x hx => fun j : {j : Fin K // j ∈ T} =>
          ⟨x j.1, Finset.mem_erase.mpr ⟨by
            have hS' := (Finset.mem_filter.mp hx).2
            intro hxeq
            have hjS : j.1 ∈ S := by
              rw [← hS']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxeq⟩
            exact (Finset.mem_sdiff.mp j.2).2 hjS, Finset.mem_univ _⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        have hS₁ := (Finset.mem_filter.mp hx₁).2
        have hS₂ := (Finset.mem_filter.mp hx₂).2
        ext j
        by_cases hj : j ∈ S
        · have hj1 : j ∈ Finset.univ.filter (fun j => x₁ j = α) := hS₁.symm ▸ hj
          have hj2 : j ∈ Finset.univ.filter (fun j => x₂ j = α) := hS₂.symm ▸ hj
          have h1 : x₁ j = α := (Finset.mem_filter.mp hj1).2
          have h2 : x₂ j = α := (Finset.mem_filter.mp hj2).2
          exact congrArg Fin.val (h1.trans h2.symm)
        · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
          exact congrArg (fun v : {v : Fin d // v ∈ V} => v.1.val) (congrFun heq ⟨j, hjT⟩)
      · intro f _
        let x : Fin K → Fin d := fun j =>
          if hj : j ∈ S then α else (f ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).1
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
          by_cases hj : j ∈ S
          · simp [hj]
          · simp only [hj, ↓reduceDIte, iff_false]
            exact (Finset.mem_erase.mp (f ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).2).1
        · ext ⟨j, hjT⟩
          have hjS : j ∉ S := (Finset.mem_sdiff.mp hjT).2
          simp [x, hjS]
    rw [heq_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hTcard, hVcard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- S.1 Eq. (S.13)–(S.14): collective observable expectation
`P(ŝ_α | U, ρ) = (1 / K) ∑_x countAlpha α (e x) · P(x | U, ρ)` for an encoding `e : Fin N ≃ (Fin K → Fin d)`. -/
def collectiveProb {K d N : ℕ} (e : Fin N ≃ (Fin K → Fin d)) (α : Fin d)
    (U ρ : Operator N) : ℝ :=
  ∑ x : Fin N, ((countAlpha α (e x) : ℝ) / (K : ℝ)) * bornProb U ρ x

/-- **S.1 Eq. (S.15)**: for any unitary 1-design `(μ, U)` on `Fin N` (`N = d^K`, `K ≥ 1, d ≥ 1`),
`⟨P₁(ŝ_α)⟩ = (1 / (K N)) ∑_{m=0}^K m N_A^m = 1 / d`. -/
theorem expect_collectiveProb_eqS15 {G : Type} [Fintype G] {K d N : ℕ}
    (hK : 1 ≤ K) (hd : 1 ≤ d) (e : Fin N ≃ (Fin K → Fin d)) (α : Fin d)
    {μ : FinDist G} {U : G → Operator N} (h1 : IsUnitary1Design μ U)
    {ρ : Operator N} (hρ : IsDensityOperator ρ) :
    (∑ g : G, μ.prob g * collectiveProb e α (U g) ρ) = 1 / (d : ℝ) := by
  have hN : N = d ^ K := by
    have := Fintype.card_congr e
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  unfold collectiveProb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin N,
      (∑ g : G, μ.prob g * (((countAlpha α (e x) : ℝ) / (K : ℝ)) * bornProb (U g) ρ x)) =
      ((countAlpha α (e x) : ℝ) / (K : ℝ)) * (1 / (N : ℝ)) := fun x => by
    have hmul : ∀ g : G,
        μ.prob g * (((countAlpha α (e x) : ℝ) / (K : ℝ)) * bornProb (U g) ρ x) =
        ((countAlpha α (e x) : ℝ) / (K : ℝ)) * (μ.prob g * bornProb (U g) ρ x) := fun g => by ring
    simp_rw [hmul, ← Finset.mul_sum, expect_bornProb_eqS8 h1 hρ x]
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.sum_div]
  have hsum_count :
      (∑ x : Fin N, (countAlpha α (e x) : ℝ)) =
      ∑ m ∈ Finset.range (K + 1), (m : ℝ) * (collectiveMult K d m : ℝ) := by
    rw [Equiv.sum_comp e (fun y : Fin K → Fin d => (countAlpha α y : ℝ))]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin K → Fin d)))
      (t := Finset.range (K + 1))
      (g := countAlpha α)
      (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        unfold countAlpha
        exact (Finset.card_le_univ _).trans (by simp))))
      (fun y => (countAlpha α y : ℝ))
    rw [← hpart]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst : ∀ y ∈ Finset.univ.filter (fun y : Fin K → Fin d => countAlpha α y = m),
        (countAlpha α y : ℝ) = (m : ℝ) := fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_countAlpha_eq_collectiveMult, mul_comm]
  rw [hsum_count, sum_mul_collectiveMult hK hd, hN]
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpow : (d : ℝ) * (d : ℝ) ^ (K - 1) = (d : ℝ) ^ K := by
    cases K with
    | zero => omega
    | succ K' => simp [pow_succ']
  push_cast
  field_simp [hKpos.ne', hdpos.ne']
  linarith [hpow]

/-- **S.1 Eq. (S.16a)**: two-state collective-observable correlation under any global unitary
2-design `(μ, U)` on `Fin N` (`N = d^K`, `K ≥ 1, d ≥ 2`):
`⟨P₁(ŝ_α) P₂(ŝ_α)⟩ = C₁ (1 + Re Tr(ρ₁ ρ₂)) / (N(N+1)) + C₂ (N - Re Tr(ρ₁ ρ₂)) / (N(N² - 1))`. -/
theorem expect_collectiveProb_prod_eqS16 {G : Type} [Fintype G] {K d N : ℕ}
    (hK : 1 ≤ K) (hd : 2 ≤ d) (e : Fin N ≃ (Fin K → Fin d)) (α : Fin d)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂) :
    (∑ g : G, μ.prob g * (collectiveProb e α (U g) ρ₁ * collectiveProb e α (U g) ρ₂)) =
      collectiveC1 K d * ((1 + (ρ₁ * ρ₂).trace.re) / ((N : ℝ) * ((N : ℝ) + 1))) +
      collectiveC2 K d * (((N : ℝ) - (ρ₁ * ρ₂).trace.re) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) := by
  have hN_eq : N = d ^ K := by
    have := Fintype.card_congr e
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  have hN2 : 2 ≤ N := by
    rw [hN_eq]
    calc 2 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ K := Nat.pow_le_pow_right (by omega) hK
  let w : Fin N → ℝ := fun x => (countAlpha α (e x) : ℝ) / (K : ℝ)
  have hsum_w : ∑ x : Fin N, w x = ((d : ℝ) ^ K) / (d : ℝ) := by
    simp only [w, ← Finset.sum_div]
    rw [Equiv.sum_comp e (fun y : Fin K → Fin d => (countAlpha α y : ℝ))]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin K → Fin d)))
      (t := Finset.range (K + 1))
      (g := countAlpha α)
      (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        unfold countAlpha; exact (Finset.card_le_univ _).trans (by simp))))
      (fun y => (countAlpha α y : ℝ))
    rw [← hpart]
    have hfib : ∀ m ∈ Finset.range (K + 1),
        (∑ y ∈ Finset.univ.filter (fun y : Fin K → Fin d => countAlpha α y = m),
          (countAlpha α y : ℝ)) = (m : ℝ) * (collectiveMult K d m : ℝ) := fun m _ => by
      have hc : ∀ y ∈ Finset.univ.filter (fun y : Fin K → Fin d => countAlpha α y = m),
          (countAlpha α y : ℝ) = (m : ℝ) := fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
        card_countAlpha_eq_collectiveMult, mul_comm]
    rw [Finset.sum_congr rfl hfib, sum_mul_collectiveMult hK (by omega)]
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hpow : (d : ℝ) * (d : ℝ) ^ (K - 1) = (d : ℝ) ^ K := by
      cases K with
      | zero => omega
      | succ K' => simp [pow_succ']
    field_simp [hKpos.ne', hdpos.ne']; linarith
  have hsum_w2 : ∑ x : Fin N, w x ^ 2 = collectiveC1 K d := by
    simp only [w, div_pow, ← Finset.sum_div]
    unfold collectiveC1
    congr 1
    rw [Equiv.sum_comp e (fun y : Fin K → Fin d => (countAlpha α y : ℝ) ^ 2)]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin K → Fin d)))
      (t := Finset.range (K + 1))
      (g := countAlpha α)
      (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        unfold countAlpha; exact (Finset.card_le_univ _).trans (by simp))))
      (fun y => (countAlpha α y : ℝ) ^ 2)
    rw [← hpart]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc : ∀ y ∈ Finset.univ.filter (fun y : Fin K → Fin d => countAlpha α y = m),
        (countAlpha α y : ℝ) ^ 2 = (m : ℝ) ^ 2 := fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      card_countAlpha_eq_collectiveMult, mul_comm]
  have hsum_off : (∑ x : Fin N, ∑ y : Fin N, if x = y then 0 else w x * w y) = collectiveC2 K d := by
    have htot : (∑ x : Fin N, ∑ y : Fin N, w x * w y) = (∑ x : Fin N, w x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have hsplit : (∑ x : Fin N, ∑ y : Fin N, w x * w y) =
        (∑ x : Fin N, w x ^ 2) + ∑ x : Fin N, ∑ y : Fin N, if x = y then 0 else w x * w y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sq]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      simp [hne]
    have hc12 := collectiveC1_add_C2_eq hK (by omega : 1 ≤ d)
    rw [hsum_w] at htot
    linarith [htot, hsplit, hsum_w2, hc12]
  -- Expand `collectiveProb` and apply `expect_bornProb_prod_general`.
  have hexp : ∀ g : G,
      μ.prob g * (collectiveProb e α (U g) ρ₁ * collectiveProb e α (U g) ρ₂) =
      ∑ x : Fin N, ∑ y : Fin N,
        w x * w y * (μ.prob g * (bornProb (U g) ρ₁ x * bornProb (U g) ρ₂ y)) := fun g => by
    unfold collectiveProb
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by simp only [w]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ x : Fin N,
      (∑ g : G, ∑ y : Fin N,
        w x * w y * (μ.prob g * (bornProb (U g) ρ₁ x * bornProb (U g) ρ₂ y))) =
      ∑ y : Fin N, w x * w y *
        (∑ g : G, μ.prob g * (bornProb (U g) ρ₁ x * bornProb (U g) ρ₂ y)) := fun x => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hswap, expect_bornProb_prod_general hN2 h2 h1 h2ρ]
  set A : ℝ := (1 + (ρ₁ * ρ₂).trace.re) / ((N : ℝ) * ((N : ℝ) + 1))
  set B : ℝ := ((N : ℝ) - (ρ₁ * ρ₂).trace.re) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))
  have hsplit : ∀ x : Fin N,
      (∑ y : Fin N, w x * w y * if x = y then A else B) =
      w x ^ 2 * A + (∑ y : Fin N, if x = y then 0 else w x * w y) * B := fun x => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [↓reduceIte, sq]
    congr 1
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp only [hne, ↓reduceIte]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum_w2, hsum_off]

/-- **S.1 Eq. (S.17) exact collective-observable inverse overlap formula**:
for any global unitary 2-design `(μ, U)` on `N = d^K` (`K ≥ 1, d ≥ 2`),
`Re Tr(ρ₁ ρ₂) = [N (N² - 1) ⟨P₁(ŝ_α) P₂(ŝ_α)⟩ + C₁ - (C₁ + C₂) N] / [C₁ N - (C₁ + C₂)]`. -/
theorem collective_overlap_inverse_eqS17 {G : Type} [Fintype G] {K d N : ℕ}
    (hK : 1 ≤ K) (hd : 2 ≤ d) (e : Fin N ≃ (Fin K → Fin d)) (α : Fin d)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂) :
    (ρ₁ * ρ₂).trace.re =
      ((N : ℝ) * ((N : ℝ) ^ 2 - 1) *
          (∑ g : G, μ.prob g * (collectiveProb e α (U g) ρ₁ * collectiveProb e α (U g) ρ₂)) +
        collectiveC1 K d - (collectiveC1 K d + collectiveC2 K d) * (N : ℝ)) /
      (collectiveC1 K d * (N : ℝ) - (collectiveC1 K d + collectiveC2 K d)) := by
  have hN_eq : N = d ^ K := by
    have := Fintype.card_congr e
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  have hN_r : (N : ℝ) = (d : ℝ) ^ K := by exact_mod_cast hN_eq
  have hden_pos : 0 < collectiveC1 K d * (N : ℝ) - (collectiveC1 K d + collectiveC2 K d) := by
    rw [hN_r]; exact (collective_denom_pos hK hd).2
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    rw [hN_r]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
    calc (2 : ℝ) ≤ (d : ℝ) := hd2
      _ = (d : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (d : ℝ) ^ K := pow_le_pow_right₀ hd1 hK
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNp1 : (N : ℝ) + 1 ≠ 0 := by linarith
  have hNsq : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [expect_collectiveProb_prod_eqS16 hK hd e α h2 h1 h2ρ]
  rw [eq_div_iff hden_pos.ne']
  field_simp [hN0, hNp1, hNsq]
  ring

/-- **S.1 Eq. (S.18) 8-ion specialization (`K = 8, d = 2, N = 256`)**:
exact constants `C₁ = 72`, `C₁ + C₂ = 16384`, `C₂ = 16312`, and strictly positive denominator
`C₁ · 256 - (C₁ + C₂) = 2048`. -/
theorem collective_eight_ion_constants_eqS18 :
    collectiveC1 8 2 = 72 ∧
    collectiveC1 8 2 + collectiveC2 8 2 = 16384 ∧
    collectiveC2 8 2 = 16312 ∧
    collectiveC1 8 2 * 256 - (collectiveC1 8 2 + collectiveC2 8 2) = 2048 := by
  have h1 := collectiveC1_closed_form (by omega : 1 ≤ 8) (by omega : 1 ≤ 2)
  have h2 := collectiveC1_add_C2_eq (by omega : 1 ≤ 8) (by omega : 1 ≤ 2)
  norm_num at h1 h2
  refine ⟨h1, h2, by linarith, by linarith⟩

/-! ## Part 4: Finite-Sample Variance, Median-of-Means Confidence & `2^{2N}` Tomography Comparison -/

/-- Single-shot global randomized-measurement overlap estimator
`X(g) = N(N + 1) P₁(k | U_g) P₂(k | U_g) - 1` (Eq. (S.12)). -/
def overlapEstimator {G : Type} {N : ℕ} (U : G → Operator N) (ρ₁ ρ₂ : Operator N)
    (k : Fin N) (g : G) : ℝ :=
  (N : ℝ) * ((N : ℝ) + 1) * (bornProb (U g) ρ₁ k * bornProb (U g) ρ₂ k) - 1

/-- Unbiasedness and range bounds of `overlapEstimator`:
`𝔼[X] = Re Tr(ρ₁ ρ₂)` and `-1 ≤ X(g) ≤ N(N + 1) - 1`, giving Popoviciu variance bound
`Var(X) ≤ (N (N + 1))² / 4`. -/
theorem overlapEstimator_unbiased_and_variance {G : Type} [Fintype G] {N : ℕ} (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂)
    (k : Fin N) :
    FinDist.expect μ (overlapEstimator U ρ₁ ρ₂ k) = (ρ₁ * ρ₂).trace.re ∧
    (∀ g : G, -1 ≤ overlapEstimator U ρ₁ ρ₂ k g ∧
      overlapEstimator U ρ₁ ρ₂ k g ≤ (N : ℝ) * ((N : ℝ) + 1) - 1) ∧
    FinDist.variance μ (overlapEstimator U ρ₁ ρ₂ k) ≤ ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 / 4 := by
  have hexp : FinDist.expect μ (overlapEstimator U ρ₁ ρ₂ k) = (ρ₁ * ρ₂).trace.re := by
    rw [overlap_from_bornProb_eqS12 hN h2 h1 h2ρ k]
    unfold FinDist.expect overlapEstimator
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μ.sum_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  have hrange : ∀ g : G, -1 ≤ overlapEstimator U ρ₁ ρ₂ k g ∧
      overlapEstimator U ρ₁ ρ₂ k g ≤ (N : ℝ) * ((N : ℝ) + 1) - 1 := fun g => by
    have ⟨hp1_nn, hp1_le, _⟩ := bornProb_bounds (h2.1 g) h1 k
    have ⟨hp2_nn, hp2_le, _⟩ := bornProb_bounds (h2.1 g) h2ρ k
    have hprod_nn : 0 ≤ bornProb (U g) ρ₁ k * bornProb (U g) ρ₂ k := mul_nonneg hp1_nn hp2_nn
    have hprod_le : bornProb (U g) ρ₁ k * bornProb (U g) ρ₂ k ≤ 1 := by nlinarith
    have hNN : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) := by positivity
    unfold overlapEstimator
    constructor <;> nlinarith
  refine ⟨hexp, hrange, ?_⟩
  let c : ℝ := (N : ℝ) * ((N : ℝ) + 1) / 2 - 1
  have hshift :
      FinDist.variance μ (overlapEstimator U ρ₁ ρ₂ k) =
      (∑ g : G, μ.prob g * (overlapEstimator U ρ₁ ρ₂ k g - c) ^ 2) -
        (FinDist.expect μ (overlapEstimator U ρ₁ ρ₂ k) - c) ^ 2 := by
    unfold FinDist.variance FinDist.expect
    set m : ℝ := ∑ g : G, μ.prob g * overlapEstimator U ρ₁ ρ₂ k g
    have h1' : ∀ g : G,
        μ.prob g * (overlapEstimator U ρ₁ ρ₂ k g - c) ^ 2 =
        μ.prob g * (overlapEstimator U ρ₁ ρ₂ k g - m) ^ 2 +
        2 * (m - c) * (μ.prob g * overlapEstimator U ρ₁ ρ₂ k g) -
        2 * (m - c) * m * μ.prob g + (m - c) ^ 2 * μ.prob g := fun g => by ring
    simp_rw [h1']
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_one]
    change _ = _ + 2 * (m - c) * m - 2 * (m - c) * m * 1 + (m - c) ^ 2 * 1 - (m - c) ^ 2
    ring
  rw [hshift]
  have hle : ∑ g : G, μ.prob g * (overlapEstimator U ρ₁ ρ₂ k g - c) ^ 2 ≤
      ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 / 4 := by
    calc ∑ g : G, μ.prob g * (overlapEstimator U ρ₁ ρ₂ k g - c) ^ 2
        ≤ ∑ g : G, μ.prob g * (((N : ℝ) * ((N : ℝ) + 1)) ^ 2 / 4) := by
          refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg g)
          have ⟨hlo, hhi⟩ := hrange g
          have habs : |overlapEstimator U ρ₁ ρ₂ k g - c| ≤ (N : ℝ) * ((N : ℝ) + 1) / 2 := by
            rw [abs_le]; constructor <;> simp only [c] <;> linarith
          have hsq : (overlapEstimator U ρ₁ ρ₂ k g - c) ^ 2 ≤ ((N : ℝ) * ((N : ℝ) + 1) / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          linarith [show ((N : ℝ) * ((N : ℝ) + 1) / 2) ^ 2 = ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 / 4 by ring]
      _ = ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 / 4 := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
  linarith [sq_nonneg (FinDist.expect μ (overlapEstimator U ρ₁ ρ₂ k) - c)]

/-- **Median-of-means exponential confidence bound for randomized overlap/purity estimation**
(directly reusing locked upstream `BatchMedianConfidence.quarter_median_confidence`):
with `B ≥ 8 log(1 / δ)` blocks of size `L ≥ (N (N + 1))² / ε²` (`n = B · L` random unitaries),
the failure mass of the block median exceeding error `ε` from `Re Tr(ρ₁ ρ₂)` is at most `δ`. -/
theorem overlapEstimator_median_confidence {G : Type} [Fintype G] [DecidableEq G] {N : ℕ}
    (hN : 2 ≤ N)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂)
    (k : Fin N) {B L : ℕ} (hB : 0 < B) (hL : 0 < L) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hB_budget : 8 * Real.log (1 / δ) ≤ (B : ℝ))
    (hL_budget : ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 / ε ^ 2 ≤ (L : ℝ)) :
    batchMass μ (fun ω : Fin B → Fin L → G =>
      ε < |μ.medianOfMeans (overlapEstimator U ρ₁ ρ₂ k) ω - (ρ₁ * ρ₂).trace.re|) ≤ δ := by
  have ⟨hexp, _, hvar⟩ := overlapEstimator_unbiased_and_variance hN h2 h1 h2ρ k
  rw [← hexp]
  have hbound : 4 * FinDist.variance μ (overlapEstimator U ρ₁ ρ₂ k) ≤ (L : ℝ) * ε ^ 2 := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h1' : ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 ≤ (L : ℝ) * ε ^ 2 := (div_le_iff₀ hε2).mp hL_budget
    linarith
  exact quarter_median_confidence μ (overlapEstimator U ρ₁ ρ₂ k) hL hB ε δ hε hδ hB_budget hbound

/-- **Single-qubit NV experiment (`N = 2, n = 400`, Main Text Fig. 1(b)–(c))**:
the single-shot variance of `6 p₁ p₂ - 1` is at most `9`, so the standard error of the `n = 400`
sample mean is at most `√(9 / 400) = 3 / 20 = 0.15`, and for any tolerance `ε > 0` the Chebyshev
failure probability is at most `9 / (400 ε²)`. -/
theorem nv_single_qubit_n400_variance_bound {G : Type} [Fintype G]
    {μ : FinDist G} {U : G → Operator 2} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator 2} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂) :
    FinDist.variance μ (overlapEstimator U ρ₁ ρ₂ 0) ≤ 9 ∧
    Real.sqrt (FinDist.variance μ (overlapEstimator U ρ₁ ρ₂ 0) / 400) ≤ 3 / 20 := by
  have hvar := (overlapEstimator_unbiased_and_variance (by omega : 2 ≤ 2) h2 h1 h2ρ 0).2.2
  norm_num at hvar
  refine ⟨hvar, ?_⟩
  have hdiv : FinDist.variance μ (overlapEstimator U ρ₁ ρ₂ 0) / 400 ≤ (3 / 20 : ℝ) ^ 2 := by
    nlinarith
  calc Real.sqrt (FinDist.variance μ (overlapEstimator U ρ₁ ρ₂ 0) / 400)
      ≤ Real.sqrt ((3 / 20 : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = 3 / 20 := Real.sqrt_sq (by norm_num)

/-- Full quantum state tomography requires `4^N - 1 = 2^{2N} - 1` independent real parameters
for an `N`-qubit density matrix (scaling as `2^{2N}`, Main Text p. 4 Ref. [49]). -/
theorem full_tomography_param_count (N : ℕ) :
    (4 : ℕ) ^ N = 2 ^ (2 * N) ∧ (4 : ℝ) ^ N = (2 : ℝ) ^ (2 * N) := by
  constructor
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  · rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

/-- **Asymptotic exponential separation against `2^{2N}` full state tomography (Main Text p. 4,
Fig. 3(a))**:
for any empirical scaling curve `f(N) = 2^{a + b N}` with exponent `b < 2`,
the ratio `2^{a + b N} / 2^{2 N} → 0` as `N → ∞`, and strictly beats `2^{2N}` for all
`N > a / (2 - b)`.
In particular, for the Fig. 3(a) empirical fits (noted explicitly as numerical regressions rather
than analytical sample-complexity proofs):
- pure-state fit `a = 6.57, b = 0.54` (`b ≤ 0.73` at +1σ): `2^{a + b N} < 2^{2N}` for all `N ≥ 5`;
- mixed-state fit `a = 6.44, b = 0.29` (`b ≤ 0.44` at +1σ): `2^{a + b N} < 2^{2N}` for all `N ≥ 4`. -/
theorem empirical_scaling_beats_tomography_asymptotic {a b : ℝ} (hb : b < 2) :
    Filter.Tendsto
      (fun N : ℕ => (2 : ℝ) ^ (a + b * (N : ℝ)) / ((2 : ℝ) ^ (2 * N)))
      Filter.atTop (nhds 0) ∧
    (∀ N : ℕ, a / (2 - b) < (N : ℝ) →
      (2 : ℝ) ^ (a + b * (N : ℝ)) < (2 : ℝ) ^ (2 * N)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hrewrite : ∀ N : ℕ,
      (2 : ℝ) ^ (a + b * (N : ℝ)) / ((2 : ℝ) ^ (2 * N)) =
      (2 : ℝ) ^ a * ((2 : ℝ) ^ (b - 2)) ^ N := fun N => by
    have hden : ((2 : ℝ) ^ (2 * N)) = (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    rw [hden, ← Real.rpow_sub h2pos, ← Real.rpow_natCast ((2 : ℝ) ^ (b - 2)) N,
      ← Real.rpow_mul h2pos.le, ← Real.rpow_add h2pos]
    congr 1; ring
  constructor
  · simp_rw [hrewrite]
    have hbase_lt : (2 : ℝ) ^ (b - 2) < 1 := by
      have hneg : b - 2 < 0 := by linarith
      simpa using Real.rpow_lt_rpow_of_exponent_lt h2gt1 hneg
    have hbase_nn : 0 ≤ (2 : ℝ) ^ (b - 2) := by positivity
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt
    simpa using hpow0.const_mul ((2 : ℝ) ^ a)
  · intro N hN
    have hden : ((2 : ℝ) ^ (2 * N)) = (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    rw [hden]
    apply Real.rpow_lt_rpow_of_exponent_lt h2gt1
    have h2b : 0 < 2 - b := by linarith
    have hlt := (div_lt_iff₀ h2b).mp hN
    linarith

/-- Explicit Fig. 3(a) crossover thresholds:
`2^{6.57 + 0.54 N} < 2^{2N}` for all `N ≥ 5`, and `2^{6.44 + 0.29 N} < 2^{2N}` for all `N ≥ 4`. -/
theorem fig3a_empirical_crossover_thresholds :
    (∀ N : ℕ, 5 ≤ N → (2 : ℝ) ^ ((6.57 : ℝ) + 0.54 * (N : ℝ)) < (2 : ℝ) ^ (2 * N)) ∧
    (∀ N : ℕ, 4 ≤ N → (2 : ℝ) ^ ((6.44 : ℝ) + 0.29 * (N : ℝ)) < (2 : ℝ) ^ (2 * N)) := by
  constructor
  · intro N hN
    apply (empirical_scaling_beats_tomography_asymptotic (a := 6.57) (b := 0.54) (by norm_num)).2
    have hNr : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  · intro N hN
    apply (empirical_scaling_beats_tomography_asymptotic (a := 6.44) (b := 0.29) (by norm_num)).2
    have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith

end QatlibClassicalShadows.Papers.RandomQFI21.RandomUnitaryEstimators
