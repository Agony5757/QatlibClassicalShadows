/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomoAar18.ClassicalMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplified two-outcome tests: the Quantum OR Bound and promise-gap threshold decisions

This module formalizes Section 4 (Lemma 14, pp. 13–14) and Proposition 20 (Section 6.2, p. 24)
of [ShadowTomoAar18] (`1711.01053v2`, Scott Aaronson, "Shadow Tomography of Quantum States"):

* **Part 1 (Hoeffding tails)**: one-sided Hoeffding bounds for sums of independent `[0, 1]`-valued
  observations, proved with the same `HasSubgaussianMGF` machinery as the domain module
  `QatlibClassicalShadows.Papers.ShadowTomoAar18.ClassicalMean`.
* **Part 2 (amplified measurements)**: for `ℓ` independent copies, the measurement `E_i^*` that
  accepts iff at least `(c − ε/2) ℓ` invocations accept satisfies
  `Tr(E_i^* ρ^⊗ℓ) ≥ 1 − 1/M²` when `Tr(E_i ρ) ≥ c`, and `Tr(E_i^* ρ^⊗ℓ) ≤ 1/M²` when
  `Tr(E_i ρ) ≤ c − ε`, for `ℓ ≥ 4 log M / ε²`.
* **Part 3 (Harrow–Lin–Montanaro reduction)**: Theorem 13 enters as an explicit hypothesis
  (`HLMTest`); with `ǫ = Δ = 1/M²` and `M ≥ 50` it gives a per-round acceptance probability at
  least `1/8` in case (i) and at most `4/M` in case (ii).
* **Part 4 (`O(log(1/δ))` rounds)**: `R` independent rounds with a threshold at
  `τ = (1/8 + 4/M)/2` amplify these to `1 − δ` and `δ`.
* **Part 5 (Lemma 14)**: the assembled Quantum OR Bound with `k = R ℓ` copies, plus the explicit
  budget `R ℓ ≤ (2 log(1/δ)/(1/8 − τ)² + 1)(4 log M/ε² + 1)`.
* **Part 6 (Proposition 20)**: the promise-gap threshold decision with `k = ⌈4 log(2M/δ)/ε²⌉₊`
  copies, where the Quantum Union Bound (Lemma 12) enters as an explicit hypothesis
  (`QuantumUnionBound`).

The collective measurements themselves, the Harrow–Lin–Montanaro test, and the Quantum Union Bound
are quoted results of the paper; they are recorded as explicit hypotheses rather than proved here.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace QatlibClassicalShadows.Papers.ShadowTomoAar18.AmplifiedTests

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-! ### Part 1: Hoeffding tails for independent bounded observations -/

/-- One-sided Hoeffding upper tail: for `n` independent `[0, 1]`-valued observations with common
mean `p`, the probability that their sum exceeds `n (p + t)` is at most `exp(−2 n t²)`. -/
theorem hoeffding_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (draw : Fin n → Ω → ℝ) (hdraw : iIndepFun draw μ)
    (hbound : ∀ j ω, draw j ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, AEMeasurable (draw j) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (n : ℝ) * (p + t) ≤ ∑ j, draw j ω} ≤ Real.exp (- (2 * (n : ℝ) * t ^ 2)) := by
  let X (j : Fin n) (ω : Ω) := draw j ω - p
  have hi : iIndepFun X μ := hdraw.comp (fun (_ : Fin n) a => a - p)
    (fun _ => measurable_id.sub_const p)
  have hsub (j : Fin n) : HasSubgaussianMGF (X j) (1 / 4 : ℝ≥0) μ := by
    have hb : ∀ᵐ ω ∂μ, draw j ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all μ fun ω => hbound j ω
    have h := hasSubgaussianMGF_of_mem_Icc (hm j) hb
    rw [hmean j] at h
    convert h using 1
    norm_num
  have hs : HasSubgaussianMGF (fun ω => ∑ j, X j ω) (∑ _ : Fin n, (1 / 4 : ℝ≥0)) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (fun j _ => hsub j)
  let g (ω : Ω) := ∑ j, X j ω
  have hg (ω : Ω) : g ω = (∑ j, draw j ω) - (n : ℝ) * p := by
    simp only [g, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hset : {ω | (n : ℝ) * (p + t) ≤ ∑ j, draw j ω} = {ω | (n : ℝ) * t ≤ g ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hg]
    constructor <;> intro h <;> linarith
  have ha : -((n : ℝ) * t) ^ 2 / (2 * (∑ _ : Fin n, (1 / 4 : ℝ≥0)) : ℝ) =
      -(2 * (n : ℝ) * t ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    field_simp
    ring
  rw [hset]
  have ht' : 0 ≤ (n : ℝ) * t := mul_nonneg (by positivity) ht
  simpa only [g, ha] using hs.measure_ge_le ht'

/-- One-sided Hoeffding lower tail: for `n` independent `[0, 1]`-valued observations with common
mean `p`, the probability that their sum falls below `n (p − t)` is at most `exp(−2 n t²)`. -/
theorem hoeffding_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (draw : Fin n → Ω → ℝ) (hdraw : iIndepFun draw μ)
    (hbound : ∀ j ω, draw j ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, AEMeasurable (draw j) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∑ j, draw j ω ≤ (n : ℝ) * (p - t)} ≤ Real.exp (- (2 * (n : ℝ) * t ^ 2)) := by
  let X (j : Fin n) (ω : Ω) := draw j ω - p
  have hi : iIndepFun X μ := hdraw.comp (fun (_ : Fin n) a => a - p)
    (fun _ => measurable_id.sub_const p)
  have hsub (j : Fin n) : HasSubgaussianMGF (X j) (1 / 4 : ℝ≥0) μ := by
    have hb : ∀ᵐ ω ∂μ, draw j ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all μ fun ω => hbound j ω
    have h := hasSubgaussianMGF_of_mem_Icc (hm j) hb
    rw [hmean j] at h
    convert h using 1
    norm_num
  have hs : HasSubgaussianMGF (fun ω => ∑ j, X j ω) (∑ _ : Fin n, (1 / 4 : ℝ≥0)) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (fun j _ => hsub j)
  let g (ω : Ω) := ∑ j, X j ω
  have hg (ω : Ω) : g ω = (∑ j, draw j ω) - (n : ℝ) * p := by
    simp only [g, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hset : {ω | ∑ j, draw j ω ≤ (n : ℝ) * (p - t)} = {ω | (n : ℝ) * t ≤ -g ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hg]
    constructor <;> intro h <;> linarith
  have ha : -((n : ℝ) * t) ^ 2 / (2 * (∑ _ : Fin n, (1 / 4 : ℝ≥0)) : ℝ) =
      -(2 * (n : ℝ) * t ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    field_simp
    ring
  rw [hset]
  have ht' : 0 ≤ (n : ℝ) * t := mul_nonneg (by positivity) ht
  simpa only [g, Pi.neg_apply, ha] using hs.neg.measure_ge_le ht'

/-! ### Part 2: amplified measurements on `ℓ` independent copies (p. 14) -/

/-- Acceptance probability of the amplified measurement `E_i^*`, which applies `E_i` to each of `ℓ`
independent copies and accepts iff at least `(c − ε/2) ℓ` invocations accept. -/
noncomputable def ampAccept {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M ℓ : ℕ}
    (c ε : ℝ) (draw : Fin M → Fin ℓ → Ω → ℝ) (i : Fin M) : ℝ :=
  μ.real {ω | (c - ε / 2) * (ℓ : ℝ) ≤ ∑ j, draw i j ω}

/-- Case (i) of Lemma 14: if `Tr(E_i ρ) ≥ c` then the amplified measurement accepts with
probability at least `1 − 1/M²`, provided `ℓ ≥ 4 log M / ε²`. -/
theorem ampAccept_case_i {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M ℓ : ℕ} (hM : 1 ≤ M) {c ε : ℝ} (hε : 0 < ε)
    (hℓ : 4 * Real.log (M : ℝ) / ε ^ 2 ≤ (ℓ : ℝ))
    (p : Fin M → ℝ) (draw : Fin M → Fin ℓ → Ω → ℝ) (hdraw : ∀ i, iIndepFun (draw i) μ)
    (hbound : ∀ i j ω, draw i j ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i j, ∫ ω, draw i j ω ∂μ = p i) (hm : ∀ i j, AEMeasurable (draw i j) μ)
    {i : Fin M} (hi : c ≤ p i) :
    1 - 1 / (M : ℝ) ^ 2 ≤ ampAccept μ c ε draw i := by
  have ht0 : 0 ≤ p i - (c - ε / 2) := by linarith
  have hlow := hoeffding_lower μ ℓ (draw i) (hdraw i) (hbound i) (p i) (hmean i) (hm i) ht0
  have hsub : {ω | ∑ j, draw i j ω < (c - ε / 2) * (ℓ : ℝ)} ⊆
      {ω | ∑ j, draw i j ω ≤ (ℓ : ℝ) * (p i - (p i - (c - ε / 2)))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have heq : (ℓ : ℝ) * (p i - (p i - (c - ε / 2))) = (c - ε / 2) * (ℓ : ℝ) := by ring
    rw [heq]
    exact le_of_lt hω
  have hmono : μ.real {ω | ∑ j, draw i j ω < (c - ε / 2) * (ℓ : ℝ)} ≤
      Real.exp (- (2 * (ℓ : ℝ) * (p i - (c - ε / 2)) ^ 2)) := le_trans (measureReal_mono hsub) hlow
  have hexp : Real.exp (- (2 * (ℓ : ℝ) * (p i - (c - ε / 2)) ^ 2)) ≤ 1 / (M : ℝ) ^ 2 := by
    have hgap : ε / 2 ≤ p i - (c - ε / 2) := by linarith
    have hsq : (ε / 2) ^ 2 ≤ (p i - (c - ε / 2)) ^ 2 := by nlinarith
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hℓε : 4 * Real.log (M : ℝ) ≤ (ℓ : ℝ) * ε ^ 2 := by
      have h1 : 4 * Real.log (M : ℝ) / ε ^ 2 * ε ^ 2 ≤ (ℓ : ℝ) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hℓ (by positivity)
      have h2 : 4 * Real.log (M : ℝ) / ε ^ 2 * ε ^ 2 = 4 * Real.log (M : ℝ) := by
        field_simp [hε.ne']
      linarith
    have hbig : 2 * Real.log (M : ℝ) ≤ 2 * (ℓ : ℝ) * (p i - (c - ε / 2)) ^ 2 := by
      have h3 : 2 * (ℓ : ℝ) * (ε / 2) ^ 2 ≤ 2 * (ℓ : ℝ) * (p i - (c - ε / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h4 : 2 * (ℓ : ℝ) * (ε / 2) ^ 2 = (ℓ : ℝ) * ε ^ 2 / 2 := by ring
      linarith
    have hexp_le : Real.exp (- (2 * (ℓ : ℝ) * (p i - (c - ε / 2)) ^ 2)) ≤
        Real.exp (- (2 * Real.log (M : ℝ))) := Real.exp_le_exp.2 (by linarith)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hexp_eq : Real.exp (- (2 * Real.log (M : ℝ))) = 1 / (M : ℝ) ^ 2 := by
      have : -(2 * Real.log (M : ℝ)) = -Real.log ((M : ℝ) ^ 2) := by
        rw [Real.log_pow]
        ring
      rw [this, Real.exp_neg, Real.exp_log (by positivity)]
      ring
    linarith
  have hcover : (Set.univ : Set Ω) =
      {ω | (c - ε / 2) * (ℓ : ℝ) ≤ ∑ j, draw i j ω} ∪
        {ω | ∑ j, draw i j ω < (c - ε / 2) * (ℓ : ℝ)} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq]
    exact iff_of_true trivial (le_or_gt _ _)
  have hunion : (1 : ℝ) ≤ ampAccept μ c ε draw i +
      μ.real {ω | ∑ j, draw i j ω < (c - ε / 2) * (ℓ : ℝ)} := by
    have h1 : μ.real Set.univ ≤ μ.real {ω | (c - ε / 2) * (ℓ : ℝ) ≤ ∑ j, draw i j ω} +
        μ.real {ω | ∑ j, draw i j ω < (c - ε / 2) * (ℓ : ℝ)} := by
      rw [hcover]
      exact measureReal_union_le _ _
    have huniv : μ.real Set.univ = 1 := by
      simp [Measure.real, measure_univ]
    rw [huniv] at h1
    exact h1
  have hsmall : μ.real {ω | ∑ j, draw i j ω < (c - ε / 2) * (ℓ : ℝ)} ≤ 1 / (M : ℝ) ^ 2 :=
    le_trans hmono hexp
  linarith

/-- Case (ii) of Lemma 14: if `Tr(E_i ρ) ≤ c − ε` then the amplified measurement accepts with
probability at most `1/M²`, provided `ℓ ≥ 4 log M / ε²`. -/
theorem ampAccept_case_ii {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M ℓ : ℕ} (hM : 1 ≤ M) {c ε : ℝ} (hε : 0 < ε)
    (hℓ : 4 * Real.log (M : ℝ) / ε ^ 2 ≤ (ℓ : ℝ))
    (p : Fin M → ℝ) (draw : Fin M → Fin ℓ → Ω → ℝ) (hdraw : ∀ i, iIndepFun (draw i) μ)
    (hbound : ∀ i j ω, draw i j ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i j, ∫ ω, draw i j ω ∂μ = p i) (hm : ∀ i j, AEMeasurable (draw i j) μ)
    {i : Fin M} (hi : p i ≤ c - ε) :
    ampAccept μ c ε draw i ≤ 1 / (M : ℝ) ^ 2 := by
  have ht0 : 0 ≤ c - ε / 2 - p i := by linarith
  have hup := hoeffding_upper μ ℓ (draw i) (hdraw i) (hbound i) (p i) (hmean i) (hm i) ht0
  have hset : ampAccept μ c ε draw i =
      μ.real {ω | (ℓ : ℝ) * (p i + (c - ε / 2 - p i)) ≤ ∑ j, draw i j ω} := by
    unfold ampAccept
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    have heq : (ℓ : ℝ) * (p i + (c - ε / 2 - p i)) = (c - ε / 2) * (ℓ : ℝ) := by ring
    rw [heq]
  rw [hset]
  have hexp : Real.exp (- (2 * (ℓ : ℝ) * (c - ε / 2 - p i) ^ 2)) ≤ 1 / (M : ℝ) ^ 2 := by
    have hgap : ε / 2 ≤ c - ε / 2 - p i := by linarith
    have hsq : (ε / 2) ^ 2 ≤ (c - ε / 2 - p i) ^ 2 := by nlinarith
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hℓε : 4 * Real.log (M : ℝ) ≤ (ℓ : ℝ) * ε ^ 2 := by
      have h1 : 4 * Real.log (M : ℝ) / ε ^ 2 * ε ^ 2 ≤ (ℓ : ℝ) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hℓ (by positivity)
      have h2 : 4 * Real.log (M : ℝ) / ε ^ 2 * ε ^ 2 = 4 * Real.log (M : ℝ) := by
        field_simp [hε.ne']
      linarith
    have hbig : 2 * Real.log (M : ℝ) ≤ 2 * (ℓ : ℝ) * (c - ε / 2 - p i) ^ 2 := by
      have h3 : 2 * (ℓ : ℝ) * (ε / 2) ^ 2 ≤ 2 * (ℓ : ℝ) * (c - ε / 2 - p i) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h4 : 2 * (ℓ : ℝ) * (ε / 2) ^ 2 = (ℓ : ℝ) * ε ^ 2 / 2 := by ring
      linarith
    have hexp_le : Real.exp (- (2 * (ℓ : ℝ) * (c - ε / 2 - p i) ^ 2)) ≤
        Real.exp (- (2 * Real.log (M : ℝ))) := Real.exp_le_exp.2 (by linarith)
    have hexp_eq : Real.exp (- (2 * Real.log (M : ℝ))) = 1 / (M : ℝ) ^ 2 := by
      have : -(2 * Real.log (M : ℝ)) = -Real.log ((M : ℝ) ^ 2) := by
        rw [Real.log_pow]
        ring
      rw [this, Real.exp_neg, Real.exp_log (by positivity)]
      ring
    linarith
  exact le_trans hup hexp

/-! ### Part 3: the Harrow–Lin–Montanaro reduction (Theorem 13 as an explicit hypothesis) -/

/-- Theorem 13 (Harrow, Lin, and Montanaro [19]) as an explicit hypothesis: a test on one copy
whose acceptance probability is at least `(1 − ǫ)²/7` when some effect accepts with probability at
least `1 − ǫ`, and at most `4 Δ M` when the total acceptance probability is at most `Δ M`. -/
structure HLMTest (M : ℕ) (ε Δ : ℝ) where
  accept : (Fin M → ℝ) → ℝ
  case_i : ∀ a : Fin M → ℝ, (∃ i, 1 - ε ≤ a i) → (1 - ε) ^ 2 / 7 ≤ accept a
  case_ii : ∀ a : Fin M → ℝ, (∑ i, a i) ≤ Δ * (M : ℝ) → accept a ≤ 4 * Δ * (M : ℝ)

/-- Case (i) of Lemma 14 after the Harrow–Lin–Montanaro test: the per-round acceptance probability
is at least `1/8` for `M ≥ 50`. -/
theorem hlm_round_case_i {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M ℓ : ℕ} (hM : 50 ≤ M) {c ε : ℝ} (hε : 0 < ε)
    (hℓ : 4 * Real.log (M : ℝ) / ε ^ 2 ≤ (ℓ : ℝ))
    (p : Fin M → ℝ) (draw : Fin M → Fin ℓ → Ω → ℝ) (hdraw : ∀ i, iIndepFun (draw i) μ)
    (hbound : ∀ i j ω, draw i j ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i j, ∫ ω, draw i j ω ∂μ = p i) (hm : ∀ i j, AEMeasurable (draw i j) μ)
    (hlm : HLMTest M (1 / (M : ℝ) ^ 2) (1 / (M : ℝ) ^ 2))
    (hcase : ∃ i, c ≤ p i) :
    1 / 8 ≤ hlm.accept (fun i => ampAccept μ c ε draw i) := by
  rcases hcase with ⟨i, hi⟩
  have hamp := ampAccept_case_i μ (by omega : 1 ≤ M) hε hℓ p draw hdraw hbound hmean hm hi
  have hq := hlm.case_i (fun j => ampAccept μ c ε draw j) ⟨i, hamp⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsmall : 1 / (M : ℝ) ^ 2 ≤ 1 / 2500 := by
    have h50 : (50 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsq : (2500 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hsq
  have hnum : (1 - 1 / (M : ℝ) ^ 2) ^ 2 / 7 ≥ 1 / 8 := by
    have h1 : (1 - 1 / 2500 : ℝ) ^ 2 / 7 ≥ 1 / 8 := by norm_num
    have h2 : (1 - 1 / 2500 : ℝ) ^ 2 ≤ (1 - 1 / (M : ℝ) ^ 2) ^ 2 := by
      have : 1 - 1 / 2500 ≤ 1 - 1 / (M : ℝ) ^ 2 := by linarith
      nlinarith
    linarith
  linarith

/-- Case (ii) of Lemma 14 after the Harrow–Lin–Montanaro test: the per-round acceptance
probability is at most `4/M`. -/
theorem hlm_round_case_ii {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M ℓ : ℕ} (hM : 1 ≤ M) {c ε : ℝ} (hε : 0 < ε)
    (hℓ : 4 * Real.log (M : ℝ) / ε ^ 2 ≤ (ℓ : ℝ))
    (p : Fin M → ℝ) (draw : Fin M → Fin ℓ → Ω → ℝ) (hdraw : ∀ i, iIndepFun (draw i) μ)
    (hbound : ∀ i j ω, draw i j ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i j, ∫ ω, draw i j ω ∂μ = p i) (hm : ∀ i j, AEMeasurable (draw i j) μ)
    (hlm : HLMTest M (1 / (M : ℝ) ^ 2) (1 / (M : ℝ) ^ 2))
    (hcase : ∀ i, p i ≤ c - ε) :
    hlm.accept (fun i => ampAccept μ c ε draw i) ≤ 4 / (M : ℝ) := by
  have hsum : (∑ i, ampAccept μ c ε draw i) ≤ 1 / (M : ℝ) ^ 2 * (M : ℝ) := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin M)), ampAccept μ c ε draw i ≤ 1 / (M : ℝ) ^ 2 :=
      fun i _ => ampAccept_case_ii μ hM hε hℓ p draw hdraw hbound hmean hm (hcase i)
    calc
      (∑ i, ampAccept μ c ε draw i) ≤ ∑ _i : Fin M, (1 / (M : ℝ) ^ 2) := Finset.sum_le_sum hle
      _ = 1 / (M : ℝ) ^ 2 * (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hq := hlm.case_ii (fun i => ampAccept μ c ε draw i) hsum
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hcalc : 4 * (1 / (M : ℝ) ^ 2) * (M : ℝ) = 4 / (M : ℝ) := by
    field_simp [hMpos.ne']
  linarith

/-! ### Part 4: `O(log(1/δ))` rounds of further amplification (p. 14) -/

/-- If every round accepts with probability at least `q ≥ τ`, the threshold rule at `R τ` rejects
with probability at most `exp(−2 R (q − τ)²)`. -/
theorem amplify_case_i {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (R : ℕ) (acc : Fin R → Ω → ℝ) (hacc : iIndepFun acc ν)
    (hbound : ∀ j ω, acc j ω ∈ Set.Icc (0 : ℝ) 1) {q τ : ℝ} (hτq : τ ≤ q)
    (hmean : ∀ j, ∫ ω, acc j ω ∂ν = q) (hm : ∀ j, AEMeasurable (acc j) ν) :
    ν.real {ω | ∑ j, acc j ω < (R : ℝ) * τ} ≤ Real.exp (- (2 * (R : ℝ) * (q - τ) ^ 2)) := by
  have hlow := hoeffding_lower ν R acc hacc hbound q hmean hm (sub_nonneg.mpr hτq)
  have hsub : {ω | ∑ j, acc j ω < (R : ℝ) * τ} ⊆
      {ω | ∑ j, acc j ω ≤ (R : ℝ) * (q - (q - τ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have heq : (R : ℝ) * (q - (q - τ)) = (R : ℝ) * τ := by ring
    rw [heq]
    exact le_of_lt hω
  exact le_trans (measureReal_mono hsub) hlow

/-- If every round accepts with probability at most `q ≤ τ`, the threshold rule at `R τ` accepts
with probability at most `exp(−2 R (τ − q)²)`. -/
theorem amplify_case_ii {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (R : ℕ) (acc : Fin R → Ω → ℝ) (hacc : iIndepFun acc ν)
    (hbound : ∀ j ω, acc j ω ∈ Set.Icc (0 : ℝ) 1) {q τ : ℝ} (hqτ : q ≤ τ)
    (hmean : ∀ j, ∫ ω, acc j ω ∂ν = q) (hm : ∀ j, AEMeasurable (acc j) ν) :
    ν.real {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω} ≤ Real.exp (- (2 * (R : ℝ) * (τ - q) ^ 2)) := by
  have hup := hoeffding_upper ν R acc hacc hbound q hmean hm (sub_nonneg.mpr hqτ)
  have hset : {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω} =
      {ω | (R : ℝ) * (q + (τ - q)) ≤ ∑ j, acc j ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have heq : (R : ℝ) * (q + (τ - q)) = (R : ℝ) * τ := by ring
    rw [heq]
  rw [hset]
  exact hup

/-! ### Part 5: Lemma 14 (Quantum OR Bound, pp. 13–14) -/

/-- Lemma 14 (Quantum OR Bound): with the Harrow–Lin–Montanaro test as an explicit hypothesis,
the amplified measurements and `R` independent rounds at threshold `τ = (1/8 + 4/M)/2` distinguish
the two promised cases with error at most `δ`, using `R ℓ` copies of `ρ`. -/
theorem lemma14_quantum_or {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M ℓ R : ℕ} (hM : 50 ≤ M) {c ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hℓ : 4 * Real.log (M : ℝ) / ε ^ 2 ≤ (ℓ : ℝ))
    (hR : 2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2 ≤ (R : ℝ))
    (hτ : τ = (1 / 8 + 4 / (M : ℝ)) / 2)
    (p : Fin M → ℝ) (draw : Fin M → Fin ℓ → Ω → ℝ) (hdraw : ∀ i, iIndepFun (draw i) μ)
    (hbound : ∀ i j ω, draw i j ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i j, ∫ ω, draw i j ω ∂μ = p i) (hm : ∀ i j, AEMeasurable (draw i j) μ)
    (hlm : HLMTest M (1 / (M : ℝ) ^ 2) (1 / (M : ℝ) ^ 2))
    (acc : Fin R → Ω' → ℝ) (hacc : iIndepFun acc ν)
    (haccbound : ∀ j ω, acc j ω ∈ Set.Icc (0 : ℝ) 1)
    (haccmean : ∀ j, ∫ ω, acc j ω ∂ν = hlm.accept (fun i => ampAccept μ c ε draw i))
    (haccm : ∀ j, AEMeasurable (acc j) ν) :
    ((∃ i, c ≤ p i) → 1 - δ ≤ ν.real {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω}) ∧
      ((∀ i, p i ≤ c - ε) → ν.real {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω} ≤ δ) := by
  set q : ℝ := hlm.accept (fun i => ampAccept μ c ε draw i)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h4M_lt : 4 / (M : ℝ) < 1 / 8 := by
    have h50 : (50 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hτ_le : τ ≤ 1 / 8 := by
    rw [hτ]
    linarith
  have hτ_ge : 4 / (M : ℝ) ≤ τ := by
    rw [hτ]
    linarith
  have hgap : 0 < 1 / 8 - τ := by linarith
  have hRδ : Real.exp (- (2 * (R : ℝ) * (1 / 8 - τ) ^ 2)) ≤ δ := by
    have h1 : 2 * Real.log (1 / δ) ≤ (R : ℝ) * (1 / 8 - τ) ^ 2 := by
      have h2 : 2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2 * (1 / 8 - τ) ^ 2 ≤
          (R : ℝ) * (1 / 8 - τ) ^ 2 := mul_le_mul_of_nonneg_right hR (by positivity)
      have h3 : 2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2 * (1 / 8 - τ) ^ 2 =
          2 * Real.log (1 / δ) := div_mul_cancel₀ _ (pow_ne_zero 2 hgap.ne')
      linarith
    have hRpos : 0 ≤ (R : ℝ) * (1 / 8 - τ) ^ 2 := by positivity
    have h4 : Real.log (1 / δ) ≤ 2 * (R : ℝ) * (1 / 8 - τ) ^ 2 := by linarith
    have h5 : Real.exp (- (2 * (R : ℝ) * (1 / 8 - τ) ^ 2)) ≤ Real.exp (-Real.log (1 / δ)) :=
      Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hδ.ne']
    linarith
  constructor
  · intro hcase
    have hq : 1 / 8 ≤ q := hlm_round_case_i μ hM hε hℓ p draw hdraw hbound hmean hm hlm hcase
    have hτq : τ ≤ q := le_trans hτ_le hq
    have hrej : ν.real {ω | ∑ j, acc j ω < (R : ℝ) * τ} ≤
        Real.exp (- (2 * (R : ℝ) * (q - τ) ^ 2)) :=
      amplify_case_i ν R acc hacc haccbound hτq haccmean haccm
    have hsq : (1 / 8 - τ) ^ 2 ≤ (q - τ) ^ 2 := by nlinarith
    have hrej' : ν.real {ω | ∑ j, acc j ω < (R : ℝ) * τ} ≤
        Real.exp (- (2 * (R : ℝ) * (1 / 8 - τ) ^ 2)) := by
      have hexp : Real.exp (- (2 * (R : ℝ) * (q - τ) ^ 2)) ≤
          Real.exp (- (2 * (R : ℝ) * (1 / 8 - τ) ^ 2)) :=
        Real.exp_le_exp.2 (by nlinarith [hsq])
      exact le_trans hrej hexp
    have hcover : (Set.univ : Set Ω') =
        {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω} ∪ {ω | ∑ j, acc j ω < (R : ℝ) * τ} := by
      ext ω
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq]
      exact iff_of_true trivial (le_or_gt _ _)
    have hunion : (1 : ℝ) ≤ ν.real {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω} +
        ν.real {ω | ∑ j, acc j ω < (R : ℝ) * τ} := by
      have h1 : ν.real Set.univ ≤ ν.real {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω} +
          ν.real {ω | ∑ j, acc j ω < (R : ℝ) * τ} := by
        rw [hcover]
        exact measureReal_union_le _ _
      have huniv : ν.real Set.univ = 1 := by
        simp [Measure.real, measure_univ]
      rw [huniv] at h1
      exact h1
    have hsmall : ν.real {ω | ∑ j, acc j ω < (R : ℝ) * τ} ≤ δ := le_trans hrej' hRδ
    linarith
  · intro hcase
    have hq : q ≤ 4 / (M : ℝ) :=
      hlm_round_case_ii μ (by omega : 1 ≤ M) hε hℓ p draw hdraw hbound hmean hm hlm hcase
    have hqτ : q ≤ τ := le_trans hq hτ_ge
    have hacc_le : ν.real {ω | (R : ℝ) * τ ≤ ∑ j, acc j ω} ≤
        Real.exp (- (2 * (R : ℝ) * (τ - q) ^ 2)) :=
      amplify_case_ii ν R acc hacc haccbound hqτ haccmean haccm
    have hgap2 : τ - 4 / (M : ℝ) = 1 / 8 - τ := by rw [hτ]; ring
    have hsq : (τ - 4 / (M : ℝ)) ^ 2 ≤ (τ - q) ^ 2 := by nlinarith
    have hexp : Real.exp (- (2 * (R : ℝ) * (τ - q) ^ 2)) ≤
        Real.exp (- (2 * (R : ℝ) * (1 / 8 - τ) ^ 2)) := by
      rw [← hgap2]
      exact Real.exp_le_exp.2 (by nlinarith [hsq])
    exact le_trans (le_trans hacc_le hexp) hRδ

/-- Explicit copy budget for Lemma 14: with `ℓ = ⌈4 log M/ε²⌉₊` and
`R = ⌈2 log(1/δ)/(1/8 − τ)²⌉₊`, the number of copies is at most
`(2 log(1/δ)/(1/8 − τ)² + 1) (4 log M/ε² + 1)`. -/
theorem lemma14_copy_budget {M : ℕ} {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hτ : τ < 1 / 8) :
    ((Nat.ceil (2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2) *
      Nat.ceil (4 * Real.log (M : ℝ) / ε ^ 2) : ℕ) : ℝ) ≤
      (2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2 + 1) * (4 * Real.log (M : ℝ) / ε ^ 2 + 1) := by
  have hR0 : 0 ≤ 2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2 := by
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by
      rw [one_le_div hδ]
      linarith)
    positivity
  have hℓ0 : 0 ≤ 4 * Real.log (M : ℝ) / ε ^ 2 := by
    have hlogM : 0 ≤ Real.log (M : ℝ) := by
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hMpos)
    positivity
  have hR : (Nat.ceil (2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2) : ℝ) ≤
      2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2 + 1 := by
    have h : (Nat.ceil (2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2) : ℝ) <
        2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2 + 1 := Nat.ceil_lt_add_one hR0
    linarith
  have hℓ : (Nat.ceil (4 * Real.log (M : ℝ) / ε ^ 2) : ℝ) ≤ 4 * Real.log (M : ℝ) / ε ^ 2 + 1 := by
    have h : (Nat.ceil (4 * Real.log (M : ℝ) / ε ^ 2) : ℝ) <
        4 * Real.log (M : ℝ) / ε ^ 2 + 1 := Nat.ceil_lt_add_one hℓ0
    linarith
  have hcast : ((Nat.ceil (2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2) *
      Nat.ceil (4 * Real.log (M : ℝ) / ε ^ 2) : ℕ) : ℝ) =
      (Nat.ceil (2 * Real.log (1 / δ) / (1 / 8 - τ) ^ 2) : ℝ) *
        (Nat.ceil (4 * Real.log (M : ℝ) / ε ^ 2) : ℝ) := by norm_cast
  rw [hcast]
  exact mul_le_mul hR hℓ (by positivity) (by linarith)

/-- Monotonicity of `x ↦ exp(−x)`. -/
theorem exp_neg_le_exp_neg {x y : ℝ} (h : y ≤ x) : Real.exp (-x) ≤ Real.exp (-y) :=
  Real.exp_le_exp.2 (by linarith)

/-! ### Part 6: Proposition 20 (promise-gap threshold decisions, p. 24) -/

/-- Proposition 20, single index: with `k ≥ 4 log(2M/δ)/ε²` copies, the collective measurement that
accepts iff at least `(c − ε/2) k` invocations accept decides the promise gap with error at most
`δ²/(4M²)`. -/
theorem prop20_index_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M k : ℕ} (hM : 1 ≤ M) {c p ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hk : 4 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 ≤ (k : ℝ))
    (draw : Fin k → Ω → ℝ) (hdraw : iIndepFun draw μ)
    (hbound : ∀ j ω, draw j ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, AEMeasurable (draw j) μ) :
    (c ≤ p → μ.real {ω | ∑ j, draw j ω < (c - ε / 2) * (k : ℝ)} ≤ δ ^ 2 / (4 * (M : ℝ) ^ 2)) ∧
      (p ≤ c - ε → μ.real {ω | (c - ε / 2) * (k : ℝ) ≤ ∑ j, draw j ω} ≤
        δ ^ 2 / (4 * (M : ℝ) ^ 2)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hbudget : 2 * Real.log (2 * (M : ℝ) / δ) ≤ (k : ℝ) * ε ^ 2 / 2 := by
    have h1 : 4 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 * ε ^ 2 ≤ (k : ℝ) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have h2 : 4 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 * ε ^ 2 =
        4 * Real.log (2 * (M : ℝ) / δ) := by field_simp [hε.ne']
    linarith
  have hexp_bound : ∀ s : ℝ, 2 * Real.log (2 * (M : ℝ) / δ) ≤ 2 * (k : ℝ) * s ^ 2 →
      Real.exp (- (2 * (k : ℝ) * s ^ 2)) ≤ δ ^ 2 / (4 * (M : ℝ) ^ 2) := by
    intro s hs
    have hle : Real.exp (- (2 * (k : ℝ) * s ^ 2)) ≤
        Real.exp (- (2 * Real.log (2 * (M : ℝ) / δ))) := exp_neg_le_exp_neg hs
    have heq : Real.exp (- (2 * Real.log (2 * (M : ℝ) / δ))) = δ ^ 2 / (4 * (M : ℝ) ^ 2) := by
      have hpos : (0 : ℝ) < 2 * (M : ℝ) / δ := by positivity
      have hlog : -(2 * Real.log (2 * (M : ℝ) / δ)) =
          -Real.log ((2 * (M : ℝ) / δ) ^ 2) := by
        rw [Real.log_pow]
        ring
      rw [hlog, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hMpos.ne', hδ.ne']
      ring
    linarith
  constructor
  · intro hp
    have ht0 : 0 ≤ p - (c - ε / 2) := by linarith
    have hlow := hoeffding_lower μ k draw hdraw hbound p hmean hm ht0
    have hsub : {ω | ∑ j, draw j ω < (c - ε / 2) * (k : ℝ)} ⊆
        {ω | ∑ j, draw j ω ≤ (k : ℝ) * (p - (p - (c - ε / 2)))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have heq : (k : ℝ) * (p - (p - (c - ε / 2))) = (c - ε / 2) * (k : ℝ) := by ring
      rw [heq]
      exact le_of_lt hω
    have hmono := le_trans (measureReal_mono hsub) hlow
    have hgap : ε / 2 ≤ p - (c - ε / 2) := by linarith
    have hsq : (ε / 2) ^ 2 ≤ (p - (c - ε / 2)) ^ 2 := by nlinarith
    have hbig : 2 * Real.log (2 * (M : ℝ) / δ) ≤ 2 * (k : ℝ) * (p - (c - ε / 2)) ^ 2 := by
      have h3 : 2 * (k : ℝ) * (ε / 2) ^ 2 ≤ 2 * (k : ℝ) * (p - (c - ε / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h4 : 2 * (k : ℝ) * (ε / 2) ^ 2 = (k : ℝ) * ε ^ 2 / 2 := by ring
      linarith
    exact le_trans hmono (hexp_bound _ hbig)
  · intro hp
    have ht0 : 0 ≤ c - ε / 2 - p := by linarith
    have hup := hoeffding_upper μ k draw hdraw hbound p hmean hm ht0
    have hset : {ω | (c - ε / 2) * (k : ℝ) ≤ ∑ j, draw j ω} =
        {ω | (k : ℝ) * (p + (c - ε / 2 - p)) ≤ ∑ j, draw j ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have heq : (k : ℝ) * (p + (c - ε / 2 - p)) = (c - ε / 2) * (k : ℝ) := by ring
      rw [heq]
    rw [hset]
    have hgap : ε / 2 ≤ c - ε / 2 - p := by linarith
    have hsq : (ε / 2) ^ 2 ≤ (c - ε / 2 - p) ^ 2 := by nlinarith
    have hbig : 2 * Real.log (2 * (M : ℝ) / δ) ≤ 2 * (k : ℝ) * (c - ε / 2 - p) ^ 2 := by
      have h3 : 2 * (k : ℝ) * (ε / 2) ^ 2 ≤ 2 * (k : ℝ) * (c - ε / 2 - p) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h4 : 2 * (k : ℝ) * (ε / 2) ^ 2 = (k : ℝ) * ε ^ 2 / 2 := by ring
      linarith
    exact le_trans hup (hexp_bound _ hbig)

/-- The Quantum Union Bound (Lemma 12) as an explicit hypothesis: if each of `M` successive
collective measurements errs with probability at most `B`, the joint failure probability is at most
`2 M √B`. -/
def QuantumUnionBound (M : ℕ) (B : ℝ) (jointFail : ℝ) : Prop :=
  jointFail ≤ 2 * (M : ℝ) * Real.sqrt B

/-- Proposition 20 (p. 24): with per-index error `δ²/(4M²)` and the Quantum Union Bound, the joint
failure probability of the `M` threshold decisions is at most `δ`. -/
theorem prop20_joint_failure {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) (jointFail : ℝ)
    (hqub : QuantumUnionBound M (δ ^ 2 / (4 * (M : ℝ) ^ 2)) jointFail) :
    jointFail ≤ δ := by
  unfold QuantumUnionBound at hqub
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt : Real.sqrt (δ ^ 2 / (4 * (M : ℝ) ^ 2)) = δ / (2 * (M : ℝ)) := by
    have h4 : (4 : ℝ) * (M : ℝ) ^ 2 = (2 * (M : ℝ)) ^ 2 := by ring
    rw [Real.sqrt_div (by positivity), h4, Real.sqrt_sq hδ.le, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hqub
  have hcalc : 2 * (M : ℝ) * (δ / (2 * (M : ℝ))) = δ := by field_simp [hMpos.ne']
  linarith

end QatlibClassicalShadows.Papers.ShadowTomoAar18.AmplifiedTests
