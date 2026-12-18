/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomoAar18.AmplifiedTests
public import QatlibClassicalShadows.Papers.ShadowTomoAar18.Applications
public import QatlibClassicalShadows.Papers.ShadowTomoAar18.GentleSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Postselected learning, Theorem 2 assembly, and §1.3 computational cost

This module formalizes the postselected-learning analysis of Section 5 (pp. 15–19), the assembled
Theorem 2 guarantee (§1.1, pp. 2–3), and the §1.3 computational-cost ledger (p. 7) of
[ShadowTomoAar18] (`1711.01053v2`, Scott Aaronson, "Shadow Tomography of Quantum States").

* **Part 1 (Markov decay, p. 17)**: on the hypothesis state `ρ*_t`, the expected number of
  accepting invocations of `E_j` is `θ q` with `θ = Tr(E_j ρ_t)`, so Markov's inequality gives
  `Tr(F_t ρ*_t) ≤ 1 − 2ε/9` in both the `+` and `−` cases without assuming register independence.
* **Part 2 (amplification thresholds, p. 16)**: on the `q` independent true copies, Hoeffding's
  bound gives acceptance at least `5/6` when `|Tr(E_j ρ) − θ| ≥ ε`, at most `1/3` when
  `|Tr(E_j ρ) − θ| ≤ ε/2`, and rejection probability at most `exp(−ε² q / 8)` for `F_t`.
* **Part 3 (survival probability & Erratum e003, pp. 17–18)**: geometric decay
  `p_t ≤ (1 − 2ε/9)^t` versus the lower bound `p_t ≥ 0.9 / D^q` inside the paper's window
  `T = o(log² D / ε⁴)`. Under the printed Lemma 12 Quantum Union Bound `1 − 2 T √B`, taking
  `B = ε⁸ / log⁴ D` (doubling the constant in `q` to `16 log(log² D / ε⁴) ≤ ε² q`) gives the
  non-vacuous window `20 T ε⁴ ≤ log² D`. Using Wilde's stronger `1 − 2 √(T B)` (displayed on
  p. 18) directly uses `B = ε⁴ / log² D` under `400 T ε⁴ ≤ log² D`. We also prove
  `erratum_e003_printed_qub_window_conflict`, showing that plugging p. 18's `B = ε⁴ / log² D` into
  p. 13's printed `1 − 2 T √B` yields `20 T ε² ≤ log D`, which is contradictory with the halting
  iteration budget for all `ε ∈ (0, 1/2]` and `D > 1`.
* **Part 4 (iteration bound & non-vacuous window satisfaction, p. 18)**: halting by
  `T = ⌈(9/(2ε))(q log D + log(10/9))⌉ + 1`, together with an explicit non-vacuity theorem proving
  that for every `D ≥ e` and sufficiently small `ε > 0` (explicitly quantified), `q = ampQ D 64 ε`
  and `T = iterBudget D q ε` simultaneously satisfy the Hoeffding, QUB, halting, window, and
  `T β ≤ δ` conditions.
* **Part 5 (Theorem 2 assembly & copy ledgers, §§1.1 & 5, pp. 2–3, 18–19)**: union bound
  `1 − T β ≥ 1 − δ`, end-to-end halting correctness (`∀ i, |p_i − θ_{t,i}| < ε`), explicit `ε⁻⁵`
  copy ledger `T q ℓ`, and the `ε⁻⁴` online-learning ledger of [8] instantiating
  `Applications.ShadowLedger`.
* **Part 6 (§1.3 computational-cost ledger, p. 7)**: loose measurement-count bounds
  `Õ(M log D / ε⁴)` (online-learning loop) and `Õ(M log D / ε⁵)` (postselection loop), general
  measurement gate-cost scaling with `O(D²)` gates per measurement, and classical hypothesis storage
  `D^{2q} = D^{O(ε⁻² (log log D + log(1/ε)))}` (distinguishing classical postselection on `ρ*_t`
  from physical postselection on the unknown input).
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace QatlibClassicalShadows.Papers.ShadowTomoAar18.PostselectedLearning

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open QatlibClassicalShadows.Papers.ShadowTomoAar18.AmplifiedTests (hoeffding_lower hoeffding_upper)
open QatlibClassicalShadows.Papers.ShadowTomoAar18.Applications (ShadowLedger)
open QatlibClassicalShadows.Papers.ShadowTomoAar18.GentleSearch (lemma15_copy_budget)

/-! ### Part 1: Markov's inequality and the two postselection estimates -/

/-- Markov's inequality on a probability space: a measurable `Y` with values in `[0, B]`
satisfies `a · Pr[Y ≥ a] ≤ E[Y]` for every `a > 0`. -/
theorem markov_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hYm : Measurable Y) {B : ℝ} (hB : ∀ ω, Y ω ∈ Set.Icc 0 B) {a : ℝ} (ha : 0 < a) :
    a * μ.real {ω | a ≤ Y ω} ≤ ∫ ω, Y ω ∂μ := by
  have hset : MeasurableSet {ω | a ≤ Y ω} := measurableSet_le measurable_const hYm
  have hYint : Integrable Y μ := Integrable.of_mem_Icc 0 B hYm.aemeasurable (ae_of_all _ hB)
  have h0 : 0 ≤ᵐ[μ] (fun ω => a * Set.indicator {ω | a ≤ Y ω} (fun _ => (1 : ℝ)) ω) := by
    filter_upwards with ω
    by_cases h : a ≤ Y ω
    · simp [Set.indicator, h, ha.le]
    · simp [Set.indicator, h]
  have hle : (fun ω => a * Set.indicator {ω | a ≤ Y ω} (fun _ => (1 : ℝ)) ω) ≤ᵐ[μ] Y := by
    filter_upwards with ω
    by_cases h : a ≤ Y ω
    · simp [Set.indicator, h]
    · simp [Set.indicator, h, (hB ω).1]
  have hmono := integral_mono_of_nonneg h0 hYint hle
  rwa [integral_const_mul, integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one] at hmono

/-- The algebraic content of the Markov estimates: `u / (u + ε/4) ≤ 1 − 2ε/9` for `u ∈ [0, 1]`
and `ε ≤ 1/2`. -/
theorem ratio_le_drop {u ε : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    u / (u + ε / 4) ≤ 1 - 2 * ε / 9 := by
  have hpos : 0 < u + ε / 4 := by positivity
  rw [div_le_iff₀ hpos]
  have hprod : 0 ≤ ε * (1 - u) := mul_nonneg hε₀.le (sub_nonneg.mpr hu₁)
  nlinarith

/-- Markov decay of one postselection step on the hypothesis state (p. 17). The expected number of
accepting invocations of `E_j` on the `q` registers of `ρ*_t` is `u q`, where `u = Tr(E_j ρ_t)` in
the `+` case and `u = 1 − Tr(E_j ρ_t)` in the `−` case, and `F_t` accepts iff the corresponding
count exceeds `u + ε/4` (times `q`), so the acceptance probability is at most
`u / (u + ε/4) ≤ 1 − 2ε/9`. No independence of the `q` registers is assumed. -/
theorem markov_drop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hYm : Measurable Y) {q : ℕ} (hq : 0 < q) {u ε : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hY : ∀ ω, Y ω ∈ Set.Icc 0 (q : ℝ))
    (hmean : ∫ ω, Y ω ∂μ = u * q) :
    μ.real {ω | (u + ε / 4) * q ≤ Y ω} ≤ 1 - 2 * ε / 9 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : 0 < (u + ε / 4) * q := by positivity
  have h := markov_le μ hYm (fun ω => by exact_mod_cast hY ω) ha
  rw [hmean] at h
  have hpos : 0 < u + ε / 4 := by positivity
  refine le_trans ?_ (ratio_le_drop hu₀ hu₁ hε₀ hε₁)
  rw [le_div_iff₀ hpos]
  by_contra hcon
  have hlt : u < μ.real {ω | (u + ε / 4) * q ≤ Y ω} * (u + ε / 4) := lt_of_not_ge hcon
  have hcon' : 0 < (u + ε / 4) * μ.real {ω | (u + ε / 4) * q ≤ Y ω} - u := by nlinarith
  have hprod : ((u + ε / 4) * μ.real {ω | (u + ε / 4) * q ≤ Y ω} - u) * q > 0 :=
    mul_pos hcon' hq'
  have hring : ((u + ε / 4) * μ.real {ω | (u + ε / 4) * q ≤ Y ω} - u) * q =
      (u + ε / 4) * q * μ.real {ω | (u + ε / 4) * q ≤ Y ω} - u * q := by ring
  rw [hring] at hprod
  linarith

/-- Markov decay of the `+` postselection step on the hypothesis state (p. 17): with
`θ = Tr(E_j ρ_t)` and `N` the number of accepting invocations among the `q` registers, `F_t`
accepts iff at least `(θ + ε/4) q` invocations accept. -/
theorem markov_drop_plus {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : Ω → ℝ} (hNm : Measurable N) {q : ℕ} (hq : 0 < q) {θ ε : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hN : ∀ ω, N ω ∈ Set.Icc 0 (q : ℝ))
    (hmean : ∫ ω, N ω ∂μ = θ * q) :
    μ.real {ω | (θ + ε / 4) * q ≤ N ω} ≤ 1 - 2 * ε / 9 :=
  markov_drop μ hNm hq hθ₀ hθ₁ hε₀ hε₁ hN hmean

/-- Markov decay of the `−` postselection step on the hypothesis state (p. 17): `F_t` accepts iff
at most `(θ − ε/4) q` invocations accept, i.e. iff the number of *rejecting* invocations is at
least `(1 − θ + ε/4) q`. -/
theorem markov_drop_minus {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : Ω → ℝ} (hNm : Measurable N) {q : ℕ} (hq : 0 < q) {θ ε : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hN : ∀ ω, N ω ∈ Set.Icc 0 (q : ℝ))
    (hmean : ∫ ω, N ω ∂μ = θ * q) :
    μ.real {ω | N ω ≤ (θ - ε / 4) * q} ≤ 1 - 2 * ε / 9 := by
  let Y : Ω → ℝ := fun ω => q - N ω
  have hYm : Measurable Y := measurable_const.sub hNm
  have hY : ∀ ω, Y ω ∈ Set.Icc 0 (q : ℝ) := by
    intro ω
    obtain ⟨h0, h1⟩ := hN ω
    simp only [Y, Set.mem_Icc]
    constructor <;> linarith
  have hmeanY : ∫ ω, Y ω ∂μ = (1 - θ) * q := by
    have hNint : Integrable N μ :=
      Integrable.of_mem_Icc 0 q hNm.aemeasurable (ae_of_all _ fun ω => by exact_mod_cast hN ω)
    simp only [Y, integral_sub (integrable_const _) hNint, integral_const, smul_eq_mul, hmean,
      probReal_univ, one_mul]
    ring
  have h := markov_drop μ hYm hq (sub_nonneg.mpr hθ₁) (by linarith) hε₀ hε₁ hY hmeanY
  have hset : {ω | (1 - θ + ε / 4) * q ≤ Y ω} = {ω | N ω ≤ (θ - ε / 4) * q} := by
    ext ω
    simp only [Y, Set.mem_ofPred_eq]
    have hid : q - (1 - θ + ε / 4) * q = (θ - ε / 4) * q := by ring
    constructor <;> intro hle <;> linarith [hid, hle]
  rwa [hset] at h

/-! ### Part 2: Amplification thresholds on the true independent copies -/

/-- Acceptance probability of the amplified `+` test with threshold `θ + t`: apply `E_j` to each of
the `q` independent copies of `ρ` and accept iff at least `(θ + t) q` invocations accept. -/
noncomputable def acceptAbove {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : ℕ) (θ t : ℝ)
    (draw : Fin q → Ω → ℝ) : ℝ :=
  μ.real {ω | (θ + t) * q ≤ ∑ j, draw j ω}

/-- Acceptance probability of the amplified `−` test with threshold `θ − t`: accept iff at most
`(θ − t) q` invocations accept. -/
noncomputable def acceptBelow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : ℕ) (θ t : ℝ)
    (draw : Fin q → Ω → ℝ) : ℝ :=
  μ.real {ω | ∑ j, draw j ω ≤ (θ - t) * q}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The Hoeffding exponent `exp(−ε²q/8)` is at most `1/c` when `ε² q ≥ 8 log c`. -/
lemma exp_tail_le {ε : ℝ} {q : ℕ} {c : ℝ} (hq : 8 * Real.log c ≤ ε ^ 2 * q)
    (hc : 1 ≤ c) : Real.exp (- (ε ^ 2 * q / 8)) ≤ 1 / c := by
  have hc0 : 0 < 1 / c := by positivity
  have hid : Real.log (1 / c) = -Real.log c := by
    rw [Real.log_div (by norm_num) (by linarith [hc]), Real.log_one, zero_sub]
  have h1 : Real.exp (- (ε ^ 2 * q / 8)) ≤ Real.exp (Real.log (1 / c)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hid, neg_le_neg_iff, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    nlinarith
  rwa [Real.exp_log hc0] at h1

/-- Threshold comparison with the natural number of copies on the left. -/
lemma mulq_le_mulq_left {a b : ℝ} (q : ℕ) (h : a ≤ b) : a * q ≤ (q : ℝ) * b := by
  calc a * q = (q : ℝ) * a := mul_comm _ _
    _ ≤ (q : ℝ) * b := mul_le_mul_of_nonneg_left h (by exact_mod_cast Nat.zero_le q)

/-- Threshold comparison with the natural number of copies on the right. -/
lemma mulq_le_mulq_right {a b : ℝ} (q : ℕ) (h : a ≤ b) : (q : ℝ) * a ≤ b * q := by
  calc (q : ℝ) * a = a * q := mul_comm _ _
    _ ≤ b * q := mul_le_mul_of_nonneg_right h (by exact_mod_cast Nat.zero_le q)

lemma acceptAbove_eq_one_sub (q : ℕ) (θ t : ℝ) (draw : Fin q → Ω → ℝ)
    (hm : ∀ j, Measurable (draw j)) :
    acceptAbove μ q θ t draw = 1 - μ.real {ω | ∑ j, draw j ω < (θ + t) * q} := by
  have hsum : Measurable (fun ω => ∑ j, draw j ω) := Finset.measurable_sum _ fun j _ => hm j
  have hset : MeasurableSet {ω | ∑ j, draw j ω < (θ + t) * q} :=
    measurableSet_lt hsum measurable_const
  have hcompl : {ω | ∑ j, draw j ω < (θ + t) * q}ᶜ = {ω | (θ + t) * q ≤ ∑ j, draw j ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [acceptAbove, ← hcompl, probReal_compl_eq_one_sub hset]

lemma acceptBelow_eq_one_sub (q : ℕ) (θ t : ℝ) (draw : Fin q → Ω → ℝ)
    (hm : ∀ j, Measurable (draw j)) :
    acceptBelow μ q θ t draw = 1 - μ.real {ω | (θ - t) * q < ∑ j, draw j ω} := by
  have hsum : Measurable (fun ω => ∑ j, draw j ω) := Finset.measurable_sum _ fun j _ => hm j
  have hset : MeasurableSet {ω | (θ - t) * q < ∑ j, draw j ω} :=
    measurableSet_lt measurable_const hsum
  have hcompl : {ω | (θ - t) * q < ∑ j, draw j ω}ᶜ = {ω | ∑ j, draw j ω ≤ (θ - t) * q} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [acceptBelow, ← hcompl, probReal_compl_eq_one_sub hset]

variable (μ)

/-- Hoeffding tail of the amplified `+` test on the true copies: if `p ≤ θ + ε/2`, the test with
threshold `θ + 3ε/4` accepts with probability at most `exp(−ε²q/8)`. -/
lemma acceptAbove_le_of_mean_le {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (draw : Fin q → Ω → ℝ)
    (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j)) (hp : p ≤ θ + ε / 2) :
    acceptAbove μ q θ (3 * ε / 4) draw ≤ Real.exp (- (ε ^ 2 * q / 8)) := by
  have ht0 : 0 ≤ ε / 4 := by positivity
  have hup := hoeffding_upper μ q draw hdraw hbound p hmean (fun j => (hm j).aemeasurable) ht0
  have hid : 2 * (q : ℝ) * (ε / 4) ^ 2 = ε ^ 2 * q / 8 := by ring
  rw [hid] at hup
  have hsub : {ω | (θ + 3 * ε / 4) * q ≤ ∑ j, draw j ω} ⊆
      {ω | (q : ℝ) * (p + ε / 4) ≤ ∑ j, draw j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (mulq_le_mulq_right q (by linarith : p + ε / 4 ≤ θ + 3 * ε / 4)).trans hω
  exact (measureReal_mono hsub).trans hup

/-- Hoeffding tail of the amplified `−` test on the true copies: if `θ − ε/2 ≤ p`, the test with
threshold `θ − 3ε/4` accepts with probability at most `exp(−ε²q/8)`. -/
lemma acceptBelow_le_of_mean_ge {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (draw : Fin q → Ω → ℝ)
    (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j)) (hp : θ - ε / 2 ≤ p) :
    acceptBelow μ q θ (3 * ε / 4) draw ≤ Real.exp (- (ε ^ 2 * q / 8)) := by
  have ht0 : 0 ≤ ε / 4 := by positivity
  have hlow := hoeffding_lower μ q draw hdraw hbound p hmean (fun j => (hm j).aemeasurable) ht0
  have hid : 2 * (q : ℝ) * (ε / 4) ^ 2 = ε ^ 2 * q / 8 := by ring
  rw [hid] at hlow
  have hsub : {ω | ∑ j, draw j ω ≤ (θ - 3 * ε / 4) * q} ⊆
      {ω | ∑ j, draw j ω ≤ (q : ℝ) * (p - ε / 4)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (mulq_le_mulq_left q (by linarith : θ - 3 * ε / 4 ≤ p - ε / 4))
  exact (measureReal_mono hsub).trans hlow

/-- Amplified `+` test, large true mean (p. 16): if `Tr(E_j ρ) ≥ θ + ε` then `E*_{j,t,+}` accepts
the true copies with probability at least `5/6`, provided `ε² q ≥ 8 log 6`. -/
theorem acceptAbove_ge {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (hq : 8 * Real.log 6 ≤ ε ^ 2 * q)
    (draw : Fin q → Ω → ℝ) (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j)) (hp : θ + ε ≤ p) :
    5 / 6 ≤ acceptAbove μ q θ (3 * ε / 4) draw := by
  rw [acceptAbove_eq_one_sub q θ (3 * ε / 4) draw hm]
  have ht0 : 0 ≤ ε / 4 := by positivity
  have hlow := hoeffding_lower μ q draw hdraw hbound p hmean (fun j => (hm j).aemeasurable) ht0
  have hid : 2 * (q : ℝ) * (ε / 4) ^ 2 = ε ^ 2 * q / 8 := by ring
  rw [hid] at hlow
  have hsub : {ω | ∑ j, draw j ω < (θ + 3 * ε / 4) * q} ⊆
      {ω | ∑ j, draw j ω ≤ (q : ℝ) * (p - ε / 4)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le.trans (mulq_le_mulq_left q (by linarith : θ + 3 * ε / 4 ≤ p - ε / 4))
  have h2 : μ.real {ω | ∑ j, draw j ω < (θ + 3 * ε / 4) * q} ≤ 1 / 6 :=
    (measureReal_mono hsub).trans (hlow.trans (exp_tail_le hq (by norm_num)))
  linarith

/-- Amplified `−` test, small true mean (p. 16): if `Tr(E_j ρ) ≤ θ − ε` then `E*_{j,t,−}` accepts
the true copies with probability at least `5/6`, provided `ε² q ≥ 8 log 6`. -/
theorem acceptBelow_ge {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (hq : 8 * Real.log 6 ≤ ε ^ 2 * q)
    (draw : Fin q → Ω → ℝ) (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j)) (hp : p ≤ θ - ε) :
    5 / 6 ≤ acceptBelow μ q θ (3 * ε / 4) draw := by
  rw [acceptBelow_eq_one_sub q θ (3 * ε / 4) draw hm]
  have ht0 : 0 ≤ ε / 4 := by positivity
  have hup := hoeffding_upper μ q draw hdraw hbound p hmean (fun j => (hm j).aemeasurable) ht0
  have hid : 2 * (q : ℝ) * (ε / 4) ^ 2 = ε ^ 2 * q / 8 := by ring
  rw [hid] at hup
  have hsub : {ω | (θ - 3 * ε / 4) * q < ∑ j, draw j ω} ⊆
      {ω | (q : ℝ) * (p + ε / 4) ≤ ∑ j, draw j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (mulq_le_mulq_right q (by linarith : p + ε / 4 ≤ θ - 3 * ε / 4)).trans hω.le
  have h2 : μ.real {ω | (θ - 3 * ε / 4) * q < ∑ j, draw j ω} ≤ 1 / 6 :=
    (measureReal_mono hsub).trans (hup.trans (exp_tail_le hq (by norm_num)))
  linarith

/-- Amplified `+` test, small gap (p. 16): if `|Tr(E_j ρ) − θ| ≤ ε/2` then `E*_{j,t,+}` accepts
with probability at most `1/3`, provided `ε² q ≥ 8 log 3`. -/
theorem acceptAbove_le_small {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (hq : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (draw : Fin q → Ω → ℝ) (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j))
    (hp : |p - θ| ≤ ε / 2) :
    acceptAbove μ q θ (3 * ε / 4) draw ≤ 1 / 3 :=
  (acceptAbove_le_of_mean_le μ hε draw hdraw hbound hmean hm (by linarith [(abs_le.mp hp).2])).trans
    (exp_tail_le hq (by norm_num))

/-- Amplified `−` test, small gap (p. 16): if `|Tr(E_j ρ) − θ| ≤ ε/2` then `E*_{j,t,−}` accepts
with probability at most `1/3`, provided `ε² q ≥ 8 log 3`. -/
theorem acceptBelow_le_small {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (hq : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (draw : Fin q → Ω → ℝ) (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j))
    (hp : |p - θ| ≤ ε / 2) :
    acceptBelow μ q θ (3 * ε / 4) draw ≤ 1 / 3 :=
  (acceptBelow_le_of_mean_ge μ hε draw hdraw hbound hmean hm (by linarith [(abs_le.mp hp).1])).trans
    (exp_tail_le hq (by norm_num))

/-- Separation of the true mean in the `+` case (p. 17): if the amplified `+` test with threshold
`θ + 3ε/4` accepts the true copies with probability at least `2/3`, then `θ + ε/2 < Tr(E_j ρ)`. -/
theorem mean_separated_plus {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (hq : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (draw : Fin q → Ω → ℝ) (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j))
    (hacc : 2 / 3 ≤ acceptAbove μ q θ (3 * ε / 4) draw) : θ + ε / 2 < p := by
  by_contra hcon
  have hp : p ≤ θ + ε / 2 := not_lt.mp hcon
  have h := acceptAbove_le_of_mean_le μ hε draw hdraw hbound hmean hm hp
  have htail := exp_tail_le hq (by norm_num : (1 : ℝ) ≤ 3)
  linarith

/-- Separation of the true mean in the `−` case (p. 17): if the amplified `−` test with threshold
`θ − 3ε/4` accepts the true copies with probability at least `2/3`, then `Tr(E_j ρ) < θ − ε/2`. -/
theorem mean_separated_minus {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (hq : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (draw : Fin q → Ω → ℝ) (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j))
    (hacc : 2 / 3 ≤ acceptBelow μ q θ (3 * ε / 4) draw) : p < θ - ε / 2 := by
  by_contra hcon
  have hp : θ - ε / 2 ≤ p := not_lt.mp hcon
  have h := acceptBelow_le_of_mean_ge μ hε draw hdraw hbound hmean hm hp
  have htail := exp_tail_le hq (by norm_num : (1 : ℝ) ≤ 3)
  linarith

/-- Rejection of the postselection `F_t` by the true copies in the `+` case (p. 17): if
`θ + ε/2 < Tr(E_j ρ)`, then `F_t` (threshold `θ + ε/4`) rejects `ρ*` with probability at most
`exp(−ε²q/8)`. -/
theorem rejectTrue_plus_le {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (draw : Fin q → Ω → ℝ)
    (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j)) (hp : θ + ε / 2 < p) :
    1 - acceptAbove μ q θ (ε / 4) draw ≤ Real.exp (- (ε ^ 2 * q / 8)) := by
  rw [acceptAbove_eq_one_sub q θ (ε / 4) draw hm]
  have ht0 : 0 ≤ ε / 4 := by positivity
  have hlow := hoeffding_lower μ q draw hdraw hbound p hmean (fun j => (hm j).aemeasurable) ht0
  have hid : 2 * (q : ℝ) * (ε / 4) ^ 2 = ε ^ 2 * q / 8 := by ring
  rw [hid] at hlow
  have hsub : {ω | ∑ j, draw j ω < (θ + ε / 4) * q} ⊆
      {ω | ∑ j, draw j ω ≤ (q : ℝ) * (p - ε / 4)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le.trans (mulq_le_mulq_left q (by linarith : θ + ε / 4 ≤ p - ε / 4))
  have h2 := (measureReal_mono hsub).trans hlow
  linarith

/-- Rejection of the postselection `F_t` by the true copies in the `−` case (p. 17): if
`Tr(E_j ρ) < θ − ε/2`, then `F_t` (threshold `θ − ε/4`) rejects `ρ*` with probability at most
`exp(−ε²q/8)`. -/
theorem rejectTrue_minus_le {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (draw : Fin q → Ω → ℝ)
    (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j)) (hp : p < θ - ε / 2) :
    1 - acceptBelow μ q θ (ε / 4) draw ≤ Real.exp (- (ε ^ 2 * q / 8)) := by
  rw [acceptBelow_eq_one_sub q θ (ε / 4) draw hm]
  have ht0 : 0 ≤ ε / 4 := by positivity
  have hup := hoeffding_upper μ q draw hdraw hbound p hmean (fun j => (hm j).aemeasurable) ht0
  have hid : 2 * (q : ℝ) * (ε / 4) ^ 2 = ε ^ 2 * q / 8 := by ring
  rw [hid] at hup
  have hsub : {ω | (θ - ε / 4) * q < ∑ j, draw j ω} ⊆
      {ω | (q : ℝ) * (p + ε / 4) ≤ ∑ j, draw j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (mulq_le_mulq_right q (by linarith : p + ε / 4 ≤ θ - ε / 4)).trans hω.le
  have h2 := (measureReal_mono hsub).trans hup
  linarith

/-! ### Part 3: Survival probability of the postselections and Erratum e003 -/

/-- Acceptance probability of the postselection `F_t` on the true copies: the amplified test of
`E_{j_t}` with threshold `θ_t + ε/4` (`+` case) or `θ_t − ε/4` (`−` case). -/
noncomputable def acceptTrue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : ℕ) (ε : ℝ)
    (sgn : ℕ → Bool) (θ : ℕ → ℝ) (draw : ℕ → Fin q → Ω → ℝ) (t : ℕ) : ℝ :=
  if sgn t then acceptAbove μ q (θ t) (ε / 4) (draw t) else acceptBelow μ q (θ t) (ε / 4) (draw t)

/-- Acceptance probability of the search test on the true copies: the amplified test of `E_{j_t}`
with threshold `θ_t + 3ε/4` (`+` case) or `θ_t − 3ε/4` (`−` case). -/
noncomputable def acceptSearch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : ℕ) (ε : ℝ)
    (sgn : ℕ → Bool) (θ : ℕ → ℝ) (draw : ℕ → Fin q → Ω → ℝ) (t : ℕ) : ℝ :=
  if sgn t then acceptAbove μ q (θ t) (3 * ε / 4) (draw t)
  else acceptBelow μ q (θ t) (3 * ε / 4) (draw t)

/-- Acceptance probability of the postselection `F_t` on the hypothesis state `ρ*_t`, where
`count t` is the number of accepting invocations of `E_{j_t}` on its `q` registers. -/
noncomputable def acceptHyp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : ℕ) (ε : ℝ)
    (sgn : ℕ → Bool) (θ : ℕ → ℝ) (count : ℕ → Ω → ℝ) (t : ℕ) : ℝ :=
  if sgn t then μ.real {ω | (θ t + ε / 4) * q ≤ count t ω}
  else μ.real {ω | count t ω ≤ (θ t - ε / 4) * q}

/-- The postselected-learning run of Section 5 as explicit data. The classical-probability content
(independent true copies, hypothesis counts, survival chain) is modelled concretely; the Quantum
Union Bound (Lemma 12, printed `1 − 2 T √B` form) and the maximally mixed decomposition
`ρ*_0 = D^{-q} ρ* + (1 − D^{-q}) σ` enter as the explicit hypotheses `qub` and `mixed`. -/
structure PostselectedRun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D q T : ℕ) (ε : ℝ) where
  /-- Sign of the postselection at step `t`: `true` for the `+` test, `false` for the `−` test. -/
  sgn : ℕ → Bool
  /-- Hypothesis value `θ_t = Tr(E_{j_t} ρ_t)`. -/
  θ : ℕ → ℝ
  /-- True value `Tr(E_{j_t} ρ)`. -/
  pmean : ℕ → ℝ
  /-- Indicator functions of "`E_{j_t}` accepts" on the `q` independent true copies. -/
  draw : ℕ → Fin q → Ω → ℝ
  draw_indep : ∀ t, iIndepFun (draw t) μ
  draw_bound : ∀ t j ω, draw t j ω ∈ Set.Icc 0 1
  draw_mean : ∀ t j, ∫ ω, draw t j ω ∂μ = pmean t
  draw_meas : ∀ t j, Measurable (draw t j)
  /-- Number of accepting invocations of `E_{j_t}` on the `q` registers of the hypothesis `ρ*_t`. -/
  count : ℕ → Ω → ℝ
  count_bound : ∀ t ω, count t ω ∈ Set.Icc 0 (q : ℝ)
  count_meas : ∀ t, Measurable (count t)
  count_mean : ∀ t, ∫ ω, count t ω ∂μ = θ t * q
  /-- Survival probability `p_t` that the first `t` postselections all succeed. -/
  surv : ℕ → ℝ
  surv_zero : surv 0 = 1
  /-- Chain rule `p_{t+1} = p_t · Tr(F_t ρ*_t)`. -/
  surv_chain : ∀ t, surv (t + 1) = surv t * acceptHyp μ q ε sgn θ count t
  /-- Joint acceptance probability of `F_0, …, F_{T−1}` applied in succession to the true copies. -/
  jointAcceptTrue : ℝ
  /-- Quantum Union Bound (Lemma 12 printed form, explicit hypothesis): if each `F_t` accepts `ρ*`
  with probability at least `1 − B`, then all of them accept with probability at least
  `1 − 2 T √B`. -/
  qub : ∀ B, (∀ t, t < T → 1 - acceptTrue μ q ε sgn θ draw t ≤ B) →
    1 - 2 * (T : ℝ) * Real.sqrt B ≤ jointAcceptTrue
  /-- Maximally mixed decomposition `ρ*_0 = D^{-q} ρ* + (1 − D^{-q}) σ` (explicit hypothesis): the
  survival probability on `ρ*_0` is at least `D^{-q}` times the joint acceptance on `ρ*`. -/
  mixed : (1 / (D : ℝ) ^ q) * jointAcceptTrue ≤ surv T

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D q T : ℕ} {ε : ℝ}

/-- Geometric decay of the survival probability (p. 17): if `p_{t+1} = p_t · a_t` with
`0 ≤ a_t ≤ 1 − 2ε/9`, then `p_t ≤ (1 − 2ε/9)^t`. -/
theorem survival_decay {p a : ℕ → ℝ} {ε : ℝ} (hp : ∀ t, p (t + 1) = p t * a t) (hp0 : p 0 = 1)
    (ha0 : ∀ t, 0 ≤ a t) (ha : ∀ t, a t ≤ 1 - 2 * ε / 9) (hε : ε ≤ 1 / 2) (t : ℕ) :
    p t ≤ (1 - 2 * ε / 9) ^ t := by
  have hr : 0 ≤ 1 - 2 * ε / 9 := by linarith
  induction t with
  | zero => simp [hp0]
  | succ t ih =>
    rw [hp, pow_succ']
    have h1 : p t * a t ≤ (1 - 2 * ε / 9) ^ t * a t := mul_le_mul_of_nonneg_right ih (ha0 t)
    have h2 : (1 - 2 * ε / 9) ^ t * a t ≤ (1 - 2 * ε / 9) ^ t * (1 - 2 * ε / 9) :=
      mul_le_mul_of_nonneg_left (ha t) (pow_nonneg hr t)
    nlinarith [h1, h2]

/-- The hypothesis values are acceptance probabilities: `θ_t ∈ [0, 1]`. -/
lemma PostselectedRun.theta_mem_Icc (R : PostselectedRun μ D q T ε) (hq : 0 < q) (t : ℕ) :
    R.θ t ∈ Set.Icc 0 1 := by
  have h0 : 0 ≤ ∫ ω, R.count t ω ∂μ := integral_nonneg fun ω => (R.count_bound t ω).1
  have h1 : ∫ ω, R.count t ω ∂μ ≤ ∫ ω, (q : ℝ) ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun ω => (R.count_bound t ω).1)
      (integrable_const _) (ae_of_all _ fun ω => (R.count_bound t ω).2)
  have hqint : ∫ ω, (q : ℝ) ∂μ = q := by simp
  rw [R.count_mean t] at h0 h1
  rw [hqint] at h1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [Set.mem_Icc]
  constructor <;> nlinarith

/-- Markov decay of each postselection step on the hypothesis state (p. 17). -/
theorem PostselectedRun.acceptHyp_le (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hq : 0 < q) (t : ℕ) : acceptHyp μ q ε R.sgn R.θ R.count t ≤ 1 - 2 * ε / 9 := by
  obtain ⟨hθ₀, hθ₁⟩ := R.theta_mem_Icc hq t
  simp only [acceptHyp]
  by_cases hs : R.sgn t = true
  · rw [ite_eq_left hs]
    exact markov_drop μ (R.count_meas t) hq hθ₀ hθ₁ hε₀ hε₁
      (fun ω => by exact_mod_cast R.count_bound t ω) (R.count_mean t)
  · rw [ite_eq_right hs]
    exact markov_drop_minus μ (R.count_meas t) hq hθ₀ hθ₁ hε₀ hε₁
      (fun ω => by exact_mod_cast R.count_bound t ω) (R.count_mean t)

/-- Survival probabilities are nonnegative. -/
lemma PostselectedRun.surv_nonneg (R : PostselectedRun μ D q T ε) (t : ℕ) : 0 ≤ R.surv t := by
  induction t with
  | zero => simp [R.surv_zero]
  | succ t ih =>
    rw [R.surv_chain t]
    simp only [acceptHyp]
    split <;> exact mul_nonneg ih MeasureTheory.measureReal_nonneg

/-- Geometric decay of the survival probability in a run (p. 17). -/
theorem PostselectedRun.surv_decay (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hq : 0 < q) (t : ℕ) : R.surv t ≤ (1 - 2 * ε / 9) ^ t :=
  survival_decay R.surv_chain R.surv_zero
    (fun t => by simp only [acceptHyp]; split <;> exact MeasureTheory.measureReal_nonneg)
    (fun t => R.acceptHyp_le hε₀ hε₁ hq t) hε₁ t

/-- Separation of the true mean at a successful search step (p. 17): the found index satisfies
`θ_t + ε/2 < Tr(E_{j_t} ρ)` in the `+` case and `Tr(E_{j_t} ρ) < θ_t − ε/2` in the `−` case. -/
lemma PostselectedRun.mean_separated (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε)
    (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hsearch : ∀ t, t < T → 2 / 3 ≤ acceptSearch μ q ε R.sgn R.θ R.draw t) {t : ℕ} (ht : t < T) :
    if R.sgn t then R.θ t + ε / 2 < R.pmean t else R.pmean t < R.θ t - ε / 2 := by
  have hacc := hsearch t ht
  simp only [acceptSearch] at hacc
  by_cases hs : R.sgn t = true
  · rw [ite_eq_left hs] at hacc ⊢
    exact mean_separated_plus μ hε₀ hq3 (R.draw t) (R.draw_indep t) (R.draw_bound t) (R.draw_mean t)
      (R.draw_meas t) hacc
  · rw [ite_eq_right hs] at hacc ⊢
    exact mean_separated_minus μ hε₀ hq3 (R.draw t) (R.draw_indep t) (R.draw_bound t)
      (R.draw_mean t) (R.draw_meas t) hacc

/-- Rejection bound on the true copies (p. 17): at every successful step before `T`, `F_t` rejects
the true copies with probability at most `exp(−ε²q/8)`. -/
theorem PostselectedRun.reject_le (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε)
    (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hsearch : ∀ t, t < T → 2 / 3 ≤ acceptSearch μ q ε R.sgn R.θ R.draw t) {t : ℕ} (ht : t < T) :
    1 - acceptTrue μ q ε R.sgn R.θ R.draw t ≤ Real.exp (- (ε ^ 2 * q / 8)) := by
  have hsep := R.mean_separated hε₀ hq3 hsearch ht
  simp only [acceptTrue]
  by_cases hs : R.sgn t = true
  · rw [ite_eq_left hs] at hsep ⊢
    exact rejectTrue_plus_le μ hε₀ (R.draw t) (R.draw_indep t) (R.draw_bound t) (R.draw_mean t)
      (R.draw_meas t) hsep
  · rw [ite_eq_right hs] at hsep ⊢
    exact rejectTrue_minus_le μ hε₀ (R.draw t) (R.draw_indep t) (R.draw_bound t) (R.draw_mean t)
      (R.draw_meas t) hsep

/-- The Hoeffding exponent is at most `B` when `ε² q ≥ −8 log B`. -/
lemma exp_tail_le_of_neg_log_le {ε : ℝ} {q : ℕ} {B : ℝ} (hB : 0 < B)
    (h : -Real.log B ≤ ε ^ 2 * q / 8) : Real.exp (- (ε ^ 2 * q / 8)) ≤ B := by
  have h1 : Real.exp (- (ε ^ 2 * q / 8)) ≤ Real.exp (Real.log B) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_le]
    exact h
  rwa [Real.exp_log hB] at h1

/-- Lower bound on the survival probability using the printed Lemma 12 Quantum Union Bound
`1 − 2 T √B` (pp. 17–18): inside the paper's window `20 T ε⁴ ≤ log² D`, taking per-step rejection
`B = ε⁸ / log⁴ D` (i.e. `ε² q ≥ 16 log(log² D / ε⁴)`, matching Aaronson's p. 12 remark that
`M√ε` also suffices with a doubled constant in `q`) gives `p_T ≥ 0.9 / D^q`. -/
theorem PostselectedRun.surv_lower (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε) (hD : 1 < D)
    (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hqD : 16 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * q)
    (hT : 20 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2)
    (hsearch : ∀ t, t < T → 2 / 3 ≤ acceptSearch μ q ε R.sgn R.θ R.draw t) :
    0.9 / (D : ℝ) ^ q ≤ R.surv T := by
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have hlogD2 : 0 < Real.log (D : ℝ) ^ 2 := sq_pos_of_pos hlogD
  have hB : 0 < (ε ^ 4 / Real.log (D : ℝ) ^ 2) ^ 2 := by positivity
  have hid : -Real.log ((ε ^ 4 / Real.log (D : ℝ) ^ 2) ^ 2) =
      2 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) := by
    rw [Real.log_pow, Real.log_div (pow_ne_zero 4 hε₀.ne') (pow_ne_zero 2 hlogD.ne'),
      Real.log_div (pow_ne_zero 2 hlogD.ne') (pow_ne_zero 4 hε₀.ne')]
    push_cast
    ring
  have hexp : Real.exp (- (ε ^ 2 * q / 8)) ≤ (ε ^ 4 / Real.log (D : ℝ) ^ 2) ^ 2 := by
    refine exp_tail_le_of_neg_log_le hB ?_
    rw [hid]
    linarith [hqD]
  have hrej : ∀ t, t < T →
      1 - acceptTrue μ q ε R.sgn R.θ R.draw t ≤ (ε ^ 4 / Real.log (D : ℝ) ^ 2) ^ 2 :=
    fun t ht => (R.reject_le hε₀ hq3 hsearch ht).trans hexp
  have hsqrt : Real.sqrt ((ε ^ 4 / Real.log (D : ℝ) ^ 2) ^ 2) = ε ^ 4 / Real.log (D : ℝ) ^ 2 :=
    Real.sqrt_sq (by positivity)
  have hqub := R.qub _ hrej
  rw [hsqrt] at hqub
  have hfrac : 2 * (T : ℝ) * (ε ^ 4 / Real.log (D : ℝ) ^ 2) ≤ 1 / 10 := by
    have hmul : 2 * (T : ℝ) * (ε ^ 4 / Real.log (D : ℝ) ^ 2) =
        2 * (T : ℝ) * ε ^ 4 / Real.log (D : ℝ) ^ 2 := by ring
    rw [hmul, div_le_iff₀ hlogD2]
    linarith [hT]
  have hjoint : (0.9 : ℝ) ≤ R.jointAcceptTrue := by norm_num; linarith
  have hDq : 0 ≤ 1 / (D : ℝ) ^ q := by positivity
  calc (0.9 : ℝ) / (D : ℝ) ^ q = (1 / (D : ℝ) ^ q) * 0.9 := by ring
    _ ≤ (1 / (D : ℝ) ^ q) * R.jointAcceptTrue := mul_le_mul_of_nonneg_left hjoint hDq
    _ ≤ R.surv T := R.mixed

/-- Survival lower bound under Wilde's stronger Quantum Union Bound `1 − 2 √(T B)` (announced on
p. 12 and displayed on p. 18): the printed per-step bound `B = ε⁴ / log² D`
(`ε² q ≥ 8 log(log² D / ε⁴)`) suffices directly inside the window `400 T ε⁴ ≤ log² D`. -/
theorem PostselectedRun.surv_lower_of_strong_qub (R : PostselectedRun μ D q T ε)
    (hε₀ : 0 < ε) (hD : 1 < D) (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hqD : 8 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * q)
    (hT : 400 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2)
    (hsearch : ∀ t, t < T → 2 / 3 ≤ acceptSearch μ q ε R.sgn R.θ R.draw t)
    (hstrong : ∀ B, (∀ t, t < T → 1 - acceptTrue μ q ε R.sgn R.θ R.draw t ≤ B) →
      1 - 2 * Real.sqrt ((T : ℝ) * B) ≤ R.jointAcceptTrue) :
    0.9 / (D : ℝ) ^ q ≤ R.surv T := by
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have hB : 0 < ε ^ 4 / Real.log (D : ℝ) ^ 2 := by positivity
  have hid : -Real.log (ε ^ 4 / Real.log (D : ℝ) ^ 2) =
      Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) := by
    rw [Real.log_div (pow_ne_zero 4 hε₀.ne') (pow_ne_zero 2 hlogD.ne'),
      Real.log_div (pow_ne_zero 2 hlogD.ne') (pow_ne_zero 4 hε₀.ne'), neg_sub]
  have hexp : Real.exp (- (ε ^ 2 * q / 8)) ≤ ε ^ 4 / Real.log (D : ℝ) ^ 2 := by
    refine exp_tail_le_of_neg_log_le hB ?_
    rw [hid]
    linarith [hqD]
  have hrej : ∀ t, t < T →
      1 - acceptTrue μ q ε R.sgn R.θ R.draw t ≤ ε ^ 4 / Real.log (D : ℝ) ^ 2 :=
    fun t ht => (R.reject_le hε₀ hq3 hsearch ht).trans hexp
  have hqub := hstrong _ hrej
  have hprod_le : (T : ℝ) * (ε ^ 4 / Real.log (D : ℝ) ^ 2) ≤ (1 / 20 : ℝ) ^ 2 := by
    have h1 : (T : ℝ) * (ε ^ 4 / Real.log (D : ℝ) ^ 2) =
        ((T : ℝ) * ε ^ 4) / Real.log (D : ℝ) ^ 2 := by ring
    rw [h1, div_le_iff₀ (sq_pos_of_pos hlogD)]
    linarith [hT]
  have hsqrt : Real.sqrt ((T : ℝ) * (ε ^ 4 / Real.log (D : ℝ) ^ 2)) ≤ 1 / 20 := by
    calc Real.sqrt ((T : ℝ) * (ε ^ 4 / Real.log (D : ℝ) ^ 2))
        ≤ Real.sqrt ((1 / 20 : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = 1 / 20 := Real.sqrt_sq (by norm_num)
  have hjoint : (0.9 : ℝ) ≤ R.jointAcceptTrue := by norm_num; linarith
  have hDq : 0 ≤ 1 / (D : ℝ) ^ q := by positivity
  calc (0.9 : ℝ) / (D : ℝ) ^ q = (1 / (D : ℝ) ^ q) * 0.9 := by ring
    _ ≤ (1 / (D : ℝ) ^ q) * R.jointAcceptTrue := mul_le_mul_of_nonneg_left hjoint hDq
    _ ≤ R.surv T := R.mixed

/-- Erratum e003 (Lemma 12 p. 13 vs. §5 p. 18): Lemma 12 literally prints the Quantum Union Bound
as `1 − 2 M √ε` (while p. 12 announces Wilde's stronger `√(Mε)` bound and p. 18 displays
`O(√(T ε⁴ / log² D))`). Applying the printed `1 − 2 T √B` directly to p. 18's `B = ε⁴ / log² D`
requires `2 T ε² / log D ≤ 1/10` (`20 T ε² ≤ log D`), which is inconsistent with the Hoeffding
requirement `8 log 3 ≤ ε² q` and the halting iteration bound `q log D + log(10/9) < 2 ε T / 9`
for every `ε ∈ (0, 1/2]` and `D > 1`. -/
theorem erratum_e003_printed_qub_window_conflict {D q T : ℕ} {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hD : 1 < D)
    (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hTgt : (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) < 2 * ε * T / 9)
    (hwin : 20 * (T : ℝ) * ε ^ 2 ≤ Real.log (D : ℝ)) : False := by
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have hlog109 : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at hlog
  have hqlog : 8 * Real.log (D : ℝ) < ε ^ 2 * (q : ℝ) * Real.log (D : ℝ) := by
    have h1 : (8 : ℝ) < ε ^ 2 * (q : ℝ) := by linarith
    exact mul_lt_mul_of_pos_right h1 hlogD
  have hstep1 : (q : ℝ) * Real.log (D : ℝ) < 2 * ε * T / 9 := by linarith
  have hstep2 : ε ^ 2 * ((q : ℝ) * Real.log (D : ℝ)) < ε ^ 2 * (2 * ε * T / 9) :=
    mul_lt_mul_of_pos_left hstep1 (sq_pos_of_pos hε₀)
  have hstep3 : 8 * Real.log (D : ℝ) < 2 * ε * ((T : ℝ) * ε ^ 2) / 9 := by
    have hid1 : ε ^ 2 * ((q : ℝ) * Real.log (D : ℝ)) = ε ^ 2 * (q : ℝ) * Real.log (D : ℝ) := by ring
    have hid2 : ε ^ 2 * (2 * ε * T / 9) = 2 * ε * ((T : ℝ) * ε ^ 2) / 9 := by ring
    linarith
  have hstep4 : 2 * ε * ((T : ℝ) * ε ^ 2) / 9 ≤ 2 * (1 / 2) * (Real.log (D : ℝ) / 20) / 9 := by
    have hTe : (T : ℝ) * ε ^ 2 ≤ Real.log (D : ℝ) / 20 := by linarith
    have hTe0 : 0 ≤ (T : ℝ) * ε ^ 2 := by positivity
    have hprod : ε * ((T : ℝ) * ε ^ 2) ≤ (1 / 2) * (Real.log (D : ℝ) / 20) :=
      mul_le_mul hε₁ hTe hTe0 (by norm_num)
    linarith
  linarith

/-! ### Part 4: Iteration bound and non-vacuous window satisfaction -/

/-- `(1 − x)^t ≤ exp(−x t)` for `x ∈ [0, 1]`. -/
lemma one_sub_pow_le_exp_neg {x : ℝ} {t : ℕ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (1 - x) ^ t ≤ Real.exp (-x * t) := by
  rcases eq_or_lt_of_le hx₁ with hx1 | hxlt
  · subst hx1
    cases t with
    | zero => simp
    | succ t => simp [pow_succ, Real.exp_nonneg]
  have h1 : 0 < 1 - x := by linarith
  have hlog : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  calc (1 - x) ^ t = Real.exp (t * Real.log (1 - x)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos h1 t)]
    _ ≤ Real.exp (t * -x) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hlog (by exact_mod_cast Nat.zero_le t))
    _ = Real.exp (-x * t) := by congr 1; ring

/-- Iteration bound (p. 18): if every search before `T` succeeded and `T` lies in the window
`20 T ε⁴ ≤ log² D`, then `(1 − 2ε/9)^T ≥ 0.9 / D^q`, forcing
`2εT/9 ≤ q log D + log(10/9)`. -/
theorem PostselectedRun.halts_by (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hq : 0 < q) (hD : 1 < D) (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hqD : 16 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * q)
    (hT : 20 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2)
    (hsearch : ∀ t, t < T → 2 / 3 ≤ acceptSearch μ q ε R.sgn R.θ R.draw t) :
    2 * ε * T / 9 ≤ (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) := by
  have hlo := R.surv_lower hε₀ hD hq3 hqD hT hsearch
  have hhi := R.surv_decay hε₀ hε₁ hq T
  have hexp := one_sub_pow_le_exp_neg (x := 2 * ε / 9) (by positivity) (by linarith) (t := T)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hD.le)
  have hDq : 0 < (D : ℝ) ^ q := pow_pos hDpos q
  have hkey : (0.9 : ℝ) / (D : ℝ) ^ q ≤ Real.exp (-(2 * ε / 9) * T) := by
    linarith
  have hlog := (Real.log_le_iff_le_exp (div_pos (by norm_num) hDq)).mpr hkey
  have hlogsplit : Real.log ((0.9 : ℝ) / (D : ℝ) ^ q) =
      Real.log (0.9 : ℝ) - (q : ℝ) * Real.log (D : ℝ) := by
    rw [Real.log_div (by norm_num) (pow_ne_zero _ hDpos.ne'), Real.log_pow]
  rw [hlogsplit] at hlog
  have hl09 : Real.log (0.9 : ℝ) = -Real.log (10 / 9) := by
    have h09 : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [h09, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [hl09] at hlog
  linarith

/-- Termination (p. 18): once `2εT/9 > q log D + log(10/9)`, a run cannot both have all searches
succeed before `T` and stay inside the window `20 T ε⁴ ≤ log² D`. -/
theorem PostselectedRun.termination (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hq : 0 < q) (hD : 1 < D) (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hqD : 16 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * q)
    (hfail : (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) < 2 * ε * T / 9) :
    (∃ t, t < T ∧ ¬ 2 / 3 ≤ acceptSearch μ q ε R.sgn R.θ R.draw t) ∨
      Real.log (D : ℝ) ^ 2 < 20 * (T : ℝ) * ε ^ 4 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hsearch : ∀ t, t < T → 2 / 3 ≤ acceptSearch μ q ε R.sgn R.θ R.draw t := by
    intro t ht
    by_contra hne
    exact h1 ⟨t, ht, hne⟩
  have := R.halts_by hε₀ hε₁ hq hD hq3 hqD (by linarith) hsearch
  linarith

/-- With the explicit iteration budget inside the window `20 T ε⁴ ≤ log² D`, a run must halt:
some search before `T` finds no index whose amplified test accepts with probability `2/3` (p. 18). -/
theorem PostselectedRun.halts (R : PostselectedRun μ D q T ε) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hq : 0 < q) (hD : 1 < D) (hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q)
    (hqD : 16 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * q)
    (hT : 20 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2)
    (hTgt : (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) < 2 * ε * T / 9) :
    ∃ t, t < T ∧ acceptSearch μ q ε R.sgn R.θ R.draw t < 2 / 3 := by
  have h := R.termination hε₀ hε₁ hq hD hq3 hqD hTgt
  rcases h with ⟨t, ht, hne⟩ | hwin
  · exact ⟨t, ht, not_le.mp hne⟩
  · exact absurd hwin (not_lt.mpr hT)

/-- The explicit iteration budget `T = ⌈(9/(2ε))(q log D + log(10/9))⌉ + 1` (p. 18). -/
noncomputable def iterBudget (D q : ℕ) (ε : ℝ) : ℕ :=
  ⌈(9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9))⌉₊ + 1

/-- The explicit iteration budget satisfies the halting inequality `hTgt`. -/
lemma iterations_gt (D q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) <
      2 * ε * (iterBudget D q ε : ℝ) / 9 := by
  unfold iterBudget
  have hpos : 0 < 2 * ε / 9 := by positivity
  have hceil : (9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9)) ≤
      (⌈(9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9))⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : (2 * ε / 9) * ((9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9))) =
      (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) := by field_simp
  have hmul := mul_le_mul_of_nonneg_left hceil hpos.le
  rw [h1] at hmul
  push_cast
  nlinarith [hmul]

/-- Upper bound on the explicit iteration budget. -/
lemma iterations_cast (D q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (iterBudget D q ε : ℝ) ≤
      (9 / (2 * ε)) * ((q : ℝ) * Real.log D + Real.log (10 / 9)) + 2 := by
  unfold iterBudget
  have hlogD : 0 ≤ Real.log (D : ℝ) := by
    by_cases hD0 : D = 0
    · simp [hD0]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD0)
  have hlog109 : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
  have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (9 / (2 * ε)) * ((q : ℝ) * Real.log D +
    Real.log (10 / 9)) by positivity)
  push_cast
  linarith

/-- The paper's amplification parameter `q = ⌈C (2 log log D + log(1/ε)) / ε²⌉` (p. 16), with the
constant `C` kept explicit. -/
noncomputable def ampQ (D : ℕ) (C ε : ℝ) : ℕ :=
  ⌈C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) / ε ^ 2⌉₊

lemma ampQ_le {D : ℕ} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hX0 : 0 ≤ 2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) :
    (ampQ D C ε : ℝ) ≤ (C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hX : 0 ≤ C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) / ε ^ 2 :=
    div_nonneg (mul_nonneg hC hX0) hε2.le
  have hceil := Nat.ceil_lt_add_one hX
  have hle : C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) / ε ^ 2 + 1 ≤
      (C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) / ε ^ 2 := by
    rw [le_div_iff₀ hε2]
    have hid : (C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) / ε ^ 2 + 1) * ε ^ 2 =
        C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + ε ^ 2 := by field_simp
    have hε2le : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact hceil.le.trans hle

/-- Lower bound on `ε² · ampQ D C ε`. -/
lemma ampQ_ge {D : ℕ} {C ε : ℝ} (hε : 0 < ε) :
    C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) ≤ ε ^ 2 * (ampQ D C ε : ℝ) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hceil : C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) / ε ^ 2 ≤
      (ampQ D C ε : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_left hceil hε2.le
  have hid : ε ^ 2 * (C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) / ε ^ 2) =
      C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) := by field_simp
  linarith

/-- Non-vacuity and simultaneous parameter satisfaction (pp. 16–18): with `q = ampQ D 64 ε` and
`T = iterBudget D q ε`, whenever `D ≥ e`, `ε ∈ (0, 1/2]`, and
`12000 · ε · (2 log log D + log(1/ε) + 1) ≤ log D`, all five conditions required by Theorem 2 hold
simultaneously: (i) `1 ≤ q`, (ii) `8 log 6 ≤ ε² q`, (iii) `16 log(log² D / ε⁴) ≤ ε² q`,
(iv) `q log D + log(10/9) < 2 ε T / 9`, and (v) the window `20 T ε⁴ ≤ log² D` (which in turn
implies `T · (δ ε⁴ / log² D) ≤ δ` for every `δ ≥ 0`). -/
theorem window_satisfied_for_budget {D : ℕ} {ε : ℝ}
    (hD : Real.exp 1 ≤ (D : ℝ)) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hregime : 12000 * ε * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε) + 1) ≤
      Real.log (D : ℝ)) :
    let q := ampQ D 64 ε
    let T := iterBudget D q ε
    1 ≤ q ∧
    8 * Real.log 6 ≤ ε ^ 2 * (q : ℝ) ∧
    16 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * (q : ℝ) ∧
    (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) < 2 * ε * (T : ℝ) / 9 ∧
    20 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2 := by
  intro q T
  have hlogD1 : 1 ≤ Real.log (D : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hD
    rwa [Real.log_exp] at h
  have hlogD : 0 < Real.log (D : ℝ) := by linarith
  have hloglogD : 0 ≤ Real.log (Real.log (D : ℝ)) := Real.log_nonneg hlogD1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1 : ℝ) / 2) (by norm_num)
    rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    norm_num at h ⊢
    linarith
  have hlog1ε : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε₀]; linarith)
  have hlog6 : Real.log 6 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (x := (6 : ℝ)) (by norm_num)
    have h2 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h3 := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)
    have h4 := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hge := ampQ_ge (D := D) (C := 64) hε₀
  have hq6 : 8 * Real.log 6 ≤ ε ^ 2 * (q : ℝ) := by
    have h64 : 32 ≤ 64 * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) := by linarith
    linarith
  have hq1 : 1 ≤ q := by
    by_contra hcon
    have hq0 : q = 0 := by omega
    have : 8 * Real.log 6 ≤ 0 := by simpa [hq0] using hq6
    have : 0 < Real.log 6 := Real.log_pos (by norm_num)
    linarith
  have hqD : 16 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * (q : ℝ) := by
    have hlogsplit : Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) =
        2 * Real.log (Real.log (D : ℝ)) + 4 * Real.log (1 / ε) := by
      rw [Real.log_div (pow_ne_zero 2 hlogD.ne') (pow_ne_zero 4 hε₀.ne'),
        Real.log_pow, Real.log_pow,
        Real.log_div (by norm_num) hε₀.ne', Real.log_one]
      push_cast
      ring
    rw [hlogsplit]
    linarith
  have hTgt := iterations_gt D q ε hε₀
  have hTle := iterations_cast D q ε hε₀
  have hqle := ampQ_le (D := D) (C := 64) (by norm_num) hε₀ (by linarith) (by linarith)
  have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set S := 2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε) + 1 with hSdef
  have hS_pos : 0 ≤ S := by linarith
  have hqS : (q : ℝ) ≤ 64 * S / ε ^ 2 := by
    refine hqle.trans ?_
    have hnum : 64 * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1 ≤ 64 * S := by
      linarith
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hwin : 20 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2 := by
    have hTtight : (T : ℝ) ≤ (11 / (2 * ε)) * (q : ℝ) * Real.log (D : ℝ) := by
      have h109 : Real.log (10 / 9) ≤ (1 / 6) * ((q : ℝ) * Real.log (D : ℝ)) := by
        have h109' : Real.log (10 / 9) ≤ 1 / 9 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hqD1 : (1 : ℝ) ≤ (q : ℝ) * Real.log (D : ℝ) := by
          simpa using mul_le_mul hq_real hlogD1 (by norm_num) (by positivity)
        linarith
      have h2le : (2 : ℝ) ≤ (1 / (4 * ε)) * (q : ℝ) * Real.log (D : ℝ) := by
        have hq16 : (16 : ℝ) ≤ (q : ℝ) * Real.log (D : ℝ) := by
          have hq64 : (128 : ℝ) ≤ (q : ℝ) := by
            have h32 : (32 : ℝ) ≤ ε ^ 2 * (q : ℝ) := by linarith
            have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
            have hmul := mul_le_mul_of_nonneg_right hε2 (Nat.cast_nonneg q)
            linarith
          have : (128 : ℝ) * 1 ≤ (q : ℝ) * Real.log (D : ℝ) :=
            mul_le_mul hq64 hlogD1 (by norm_num) (by positivity)
          linarith
        have hmul : (4 * ε) * 2 ≤ (4 * ε) * ((1 / (4 * ε)) * (q : ℝ) * Real.log (D : ℝ)) := by
          have hid : (4 * ε) * ((1 / (4 * ε)) * (q : ℝ) * Real.log (D : ℝ)) =
              (q : ℝ) * Real.log (D : ℝ) := by field_simp
          linarith
        nlinarith
      have hco : 0 ≤ 9 / (2 * ε) := by positivity
      have hstep : (9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9)) ≤
          (9 / (2 * ε)) * ((7 / 6) * ((q : ℝ) * Real.log (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hco
      have hid : (9 / (2 * ε)) * ((7 / 6) * ((q : ℝ) * Real.log (D : ℝ))) +
          (1 / (4 * ε)) * (q : ℝ) * Real.log (D : ℝ) =
          (11 / (2 * ε)) * (q : ℝ) * Real.log (D : ℝ) := by field_simp; ring
      linarith
    have hTtight2 : (T : ℝ) * ε ^ 4 ≤ 352 * ε * S * Real.log (D : ℝ) := by
      have h3 : (T : ℝ) ≤ (11 / (2 * ε)) * (64 * S / ε ^ 2) * Real.log (D : ℝ) :=
        hTtight.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqS (by positivity)) hlogD.le)
      have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ε ^ 4)
      have hid : (11 / (2 * ε)) * (64 * S / ε ^ 2) * Real.log (D : ℝ) * ε ^ 4 =
          352 * ε * S * Real.log (D : ℝ) := by field_simp; ring
      linarith
    have hmul2 : 20 * (T : ℝ) * ε ^ 4 ≤ 7040 * ε * S * Real.log (D : ℝ) := by linarith
    have h7040 : 7040 * ε * S ≤ 12000 * ε * S := by nlinarith [mul_nonneg hε₀.le hS_pos]
    have hmul3 : 7040 * ε * S * Real.log (D : ℝ) ≤ Real.log (D : ℝ) * Real.log (D : ℝ) :=
      mul_le_mul_of_nonneg_right (h7040.trans hregime) hlogD.le
    rw [sq]
    linarith
  exact ⟨hq1, hq6, hqD, hTgt, hwin⟩

/-- Constructive existence of a non-vacuous accuracy `ε ∈ (0, 1/2]` satisfying the window regime
for every dimension `D ≥ e`, proving that the hypotheses of `window_satisfied_for_budget` and
`PostselectedRun.halts` are always inhabited. -/
theorem exists_eps_window_satisfied {D : ℕ} (hD : Real.exp 1 ≤ (D : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      12000 * ε * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε) + 1) ≤ Real.log (D : ℝ) := by
  have hlogD1 : 1 ≤ Real.log (D : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hD
    rwa [Real.log_exp] at h
  have hloglogD : 0 ≤ Real.log (Real.log (D : ℝ)) := Real.log_nonneg hlogD1
  set A : ℝ := 2 * Real.log (Real.log (D : ℝ)) + 3 with hAdef
  have hA : 3 ≤ A := by linarith
  set r : ℝ := min (1 / 2) (Real.log (D : ℝ) / (12000 * A)) with hrdef
  have hrpos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_bound : r ≤ Real.log (D : ℝ) / (12000 * A) := min_le_right _ _
  refine ⟨r ^ 2, by positivity, by nlinarith, ?_⟩
  have hinv_pos : 0 < 1 / r := by positivity
  have hlog_r : Real.log (1 / r) ≤ 1 / r := by
    have h := Real.log_le_sub_one_of_pos hinv_pos
    linarith
  have hlog_eps : Real.log (1 / r ^ 2) ≤ 2 / r := by
    have hid : 1 / r ^ 2 = (1 / r) ^ 2 := by ring
    rw [hid, Real.log_pow]
    push_cast
    calc 2 * Real.log (1 / r) ≤ 2 * (1 / r) := by linarith
      _ = 2 / r := by ring
  have heps_log : r ^ 2 * Real.log (1 / r ^ 2) ≤ 2 * r := by
    have h1 := mul_le_mul_of_nonneg_left hlog_eps (sq_nonneg r)
    have hid : r ^ 2 * (2 / r) = 2 * r := by field_simp
    linarith
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  have hterm : r ^ 2 * (2 * Real.log (Real.log (D : ℝ)) + 1) ≤
      r * (2 * Real.log (Real.log (D : ℝ)) + 1) :=
    mul_le_mul_of_nonneg_right hr2_le (by linarith)
  have hcomb : r ^ 2 * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / r ^ 2) + 1) ≤ r * A := by
    have hsum : r ^ 2 * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / r ^ 2) + 1) =
        r ^ 2 * (2 * Real.log (Real.log (D : ℝ)) + 1) + r ^ 2 * Real.log (1 / r ^ 2) := by ring
    have hAeq : r * A = r * (2 * Real.log (Real.log (D : ℝ)) + 1) + 2 * r := by rw [hAdef]; ring
    linarith
  have hmul : 12000 * (r * A) ≤ Real.log (D : ℝ) := by
    have hApos : 0 < 12000 * A := by positivity
    have h1 := (le_div_iff₀ hApos).mp hr_bound
    linarith
  linarith

/-! ### Part 5: Search confidence, Theorem 2 assembly, and copy ledgers -/

/-- Union bound over the `T` searches (p. 18): if each search `t < T` succeeds on an event `S t` of
probability at least `1 − β`, then all of them succeed with probability at least `1 − Tβ`. -/
theorem union_bound_inter {T : ℕ} (S : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t)) (β : ℝ)
    (hβ : ∀ t, t < T → μ.real (S t)ᶜ ≤ β) :
    1 - (T : ℝ) * β ≤ μ.real {ω | ∀ t, t < T → ω ∈ S t} := by
  have hA : MeasurableSet (⋂ i : Fin T, S i) :=
    MeasurableSet.iInter fun i => hS i
  have hcompl : (⋂ i : Fin T, S i)ᶜ = ⋃ i : Fin T, (S i)ᶜ := Set.compl_iInter _
  have hAeq : {ω | ∀ t, t < T → ω ∈ S t} = ⋂ i : Fin T, S i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i; exact h i i.isLt
    · intro h t ht; exact h ⟨t, ht⟩
  have h1 : μ.real (⋃ i : Fin T, (S i)ᶜ) = 1 - μ.real (⋂ i : Fin T, S i) := by
    rw [← hcompl, probReal_compl_eq_one_sub (μ := μ) hA]
  have hle := measureReal_iUnion_fintype_le (μ := μ) (fun i : Fin T => (S i)ᶜ)
  have hsum : ∑ i : Fin T, μ.real ((S i)ᶜ) ≤ (T : ℝ) * β := by
    calc ∑ i : Fin T, μ.real ((S i)ᶜ) ≤ ∑ _i : Fin T, β :=
          Finset.sum_le_sum fun i _ => hβ i i.isLt
      _ = (T : ℝ) * β := by simp
  rw [hAeq]
  linarith

/-- Inside the window `20 T ε⁴ ≤ log² D`, setting `β = δ ε⁴ / log² D` gives `T β ≤ δ`
(in fact `T β ≤ δ / 20`), hence `1 − δ ≤ 1 − T β` (p. 18). -/
theorem union_bound_budget_le_delta {D T : ℕ} {ε δ : ℝ} (hD : 1 < D) (hδ : 0 ≤ δ)
    (hT : 20 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2) :
    (T : ℝ) * (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) ≤ δ := by
  have hlogD2 : 0 < Real.log (D : ℝ) ^ 2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast hD))
  have hid : (T : ℝ) * (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) =
      δ * ((T : ℝ) * ε ^ 4 / Real.log (D : ℝ) ^ 2) := by ring
  rw [hid]
  have hfrac : (T : ℝ) * ε ^ 4 / Real.log (D : ℝ) ^ 2 ≤ 1 / 20 := by
    rw [div_le_iff₀ hlogD2]
    linarith
  have : δ * ((T : ℝ) * ε ^ 4 / Real.log (D : ℝ) ^ 2) ≤ δ * (1 / 20) :=
    mul_le_mul_of_nonneg_left hfrac hδ
  linarith

/-- Correctness at a halting step (p. 18): if for some measurement no amplified test accepts the
true copies with probability `5/6`, then the hypothesis value is `ε`-close to the true value. -/
theorem halt_correct {q : ℕ} {p θ ε : ℝ} (hε : 0 < ε) (hq : 8 * Real.log 6 ≤ ε ^ 2 * q)
    (draw : Fin q → Ω → ℝ) (hdraw : iIndepFun draw μ) (hbound : ∀ j ω, draw j ω ∈ Set.Icc 0 1)
    (hmean : ∀ j, ∫ ω, draw j ω ∂μ = p) (hm : ∀ j, Measurable (draw j))
    (hplus : acceptAbove μ q θ (3 * ε / 4) draw < 5 / 6)
    (hminus : acceptBelow μ q θ (3 * ε / 4) draw < 5 / 6) :
    |p - θ| < ε := by
  rw [abs_lt]
  constructor
  · by_contra hcon
    have hlt : p ≤ θ - ε := by linarith [not_lt.mp hcon]
    exact (lt_irrefl _) (hminus.trans_le (acceptBelow_ge μ hε hq draw hdraw hbound hmean hm hlt))
  · by_contra hcon
    have hlt : θ + ε ≤ p := by linarith [not_lt.mp hcon]
    exact (lt_irrefl _) (hplus.trans_le (acceptAbove_ge μ hε hq draw hdraw hbound hmean hm hlt))

/-- Assembled Theorem 2 (§1.1 pp. 2–3, §5 pp. 16–19): combining the halting theorem, the `T`-step
search union bound, and `halt_correct`. If each step `t < T` has a search-success event `S t` of
failure probability at most `β = δ ε⁴ / log² D`, and whenever a search succeeds yet finds no
measurement accepting at threshold `2/3` every measurement `i ∈ Fin M` has both amplified tests
below `5/6` on the true copies, then:
1. the joint search-success event has probability at least `1 − δ`;
2. the run halts at some iteration `t < T`;
3. at that halting iteration, `|p i − hyp t i| < ε` simultaneously for all `i ∈ Fin M`. -/
theorem theorem2_shadow_tomography {M : ℕ} (R : PostselectedRun μ D q T ε)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hq : 0 < q) (hD : 1 < D)
    (hq6 : 8 * Real.log 6 ≤ ε ^ 2 * q)
    (hqD : 16 * Real.log (Real.log (D : ℝ) ^ 2 / ε ^ 4) ≤ ε ^ 2 * q)
    (hT : 20 * (T : ℝ) * ε ^ 4 ≤ Real.log (D : ℝ) ^ 2)
    (hTgt : (q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9) < 2 * ε * T / 9)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (S : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t))
    (hβ : ∀ t, t < T → μ.real (S t)ᶜ ≤ δ * ε ^ 4 / Real.log (D : ℝ) ^ 2)
    (p : Fin M → ℝ) (hyp : ℕ → Fin M → ℝ)
    (drawM : Fin M → Fin q → Ω → ℝ)
    (hdrawM_indep : ∀ i, iIndepFun (drawM i) μ)
    (hdrawM_bound : ∀ i j ω, drawM i j ω ∈ Set.Icc 0 1)
    (hdrawM_mean : ∀ i j, ∫ ω, drawM i j ω ∂μ = p i)
    (hdrawM_meas : ∀ i j, Measurable (drawM i j))
    (hsearch_sound : ∀ t, t < T → acceptSearch μ q ε R.sgn R.θ R.draw t < 2 / 3 →
      ∀ i : Fin M,
        acceptAbove μ q (hyp t i) (3 * ε / 4) (drawM i) < 5 / 6 ∧
        acceptBelow μ q (hyp t i) (3 * ε / 4) (drawM i) < 5 / 6) :
    1 - δ ≤ μ.real {ω | ∀ t, t < T → ω ∈ S t} ∧
    ∃ t, t < T ∧ ∀ i : Fin M, |p i - hyp t i| < ε := by
  have hlog36 : Real.log 3 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have hq3 : 8 * Real.log 3 ≤ ε ^ 2 * q := by linarith
  have hprob : 1 - δ ≤ μ.real {ω | ∀ t, t < T → ω ∈ S t} := by
    have hu := union_bound_inter S hS (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) hβ
    have hTβ := union_bound_budget_le_delta hD hδ hT
    linarith
  obtain ⟨t, ht, hhalt⟩ := R.halts hε₀ hε₁ hq hD hq3 hqD hT hTgt
  refine ⟨hprob, t, ht, fun i => ?_⟩
  obtain ⟨hplus, hminus⟩ := hsearch_sound t ht hhalt i
  exact halt_correct hε₀ hq6 (drawM i) (hdrawM_indep i) (hdrawM_bound i) (hdrawM_mean i)
    (hdrawM_meas i) hplus hminus

/-- Copies of the amplified state `ρ*` used by one Lemma 15 search at the constant gap `1/6`
and failure probability `β`, on `L = log₂ M` levels. -/
noncomputable def searchCopies (L : ℕ) (β : ℝ) : ℕ :=
  L * ⌈2 * Real.log ((L : ℝ) / β) / (1 / 8) ^ 2⌉₊ *
    ⌈4 * Real.log ((2 : ℝ) ^ L) / ((1 / 6 : ℝ) / L) ^ 2⌉₊

/-- The Lemma 15 copy budget at the constant gap `1/6` (p. 19):
`ℓ ≤ L (128 log(L/β) + 1)(144 L³ log 2 + 1)`. -/
theorem searchCopies_le {L : ℕ} {β : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) (hβL : β ≤ (L : ℝ)) :
    (searchCopies L β : ℝ) ≤
      (L : ℝ) * (128 * Real.log ((L : ℝ) / β) + 1) * (144 * (L : ℝ) ^ 3 * Real.log 2 + 1) := by
  have h := lemma15_copy_budget hL (ε := (1 / 6 : ℝ)) (δ := β) (τ := 0) (by norm_num) hβ hβL
    (by norm_num)
  simp only [sub_zero] at h
  exact h.trans (le_of_eq (by ring))

/-- Copy ledger of Theorem 2 (§5, p. 19): `T q ℓ` copies of `ρ` in total, where `T` is the
iteration budget, `q` the amplification, and `ℓ` the Lemma 15 budget. -/
theorem copy_ledger_explicit {L : ℕ} {β : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) (hβL : β ≤ (L : ℝ))
    (hT : (T : ℝ) ≤ (9 / (2 * ε)) * ((q : ℝ) * Real.log D + Real.log (10 / 9)) + 2) :
    (T : ℝ) * ((q : ℝ) * (searchCopies L β : ℝ)) ≤
      ((9 / (2 * ε)) * ((q : ℝ) * Real.log D + Real.log (10 / 9)) + 2) * (q : ℝ) *
        (L : ℝ) * (128 * Real.log ((L : ℝ) / β) + 1) * (144 * (L : ℝ) ^ 3 * Real.log 2 + 1) := by
  have hℓ := searchCopies_le hL hβ hβL
  have hlogL : 0 ≤ Real.log ((L : ℝ) / β) := Real.log_nonneg (by rwa [one_le_div hβ])
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : (0 : ℝ) ≤ L := by exact_mod_cast Nat.zero_le L
  have hnn : (0 : ℝ) ≤ (q : ℝ) * ((L : ℝ) * (128 * Real.log ((L : ℝ) / β) + 1) *
      (144 * (L : ℝ) ^ 3 * Real.log 2 + 1)) := by
    have h3 : 0 ≤ (L : ℝ) ^ 3 := pow_nonneg hL0 3
    have hprod : 0 ≤ (L : ℝ) ^ 3 * Real.log 2 := mul_nonneg h3 hlog2.le
    nlinarith [hlogL, hprod]
  have hstep1 : (T : ℝ) * ((q : ℝ) * (searchCopies L β : ℝ)) ≤
      (T : ℝ) * ((q : ℝ) * ((L : ℝ) * (128 * Real.log ((L : ℝ) / β) + 1) *
        (144 * (L : ℝ) ^ 3 * Real.log 2 + 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ (by exact_mod_cast Nat.zero_le q))
      (by exact_mod_cast Nat.zero_le T)
  have hstep2 : (T : ℝ) * ((q : ℝ) * ((L : ℝ) * (128 * Real.log ((L : ℝ) / β) + 1) *
        (144 * (L : ℝ) ^ 3 * Real.log 2 + 1))) ≤
      ((9 / (2 * ε)) * ((q : ℝ) * Real.log D + Real.log (10 / 9)) + 2) *
        ((q : ℝ) * ((L : ℝ) * (128 * Real.log ((L : ℝ) / β) + 1) *
          (144 * (L : ℝ) ^ 3 * Real.log 2 + 1))) :=
    mul_le_mul_of_nonneg_right hT hnn
  refine hstep1.trans (hstep2.trans (le_of_eq ?_))
  ring

/-- The `Õ` shape of the §5 copy ledger (p. 19): with `q ≤ (Q' + 1)/ε²` for
`Q' = C (2 log log D + log(1/ε))`, `β = δε⁴/log²D` and `L = log₂M`, the explicit ledger `T q ℓ` is
at most `K · R · (log(1/δ) + 1) · L⁴ · log D / ε⁵` with `K = 2·9·129·(144 log 2 + 1)` and the
explicit polylogarithmic factor
`R = (Q' + 1)² · (log L + 2 log log D + 4 log(1/ε) + 1)`. -/
theorem copy_ledger_eps5 {D q T L : ℕ} {C ε δ : ℝ} (hC : 0 ≤ C) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hD : Real.exp 1 ≤ (D : ℝ)) (hq1 : 1 ≤ q) (hL : 1 ≤ L)
    (hβ : δ * ε ^ 4 / Real.log (D : ℝ) ^ 2 ≤ L)
    (hq : (q : ℝ) ≤ (C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) / ε ^ 2)
    (hT : (T : ℝ) ≤ (9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9)) + 2) :
    (T : ℝ) * ((q : ℝ) * (searchCopies L (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) : ℝ)) ≤
      (2 * 9 * 129 * (144 * Real.log 2 + 1)) *
        ((C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) ^ 2 *
          (Real.log L + 2 * Real.log (Real.log (D : ℝ)) + 4 * Real.log (1 / ε) + 1)) *
        (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 5 := by
  have hℓD1 : 1 ≤ Real.log (D : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hD
    rwa [Real.log_exp] at h
  have hℓD : 0 < Real.log (D : ℝ) := by linarith
  have hℓℓD0 : 0 ≤ Real.log (Real.log (D : ℝ)) := Real.log_nonneg hℓD1
  have hL0 : (0 : ℝ) ≤ L := by exact_mod_cast Nat.zero_le L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hℓε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε₀]; linarith)
  have hℓδ0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog109 : Real.log (10 / 9) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hβpos : 0 < δ * ε ^ 4 / Real.log (D : ℝ) ^ 2 := by positivity
  set S : ℝ := Real.log L + 2 * Real.log (Real.log (D : ℝ)) + 4 * Real.log (1 / ε) + 1
  set Q : ℝ := C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1
  have hS1 : 1 ≤ S := by linarith
  have hQ0 : 0 ≤ Q := by positivity
  have hlogβ : Real.log ((L : ℝ) / (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2)) =
      Real.log L + Real.log (1 / δ) + 2 * Real.log (Real.log (D : ℝ)) + 4 * Real.log (1 / ε) := by
    rw [Real.log_div (by exact_mod_cast (by omega : L ≠ 0)) (ne_of_gt hβpos),
      Real.log_div (mul_ne_zero hδ₀.ne' (pow_ne_zero 4 hε₀.ne')) (pow_ne_zero 2 hℓD.ne'),
      Real.log_mul hδ₀.ne' (pow_ne_zero 4 hε₀.ne'), Real.log_pow, Real.log_pow,
      Real.log_div (by norm_num) hδ₀.ne', Real.log_one,
      Real.log_div (by norm_num) hε₀.ne', Real.log_one]
    push_cast
    ring
  have hA : 128 * Real.log ((L : ℝ) / (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2)) + 1 ≤
      129 * S * (Real.log (1 / δ) + 1) := by
    rw [hlogβ]
    nlinarith [mul_nonneg (show 0 ≤ 129 * S - 128 by linarith) hℓδ0]
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  have hB : 144 * (L : ℝ) ^ 3 * Real.log 2 + 1 ≤ (144 * Real.log 2 + 1) * (L : ℝ) ^ 3 := by
    nlinarith
  have hℓbound : (searchCopies L (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) : ℝ) ≤
      129 * (144 * Real.log 2 + 1) * S * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 := by
    refine (searchCopies_le hL hβpos hβ).trans ?_
    calc (L : ℝ) * (128 * Real.log ((L : ℝ) / (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2)) + 1) *
          (144 * (L : ℝ) ^ 3 * Real.log 2 + 1)
        ≤ (L : ℝ) * (129 * S * (Real.log (1 / δ) + 1)) * ((144 * Real.log 2 + 1) * (L : ℝ) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hL0) hB (by positivity) (by positivity)
      _ = 129 * (144 * Real.log 2 + 1) * S * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 := by ring
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hT' : (T : ℝ) ≤ (18 / ε) * (q : ℝ) * Real.log (D : ℝ) := by
    have hco : 0 ≤ 9 / (2 * ε) := by positivity
    have h1 : 4 * ε ≤ 9 * (q : ℝ) * (Real.log (D : ℝ) + 1) := by
      have hprod : (1 : ℝ) * 2 ≤ (q : ℝ) * (Real.log (D : ℝ) + 1) :=
        mul_le_mul hq1' (by linarith) (by norm_num) hq0
      linarith
    have h2 : (2 : ℝ) ≤ (9 / (2 * ε)) * (q : ℝ) * (Real.log (D : ℝ) + 1) := by
      have h4 : (2 * ε) * ((9 / (2 * ε)) * (q : ℝ) * (Real.log (D : ℝ) + 1)) =
          9 * (q : ℝ) * (Real.log (D : ℝ) + 1) := by field_simp
      nlinarith
    have h3 : (9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9)) ≤
        (9 / (2 * ε)) * ((q : ℝ) * (Real.log (D : ℝ) + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hco
      nlinarith
    have h4 : (T : ℝ) ≤ (9 / ε) * (q : ℝ) * (Real.log (D : ℝ) + 1) := by
      have hid : (9 / (2 * ε)) * ((q : ℝ) * (Real.log (D : ℝ) + 1)) +
          (9 / (2 * ε)) * (q : ℝ) * (Real.log (D : ℝ) + 1) =
          (9 / ε) * (q : ℝ) * (Real.log (D : ℝ) + 1) := by field_simp; ring
      linarith
    calc (T : ℝ) ≤ (9 / ε) * (q : ℝ) * (Real.log (D : ℝ) + 1) := h4
      _ ≤ (9 / ε) * (q : ℝ) * (2 * Real.log (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (18 / ε) * (q : ℝ) * Real.log (D : ℝ) := by ring
  have hq2 : (q : ℝ) ^ 2 ≤ (Q / ε ^ 2) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hfinal : (q : ℝ) ^ 2 / ε ≤ Q ^ 2 / ε ^ 5 := by
    have hmul := mul_le_mul_of_nonneg_right hq2 (by positivity : 0 ≤ 1 / ε)
    have hid1 : (q : ℝ) ^ 2 * (1 / ε) = (q : ℝ) ^ 2 / ε := by ring
    have hid2 : (Q / ε ^ 2) ^ 2 * (1 / ε) = Q ^ 2 / ε ^ 5 := by ring
    linarith
  set Kℓ : ℝ := 129 * (144 * Real.log 2 + 1) * S * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4
  have hKℓ0 : 0 ≤ Kℓ := by positivity
  calc (T : ℝ) * ((q : ℝ) * (searchCopies L (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) : ℝ))
      ≤ (T : ℝ) * ((q : ℝ) * Kℓ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓbound hq0) (by positivity)
    _ ≤ ((18 / ε) * (q : ℝ) * Real.log (D : ℝ)) * ((q : ℝ) * Kℓ) :=
        mul_le_mul_of_nonneg_right hT' (mul_nonneg hq0 hKℓ0)
    _ = 18 * Real.log (D : ℝ) * Kℓ * ((q : ℝ) ^ 2 / ε) := by ring
    _ ≤ 18 * Real.log (D : ℝ) * Kℓ * (Q ^ 2 / ε ^ 5) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = (2 * 9 * 129 * (144 * Real.log 2 + 1)) * (Q ^ 2 * S) *
        (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 5 := by
        dsimp only [Kℓ]; ring

/-- Copies of `ρ` used by one Lemma 15 search at gap `gap` and failure probability `β` on
`L = log₂ M` levels. -/
noncomputable def searchCopiesAt (L : ℕ) (gap β : ℝ) : ℕ :=
  L * ⌈2 * Real.log ((L : ℝ) / β) / (1 / 8) ^ 2⌉₊ *
    ⌈4 * Real.log ((2 : ℝ) ^ L) / (gap / L) ^ 2⌉₊

/-- The Lemma 15 copy budget at gap `gap` (p. 19):
`ℓ ≤ L (128 log(L/β) + 1)(4 L³ log 2 / gap² + 1)`. -/
theorem searchCopiesAt_le {L : ℕ} {gap β : ℝ} (hL : 1 ≤ L) (hgap : 0 < gap) (hβ : 0 < β)
    (hβL : β ≤ (L : ℝ)) :
    (searchCopiesAt L gap β : ℝ) ≤
      (L : ℝ) * (128 * Real.log ((L : ℝ) / β) + 1) *
        (4 * (L : ℝ) ^ 3 * Real.log 2 / gap ^ 2 + 1) := by
  have h := lemma15_copy_budget hL hgap hβ hβL (by norm_num : (0 : ℝ) < 1 / 8)
  simp only [sub_zero] at h
  exact h.trans (le_of_eq (by ring))

/-- The `ε⁻⁴` ledger (p. 19): when the quoted online-learning refinement count of Aaronson et al.
[8] replaces the postselection loop, there are at most `T' ≤ K₀ log D / ε²` refinement iterations,
each costing one Lemma 15 search at gap `ε` and failure probability `δ / T'`; the total is at most
`K₀ · 129 · (4 log 2 + 1) · (log L + log T' + 1) · (log(1/δ) + 1) · L⁴ · log D / ε⁴`. -/
theorem copy_ledger_online {D T' L : ℕ} {K₀ ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hD : 1 < D) (hT' : 1 ≤ T') (hL : 1 ≤ L)
    (hT : (T' : ℝ) ≤ K₀ * Real.log (D : ℝ) / ε ^ 2) :
    (T' : ℝ) * (searchCopiesAt L ε (δ / (T' : ℝ)) : ℝ) ≤
      (K₀ * 129 * (4 * Real.log 2 + 1)) *
        (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 *
        Real.log (D : ℝ) / ε ^ 4 := by
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have hT'0 : (0 : ℝ) < T' := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT')
  have hL0 : (0 : ℝ) ≤ L := by exact_mod_cast Nat.zero_le L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogT' : 0 ≤ Real.log (T' : ℝ) := Real.log_nonneg (by exact_mod_cast hT')
  have hℓδ0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβpos : 0 < δ / (T' : ℝ) := div_pos hδ₀ hT'0
  have hβL : δ / (T' : ℝ) ≤ (L : ℝ) := by
    rw [div_le_iff₀ hT'0]
    have hT'1 : (1 : ℝ) ≤ T' := by exact_mod_cast hT'
    have hLT : (1 : ℝ) ≤ (L : ℝ) * (T' : ℝ) := by
      simpa using mul_le_mul hL1 hT'1 (by norm_num) (by positivity)
    linarith
  have hℓ := searchCopiesAt_le hL hε₀ hβpos hβL
  have hlogβ : Real.log ((L : ℝ) / (δ / (T' : ℝ))) =
      Real.log L + Real.log (T' : ℝ) + Real.log (1 / δ) := by
    rw [Real.log_div (by exact_mod_cast (by omega : L ≠ 0)) (ne_of_gt hβpos),
      Real.log_div hδ₀.ne' (by exact_mod_cast (by omega : T' ≠ 0)),
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hδ₀.ne', Real.log_one]
    ring
  have hA : 128 * Real.log ((L : ℝ) / (δ / (T' : ℝ))) + 1 ≤
      129 * (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) := by
    rw [hlogβ]
    nlinarith [mul_nonneg (show 0 ≤ 129 * (Real.log L + Real.log (T' : ℝ) + 1) - 128 by linarith)
      hℓδ0]
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  have hB : 4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1 ≤
      (4 * Real.log 2 + 1) * (L : ℝ) ^ 3 / ε ^ 2 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [le_div_iff₀ hε2]
    have hid : (4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1) * ε ^ 2 =
        4 * (L : ℝ) ^ 3 * Real.log 2 + ε ^ 2 := by field_simp
    have hε2le : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [hid]
  have hℓbound : (searchCopiesAt L ε (δ / (T' : ℝ)) : ℝ) ≤
      129 * (4 * Real.log 2 + 1) * (Real.log L + Real.log (T' : ℝ) + 1) *
        (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 / ε ^ 2 := by
    refine hℓ.trans ?_
    calc (L : ℝ) * (128 * Real.log ((L : ℝ) / (δ / (T' : ℝ))) + 1) *
          (4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1)
        ≤ (L : ℝ) * (129 * (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1)) *
          ((4 * Real.log 2 + 1) * (L : ℝ) ^ 3 / ε ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hL0) hB (by positivity) (by positivity)
      _ = 129 * (4 * Real.log 2 + 1) * (Real.log L + Real.log (T' : ℝ) + 1) *
          (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 / ε ^ 2 := by ring
  calc (T' : ℝ) * (searchCopiesAt L ε (δ / (T' : ℝ)) : ℝ)
      ≤ (T' : ℝ) * (129 * (4 * Real.log 2 + 1) * (Real.log L + Real.log (T' : ℝ) + 1) *
          (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 / ε ^ 2) :=
        mul_le_mul_of_nonneg_left hℓbound hT'0.le
    _ ≤ (K₀ * Real.log (D : ℝ) / ε ^ 2) * (129 * (4 * Real.log 2 + 1) *
          (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 / ε ^ 2) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
    _ = (K₀ * 129 * (4 * Real.log 2 + 1)) *
          (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 *
          Real.log (D : ℝ) / ε ^ 4 := by ring

/-- Constructing an explicit `Applications.ShadowLedger (2 ^ L) D ε δ` from `copy_ledger_online`
(valid for `δ ≤ exp(−1)` so `1 ≤ log(1/δ)`), connecting Theorem 2's online-learning copy ledger
directly to the Corollary 6/7 application layer. -/
noncomputable def onlineShadowLedger {D T' L : ℕ} {K₀ ε δ : ℝ}
    (hK₀ : 0 < K₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδe : δ ≤ Real.exp (-1))
    (hD : 1 < D) (hT' : 1 ≤ T') (hL : 1 ≤ L)
    (hT : (T' : ℝ) ≤ K₀ * Real.log (D : ℝ) / ε ^ 2) :
    ShadowLedger (2 ^ L) D ε δ where
  copies := T' * searchCopiesAt L ε (δ / (T' : ℝ))
  C := 2 * Real.log 2 * (K₀ * 129 * (4 * Real.log 2 + 1))
  R := Real.log L + Real.log (T' : ℝ) + 1
  hC := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  hR := by
    have h1 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
    have h2 : 0 ≤ Real.log (T' : ℝ) := Real.log_nonneg (by exact_mod_cast hT')
    linarith
  budget := by
    have hδ1 : δ ≤ 1 := hδe.trans (by rw [Real.exp_le_one_iff]; norm_num)
    have h1δ : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ₀]
      have hmul := mul_le_mul_of_nonneg_left hδe (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have hlogδ1 : 1 ≤ Real.log (1 / δ) := by
      have h := Real.log_le_log (Real.exp_pos 1) h1δ
      rwa [Real.log_exp] at h
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbound := copy_ledger_online hε₀ hε₁ hδ₀ hδ1 hD hT' hL hT
    have hlogM : Real.logb 2 ((2 : ℝ) ^ L) = (L : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    have hlogD : Real.log (D : ℝ) = Real.log 2 * Real.logb 2 (D : ℝ) := by
      unfold Real.logb
      field_simp [hlog2.ne']
    have hδ2 : Real.log (1 / δ) + 1 ≤ 2 * Real.log (1 / δ) := by linarith
    have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
    have hlogT'0 : 0 ≤ Real.log (T' : ℝ) := Real.log_nonneg (by exact_mod_cast hT')
    have hlogD0 : 0 ≤ Real.log (D : ℝ) := (Real.log_pos (by exact_mod_cast hD)).le
    have hstep : (K₀ * 129 * (4 * Real.log 2 + 1)) *
        (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 *
        Real.log (D : ℝ) / ε ^ 4 ≤
        (K₀ * 129 * (4 * Real.log 2 + 1)) *
          (Real.log L + Real.log (T' : ℝ) + 1) * (2 * Real.log (1 / δ)) * (L : ℝ) ^ 4 *
          Real.log (D : ℝ) / ε ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hlogD0
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hδ2 (by positivity)
    push_cast
    rw [hlogM]
    refine hbound.trans (hstep.trans (le_of_eq ?_))
    rw [hlogD]
    ring

/-! ### Part 6: §1.3 computational-cost ledger (p. 7) -/

/-- Loose upper bound on the number of single-copy measurement invocations `E_i` performed on copies
of `ρ` in the §5 postselection procedure: `T` iterations, each running a Lemma 15 search over at
most `M` amplified measurements on `q`-copy blocks. -/
noncomputable def postselectionMeasurements (M T q L : ℕ) (β : ℝ) : ℕ :=
  T * (M * (q * searchCopies L β))

/-- Loose upper bound on the number of single-copy measurement invocations `E_i` performed on copies
of `ρ` when [8]'s `T'`-iteration online-learning loop drives Lemma 15 at gap `ε` (§1.3, p. 7). -/
noncomputable def onlineMeasurements (M T' L : ℕ) (ε β : ℝ) : ℕ :=
  T' * (M * searchCopiesAt L ε β)

/-- §1.3 measurement-count bound (p. 7) for the `ε⁻⁴` online-learning procedure:
`Õ(M log D / ε⁴)` single-copy measurements on `ρ` (explicit polylogarithmic factors kept visible). -/
theorem onlineMeasurements_le {M D T' L : ℕ} {K₀ ε δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hD : 1 < D) (hT' : 1 ≤ T') (hL : 1 ≤ L)
    (hT : (T' : ℝ) ≤ K₀ * Real.log (D : ℝ) / ε ^ 2) :
    (onlineMeasurements M T' L ε (δ / (T' : ℝ)) : ℝ) ≤
      (K₀ * 129 * (4 * Real.log 2 + 1)) *
        (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) *
        (M : ℝ) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 4 := by
  have h := copy_ledger_online hε₀ hε₁ hδ₀ hδ₁ hD hT' hL hT
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  unfold onlineMeasurements
  push_cast
  calc (T' : ℝ) * ((M : ℝ) * (searchCopiesAt L ε (δ / (T' : ℝ)) : ℝ))
      = (M : ℝ) * ((T' : ℝ) * (searchCopiesAt L ε (δ / (T' : ℝ)) : ℝ)) := by ring
    _ ≤ (M : ℝ) * ((K₀ * 129 * (4 * Real.log 2 + 1)) *
          (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 *
          Real.log (D : ℝ) / ε ^ 4) := mul_le_mul_of_nonneg_left h hM0
    _ = (K₀ * 129 * (4 * Real.log 2 + 1)) *
          (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) *
          (M : ℝ) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 4 := by ring

/-- §1.3 measurement-count bound for the §5 postselection procedure:
`Õ(M log D / ε⁵)` single-copy measurements on `ρ`. -/
theorem postselectionMeasurements_le {M D q T L : ℕ} {C ε δ : ℝ}
    (hC : 0 ≤ C) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hD : Real.exp 1 ≤ (D : ℝ)) (hq1 : 1 ≤ q) (hL : 1 ≤ L)
    (hβ : δ * ε ^ 4 / Real.log (D : ℝ) ^ 2 ≤ L)
    (hq : (q : ℝ) ≤ (C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) / ε ^ 2)
    (hT : (T : ℝ) ≤ (9 / (2 * ε)) * ((q : ℝ) * Real.log (D : ℝ) + Real.log (10 / 9)) + 2) :
    (postselectionMeasurements M T q L (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) : ℝ) ≤
      (2 * 9 * 129 * (144 * Real.log 2 + 1)) *
        ((C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) ^ 2 *
          (Real.log L + 2 * Real.log (Real.log (D : ℝ)) + 4 * Real.log (1 / ε) + 1)) *
        (Real.log (1 / δ) + 1) * (M : ℝ) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 5 := by
  have h := copy_ledger_eps5 hC hε₀ hε₁ hδ₀ hδ₁ hD hq1 hL hβ hq hT
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  unfold postselectionMeasurements
  push_cast
  calc (T : ℝ) * ((M : ℝ) * ((q : ℝ) *
        (searchCopies L (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) : ℝ)))
      = (M : ℝ) * ((T : ℝ) * ((q : ℝ) *
          (searchCopies L (δ * ε ^ 4 / Real.log (D : ℝ) ^ 2) : ℝ))) := by ring
    _ ≤ (M : ℝ) * ((2 * 9 * 129 * (144 * Real.log 2 + 1)) *
          ((C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) ^ 2 *
            (Real.log L + 2 * Real.log (Real.log (D : ℝ)) + 4 * Real.log (1 / ε) + 1)) *
          (Real.log (1 / δ) + 1) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 5) :=
        mul_le_mul_of_nonneg_left h hM0
    _ = (2 * 9 * 129 * (144 * Real.log 2 + 1)) *
          ((C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) ^ 2 *
            (Real.log L + 2 * Real.log (Real.log (D : ℝ)) + 4 * Real.log (1 / ε) + 1)) *
          (Real.log (1 / δ) + 1) * (M : ℝ) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 5 := by ring

/-- §1.3 gate-cost composition (p. 7): if each general `D`-dimensional measurement `E_i` uses at
most `gateCost ≤ C_g · D²` quantum gates, the total quantum gate cost of the `ε⁻⁴` procedure is at
most `Õ(M · D² · log D / ε⁴)`. The Brandão et al. [14] `Õ(√M L + D^{O(1)})` quantum-SDP
improvement is external work and is not claimed here. -/
theorem onlineGateCost_le {M D T' L : ℕ} {K₀ Cg gateCost ε δ : ℝ}
    (hK₀ : 0 < K₀) (hgate0 : 0 ≤ gateCost) (hgate : gateCost ≤ Cg * (D : ℝ) ^ 2)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hD : 1 < D) (hT' : 1 ≤ T') (hL : 1 ≤ L)
    (hT : (T' : ℝ) ≤ K₀ * Real.log (D : ℝ) / ε ^ 2) :
    (onlineMeasurements M T' L ε (δ / (T' : ℝ)) : ℝ) * gateCost ≤
      Cg * (K₀ * 129 * (4 * Real.log 2 + 1)) *
        (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) *
        (M : ℝ) * (D : ℝ) ^ 2 * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 4 := by
  have h := onlineMeasurements_le (M := M) hε₀ hε₁ hδ₀ hδ₁ hD hT' hL hT
  calc (onlineMeasurements M T' L ε (δ / (T' : ℝ)) : ℝ) * gateCost
      ≤ ((K₀ * 129 * (4 * Real.log 2 + 1)) *
          (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) *
          (M : ℝ) * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 4) * (Cg * (D : ℝ) ^ 2) :=
        mul_le_mul h hgate hgate0 (by
          have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
          have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
          have hlogT' : 0 ≤ Real.log (T' : ℝ) := Real.log_nonneg (by exact_mod_cast hT')
          have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity)
    _ = Cg * (K₀ * 129 * (4 * Real.log 2 + 1)) *
          (Real.log L + Real.log (T' : ℝ) + 1) * (Real.log (1 / δ) + 1) *
          (M : ℝ) * (D : ℝ) ^ 2 * (L : ℝ) ^ 4 * Real.log (D : ℝ) / ε ^ 4 := by ring

/-- Number of complex matrix entries stored to maintain the classical description of the amplified
hypothesis state `ρ*_t` on `(ℂ^D)^{⊗q}` (§1.3, p. 7; §5, p. 16). Postselection on `F_t` is
performed classically on this stored `D^q × D^q` matrix rather than physically on the unknown input
state `ρ^{⊗k}`. -/
def classicalHypothesisEntries (D q : ℕ) : ℕ := (D ^ q) ^ 2

theorem classicalHypothesisEntries_eq_pow (D q : ℕ) :
    classicalHypothesisEntries D q = D ^ (2 * q) := by
  unfold classicalHypothesisEntries
  rw [← pow_mul, mul_comm]

/-- Classical hypothesis-storage bound (§1.3, p. 7): with `q = ampQ D C ε`, the number of complex
entries in `ρ*_t` is `D^{2q} ≤ D^{2 (C (2 log log D + log(1/ε)) + 1) / ε²}`. -/
theorem classicalHypothesisEntries_le {D : ℕ} {C ε : ℝ}
    (hD : Real.exp 1 ≤ (D : ℝ)) (hC : 0 ≤ C) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (classicalHypothesisEntries D (ampQ D C ε) : ℝ) ≤
      (D : ℝ) ^ (2 * (C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) / ε ^ 2) := by
  have hD1 : (1 : ℝ) ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hD
  have hlogD1 : 1 ≤ Real.log (D : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hD
    rwa [Real.log_exp] at h
  have hX0 : 0 ≤ 2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε) :=
    add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hlogD1))
      (Real.log_nonneg (by rw [one_le_div hε₀]; linarith))
  have hq := ampQ_le hC hε₀ hε₁ hX0
  rw [classicalHypothesisEntries_eq_pow]
  have hcast : ((D ^ (2 * ampQ D C ε) : ℕ) : ℝ) = (D : ℝ) ^ ((2 * ampQ D C ε : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  rw [hcast]
  refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
  push_cast
  have hmul : 2 * (ampQ D C ε : ℝ) ≤
      2 * ((C * (2 * Real.log (Real.log (D : ℝ)) + Real.log (1 / ε)) + 1) / ε ^ 2) :=
    mul_le_mul_of_nonneg_left hq (by norm_num)
  exact hmul.trans (le_of_eq (by ring))

/-- Specialization to the §1.3 printed `D^{O(ε⁻² log log D)}` form (p. 7) when
`log(1/ε) ≤ log log D` (for example, fixed `ε` and large `D`). -/
theorem classicalHypothesisEntries_le_loglog {D : ℕ} {C ε : ℝ}
    (hD : Real.exp 1 ≤ (D : ℝ)) (hC : 0 ≤ C) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hreg : Real.log (1 / ε) ≤ Real.log (Real.log (D : ℝ))) :
    (classicalHypothesisEntries D (ampQ D C ε) : ℝ) ≤
      (D : ℝ) ^ (2 * (3 * C * Real.log (Real.log (D : ℝ)) + 1) / ε ^ 2) := by
  have hD1 : (1 : ℝ) ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hD
  refine (classicalHypothesisEntries_le hD hC hε₀ hε₁).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

end QatlibClassicalShadows.Papers.ShadowTomoAar18.PostselectedLearning
