/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomoAar18.ClassicalMean
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FinDistTV
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteInformationDivergence
public import QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Classical shadow tomography: upper bounds and the classical lower bound

This module formalizes Section 6.1 (Theorem 16 and Proposition 17, pp. 20–22) of
[ShadowTomoAar18] (`1711.01053v2`, Scott Aaronson, "Shadow Tomography of Quantum States"):

* **Part 1 (Proposition 17, both branches)**: the empirical-mean branch
  `O(log(M/δ)/ε²)` with explicit constant `log(2M/δ) ≤ 2 n ε²`, obtained by direct reuse of
  the domain module `QatlibClassicalShadows.Papers.ShadowTomoAar18.ClassicalMean`; the variation-distance
  branch
  `O(D log(1/δ)/ε²)`, where the folklore learning guarantee is an explicit hypothesis and the
  reduction uses the sharp total-variation bound `|E_p f − E_q f| ≤ tv(p, q)` for `f ∈ [0, 1]`;
  and the combined `O(min{D log(1/δ), log(M/δ)}/ε²)` budget.
* **Part 2 (Theorem 16, hard instance)**: the two-level distributions `D_i` on `Fin N` supported
  on half-size sets `S_i`, the exact acceptance probability
  `Pr_{D_i}[E_j accepts] = 1/2 + 4 b (|S_i ∩ S_j| − N/4) / N`, the machine-checked erratum that
  the printed bound `|Pr − 1/2| ≤ ε/2` (p. 20) is not implied by Eq. (1) (the correct consequence
  is `≤ ε`, attained by an explicit `N = 12` instance), and the repaired `b = 7ε/2` construction
  for which `±ε` estimates still determine `i`.
* **Part 3 (Theorem 16, information-theoretic lower bound)**: the KL bound
  `D_KL(D_j ‖ D_0) ≤ 16 b² / (3 (1 − 4 b²))`, its `T`-fold amplification through
  `kl_records`, and the Fano step (reusing `fano_standard_lower` of
  `QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound`) giving
  `T ≥ (9 / (784 ε²)) · ((2/3) log M' − log 2)` for `M' + 1` hypotheses, hence
  `T = Ω(min{D, log M}/ε²)` after the `K = ⌊c^N⌋` instantiation.

The existence of the `K` half-size subsets satisfying Eq. (1) is the paper's own
Chernoff-plus-union-bound step and enters here as an explicit hypothesis (`HalfFamily`).
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace QatlibClassicalShadows.Papers.ShadowTomoAar18.ClassicalShadowBounds

open MeasureTheory ProbabilityTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence
open Qatlib.Papers.ShadowTomoAar18.ClassicalMean
open QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound
open scoped BigOperators

/-! ### Part 1: Proposition 17 (p. 21) -/

/-- Proposition 17, empirical-mean branch (p. 21): `log(2M/δ) ≤ 2 n ε²` independent samples
estimate every bounded query simultaneously within `ε` with failure probability at most `δ`.
This is the paper's `O(log(M/δ)/ε²)` branch, obtained by direct reuse of locked upstream
`Qatlib.Papers.ShadowTomoAar18.ClassicalMean.shared_draw_failure` and `log_budget_bounds_tail`. -/
theorem prop17_empirical_mean {Ω A I : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype I]
    [Nonempty I] (n : ℕ) (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (draw : Fin n → Ω → A) (hdraw : iIndepFun draw μ)
    (law : Measure A) (hlaw : ∀ j, Measure.map (draw j) μ = law)
    (hm : ∀ j, AEMeasurable (draw j) μ) (query : I → A → ℝ)
    (hquery : ∀ i, Measurable (query i)) (hbound : ∀ i a, query i a ∈ Set.Icc (0 : ℝ) 1)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hbudget : Real.log (2 * (Fintype.card I : ℝ) / δ) ≤ 2 * (n : ℝ) * ε ^ 2) :
    μ.real {ω | ∃ i, ε ≤ |sampleMean draw (query i) ω - ∫ a, query i a ∂law|} ≤ δ := by
  calc
    μ.real {ω | ∃ i, ε ≤ |sampleMean draw (query i) ω - ∫ a, query i a ∂law|}
        ≤ 2 * (Fintype.card I : ℝ) * Real.exp (- (2 * (n : ℝ) * ε ^ 2)) :=
      shared_draw_failure hn μ draw hdraw law hlaw hm query hquery hbound ε hε
    _ ≤ δ := log_budget_bounds_tail n ε δ hδ hbudget

/-- Sharp total-variation bound: for `w ∈ [0, 1]`, `|E_p w − E_q w| ≤ tvDist p q`. The locked
upstream `expect_sub_tvDist` only proves the weaker `2 · tvDist` form. -/
theorem expect_sub_tvDist_sharp {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    |p.expect w - q.expect w| ≤ tvDist p q := by
  have he : p.expect w - q.expect w = ∑ x, (p.prob x - q.prob x) * w x := by
    unfold FinDist.expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  let P : Finset X := Finset.univ.filter fun x => q.prob x < p.prob x
  have hzero : ∑ x, (p.prob x - q.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have hpart : ∑ x, (p.prob x - q.prob x) =
      (∑ x ∈ P, (p.prob x - q.prob x)) + (∑ x ∈ Pᶜ, (p.prob x - q.prob x)) :=
    (Finset.sum_add_sum_compl P fun x => p.prob x - q.prob x).symm
  have hcompl : ∑ x ∈ Pᶜ, (p.prob x - q.prob x) = -∑ x ∈ P, (p.prob x - q.prob x) := by
    linarith [hzero, hpart]
  have htv : tvDist p q = ∑ x ∈ P, (p.prob x - q.prob x) := by
    unfold tvDist
    have habs : ∑ x, |p.prob x - q.prob x| =
        (∑ x ∈ P, (p.prob x - q.prob x)) + (∑ x ∈ Pᶜ, (q.prob x - p.prob x)) := by
      rw [← Finset.sum_add_sum_compl P fun x => |p.prob x - q.prob x|]
      have hneg : ∑ x ∈ Pᶜ, |p.prob x - q.prob x| = ∑ x ∈ Pᶜ, (q.prob x - p.prob x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : ¬ q.prob x < p.prob x := by
          have h : ¬ x ∈ P := Finset.mem_compl.mp hx
          simpa [P] using h
        rw [abs_of_nonpos (by linarith)]
        ring
      have hpos : ∑ x ∈ P, |p.prob x - q.prob x| = ∑ x ∈ P, (p.prob x - q.prob x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : q.prob x < p.prob x := (Finset.mem_filter.mp hx).2
        rw [abs_of_pos (by linarith)]
      rw [hpos, hneg]
    have hB : ∑ x ∈ Pᶜ, (q.prob x - p.prob x) = ∑ x ∈ P, (p.prob x - q.prob x) := by
      have : ∑ x ∈ Pᶜ, (q.prob x - p.prob x) = -∑ x ∈ Pᶜ, (p.prob x - q.prob x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      linarith [hcompl, this]
    rw [habs, hB]
    ring
  have hsplit : ∑ x, (p.prob x - q.prob x) * w x =
      (∑ x ∈ P, (p.prob x - q.prob x) * w x) - (∑ x ∈ Pᶜ, (q.prob x - p.prob x) * w x) := by
    rw [← Finset.sum_add_sum_compl P fun x => (p.prob x - q.prob x) * w x]
    have hneg : ∑ x ∈ Pᶜ, (p.prob x - q.prob x) * w x =
        -∑ x ∈ Pᶜ, (q.prob x - p.prob x) * w x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hA₀ : 0 ≤ ∑ x ∈ P, (p.prob x - q.prob x) * w x := by
    refine Finset.sum_nonneg fun x hx => ?_
    have hx' : q.prob x < p.prob x := (Finset.mem_filter.mp hx).2
    exact mul_nonneg (by linarith) (hw₀ x)
  have hA₁ : ∑ x ∈ P, (p.prob x - q.prob x) * w x ≤ ∑ x ∈ P, (p.prob x - q.prob x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' : q.prob x < p.prob x := (Finset.mem_filter.mp hx).2
    have hpos : 0 ≤ p.prob x - q.prob x := by linarith
    nlinarith [hw₁ x]
  have hB₀ : 0 ≤ ∑ x ∈ Pᶜ, (q.prob x - p.prob x) * w x := by
    refine Finset.sum_nonneg fun x hx => ?_
    have hx' : ¬ q.prob x < p.prob x := by
      have h : ¬ x ∈ P := Finset.mem_compl.mp hx
      simpa [P] using h
    exact mul_nonneg (by linarith) (hw₀ x)
  have hB₁ : ∑ x ∈ Pᶜ, (q.prob x - p.prob x) * w x ≤ ∑ x ∈ Pᶜ, (q.prob x - p.prob x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' : ¬ q.prob x < p.prob x := by
      have h : ¬ x ∈ P := Finset.mem_compl.mp hx
      simpa [P] using h
    have hpos : 0 ≤ q.prob x - p.prob x := by linarith
    nlinarith [hw₁ x]
  have hB_eq : ∑ x ∈ Pᶜ, (q.prob x - p.prob x) = ∑ x ∈ P, (p.prob x - q.prob x) := by
    have : ∑ x ∈ Pᶜ, (q.prob x - p.prob x) = -∑ x ∈ Pᶜ, (p.prob x - q.prob x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith [hcompl, this]
  rw [he, hsplit, htv, abs_le]
  constructor <;> linarith [hA₀, hA₁, hB₀, hB₁, hB_eq]

/-- Proposition 17, variation-distance branch (p. 21): a distribution `approx` within total
variation distance `ε` of `law` estimates every bounded query within `ε`. -/
theorem prop17_variation_branch {X : Type*} [Fintype X] [DecidableEq X] (law approx : FinDist X)
    (query : X → ℝ) (hq₀ : ∀ x, 0 ≤ query x) (hq₁ : ∀ x, query x ≤ 1) {ε : ℝ}
    (htv : tvDist law approx ≤ ε) :
    |approx.expect query - law.expect query| ≤ ε := by
  calc
    |approx.expect query - law.expect query| = |law.expect query - approx.expect query| :=
      abs_sub_comm _ _
    _ ≤ tvDist law approx := expect_sub_tvDist_sharp law approx query hq₀ hq₁
    _ ≤ ε := htv

/-- Proposition 17, variation-distance branch at the event level: if the learned distribution is
within `ε` of `law` on an event of mass at least `1 − δ`, then the induced estimator
`ω ↦ (learn ω).expect (query i)` exceeds error `ε` for some query with mass at most `δ`. -/
theorem prop17_variation_event {X : Type} {I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (law : FinDist X) (n : ℕ) (learn : (Fin n → X) → FinDist X) (query : I → X → ℝ)
    {ε δ : ℝ}
    (hgood : 1 - δ ≤ eventMass (records law n)
      {ω | ∀ i, |(learn ω).expect (query i) - law.expect (query i)| ≤ ε}) :
    eventMass (records law n)
      {ω | ∃ i, ε < |(learn ω).expect (query i) - law.expect (query i)|} ≤ δ := by
  have hmono : eventMass (records law n)
      {ω | ∃ i, ε < |(learn ω).expect (query i) - law.expect (query i)|} ≤
      eventMass (records law n)
        {ω | ¬ ∀ i, |(learn ω).expect (query i) - law.expect (query i)| ≤ ε} := by
    refine eventMass_mono _ fun ω hω h => ?_
    rcases hω with ⟨i, hi⟩
    exact absurd (h i) (not_le_of_gt hi)
  have hcompl : eventMass (records law n)
      {ω | ¬ ∀ i, |(learn ω).expect (query i) - law.expect (query i)| ≤ ε} =
      1 - eventMass (records law n)
        {ω | ∀ i, |(learn ω).expect (query i) - law.expect (query i)| ≤ ε} :=
    eventMass_compl (records law n)
      {ω | ∀ i, |(learn ω).expect (query i) - law.expect (query i)| ≤ ε}
  calc
    eventMass (records law n)
        {ω | ∃ i, ε < |(learn ω).expect (query i) - law.expect (query i)|}
        ≤ eventMass (records law n)
          {ω | ¬ ∀ i, |(learn ω).expect (query i) - law.expect (query i)| ≤ ε} := hmono
    _ = 1 - eventMass (records law n)
          {ω | ∀ i, |(learn ω).expect (query i) - law.expect (query i)| ≤ ε} := hcompl
    _ ≤ δ := by linarith [hgood]

/-- Proposition 17, variation-distance branch with a pointwise learning guarantee: if every
sample record is mapped to a distribution within `ε` in total variation of `law`, then the induced
estimator never exceeds error `ε` on bounded queries. -/
theorem prop17_variation_event_of_tv {X : Type} {I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (law : FinDist X) (n : ℕ) (learn : (Fin n → X) → FinDist X) (query : I → X → ℝ)
    (hq₀ : ∀ i x, 0 ≤ query i x) (hq₁ : ∀ i x, query i x ≤ 1) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hlearn : ∀ ω, tvDist law (learn ω) ≤ ε) :
    eventMass (records law n)
      {ω | ∃ i, ε < |(learn ω).expect (query i) - law.expect (query i)|} ≤ δ := by
  have hzero : eventMass (records law n)
      {ω | ∃ i, ε < |(learn ω).expect (query i) - law.expect (query i)|} = 0 := by
    unfold eventMass
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · exfalso
      rcases h with ⟨i, hi⟩
      have hle : |(learn ω).expect (query i) - law.expect (query i)| ≤ ε := by
        calc
          |(learn ω).expect (query i) - law.expect (query i)|
              = |law.expect (query i) - (learn ω).expect (query i)| := abs_sub_comm _ _
          _ ≤ tvDist law (learn ω) :=
            expect_sub_tvDist_sharp law (learn ω) (query i) (hq₀ i) (hq₁ i)
          _ ≤ ε := hlearn ω
      exact not_lt_of_ge hle hi
    · rfl
  linarith

/-! ### Part 2: Theorem 16 hard instance (pp. 20–21) -/

/-- Mass of the two-level distribution `D_S` on `Fin N`: `(1/2 + b)/(N/2)` on the half-size set
`S` and `(1/2 − b)/(N/2)` on its complement. -/
noncomputable def twoLevelProb {N : ℕ} (S : Finset (Fin N)) (b : ℝ) (x : Fin N) : ℝ :=
  if x ∈ S then (1 / 2 + b) / ((N : ℝ) / 2) else (1 / 2 - b) / ((N : ℝ) / 2)

/-- The two-level distribution `D_S` of Theorem 16's hard instance. -/
noncomputable def twoLevelDist {N : ℕ} (S : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) : FinDist (Fin N) where
  prob := twoLevelProb S b
  nonneg := by
    intro x
    unfold twoLevelProb
    have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
    split_ifs
    · exact div_nonneg (by linarith) hNpos.le
    · exact div_nonneg (by linarith) hNpos.le
  sum_one := by
    unfold twoLevelProb
    have hNpos : (N : ℝ) / 2 ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) / 2 := by positivity
      exact this.ne'
    have hcard : (S.card : ℝ) = (N : ℝ) / 2 := by
      have : (S.card : ℝ) * 2 = (N : ℝ) := by exact_mod_cast hS
      linarith
    rw [← Finset.sum_add_sum_compl S fun x : Fin N =>
      if x ∈ S then (1 / 2 + b) / ((N : ℝ) / 2) else (1 / 2 - b) / ((N : ℝ) / 2)]
    have h1 : ∑ x ∈ S,
        (if x ∈ S then (1 / 2 + b) / ((N : ℝ) / 2) else (1 / 2 - b) / ((N : ℝ) / 2)) =
        (S.card : ℝ) * ((1 / 2 + b) / ((N : ℝ) / 2)) := by
      have hmem : ∀ x ∈ S,
          (if x ∈ S then (1 / 2 + b) / ((N : ℝ) / 2) else (1 / 2 - b) / ((N : ℝ) / 2)) =
            (1 / 2 + b) / ((N : ℝ) / 2) := fun x hx => by simp [hx]
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ Sᶜ,
        (if x ∈ S then (1 / 2 + b) / ((N : ℝ) / 2) else (1 / 2 - b) / ((N : ℝ) / 2)) =
        ((Fintype.card (Fin N) - S.card : ℕ) : ℝ) * ((1 / 2 - b) / ((N : ℝ) / 2)) := by
      have hmem : ∀ x ∈ Sᶜ,
          (if x ∈ S then (1 / 2 + b) / ((N : ℝ) / 2) else (1 / 2 - b) / ((N : ℝ) / 2)) =
            (1 / 2 - b) / ((N : ℝ) / 2) := fun x hx => by simp [Finset.mem_compl.mp hx]
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul, Finset.card_compl]
    rw [h1, h2, Fintype.card_fin, hcard]
    have hcast : ((N - S.card : ℕ) : ℝ) = (N : ℝ) - (S.card : ℝ) := Nat.cast_sub (by omega)
    rw [hcast, hcard]
    field_simp [hNpos]
    ring

theorem twoLevelDist_prob_mem {N : ℕ} (S : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) {x : Fin N} (hx : x ∈ S) :
    (twoLevelDist S b hN hS hb₀ hb₁).prob x = (1 / 2 + b) / ((N : ℝ) / 2) := by
  simp [twoLevelDist, twoLevelProb, hx]

theorem twoLevelDist_prob_notMem {N : ℕ} (S : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) {x : Fin N} (hx : x ∉ S) :
    (twoLevelDist S b hN hS hb₀ hb₁).prob x = (1 / 2 - b) / ((N : ℝ) / 2) := by
  simp [twoLevelDist, twoLevelProb, hx]

theorem twoLevelDist_prob_pos {N : ℕ} (S : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hb₀ : 0 ≤ b) (hb₁ : b < 1 / 2) (x : Fin N) :
    0 < (twoLevelDist S b hN hS hb₀ hb₁.le).prob x := by
  have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  by_cases hx : x ∈ S
  · rw [twoLevelDist_prob_mem S b hN hS hb₀ hb₁.le hx]
    exact div_pos (by linarith) hNpos
  · rw [twoLevelDist_prob_notMem S b hN hS hb₀ hb₁.le hx]
    exact div_pos (by linarith) hNpos

/-- Exact acceptance probability of the indicator measurement `E_T` under `D_S`. -/
theorem twoLevelDist_expect_indicator {N : ℕ} (S T : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) :
    (twoLevelDist S b hN hS hb₀ hb₁).expect (fun x => if x ∈ T then (1 : ℝ) else 0) =
      (1 / 2 + b) * ((S ∩ T).card : ℝ) / ((N : ℝ) / 2) +
        (1 / 2 - b) * ((T \ S).card : ℝ) / ((N : ℝ) / 2) := by
  unfold FinDist.expect
  change ∑ x : Fin N, twoLevelProb S b x * (if x ∈ T then (1 : ℝ) else 0) = _
  have hfilter : ∑ x : Fin N, twoLevelProb S b x * (if x ∈ T then (1 : ℝ) else 0) =
      ∑ x ∈ T, twoLevelProb S b x := by
    have h1 : ∀ x : Fin N, twoLevelProb S b x * (if x ∈ T then (1 : ℝ) else 0) =
        if x ∈ T then twoLevelProb S b x else 0 := fun x => by split_ifs <;> ring
    simp_rw [h1]
    rw [← Finset.sum_filter]
    have hmem : Finset.univ.filter (fun x : Fin N => x ∈ T) = T := by
      ext x
      simp
    rw [hmem]
  rw [hfilter]
  have hsub : T ∩ S ⊆ T := Finset.inter_subset_left
  have hsdiff : T \ (T ∩ S) = T \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsplit : ∑ x ∈ T, twoLevelProb S b x =
      ∑ x ∈ T ∩ S, twoLevelProb S b x + ∑ x ∈ T \ S, twoLevelProb S b x := by
    rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]
  have h1 : ∑ x ∈ T ∩ S, twoLevelProb S b x = ((T ∩ S).card : ℝ) * ((1 / 2 + b) / ((N : ℝ) / 2)) := by
    have hmem : ∀ x ∈ T ∩ S, twoLevelProb S b x = (1 / 2 + b) / ((N : ℝ) / 2) := by
      intro x hx
      simp [twoLevelProb, (Finset.mem_inter.mp hx).2]
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ T \ S, twoLevelProb S b x = ((T \ S).card : ℝ) * ((1 / 2 - b) / ((N : ℝ) / 2)) := by
    have hmem : ∀ x ∈ T \ S, twoLevelProb S b x = (1 / 2 - b) / ((N : ℝ) / 2) := by
      intro x hx
      simp [twoLevelProb, (Finset.mem_sdiff.mp hx).2]
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, h1, h2, Finset.inter_comm T S]
  ring

/-- Closed form of the acceptance probability in terms of the intersection deviation
`δ = |S ∩ T| − N/4`: `Pr_{D_S}[E_T accepts] = 1/2 + 4 b δ / N`. -/
theorem twoLevelDist_expect_indicator_eq {N : ℕ} (S T : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hT : T.card * 2 = N) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) :
    (twoLevelDist S b hN hS hb₀ hb₁).expect (fun x => if x ∈ T then (1 : ℝ) else 0) =
      1 / 2 + 4 * b * (((S ∩ T).card : ℝ) - (N : ℝ) / 4) / (N : ℝ) := by
  rw [twoLevelDist_expect_indicator S T b hN hS hb₀ hb₁]
  have hTdiff : ((T \ S).card : ℝ) = (N : ℝ) / 2 - ((S ∩ T).card : ℝ) := by
    have h1 : (T \ S).card + (S ∩ T).card = T.card := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter T S
    have h2 : (T.card : ℝ) = (N : ℝ) / 2 := by
      have : (T.card : ℝ) * 2 = (N : ℝ) := by exact_mod_cast hT
      linarith
    have h3 : ((T \ S).card : ℝ) + ((S ∩ T).card : ℝ) = (T.card : ℝ) := by exact_mod_cast h1
    linarith
  have hNpos : (N : ℝ) ≠ 0 := by positivity
  rw [hTdiff]
  field_simp [hNpos]
  ring

/-- Erratum e001 (p. 20): with the printed bias `b = 3ε` and Eq. (1)
`||S ∩ T| − N/4| ≤ N/12`, the acceptance probability deviates from `1/2` by at most `ε`, not by
the printed `ε/2`. -/
theorem erratum_e001_printed_bound {N : ℕ} (S T : Finset (Fin N)) (b ε : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hT : T.card * 2 = N) (hb : b = 3 * ε) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2)
    (hε : 0 < ε)
    (hinter : |((S ∩ T).card : ℝ) - (N : ℝ) / 4| ≤ (N : ℝ) / 12) :
    |(twoLevelDist S b hN hS hb₀ hb₁).expect (fun x => if x ∈ T then (1 : ℝ) else 0) - 1 / 2| ≤
      ε := by
  rw [twoLevelDist_expect_indicator_eq S T b hN hS hT hb₀ hb₁, hb]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrew : 1 / 2 + 4 * (3 * ε) * (((S ∩ T).card : ℝ) - (N : ℝ) / 4) / (N : ℝ) - 1 / 2 =
      12 * ε * (((S ∩ T).card : ℝ) - (N : ℝ) / 4) / (N : ℝ) := by ring
  rw [hrew, abs_div, abs_of_pos hNpos, abs_mul, abs_of_pos (by linarith : 0 < 12 * ε)]
  have h1 : |((S ∩ T).card : ℝ) - (N : ℝ) / 4| ≤ (N : ℝ) / 12 := hinter
  have h2 : 12 * ε * |((S ∩ T).card : ℝ) - (N : ℝ) / 4| ≤ 12 * ε * ((N : ℝ) / 12) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  calc
    12 * ε * |((S ∩ T).card : ℝ) - (N : ℝ) / 4| / (N : ℝ)
        ≤ 12 * ε * ((N : ℝ) / 12) / (N : ℝ) := by gcongr
    _ = ε := by field_simp [hNpos.ne']

/-- Erratum e001, machine-checked counterexample: for `N = 12`, `S = {0,…,5}`,
`T = {0,1,2,3,6,7}` and `b = 1/4 = 3ε` (`ε = 1/12`), Eq. (1) holds with equality and the
acceptance probability is `1/2 + ε`, which strictly exceeds the printed `1/2 + ε/2`. -/
theorem erratum_e001_counterexample :
    let S : Finset (Fin 12) := {0, 1, 2, 3, 4, 5}
    let T : Finset (Fin 12) := {0, 1, 2, 3, 6, 7}
    (twoLevelDist S (1 / 4 : ℝ) (by decide) (by decide) (by norm_num) (by norm_num)).expect
        (fun x => if x ∈ T then (1 : ℝ) else 0) = 7 / 12 ∧
      (1 / 2 : ℝ) + (1 / 12 : ℝ) / 2 < 7 / 12 ∧
      |((S ∩ T).card : ℝ) - (12 : ℝ) / 4| = (12 : ℝ) / 12 := by
  intro S T
  have hcardS : S.card * 2 = 12 := by decide
  have hcardT : T.card * 2 = 12 := by decide
  have hcardN : (S ∩ T).card = 4 := by decide
  have hcard : ((S ∩ T).card : ℝ) = 4 := by exact_mod_cast hcardN
  refine ⟨?_, by norm_num, ?_⟩
  · rw [twoLevelDist_expect_indicator_eq S T (1 / 4) (by decide) hcardS hcardT (by norm_num)
      (by norm_num), hcard]
    norm_num
  · rw [hcard]
    norm_num

/-! ### Part 3: Theorem 16 information-theoretic lower bound (pp. 20–21) -/

/-- Exact KL divergence of two two-level distributions:
`D_KL(D_S ‖ D_T) = (N/2 − |S ∩ T|) · (4b/N) · log((1 + 2b)/(1 − 2b))`. -/
theorem twoLevelDist_kl_eq {N : ℕ} (S T : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hT : T.card * 2 = N) (hb₀ : 0 < b) (hb₁ : b < 1 / 2) :
    kl (twoLevelDist S b hN hS hb₀.le hb₁.le) (twoLevelDist T b hN hT hb₀.le hb₁.le) =
      ((N : ℝ) / 2 - ((S ∩ T).card : ℝ)) * (4 * b / (N : ℝ)) *
        Real.log ((1 + 2 * b) / (1 - 2 * b)) := by
  set a : ℝ := (1 / 2 + b) / ((N : ℝ) / 2)
  set c : ℝ := (1 / 2 - b) / ((N : ℝ) / 2)
  set L : ℝ := Real.log ((1 + 2 * b) / (1 - 2 * b))
  have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  have ha : 0 < a := div_pos (by linarith) hNpos
  have hc : 0 < c := div_pos (by linarith) hNpos
  have hlog_ac : Real.log a - Real.log c = L := by
    rw [← Real.log_div ha.ne' hc.ne']
    congr 1
    dsimp [a, c]
    have h1 : (1 / 2 + b) / ((N : ℝ) / 2) / ((1 / 2 - b) / ((N : ℝ) / 2)) =
        (1 / 2 + b) / (1 / 2 - b) := by
      field_simp [hNpos.ne']
    rw [h1]
    field_simp [show (1 / 2 - b) ≠ 0 by linarith]
  have hlog_ca : Real.log c - Real.log a = -L := by linarith [hlog_ac]
  have hterm : ∀ x : Fin N,
      (twoLevelDist S b hN hS hb₀.le hb₁.le).prob x *
          (Real.log ((twoLevelDist S b hN hS hb₀.le hb₁.le).prob x) -
            Real.log ((twoLevelDist T b hN hT hb₀.le hb₁.le).prob x)) =
        if x ∈ S then (if x ∈ T then 0 else a * L) else (if x ∈ T then -(c * L) else 0) := by
    intro x
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
    · simp [twoLevelDist, twoLevelProb, hxS, hxT]
    · rw [twoLevelDist_prob_mem S b hN hS hb₀.le hb₁.le hxS,
        twoLevelDist_prob_notMem T b hN hT hb₀.le hb₁.le hxT]
      simp only [hxS, hxT, ↓reduceIte]
      change a * (Real.log a - Real.log c) = a * L
      rw [hlog_ac]
    · rw [twoLevelDist_prob_notMem S b hN hS hb₀.le hb₁.le hxS,
        twoLevelDist_prob_mem T b hN hT hb₀.le hb₁.le hxT]
      simp only [hxS, hxT, ↓reduceIte]
      change c * (Real.log c - Real.log a) = -(c * L)
      rw [hlog_ca]
      ring
    · simp [twoLevelDist, twoLevelProb, hxS, hxT]
  unfold kl
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  rw [← Finset.sum_add_sum_compl S fun x : Fin N =>
    if x ∈ S then (if x ∈ T then (0 : ℝ) else a * L) else (if x ∈ T then -(c * L) else 0)]
  have h1 : ∑ x ∈ S,
      (if x ∈ S then (if x ∈ T then (0 : ℝ) else a * L) else (if x ∈ T then -(c * L) else 0)) =
      ((S \ T).card : ℝ) * (a * L) := by
    have hrew : ∀ x ∈ S,
        (if x ∈ S then (if x ∈ T then (0 : ℝ) else a * L) else (if x ∈ T then -(c * L) else 0)) =
          if x ∈ T then 0 else a * L := fun x hx => by simp [hx]
    rw [Finset.sum_congr rfl hrew]
    have hrew2 : ∀ x ∈ S, (if x ∈ T then (0 : ℝ) else a * L) = if x ∉ T then a * L else 0 := by
      intro x _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew2, ← Finset.sum_filter, Finset.sdiff_eq_filter, Finset.sum_const,
      nsmul_eq_mul]
  have h2 : ∑ x ∈ Sᶜ,
      (if x ∈ S then (if x ∈ T then (0 : ℝ) else a * L) else (if x ∈ T then -(c * L) else 0)) =
      ((T \ S).card : ℝ) * (-(c * L)) := by
    have hrew : ∀ x ∈ Sᶜ,
        (if x ∈ S then (if x ∈ T then (0 : ℝ) else a * L) else (if x ∈ T then -(c * L) else 0)) =
          if x ∈ T then -(c * L) else 0 := fun x hx => by simp [Finset.mem_compl.mp hx]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    have hfilter : Sᶜ.filter (fun x : Fin N => x ∈ T) = T \ S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff]
      tauto
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  have hcardS : ((S \ T).card : ℝ) = (N : ℝ) / 2 - ((S ∩ T).card : ℝ) := by
    have h : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    have hcast : ((S \ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) := by exact_mod_cast h
    have hS' : (S.card : ℝ) = (N : ℝ) / 2 := by
      have : (S.card : ℝ) * 2 = (N : ℝ) := by exact_mod_cast hS
      linarith
    linarith
  have hcardT : ((T \ S).card : ℝ) = (N : ℝ) / 2 - ((S ∩ T).card : ℝ) := by
    have h : (T \ S).card + (S ∩ T).card = T.card := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter T S
    have hcast : ((T \ S).card : ℝ) + ((S ∩ T).card : ℝ) = (T.card : ℝ) := by exact_mod_cast h
    have hT' : (T.card : ℝ) = (N : ℝ) / 2 := by
      have : (T.card : ℝ) * 2 = (N : ℝ) := by exact_mod_cast hT
      linarith
    linarith
  rw [hcardS, hcardT]
  dsimp [a, c, L]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  field_simp [hNne, hNpos.ne']
  ring

/-- KL bound for two hard-instance distributions: Eq. (1) gives
`D_KL(D_S ‖ D_T) ≤ 16 b² / (3 (1 − 4 b²))`. -/
theorem twoLevelDist_kl_le {N : ℕ} (S T : Finset (Fin N)) (b : ℝ) (hN : 0 < N)
    (hS : S.card * 2 = N) (hT : T.card * 2 = N) (hb₀ : 0 < b) (hb₁ : b < 1 / 2)
    (hinter : |((S ∩ T).card : ℝ) - (N : ℝ) / 4| ≤ (N : ℝ) / 12) :
    kl (twoLevelDist S b hN hS hb₀.le hb₁.le) (twoLevelDist T b hN hT hb₀.le hb₁.le) ≤
      16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)) := by
  rw [twoLevelDist_kl_eq S T b hN hS hT hb₀ hb₁]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm : (N : ℝ) / 6 ≤ ((S ∩ T).card : ℝ) := by
    have h := (abs_le.mp hinter).1
    linarith
  have hfactor : (N : ℝ) / 2 - ((S ∩ T).card : ℝ) ≤ (N : ℝ) / 3 := by linarith
  have hL0 : 0 ≤ Real.log ((1 + 2 * b) / (1 - 2 * b)) := by
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith
  have h4b : 0 ≤ 4 * b / (N : ℝ) := by positivity
  have hstep1 : ((N : ℝ) / 2 - ((S ∩ T).card : ℝ)) * (4 * b / (N : ℝ)) *
      Real.log ((1 + 2 * b) / (1 - 2 * b)) ≤
      ((N : ℝ) / 3) * (4 * b / (N : ℝ)) * Real.log ((1 + 2 * b) / (1 - 2 * b)) := by
    have h1 : ((N : ℝ) / 2 - ((S ∩ T).card : ℝ)) * (4 * b / (N : ℝ)) ≤
        ((N : ℝ) / 3) * (4 * b / (N : ℝ)) := mul_le_mul_of_nonneg_right hfactor h4b
    exact mul_le_mul_of_nonneg_right h1 hL0
  have hlog : Real.log ((1 + 2 * b) / (1 - 2 * b)) ≤ 4 * b / (1 - 4 * b ^ 2) := by
    have h := log_one_add_div_one_sub_le (show 0 ≤ 2 * b by linarith) (show 2 * b < 1 by linarith)
    have heq : 2 * (2 * b) / (1 - (2 * b) ^ 2) = 4 * b / (1 - 4 * b ^ 2) := by ring
    rw [heq] at h
    exact h
  have hstep2 : ((N : ℝ) / 3) * (4 * b / (N : ℝ)) * Real.log ((1 + 2 * b) / (1 - 2 * b)) ≤
      ((N : ℝ) / 3) * (4 * b / (N : ℝ)) * (4 * b / (1 - 4 * b ^ 2)) := by
    have hpos : 0 ≤ ((N : ℝ) / 3) * (4 * b / (N : ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_left hlog hpos
  have hden : 1 - 4 * b ^ 2 ≠ 0 := by nlinarith
  calc
    ((N : ℝ) / 2 - ((S ∩ T).card : ℝ)) * (4 * b / (N : ℝ)) *
        Real.log ((1 + 2 * b) / (1 - 2 * b))
        ≤ ((N : ℝ) / 3) * (4 * b / (N : ℝ)) * Real.log ((1 + 2 * b) / (1 - 2 * b)) := hstep1
    _ ≤ ((N : ℝ) / 3) * (4 * b / (N : ℝ)) * (4 * b / (1 - 4 * b ^ 2)) := hstep2
    _ = 16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)) := by
      field_simp [hNpos.ne', hden]
      ring

/-- The hard-instance family of Theorem 16: `K` half-size subsets of `Fin N` whose pairwise
intersections stay within `N/4 ± N/12` (Eq. (1)). The existence of such a family is the paper's
Chernoff-plus-union-bound step and enters as an explicit hypothesis. -/
structure HalfFamily (N K : ℕ) where
  N_pos : 0 < N
  sets : Fin K → Finset (Fin N)
  card_two : ∀ i, (sets i).card * 2 = N
  inter_le : ∀ i j, i ≠ j → |(((sets i) ∩ (sets j)).card : ℝ) - (N : ℝ) / 4| ≤ (N : ℝ) / 12

namespace HalfFamily

/-- The two-level distribution `D_i` attached to the `i`-th set of the family. -/
noncomputable def dist {N K : ℕ} (F : HalfFamily N K) (i : Fin K) (b : ℝ)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) : FinDist (Fin N) :=
  twoLevelDist (F.sets i) b F.N_pos (F.card_two i) hb₀ hb₁

theorem dist_pos {N K : ℕ} (F : HalfFamily N K) (i : Fin K) {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1 / 2)
    (x : Fin N) : 0 < (F.dist i b hb₀ hb₁.le).prob x :=
  twoLevelDist_prob_pos (F.sets i) b F.N_pos (F.card_two i) hb₀ hb₁ x

/-- `Pr_{D_i}[E_i accepts] = 1/2 + b`. -/
theorem dist_self_expect {N K : ℕ} (F : HalfFamily N K) (i : Fin K) (b : ℝ) (hb₀ : 0 ≤ b)
    (hb₁ : b ≤ 1 / 2) :
    (F.dist i b hb₀ hb₁).expect (fun x => if x ∈ F.sets i then (1 : ℝ) else 0) = 1 / 2 + b := by
  rw [dist, twoLevelDist_expect_indicator_eq (F.sets i) (F.sets i) b F.N_pos (F.card_two i)
    (F.card_two i) hb₀ hb₁]
  have hself : ((F.sets i ∩ F.sets i).card : ℝ) = (N : ℝ) / 2 := by
    rw [Finset.inter_self]
    have h : ((F.sets i).card : ℝ) * 2 = (N : ℝ) := by exact_mod_cast F.card_two i
    linarith
  rw [hself]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr F.N_pos.ne'
  field_simp [hN]
  ring

/-- For `i ≠ j`, Eq. (1) gives `|Pr_{D_i}[E_j accepts] − 1/2| ≤ b/3`. -/
theorem dist_cross_expect {N K : ℕ} (F : HalfFamily N K) {i j : Fin K} (hij : i ≠ j) {b : ℝ}
    (hb₀ : 0 < b) (hb₁ : b ≤ 1 / 2) :
    |(F.dist i b hb₀.le hb₁).expect (fun x => if x ∈ F.sets j then (1 : ℝ) else 0) - 1 / 2| ≤
      b / 3 := by
  rw [dist, twoLevelDist_expect_indicator_eq (F.sets i) (F.sets j) b F.N_pos (F.card_two i)
    (F.card_two j) hb₀.le hb₁]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr F.N_pos
  have hrew : 1 / 2 + 4 * b * (((F.sets i ∩ F.sets j).card : ℝ) - (N : ℝ) / 4) / (N : ℝ) - 1 / 2 =
      4 * b * (((F.sets i ∩ F.sets j).card : ℝ) - (N : ℝ) / 4) / (N : ℝ) := by ring
  rw [hrew, abs_div, abs_of_pos hN, abs_mul, abs_of_pos (by linarith : 0 < 4 * b)]
  have hinter := F.inter_le i j hij
  have h1 : |((F.sets i ∩ F.sets j).card : ℝ) - (N : ℝ) / 4| ≤ (N : ℝ) / 12 := hinter
  have h2 : 4 * b * |((F.sets i ∩ F.sets j).card : ℝ) - (N : ℝ) / 4| ≤ 4 * b * ((N : ℝ) / 12) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  calc
    4 * b * |((F.sets i ∩ F.sets j).card : ℝ) - (N : ℝ) / 4| / (N : ℝ)
        ≤ 4 * b * ((N : ℝ) / 12) / (N : ℝ) := by gcongr
    _ = b / 3 := by
      field_simp [hN.ne']
      ring

/-- For `i ≠ j`, `D_KL(D_i ‖ D_j) ≤ 16 b² / (3 (1 − 4 b²))`. -/
theorem dist_kl_le {N K : ℕ} (F : HalfFamily N K) {i j : Fin K} (hij : i ≠ j) {b : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1 / 2) :
    kl (F.dist i b hb₀.le hb₁.le) (F.dist j b hb₀.le hb₁.le) ≤ 16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)) :=
  twoLevelDist_kl_le (F.sets i) (F.sets j) b F.N_pos (F.card_two i) (F.card_two j) hb₀ hb₁
    (F.inter_le i j hij)

end HalfFamily

/-- The hard-instance distribution with the repaired bias `b = 7ε/2` (`ε ≤ 1/14`). -/
noncomputable def famDist {N K : ℕ} (F : HalfFamily N K) (i : Fin K) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 14) : FinDist (Fin N) :=
  F.dist i (7 * ε / 2) (by positivity) (by linarith)

/-- The classifier induced by a shadow-tomography estimator: the first index whose estimate
exceeds the threshold `1/2 + 2b/3`. -/
noncomputable def thresholdIndex {K T N : ℕ} (hK : 0 < K) (b : ℝ)
    (est : (Fin T → Fin N) → Fin K → ℝ) (ω : Fin T → Fin N) : Fin K :=
  if h : ∃ j, est ω j > 1 / 2 + 2 * b / 3 then Classical.choose h else ⟨0, hK⟩

theorem thresholdIndex_spec {K T N : ℕ} (hK : 0 < K) (b : ℝ)
    (est : (Fin T → Fin N) → Fin K → ℝ) (ω : Fin T → Fin N)
    (h : ∃ j, est ω j > 1 / 2 + 2 * b / 3) :
    est ω (thresholdIndex hK b est ω) > 1 / 2 + 2 * b / 3 := by
  unfold thresholdIndex
  split_ifs with h'
  · exact Classical.choose_spec h'
  · exact absurd h h'

/-- Theorem 16 (p. 20), hard-instance form: with `Mfam + 1` hypotheses and the repaired bias
`b = 7ε/2`, any estimator that is within `ε` on all `Mfam + 1` measurements with probability at
least `2/3` under every `D_i` needs `T ≥ (9/(784 ε²)) · ((2/3) log Mfam − log 2)` samples. -/
theorem theorem16_hard_instance {N Mfam T : ℕ} (hM : 2 ≤ Mfam) (F : HalfFamily N (Mfam + 1))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 14)
    (est : (Fin T → Fin N) → Fin (Mfam + 1) → ℝ)
    (hest : ∀ i : Fin (Mfam + 1),
      (2 : ℝ) / 3 ≤ eventMass (records (famDist F i ε hε₀ hε₁) T)
        {ω | ∀ j, |est ω j - (famDist F i ε hε₀ hε₁).expect
            (fun x => if x ∈ F.sets j then (1 : ℝ) else 0)| ≤ ε}) :
    (9 / (784 * ε ^ 2)) * ((2 / 3) * Real.log (Mfam : ℝ) - Real.log 2) ≤ (T : ℝ) := by
  set b : ℝ := 7 * ε / 2
  have hbdef : b = 7 * ε / 2 := rfl
  have hb₀ : 0 < b := by positivity
  have hb₁ : b < 1 / 2 := by linarith
  let Ψ : (Fin T → Fin N) → Fin (Mfam + 1) := thresholdIndex (by omega) b est
  have hcls : ∀ i : Fin (Mfam + 1),
      eventMass (records (famDist F i ε hε₀ hε₁) T) {ω | Ψ ω ≠ i} ≤ 1 / 3 := by
    intro i
    have hsub : {ω | Ψ ω ≠ i} ⊆
        {ω | ¬ ∀ j, |est ω j - (famDist F i ε hε₀ hε₁).expect
            (fun x => if x ∈ F.sets j then (1 : ℝ) else 0)| ≤ ε} := by
      intro ω hω hgood
      apply hω
      have hex : ∃ j, est ω j > 1 / 2 + 2 * b / 3 := by
        refine ⟨i, ?_⟩
        have hself : (famDist F i ε hε₀ hε₁).expect
            (fun x => if x ∈ F.sets i then (1 : ℝ) else 0) = 1 / 2 + b :=
          F.dist_self_expect i b hb₀.le hb₁.le
        have hgood_i := hgood i
        have h1 : -ε ≤ est ω i - (famDist F i ε hε₀ hε₁).expect
            (fun x => if x ∈ F.sets i then (1 : ℝ) else 0) := (abs_le.mp hgood_i).1
        linarith
      have hspec : est ω (Ψ ω) > 1 / 2 + 2 * b / 3 := thresholdIndex_spec (by omega) b est ω hex
      by_contra hne
      have hgood_j := hgood (Ψ ω)
      have hcross : |(famDist F i ε hε₀ hε₁).expect
          (fun x => if x ∈ F.sets (Ψ ω) then (1 : ℝ) else 0) - 1 / 2| ≤ b / 3 :=
        F.dist_cross_expect (Ne.symm hne) hb₀ hb₁.le
      have h1 : (famDist F i ε hε₀ hε₁).expect
          (fun x => if x ∈ F.sets (Ψ ω) then (1 : ℝ) else 0) - 1 / 2 ≤ b / 3 :=
        (abs_le.mp hcross).2
      have h2 : est ω (Ψ ω) - (famDist F i ε hε₀ hε₁).expect
          (fun x => if x ∈ F.sets (Ψ ω) then (1 : ℝ) else 0) ≤ ε := (abs_le.mp hgood_j).2
      linarith
    calc
      eventMass (records (famDist F i ε hε₀ hε₁) T) {ω | Ψ ω ≠ i}
          ≤ eventMass (records (famDist F i ε hε₀ hε₁) T)
            {ω | ¬ ∀ j, |est ω j - (famDist F i ε hε₀ hε₁).expect
                (fun x => if x ∈ F.sets j then (1 : ℝ) else 0)| ≤ ε} := eventMass_mono _ hsub
      _ = 1 - eventMass (records (famDist F i ε hε₀ hε₁) T)
            {ω | ∀ j, |est ω j - (famDist F i ε hε₀ hε₁).expect
                (fun x => if x ∈ F.sets j then (1 : ℝ) else 0)| ≤ ε} :=
        eventMass_compl (records (famDist F i ε hε₀ hε₁) T)
          {ω | ∀ j, |est ω j - (famDist F i ε hε₀ hε₁).expect
              (fun x => if x ∈ F.sets j then (1 : ℝ) else 0)| ≤ ε}
      _ ≤ 1 / 3 := by linarith [hest i]
  have hpos : ∀ j ω, 0 < (records (famDist F j ε hε₀ hε₁) T).prob ω := by
    intro j ω
    show 0 < ∏ i : Fin T, (famDist F j ε hε₀ hε₁).prob (ω i)
    exact Finset.prod_pos fun i _ => F.dist_pos j hb₀.le hb₁ (ω i)
  have hkl : (∑ j : Fin Mfam, kl (records (famDist F j.succ ε hε₀ hε₁) T)
        (records (famDist F 0 ε hε₀ hε₁) T)) / (Mfam : ℝ) ≤
      (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) := by
    have hterm : ∀ j : Fin Mfam, kl (records (famDist F j.succ ε hε₀ hε₁) T)
        (records (famDist F 0 ε hε₀ hε₁) T) ≤ (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) := by
      intro j
      rw [kl_records (famDist F j.succ ε hε₀ hε₁) (famDist F 0 ε hε₀ hε₁)
        (fun x => F.dist_pos _ hb₀.le hb₁ x) (fun x => F.dist_pos _ hb₀.le hb₁ x) T]
      have hcross : kl (famDist F j.succ ε hε₀ hε₁) (famDist F 0 ε hε₀ hε₁) ≤
          16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)) :=
        F.dist_kl_le (Fin.succ_ne_zero j) hb₀ hb₁
      exact mul_le_mul_of_nonneg_left hcross (by positivity)
    calc
      (∑ j : Fin Mfam, kl (records (famDist F j.succ ε hε₀ hε₁) T)
          (records (famDist F 0 ε hε₀ hε₁) T)) / (Mfam : ℝ)
          ≤ (∑ _j : Fin Mfam, (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)))) / (Mfam : ℝ) := by
        have hsum : (∑ j : Fin Mfam, kl (records (famDist F j.succ ε hε₀ hε₁) T)
            (records (famDist F 0 ε hε₀ hε₁) T)) ≤
            (∑ _j : Fin Mfam, (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)))) :=
          Finset.sum_le_sum fun j _ => hterm j
        exact div_le_div_of_nonneg_right hsum (by positivity)
      _ = (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hMne : (Mfam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hMne]
  have hfac0 : 0 ≤ 16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)) :=
    div_nonneg (by positivity) (by nlinarith)
  have hα0 : 0 ≤ (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) :=
    mul_nonneg (by positivity) hfac0
  obtain ⟨j, hj⟩ := fano_standard_lower hM (fun j => records (famDist F j ε hε₀ hε₁) T) hpos
    (α := (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)))) hα0 hkl Ψ
  have herr : eventMass (records (famDist F j ε hε₀ hε₁) T) {ω | Ψ ω ≠ j} ≤ 1 / 3 := hcls j
  have hlogM : 0 < Real.log (Mfam : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Mfam))
  have hα : (2 / 3) * Real.log (Mfam : ℝ) - Real.log 2 ≤
      (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) := by
    have h1 : 1 - ((T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) + Real.log 2) /
        Real.log (Mfam : ℝ) ≤ 1 / 3 := le_trans hj herr
    have h2 : (2 / 3 : ℝ) ≤ ((T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) + Real.log 2) /
        Real.log (Mfam : ℝ) := by linarith
    have h3 := (le_div_iff₀ hlogM).mp h2
    linarith
  have hα' : (T : ℝ) * (16 * b ^ 2 / (3 * (1 - 4 * b ^ 2))) ≤ (T : ℝ) * (784 * ε ^ 2 / 9) := by
    have h1 : 16 * b ^ 2 / (3 * (1 - 4 * b ^ 2)) ≤ 784 * ε ^ 2 / 9 := by
      have hden : 3 / 4 ≤ 1 - 4 * b ^ 2 := by rw [hbdef]; nlinarith
      have hnum : 16 * b ^ 2 = 196 * ε ^ 2 := by rw [hbdef]; ring
      rw [hnum, div_le_div_iff₀ (by linarith : 0 < 3 * (1 - 4 * b ^ 2)) (by norm_num : (0 : ℝ) < 9)]
      nlinarith [hden, hε₀]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfin : (2 / 3) * Real.log (Mfam : ℝ) - Real.log 2 ≤ (T : ℝ) * (784 * ε ^ 2 / 9) :=
    le_trans hα hα'
  have hmul := mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ 9 / (784 * ε ^ 2))
  have hrhs : (9 / (784 * ε ^ 2)) * ((T : ℝ) * (784 * ε ^ 2 / 9)) = (T : ℝ) := by
    field_simp [hε₀.ne']
  linarith

/-- With `Mfam + 1 = ⌊(3/2)^N⌋₋` hypotheses, the Theorem 16 bound is at least
`(2/3) · N · log(3/2) − (7/3) · log 2`. -/
theorem theorem16_log_bound {N Mfam : ℕ} (hN : 4 ≤ N)
    (hK : Mfam + 1 = Nat.floor ((3 / 2 : ℝ) ^ N)) :
    (2 / 3 : ℝ) * (N : ℝ) * Real.log (3 / 2) - (7 / 3) * Real.log 2 ≤
      (2 / 3) * Real.log (Mfam : ℝ) - Real.log 2 := by
  have hpow : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ N := by
    have h : (3 / 2 : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hN
    have h4 : (3 / 2 : ℝ) ^ 4 = 81 / 16 := by norm_num
    linarith
  have hfloor : (3 / 2 : ℝ) ^ N - 1 < (Nat.floor ((3 / 2 : ℝ) ^ N) : ℝ) := by
    have h := Nat.lt_floor_add_one ((3 / 2 : ℝ) ^ N)
    linarith
  have hMfam : (3 / 2 : ℝ) ^ N / 4 ≤ (Mfam : ℝ) := by
    have hcast : (Mfam : ℝ) + 1 = (Nat.floor ((3 / 2 : ℝ) ^ N) : ℝ) := by exact_mod_cast hK
    linarith
  have hlog : Real.log ((3 / 2 : ℝ) ^ N / 4) ≤ Real.log (Mfam : ℝ) :=
    Real.log_le_log (by positivity) hMfam
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- The `K = ⌊(3/2)^N⌋₋` hypotheses of Theorem 16 fit inside `M` measurements whenever
`2^N ≤ M`. -/
theorem theorem16_hypotheses_le_measurements {N M : ℕ} (h : 2 ^ N ≤ M) :
    Nat.floor ((3 / 2 : ℝ) ^ N) ≤ M := by
  have h1 : (3 / 2 : ℝ) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have h2 : (Nat.floor ((3 / 2 : ℝ) ^ N) : ℝ) ≤ (3 / 2 : ℝ) ^ N := Nat.floor_le (by positivity)
  have h3 : (Nat.floor ((3 / 2 : ℝ) ^ N) : ℝ) ≤ (2 : ℝ) ^ N := le_trans h2 h1
  have h4 : ((2 : ℝ) ^ N) = ((2 ^ N : ℕ) : ℝ) := by norm_cast
  have h5 : ((2 ^ N : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
  have h6 : (Nat.floor ((3 / 2 : ℝ) ^ N) : ℝ) ≤ (M : ℝ) := by linarith
  exact_mod_cast h6

/-- Theorem 16 (p. 20) in the form used for the paper's `Ω(min{D, log M}/ε²)` bound: for any
`N` with `2^N ≤ M` (in particular `N = min{D, ⌊log₂ M⌋₋}`) and any Eq. (1) family on `Fin N` with
`Mfam + 1 = ⌊(3/2)^N⌋₋` hypotheses, `T ≥ (9/(784 ε²)) · ((2/3) N log(3/2) − (7/3) log 2)`. -/
theorem theorem16_copy_lower_bound {N Mfam T : ℕ} (hN : 4 ≤ N) (hM : 2 ≤ Mfam)
    (hK : Mfam + 1 = Nat.floor ((3 / 2 : ℝ) ^ N)) (F : HalfFamily N (Mfam + 1))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 14)
    (est : (Fin T → Fin N) → Fin (Mfam + 1) → ℝ)
    (hest : ∀ i : Fin (Mfam + 1),
      (2 : ℝ) / 3 ≤ eventMass (records (famDist F i ε hε₀ hε₁) T)
        {ω | ∀ j, |est ω j - (famDist F i ε hε₀ hε₁).expect
            (fun x => if x ∈ F.sets j then (1 : ℝ) else 0)| ≤ ε}) :
    (9 / (784 * ε ^ 2)) * ((2 / 3) * (N : ℝ) * Real.log (3 / 2) - (7 / 3) * Real.log 2) ≤
      (T : ℝ) := by
  have h1 := theorem16_hard_instance hM F hε₀ hε₁ est hest
  have h2 := theorem16_log_bound hN hK
  have h3 : (9 / (784 * ε ^ 2)) * ((2 / 3) * (N : ℝ) * Real.log (3 / 2) - (7 / 3) * Real.log 2) ≤
      (9 / (784 * ε ^ 2)) * ((2 / 3) * Real.log (Mfam : ℝ) - Real.log 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  exact le_trans h3 h1

end QatlibClassicalShadows.Papers.ShadowTomoAar18.ClassicalShadowBounds
