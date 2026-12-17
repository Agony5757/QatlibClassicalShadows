/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomoAar18.AmplifiedTests
public import QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gentle search: Lemma 15 of *Shadow Tomography of Quantum States*

This module formalizes Lemma 15 (Section 4, pp. 14–15) of [ShadowTomoAar18] (`1711.01053v2`,
Scott Aaronson): given `M = 2^L` known two-outcome measurements with acceptance probabilities
`acc`, if some measurement accepts with probability at least `c`, a binary search driven by the
Quantum OR Bound subroutine finds an index `j` with `acc j ≥ c − ε` using
`O(log⁴ M (log log M + log(1/δ))/ε²)` copies.

* **Part 1 (oracle-driven binary search)**: `gentleSearch` halves the candidate interval, and
  `gentleSearch_correct` proves the slack invariant `acc j ≥ c − L α` after `L` levels, where each
  oracle answer may only certify the degraded threshold `c − (k + 1) α` (the promise of the
  subroutine can be violated, as noted on p. 15).
* **Part 2 (failure probability)**: with `L` independent oracle calls each failing with probability
  at most `β`, the union bound gives failure probability at most `L β`; the instantiation
  `α = ε/L`, `β = δ/L` yields `acc j ≥ c − ε` with probability at least `1 − δ`.
* **Part 3 (copy budget)**: `L` levels of the Lemma 14 subroutine with gap `α = ε/L` and failure
  `β = δ/L` cost at most `L · (2 log(L/δ)/(1/8 − τ)² + 1) · (4 L³ log 2/ε² + 1)` copies for the
  threshold parameter `τ = (1/8 + 4/M)/2`, i.e. `O(log⁴ M (log log M + log(1/δ))/ε²)`.

The Quantum OR Bound subroutine itself is Lemma 14, formalized in
`QatlibClassicalShadows.Papers.ShadowTomoAar18.AmplifiedTests`; here its per-level behaviour enters
as the explicit oracle hypothesis of `gentleSearch_correct`.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace QatlibClassicalShadows.Papers.ShadowTomoAar18.GentleSearch

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence
open QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound
open scoped BigOperators Classical

/-! ### Part 1: oracle-driven binary search -/

/-- Oracle-driven binary search over `[lo, lo + len)`: at each level the oracle `test lo mid`
answers whether the left half `[lo, mid)` contains an index above the current threshold. -/
def gentleSearch (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | lo, len =>
    if _ : len ≤ 1 then lo
    else if test lo (lo + len / 2) then gentleSearch test lo (len / 2)
    else gentleSearch test (lo + len / 2) (len - len / 2)
termination_by _ len => len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by omega)
  · omega

/-- Slack invariant of the binary search: if the interval `[lo, lo + 2^j)` contains an index with
acceptance at least `c − (L − j) α`, and the oracle answers correctly at every level, then the
returned index has acceptance at least `c − L α`. -/
theorem gentleSearch_correct {L j : ℕ} (hj : j ≤ L) (acc : ℕ → ℝ) (c α : ℝ) (hα : 0 < α)
    (test : ℕ → ℕ → Bool)
    (horacle : ∀ (k lo : ℕ), k < L → lo + 2 ^ (L - k) ≤ 2 ^ L →
      (test lo (lo + 2 ^ (L - k - 1)) = true →
        ∃ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) ∧ c - ((k : ℝ) + 1) * α ≤ acc i) ∧
      (test lo (lo + 2 ^ (L - k - 1)) = false →
        ∀ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) → acc i ≤ c - ((k : ℝ) + 1) * α))
    (lo : ℕ) (hlo : lo + 2 ^ j ≤ 2 ^ L)
    (hwit : ∃ i, lo ≤ i ∧ i < lo + 2 ^ j ∧ c - ((L - j : ℕ) : ℝ) * α ≤ acc i) :
    c - (L : ℝ) * α ≤ acc (gentleSearch test lo (2 ^ j)) := by
  induction j generalizing lo with
  | zero =>
    have hlen : 2 ^ (0 : ℕ) = 1 := by norm_num
    rw [hlen] at hwit ⊢
    have hstep : gentleSearch test lo 1 = lo := by
      rw [gentleSearch]
      simp
    rw [hstep]
    rcases hwit with ⟨i, hi₁, hi₂, hi₃⟩
    have hieq : i = lo := by omega
    rw [hieq] at hi₃
    have hsub : ((L - 0 : ℕ) : ℝ) = (L : ℝ) := by simp
    rw [hsub] at hi₃
    exact hi₃
  | succ j ih =>
    have hgt : ¬ (2 ^ (j + 1) ≤ 1) := by
      have h2 : 2 ≤ 2 ^ (j + 1) := by
        rw [pow_succ]
        omega
      omega
    have hhalf : 2 ^ (j + 1) / 2 = 2 ^ j := by
      rw [pow_succ]
      omega
    have hstep : gentleSearch test lo (2 ^ (j + 1)) =
        if test lo (lo + 2 ^ j) then gentleSearch test lo (2 ^ j)
        else gentleSearch test (lo + 2 ^ j) (2 ^ j) := by
      rw [gentleSearch]
      simp only [hgt, ↓reduceDIte, hhalf]
      have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
        rw [pow_succ]
        omega
      rw [hsub]
    rw [hstep]
    have hk : L - (j + 1) < L := by omega
    have hkoracle := horacle (L - (j + 1)) lo hk (by
      have : lo + 2 ^ (L - (L - (j + 1))) = lo + 2 ^ (j + 1) := by
        have : L - (L - (j + 1)) = j + 1 := by omega
        rw [this]
      rw [this]
      exact hlo)
    have hk1 : 2 ^ (L - (L - (j + 1)) - 1) = 2 ^ j := by
      have : L - (L - (j + 1)) - 1 = j := by omega
      rw [this]
    rw [hk1] at hkoracle
    have hkj : ((L - (j + 1) : ℕ) : ℝ) + 1 = ((L - j : ℕ) : ℝ) := by
      have : L - j = L - (j + 1) + 1 := by omega
      have hcast : ((L - j : ℕ) : ℝ) = ((L - (j + 1) : ℕ) : ℝ) + 1 := by
        have h2 : (L - j : ℕ) = (L - (j + 1) : ℕ) + 1 := this
        exact_mod_cast h2
      linarith
    split_ifs with htest
    · rcases hkoracle.1 htest with ⟨i, hi₁, hi₂, hi₃⟩
      have hi₃' : c - ((L - j : ℕ) : ℝ) * α ≤ acc i := by
        have : c - (((L - (j + 1) : ℕ) : ℝ) + 1) * α ≤ acc i := hi₃
        rw [hkj] at this
        exact this
      exact ih (by omega) lo (by
        have : lo + 2 ^ j ≤ lo + 2 ^ (j + 1) := by
          have : 2 ^ j ≤ 2 ^ (j + 1) := by
            rw [pow_succ]
            omega
          omega
        omega) ⟨i, hi₁, hi₂, hi₃'⟩
    · rcases hwit with ⟨i₀, hi₀₁, hi₀₂, hi₀₃⟩
      have htestf : test lo (lo + 2 ^ j) = false := Bool.eq_false_iff.mpr htest
      have hnotleft : ¬ (lo ≤ i₀ ∧ i₀ < lo + 2 ^ j) := by
        intro hleft
        have hbound := hkoracle.2 htestf i₀ hleft
        have hstrict : c - ((L - j : ℕ) : ℝ) * α < c - ((L - (j + 1) : ℕ) : ℝ) * α := by
          have hkj' : ((L - j : ℕ) : ℝ) = ((L - (j + 1) : ℕ) : ℝ) + 1 := by
            rw [show L - j = L - (j + 1) + 1 by omega]
            push_cast
            ring
          rw [hkj']
          nlinarith
        linarith
      have hi₀_right : lo + 2 ^ j ≤ i₀ ∧ i₀ < lo + 2 ^ j + 2 ^ j := by
        have hsum : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
          rw [pow_succ]
          omega
        omega
      have hi₀₃' : c - ((L - j : ℕ) : ℝ) * α ≤ acc i₀ := by
        have hstrict : c - ((L - j : ℕ) : ℝ) * α ≤ c - ((L - (j + 1) : ℕ) : ℝ) * α := by
          have hkj' : ((L - j : ℕ) : ℝ) = ((L - (j + 1) : ℕ) : ℝ) + 1 := by
            rw [show L - j = L - (j + 1) + 1 by omega]
            push_cast
            ring
          rw [hkj']
          nlinarith
        linarith
      exact ih (by omega) (lo + 2 ^ j) (by omega) ⟨i₀, hi₀_right.1, hi₀_right.2, hi₀₃'⟩

/-- Lemma 15 at the deterministic level: with `M = 2^L` measurements, a correct oracle at every
level, and some measurement accepting with probability at least `c`, the binary search returns an
index `j` with `acc j ≥ c − L α`. -/
theorem lemma15_deterministic {L : ℕ} (acc : ℕ → ℝ) (c α : ℝ) (hα : 0 < α)
    (test : ℕ → ℕ → Bool)
    (horacle : ∀ (k lo : ℕ), k < L → lo + 2 ^ (L - k) ≤ 2 ^ L →
      (test lo (lo + 2 ^ (L - k - 1)) = true →
        ∃ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) ∧ c - ((k : ℝ) + 1) * α ≤ acc i) ∧
      (test lo (lo + 2 ^ (L - k - 1)) = false →
        ∀ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) → acc i ≤ c - ((k : ℝ) + 1) * α))
    (hwit : ∃ i < 2 ^ L, c ≤ acc i) :
    c - (L : ℝ) * α ≤ acc (gentleSearch test 0 (2 ^ L)) := by
  rcases hwit with ⟨i, hi, hiacc⟩
  have hwit' : ∃ i, 0 ≤ i ∧ i < 0 + 2 ^ L ∧ c - ((L - L : ℕ) : ℝ) * α ≤ acc i := by
    refine ⟨i, by omega, by omega, ?_⟩
    have hsub : ((L - L : ℕ) : ℝ) = 0 := by simp
    rw [hsub]
    linarith
  exact gentleSearch_correct (le_refl L) acc c α hα test horacle 0 (by omega) hwit'

/-! ### Part 2: failure probability of `L` oracle calls -/

/-- Bernoulli law on `Bool` in which `true` (success) has mass `1 − p` and `false` has mass `p`. -/
noncomputable def successLaw (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : FinDist Bool where
  prob b := if b then 1 - p else p
  nonneg := by
    intro b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hp₀
    · simp only [↓reduceIte]
      linarith
  sum_one := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

/-- Union bound for `eventMass`: the mass of `∃ k, E k ω` is at most the sum of the masses of
`E k ω`. -/
theorem eventMass_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : FinDist Ω)
    (E : ι → Ω → Prop) :
    eventMass p (fun ω => ∃ k, E k ω) ≤ ∑ k, eventMass p (fun ω => E k ω) := by
  unfold eventMass
  calc
    (∑ ω : Ω, if (∃ k, E k ω) then p.prob ω else 0)
        ≤ ∑ ω : Ω, ∑ k : ι, (if E k ω then p.prob ω else 0) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∃ k, E k ω
      · rcases h with ⟨k, hk⟩
        have hnn : ∀ k' ∈ (Finset.univ : Finset ι), 0 ≤ (if E k' ω then p.prob ω else 0) := by
          intro k' _
          split_ifs
          · exact p.nonneg ω
          · exact le_rfl
        have hsingle : (if E k ω then p.prob ω else 0) ≤
            ∑ k' : ι, (if E k' ω then p.prob ω else 0) :=
          Finset.single_le_sum hnn (Finset.mem_univ k)
        simp only [h, ↓reduceIte, hk]
        linarith
      · simp only [h, ↓reduceIte]
        refine Finset.sum_nonneg fun k' _ => ?_
        split_ifs
        · exact p.nonneg ω
        · exact le_rfl
    _ = ∑ k : ι, ∑ ω : Ω, (if E k ω then p.prob ω else 0) := by rw [Finset.sum_comm]

/-- Each coordinate of `L` independent oracle calls fails with probability `p`. -/
theorem successLaw_coord_fail {L : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : Fin L) :
    eventMass (records (successLaw p hp₀ hp₁) L) {ω | ω k = false} = p := by
  have h1 : eventMass (records (successLaw p hp₀ hp₁) L) {ω | ω k = false} =
      ∑ ω : Fin L → Bool,
        (records (successLaw p hp₀ hp₁) L).prob ω * (if ω k = false then (1 : ℝ) else 0) := by
    unfold eventMass
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω k = false
    · have hm : ω ∈ {ω | ω k = false} := h
      simp only [hm, h, ↓reduceIte]
      ring
    · have hm : ω ∉ {ω | ω k = false} := h
      simp only [hm, h, ↓reduceIte]
      ring
  rw [h1]
  have h2 : ∑ ω : Fin L → Bool,
      (records (successLaw p hp₀ hp₁) L).prob ω * (if ω k = false then (1 : ℝ) else 0) =
      ∑ x : Bool, (successLaw p hp₀ hp₁).prob x * (if x = false then (1 : ℝ) else 0) :=
    (successLaw p hp₀ hp₁).expect_coord k fun x => if x = false then (1 : ℝ) else 0
  rw [h2, Fintype.sum_bool]
  simp [successLaw]

/-- Union bound for `L` independent oracle calls: the probability that at least one call fails is at
most `L p`. -/
theorem successLaw_exists_fail_le {L : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    eventMass (records (successLaw p hp₀ hp₁) L) {ω | ∃ k, ω k = false} ≤ (L : ℝ) * p := by
  have hunion : eventMass (records (successLaw p hp₀ hp₁) L) {ω | ∃ k, ω k = false} ≤
      ∑ k : Fin L, eventMass (records (successLaw p hp₀ hp₁) L) {ω | ω k = false} :=
    eventMass_exists_le (records (successLaw p hp₀ hp₁) L)
      (fun (k : Fin L) (ω : Fin L → Bool) => ω k = false)
  calc
    eventMass (records (successLaw p hp₀ hp₁) L) {ω | ∃ k, ω k = false}
        ≤ ∑ k : Fin L, eventMass (records (successLaw p hp₀ hp₁) L) {ω | ω k = false} := hunion
    _ = (L : ℝ) * p := by
      simp only [successLaw_coord_fail hp₀ hp₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

/-- Lemma 15 (Gentle Search, pp. 14–15): with `M = 2^L` measurements, `L` independent oracle calls
each failing with probability at most `β`, and an oracle that is correct at every level whenever
all calls succeed, the binary search returns an index `j` with `acc j ≥ c − L α` except with
probability at most `L β`. -/
theorem lemma15_gentle_search {L : ℕ} (acc : ℕ → ℝ) (c α β : ℝ) (hα : 0 < α) (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (oracle : (Fin L → Bool) → ℕ → ℕ → Bool)
    (horacle : ∀ ω : Fin L → Bool, (∀ k, ω k = true) → ∀ (k lo : ℕ), k < L → lo + 2 ^ (L - k) ≤ 2 ^ L →
      (oracle ω lo (lo + 2 ^ (L - k - 1)) = true →
        ∃ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) ∧ c - ((k : ℝ) + 1) * α ≤ acc i) ∧
      (oracle ω lo (lo + 2 ^ (L - k - 1)) = false →
        ∀ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) → acc i ≤ c - ((k : ℝ) + 1) * α))
    (hwit : ∃ i < 2 ^ L, c ≤ acc i) :
    eventMass (records (successLaw β hβ₀ hβ₁) L)
      {ω | ¬ (c - (L : ℝ) * α ≤ acc (gentleSearch (oracle ω) 0 (2 ^ L)))} ≤ (L : ℝ) * β := by
  have hsub : {ω | ¬ (c - (L : ℝ) * α ≤ acc (gentleSearch (oracle ω) 0 (2 ^ L)))} ⊆
      {ω | ∃ k, ω k = false} := by
    intro ω hω
    by_contra hall
    have hgood : ∀ k, ω k = true := fun k => by
      cases h : ω k
      · exact absurd ⟨k, h⟩ hall
      · rfl
    exact hω (lemma15_deterministic acc c α hα (oracle ω) (horacle ω hgood) hwit)
  exact le_trans (eventMass_mono _ hsub) (successLaw_exists_fail_le hβ₀ hβ₁)

/-- Lemma 15 with the paper's parameters `α = ε/L` and `β = δ/L`: the search returns an index `j`
with `acc j ≥ c − ε` with probability at least `1 − δ`. -/
theorem lemma15_gentle_search_eps {L : ℕ} (hL : 1 ≤ L) (acc : ℕ → ℝ) (c ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδL : δ ≤ (L : ℝ))
    (oracle : (Fin L → Bool) → ℕ → ℕ → Bool)
    (horacle : ∀ ω : Fin L → Bool, (∀ k, ω k = true) → ∀ (k lo : ℕ), k < L → lo + 2 ^ (L - k) ≤ 2 ^ L →
      (oracle ω lo (lo + 2 ^ (L - k - 1)) = true →
        ∃ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) ∧
          c - ((k : ℝ) + 1) * (ε / (L : ℝ)) ≤ acc i) ∧
      (oracle ω lo (lo + 2 ^ (L - k - 1)) = false →
        ∀ i, lo ≤ i ∧ i < lo + 2 ^ (L - k - 1) →
          acc i ≤ c - ((k : ℝ) + 1) * (ε / (L : ℝ))))
    (hwit : ∃ i < 2 ^ L, c ≤ acc i) :
    eventMass (records (successLaw (δ / (L : ℝ)) (by positivity) (by
        have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
        exact div_le_one_of_le₀ hδL hLpos.le)) L)
      {ω | ¬ (c - ε ≤ acc (gentleSearch (oracle ω) 0 (2 ^ L)))} ≤ δ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hβ₀ : 0 ≤ δ / (L : ℝ) := by positivity
  have hβ₁ : δ / (L : ℝ) ≤ 1 := div_le_one_of_le₀ hδL hLpos.le
  have hmain := lemma15_gentle_search acc c (ε / (L : ℝ)) (δ / (L : ℝ)) (by positivity) hβ₀ hβ₁
    oracle horacle hwit
  have hset : {ω | ¬ (c - ε ≤ acc (gentleSearch (oracle ω) 0 (2 ^ L)))} =
      {ω | ¬ (c - (L : ℝ) * (ε / (L : ℝ)) ≤ acc (gentleSearch (oracle ω) 0 (2 ^ L)))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have : (L : ℝ) * (ε / (L : ℝ)) = ε := by field_simp [hLpos.ne']
    rw [this]
  rw [hset]
  have hbound : (L : ℝ) * (δ / (L : ℝ)) = δ := by field_simp [hLpos.ne']
  linarith

/-! ### Part 3: copy budget (p. 15) -/

/-- Copy budget of Lemma 15: `L` levels of the Lemma 14 subroutine with gap `α = ε/L` and failure
`β = δ/L` cost at most
`L · (2 log(L/δ)/(1/8 − τ)² + 1) · (4 L³ log 2/ε² + 1)` copies. -/
theorem lemma15_copy_budget {L : ℕ} (hL : 1 ≤ L) {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδL : δ ≤ (L : ℝ)) (hτ : τ < 1 / 8) :
    ((L * ⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ *
      ⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℕ) : ℝ) ≤
      (L : ℝ) * (2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2 + 1) *
        (4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hR0 : 0 ≤ 2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2 := by
    have hLδ : (1 : ℝ) ≤ (L : ℝ) / δ := by
      rw [one_le_div hδ]
      linarith
    have : 0 ≤ Real.log ((L : ℝ) / δ) := Real.log_nonneg hLδ
    positivity
  have hℓ0 : 0 ≤ 4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2 := by
    have : 0 ≤ Real.log ((2 : ℝ) ^ L) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
      exact this)
    positivity
  have hR : (⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ : ℝ) ≤
      2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2 + 1 := by
    have h := Nat.ceil_lt_add_one hR0
    linarith
  have hℓ : (⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℝ) ≤
      4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1 := by
    have h := Nat.ceil_lt_add_one hℓ0
    have heq : 4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2 =
        4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 := by
      rw [Real.log_pow]
      field_simp [hLpos.ne', hε.ne']
    linarith
  have hcast : ((L * ⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ *
      ⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℕ) : ℝ) =
      (L : ℝ) * (⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ : ℝ) *
        (⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℝ) := by norm_cast
  rw [hcast]
  have hmul : (L : ℝ) * (⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ : ℝ) *
      (⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℝ) ≤
      (L : ℝ) * (2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2 + 1) *
        (4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1) := by
    have h1 : (⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ : ℝ) *
        (⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℝ) ≤
        (2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2 + 1) *
          (4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1) :=
      mul_le_mul hR hℓ (by positivity) (by linarith)
    calc
      (L : ℝ) * (⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ : ℝ) *
          (⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℝ)
          = (L : ℝ) * ((⌈2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2⌉₊ : ℝ) *
              (⌈4 * Real.log ((2 : ℝ) ^ L) / (ε / (L : ℝ)) ^ 2⌉₊ : ℝ)) := by ring
      _ ≤ (L : ℝ) * ((2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2 + 1) *
            (4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left h1 hLpos.le
      _ = (L : ℝ) * (2 * Real.log ((L : ℝ) / δ) / (1 / 8 - τ) ^ 2 + 1) *
            (4 * (L : ℝ) ^ 3 * Real.log 2 / ε ^ 2 + 1) := by ring
  exact hmul

end QatlibClassicalShadows.Papers.ShadowTomoAar18.GentleSearch
