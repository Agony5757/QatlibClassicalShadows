/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Grouped measurement records and their cost

[HelsenWalter2023], Figure 1 and Equation (6). A block uses one circuit chosen by the setting
sampler and records a first measurement and subsequent measurements with that same circuit.
Settings and outcomes are realized values of the sampling operations. The pathwise counts
therefore also apply to independent fresh settings and conditionally independent shots.
-/

@[expose] public section

namespace Qatlib.Papers.ThriftyShadow22.MainResults

/-- A recorded first use of a setting followed by all outcomes of its reuse. -/
structure ShotBlock (Setting Outcome : Type*) where
  setting : Setting
  first : Outcome
  later : List Outcome

/-- Execute all shots of a circuit using the same setting and consecutive shot labels. -/
def shootBlock {S X : Type*} (extra : ℕ) (u : S) (observe : S → ℕ → X) : ShotBlock S X :=
  ⟨u, observe u 0, List.ofFn fun r : Fin extra => observe u (r.val + 1)⟩

/-- All outcomes in chronological order, retaining the common circuit of the block. -/
theorem shot_block_outcomes {S X : Type*} (e : ℕ) (u : S) (observe : S → ℕ → X) :
    let block := shootBlock e u observe
    block.first :: block.later = List.ofFn fun r : Fin (e + 1) => observe u r.val := by
  rw [List.ofFn_succ]
  rfl

/-- Draw one setting per batch and circuit label and execute the repeated shots. The shot
sampler may use all three labels for its randomness as well as the chosen setting. -/
def groupedShots {S X : Type*} (batches perBatch extra : ℕ) (draw : ℕ → ℕ → S)
    (observe : ℕ → ℕ → S → ℕ → X) : List (List (ShotBlock S X)) :=
  List.ofFn fun k : Fin batches =>
    List.ofFn fun j : Fin perBatch => shootBlock extra (draw k j) (observe k j)

/-- The stored settings are precisely the sampler's outputs, including coincident values
from separate calls. No deduplication of physically equal circuit descriptions occurs. -/
theorem grouped_shots_settings {S X : Type*} (k m e : ℕ) (draw : ℕ → ℕ → S)
    (observe : ℕ → ℕ → S → ℕ → X) :
    (groupedShots k m e draw observe).map (List.map ShotBlock.setting) =
      List.ofFn fun i : Fin k => List.ofFn fun j : Fin m => draw i j := by
  simp [groupedShots, List.map_ofFn, Function.comp_def, shootBlock]

/-- Count physical observations from the lengths of all recorded outcome lists. -/
def shotCount {S X : Type*} (trace : List (List (ShotBlock S X))) : ℕ :=
  (trace.map fun batch => (batch.map fun block => (block.first :: block.later).length).sum).sum

/-- Add the price of one fresh first use and one unit for each recorded later use. -/
noncomputable def runCost {S X : Type*} (α : ℝ) (trace : List (List (ShotBlock S X))) : ℝ :=
  (trace.map fun batch => (batch.map fun block => α + (block.later.length : ℝ)).sum).sum

/-- Compute the batch lengths, fresh setting count, observation count and total charge from
a concrete execution. The zero-extra case is ordinary shadow sampling. -/
theorem grouped_shots_accounting {S X : Type*} (k m e : ℕ) (α : ℝ) (draw : ℕ → ℕ → S)
    (observe : ℕ → ℕ → S → ℕ → X) :
    let trace := groupedShots k m e draw observe
    trace.length = k ∧ trace.map List.length = List.replicate k m ∧
      trace.flatten.length = k * m ∧ shotCount trace = k * m * (e + 1) ∧
      runCost α trace = (k : ℝ) * m * (α + e) := by
  simp [groupedShots, shotCount, runCost, shootBlock, List.map_ofFn, Function.comp_def,
    List.ofFn_const, List.sum_replicate, nsmul_eq_mul, mul_assoc]
  simp [mul_add]

/-- Form K batches of N/(KR) settings; positive inputs with KR dividing N give the source execution. -/
def thriftyRun {S X : Type*} (N K R : ℕ) (draw : ℕ → ℕ → S) (observe : ℕ → ℕ → S → ℕ → X) :=
  groupedShots K (N / (K * R)) (R - 1) draw observe

/-- Figure 1(b) and the fresh/reuse cost model for every admissible finite schedule. -/
def groupedCostSpec : Prop :=
  ∀ (S X : Type) (N K R : ℕ) (α : ℝ), 0 < N → 0 < K → 0 < R → K * R ∣ N → 1 ≤ α →
    ∀ (draw : ℕ → ℕ → S) (observe : ℕ → ℕ → S → ℕ → X),
      let trace := thriftyRun N K R draw observe
      0 < N / (K * R) ∧ trace.length = K ∧
        trace.map List.length = List.replicate K (N / (K * R)) ∧
        trace.flatten.length = N / R ∧ shotCount trace = N ∧
        runCost α trace = ((N / R : ℕ) : ℝ) * (α + R - 1)

/-- Recover N/R independent-setting slots and N shots by enumerating the actual output
records. The supplied settings may have any joint law. -/
theorem grouped_run_cost : groupedCostSpec := by
  intro S X N K R α hN hK hR hdiv _ draw observe
  rcases hdiv with ⟨m, rfl⟩
  have hm := (Nat.mul_pos_iff_of_pos_left (Nat.mul_pos hK hR)).mp hN
  have hKR := Nat.mul_pos hK hR
  have hcount : K * R * m / R = K * m := by
    rw [show K * R * m = R * (K * m) by ac_rfl, Nat.mul_div_cancel_left _ hR]
  have hcast : ((R - 1 : ℕ) : ℝ) = R - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R)]; simp
  simp only [thriftyRun, Nat.mul_div_cancel_left _ hKR, hcount]
  obtain ⟨batches, lengths, fresh, shots, cost⟩ :=
    grouped_shots_accounting K m (R - 1) α draw observe
  refine ⟨hm, batches, lengths, fresh, ?_, ?_⟩
  · rw [shots, Nat.sub_add_cancel (by omega : 1 ≤ R)]
    ac_rfl
  · rw [cost, hcast, Nat.cast_mul]
    ring

/-- Equation (6) expressed with the cost of the actual recorded run. The scalar V may be
any block variance; no confidence theorem or variance approximation is assumed. -/
theorem variance_over_generated {S X : Type} (N K R : ℕ) (α V : ℝ) (hN : 0 < N)
    (hK : 0 < K) (hR : 0 < R) (hdiv : K * R ∣ N) (hα : 1 ≤ α) (draw : ℕ → ℕ → S)
    (observe : ℕ → ℕ → S → ℕ → X) :
    let trace := thriftyRun N K R draw observe
    V / trace.flatten.length = (α + R - 1) / runCost α trace * V := by
  obtain ⟨hm, _, _, fresh, _, cost⟩ := grouped_run_cost S X N K R α hN hK hR hdiv hα draw observe
  have hRle : R ≤ N := Nat.le_of_dvd hN (dvd_trans (dvd_mul_left R K) hdiv)
  have hM : (0 : ℝ) < ((N / R : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hRle hR
  have hrReal : (0 : ℝ) < R := by exact_mod_cast hR
  have hden : 0 < α + (R : ℝ) - 1 := by linarith
  dsimp only
  rw [fresh, cost]
  field_simp

/-- The fixed-cost rewriting of the block variance per fresh setting in Equation (6). -/
def varianceBudgetSpec : Prop :=
  ∀ (S X : Type) (N K R : ℕ) (α V : ℝ), 0 < N → 0 < K → 0 < R → K * R ∣ N → 1 ≤ α →
    ∀ (draw : ℕ → ℕ → S) (observe : ℕ → ℕ → S → ℕ → X),
      let trace := thriftyRun N K R draw observe
      V / trace.flatten.length = (α + R - 1) / runCost α trace * V

/-- The fixed-cost variance identity holds for the trace returned by the protocol. -/
theorem variance_budget_identity : varianceBudgetSpec := by
  intro S X N K R α V hN hK hR hdiv hα draw observe
  exact variance_over_generated N K R α V hN hK hR hdiv hα draw observe

/-- Maximal reuse at fixed N and K is equivalent to using exactly one circuit per batch. -/
theorem single_circuit_per_batch {N K R : ℕ} (hN : 0 < N) (hK : 0 < K) (hR : 0 < R)
    (hdiv : K * R ∣ N) : R ≤ N / K ∧ (R = N / K ↔ N / (K * R) = 1) := by
  rcases hdiv with ⟨m, rfl⟩
  have hm := (Nat.mul_pos_iff_of_pos_left (Nat.mul_pos hK hR)).mp hN
  have htotal : K * R * m / K = R * m := by rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hK]
  rw [htotal, Nat.mul_div_cancel_left _ (Nat.mul_pos hK hR)]
  refine ⟨by simpa using Nat.mul_le_mul_left R hm, ?_⟩
  constructor
  · intro heq
    by_contra! h
    have htwo : 2 ≤ m := by omega
    have hh := Nat.mul_le_mul_left R htwo
    omega
  · rintro rfl
    simp

/-- At fixed cost C and batch count K, an integer reuse count is feasible exactly when
a positive integer number of fresh settings per batch meets the execution budget. -/
theorem fixed_cost_feasibility {S X : Type} (α C : ℝ) (K R : ℕ)
    (hα : 1 ≤ α) (hK : 0 < K) (hR : 0 < R) (draw : ℕ → ℕ → S)
    (observe : ℕ → ℕ → S → ℕ → X) :
    (∃ N : ℕ, 0 < N ∧ K * R ∣ N ∧ runCost α (thriftyRun N K R draw observe) = C) ↔
      ∃ m : ℕ, 0 < m ∧ (K : ℝ) * m * (α + R - 1) = C := by
  constructor
  · rintro ⟨_, hN, ⟨m, rfl⟩, hcost⟩
    have hm := (Nat.mul_pos_iff_of_pos_left (Nat.mul_pos hK hR)).mp hN
    have hc := (grouped_run_cost S X (K * R * m) K R α hN hK hR
      (dvd_mul_right _ _) hα draw observe).2.2.2.2.2
    rw [hc, show K * R * m = R * (K * m) by ac_rfl, Nat.mul_div_cancel_left _ hR,
      Nat.cast_mul] at hcost
    exact ⟨m, hm, hcost⟩
  · rintro ⟨m, hm, hc⟩
    have hN := Nat.mul_pos (Nat.mul_pos hK hR) hm
    refine ⟨K * R * m, hN, dvd_mul_right _ _, ?_⟩
    rw [(grouped_run_cost S X (K * R * m) K R α hN hK hR (dvd_mul_right _ _)
      hα draw observe).2.2.2.2.2, show K * R * m = R * (K * m) by ac_rfl,
      Nat.mul_div_cancel_left _ hR, Nat.cast_mul]
    exact hc

end Qatlib.Papers.ThriftyShadow22.MainResults
