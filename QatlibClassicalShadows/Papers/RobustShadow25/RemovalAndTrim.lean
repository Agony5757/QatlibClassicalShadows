/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite conditioning and rank trimming

[RobustShadow25], Algorithm 1 and Definitions 6.4 and 6.6, Lemma 6.8.
A weighted Hölder bound gives the bias after removing a finite event and
renormalizing its complement. Rank trimming removes a specified count from
each end of the sorted record. Strict value thresholds can empty tied records.
-/

@[expose] public section

namespace Qatlib.Papers.RobustShadow25.RemovalAndTrim

open scoped BigOperators NNReal
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Total mass of the removed outcomes. -/
def removedMass (p : FinDist X) (removed : Finset X) : ℝ :=
  ∑ i ∈ removed, p.prob i

/-- Expectation after conditioning on the complement of the removed outcomes. -/
noncomputable def retainedMean (p : FinDist X) (score : X → ℝ) (removed : Finset X) : ℝ :=
  (∑ i ∈ Finset.univ \ removed, p.prob i * score i) / (1 - removedMass p removed)

/-- The finite population central absolute moment of real order `h`. -/
noncomputable def centralMoment (p : FinDist X) (score : X → ℝ) (h : ℝ) : ℝ :=
  ∑ i, p.prob i * |score i - p.expect score| ^ h

/-- Event removal changes the mean by at most the weighted Hölder bound divided by the
retained mass. This is the finite population estimate underlying Lemma 6.8. -/
theorem removal_mean_bound (p : FinDist X) (score : X → ℝ) (removed : Finset X)
    (h : ℝ) (hh : 1 ≤ h) (hretained : removedMass p removed < 1) :
    |retainedMean p score removed - p.expect score| ≤
      (removedMass p removed ^ (1 - h⁻¹) * centralMoment p score h ^ h⁻¹) /
        (1 - removedMass p removed) := by
  let μ := p.expect score
  have hden : 0 < 1 - removedMass p removed := sub_pos.mpr hretained
  have hsplit :
      (∑ i ∈ Finset.univ \ removed, p.prob i * score i) =
        μ - ∑ i ∈ removed, p.prob i * score i := by
    exact Finset.sum_sdiff_eq_sub (Finset.subset_univ removed)
  have heq :
      retainedMean p score removed - μ =
        -(∑ i ∈ removed, p.prob i * (score i - μ)) / (1 - removedMass p removed) := by
    unfold retainedMean
    rw [hsplit]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold removedMass at hden ⊢
    field_simp
    ring
  have hholder :
      (∑ i ∈ removed, p.prob i * |score i - μ|) ≤
        removedMass p removed ^ (1 - h⁻¹) *
          (∑ i ∈ removed, p.prob i * |score i - μ| ^ h) ^ h⁻¹ := by
    exact Real.inner_le_weight_mul_Lp_of_nonneg removed hh p.prob
      (fun i => |score i - μ|) p.nonneg (fun i => abs_nonneg (score i - μ))
  have hn (i : X) : 0 ≤ p.prob i * |score i - μ| ^ h :=
    mul_nonneg (p.nonneg i) (Real.rpow_nonneg (abs_nonneg _) _)
  have hmoment :
      (∑ i ∈ removed, p.prob i * |score i - μ| ^ h) ≤ centralMoment p score h := by
    change _ ≤ ∑ i, p.prob i * |score i - μ| ^ h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)
  calc
    _ = |∑ i ∈ removed, p.prob i * (score i - μ)| / (1 - removedMass p removed) := by
      change |retainedMean p score removed - μ| = _
      rw [heq, abs_div, abs_neg, abs_of_pos hden]
    _ ≤ (∑ i ∈ removed, p.prob i * |score i - μ|) / (1 - removedMass p removed) := by
      apply div_le_div_of_nonneg_right _ hden.le
      simpa only [abs_mul, abs_of_nonneg (p.nonneg _)] using
        (Finset.abs_sum_le_sum_abs (fun i => p.prob i * (score i - μ)) removed)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hden.le
      refine hholder.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ?_ _))
      · exact Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => hn i)) hmoment
          (inv_nonneg.mpr ((zero_le_one : (0 : ℝ) ≤ 1).trans hh))
      · exact Finset.sum_nonneg (fun i _ => p.nonneg i)

/-- With retained mass at least one half, the finite normalized-moment bound has coefficient two. -/
theorem unit_moment_removal (p : FinDist X) (score : X → ℝ) (removed : Finset X)
    (h : ℝ) (hh : 1 ≤ h) (hmass : removedMass p removed ≤ 1 / 2)
    (hmoment : centralMoment p score h ≤ 1) :
    |retainedMean p score removed - p.expect score| ≤
      2 * removedMass p removed ^ (1 - h⁻¹) := by
  refine (removal_mean_bound p score removed h hh (by linarith)).trans ?_
  have hn : 0 ≤ centralMoment p score h := by
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (p.nonneg i)
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hh0 : 0 ≤ h⁻¹ := inv_nonneg.mpr ((zero_le_one : (0 : ℝ) ≤ 1).trans hh)
  have hroot : centralMoment p score h ^ h⁻¹ ≤ 1 := by
    simpa using Real.rpow_le_rpow hn hmoment hh0
  have hp : 0 ≤ removedMass p removed ^ (1 - h⁻¹) :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => p.nonneg i)) _
  apply (div_le_iff₀ (by linarith : 0 < 1 - removedMass p removed)).mpr
  have hfirst := mul_le_mul_of_nonneg_left hroot hp
  have hsecond := mul_nonneg hp (show 0 ≤ 1 - 2 * removedMass p removed by linarith)
  nlinarith only [hfirst, hsecond]

/-- Trims an integer number of ranks symmetrically, retaining ties at the boundary by rank. -/
def trimRanks {α : Type} [LinearOrder α] (xs : List α) (k : ℕ) : List α :=
  (xs.mergeSort (fun a b => decide (a ≤ b))).drop k |>.take (xs.length - (k + k))

/-- Symmetric rank trimming retains exactly the prescribed number of ranks. -/
theorem trim_ranks_length {α : Type} [LinearOrder α] (xs : List α) (k : ℕ) :
    (trimRanks xs k).length = xs.length - (k + k) := by
  have h := (List.mergeSort_perm xs (fun a b => decide (a ≤ b))).length_eq
  simp only [trimRanks, List.length_take, List.length_drop, h]
  apply min_eq_left
  omega

/-- Literal strict-quantile filtering as printed in Definition 6.6. -/
def trimOpenInterval {α : Type} [LinearOrder α] (xs : List α) (lo hi : α) : List α :=
  xs.filter (fun x => decide (lo < x ∧ x < hi))

/-- A repeated value has coincident quantiles. Strict filtering loses all records while Algorithm
1's rank trimming retains a positive number whenever fewer than all ranks are removed. -/
theorem tied_quantile_counterexample {α : Type} [LinearOrder α] (a : α) (n k : ℕ)
    (h : k + k < n) :
    trimOpenInterval (List.replicate n a) a a = [] ∧
      0 < (trimRanks (List.replicate n a) k).length := by
  constructor
  · simp [trimOpenInterval]
  · rw [trim_ranks_length, List.length_replicate]
    exact Nat.sub_pos_of_lt h

end Qatlib.Papers.RobustShadow25.RemovalAndTrim
