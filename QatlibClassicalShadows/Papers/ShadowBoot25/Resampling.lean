/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic

/-!
# Conditional resampling of a classical shadow record

Algorithm 1 draws whole observed records by independent uniform indices. The
finite resampling law conditions on the original record. For the mean branch,
it gives the exact conditional mean and variance for any real score read from
each observation.
See the [fixed preprint](https://arxiv.org/pdf/2511.09793v2#page=4).
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.ShadowBoot25.Resampling

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

/-- One draw chooses an observed slot uniformly, even when its value is repeated. -/
def slotLaw (n : ℕ) : FinDist (Fin (n + 1)) where
  prob _ := 1 / ((n + 1 : ℕ) : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have h : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- All statistics use the same slot selection to copy an entire observation. -/
def resample {α : Type*} {N L : ℕ} (observed : Fin N → α)
    (tape : Fin L → Fin N) : Fin L → α :=
  observed ∘ tape

/-- A block of the median-of-means branch uses its consecutive positions in the same tape. -/
def blockSlot {N K : ℕ} (block : Fin K) (slot : Fin (N / K)) : Fin N :=
  ⟨block.val * (N / K) + slot.val, by
    calc
      block.val * (N / K) + slot.val < block.val * (N / K) + (N / K) :=
        Nat.add_lt_add_left slot.isLt _
      _ = (block.val + 1) * (N / K) := by rw [Nat.add_mul, one_mul]
      _ ≤ K * (N / K) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt block.isLt)
      _ ≤ N := by simpa only [Nat.mul_comm K] using Nat.div_mul_le_self N K⟩

/-- The first `K * (N / K)` observations supply the equally sized blocks of Algorithm 1. -/
def resampledBlocks {α : Type*} {N K : ℕ} (observed : Fin N → α)
    (tape : Fin N → Fin N) (block : Fin K) (slot : Fin (N / K)) : α :=
  resample observed tape (blockSlot block slot)

/-- Every length-`N` tape of observed slots has the exact product mass for replacement draws. -/
theorem tape_probability (n : ℕ) (tape : Fin (n + 1) → Fin (n + 1)) :
    (slotLaw n).probOf tape = (1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  simp [FinDist.probOf, slotLaw]

/-- The average real score in the original fixed record. -/
def observedMean {n : ℕ} (score : Fin (n + 1) → ℝ) : ℝ :=
  (∑ j, score j) / ((n + 1 : ℕ) : ℝ)

/-- The mean squared deviation of the fixed record with denominator `N`. -/
def observedVariance {n : ℕ} (score : Fin (n + 1) → ℝ) : ℝ :=
  observedMean fun j => (score j - observedMean score) ^ 2

/-- Choosing a uniform observed slot yields its empirical expected score. -/
theorem slot_expectation {n : ℕ} (score : Fin (n + 1) → ℝ) :
    (slotLaw n).expect score = observedMean score := by
  simp only [FinDist.expect, slotLaw, observedMean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, one_mul]
  exact mul_comm _ _

/-- The variance of one conditional draw is the empirical centered second moment. -/
theorem slot_variance {n : ℕ} (score : Fin (n + 1) → ℝ) :
    (slotLaw n).variance score = observedVariance score := by
  rw [FinDist.variance, slot_expectation score]
  exact slot_expectation _

/-- Conditional first and centered second moments for a full replicate of Algorithm 1. -/
def BootstrapMeanLaw : Prop :=
  ∀ (n : ℕ) (score : Fin (n + 1) → ℝ),
    (∀ tape : Fin (n + 1) → Fin (n + 1),
      (slotLaw n).probOf tape = (1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) ∧
    (∑ tape : Fin (n + 1) → Fin (n + 1),
      (slotLaw n).probOf tape * FinDist.avg score tape) = observedMean score ∧
    (∑ tape : Fin (n + 1) → Fin (n + 1),
      (slotLaw n).probOf tape * (FinDist.avg score tape - observedMean score) ^ 2) =
        observedVariance score / ((n + 1 : ℕ) : ℝ)

/-- The conditional mean branch is centered at the observed mean and has variance
equal to the observed variance divided by the resample length. -/
theorem bootstrap_mean_law : BootstrapMeanLaw := by
  intro n score
  refine ⟨tape_probability n, ?_, ?_⟩
  · rw [FinDist.expect_avg _ _ (Nat.succ_pos n), slot_expectation]
  · rw [← slot_expectation score, FinDist.expect_avg_sub_sq _ _ (Nat.succ_pos n),
      slot_variance]

end Qatlib.Papers.ShadowBoot25.Resampling
