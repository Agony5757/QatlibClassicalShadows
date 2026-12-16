/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ZhangBoundEnt23.PairedMoments
import Mathlib.Tactic.Ring

/-!
# Exact count form of the conditional parity estimator

At one setting, positive and negative parity counts give the same statistic as
the product average over distinct records. The equality keeps the finite count
normalization.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.ShadowModels.UStatBackend

namespace Qatlib.Papers.ZhangBoundEnt23.CountedParity

/-- The two measured labels represent the signed parity eigenvalues. -/
def parity (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The count of a recorded parity label, written as a real for the estimator. -/
def labelCount {m : ℕ} (ω : Fin m → Bool) (b : Bool) : ℝ :=
  ∑ i, if ω i = b then 1 else 0

/-- The signed count with the same-label falling factorials and the two cross terms. -/
noncomputable def countEstimator {m : ℕ} (ω : Fin m → Bool) : ℝ :=
  let plus := labelCount ω true
  let minus := labelCount ω false
  (plus * (plus - 1) + minus * (minus - 1) - 2 * plus * minus) / ((m : ℝ) * (m - 1))

/-- Removing the diagonal from the square of a sum leaves twice the unordered pair sum. -/
theorem twice_pair_product (m : ℕ) (z : Fin m → ℝ) :
    2 * pairKernelSum (fun x y : ℝ => x * y) z =
      (∑ i, z i) ^ 2 - ∑ i, (z i) ^ 2 := by
  induction m with
  | zero => simp [pairKernelSum, pairIndexList]
  | succ m ih =>
    have hsplit : pairKernelSum (fun x y : ℝ => x * y) z =
        pairKernelSum (fun x y : ℝ => x * y) (fun i : Fin m => z i.castSucc) +
          (∑ i : Fin m, z i.castSucc) * z (Fin.last m) := by
      simp only [pairKernelSum, pairIndexList, List.map_append, List.sum_append, List.map_map,
        List.map_ofFn, List.sum_ofFn, Function.comp_def, Finset.sum_mul]
    rw [hsplit, Fin.sum_univ_castSucc z, Fin.sum_univ_castSucc (fun i => (z i)^2)]
    calc
      _ = 2 * pairKernelSum (fun x y : ℝ => x * y) (fun i : Fin m => z i.castSucc) +
          2 * (∑ i : Fin m, z i.castSucc) * z (Fin.last m) := by ring
      _ = _ := by
        rw [ih (fun i : Fin m => z i.castSucc)]
        ring

/-- The parity sum is the difference between the two outcome counts. -/
theorem parity_sum {m : ℕ} (ω : Fin m → Bool) :
    (∑ i, parity (ω i)) = labelCount ω true - labelCount ω false := by
  unfold labelCount
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases ω i <;> simp [parity]

/-- The sum of squared parities is the sum of the two outcome counts. -/
theorem parity_squares {m : ℕ} (ω : Fin m → Bool) :
    (∑ i, (parity (ω i)) ^ 2) = labelCount ω true + labelCount ω false := by
  unfold labelCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases ω i <;> simp [parity]

/-- Equations (19)–(22) evaluate to the same statistic as the distinct-record pair average. -/
theorem count_eq_pair {m : ℕ} (ω : Fin m → Bool) :
    countEstimator ω = pairUStatistic (fun x y => parity x * parity y) ω := by
  unfold countEstimator pairUStatistic
  rw [Nat.cast_choose_two (K := ℝ), div_div_eq_mul_div, mul_comm _ (2 : ℝ)]
  change _ = (2 * pairKernelSum (fun x y : ℝ => x * y) (fun i => parity (ω i))) / _
  rw [twice_pair_product m, parity_sum, parity_squares]
  ring

/-- The actual count-form statistic is unbiased for the squared setting mean. -/
theorem counted_second {m : ℕ} (p : FinDist Bool) (hm : 2 ≤ m) :
    (∑ ω : Fin m → Bool, p.probOf ω * countEstimator ω) = p.expect parity ^ 2 := by
  simp only [count_eq_pair]
  exact PairedMoments.fixed_setting_second p m parity hm

end Qatlib.Papers.ZhangBoundEnt23.CountedParity
