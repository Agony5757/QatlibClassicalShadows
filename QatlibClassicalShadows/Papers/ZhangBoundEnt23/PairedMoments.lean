/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.UStatBackend.FinitePairUStatistic

/-!
# Fixed-setting second moments from distinct records

Independent outcomes at a fixed setting give an unbiased pair-product estimator
of the squared conditional mean. Averaging over finitely many settings
preserves the identity.
-/

public section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.ShadowModels.UStatBackend

namespace Qatlib.Papers.ZhangBoundEnt23.PairedMoments

/-- The pair-kernel mean of a product of two copies of the same score is its mean squared. -/
theorem product_kernel_mean {X : Type} [Fintype X] (p : FinDist X) (score : X → ℝ) :
    pairKernelMean p (fun x y => score x * score y) = p.expect score ^ 2 := by
  unfold pairKernelMean FinDist.expect
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Distinct indices in the actual finite product law give an unbiased squared conditional mean. -/
theorem fixed_setting_second {X : Type} [Fintype X] (p : FinDist X)
    (m : ℕ) (score : X → ℝ) (hm : 2 ≤ m) :
    (∑ ω : Fin m → X, p.probOf ω * pairUStatistic (fun x y => score x * score y) ω) =
      p.expect score ^ 2 := by
  rw [finite_pair_u_statistic_unbiased X p m _ hm, product_kernel_mean]

/-- Choosing a setting and then collecting independent records preserves the setting average. -/
theorem averaged_setting_second {S X : Type} [Fintype S] [Fintype X]
    (setting : FinDist S) (outcome : S → FinDist X) (m : ℕ)
    (score : S → X → ℝ) (hm : 2 ≤ m) :
    (∑ a, setting.prob a * ∑ ω : Fin m → X,
      (outcome a).probOf ω * pairUStatistic (fun x y => score a x * score a y) ω) =
        setting.expect (fun a => (outcome a).expect (score a) ^ 2) := by
  unfold FinDist.expect
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed_setting_second (outcome a) m (score a) hm]
  rfl

end Qatlib.Papers.ZhangBoundEnt23.PairedMoments
