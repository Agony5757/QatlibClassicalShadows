/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.ComparisonAlgorithms
import Mathlib.Tactic.Ring

/-! # Identity offset for the finite `ℓ1` energy estimator -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.ComparisonEnergy

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.HadfieldShad20.MainResults.ComparisonAlgorithms
open scoped BigOperators

/-- Adding the identity coefficient preserves the physical mean and leaves variance unchanged. -/
theorem l1_energy_mean_and_variance {ι : Type} [Fintype ι] [DecidableEq ι]
    (c0 : ℝ) (c : ι → ℝ) (hc : l1Norm c ≠ 0) (y mu : ι → ℝ)
    (hm : ∀ j, (l1Law c hc).prob j ≠ 0 → y j = mu j)
    (hy : ∀ j, y j ^ 2 = 1) :
    (l1Law c hc).expect (fun j => c0 + l1Score c y j) = c0 + ∑ j, c j * mu j ∧
      (l1Law c hc).variance (fun j => c0 + l1Score c y j) =
        l1Norm c ^ 2 - (∑ j, c j * mu j) ^ 2 := by
  have hmean : (l1Law c hc).expect (fun j => c0 + l1Score c y j) =
      c0 + ∑ j, c j * mu j := by
    unfold FinDist.expect
    calc
      _ = ∑ j, (c0 * (l1Law c hc).prob j +
          (l1Law c hc).prob j * l1Score c y j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = c0 * (∑ j, (l1Law c hc).prob j) +
          ∑ j, (l1Law c hc).prob j * l1Score c y j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
        rw [(l1Law c hc).sum_one, mul_one]
        exact congrArg (fun t : ℝ => c0 + t) (l1_mean c hc y mu hm)
  constructor
  · exact hmean
  · have hvar : (l1Law c hc).variance (fun j => c0 + l1Score c y j) =
        (l1Law c hc).variance (l1Score c y) := by
      unfold FinDist.variance
      rw [hmean, l1_mean c hc y mu hm]
      unfold FinDist.expect
      apply Finset.sum_congr rfl
      intro j _
      ring_nf
    exact hvar.trans (l1_mean_and_variance c hc y mu hm hy).2

end Qatlib.Papers.HadfieldShad20.MainResults.ComparisonEnergy
