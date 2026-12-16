/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic

/-!
# Joint confidence from per-word failure probabilities

King et al., arXiv:2404.19211v1, the paragraph following equation (34).
All word estimates may use the same finite tape. The union estimate uses
the per-word upper bound on failure probability and allows dependence
across the queried words.
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.TriplyShadow24.UnionTail

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

set_option autoImplicit false

/-- Per-word failure at most one hundredth divided by the number of queries gives
simultaneous success of at least ninety-nine hundredths on the shared tape. -/
theorem joint_success {X : Type} [Fintype X] {length count : ℕ}
    (law : FinDist X) (positive : 0 < count) (good : Fin count → (Fin length → X) → Prop)
    (failure : ∀ i, law.probEvent (fun tape => ¬ good i tape) ≤ (1 / 100 : ℝ) / count) :
    (99 / 100 : ℝ) ≤ law.probEvent (fun tape => ∀ i, good i tape) := by
  let failed : Fin count → (Fin length → X) → Prop := fun i tape => ¬ good i tape
  have countReal : (count : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have bad : law.probEvent (fun tape => ∃ i, failed i tape) ≤ (1 / 100 : ℝ) := by
    calc
      _ ≤ ∑ i, law.probEvent (failed i) := law.union_bound failed
      _ ≤ ∑ _ : Fin count, (1 / 100 : ℝ) / count := Finset.sum_le_sum fun i _ => failure i
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have total : law.probEvent (fun tape => ∀ i, good i tape) +
      law.probEvent (fun tape => ∃ i, failed i tape) = 1 := by
    simp only [FinDist.probEvent, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← law.sum_probOf length]
    refine Finset.sum_congr rfl ?_
    intro tape _
    by_cases h : ∀ i, good i tape
    · have noBad : ¬∃ i, failed i tape := by
        rintro ⟨i, badIndex⟩
        exact badIndex (h i)
      simp [h, noBad]
    · have someBad : ∃ i, failed i tape := not_forall.mp h
      simp [h, someBad]
  linarith

end Qatlib.Papers.TriplyShadow24.UnionTail
