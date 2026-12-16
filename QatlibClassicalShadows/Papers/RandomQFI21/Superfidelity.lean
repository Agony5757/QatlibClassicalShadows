/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.RandomQFI21.Superfidelity

/-- Eq. (2) of arXiv:2104.00519v1, the superfidelity in terms of overlap and purities. -/
noncomputable def superfidelity (overlap purity₁ purity₂ : ℝ) : ℝ :=
  overlap + Real.sqrt ((1 - purity₁) * (1 - purity₂))

/-- For two pure states, Eq. (2) reduces to their ordinary overlap. -/
theorem superfidelity_pure (overlap : ℝ) :
    superfidelity overlap 1 1 = overlap := by
  simp [superfidelity]

/-- The modified Bures distance `DG = 8 (1 - g)` used in Eq. (3) is antitone in fidelity. -/
noncomputable def modifiedBures (g : ℝ) : ℝ := 8 * (1 - g)

/-- Larger fidelity gives a smaller modified Bures distance, the comparison direction behind
the sub-QFI lower bound. -/
theorem modifiedBures_antitone {f g : ℝ} (h : f ≤ g) :
    modifiedBures g ≤ modifiedBures f := by
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (Nat.cast_nonneg 8)

end Qatlib.Papers.RandomQFI21.Superfidelity
