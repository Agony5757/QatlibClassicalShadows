/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.EquatStabSh25.GhzParity

/-!
# Even terminal errors in the GHZ estimator

The statement records the existing restricted result at its fixed paper
locator. It exposes the same finite model for the ordinary consumer.
-/

public section

set_option autoImplicit false

open Qatlib.Papers.EquatStabSh25.GhzParity

namespace Qatlib.Papers.EquatStabSh25.SourceStatements

/-- Even terminal errors in the GHZ estimator in the stated finite model. -/
def EvenGhzScore : Prop :=
  ∀ (wires : ℕ) (diagonal terminal record errorBits : Word wires) (edges : ℕ),
    Even (hammingWeight errorBits) →
      ghzScore diagonal (flipped terminal errorBits) record edges =
        ghzScore diagonal terminal record edges

/-- The existing paper proof establishes the entire versioned proposition. -/
theorem ghz_score_preserved : EvenGhzScore := fun _ => ghz_even_error

end Qatlib.Papers.EquatStabSh25.SourceStatements
