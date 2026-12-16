/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BrickShad23.TraceRecurrence

/-!
# Closed form of the periodic brickwork contraction

The statement records the existing restricted result at its fixed paper
locator. It exposes the same finite model for the ordinary consumer.
-/

public section

set_option autoImplicit false

open Qatlib.Papers.BrickShad23.TraceRecurrence

namespace Qatlib.Papers.BrickShad23.SourceStatements

/-- Closed form of the periodic brickwork contraction in the stated finite model. -/
def PeriodicTrace : Prop :=
  ∀ (k : ℕ), periodicTrace k = positiveRoot ^ (k + 1) + negativeRoot ^ (k + 1)

/-- The existing paper proof establishes the entire versioned proposition. -/
theorem periodic_closed_form : PeriodicTrace := periodic_formula

end Qatlib.Papers.BrickShad23.SourceStatements
