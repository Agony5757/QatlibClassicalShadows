/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalBellSh24.DimerHits

/-!
# Exact single-dimer hit probabilities

The statement records the existing restricted result at its fixed paper
locator. It exposes the same finite model for the ordinary consumer.
-/

public section

set_option autoImplicit false

open Qatlib.Papers.LocalBellSh24.DimerHits

namespace Qatlib.Papers.LocalBellSh24.SourceStatements

/-- Exact single-dimer hit probabilities in the stated finite model. -/
def DimerHitMass : Prop :=
  ∀ (left right : Option (Fin 3)), hitMass (left, right) =
    match left, right with
    | none, none => 1
    | some _, some _ => 1 / 3
    | _, _ => 0

/-- The existing paper proof establishes the entire versioned proposition. -/
theorem dimer_hit_mass_exact : DimerHitMass := dimer_hit_mass

end Qatlib.Papers.LocalBellSh24.SourceStatements
