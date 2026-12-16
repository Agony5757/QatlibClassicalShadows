/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.RandomQFI21.Superfidelity

/-!
# Exact statements of the randomized-measurement QFI inequalities

Main-text Eq. (2) of arXiv:2104.00519v1 defines the superfidelity
`g(ρ₁, ρ₂) = Tr(ρ₁ρ₂) + √((1 - Tr ρ₁²)(1 - Tr ρ₂²))`, and Eq. (3) turns the
modified Bures distance `DG = 8 (1 - g)` into the sub-quantum Fisher
information lower bound `F_θ(ρ_θ) ≥ DG(ρ_θ, ρ_θ+dθ)/(dθ)²`. This module
fixes the two exact versioned propositions for the ordinary consumer: the
pure-state specialization of Eq. (2) and the order-reversing comparison of
Eq. (3). The deterministic derivations live in
`Qatlib.Papers.RandomQFI21.Superfidelity`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.RandomQFI21.SourceStatements

open Qatlib.Papers.RandomQFI21.Superfidelity

/-- Eq. (2) restricted to two pure states: unit purities make the superfidelity equal the
ordinary overlap, the equality case behind the exact pure-state QFI. -/
def SuperfidelityPure : Prop :=
  ∀ (overlap : ℝ), superfidelity overlap 1 1 = overlap

/-- The paper's Eq. (2) establishes the entire pure-state versioned proposition. -/
theorem superfidelity_pure_exact : SuperfidelityPure :=
  fun overlap => superfidelity_pure overlap

/-- Eq. (3): the modified Bures distance `DG = 8 (1 - g)` reverses the fidelity order, the
comparison direction behind the sub-QFI lower bound. -/
def ModifiedBuresAntitone : Prop :=
  ∀ {f g : ℝ}, f ≤ g → modifiedBures g ≤ modifiedBures f

/-- The paper's Eq. (3) establishes the entire antitone versioned proposition. -/
theorem modifiedBures_antitone_exact : ModifiedBuresAntitone :=
  fun h => modifiedBures_antitone h

end Qatlib.Papers.RandomQFI21.SourceStatements
