/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.StabAnalytic26.PoleResidue

/-!
# Exact statements of the SAC residue and pole-cancellation laws

Equation (2) of arXiv:2511.02912v6 introduces the discrepancy
`D_α(z) = S_z(ρ)/(z - 1) - α/(z - 1)`. This module fixes the two exact
versioned propositions consumed by the ordinary consumer: the residue
`S(1) - α` obtained by multiplying by `z - 1`, and the derivative limit
that remains when the pole is cancelled at `α = S(1)`. Both are punctured
limits at `z = 1`; the derivations live in
`Qatlib.Papers.StabAnalytic26.PoleResidue`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.StabAnalytic26.SourceStatements

open Filter Topology
open Qatlib.Papers.StabAnalytic26.PoleResidue

/-- The Eq. (2) residue statement: for every function continuous at `1`, the
rescaled discrepancy tends to `S(1) - α` as `z` approaches `1` through `z ≠ 1`. -/
def RenyiResidue : Prop :=
  ∀ (S : ℂ → ℂ) (α : ℂ), ContinuousAt S 1 →
    Tendsto (fun z => (z - 1) * (S z / (z - 1) - α / (z - 1)))
      (𝓝[≠] 1) (𝓝 (S 1 - α))

/-- The source derivation establishes the exact residue law. -/
theorem renyi_residue_exact : RenyiResidue :=
  fun S α hS => renyi_residue S α hS

/-- The pole-cancellation statement: at the removable point the quotient of the
difference `S z - S 1` by `z - 1` tends to the derivative `deriv S 1`. -/
def RenyiPoleCancel : Prop :=
  ∀ (S : ℂ → ℂ), DifferentiableAt ℂ S 1 →
    Tendsto (fun z => (S z - S 1) / (z - 1)) (𝓝[≠] 1) (𝓝 (deriv S 1))

/-- The source derivation establishes the exact pole-cancellation law. -/
theorem renyi_pole_cancel_exact : RenyiPoleCancel :=
  fun S hS => renyi_pole_cancel S hS

end Qatlib.Papers.StabAnalytic26.SourceStatements
