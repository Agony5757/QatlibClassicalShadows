/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowGPT24.PauliReconstruction

/-!
# Exact single-qubit statements of the randomized Pauli protocol

arXiv:2411.03285v2, PDF p. 2, Section "Classical Shadow Representation",
Eq. (1), specializes the randomized Pauli protocol to one qubit. The Born
rule is `p(b | a, ρ) = Tr(ρ (1 + b P_a) / 2)` and Eq. (1) reconstructs
`ρ` from the uniformly chosen axis and the Born-distributed outcome. This
module fixes the two versioned propositions consumed by the ordinary
consumer; the proofs live in
`Qatlib.Papers.ShadowGPT24.PauliReconstruction`.
-/

public section

set_option autoImplicit false
set_option warningAsError true
open scoped ComplexOrder

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Papers.ShadowGPT24.PauliReconstruction

namespace Qatlib.Papers.ShadowGPT24.SourceStatements

/-- The Born outcomes of the two projectors on every Pauli axis are normalized. -/
def BornOutcomesNormalized : Prop :=
  ∀ a : Fin 3, ∑ b : Bool, PauliProjector a b = 1

/-- Eq. (1) for one qubit: the uniform-axis Born-weighted shadow average is the state. -/
def ShadowReconstruction : Prop :=
  ∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ), IsDensityOperator ρ →
    (1 / 3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a = ρ

/-- The Born rule normalization holds for every Pauli axis. -/
theorem born_outcomes_normalized_exact : BornOutcomesNormalized :=
  born_outcomes_normalized

/-- The single-qubit Eq. (1) reconstruction is unbiased for every density operator. -/
theorem shadow_reconstruction_exact : ShadowReconstruction :=
  shadow_reconstruction

end Qatlib.Papers.ShadowGPT24.SourceStatements
