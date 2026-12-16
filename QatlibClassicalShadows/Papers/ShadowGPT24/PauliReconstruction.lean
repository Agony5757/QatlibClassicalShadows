/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator

@[expose] public section

set_option autoImplicit false
open scoped ComplexOrder

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring

namespace Qatlib.Papers.ShadowGPT24.PauliReconstruction

/-- The Born distribution in arXiv:2411.03285v2 is normalized: the two outcome
projectors for every Pauli axis sum to the identity. -/
theorem born_outcomes_normalized (a : Fin 3) :
    ∑ b : Bool, PauliProjector a b = 1 :=
  pauliProjector_sum a

/-- Eq. (1): uniform Pauli axes and Born-distributed outcomes give an unbiased
single-qubit classical-shadow reconstruction of the input density operator. -/
theorem shadow_reconstruction (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : IsDensityOperator ρ) :
    (1 / 3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a = ρ :=
  pauliShadow_unbiased ρ hρ

end Qatlib.Papers.ShadowGPT24.PauliReconstruction
