/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState

@[expose] public section

set_option autoImplicit false
open scoped ComplexOrder

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.SpacetimeShad23.CausalBreak

/-- Eq. (16) of arXiv:2210.15333v2, the qubit depolarizing channel with normalized
maximally mixed state `I / 2`. -/
noncomputable def depolarize (lam : ℂ) (ρ : Operator 2) : Operator 2 :=
  (1 - lam) • ρ + lam • ((1 / 2 : ℂ) • (1 : Operator 2))

/-- Eq. (16) acts on the trace by the affine formula `(1 - λ) tr ρ + λ`. -/
theorem trace_affine (lam : ℂ) (ρ : Operator 2) :
    (depolarize lam ρ).trace = (1 - lam) * ρ.trace + lam := by
  simp [depolarize, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]

/-- On unit-trace inputs the depolarizing channel preserves the trace. -/
theorem depolarize_trace (lam : ℂ) (ρ : Operator 2) (hρ : ρ.trace = 1) :
    (depolarize lam ρ).trace = ρ.trace := by
  rw [trace_affine, hρ]
  ring

/-- At `λ = 1`, Eq. (16) is the complete causal break `R₁[ρ] = I / 2`, independently
of the input operator. -/
theorem depolarize_complete (ρ : Operator 2) :
    depolarize 1 ρ = (1 / 2 : ℂ) • (1 : Operator 2) := by
  simp [depolarize]

end Qatlib.Papers.SpacetimeShad23.CausalBreak
