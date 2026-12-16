/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.SpacetimeShad23.CausalBreak

/-!
# Exact trace law and complete causal break of Eq. (16)

Eq. (16) of arXiv:2210.15333v2 is the qubit depolarizing channel
`R_λ[ρ] = (1 - λ)ρ + λ I/2`. Its trace is the affine function
`(1 - λ) tr ρ + λ` of the input trace, so it preserves the trace on
normalized states. At `λ = 1` the channel maps every input to `I/2`,
the input-independent causal break used in the Pathways proof.
-/

public section

set_option autoImplicit false
open scoped ComplexOrder

namespace Qatlib.Papers.SpacetimeShad23.SourceStatements

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SpacetimeShad23.CausalBreak

/-- The exact trace action of Eq. (16), including trace preservation on unit-trace inputs. -/
def TraceLaw : Prop :=
  (∀ (lam : ℂ) (ρ : Operator 2),
    (depolarize lam ρ).trace = (1 - lam) * ρ.trace + lam) ∧
  (∀ (lam : ℂ) (ρ : Operator 2), ρ.trace = 1 →
    (depolarize lam ρ).trace = ρ.trace)

/-- The complete break `R₁[ρ] = I/2` does not depend on the input operator. -/
def CompleteBreak : Prop :=
  ∀ (ρ : Operator 2), depolarize 1 ρ = (1 / 2 : ℂ) • (1 : Operator 2)

/-- Eq. (16) has the stated affine trace action and preserves the trace of normalized states. -/
theorem trace_law_exact : TraceLaw := ⟨trace_affine, depolarize_trace⟩

/-- At `λ = 1` the depolarizing channel is the input-independent maximally mixed state. -/
theorem complete_break_exact : CompleteBreak := depolarize_complete

end Qatlib.Papers.SpacetimeShad23.SourceStatements
