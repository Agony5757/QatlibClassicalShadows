/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AvdicCST25.NuclearSlack

/-!
# Exact source statements for constrained shadow tomography

[AvdicCST25](https://arxiv.org/abs/2511.09717v1), Sec. II, Eqs. (8)–(11). The source writes
the nuclear-norm regularizer of Eq. (8) as `w ‖E₁ - E₂‖∗` and then replaces it by
`w Tr(E₁ + E₂)` in Eq. (11), with `E₁, E₂ ⪰ 0` the positive semidefinite slack "error"
matrices of Eq. (10). This module fixes the exact versioned proposition behind that
replacement: for every finite Hermitian deviation some admissible slack pair attains the
trace norm, and every admissible pair costs at least the trace norm.

## Main statements

* `SlackLaw`: the full versioned proposition of Eqs. (8)–(11).
* `slack_law_exact`: the paper module establishes the entire proposition.

## References

* [Avdic et al., 2025][AvdicCST25]
-/

public section

set_option autoImplicit false
open scoped ComplexOrder

open Qatlib.Concepts.ReferenceError.DensityToRaw.HermitianSplit
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AvdicCST25.SourceStatements

open Qatlib.Papers.AvdicCST25.NuclearSlack

/-- The exact nuclear slack law of Eqs. (8)–(11): for a fixed Hermitian deviation `E`, some
pair of positive semidefinite slacks has difference `E` and total real trace equal to the
trace norm of `E`, and every pair of positive semidefinite slacks with difference `E` has
total real trace at least the trace norm of `E`. -/
def SlackLaw : Prop :=
  ∀ (n : ℕ) (E : Operator n), E.IsHermitian →
    (∃ P N : Operator n, P.PosSemidef ∧ N.PosSemidef ∧ P - N = E ∧
      (P + N).trace.re = E.traceNorm) ∧
    (∀ P N : Operator n, P.PosSemidef → N.PosSemidef → P - N = E →
      E.traceNorm ≤ (P + N).trace.re)

/-- The paper module establishes the entire versioned proposition of Eqs. (8)–(11). -/
theorem slack_law_exact : SlackLaw :=
  nuclear_norm_exact_slack

end Qatlib.Papers.AvdicCST25.SourceStatements
