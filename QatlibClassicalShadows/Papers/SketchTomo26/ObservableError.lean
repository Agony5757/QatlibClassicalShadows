/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Frobenius reconstruction error controls global observable error

Section 2.1 of [SketchTomo26] ([arXiv:2512.03333v2](https://arxiv.org/abs/2512.03333v2))
uses the Frobenius-norm reconstruction guarantee `‖ρ̃ - ρ‖_F < ε` to conclude that every
global observable `O` is estimated within `‖O‖_F * ε`. The step is the Cauchy–Schwarz
inequality for the Hilbert–Schmidt inner product `⟪O, X⟫ = tr (Oᴴ X)`. This module
records that inequality for an arbitrary real inner product space, so it specializes to
real matrices with the Frobenius norm.

Only the Cauchy–Schwarz step is formalized. The sampling bound on `‖ρ̃ - ρ‖_F` and the
classical-shadow sample complexity of Proposition 1 are outside this statement.

## Main statements

* `observable_error_of_frobenius`: `|⟪O, ρ̃ - ρ⟫| ≤ ‖O‖ * ‖ρ̃ - ρ‖`.

## References

* [Sketch, Tomography, 2026][SketchTomo26]
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Qatlib.Papers.SketchTomo26.ObservableError

/-- Section 2.1 of arXiv:2512.03333v2 bounds the error of a global observable by the
Frobenius reconstruction error. In the Hilbert–Schmidt inner product this is
Cauchy–Schwarz: `|⟪O, ρ̃ - ρ⟫| ≤ ‖O‖ * ‖ρ̃ - ρ‖`, so a reconstruction guarantee
`‖ρ̃ - ρ‖ < ε` yields the observable error bound `‖O‖ * ε`. -/
theorem observable_error_of_frobenius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρt ρ O : E) :
    |⟪O, ρt - ρ⟫_ℝ| ≤ ‖O‖ * ‖ρt - ρ‖ :=
  abs_real_inner_le_norm O (ρt - ρ)

end Qatlib.Papers.SketchTomo26.ObservableError
