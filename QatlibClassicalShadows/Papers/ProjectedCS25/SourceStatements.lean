/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ProjectedCS25.ProjectionError

@[expose] public section

/-!
# Exact source statement for the projected classical shadow

arXiv:2501.03144v2, Eq. (6) on physical p. 3 and the projection step of Appendix B, Eq. (B2)
on physical p. 9. The PCS estimator is the nearest point of the target class `X` to the
classical-shadow estimate `ρCS`, and Appendix B bounds the projected error by the
nonexpansiveness of that projection plus the triangle inequality, which costs a factor two.

This module records only that deterministic projection step. The covering-number argument,
the concentration inequality Eq. (B8) and the resulting sample complexity of Theorem 1
(Eq. (8)) are separate source obligations and are not formalized here.

## Main statements

* `ProjectionTwiceLaw`: Eq. (B2), the factor-two projection error bound.
-/

set_option autoImplicit false

namespace Qatlib.Papers.ProjectedCS25.SourceStatements

open Qatlib.Papers.ProjectedCS25.ProjectionError

/-- Appendix B, Eq. (B2): for a nearest-point projection onto the target class and a ground
truth in that class, the projected error is at most twice the unprojected error. -/
def ProjectionTwiceLaw : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] {X : Set E} {P : E → E},
    IsMetricProjection X P → ∀ {x y : E}, y ∈ X → ‖P x - y‖ ≤ 2 * ‖x - y‖

/-- The paper's projection step establishes the Eq. (B2) factor-two error bound. -/
theorem projection_error_twice_exact : ProjectionTwiceLaw :=
  fun {E} [NormedAddCommGroup E] {X} {P} hP {x y} hy =>
    projection_error_twice (X := X) (P := P) (x := x) (y := y) hP hy

end Qatlib.Papers.ProjectedCS25.SourceStatements
