/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ProjectedCS25.ProjectionError

/-- Eq. (6) of arXiv:2501.03144v2: a nearest-point projection onto the target state class. -/
def IsMetricProjection {E : Type*} [NormedAddCommGroup E]
    (X : Set E) (P : E → E) : Prop :=
  ∀ x, P x ∈ X ∧ ∀ y ∈ X, ‖P x - x‖ ≤ ‖y - x‖

/-- Appendix B, Eq. (B2): the nearest-point projection is nonexpansive at the ground truth, so
the projected estimate is within the triangle-inequality factor `2` of the class element. -/
theorem projection_error_twice {E : Type*} [NormedAddCommGroup E]
    {X : Set E} {P : E → E} (hP : IsMetricProjection X P)
    {x y : E} (hy : y ∈ X) :
    ‖P x - y‖ ≤ 2 * ‖x - y‖ := by
  have hnonexp : ‖P x - x‖ ≤ ‖y - x‖ := (hP x).2 y hy
  calc
    ‖P x - y‖ ≤ ‖P x - x‖ + ‖x - y‖ := by
      simpa only [dist_eq_norm] using dist_triangle (P x) x y
    _ ≤ ‖y - x‖ + ‖x - y‖ := add_le_add_left hnonexp _
    _ = 2 * ‖x - y‖ := by rw [norm_sub_rev y x, two_mul]

end Qatlib.Papers.ProjectedCS25.ProjectionError
