/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HolographShad24.LearningRate

/-!
# Exact source statements for the Eq. (11) learning-rate recursion

[HolographShad24](https://arxiv.org/abs/2406.11788v1), Sec. III B "Contiguous Case",
Eq. (11) and the following fixed-point discussion: the scalar ratio recursion
`gₜ = gₜ₋₁ (gₜ₋₁ + 2a) / (1 + 2a gₜ₋₁)` of the two Pauli-learning-rate components
has the fixed points `g* = 0` and `g* = 1`, the stable one being `g* = 0`.

The statements below expose the two versioned propositions of the analysis at
their fixed paper locator for ordinary consumers.

## Main statements

* `FixedPoints`: the full versioned proposition for the two fixed points.
* `fixed_points_exact`: the paper module establishes the entire proposition.
* `ContractionNonnegative`: the full versioned proposition for the stable
  contraction towards `g* = 0` in the nonnegative contracting regime.
* `contraction_nonnegative_exact`: the paper module establishes the proposition.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.HolographShad24.SourceStatements

open Qatlib.Papers.HolographShad24.LearningRate

/-- Eq. (11) fixed points: for every parameter with a nonvanishing denominator,
the recursion fixes `0` and `1`. -/
def FixedPoints : Prop :=
  ∀ (a : ℝ), 1 + 2 * a ≠ 0 → recur a 0 = 0 ∧ recur a 1 = 1

/-- The paper proof module establishes the entire versioned proposition. -/
theorem fixed_points_exact : FixedPoints := recur_fixed_points

/-- Eq. (11) stable fixed point: for `0 ≤ a ≤ 1/2` and `0 ≤ x ≤ 1` the recursion
keeps `recur a x` in `[0, x]`, so iterates move no farther from `g* = 0`. -/
def ContractionNonnegative : Prop :=
  ∀ (a x : ℝ), 0 ≤ a → a ≤ 1 / 2 → 0 ≤ x → x ≤ 1 → 0 ≤ recur a x ∧ recur a x ≤ x

/-- The paper proof module establishes the entire versioned proposition. -/
theorem contraction_nonnegative_exact : ContractionNonnegative :=
  fun a x ha₀ ha₁ hx₀ hx₁ => @recur_contracts_nonnegative a x ha₀ ha₁ hx₀ hx₁

end Qatlib.Papers.HolographShad24.SourceStatements
