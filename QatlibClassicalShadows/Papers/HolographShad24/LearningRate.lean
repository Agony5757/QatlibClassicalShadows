/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed points and contraction of the holographic shadow learning-rate recursion

Equation (11) of
[HolographShad24](https://arxiv.org/abs/2406.11788v1) tracks the scalar ratio
`g = w̄₁ / w̄ᶜ` of the two Pauli-learning-rate components of a depth-`t` subtree in
the contiguous case: `gₜ = gₜ₋₁ (gₜ₋₁ + 2a) / (1 + 2a gₜ₋₁)` with `a = d / (d² + 1)`.
The paper identifies the fixed points `g* = 0` and `g* = 1`, with `g* = 0` the
stable one, so the ratio started at `g₀ = -1/d` decays towards zero as `t` grows.

This module records the two exact fixed points of Eq. (11) and the stable
contraction on the nonnegative unit interval in the regime `0 ≤ a ≤ 1/2`, which
covers every local dimension `d ≥ 1` because `d / (d² + 1) ≤ 1/2`. The convergence
statement itself, the initial condition `g₀ = -1/d` and the sample-complexity
consequences are not covered here.

## Main statements

* `recur_fixed_points`: `0` and `1` are the two fixed points of the recursion.
* `recur_contracts_nonnegative`: for `0 ≤ a ≤ 1/2` and `0 ≤ x ≤ 1` the recursion
  keeps `recur a x` in `[0, x]`, so iterates move no farther from the stable
  fixed point zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.HolographShad24.LearningRate

/-- Eq. (11) of arXiv:2406.11788v1, the scalar recursion in the Pauli-learning-rate analysis. -/
noncomputable def recur (a x : ℝ) : ℝ := x * (x + 2 * a) / (1 + 2 * a * x)

/-- The recursion has the two fixed points `g = 0` and `g = 1` identified in the paper. -/
theorem recur_fixed_points (a : ℝ) (ha : 1 + 2 * a ≠ 0) :
    recur a 0 = 0 ∧ recur a 1 = 1 := by
  refine ⟨?_, ?_⟩
  · show 0 * (0 + 2 * a) / (1 + 2 * a * 0) = 0
    simp
  · show 1 * (1 + 2 * a) / (1 + 2 * a * 1) = 1
    have hden : (1 + 2 * a * 1 : ℝ) = 1 + 2 * a := by ring
    rw [hden, one_mul]
    exact div_self ha

/-- In the nonnegative contracting regime, the recursion preserves the interval and moves
no farther from the stable fixed point zero. -/
theorem recur_contracts_nonnegative {a x : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ recur a x ∧ recur a x ≤ x := by
  have h2a : 0 ≤ 2 * a := mul_nonneg zero_le_two ha₀
  have hax : 0 ≤ 2 * a * x := mul_nonneg h2a hx₀
  have hx2a : 0 ≤ x + 2 * a := add_nonneg hx₀ h2a
  have hden : 0 < 1 + 2 * a * x := by linarith
  have hkey : 0 ≤ (1 + 2 * a * x) - (x + 2 * a) := by
    have hfac : 0 ≤ (1 - 2 * a) * (1 - x) := mul_nonneg (by linarith) (by linarith)
    have hid : (1 - 2 * a) * (1 - x) = (1 + 2 * a * x) - (x + 2 * a) := by ring
    linarith
  have hle : x + 2 * a ≤ 1 + 2 * a * x := by linarith
  refine ⟨div_nonneg (mul_nonneg hx₀ hx2a) hden.le, ?_⟩
  show x * (x + 2 * a) / (1 + 2 * a * x) ≤ x
  rw [div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left hle hx₀

end Qatlib.Papers.HolographShad24.LearningRate
