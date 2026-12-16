/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Prod.Basic
import Mathlib.Tactic

/-!
# The ordered two-port readout transition

[Ren et al., Eqs. (6)–(7), (10), (14)](https://arxiv.org/pdf/2308.08755v2#page=4).
The transitions act by matrix multiplication on a pair of outcome weights.
The inverse uses the explicit order damping after basis flip.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.MetaSurfRM23.ReadoutNoise

set_option autoImplicit false

/-- The symmetric two-port flip in Eq. (6) acting on column weights. -/
def basisFlip (f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - f) * p.1 + f * p.2, f * p.1 + (1 - f) * p.2)

/-- The one-way transfer from port one to port zero in Eq. (7). -/
def damp (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + a * p.2, (1 - a) * p.2)

/-- Invert the ordered transition by undoing damping and then the symmetric flip. -/
def inverseReadout (f a : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let p := q.2 / (1 - a)
  let r := q.1 - a * p
  (((1 - f) * r - f * p) / (1 - 2 * f), ((1 - f) * p - f * r) / (1 - 2 * f))

/-- The one-setting linear inverse is well defined when both transition determinants are nonzero. -/
def ReadoutInverse : Prop :=
  ∀ (f a : ℝ), 1 - a ≠ 0 → 1 - 2 * f ≠ 0 →
    ∀ p : ℝ × ℝ, inverseReadout f a (damp a (basisFlip f p)) = p

/-- The calibrated ordered pair of transitions is undone exactly by the inverse. -/
theorem readout_inverse : ReadoutInverse := by
  intro f a ha hf p
  have post : (damp a (basisFlip f p)).2 / (1 - a) = (basisFlip f p).2 := by
    change ((1 - a) * (basisFlip f p).2) / (1 - a) = (basisFlip f p).2
    exact mul_div_cancel_left₀ _ ha
  have pre : (damp a (basisFlip f p)).1 - a * (basisFlip f p).2 = (basisFlip f p).1 := by
    simp [damp]
  dsimp only [inverseReadout]
  rw [post, pre]
  apply Prod.ext
  · change ((1 - f) * (basisFlip f p).1 - f * (basisFlip f p).2) / (1 - 2 * f) = p.1
    apply (div_eq_iff hf).2
    simp [basisFlip]
    ring
  · change ((1 - f) * (basisFlip f p).2 - f * (basisFlip f p).1) / (1 - 2 * f) = p.2
    apply (div_eq_iff hf).2
    simp [basisFlip]
    ring

/-- Reversing the transitions changes the first weight by the product of the two rates and
the input mass. -/
theorem order_difference (f a : ℝ) (p : ℝ × ℝ) :
    (damp a (basisFlip f p)).1 - (basisFlip f (damp a p)).1 = f * a * (p.1 + p.2) := by
  simp [damp, basisFlip]
  ring

/-- The two orders in the printed commutativity statement differ on a physical input column. -/
theorem order_counterexample :
    damp (1 / 4) (basisFlip (1 / 4) (1, 0)) = (13 / 16, 3 / 16) ∧
    basisFlip (1 / 4) (damp (1 / 4) (1, 0)) = (3 / 4, 1 / 4) := by
  norm_num [damp, basisFlip]

end Qatlib.Papers.MetaSurfRM23.ReadoutNoise
