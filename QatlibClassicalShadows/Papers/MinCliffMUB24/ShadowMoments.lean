/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform MUB shadow moments

[MinCliffMUB24], Theorem 1 and Observation 1, use the overlaps of a traceless
observable with the rank-one MUB effects. At the finite-outcome boundary, the
setting-outcome mass is the Born weight divided by the number of settings.
The MUB design identity is an input to the moment bound.
-/

public section

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments

/-- The second moment of the centered-observable inverse-channel score, as in Eq. (C7). -/
theorem uniform_second_moment {X : Type} [Fintype X] [DecidableEq X]
    (law : FinDist X) (born overlap : X → ℝ) {d : ℝ} (hd : 0 < d)
    (prob : ∀ x, law.prob x = born x / (d + 1)) :
    law.expect (fun x => ((d + 1) * overlap x) ^ 2) =
      (d + 1) * ∑ x, (overlap x) ^ 2 * born x := by
  have hcount : d + 1 ≠ 0 := by positivity
  change (∑ x, law.prob x * ((d + 1) * overlap x) ^ 2) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [prob x]
  field_simp

/-- Theorem 1 at the finite-outcome boundary: the design contraction and the
individual Born bound give the worst second-moment bound, and constant mixed-state
Born weights give the locally scrambled value. -/
theorem uniform_and_mixed_moments {X : Type} [Fintype X] [DecidableEq X]
    (law mixed : FinDist X) (born overlap : X → ℝ) {d imageSq : ℝ} (hd : 0 < d)
    (prob : ∀ x, law.prob x = born x / (d + 1))
    (mixedProb : ∀ x, mixed.prob x = (1 / d) / (d + 1))
    (born_le_one : ∀ x, born x ≤ 1) (design : ∑ x, (overlap x) ^ 2 = imageSq) :
    law.expect (fun x => ((d + 1) * overlap x) ^ 2) ≤ (d + 1) * imageSq ∧
      mixed.expect (fun x => ((d + 1) * overlap x) ^ 2) = (d + 1) / d * imageSq := by
  constructor
  · rw [uniform_second_moment law born overlap hd prob, ← design]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (sq_nonneg _) (born_le_one x)
  · rw [uniform_second_moment mixed (fun _ => 1 / d) overlap hd mixedProb,
      ← Finset.sum_mul, design]
    ring

/-- Observation 1 and Eq. (C7): one common basis outcome with positive overlap
and Born weight gives a lower bound for centered variance, with the exact
mean-square subtraction. -/
theorem common_outcome_variance_lower {X : Type} [Fintype X] [DecidableEq X]
    (law : FinDist X) (born overlap : X → ℝ) {d : ℝ} (hd : 0 < d)
    (prob : ∀ x, law.prob x = born x / (d + 1)) (born_nonneg : ∀ x, 0 ≤ born x)
    (x : X) :
    (d + 1) * ((overlap x) ^ 2 * born x) -
        (law.expect (fun y => (d + 1) * overlap y)) ^ 2 ≤
      law.variance (fun y => (d + 1) * overlap y) := by
  rw [law.variance_eq_expect_sq_sub, uniform_second_moment law born overlap hd prob]
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.single_le_sum
    (f := fun y => (overlap y) ^ 2 * born y)
    (fun y _ => mul_nonneg (sq_nonneg _) (born_nonneg y)) (Finset.mem_univ x)

/-- A common overlap of at least `w` gives a linear variance lower bound
once the squared mean costs at most half of `d * w`. -/
theorem variance_at_least_linear {X : Type} [Fintype X] [DecidableEq X]
    (law : FinDist X) (born overlap : X → ℝ) {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (prob : ∀ x, law.prob x = born x / (d + 1)) (born_nonneg : ∀ x, 0 ≤ born x)
    (x : X) (common : w ≤ (overlap x) ^ 2 * born x)
    (meanSq : (law.expect (fun y => (d + 1) * overlap y)) ^ 2 ≤ d * w / 2) :
    d * w / 2 ≤ law.variance (fun y => (d + 1) * overlap y) := by
  have bound := common_outcome_variance_lower law born overlap hd prob born_nonneg x
  have scale := mul_le_mul_of_nonneg_left common (show 0 ≤ d + 1 by positivity)
  linarith only [bound, scale, meanSq, hw]

end QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments
