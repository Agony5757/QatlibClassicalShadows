/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BrickShad23.TraceRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on the inverse periodic brickwork frame factor

[BrickShad23], Eqs. (10) and (38), use one periodic trace for full brick
support. The two scalar roots give the estimates in Eqs. (74) and (75)
of Appendix D for all positive numbers of bricks. These are inverse
frame-factor bounds preceding the subtraction of the squared mean.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.BrickShad23.TraceRecurrence

namespace QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds

/-- Eq. (10), obtained by normalizing the periodic trace in Eq. (38) at
`2 * (k + 1)` qubits. -/
noncomputable def periodicFactor (k : ℕ) : ℝ :=
  periodicTrace k / (300 : ℝ) ^ (k + 1)

/-- The normalized roots give the two summands of the periodic frame factor. -/
theorem periodic_factor_eq (k : ℕ) :
    periodicFactor k =
      ((5 + Real.sqrt 41) / 50) ^ (k + 1) + ((5 - Real.sqrt 41) / 50) ^ (k + 1) := by
  rw [periodicFactor, periodic_formula, add_div, ← div_pow, ← div_pow]
  simp only [positiveRoot, negativeRoot]
  congr 2 <;> ring

/-- Eqs. (74) and (75) for the fully supported periodic case with `2 * (k + 1)`
qubits. The output also certifies that taking the reciprocal is valid. -/
theorem periodic_inverse_bounds (k : ℕ) :
    0 < periodicFactor k ∧
      (4 / 5 : ℝ) * 2 ^ (2 * (k + 1)) ≤ (periodicFactor k)⁻¹ ∧
      (periodicFactor k)⁻¹ ≤ (6 / 5 : ℝ) * (21 / 10) ^ (2 * (k + 1)) := by
  set a : ℝ := (5 + Real.sqrt 41) / 50
  set b : ℝ := (5 - Real.sqrt 41) / 50
  have hsq : (Real.sqrt 41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 41 := Real.sqrt_nonneg _
  have hslo : (32 / 5 : ℝ) < Real.sqrt 41 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 41 + 32 / 5 by positivity)]
  have hshi : Real.sqrt 41 < (13 / 2 : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 41 + 13 / 2 by positivity)]
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b ≤ 0 := by dsimp [b]; linarith
  have hr : |b| ≤ a / 6 := by rw [abs_of_nonpos hb]; dsimp [a, b]; linarith
  have hp : |b ^ (k + 1)| ≤ a ^ (k + 1) / 6 := by
    rw [abs_pow]
    calc
      _ ≤ (a / 6) ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) hr _
      _ = (1 / 6 : ℝ) ^ (k + 1) * a ^ (k + 1) := by rw [show a / 6 = (1 / 6 : ℝ) * a by ring, mul_pow]
      _ ≤ (1 / 6 : ℝ) * a ^ (k + 1) := by
        rw [pow_succ]
        gcongr
        simpa using (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num) (n := k))
      _ = _ := by ring
  have hlo : (5 / 6 : ℝ) * a ^ (k + 1) ≤ periodicFactor k := by
    rw [periodic_factor_eq]
    change _ ≤ a ^ (k + 1) + b ^ (k + 1)
    linarith [neg_abs_le (b ^ (k + 1))]
  have hhi : periodicFactor k ≤ (5 / 4 : ℝ) * a ^ (k + 1) := by
    rw [periodic_factor_eq]
    change a ^ (k + 1) + b ^ (k + 1) ≤ _
    linarith [le_abs_self (b ^ (k + 1)), pow_nonneg ha.le (k + 1)]
  have hpos : 0 < periodicFactor k := (by positivity : 0 < (5 / 6 : ℝ) * a ^ (k + 1)).trans_le hlo
  have hcoin : a ≤ (1 / 2 : ℝ) ^ 2 := by dsimp [a]; linarith
  have hrate : ((10 / 21 : ℝ) ^ 2) ≤ a := by dsimp [a]; linarith
  refine ⟨hpos, ?_, ?_⟩
  · calc
      (4 / 5 : ℝ) * 2 ^ (2 * (k + 1)) =
          ((5 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 2) ^ (k + 1))⁻¹ := by
        rw [pow_mul, mul_inv, ← inv_pow, ← inv_pow]
        norm_num
      _ ≤ (periodicFactor k)⁻¹ := by
        apply inv_anti₀ hpos
        exact hhi.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ha.le hcoin _) (by norm_num))
  · calc
      (periodicFactor k)⁻¹ ≤ ((5 / 6 : ℝ) * ((10 / 21 : ℝ) ^ 2) ^ (k + 1))⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hrate _) (by norm_num)).trans hlo
      _ = _ := by
        rw [pow_mul, mul_inv, ← inv_pow, ← inv_pow]
        norm_num

end QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
