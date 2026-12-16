/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimizing the approximate reuse objective

[HelsenWalter2023], p. 4 following Equation (6). The source suppresses finite-qubit terms
and uses an upper surrogate for the block variance. Optimizing this scalar objective at
fixed positive cost does not establish optimality for the physical variance itself.
-/

@[expose] public section

namespace Qatlib.Papers.ThriftyShadow22.MainResults

/-- Coefficient in the displayed homeopathic variance approximation. -/
noncomputable def reuseCoefficient (k : ℕ) : ℝ := 30 * (3 / 4 : ℝ) ^ k

/-- The cost-scaled objective, with single-shot variance V and asymptotic coefficient b. -/
noncomputable def reuseObjective (α V b r : ℝ) : ℝ :=
  (α + r - 1) * (V / r + b * (r - 1) / r)

/-- Difference of the objective at any two positive reuse counts. -/
theorem reuse_objective_difference (α V b : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    reuseObjective α V b y - reuseObjective α V b x =
      (y - x) * (b * x * y - (α - 1) * (V - b)) / (x * y) := by
  unfold reuseObjective
  field_simp
  ring

/-- Exact comparison of two admissible candidates, including nonconsecutive integer counts. -/
theorem compare_reuse_cost (α V b : ℝ) {x y : ℝ} (hx : 0 < x) (hlt : x < y) :
    reuseObjective α V b x ≤ reuseObjective α V b y ↔ (α - 1) * (V - b) ≤ b * x * y := by
  have hy := hx.trans hlt
  rw [← sub_nonneg, reuse_objective_difference α V b hx hy,
    le_div_iff₀ (mul_pos hx hy), zero_mul, mul_nonneg_iff_of_pos_left (sub_pos.mpr hlt), sub_nonneg]

/-- The unconstrained interior stationarity condition for the real relaxation. -/
theorem interior_reuse_balance {α V b r : ℝ} (hr : 0 < r)
    (hmin : IsLocalMin (reuseObjective α V b) r) :
    b * r ^ 2 = (α - 1) * (V - b) := by
  have hfirst := ((hasDerivAt_const r α).add (hasDerivAt_id r)).sub_const 1
  have htail := ((hasDerivAt_const r V).div (hasDerivAt_id r) hr.ne').add
    (((hasDerivAt_const r b).mul ((hasDerivAt_id r).sub_const 1)).div (hasDerivAt_id r) hr.ne')
  have der : HasDerivAt (reuseObjective α V b) (b - (α - 1) * (V - b) / r ^ 2) r := by
    apply (hfirst.mul htail).congr_deriv
    dsimp
    field_simp [hr.ne']
    ring
  exact (eq_div_iff (pow_ne_zero 2 hr.ne')).mp (sub_eq_zero.mp (hmin.hasDerivAt_eq_zero der))

/-- The stationary value attains a global minimum on positive real reuse counts.
Equality with any other positive candidate forces the same count. -/
theorem corrected_reuse_optimum {α V b : ℝ} (hb : 0 < b) (hd : 0 < (α - 1) * (V - b))
    {y : ℝ} (hy : 0 < y) :
    let x := Real.sqrt ((α - 1) * (V - b) / b)
    reuseObjective α V b y - reuseObjective α V b x = b * (y - x)^2 / y := by
  let x := Real.sqrt ((α - 1) * (V - b) / b)
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos hd hb)
  have hsq : (α - 1) * (V - b) = b * x ^ 2 := by
    rw [show x ^ 2 = (α - 1) * (V - b) / b from Real.sq_sqrt (div_pos hd hb).le]
    field_simp
  change reuseObjective α V b y - reuseObjective α V b x = b * (y - x)^2 / y
  rw [reuse_objective_difference α V b hx hy, hsq]
  field_simp

/-- The corrected positive square root is the unique minimizer on the positive reals. -/
theorem unique_relaxed_minimum {α V b : ℝ} (hb : 0 < b) (hd : 0 < (α - 1) * (V - b))
    {y : ℝ} (hy : 0 < y) :
    let x := Real.sqrt ((α - 1) * (V - b) / b)
    reuseObjective α V b x ≤ reuseObjective α V b y ∧
      (reuseObjective α V b y = reuseObjective α V b x ↔ y = x) := by
  let x := Real.sqrt ((α - 1) * (V - b) / b)
  have diff : reuseObjective α V b y - reuseObjective α V b x = b * (y - x)^2 / y :=
    corrected_reuse_optimum hb hd hy
  constructor
  · exact sub_nonneg.mp (diff.trans_ge (div_nonneg (mul_nonneg hb.le (sq_nonneg _)) hy.le))
  · constructor
    · intro heq
      by_contra h
      have hpos : 0 < b * (y - x)^2 / y := div_pos (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) hy
      rw [heq, sub_self] at diff
      linarith
    · rintro rfl
      rfl

/-- When the unconstrained balance is at or below the lower feasible endpoint,
one shot per setting minimizes the relaxed objective over all r ≥ 1. -/
theorem one_shot_optimal {α V b r : ℝ} (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hd : (α - 1) * (V - b) ≤ b) :
    reuseObjective α V b 1 ≤ reuseObjective α V b r := by
  rcases hr.eq_or_lt with rfl | h
  · rfl
  · apply (compare_reuse_cost α V b zero_lt_one h).mpr
    simpa using hd.trans (le_mul_of_one_le_right hb hr)

/-- If the balance is at or beyond the upper feasible endpoint, maximal reuse minimizes
the surrogate among the allowed positive counts. -/
theorem maximal_reuse_optimal {α V b r L : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (hL : r ≤ L)
    (hd : b * L ^ 2 ≤ (α - 1) * (V - b)) :
    reuseObjective α V b L ≤ reuseObjective α V b r := by
  rcases hL.eq_or_lt with rfl | h
  · rfl
  · rw [← sub_nonneg, reuse_objective_difference α V b (hr.trans h) hr]
    apply div_nonneg _ (mul_pos (hr.trans h) hr).le
    apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
    have hh := mul_le_mul_of_nonneg_left hL (mul_nonneg hb (hr.trans h).le)
    apply sub_nonpos.mpr
    calc
      b * L * r ≤ b * L * L := hh
      _ = b * L ^ 2 := by ring
      _ ≤ _ := hd

/-- An integer increment helps precisely on the side of the adjacent-product threshold
selected by the sign of the objective difference. -/
theorem adjacent_reuse_comparison (α V b : ℝ) {n : ℕ} (hn : 0 < n) :
    reuseObjective α V b n ≤ reuseObjective α V b ((n : ℝ) + 1) ↔
      (α - 1) * (V - b) ≤ b * n * (n + 1) :=
  compare_reuse_cost α V b (by exact_mod_cast hn) (by linarith)

/-- With a costlier fresh setting and unequal variance coefficients the printed radicand
is strictly negative. The mathematical real square-root equation has no real solution. -/
theorem printed_radicand_negative (k : ℕ) {α V : ℝ} (hα : 1 < α) (hV : V ≠ reuseCoefficient k) :
    (1 - α) * |V - reuseCoefficient k| / reuseCoefficient k < 0 ∧
    ¬ ∃ r : ℝ, r ^ 2 = (1 - α) * |V - reuseCoefficient k| / reuseCoefficient k := by
  have hb : 0 < reuseCoefficient k := by unfold reuseCoefficient; positivity
  have h := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hα)
    (abs_pos.mpr (sub_ne_zero.mpr hV))) hb
  exact ⟨h, fun ⟨r, hr⟩ => (not_lt_of_ge (sq_nonneg r)) (hr.trans_lt h)⟩

end Qatlib.Papers.ThriftyShadow22.MainResults
