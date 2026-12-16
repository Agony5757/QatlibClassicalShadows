/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two local source corrections in the supplementary material

[BrydgesElbenJurcevic2019], p. 14, converts relative purity error to error in
bits. The coefficient is the reciprocal of the natural logarithm of two.
The p. 17 caption of Fig. 6(a) reverses its fixed-budget division, as can
be checked from the panel (b) allocation also given in the caption.
-/

@[expose] public section

namespace Qatlib.Papers.BrydgesRenyi19.MainResults

set_option autoImplicit false
set_option warningAsError true

/-- A relative overestimate of positive purity has exactly this entropy error in bits. -/
theorem relative_purity_entropy_error (p Δ : ℝ) (hp : 0 < p) (hΔ : 0 ≤ Δ) :
    |-(Real.log (p * (1 + Δ)) / Real.log 2) - (-(Real.log p / Real.log 2))| =
      Real.log (1 + Δ) / Real.log 2 := by
  rw [Real.log_mul hp.ne' (by positivity)]
  have h : -((Real.log p + Real.log (1 + Δ)) / Real.log 2) -
      (-(Real.log p / Real.log 2)) = -(Real.log (1 + Δ) / Real.log 2) := by ring
  rw [h, abs_neg, abs_of_nonneg (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right hΔ))
    (Real.log_nonneg (by norm_num)))]

/-- The slope at zero relative error is the reciprocal of the natural logarithm of two. -/
theorem relative_purity_entropy_slope :
    HasDerivAt (fun Δ : ℝ => Real.log (1 + Δ) / Real.log 2) (1 / Real.log 2) 0 := by
  let shift (x : ℝ) := 1 + x
  have hshift : HasDerivAt shift 1 0 := by
    exact (hasDerivAt_id (0 : ℝ)).const_add 1
  have hlog := (Real.hasDerivAt_log (x := shift 0) (by norm_num [shift])).comp 0 hshift
  simpa [Function.comp_def, shift] using hlog.div_const (Real.log 2)

/-- The coefficient printed in the source cannot equal the slope in bits. -/
theorem printed_entropy_coefficient_ne : Real.log 2 ≠ 1 / Real.log 2 := by
  have hpos := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hlt : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  exact ne_of_lt (hlt.trans ((lt_div_iff₀ hpos).2 (by simpa using hlt)))

/-- The caption's own example uses the fixed budget of 500 settings, with the
division in the order specified in the text, rather than the one printed in panel (a). -/
theorem caption_allocation_at_ten :
    (10 : ℕ) * 50 = 500 ∧ (500 : ℝ) / 10 = 50 ∧ (10 : ℝ) / 500 ≠ 50 := by
  norm_num

end Qatlib.Papers.BrydgesRenyi19.MainResults
