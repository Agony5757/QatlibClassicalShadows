/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ShadowNOQE25.AuxiliaryOverlap

/-- Eq. (22) of arXiv:2504.16008v2: for overlap `z = Sᵢⱼ`, the normalized real
auxiliary overlap is `(1 + z) / 2`; its population contribution recovers `Re z`. -/
theorem real_auxiliary_overlap (z : ℂ) :
    2 * Complex.normSq ((1 + z) / 2) - (1 / 2 : ℝ) * (1 + Complex.normSq z) = z.re := by
  have h : Complex.normSq ((1 + z) / 2) = (1 + Complex.normSq z + 2 * z.re) / 4 := by
    rw [Complex.normSq_div, Complex.normSq_add]
    norm_num [Complex.normSq_apply, Complex.conj_re]
  rw [h]
  ring

/-- Eq. (23) of arXiv:2504.16008v2: the normalized imaginary-versus-real auxiliary
overlap is `(1 - i z) / 2`; its population contribution recovers `Im z`. -/
theorem imaginary_auxiliary_overlap (z : ℂ) :
    2 * Complex.normSq ((1 - Complex.I * z) / 2) - (1 / 2 : ℝ) * (1 + Complex.normSq z) = z.im := by
  have h : Complex.normSq ((1 - Complex.I * z) / 2) = (1 + Complex.normSq z + 2 * z.im) / 4 := by
    rw [show 1 - Complex.I * z = 1 + -(Complex.I * z) by ring,
      Complex.normSq_div, Complex.normSq_add, Complex.normSq_neg, Complex.normSq_mul]
    norm_num [Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
  rw [h]
  ring

end Qatlib.Papers.ShadowNOQE25.AuxiliaryOverlap
