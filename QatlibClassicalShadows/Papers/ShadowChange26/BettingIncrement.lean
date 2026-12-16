/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Basic.Real.Basic

/-!
# Betting increments of the eSCD detection rule

Section 3.3 of arXiv:2602.11846v1 defines the one-step capital multiplier of
the betting rule as `Lt = 1 + lamt ôt` (Eq. (24)), with the predictable betting
parameter confined to `Λ = (-u⁻¹, -l⁻¹)` where the estimate `ôt` is confined
to `[l, u]` almost surely. This module records the two arithmetic laws of
Eq. (24) used in the proof of Theorem 1 (ARL control, Sec. 3.4.1 and
Appendix C): the expected increment equals one for a zero-mean pre-change
estimate, and every increment is nonnegative under the betting range. Only
these one-step laws are covered; the multiplicative accumulation (25)-(27),
the stopping rule (29) and the ARL bound (30) are not formalized here.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ShadowChange26.BettingIncrement

open MeasureTheory

/-- Eq. (24) of arXiv:2602.11846v1: under a pre-change zero-mean observable,
the one-step capital increment has expectation one. -/
theorem capital_increment_mean {Ω : Type*} [MeasureSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lam : ℝ) (o : Ω → ℝ)
    (ho : Integrable o μ) (hmean : ∫ x, o x ∂μ = 0) :
    ∫ x, 1 + lam * o x ∂μ = 1 := by
  have hconst : ∫ x, (1 : ℝ) ∂μ = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [integral_add (integrable_const 1) (ho.const_mul lam), hconst,
    integral_const_mul lam o, hmean]
  ring

/-- The betting range in Eq. (24) makes every capital increment nonnegative whenever
the estimator is confined to `[l, u]` with `l < 0 < u`. -/
theorem capital_increment_nonneg {lam o l u : ℝ}
    (hl : l < 0) (hu : 0 < u) (hlamlower : -1 / u < lam) (hlamupper : lam < -1 / l)
    (hol : l ≤ o) (hou : o ≤ u) :
    0 ≤ 1 + lam * o := by
  rcases lt_trichotomy lam 0 with hlam | hlam | hlam
  · have hupper : -1 < lam * u := (div_lt_iff₀ hu).mp hlamlower
    have hbound : lam * u ≤ lam * o := mul_le_mul_of_nonpos_left hou hlam.le
    linarith
  · subst hlam
    norm_num
  · have hlower : -1 < lam * l := by
      have h := mul_lt_mul_of_neg_right hlamupper hl
      rwa [neg_div, neg_mul, div_mul_cancel₀ (1 : ℝ) hl.ne] at h
    have hbound : lam * l ≤ lam * o := mul_le_mul_of_nonneg_left hol hlam.le
    linarith

end Qatlib.Papers.ShadowChange26.BettingIncrement
