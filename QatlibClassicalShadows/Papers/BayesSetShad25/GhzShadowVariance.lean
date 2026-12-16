/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variance law of the GHZ direct-fidelity shadow statistic

[BayesSetShad25], Sec. IV D, Observation IV.3 and Eq. (4)
([arXiv:2509.18674v2](https://arxiv.org/abs/2509.18674v2)). Algorithm 2 estimates the GHZ
fidelity from random Pauli measurements with a per-shot statistic supported on the two values
`3/4` and `-3/4`, whose expectation is the fidelity minus one quarter. Appendix H then
determines the per-shot variance as `(1 + 2f)(1 - f) / 2`, which vanishes as the fidelity
approaches one, and Eq. (4) extends this to the N-shot estimator that averages the statistic
and adds one quarter, whose mean squared error is the per-shot variance divided by N.

Following the proof of Appendix H, the two structural facts of Algorithm 2 (the two-point
support of the statistic and its offset expectation) are hypotheses of every statement; the
fidelity `f` is any real value compatible with them.

## Main statements

* `ghz_dfe_variance`: Eq. (3) of Observation IV.3, the per-shot variance formula.
* `ghz_dfe_variance_limit`: the variance tends to zero as the fidelity tends to one.
* `ghz_dfe_estimator_mse_formula`: Eq. (4), the mean squared error of the N-shot estimator.

## References

* [Cha, Kim and Lee, 2025][BayesSetShad25]
-/

set_option autoImplicit false
open scoped BigOperators

namespace Qatlib.Papers.BayesSetShad25.GhzShadowVariance

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- Every value of the two-point statistic of Algorithm 2 squares to `9/16`, since both
`3/4` and `-3/4` do. -/
theorem ghz_dfe_square (F : X → ℝ) (hF : ∀ x, F x = 3 / 4 ∨ F x = -3 / 4) (x : X) :
    F x * F x = 9 / 16 := by
  rcases hF x with h | h <;> rw [h] <;> norm_num

omit [DecidableEq X] in
/-- The variance of a real statistic under a finite distribution is nonnegative, being an
expectation of a square. -/
theorem variance_nonneg_fin (p : FinDist X) (F : X → ℝ) : 0 ≤ variance p F := by
  have hsum : variance p F = ∑ x, p.prob x * (F x - expect p F) ^ 2 := rfl
  rw [hsum]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _))

omit [DecidableEq X] in
/-- Appendix H: because the statistic only takes the values `± 3/4`, its variance is
`9/16 - μ²` where `μ` is its expectation. -/
theorem variance_eq_of_two_point (p : FinDist X) (F : X → ℝ)
    (hF : ∀ x, F x = 3 / 4 ∨ F x = -3 / 4) :
    variance p F = 9 / 16 - (expect p F) ^ 2 := by
  have hsq := ghz_dfe_square F hF
  have hpt : ∀ x, p.prob x * (F x - expect p F) ^ 2
      = (9 / 16 + (expect p F) ^ 2) * p.prob x - 2 * expect p F * (p.prob x * F x) := by
    intro x
    have h1 : (F x - expect p F) ^ 2
        = F x * F x - 2 * expect p F * F x + (expect p F) ^ 2 := by ring
    rw [h1, hsq x]
    ring
  have hexp : ∑ x, p.prob x * F x = expect p F := rfl
  calc variance p F = ∑ x, p.prob x * (F x - expect p F) ^ 2 := rfl
    _ = ∑ x, ((9 / 16 + (expect p F) ^ 2) * p.prob x
        - 2 * expect p F * (p.prob x * F x)) :=
        Finset.sum_congr rfl (fun x _ => hpt x)
    _ = (9 / 16 + (expect p F) ^ 2) * ∑ x, p.prob x
        - 2 * expect p F * ∑ x, p.prob x * F x := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (9 / 16 + (expect p F) ^ 2) - 2 * (expect p F) ^ 2 := by
        rw [p.sum_one, hexp]
        ring
    _ = 9 / 16 - (expect p F) ^ 2 := by ring

omit [DecidableEq X] in
/-- Eq. (3) of Observation IV.3: a per-shot statistic supported on `{3/4, -3/4}` with
expectation `f - 1/4` has variance `(1 + 2f)(1 - f) / 2`. -/
theorem ghz_dfe_variance (p : FinDist X) (F : X → ℝ) (f : ℝ)
    (hF : ∀ x, F x = 3 / 4 ∨ F x = -3 / 4) (hmean : expect p F = f - 1 / 4) :
    variance p F = (1 + 2 * f) * (1 - f) / 2 := by
  rw [variance_eq_of_two_point p F hF, hmean]
  ring

omit [DecidableEq X] in
/-- The variance formula is nonnegative, so any fidelity admitted by the two structural
facts of Algorithm 2 lies in `[-1/2, 1]`. -/
theorem ghz_dfe_fidelity_range (p : FinDist X) (F : X → ℝ) (f : ℝ)
    (hF : ∀ x, F x = 3 / 4 ∨ F x = -3 / 4) (hmean : expect p F = f - 1 / 4) :
    -1 / 2 ≤ f ∧ f ≤ 1 := by
  have hnonneg : 0 ≤ variance p F := variance_nonneg_fin p F
  rw [ghz_dfe_variance p F f hF hmean] at hnonneg
  have hupper : f ≤ 1 := by
    by_contra hcon
    simp only [not_le] at hcon
    have h1 : (0 : ℝ) < 1 + 2 * f := by linarith
    have h3 : (1 + 2 * f) * (f - 1) > 0 := mul_pos h1 (by linarith)
    have hlt : (1 + 2 * f) * (1 - f) < 0 := by nlinarith [h3]
    have hdiv : (1 + 2 * f) * (1 - f) / 2 < 0 :=
      div_neg_of_neg_of_pos hlt two_pos
    linarith
  have hlower : -1 / 2 ≤ f := by
    by_contra hcon
    simp only [not_le] at hcon
    have h4 : (0 : ℝ) < -(1 + 2 * f) := by linarith
    have h5 : (0 : ℝ) < -(f - 1) := by linarith
    have h6 := mul_pos h4 h5
    rw [neg_mul_neg] at h6
    have hlt : (1 + 2 * f) * (1 - f) < 0 := by nlinarith [h6]
    have hdiv : (1 + 2 * f) * (1 - f) / 2 < 0 :=
      div_neg_of_neg_of_pos hlt two_pos
    linarith
  exact ⟨hlower, hupper⟩

/-- The second limit of Observation IV.3: the variance bound `(1 + 2f)(1 - f) / 2` tends to
zero as the fidelity `f` tends to one. -/
theorem ghz_dfe_variance_limit :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ, |f - 1| < δ → |(1 + 2 * f) * (1 - f) / 2| < ε := by
  intro ε hε
  refine ⟨min 1 (2 * ε / 5), lt_min zero_lt_one (div_pos (mul_pos two_pos hε) (by norm_num)), ?_⟩
  intro f hf
  have h1 : |f - 1| < 1 := lt_of_lt_of_le hf (min_le_left 1 (2 * ε / 5))
  have h2 : |f - 1| < 2 * ε / 5 := lt_of_lt_of_le hf (min_le_right 1 (2 * ε / 5))
  have h1le : |f - 1| ≤ 1 := le_of_lt h1
  have h5 : |1 + 2 * f| ≤ 5 := by
    have hrew : (1 : ℝ) + 2 * f = 3 + 2 * (f - 1) := by ring
    have hadd := abs_add_le (3 : ℝ) (2 * (f - 1))
    rw [abs_mul, abs_two] at hadd
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hadd
    calc |1 + 2 * f| = |3 + 2 * (f - 1)| := by rw [hrew]
      _ ≤ 3 + 2 * |f - 1| := hadd
      _ ≤ 3 + 2 * 1 := by nlinarith [abs_nonneg (f - 1), h1le]
      _ = 5 := by norm_num
  have hkey : |(1 + 2 * f) * (1 - f) / 2| = |1 + 2 * f| * |f - 1| / 2 := by
    rw [abs_div, abs_two, abs_mul, abs_sub_comm]
  rw [hkey, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc |1 + 2 * f| * |f - 1| ≤ 5 * |f - 1| :=
        mul_le_mul_of_nonneg_right h5 (abs_nonneg (f - 1))
    _ < 5 * (2 * ε / 5) := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℝ) < 5)
    _ = ε * 2 := by ring

/-- Eq. (4) with the per-state variance kept symbolic: the N-shot estimator of Algorithm 2
averages the per-shot statistic and adds one quarter, so its mean squared error equals the
per-shot variance divided by the number of shots. -/
theorem ghz_dfe_estimator_mse (p : FinDist X) (F : X → ℝ) (f : ℝ) (L : ℕ) (hL : 0 < L)
    (hmean : expect p F = f - 1 / 4) :
    ∑ ω : Fin L → X, p.probOf ω * (avg F ω + 1 / 4 - f) ^ 2 = variance p F / L := by
  have hshift : ∀ ω : Fin L → X, avg F ω + 1 / 4 - f = avg F ω - expect p F := by
    intro ω
    rw [hmean]
    ring
  have hterm : ∀ ω : Fin L → X, p.probOf ω * (avg F ω + 1 / 4 - f) ^ 2
      = p.probOf ω * (avg F ω - expect p F) ^ 2 := by
    intro ω
    rw [hshift ω]
  simp only [hterm]
  exact expect_avg_sub_sq p F hL

/-- Eq. (4) in closed form: the mean squared error of the N-shot GHZ fidelity estimator is
`(1 + 2f)(1 - f) / (2N)`, the per-shot variance of Eq. (3) divided by the shot count. -/
theorem ghz_dfe_estimator_mse_formula (p : FinDist X) (F : X → ℝ) (f : ℝ) (L : ℕ) (hL : 0 < L)
    (hF : ∀ x, F x = 3 / 4 ∨ F x = -3 / 4) (hmean : expect p F = f - 1 / 4) :
    ∑ ω : Fin L → X, p.probOf ω * (avg F ω + 1 / 4 - f) ^ 2
      = (1 + 2 * f) * (1 - f) / (2 * L) := by
  rw [ghz_dfe_estimator_mse p F f L hL hmean, ghz_dfe_variance p F f hF hmean, div_div]

end Qatlib.Papers.BayesSetShad25.GhzShadowVariance
