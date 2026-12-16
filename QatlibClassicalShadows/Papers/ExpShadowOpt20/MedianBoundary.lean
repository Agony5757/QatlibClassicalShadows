/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic

/-!
# A finite boundary for the printed median bound

[Struchalin et al., Appendix B, Eq. (B5)](https://arxiv.org/pdf/2008.05234v1#page=9).
Three independent Bernoulli observations form three batches of size one.
The exact majority tail at the printed non-strict threshold exceeds the
stated exponential bound.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.ExpShadowOpt20.MedianBoundary

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

/-- A Bernoulli observation has probability one fifth of returning one. -/
def bernoulli : FinDist Bool where
  prob b := if b then 1 / 5 else 4 / 5
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

/-- The numerical score is one on success and zero otherwise. -/
def score (b : Bool) : ℝ := if b then 1 else 0

/-- The joint mass on three independent observations is the product of their masses. -/
def tapeLaw : FinDist (Bool × Bool × Bool) where
  prob t := bernoulli.prob t.1 * bernoulli.prob t.2.1 * bernoulli.prob t.2.2
  nonneg t := mul_nonneg (mul_nonneg (bernoulli.nonneg _) (bernoulli.nonneg _))
    (bernoulli.nonneg _)
  sum_one := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool, bernoulli]

/-- The median of three binary singleton-batch means is their majority. -/
def median (t : Bool × Bool × Bool) : ℝ :=
  score ((t.1 && t.2.1) || (t.1 && t.2.2) || (t.2.1 && t.2.2))

/-- The one-observation mean and variance on the Bernoulli example are exact. -/
theorem moments : bernoulli.expect score = 1 / 5 ∧ bernoulli.variance score = 4 / 25 := by
  norm_num [FinDist.variance, FinDist.expect, Fintype.sum_bool, bernoulli, score]

/-- The non-strict deviation event at four fifths has mass thirteen over one hundred
twenty-five, under exactly the product law on the three singleton batches. -/
theorem median_tail :
    (∑ t : Bool × Bool × Bool,
      if (4 / 5 : ℝ) ≤ |median t - bernoulli.expect score| then tapeLaw.prob t else 0) =
      13 / 125 := by
  rw [moments.1]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, tapeLaw, median, bernoulli, score]

/-- For three observations and three singleton batches the deviation mass exceeds the
exponential bound in Eq. (B5). Its prescribed batch relation has
logarithm of the reciprocal bound equal to three. -/
theorem printed_failure :
    let δ := Real.exp (-(3 : ℝ) * (4 / 5 : ℝ) ^ 2 / (4 * bernoulli.variance score))
    Real.log (1 / δ) = 3 ∧
    δ < ∑ t : Bool × Bool × Bool,
      if (4 / 5 : ℝ) ≤ |median t - bernoulli.expect score| then tapeLaw.prob t else 0 := by
  dsimp
  rw [moments.2, median_tail]
  have exponent : -(3 : ℝ) * (4 / 5 : ℝ) ^ 2 / (4 * (4 / 25)) = -3 := by norm_num
  rw [exponent]
  constructor
  · rw [one_div, ← Real.exp_neg, Real.log_exp]
    norm_num
  · have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have hp : (3 / 2 : ℝ) ^ 6 ≤ (Real.exp (1 / 2)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 6
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith

end Qatlib.Papers.ExpShadowOpt20.MedianBoundary
