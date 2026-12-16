/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Randomly choosing a commuting group in Hadfield et al., Appendix A.2

The readout distribution may depend on the group. The score on a randomly selected
group is its observed energy divided by its selection probability.

See [HadfieldLoc20].
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped BigOperators
namespace Qatlib.Papers.HadfieldShad20.MainResults.ConditionalGroups

variable {K X : Type} [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X]

omit [DecidableEq K] [DecidableEq X] in
/-- The expectation in the actual random-group/conditional measurement record. -/
theorem group_expect (p : FinDist K) (q : K → FinDist X) (f : K → X → ℝ) :
    (jointLaw p q).expect (fun z => f z.1 z.2) =
      p.expect (fun k => (q k).expect (f k)) := by
  simp [FinDist.expect, Fintype.sum_prod_type, jointLaw, Finset.mul_sum, mul_assoc]

/-- The second moment splits into the mean within-group variance and the
variance of the conditional means under the actual group selection. -/
theorem group_variance (p : FinDist K) (q : K → FinDist X) (f : K → X → ℝ) :
    (jointLaw p q).variance (fun z => f z.1 z.2) =
      p.expect (fun k => (q k).variance (f k)) +
        p.variance (fun k => (q k).expect (f k)) := by
  simp only [FinDist.variance_eq_expect_sq_sub]
  rw [group_expect p q f, group_expect p q (fun k x => (f k x)^2)]
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib]
  ring

omit [DecidableEq K] [DecidableEq X] in
/-- With positive selection probabilities, importance weighting recovers the
sum of the conditional mean group energies. -/
theorem grouped_energy_mean (p : FinDist K) (q : K → FinDist X)
    (y : K → X → ℝ) (h : ∀ k, 0 < p.prob k) :
    (jointLaw p q).expect (fun z => y z.1 z.2 / p.prob z.1) =
      ∑ k, (q k).expect (y k) := by
  rw [group_expect p q (fun k x => y k x / p.prob k)]
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp [(h k).ne']

/-- The corrected single-shot variance for random group selection. The
within-group term of Eq. (31) is missing the variance of the importance-weighted means. -/
theorem importance_group_variance (p : FinDist K) (q : K → FinDist X)
    (y : K → X → ℝ) (h : ∀ k, 0 < p.prob k) :
    (jointLaw p q).variance (fun z => y z.1 z.2 / p.prob z.1) =
      (∑ k, (q k).variance (y k) / p.prob k) +
        p.variance (fun k => (q k).expect (y k) / p.prob k) := by
  have avg_div (k : K) (g : X → ℝ) (a : ℝ) :
      (q k).expect (fun x => g x / a) = (q k).expect g / a := by
    simp [FinDist.expect, Finset.sum_div, mul_div_assoc]
  have var_div (k : K) :
      (q k).variance (fun x => y k x / p.prob k) = (q k).variance (y k) / (p.prob k)^2 := by
    simp only [FinDist.variance_eq_expect_sq_sub, div_pow, avg_div, sub_div]
  rw [group_variance p q (fun k x => y k x / p.prob k)]
  simp only [avg_div, var_div]
  congr 1
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [(h k).ne']

end Qatlib.Papers.HadfieldShad20.MainResults.ConditionalGroups
