/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.FrameMeans
public import Qatlib.Concepts.Dynamics.OpenSystems.KrausCompile.BornMoments.IndependentShots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Sample moments of a fixed-dual shadow estimator

Korhonen et al., arXiv:2511.02555v2, Eqs. (5)–(6). Independent Born records are scored with one
fixed dual. The sample mean is unbiased and its variance is the one-shot variance divided by the
number of shots. The variance estimate of Eq. (6) carries no Bessel correction, so its
expectation is the one-shot variance scaled by `(S - 1) / S`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.KrausCompile.BornMoments
open scoped BigOperators

namespace Qatlib.Papers.LocalDualKor26.MainResults.SampleMoments

open Qatlib.Papers.LocalDualKor26.MainResults.FrameMeans

variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}

/-- Eq. (5): the sample mean of a fixed-dual score over `S` independent Born records is
unbiased for the observable expectation. -/
theorem fixed_dual_sample_mean (E : FinitePOVM X d) (D : X → Operator d) (hD : IsDual E D)
    (ρ A : Operator d) (hρ : IsDensityOperator ρ) (hA : A.IsHermitian) (S : ℕ) (hS : 0 < S) :
    (iidLaw (povmRecordLaw E ρ hρ) S).expect (FinDist.avg (coefficient D A)) =
      (Matrix.trace (A * ρ)).re :=
  (iid_average_mean _ S _ hS).trans (fixed_dual_mean E D hD ρ A hρ hA)

/-- The variance of the sample mean is the one-shot variance of Eq. (3) divided by `S`. -/
theorem fixed_dual_sample_variance (E : FinitePOVM X d) (D : X → Operator d) (hD : IsDual E D)
    (ρ A : Operator d) (hρ : IsDensityOperator ρ) (hA : A.IsHermitian) (S : ℕ) (hS : 0 < S) :
    (iidLaw (povmRecordLaw E ρ hρ) S).variance (FinDist.avg (coefficient D A)) =
      ((Matrix.trace (weightedEffect E (fun x => (coefficient D A x)^2) * ρ)).re -
        (Matrix.trace (A * ρ)).re^2) / S := by
  rw [iid_average_variance _ S _ hS, fixed_dual_variance E D hD ρ A hρ hA]

/-- Sum of squared deviations from a value with the correct total. -/
theorem sum_sq_sub_eq (S : ℕ) (a : Fin S → ℝ) (m : ℝ) (h : (∑ k, a k) = S * m) :
    (∑ s, (a s - m)^2) = (∑ s, (a s)^2) - S * m^2 := by
  rw [Finset.sum_congr rfl fun s _ => sub_sq (a s) m, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h2 : (∑ s, 2 * a s * m) = (2 * m) * ∑ s, a s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h3 : (∑ _s : Fin S, m^2) = S * m^2 := by simp
  rw [h2, h3, h]
  ring

/-- The variance estimate of Eq. (6): the mean square of the recorded scores minus the squared
sample mean. -/
noncomputable def empiricalVariance (f : X → ℝ) (S : ℕ) (ω : Fin S → X) : ℝ :=
  FinDist.avg (fun x => (f x)^2) ω - (FinDist.avg f ω)^2

omit [Fintype X] [DecidableEq X] in
/-- The empirical variance is the mean squared deviation from the sample mean. -/
theorem empiricalVariance_eq (f : X → ℝ) (S : ℕ) (ω : Fin S → X) :
    empiricalVariance f S ω = (∑ s, (f (ω s) - FinDist.avg f ω)^2) / S := by
  unfold empiricalVariance FinDist.avg
  by_cases hS : S = 0
  · subst hS
    simp
  · have hne : (S : ℝ) ≠ 0 := by exact_mod_cast hS
    have hm : (∑ k, f (ω k)) = S * ((∑ k, f (ω k)) / S) := by field_simp
    rw [sum_sq_sub_eq S _ _ hm]
    field_simp

/-- Over independent records the Eq. (6) estimate averages to `(1 - 1 / S)` times the one-shot
variance; the printed estimator is biased downwards for finite `S`. -/
theorem empiricalVariance_mean (p : FinDist X) (f : X → ℝ) (S : ℕ) (hS : 0 < S) :
    (iidLaw p S).expect (empiricalVariance f S) = (1 - 1 / S) * p.variance f := by
  have h1 := iid_average_mean p S (fun x => (f x)^2) hS
  have h2 := (iidLaw p S).variance_eq_expect_sq_sub (FinDist.avg f)
  rw [iid_average_variance p S f hS, iid_average_mean p S f hS] at h2
  have hv := p.variance_eq_expect_sq_sub f
  have h3 : (iidLaw p S).expect (fun ω => (FinDist.avg f ω)^2) =
      p.variance f / S + (p.expect f)^2 := by linarith
  have hS0 : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold FinDist.expect empiricalVariance at *
  rw [Finset.sum_congr rfl fun ω _ => mul_sub _ _ _, Finset.sum_sub_distrib, h1, h3, hv]
  field_simp
  ring

end Qatlib.Papers.LocalDualKor26.MainResults.SampleMoments
