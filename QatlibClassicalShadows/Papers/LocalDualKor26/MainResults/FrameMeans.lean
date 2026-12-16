/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.MeasurementStatisticsDefs

/-! # Fixed duals and independently fitted duals on a finite physical POVM

Korhonen et al., arXiv:2511.02555v2, section II and Appendix C.
A fixed dual is specified by its operator reconstruction on each Hermitian observable.
The evaluation shot uses the source POVM with an arbitrary density operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators
namespace Qatlib.Papers.LocalDualKor26.MainResults.FrameMeans

variable {X : Type} [Fintype X] {d : ℕ}

/-- Observable formed by multiplying each POVM effect by its real recorded score. -/
noncomputable def weightedEffect (E : FinitePOVM X d) (f : X → ℝ) : Operator d :=
  ∑ x, (f x : ℂ) • E.effect x

/-- The actual Born record has mean equal to the density trace of its weighted observable. -/
theorem born_score_mean (E : FinitePOVM X d) (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (f : X → ℝ) : (povmRecordLaw E ρ hρ).expect f =
      (Matrix.trace (weightedEffect E f * ρ)).re := by
  simp only [FinDist.expect, povmRecordLaw_prob, weightedEffect, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Hermitian-observable coefficient in a possibly noncanonical dual frame. -/
noncomputable def coefficient (D : X → Operator d) (A : Operator d) (x : X) : ℝ :=
  (Matrix.trace (D x * A)).re

/-- The source dual equation on the real vector space of Hermitian observables. -/
def IsDual (E : FinitePOVM X d) (D : X → Operator d) : Prop :=
  ∀ A : Operator d, A.IsHermitian → weightedEffect E (coefficient D A) = A

/-- Every fixed dual gives an unbiased sample for any physical input and Hermitian observable. -/
theorem fixed_dual_mean (E : FinitePOVM X d) (D : X → Operator d) (hD : IsDual E D)
    (ρ A : Operator d) (hρ : IsDensityOperator ρ) (hA : A.IsHermitian) :
    (povmRecordLaw E ρ hρ).expect (coefficient D A) = (Matrix.trace (A * ρ)).re := by
  rw [born_score_mean, hD A hA]

/-- The second dual reconstruction in Eq. (2), applied to actual Born records,
follows from the trace pairing and the first operator reconstruction. -/
theorem born_snapshot_mean (E : FinitePOVM X d) (D : X → Operator d)
    (recon : ∀ A : Operator d, ∑ x, Matrix.trace (D x*A) • E.effect x = A)
    (ρ : Operator d) (hρ : IsDensityOperator ρ) :
    ∑ x, ((povmRecordLaw E ρ hρ).prob x : ℂ) • D x = ρ := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro B
  have ht := congrArg (fun A : Operator d => (A*ρ).trace) (recon B)
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul] at ht ⊢
  rw [Matrix.trace_mul_comm ρ B, ← ht]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [povmRecordLaw_prob_complex]
  exact mul_comm _ _

/-- The actual one-shot variance of the fixed-dual score used in Eqs. (3)–(6). -/
theorem fixed_dual_variance (E : FinitePOVM X d) (D : X → Operator d) (hD : IsDual E D)
    (ρ A : Operator d) (hρ : IsDensityOperator ρ) (hA : A.IsHermitian) :
    (povmRecordLaw E ρ hρ).variance (coefficient D A) =
      (Matrix.trace (weightedEffect E (fun x => (coefficient D A x)^2) * ρ)).re -
        (Matrix.trace (A * ρ)).re^2 := by
  classical
  rw [FinDist.variance_eq_expect_sq_sub, fixed_dual_mean E D hD ρ A hρ hA, born_score_mean]

/-- Learn a dual from an arbitrary independent training record. Every allowable training
value selects a valid dual; averaging jointly over training and the new physical shot is unbiased. -/
theorem independent_fit_mean {T : Type} [Fintype T] (train : FinDist T) (E : FinitePOVM X d)
    (D : T → X → Operator d) (hD : ∀ t, IsDual E (D t))
    (ρ A : Operator d) (hρ : IsDensityOperator ρ) (hA : A.IsHermitian) :
    (FinDist.independentPair train (povmRecordLaw E ρ hρ)).expect
      (fun tx => coefficient (D tx.1) A tx.2) = (Matrix.trace (A * ρ)).re := by
  let q := povmRecordLaw E ρ hρ
  have step : (FinDist.independentPair train q).expect
      (fun tx => coefficient (D tx.1) A tx.2) =
        ∑ t, train.prob t * q.expect (coefficient (D t) A) := by
    simp [FinDist.expect, Fintype.sum_prod_type, FinDist.independentPair_prob,
      Finset.mul_sum, mul_assoc]
  rw [step]
  simp only [q, fixed_dual_mean E _ (hD _) ρ A hρ hA]
  rw [← Finset.sum_mul, train.sum_one, one_mul]

end Qatlib.Papers.LocalDualKor26.MainResults.FrameMeans
