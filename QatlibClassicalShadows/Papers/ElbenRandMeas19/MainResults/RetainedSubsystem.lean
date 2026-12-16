/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.ProductMeasurement
public import QuantumInfo.ForMathlib.Matrix

/-!
# Marginalizing a measured environment in randomized overlap estimation

[ElbenRandMeas19], Sec. II.A, Eq. (5), and Sec. IV.C, Eq. (34). Summing the
environment outcomes on each arm leaves the Born trace of the retained effect
on the partial trace. No product condition is required of either joint input.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker

/-- Marginalizing every outcome of a physical environment measurement leaves the local
expectation on the reduced input. This linear identity holds for every joint operator. -/
theorem sum_environment_born {X Y : Type} [Fintype X] [Fintype Y] {e : ℕ}
    (F : FinitePOVM Y e) (A : Matrix (X × Fin e) (X × Fin e) ℂ) (P : Matrix X X ℂ) :
    (∑ t, (A * (P ⊗ₖ F.effect t)).trace) = (A.traceRight * P).trace := by
  classical
  have complete : (∑ t, P ⊗ₖ F.effect t) = P ⊗ₖ (1 : Operator e) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,← Finset.mul_sum]
    have h := congrArg (fun M : Operator e => M k l) F.effect_sum
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℂ => P i j*z) h
  rw [← Matrix.trace_sum,← Matrix.mul_sum,complete,Matrix.trace_mul_kron_one_right]

/-- Apply the signed Hamming estimator after discarding the observed environment strings.
The environment POVMs may depend on the retained settings, and the two joint inputs may
be entangled. The recovered trace is the overlap of the two retained density operators. -/
theorem marginalized_hamming_overlap {I S Y : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype Y]
    {d e : ℕ} (hd : 0 < d) (μ : I → FinDist S) (U : I → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (mom : ∀ i (b : Fin d), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s,b)))
    (F G : (I → S) → FinitePOVM Y e)
    (A B : Matrix ((I → Fin d) × Fin e) ((I → Fin d) × Fin e) ℂ) :
    (∑ z : I → S × Fin d × Fin d,
      ((∏ i, ((μ i).prob (z i).1 : ℂ)) * ((d:ℂ)^(Fintype.card I) /
        (-(d:ℂ))^(mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
      (∑ t, (A * (productOperator (fun i => ensembleProjector (U i) ((z i).1,(z i).2.1)) ⊗ₖ
        (F (fun i => (z i).1)).effect t)).trace) *
      (∑ t, (B * (productOperator (fun i => ensembleProjector (U i) ((z i).1,(z i).2.2)) ⊗ₖ
        (G (fun i => (z i).1)).effect t)).trace)) = (A.traceRight * B.traceRight).trace := by
  simp_rw [sum_environment_born]
  exact local_hamming_overlap hd μ U hU mom A.traceRight B.traceRight

end Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
