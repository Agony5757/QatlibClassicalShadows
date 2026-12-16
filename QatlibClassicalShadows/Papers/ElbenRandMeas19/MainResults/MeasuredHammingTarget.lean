/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.ProductMeasurement

/-!
# The measured local Hamming overlap

[ElbenRandMeas19], Eq. (34). The local random-unitary formula pairs two
preparations at a common product setting. The finite setting law realizes the
column second-moment hypothesis.
-/

@[expose] public section

namespace Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false
set_option warningAsError true

/-- The actual paired-Born Hamming statistic has mean equal to the real trace overlap. -/
def MeasuredHammingOverlap : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] {n d D : ℕ}
    (e : Fin D ≃ (Fin n → Fin d)) (_hd : 0 < d)
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (_mom : ∀ i (b : Fin d), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s, b)))
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ),
    (sharedSettingPair (independentSampleLaw μ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) σ hσ)).expect
      (fun t => (d : ℝ)^n * (-(d : ℝ))^(-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) =
        (ρ * σ).trace.re

/-- Apply the common-setting overlap theorem to the paired physical records. -/
theorem measured_hamming_target : MeasuredHammingOverlap := by
  intro S instS eqS n d D e hd μ U hU mom ρ σ hρ hσ
  exact measured_hamming_overlap e hd μ U hU mom ρ σ hρ hσ

end Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
