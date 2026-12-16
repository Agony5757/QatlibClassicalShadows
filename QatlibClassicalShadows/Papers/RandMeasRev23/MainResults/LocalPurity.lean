/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.ProductMeasurement

import Mathlib.Tactic.Ring

/-!
# Purity from paired local measurements

[RandMeasRev23], Eq. (82), as a finite product of local projective
second-moment ensembles. At each site the setting is sampled once.
The two readouts are conditionally independent Born samples of the
same density operator in the resulting product basis. This is the
coupling used in [ElbenRandMeas19], Eq. (34).
-/

@[expose] public section

namespace Qatlib.Papers.RandMeasRev23.MainResults.LocalPurity

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel

set_option autoImplicit false

/-- The signed Hamming score on two same-setting qubit readouts has mean
equal to the input purity when the local bases have the projective second moment. -/
def SameSettingPurity : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] {n D : ℕ}
    (e : Fin D ≃ (Fin n → Fin 2))
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (_mom : ∀ i (b : Fin 2),
      HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s, b)))
    (ρ : Operator D) (hρ : IsDensityOperator ρ),
    (sharedSettingPair (independentSampleLaw μ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ)).expect
      (fun t => (2 : ℝ)^n * (-(2 : ℝ))^(-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) =
        (ρ ^ 2).trace.re

/-- Specialize the local two-state overlap identity to qubit bases and two
preparations of one density operator. -/
theorem proves_same_setting_purity : SameSettingPurity := by
  intro S instS eqS n D e μ U hU mom ρ hρ
  simpa only [Nat.cast_ofNat, pow_two] using
    measured_hamming_overlap e (by decide : 0 < 2) μ U hU mom ρ ρ hρ hρ

/-- The ordered two-qubit Hamming sum at a fixed basis, with the corrected
coefficients of [RandMeasRev23], Eq. (83). The arguments are the four joint
probabilities in computational order. -/
theorem two_qubit_hamming_expansion (p00 p01 p10 p11 : ℝ) :
    p00^2 + p01^2 + p10^2 + p11^2
      - (p00*p01 + p00*p10 + p01*p11 + p10*p11)
      + (p00*p11 + p01*p10)/2 =
    (9/16)*(p00-p01-p10+p11)^2
      + (3/16)*((p00+p01-p10-p11)^2 + (p00-p01+p10-p11)^2)
      + (1/16)*(p00+p01+p10+p11)^2 := by ring

end Qatlib.Papers.RandMeasRev23.MainResults.LocalPurity
