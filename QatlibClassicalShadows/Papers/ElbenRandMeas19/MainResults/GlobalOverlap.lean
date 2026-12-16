/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.ProjectiveMoment
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.RotatedBornRecords

/-!
# Global purity and overlap from two measurements with one setting

[ElbenRandMeas19], Eq. (4) and Eq. (33). The two physical states may differ.
Every measured column has the second tensor moment of a random pure state;
the states are prepared afresh and measured in the same unitary setting.
-/

@[expose] public section

namespace Qatlib.Papers.ElbenRandMeas19.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
set_option autoImplicit false

variable {S : Type} [Fintype S] {D : ℕ}

/-- Eq. (33), with its global collision score evaluated on the actual Born product
of two fresh preparations conditional on the single selected unitary. -/
theorem global_born_overlap (hD : 0 < D) (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h2 : ∀ b : Fin D, HasProjectiveMoment μ (fun s => ensembleProjector U (s,b)))
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (sharedSettingPair μ (rotatedBornLaw U hU ρ hρ) (rotatedBornLaw U hU σ hσ)).expect
      (fun z => if z.2.1=z.2.2 then (D:ℝ) else -1) = (Matrix.trace (ρ*σ)).re :=
  collision_frame_overlap μ U hU (projective_measurement_frame hD μ U h2) ρ σ hρ hσ

/-- Eq. (4) follows for two preparations of the same density operator. -/
theorem global_born_purity (hD : 0 < D) (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h2 : ∀ b : Fin D, HasProjectiveMoment μ (fun s => ensembleProjector U (s,b)))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (sharedSettingPair μ (rotatedBornLaw U hU ρ hρ) (rotatedBornLaw U hU ρ hρ)).expect
      (fun z => if z.2.1=z.2.2 then (D:ℝ) else -1) = (Matrix.trace (ρ^2)).re := by
  simpa only [pow_two] using global_born_overlap hD μ U hU h2 ρ ρ hρ hρ

end Qatlib.Papers.ElbenRandMeas19.MainResults
