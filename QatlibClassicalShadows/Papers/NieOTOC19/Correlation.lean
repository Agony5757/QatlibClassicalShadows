/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.VermOTOC18.GlobalProtocol.FiniteDesign
public import Mathlib.Analysis.Real.Sqrt

/-!
# The global randomized correlation in the NMR protocol

[NieOTOC19], §II, Eq. (4), uses the geometric mean of the unperturbed and
perturbed second moments. For an exact projective second moment these two
normalizers agree, so the ratio specializes to the ideal OTOC proved in
the finite-design measurement model. The experimental pulse ensemble and
the finite-sample ratio introduce separate approximation questions.
-/

@[expose] public section

namespace Qatlib.Papers.NieOTOC19.Correlation

open Matrix Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.VermOTOC18.GlobalProtocol

variable {S O : Type} [Fintype S] [Fintype O] {D : ℕ}

/-- The recorded-score product within a shared setting, averaged over settings. -/
noncomputable def pairedMoment (μ : FinDist S) (p q : S → FinDist O) (score : O → ℝ) : ℝ :=
  (sharedSettingPair μ p q).expect (fun z => score z.2.1 * score z.2.2)

/-- Equation (4) uses the product of the two arm second moments under a square root. -/
noncomputable def geometricCorrelation (μ : FinDist S) (p q : S → FinDist O) (score : O → ℝ) :
    ℝ :=
  pairedMoment μ p q score /
    Real.sqrt (pairedMoment μ p p score * pairedMoment μ q q score)

/-- Both arm second moments equal the same positive ideal value. The geometric
normalization of the physically scored correlation therefore gives the OTOC. -/
theorem ideal_geometric_correlation (μ : FinDist S) (E : FinitePOVM O D) (score : O → ℝ)
    (u : S → Operator D) (hU : ∀ s, IsUnitaryMatrix (u s))
    (ρ : Operator D) (hρ : IsPureDensityOperator ρ)
    (design : HasProjectiveMoment μ (fun s => evolved (u s) ρ))
    (T V : Operator D) (hT : IsUnitaryMatrix T) (hV : IsUnitaryMatrix V)
    (hD : 0 < D)
    (hWh : (readoutObservable E score).IsHermitian)
    (hWt : (readoutObservable E score).trace = 0)
    (hWn : readoutObservable E score ≠ 0) :
    let p := forwardReadout E u hU ρ hρ T hT
    let q := forwardReadout E u hU ρ hρ (T * V) (unitary_mul T V hT hV)
    let W := readoutObservable E score
    let A := Tᴴ * W * T
    (pairedMoment μ p p score = pairedMoment μ q q score) ∧
      0 < pairedMoment μ p p score ∧
      ((geometricCorrelation μ p q score : ℝ) : ℂ) =
        (A * (Vᴴ * A * V)).trace / (W * W).trace := by
  dsimp only
  have hp := global_born_otoc μ E score u hU ρ hρ design T V hT hV hD hWh hWt hWn
  have hq := global_born_otoc μ E score u hU ρ hρ design (T * V) V
    (unitary_mul T V hT hV) hV hD hWh hWt hWn
  dsimp only at hp hq
  have heq : pairedMoment μ (forwardReadout E u hU ρ hρ T hT)
      (forwardReadout E u hU ρ hρ T hT) score =
      pairedMoment μ (forwardReadout E u hU ρ hρ (T * V) (unitary_mul T V hT hV))
        (forwardReadout E u hU ρ hρ (T * V) (unitary_mul T V hT hV)) score :=
    hp.2.1.trans hq.2.1.symm
  have hpos : 0 < pairedMoment μ (forwardReadout E u hU ρ hρ T hT)
      (forwardReadout E u hU ρ hρ T hT) score := hp.2.2.1
  refine ⟨heq, hpos, ?_⟩
  rw [geometricCorrelation, ← heq, ← pow_two, Real.sqrt_sq (le_of_lt hpos)]
  exact hp.2.2.2

end Qatlib.Papers.NieOTOC19.Correlation
