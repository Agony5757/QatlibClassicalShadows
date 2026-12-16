/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.FiniteEnsembleShadows

/-!
# Born posterior moments for locally scrambled shadows

The finite measurement-ensemble results give the physical posterior mean and
second moment before any average over input states or change of local basis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.HuLocalShad22.PosteriorMoments

/-- The finite physical version of arXiv:2107.04817v4 Eqs. (13)–(14), before taking a prior
average or using the locally scrambled fusion system. -/
def PosteriorMomentLaw : Prop :=
  ∀ (X : Type) [Fintype X] (D : ℕ) (p : FinDist X) (U : X → Operator D)
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (inverse : Function.Bijective (ensembleMeasurementMap p U))
    (ρ : Operator D) (state : IsDensityOperator ρ) (A : Operator D),
    (∀ record : X × Fin D,
        (ensembleRecordLaw p U hU ρ state).prob record =
          p.prob record.1 * (Matrix.trace (ensembleProjector U record * ρ)).re) ∧
    (ensembleRecordLaw p U hU ρ state).expect (ensembleStatistic p U inverse A) =
      (Matrix.trace (A * ρ)).re ∧
    (ensembleRecordLaw p U hU ρ state).expect (fun record => (ensembleStatistic p U inverse A record)^2) =
      (Matrix.trace (ensembleMomentEffect p U inverse A * ρ)).re

/-- The Born record formula and inverse-snapshot mean and moment are supplied by the finite
measurement ensemble. -/
theorem born_posterior_moment_law : PosteriorMomentLaw := by
  intro X _ D p U hU inverse ρ state A
  exact ⟨(finite_ensemble_actual_kraus_born X D p U hU).2 ρ state,
    ensemble_expect_statistic p U hU inverse ρ state A,
    ensemble_expect_statistic_sq p U hU inverse ρ state A⟩

end Qatlib.Papers.HuLocalShad22.PosteriorMoments
