/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ZhangBoundEnt23.MeasuredParity

/-!
# The count estimator and its mean over finitely many settings

The measured count law connects the source estimator to distinct-record pairs.
The second statement averages the resulting squared parity means over the
finite sampled settings.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.ZhangBoundEnt23.SourceStatements

open Qatlib.Papers.ZhangBoundEnt23.CountedParity
open Qatlib.Papers.ZhangBoundEnt23.MeasuredParity

/-- The exact count estimator for independently repeated parity measurements at one setting. -/
def MeasuredCount : Prop :=
  ∀ (D : ℕ) (U : Operator D) (_hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (label : Fin D → Bool) (ρ : Operator D) (_hρ : IsDensityOperator ρ)
    (m : ℕ) (_ : 2 ≤ m),
    (∑ ω : Fin m → Bool, (measuredParity U _hU label ρ _hρ).probOf ω * countEstimator ω) =
      (∑ j, instrumentProb (measuredInstrument U _hU) ρ j * parity (label j)) ^ 2

/-- Averaging the conditional estimators over the recorded settings gives the average of the
squared true parity means. -/
def SettingAverage : Prop :=
  ∀ (D r m : ℕ) (U : Fin r → Operator D) (hU : ∀ a, U a ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (label : Fin D → Bool) (ρ : Operator D) (hρ : IsDensityOperator ρ) (_ : 2 ≤ m),
    (∑ a, (∑ ω : Fin m → Bool,
      (measuredParity (U a) (hU a) label ρ hρ).probOf ω * countEstimator ω)) / (r : ℝ) =
    (∑ a, (∑ j, instrumentProb (measuredInstrument (U a) (hU a)) ρ j * parity (label j)) ^ 2) /
      (r : ℝ)

/-- The setting average is exact by applying the conditional result inside the setting sum. -/
theorem measured_setting_average : SettingAverage := by
  intro D r m U hU label ρ hρ hm
  congr 1
  exact Finset.sum_congr rfl fun a _ => measured_parity_second (U a) (hU a) label ρ hρ m hm

end Qatlib.Papers.ZhangBoundEnt23.SourceStatements
