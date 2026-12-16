/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ZhangBoundEnt23.CountedParity
public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.Instrument

/-!
# How basis records give the physical parity law

These results coarse-grain the physical basis record by parity. Both the
conditional mean and its square refer to the measured Born law.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.ZhangBoundEnt23.MeasuredParity

open Qatlib.Papers.ZhangBoundEnt23.CountedParity

/-- Coarse-grain the computational readout of the rotated state by the given parity label. -/
noncomputable def measuredParity {D : ℕ} (U : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (label : Fin D → Bool)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) : FinDist Bool where
  prob := instrumentProb ((measuredInstrument U hU).coarsen label) ρ
  nonneg := instrumentProb_nonneg _ hρ.1
  sum_one := sum_instrumentProb_isDensityOperator _ hρ

/-- The parity mean is the signed sum of the original measured Born probabilities. -/
theorem measured_parity_mean {D : ℕ} (U : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (label : Fin D → Bool)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (measuredParity U hU label ρ hρ).expect parity =
      ∑ j, instrumentProb (measuredInstrument U hU) ρ j * parity (label j) := by
  unfold FinDist.expect
  change (∑ b : Bool, instrumentProb ((measuredInstrument U hU).coarsen label) ρ b * parity b) = _
  rw [← Finset.sum_fiberwise Finset.univ label
    (fun j => instrumentProb (measuredInstrument U hU) ρ j * parity (label j))]
  apply Finset.sum_congr rfl
  intro b _
  rw [instrumentProb_coarsen, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

/-- Independent fresh records from this fixed setting give the exact measured second moment. -/
theorem measured_parity_second {D : ℕ} (U : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (label : Fin D → Bool)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (m : ℕ) (hm : 2 ≤ m) :
    (∑ ω : Fin m → Bool, (measuredParity U hU label ρ hρ).probOf ω * countEstimator ω) =
      (∑ j, instrumentProb (measuredInstrument U hU) ρ j * parity (label j)) ^ 2 := by
  rw [counted_second (measuredParity U hU label ρ hρ) hm, measured_parity_mean]

end Qatlib.Papers.ZhangBoundEnt23.MeasuredParity
