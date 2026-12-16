/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MonitoredShad23.ReplicaPurity

/-!
# Finite record and replica laws for monitored shadows

These are the finite record ensemble, normalized-effect channel and
replica moment of the [fixed preprint](https://arxiv.org/abs/2307.15011v3).
The laws keep the recorded instrument and the actual input density state
as parameters.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.MonitoredShad23
open Matrix Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate
open scoped BigOperators Kronecker RealInnerProductSpace

/-- The record distribution for the maximally mixed input is the dual ensemble
distribution, and its average normalized effect is maximally mixed. -/
def RecordEnsembleLaw : Prop :=
  ∀ (O : Type) [Fintype O] (d : ℕ)
    (K : O → Operator d) (complete : ∑ b, (K b)ᴴ * K b = 1), d ≠ 0 →
    (∀ o, instrumentProb (Instrument.ofKraus K complete) ((d : ℝ)⁻¹ • (1 : Operator d)) o =
      recordWeight (K o)) ∧
    (∑ o, recordWeight (K o)) = 1 ∧
    (∑ o, weightedState (K o)) = (d : ℝ)⁻¹ • (1 : HermitianMat (Fin d) ℂ)

/-- Equation (11) holds for the actual finite Kraus record. -/
theorem record_ensemble_law : RecordEnsembleLaw := by
  intro O _ d K complete hd
  exact ⟨mixed_record_prob K complete, record_weights_sum K complete hd,
    weighted_states_sum K complete⟩

/-- On any density input the physical normalized-effect preparation equals the
weighted sum of trajectory snapshots with the actual trace-pairing coefficients. -/
def DualChannelLaw : Prop :=
  ∀ (O : Type) [Fintype O] (d : ℕ)
    (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1), d ≠ 0 →
    ∀ ρ : MState (Fin d),
      prepareRecords K complete (fun o => dualSnapshot (K o)) ρ.M =
        (d : ℝ) • ∑ o, (recordWeight (K o) * ⟪dualSnapshot (K o), ρ.M⟫) • dualSnapshot (K o)

/-- Equations (16) and (17) give the normalized-effect channel. -/
theorem dual_channel_law : DualChannelLaw := by
  intro O _ d K complete hd ρ
  exact dual_shadow_eq_moment K complete hd ρ.M

/-- The dual channel can be read from the second replica moment, and the swap trace
of that moment gives the average normalized-effect purity. -/
def ReplicaMomentLaw : Prop :=
  ∀ (O : Type) [Fintype O] (d : ℕ)
    (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1), d ≠ 0 →
    (∀ ρ : MState (Fin d),
      (prepareRecords K complete (fun o => dualSnapshot (K o)) ρ.M).mat =
        (d : ℝ) • Matrix.traceRight (((1 : Operator d) ⊗ₖ ρ.M.mat) * replicaMoment K)) ∧
    Matrix.trace (swapRegisterMatrix d * replicaMoment K) =
      ∑ o, recordWeight (K o) • Matrix.trace ((dualSnapshot (K o)).mat * (dualSnapshot (K o)).mat)

/-- Equations (18) and (19) hold for the actual second moment and swap map. -/
theorem replica_moment_law : ReplicaMomentLaw := by
  intro O _ d K complete hd
  exact ⟨fun ρ => dual_shadow_eq_partial_trace K complete hd ρ.M,
    replica_moment_average_purity K⟩

end Qatlib.Papers.MonitoredShad23
