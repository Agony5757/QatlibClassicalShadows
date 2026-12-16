/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Foundations.Information.Statistics.FiniteStats.BornEstimator.EffectNormalize

/-!
# Finite monitored records and their dual state ensemble

A complete family of trajectory Kraus operators induces the record POVM
of [Ippoliti and Khemani](https://arxiv.org/abs/2307.15011v3), Sections II–III.
For its maximally mixed input,
equation (11) assigns each record the trace of its effect divided by the
input dimension. Normalization concerns the nonzero effects. The code below
uses the actual Kraus instrument and gives zero effects zero ensemble mass.
The subentropy and thermodynamic-limit assertions are outside these results.
-/

@[expose] public section

namespace Qatlib.Papers.MonitoredShad23

open Matrix Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.FiniteStats.BornEstimator
open scoped BigOperators ComplexOrder

variable {O : Type*} [Fintype O] {d : ℕ}

/-- The Hermitian effect of one monitored record is the Gram matrix of its Kraus operator. -/
def recordEffect (K : Operator d) : HermitianMat (Fin d) ℂ :=
  ⟨Kᴴ * K, Matrix.isHermitian_conjTranspose_mul_self K⟩

/-- The monitored record effect is positive semidefinite. -/
theorem record_effect_nonneg (K : Operator d) : 0 ≤ recordEffect K :=
  HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_conjTranspose_mul_self K)

/-- A complete family of trajectory Kraus operators defines the record measurement. -/
noncomputable def recordPOVM (K : O → Operator d)
    (complete : ∑ o, (K o)ᴴ * K o = 1) : POVM O (Fin d) where
  mats o := recordEffect (K o)
  nonneg o := record_effect_nonneg (K o)
  normalized := by
    apply HermitianMat.ext
    change (∑ o, recordEffect (K o)).mat = (1 : Operator d)
    rw [HermitianMat.mat_finset_sum]
    exact complete

/-- The actual Kraus instrument's record probability is the trace pairing with the POVM effect. -/
theorem instrument_prob_record (K : O → Operator d)
    (complete : ∑ o, (K o)ᴴ * K o = 1) (ρ : Operator d) (o : O) :
    instrumentProb (Instrument.ofKraus K complete) ρ o =
      (Matrix.trace (((recordPOVM K complete).mats o).mat * ρ)).re := by
  unfold instrumentProb
  rw [Instrument.ofKraus_branch, Matrix.trace_mul_cycle]
  rfl

/-- Equation (11)'s weight for a record effect on the maximally mixed input. -/
noncomputable def recordWeight (K : Operator d) : ℝ := (recordEffect K).trace / (d : ℝ)

/-- The actual record probability on the maximally mixed operator equals the printed weight. -/
theorem mixed_record_prob (K : O → Operator d)
    (complete : ∑ o, (K o)ᴴ * K o = 1) (o : O) :
    instrumentProb (Instrument.ofKraus K complete) ((d : ℝ)⁻¹ • (1 : Operator d)) o =
      recordWeight (K o) := by
  rw [instrument_prob_record, Matrix.mul_smul, mul_one, Matrix.trace_smul, Complex.smul_re]
  change (d : ℝ)⁻¹ * (Matrix.trace (recordEffect (K o)).mat).re = _
  calc
    _ = (d : ℝ)⁻¹ * (recordEffect (K o)).trace :=
      congrArg ((d : ℝ)⁻¹ * ·) (HermitianMat.trace_eq_re_trace (recordEffect (K o))).symm
    _ = recordWeight (K o) := (div_eq_inv_mul _ _).symm

/-- The weights in equation (11) form a probability distribution in positive dimension. -/
theorem record_weights_sum (K : O → Operator d)
    (complete : ∑ o, (K o)ᴴ * K o = 1) (hd : d ≠ 0) :
    ∑ o, recordWeight (K o) = 1 := by
  simp_rw [← mixed_record_prob K complete]
  rw [sum_instrumentProb, Matrix.trace_smul, Complex.smul_re, Matrix.trace_one,
    Fintype.card_fin, Complex.natCast_re, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd)

/-- A nonzero monitored effect has the normalized state prescribed in equation (11). -/
noncomputable def recordState (K : Operator d) (nonzero : recordEffect K ≠ 0) : MState (Fin d) :=
  normalizedEffect (recordEffect K) (record_effect_nonneg K) nonzero

/-- The dual ensemble uses the normalized effect with its printed weight and skips zero effects. -/
noncomputable def weightedState (K : Operator d) : HermitianMat (Fin d) ℂ := by
  classical
  exact if h : recordEffect K ≠ 0 then recordWeight K • (recordState K h).M else 0

/-- Weighting a normalized effect rescales the original effect by the inverse dimension. -/
theorem weighted_state_eq (K : Operator d) :
    weightedState K = (d : ℝ)⁻¹ • recordEffect K := by
  classical
  unfold weightedState
  split
  · rename_i h
    change recordWeight K • ((recordEffect K).trace⁻¹ • recordEffect K) = _
    rw [recordWeight, div_eq_inv_mul, smul_smul, mul_assoc,
      mul_inv_cancel₀ (effect_trace_pos _ (record_effect_nonneg K) h).ne', mul_one]
  · rename_i h
    simp [not_ne_iff.mp h]

/-- The dual ensemble averages to the maximally mixed input operator. -/
theorem weighted_states_sum (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1) :
    ∑ o, weightedState (K o) = (d : ℝ)⁻¹ • (1 : HermitianMat (Fin d) ℂ) := by
  simp_rw [weighted_state_eq]
  rw [← Finset.smul_sum]
  change (d : ℝ)⁻¹ • (∑ o, (recordPOVM K complete).mats o) = _
  rw [(recordPOVM K complete).normalized]

end Qatlib.Papers.MonitoredShad23
