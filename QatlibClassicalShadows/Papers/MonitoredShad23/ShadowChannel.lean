/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MonitoredShad23.RecordEffects

/-!
# Measure-and-prepare shadows for monitored records

The measurement in equation (16) of
[Ippoliti and Khemani](https://arxiv.org/abs/2307.15011v3) is the record POVM
of the actual trajectory instrument. The prepared snapshots may be arbitrary
density operators. Choosing the normalized record effect gives the weighted
moment expansion in equation (17), including the case of zero-mass records.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.MonitoredShad23

open Matrix Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open scoped BigOperators ComplexOrder RealInnerProductSpace

variable {O : Type*} [Fintype O] {d : ℕ}

/-- The finite measure-and-prepare output with arbitrary Hermitian snapshots. -/
def prepareRecords (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1)
    (snapshot : O → HermitianMat (Fin d) ℂ) (A : HermitianMat (Fin d) ℂ) :
    HermitianMat (Fin d) ℂ :=
  ∑ o, instrumentProb (Instrument.ofKraus K complete) A.mat o • snapshot o

/-- The prepared output is the trace-pairing formula in equation (16). -/
theorem prepare_records_eq (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1)
    (snapshot : O → HermitianMat (Fin d) ℂ) (A : HermitianMat (Fin d) ℂ) :
    prepareRecords K complete snapshot A = ∑ o, ⟪recordEffect (K o), A⟫ • snapshot o := by
  unfold prepareRecords
  apply Finset.sum_congr rfl
  intro o _
  rw [instrument_prob_record]
  exact congrArg (fun p : ℝ => p • snapshot o)
    (congrArg Complex.re (HermitianMat.inner_eq_trace_mul (R := ℝ) (recordEffect (K o)) A)).symm

/-- The dual snapshot is the normalized effect, with a zero matrix for a record of zero mass. -/
def dualSnapshot (K : Operator d) : HermitianMat (Fin d) ℂ :=
  (recordEffect K).trace⁻¹ • recordEffect K

/-- A nonzero record's dual snapshot is the density operator from equation (11). -/
theorem dual_snapshot_eq_record_state (K : Operator d) (hne : recordEffect K ≠ 0) :
    dualSnapshot K = (recordState K hne).M := rfl

/-- The original effect can be restored from its trace and the dual snapshot. -/
theorem trace_smul_dual_snapshot (K : Operator d) :
    (recordEffect K).trace • dualSnapshot K = recordEffect K := by
  by_cases h : recordEffect K = 0
  · simp [dualSnapshot, h]
  · rw [dualSnapshot, smul_smul,
      mul_inv_cancel₀ (Qatlib.Foundations.FiniteStats.BornEstimator.effect_trace_pos
        _ (record_effect_nonneg K) h).ne', one_smul]

/-- The shadow output using equation (11)'s normalized effects. -/
def dualShadow (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1)
    (A : HermitianMat (Fin d) ℂ) : HermitianMat (Fin d) ℂ :=
  prepareRecords K complete (fun o => dualSnapshot (K o)) A

/-- The weighted moment expression in equation (17) equals the actual measure-and-prepare output. -/
theorem dual_shadow_eq_moment (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1)
    (hd : d ≠ 0) (A : HermitianMat (Fin d) ℂ) :
    dualShadow K complete A =
      (d : ℝ) • ∑ o, (recordWeight (K o) * ⟪dualSnapshot (K o), A⟫) • dualSnapshot (K o) := by
  rw [dualShadow, prepare_records_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [smul_smul]
  congr 1
  rw [← trace_smul_dual_snapshot (K o), real_inner_smul_left]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [recordWeight]
  field_simp

end Qatlib.Papers.MonitoredShad23
