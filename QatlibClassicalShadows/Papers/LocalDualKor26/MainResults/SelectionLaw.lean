/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.PauliShadowStatistics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selecting a dual from its own Pauli readout

On the six effects of the qubit Pauli measurement, shifting each canonical
dual operator by a scalar identity depending on its axis can preserve the
mean of every observable on every state. Using the evaluation axis itself
to select the shift changes the mean. This illustrates the independent-data
boundary of Korhonen et al., Appendix C, arXiv:2511.02555v2.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators
namespace Qatlib.Papers.LocalDualKor26.MainResults.SelectionLaw

/-- Axis-matched shifts give +1 in the identity score and the two other axes give −1/2. -/
noncomputable def shift (t a : Fin 3) : ℝ := if t = a then 1 else -1/2

/-- A family of six-outcome qubit dual operators, parameterized by the chosen axis. -/
noncomputable def axisDual (t : Fin 3) (o : Fin 3 × Bool) : Operator 2 :=
  PauliShadow o.2 o.1 + (((shift t o.1/2 : ℝ) : ℂ) • (1 : Operator 2))

/-- Evaluate the actual trace-pairing score of the shifted dual operator. -/
theorem axis_dual_score (c : ℝ) (θ : Fin 3 → ℝ) (t : Fin 3) (o : Fin 3 × Bool) :
    (Matrix.trace (pauliObservable c θ * axisDual t o)).re =
      pauliSnapshotValue c θ o + c * shift t o.1 := by
  rw [axisDual,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_add,
    Matrix.trace_smul,pauliObservable_trace,trace_observable_shadow,smul_eq_mul]
  simp [pauliSnapshotValue, Complex.mul_re]
  ring

/-- For every fixed shift and every physical input the added term has mean zero. -/
theorem fixed_shift_mean (ρ : Operator 2) (hρ : IsDensityOperator ρ) (t : Fin 3) (c : ℝ) :
    (pauliRecordDist ρ hρ).expect (fun o => c * shift t o.1) = 0 := by
  rw [FinDist.expect,Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul]
  simp_rw [(pauli_record_dist_physical ρ hρ _ false).2]
  fin_cases t <;> norm_num [Fin.sum_univ_succ,shift] <;> ring

/-- Choosing the dual in advance preserves the Born expectation of every qubit Pauli observable. -/
theorem fixed_axis_unbiased (ρ : Operator 2) (hρ : IsDensityOperator ρ)
    (t : Fin 3) (c : ℝ) (θ : Fin 3 → ℝ) :
    (pauliRecordDist ρ hρ).expect (fun o => (Matrix.trace (pauliObservable c θ * axisDual t o)).re) =
      (Matrix.trace (pauliObservable c θ * ρ)).re := by
  simp_rw [axis_dual_score]
  have add : (pauliRecordDist ρ hρ).expect (fun o => pauliSnapshotValue c θ o + c * shift t o.1) =
      (pauliRecordDist ρ hρ).expect (pauliSnapshotValue c θ) +
      (pauliRecordDist ρ hρ).expect (fun o => c * shift t o.1) := by
    simp [FinDist.expect,mul_add,Finset.sum_add_distrib]
  rw [add,fixed_shift_mean,add_zero]
  exact (pauli_shadow_mean_second_moment ρ hρ c θ).2.1

/-- Reusing the axis of the scoring record doubles the mean score for the identity. -/
theorem same_shot_identity (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    (pauliRecordDist ρ hρ).expect
      (fun o => (Matrix.trace (pauliObservable 1 (fun _ => 0) * axisDual o.1 o)).re) = 2 := by
  simp_rw [axis_dual_score]
  norm_num [pauliSnapshotValue,shift,FinDist.expect, ← Finset.sum_mul, (pauliRecordDist ρ hρ).sum_one]

end Qatlib.Papers.LocalDualKor26.MainResults.SelectionLaw
