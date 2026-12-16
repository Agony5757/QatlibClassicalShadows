/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.PauliShadowStatistics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The cross term in a two-term Pauli shadow second moment

The second moment used in the shot estimate of the Ma–Liu efficiency comparison
has a nonzero cross term even for distinct, disjoint Pauli observables on a product
state. The example takes both coefficients equal to one half.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped ComplexOrder
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.ShadowFront25.PauliCostMoments

/-- The local ground-state projector for a computational-basis qubit. -/
def zeroState : Operator 2 :=
  Matrix.diagonal fun i : Fin 2 => if i = 0 then 1 else 0

/-- The ground-state projector is a physical density operator. -/
theorem zeroState_density : IsDensityOperator zeroState := by
  constructor
  · exact Matrix.PosSemidef.diagonal (fun i => by
      fin_cases i <;> norm_num)
  · norm_num [zeroState, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- The coefficient of the Pauli observable on the Z axis. -/
def zCoefficient (axis : Fin 3) : ℝ :=
  if axis = 2 then 1 else 0

/-- The physical local snapshot readout for the Z observable. -/
def zReadout := pauliSnapshotValue 0 zCoefficient

/-- The local law is the measured Pauli instrument on the ground state. -/
noncomputable def localLaw := pauliRecordDist zeroState zeroState_density

/-- The physical joint law is the measured product of two ground-state qubits. -/
noncomputable def jointLaw :=
  independentSampleLaw (fun _ : Fin 2 => localLaw)

/-- The measured two-qubit Kraus branch realizes the product law used in the example. -/
theorem jointLaw_born (record : Fin 2 → Fin 3 × Bool) :
    (Matrix.trace (pauliProductRecordKraus record * pauliProductDensity (fun _ : Fin 2 => zeroState)
      * (pauliProductRecordKraus record)ᴴ)).re = jointLaw.prob record :=
  pauliProductRecordKraus_trace (fun _ : Fin 2 => zeroState) (fun _ => zeroState_density) record

/-- The two terms are respectively half the local Z observable on each site. -/
noncomputable def halfSum := weightedSampleSum (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => zReadout)

private theorem groundZ : pauliExpectation 2 zeroState = 1 := by
  rw [pauliExpectation, pauliMatrix_two, trace_pauliZ_mul]
  norm_num [zeroState, Matrix.diagonal_apply]

private theorem zWeighted : (∑ axis : Fin 3, zCoefficient axis * pauliExpectation axis zeroState)
    = 1 := by
  norm_num [Fin.sum_univ_three, zCoefficient, groundZ]

private theorem zSquared : (∑ axis : Fin 3, (zCoefficient axis)^2) = 1 := by
  norm_num [Fin.sum_univ_three, zCoefficient]

/-- The first two raw moments of a physical single-qubit Z readout are one and three. -/
theorem localZ_moments : localLaw.expect zReadout = 1 ∧
    localLaw.expect (fun record => (zReadout record)^2) = 3 := by
  have h := pauli_shadow_mean_second_moment zeroState zeroState_density 0 zCoefficient
  constructor
  · change (pauliRecordDist zeroState zeroState_density).expect (pauliSnapshotValue 0 zCoefficient) = 1
    rw [h.2.1, pauliObservable_trace_re zeroState zeroState_density 0 zCoefficient, zWeighted, zero_add]
  · change (pauliRecordDist zeroState zeroState_density).expect
      (fun record => (pauliSnapshotValue 0 zCoefficient record)^2) = 3
    rw [h.2.2.1, zWeighted, zSquared]
    norm_num

/-- The actual uncentered moment includes the cross term of two disjoint Pauli terms. -/
theorem halfSum_second_moment : jointLaw.expect (fun record => (halfSum record)^2) = 2 := by
  have hv : localLaw.variance zReadout = 2 := by
    rw [FinDist.variance_eq_expect_sq_sub, localZ_moments.1, localZ_moments.2]
    norm_num
  have hmean : jointLaw.expect halfSum = 1 := by
    unfold jointLaw halfSum
    rw [independent_weighted_expectation]
    norm_num [Fin.sum_univ_two, localZ_moments.1]
  have hvar : jointLaw.variance halfSum = 1 := by
    unfold jointLaw halfSum
    rw [independent_weighted_variance]
    norm_num [Fin.sum_univ_two, hv]
  rw [FinDist.variance_eq_expect_sq_sub, hmean] at hvar
  linarith

/-- The diagonal expression in the source is too small at this physical product state. -/
theorem diagonal_second_moment_underestimates :
    2 * (1 / 2 : ℝ)^2 * 3 < jointLaw.expect (fun record => (halfSum record)^2) := by
  rw [halfSum_second_moment]
  norm_num

end Qatlib.Papers.ShadowFront25.PauliCostMoments
