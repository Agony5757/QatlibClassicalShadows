/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MeasuredPauliShadows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite empirical normalization in Pauli readout

The fixed arXiv:2510.25640v1 p. 2 uses the normalization from the same
measurement labels as the numerator. A positive population normalization
permits a zero empirical normalization with three physical qubit records.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped ComplexOrder
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank

namespace Qatlib.Papers.FischerQSE25.RatioEstimation

/-- The maximally mixed qubit is a valid input for the six-outcome Pauli instrument. -/
theorem half_identity_density : IsDensityOperator ((1 / 2 : ℂ) • (1 : Operator 2)) := by
  refine ⟨Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num [Complex.nonneg_iff]), ?_⟩
  norm_num [Matrix.trace_smul, Matrix.trace_one]

/-- Under this state, each physical Pauli record has probability one sixth. -/
theorem half_identity_record (a : Fin 3) (b : Bool) :
    (pauliRecordDist ((1 / 2 : ℂ) • (1 : Operator 2)) half_identity_density).prob (a,b) =
      1 / 6 := by
  have ht : Matrix.trace (PauliProjector a b) = 1 := by
    fin_cases a <;> cases b <;>
      norm_num [PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
  change instrumentProb pauliShadowRecordInstrument ((1 / 2 : ℂ) • (1 : Operator 2)) (a,b) = _
  rw [(pauli_record_kraus_and_mass.2 _ (a,b)).2, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, ht]
  norm_num [Complex.ofReal_div]

/-- Twice the overlap readout takes one on equatorial axes and takes four or minus two on Z. -/
def twiceOverlap (o : Fin 3 × Bool) : ℤ :=
  if o.1 = 2 then if o.2 then 4 else -2 else 1

/-- The first diagonal of the true inverse snapshot is the overlap with the first basis state. -/
theorem overlap_snapshot (a : Fin 3) (b : Bool) :
    (PauliShadow b a 0 0).re = (twiceOverlap (a,b) : ℝ) / 2 := by
  fin_cases a <;> cases b <;>
    norm_num [twiceOverlap, PauliShadow, PauliProjector, pauliMatrix, pauliX, pauliY,
      pauliZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.ofNat_apply]

/-- Every standard record label, with each of the six outcomes occurring once. -/
def recordLabels : List (Fin 3 × Bool) :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

/-- Ordered triples of fresh labels, including repetitions. -/
def recordTriples : List ((Fin 3 × Bool) × (Fin 3 × Bool) × (Fin 3 × Bool)) :=
  recordLabels.flatMap fun a => recordLabels.flatMap fun b => recordLabels.map fun c => (a,b,c)

/-- Fifty-one out of the 216 equiprobable triples have zero empirical overlap. -/
theorem zero_overlap_count :
    recordTriples.length = 216 ∧
    (recordTriples.filter fun (a,b,c) => twiceOverlap a + twiceOverlap b + twiceOverlap c == 0).length = 51 := by
  decide +kernel

/-- The list counts each ordered triple only once. -/
theorem record_triples_distinct : recordTriples.Nodup := by
  decide +kernel

/-- The three true overlap entries sum to zero exactly when the integer lookup does. -/
theorem zero_snapshot_overlap_iff (a b c : Fin 3 × Bool) :
    (PauliShadow a.2 a.1 0 0).re + (PauliShadow b.2 b.1 0 0).re +
      (PauliShadow c.2 c.1 0 0).re = 0 ↔
      twiceOverlap a + twiceOverlap b + twiceOverlap c = 0 := by
  rw [overlap_snapshot, overlap_snapshot, overlap_snapshot, ← add_div, ← add_div,
    div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), zero_mul]
  norm_cast

/-- Three fresh physical record probabilities are multiplied in the event mass. -/
noncomputable def tripleRecordMass (records : (Fin 3 × Bool) × (Fin 3 × Bool) × (Fin 3 × Bool)) : ℝ :=
  let law := pauliRecordDist ((1 / 2 : ℂ) • (1 : Operator 2)) half_identity_density
  law.prob records.1 * law.prob records.2.1 * law.prob records.2.2

/-- The true zero-normalization event under this physical three-record experiment has mass 17/72. -/
theorem zero_snapshot_overlap_mass :
    ((recordTriples.filter fun (a,b,c) => twiceOverlap a + twiceOverlap b + twiceOverlap c == 0)
      |>.map tripleRecordMass).sum = 17 / 72 := by
  have sum_constant (rows : List ((Fin 3 × Bool) × (Fin 3 × Bool) × (Fin 3 × Bool))) :
      (rows.map tripleRecordMass).sum = (rows.length : ℝ) * (1 / 6 * (1 / 6) * (1 / 6)) := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      obtain ⟨⟨a, aSign⟩, ⟨b, bSign⟩, ⟨c, cSign⟩⟩ := row
      simp only [List.map_cons, List.sum_cons, ih, tripleRecordMass, half_identity_record,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  rw [sum_constant, zero_overlap_count.2]
  norm_num

end Qatlib.Papers.FischerQSE25.RatioEstimation
