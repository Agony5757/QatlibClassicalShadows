/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MeasuredPauliShadows

/-!
# Terminal circuit for the six Pauli effects

[OvercompPovm24], Equation (3), uses a uniform choice among the X, Y and Z
axes and records the computational-basis outcome after the selected basis
change. This realizes the six effects used for the numerical examples.
The subsequent optimization of the dual frame is classical processing.

[Versioned source](https://arxiv.org/abs/2401.18049v1)
-/

@[expose] public section
namespace Qatlib.Papers.OvercompPovm24

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-- After the external random choice, apply its one-qubit change of basis and record the bit. -/
noncomputable def terminalPauli (axis : Fin 3) : ObservedCircuit (Fin 2) :=
  .step (.gate (pauliBasisMatrix axis)) (.measure 2 id fun _ => .halt true)

/-- The terminal circuit branches on the measured bit with one rotation and one measurement. -/
theorem terminal_pauli_leaves (axis : Fin 3) :
    observedKrausLeaves 1 (terminalPauli axis) =
      [⟨Projector {0} * pauliBasisMatrix axis, true, 0, 1, 1, [(2, 0)]⟩,
        ⟨Projector {1} * pauliBasisMatrix axis, true, 0, 1, 1, [(2, 1)]⟩] := by
  simp [terminalPauli, observedKrausLeaves, ObservedKrausLeaf.prepend,
    List.ofFn_succ, List.ofFn_zero, Finset.filter_eq']

/-- The uniformly chosen basis contributes one third of the selected branch's effect. -/
noncomputable def circuitEffect (axis : Fin 3) (positive : Bool) : Operator 2 :=
  let branch := Projector {if positive then (0 : Fin 2) else 1} * pauliBasisMatrix axis
  (1 / 3 : ℂ) • (branchᴴ * branch)

/-- The sampled terminal circuit has exactly the corresponding effect of Equation (3). -/
theorem circuit_effect_eq_pauli (axis : Fin 3) (positive : Bool) :
    circuitEffect axis positive = (1 / 3 : ℂ) • PauliProjector axis positive := by
  let P : Operator 2 := Projector {if positive then (0 : Fin 2) else 1}
  have hP : IsOrthogonalProjector P := by
    unfold P
    exact projector_isOrthogonalProjector _
  change (1 / 3 : ℂ) •
    ((P * pauliBasisMatrix axis)ᴴ * (P * pauliBasisMatrix axis)) = _
  have hstar : Pᴴ = P := hP.2
  rw [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hP.1]
  rw [← Matrix.mul_assoc]
  exact congrArg ((1 / 3 : ℂ) • ·) (axis_leaf_operator axis positive)

/-- The six implemented effects comprise a complete POVM. -/
theorem circuit_effect_sum :
    (∑ record : Fin 3 × Bool, circuitEffect record.1 record.2) = 1 := by
  simpa only [circuit_effect_eq_pauli, pauliRecordKraus_conj_mul] using
    (pauliRecordKraus_complete :
      (∑ record : Fin 3 × Bool, (pauliRecordKraus record)ᴴ * pauliRecordKraus record) = 1)

/-- Each selected terminal circuit is well formed and contains a unitary basis change. -/
theorem terminal_pauli_well_formed (axis : Fin 3) :
    observedWellFormed (terminalPauli axis) :=
  ⟨pauliBasisMatrix_unitary axis, fun _ => trivial⟩

/-- Independent choices of the Pauli basis on all qubits produce the tensor product of the
six-outcome effects, with the joint basis-choice weight equal to one third to the register size. -/
theorem product_circuit_effect {n : ℕ} (record : Fin n → Fin 3 × Bool) :
    tensorPauliProduct n (fun wire => circuitEffect (record wire).1 (record wire).2) =
      (1 / 3 : ℂ) ^ n • tensorPauliProduct n
        (fun wire => PauliProjector (record wire).1 (record wire).2) := by
  simp only [circuit_effect_eq_pauli, tensorPauliProduct_smul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Qatlib.Papers.OvercompPovm24
