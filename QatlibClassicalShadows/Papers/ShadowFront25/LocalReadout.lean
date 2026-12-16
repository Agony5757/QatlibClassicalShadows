/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MeasuredPauliShadows

/-!
# Local Pauli rotation and terminal readout

[ShadowFront25], Section 3.1 and Appendix A.1, rotate each wire into its selected
Pauli basis before computational measurement. The resulting tensor projector
is the effect for the retained bit string, including on entangled inputs.
The rotation budget counts one logical basis-change slot per wire per shot.

[Versioned source](https://arxiv.org/abs/2509.06218v3)
-/

@[expose] public section
namespace Qatlib.Papers.ShadowFront25

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank

/-- The parallel basis-change circuit has one selected one-qubit factor at every wire. -/
noncomputable def shotRotation {n : ℕ} (axes : Fin n → Fin 3) : Operator (2 ^ n) :=
  tensorPauliProduct n (fun wire => pauliBasisMatrix (axes wire))

/-- The computational-basis effect for a complete record of local signs. -/
noncomputable def computationalEffect {n : ℕ} (bits : Fin n → Bool) : Operator (2 ^ n) :=
  tensorPauliProduct n (fun wire => Projector {if bits wire then (0 : Fin 2) else 1})

/-- Every parallel shot rotation is unitary, as each of its one-qubit gates is unitary. -/
theorem shot_rotation_unitary {n : ℕ} (axes : Fin n → Fin 3) :
    shotRotation axes ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, shotRotation,
    tensorPauliProduct_conjTranspose, tensorPauliProduct_mul]
  have h (wire : Fin n) :
      (pauliBasisMatrix (axes wire))ᴴ * pauliBasisMatrix (axes wire) = 1 := by
    have hw := Matrix.mem_unitaryGroup_iff'.mp (pauliBasisMatrix_unitary (axes wire))
    rwa [Matrix.star_eq_conjTranspose] at hw
  simpa only [h] using tensorPauliProduct_one n

/-- The effect after the physical basis rotation is the tensor product of the chosen Pauli
projectors, without any independence assumption on the input register. -/
theorem rotated_bit_effect {n : ℕ} (axes : Fin n → Fin 3) (bits : Fin n → Bool) :
    (shotRotation axes)ᴴ * computationalEffect bits * shotRotation axes =
      tensorPauliProduct n (fun wire => PauliProjector (axes wire) (bits wire)) := by
  simp only [shotRotation, computationalEffect, tensorPauliProduct_conjTranspose,
    tensorPauliProduct_mul, axis_leaf_operator]

/-- Each shot and wire specifies a concrete gate from the shot rotation. -/
noncomputable def scheduledGate {n shots : ℕ} (axes : Fin shots → Fin n → Fin 3)
    (slot : Fin shots × Fin n) : Operator 2 :=
  pauliBasisMatrix (axes slot.1 slot.2)

/-- There are exactly n times shots logical rotation slots, including identities, and omitting
the Z-basis identities gives an upper bound of the same size on executed rotations. -/
theorem rotation_slot_budget {n shots : ℕ} (axes : Fin shots → Fin n → Fin 3) :
    Fintype.card (Fin shots × Fin n) = n * shots ∧
    (Finset.univ.filter fun slot : Fin shots × Fin n => axes slot.1 slot.2 ≠ 2).card
      ≤ n * shots := by
  constructor
  · simp [Nat.mul_comm]
  · simpa [Nat.mul_comm] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Fin shots × Fin n)))
        (p := fun slot => axes slot.1 slot.2 ≠ 2))

end Qatlib.Papers.ShadowFront25
