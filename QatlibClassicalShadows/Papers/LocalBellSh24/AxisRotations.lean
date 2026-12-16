/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.LocalBellSh24.DimerHits
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs

/-!
# Clifford rotations for dimer readout

[LocalBellSh24], Secs. 2.1 and 2.2. Each of the six relative axis matchings
can be realized by single-qubit Hadamard and phase gates on the second
site. The measured signs track the phases of conjugated Pauli letters.
-/

@[expose] public section

namespace Qatlib.Papers.LocalBellSh24.AxisRotations

open Matrix
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Papers.LocalBellSh24.DimerHits

/-- The two generators used for one-site Clifford changes of basis. -/
inductive AxisGate
  | h
  | s

/-- The physical two-by-two matrix for an axis generator. -/
noncomputable def gateMatrix : AxisGate → Matrix Bool Bool ℂ
  | .h => Qatlib.Foundations.PureStateMath.Hadamard
  | .s => sGate

/-- The unsigned Pauli letter after conjugation. -/
def rotatedLetter : AxisGate → Pauli1 → Pauli1
  | .h => conjHWord
  | .s => conjSWord

/-- The scalar phase of the conjugated Pauli letter. -/
def letterPhase : AxisGate → Pauli1 → ℂ
  | .h => fun p => Complex.I ^ (conjHPhase p).val
  | .s => fun p => Complex.I ^ (conjSPhase p).val

/-- The composite matrix applies the tail of the list first. -/
noncomputable def rotation : List AxisGate → Matrix Bool Bool ℂ
  | [] => 1
  | gate :: rest => gateMatrix gate * rotation rest

/-- The Pauli letter transported by the composite rotation. -/
def transportedLetter : List AxisGate → Pauli1 → Pauli1
  | [], p => p
  | gate :: rest, p => rotatedLetter gate (transportedLetter rest p)

/-- The scalar phase accumulated by the same composite rotation. -/
def transportedPhase : List AxisGate → Pauli1 → ℂ
  | [], _ => 1
  | gate :: rest, p => transportedPhase rest p * letterPhase gate (transportedLetter rest p)

/-- The Clifford rotation preserves the inner product. -/
theorem rotation_adjoint_mul (gates : List AxisGate) :
    (rotation gates)ᴴ * rotation gates = 1 := by
  induction gates with
  | nil => simp [rotation]
  | cons gate gates ih =>
      have hg : (gateMatrix gate)ᴴ * gateMatrix gate = 1 := by
        cases gate
        · exact hadamard_mul_self'
        · exact sGate_mul_self'
      calc
        (rotation (gate :: gates))ᴴ * rotation (gate :: gates) =
            (rotation gates)ᴴ * ((gateMatrix gate)ᴴ * gateMatrix gate) * rotation gates := by
                simp [rotation, Matrix.conjTranspose_mul, mul_assoc]
        _ = 1 := by simp [hg, ih]

/-- Matrix conjugation agrees with the signed Pauli transport. -/
theorem rotation_conj_pauli (gates : List AxisGate) (p : Pauli1) :
    rotation gates * P1 p * (rotation gates)ᴴ =
      transportedPhase gates p • P1 (transportedLetter gates p) := by
  induction gates with
  | nil => simp [rotation, transportedPhase, transportedLetter]
  | cons gate gates ih =>
      have hg (q : Pauli1) :
          gateMatrix gate * P1 q * (gateMatrix gate)ᴴ =
            letterPhase gate q • P1 (rotatedLetter gate q) := by
        cases gate
        · exact hadamard_conj_P1 q
        · exact sGate_conj_P1 q
      calc
        rotation (gate :: gates) * P1 p * (rotation (gate :: gates))ᴴ =
            gateMatrix gate * (rotation gates * P1 p * (rotation gates)ᴴ) *
              (gateMatrix gate)ᴴ := by simp [rotation, Matrix.conjTranspose_mul, mul_assoc]
        _ = transportedPhase (gate :: gates) p • P1 (transportedLetter (gate :: gates) p) := by
          rw [ih, Matrix.mul_smul, Matrix.smul_mul, hg]
          simp [transportedPhase, transportedLetter, smul_smul]

/-- The labels used by the hit table, in X, Y, Z order. -/
def axisPauli (axis : Fin 3) : Pauli1 :=
  (![Pauli1.X, Pauli1.Y, Pauli1.Z] : Fin 3 → Pauli1) axis

/-- Gate sequences realizing the relative matchings in their table order. -/
def settingGates (setting : Fin 6) : List AxisGate :=
  (![[ ], [.h, .s, .h], [.s], [.h, .s], [.s, .h], [.h]] : Fin 6 → List AxisGate) setting

/-- The six implemented changes of basis realize the axis table used in the
dimer hit probabilities, with phases supplied by `rotation_conj_pauli`. -/
theorem right_rotation_matches (setting : Fin 6) (axis : Fin 3) :
    transportedLetter (settingGates setting) (axisPauli axis) =
      axisPauli (axisMatching setting axis) := by
  fin_cases setting <;> fin_cases axis <;> rfl

/-- Each setting sends the left Pauli label to the matched right label with
its determined phase. Applying the adjoint rotation to the right site
before the standard Bell analyzer realizes the indicated readout basis. -/
theorem physical_setting_matches (setting : Fin 6) (axis : Fin 3) :
    rotation (settingGates setting) * P1 (axisPauli axis) * (rotation (settingGates setting))ᴴ =
      transportedPhase (settingGates setting) (axisPauli axis) • P1 (axisPauli (axisMatching setting axis)) := by
  rw [rotation_conj_pauli, right_rotation_matches]

end Qatlib.Papers.LocalBellSh24.AxisRotations
