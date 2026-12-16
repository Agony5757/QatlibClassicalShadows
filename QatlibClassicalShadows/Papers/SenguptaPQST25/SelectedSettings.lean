/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliRecords

/-!
# Selected product Pauli settings for two-qubit partial tomography

The two five-setting families use different single-wire Pauli basis choices.
Their hit counts identify the traceless words supported by each two-qubit
partial tomography family.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel

namespace Qatlib.Papers.SenguptaPQST25.SelectedSettings

/-- The family for diagonal and jointly active matrix entries. The axes 0, 1, and 2
are respectively the locked local X, Y, and Z basis programs. -/
def diagonalPairSettings : Fin 5 → Fin 3 × Fin 3 :=
  ![(2, 2), (0, 0), (0, 1), (1, 0), (1, 1)]

/-- The family for singly active matrix entries. -/
def singleActiveSettings : Fin 5 → Fin 3 × Fin 3 :=
  ![(2, 2), (0, 2), (2, 0), (2, 1), (1, 2)]

/-- Read the two local axis labels in order. -/
def settingAxes (a : Fin 3 × Fin 3) : Fin 2 → Fin 3 :=
  ![a.1, a.2]

/-- An identity factor always matches. A Pauli factor matches its own axis. -/
def compatible (word : Option (Fin 3) × Option (Fin 3)) (a : Fin 3 × Fin 3) : Bool :=
  (word.1.isNone || word.1 == some a.1) && (word.2.isNone || word.2 == some a.2)

/-- The number of settings that observe the specified Pauli word. -/
def compatibleCount (settings : Fin 5 → Fin 3 × Fin 3)
    (word : Option (Fin 3) × Option (Fin 3)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 => compatible word (settings i))).card

/-- An X or Y factor is active. -/
def activeFactor : Option (Fin 3) → ℕ
  | none => 0
  | some a => if a = 2 then 0 else 1

/-- Count the sites whose Pauli factor can flip the computational bit. -/
def activeOrder (word : Option (Fin 3) × Option (Fin 3)) : ℕ :=
  activeFactor word.1 + activeFactor word.2

/-- Every traceless diagonal or jointly active Pauli word has one hit in the first family. -/
theorem diagonal_pair_unique :
    ∀ word : Option (Fin 3) × Option (Fin 3),
      word ≠ (none, none) → (activeOrder word = 0 ∨ activeOrder word = 2) →
        compatibleCount diagonalPairSettings word = 1 := by
  decide

/-- Every singly active Pauli word has one hit in the second family. -/
theorem single_active_unique :
    ∀ word : Option (Fin 3) × Option (Fin 3), activeOrder word = 1 →
      compatibleCount singleActiveSettings word = 1 := by
  decide

/-- The identity pairs with all settings in either family. -/
theorem identity_hits :
    compatibleCount diagonalPairSettings (none, none) = 5 ∧
      compatibleCount singleActiveSettings (none, none) = 5 := by
  decide

/-- The word X ⊗ I appears in two settings of the other family, so the
unique-hit statements are restricted to their selected active orders. -/
theorem single_active_other_family :
    compatibleCount diagonalPairSettings (some 0, none) = 2 := by
  decide

/-- Each chosen pair is a well-formed actual local circuit with four measurement leaves. -/
theorem selected_circuit (a : Fin 3 × Fin 3) :
    observedWellFormed (tensorPauliProgram 2 (settingAxes a)) ∧
      observedLeafCount (tensorPauliProgram 2 (settingAxes a)) = 4 := by
  obtain ⟨wellFormed, leaves, -⟩ := tensor_pauli_actual_local_program 2 (settingAxes a)
  exact ⟨wellFormed, leaves⟩

end Qatlib.Papers.SenguptaPQST25.SelectedSettings
