/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.SettingMinimum

/-!
# Lower bound on exact Pauli-response settings

The statement records the existing restricted result at its fixed paper
locator. It exposes the same finite model for the ordinary consumer.
-/

public section

set_option autoImplicit false

open Qatlib.Papers.MinCliffMUB24.SettingMinimum

namespace Qatlib.Papers.MinCliffMUB24.SourceStatements

/-- Lower bound on exact Pauli-response settings in the stated finite model. -/
def SettingMinimum : Prop :=
  ∀ (Setting : Type) (qubits : ℕ), 0 < qubits →
    ∀ (ensemble : Finset Setting), ensemble.Nonempty →
      ∀ (visible : Setting → Finset (PauliWord qubits)),
        (∀ setting ∈ ensemble, (visible setting).card ≤ 2 ^ qubits - 1) →
        (∀ label : PauliWord qubits, label ≠ identityWord qubits →
          (2 ^ qubits + 1) * (ensemble.filter (fun setting => label ∈ visible setting)).card =
            ensemble.card) →
        2 ^ qubits + 1 ≤ ensemble.card

/-- The existing paper proof establishes the entire versioned proposition. -/
theorem minimum_from_response : SettingMinimum := fun _ => pauli_response_minimum

end Qatlib.Papers.MinCliffMUB24.SourceStatements
