/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The minimum Pauli setting count

[MinCliffMUB24], Proposition 1 and Appendix A, count phase-free Pauli
observables acquired by distinct Clifford settings. The response
counts enforce coverage of each nonidentity Pauli word.
-/

namespace Qatlib.Papers.MinCliffMUB24.SettingMinimum

open scoped BigOperators

/-- Each position carries the phase-free identity, X, Y or Z Pauli label. -/
abbrev PauliWord (qubits : ℕ) := Fin qubits → Fin 4

/-- The all-identity label has symbol zero at every position. -/
def identityWord (qubits : ℕ) : PauliWord qubits := fun _ => 0

/-- There are four to the n Pauli words before dropping the identity. -/
theorem nonidentity_card (qubits : ℕ) :
    ((Finset.univ : Finset (PauliWord qubits)).erase (identityWord qubits)).card =
      4 ^ qubits - 1 := by
  classical
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Every nonidentity label must be visible from some measured setting. -/
theorem minimum_settings {Setting : Type*} (qubits : ℕ) (positive : 0 < qubits)
    (ensemble : Finset Setting) (visible : Setting → Finset (PauliWord qubits))
    (per_setting : ∀ setting ∈ ensemble, (visible setting).card ≤ 2 ^ qubits - 1)
    (cover : ∀ label : PauliWord qubits, label ≠ identityWord qubits →
      ∃ setting ∈ ensemble, label ∈ visible setting) :
    2 ^ qubits + 1 ≤ ensemble.card := by
  classical
  have hsub : ((Finset.univ : Finset (PauliWord qubits)).erase (identityWord qubits)) ⊆
      ensemble.biUnion visible := by
    intro label hlabel
    exact Finset.mem_biUnion.mpr (cover label (Finset.mem_erase.mp hlabel).1)
  have hcount := Finset.card_le_card hsub
  rw [nonidentity_card] at hcount
  have hsize : 4 ^ qubits - 1 ≤ ensemble.card * (2 ^ qubits - 1) := calc
    _ ≤ (ensemble.biUnion visible).card := hcount
    _ ≤ ∑ setting ∈ ensemble, (visible setting).card := Finset.card_biUnion_le
    _ ≤ ∑ _setting ∈ ensemble, (2 ^ qubits - 1) := Finset.sum_le_sum per_setting
    _ = _ := by simp
  have hfactor : (2 ^ qubits + 1) * (2 ^ qubits - 1) = 4 ^ qubits - 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, Nat.mul_pow, Nat.mul_sub_left_distrib, Nat.mul_one,
        Nat.add_mul, Nat.one_mul]
    omega
  have hpositive : 0 < (2 : ℕ)^qubits - 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    rw [pow_succ]
    have hk : 0 < (2 : ℕ)^k := Nat.pow_pos (by decide)
    omega
  rw [← hfactor] at hsize
  exact Nat.le_of_mul_le_mul_right hsize hpositive

/-- The exact normalized Pauli response in Eq. (A6) forces the setting lower bound. -/
theorem pauli_response_minimum {Setting : Type*} (qubits : ℕ) (positive : 0 < qubits)
    (ensemble : Finset Setting) (nonempty : ensemble.Nonempty)
    (visible : Setting → Finset (PauliWord qubits))
    (per_setting : ∀ setting ∈ ensemble, (visible setting).card ≤ 2 ^ qubits - 1)
    (response : ∀ label : PauliWord qubits, label ≠ identityWord qubits →
      (2 ^ qubits + 1) * (ensemble.filter (fun setting => label ∈ visible setting)).card =
        ensemble.card) :
    2 ^ qubits + 1 ≤ ensemble.card := by
  refine minimum_settings qubits positive ensemble visible per_setting ?_
  intro label nonidentity
  have hcount := response label nonidentity
  have hfiltered : (ensemble.filter fun setting => label ∈ visible setting).Nonempty := by
    apply Finset.card_pos.mp
    have he : 0 < ensemble.card := Finset.card_pos.mpr nonempty
    by_contra! hzero
    have hz : (ensemble.filter fun setting => label ∈ visible setting).card = 0 := by omega
    rw [hz, Nat.mul_zero] at hcount
    omega
  obtain ⟨setting, hsetting⟩ := hfiltered
  exact ⟨setting, (Finset.mem_filter.mp hsetting).1, (Finset.mem_filter.mp hsetting).2⟩

end Qatlib.Papers.MinCliffMUB24.SettingMinimum
