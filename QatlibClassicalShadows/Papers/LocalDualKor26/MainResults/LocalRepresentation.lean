/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! # Representation size of global and k-local duals

Korhonen et al., arXiv:2511.02555v2, §II.C and Appendix A, Eq. (A4). An operator on `n`
qubits is a `2^n × 2^n` matrix, so the global frame operator acts on a space of dimension
`4^n`. Duals structured over a partition into groups of at most `k` qubits need, per outcome
of a group, a matrix of side at most `2^k`; with `d` outcomes per qubit the whole k-local list
has at most `n * (4 * d)^k` entries against `(4 * d)^n` for the global list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.LocalDualKor26.MainResults.LocalRepresentation

/-- An operator on `n` qubits has `4^n` entries. -/
theorem operator_entries (n : ℕ) : 2 ^ n * 2 ^ n = 4 ^ n := by
  calc 2 ^ n * 2 ^ n = 2 ^ (n + n) := (pow_add 2 n n).symm
    _ = 2 ^ (2 * n) := by congr 1; ring
    _ = (2 ^ 2) ^ n := pow_mul 2 2 n
    _ = 4 ^ n := rfl

/-- The frame operator on `n` qubits is a `4^n × 4^n` matrix, with `16^n` entries. -/
theorem frame_operator_entries (n : ℕ) : (2 ^ n * 2 ^ n) ^ 2 = 16 ^ n := by
  have h16 : (16 : ℕ) = 4 ^ 2 := by decide
  rw [operator_entries, ← pow_mul, h16, ← pow_mul]
  congr 1
  ring

/-- A group of at most `k` qubits carries operators of side at most `2^k` (Eq. (A4)). -/
theorem local_side_le {c k : ℕ} (h : c ≤ k) : 2 ^ c ≤ 2 ^ k :=
  Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) h

/-- Each local dual operator of a group of at most `k` qubits has at most `4^k` entries. -/
theorem local_entries_le {c k : ℕ} (h : c ≤ k) : (2 ^ c) ^ 2 ≤ 4 ^ k :=
  calc (2 ^ c) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (local_side_le h) 2
    _ = 2 ^ k * 2 ^ k := pow_two _
    _ = 4 ^ k := operator_entries k

/-- Entries of the k-local dual list: for every group, `d^|g|` outcomes each carrying a
`2^|g| × 2^|g|` matrix. -/
noncomputable def localEntries (d : ℕ) {n : ℕ} (parts : Finset (Finset (Fin n))) : ℕ :=
  ∑ g ∈ parts, d ^ g.card * (2 ^ g.card) ^ 2

/-- The global dual list has `d^n` operators each with `4^n` entries, `(4d)^n` in total. -/
theorem global_entries (d n : ℕ) : d ^ n * (2 ^ n) ^ 2 = (4 * d) ^ n := by
  have h1 : (2 ^ n) ^ 2 = 2 ^ (n * 2) := (pow_mul 2 n 2).symm
  have h2 : (4 * d) ^ n = 2 ^ (2 * n) * d ^ n := by
    rw [mul_pow, show (4 : ℕ) = 2 ^ 2 from rfl, pow_mul]
  rw [h1, h2, Nat.mul_comm (d ^ n) _, Nat.mul_comm n 2]

/-- Renaming of `global_entries` for an arbitrary exponent. -/
theorem entries_pow (d c : ℕ) : d ^ c * (2 ^ c) ^ 2 = (4 * d) ^ c := global_entries d c

/-- Partition cardinality: disjoint groups covering all qubits have total size `n`. -/
theorem card_sum_eq_card {Q : Type} [Fintype Q] [DecidableEq Q] {parts : Finset (Finset Q)}
    (hdisj : Set.PairwiseDisjoint (↑parts : Set (Finset Q)) id)
    (hcover : parts.biUnion id = Finset.univ) : (∑ g ∈ parts, g.card) = Fintype.card Q := by
  have h := Finset.card_biUnion (s := parts) (t := id) hdisj
  rw [hcover, Finset.card_univ] at h
  simpa using h.symm

/-- The k-local dual list is bounded linearly in `n` at fixed `k`: at most `n * (4d)^k`
entries, against `(4d)^n` for the global list. -/
theorem localEntries_le {d k n : ℕ} {parts : Finset (Finset (Fin n))} (hd : 0 < d)
    (hne : ∀ g ∈ parts, 1 ≤ g.card) (hc : ∀ g ∈ parts, g.card ≤ k)
    (hdisj : Set.PairwiseDisjoint (↑parts : Set (Finset (Fin n))) id)
    (hcover : parts.biUnion id = Finset.univ) :
    localEntries d parts ≤ n * (4 * d) ^ k := by
  unfold localEntries
  have hterm : ∀ g ∈ parts, d ^ g.card * (2 ^ g.card) ^ 2 ≤ g.card * (4 * d) ^ k := by
    intro g hg
    rw [entries_pow]
    have h1 : (4 * d) ^ g.card ≤ (4 * d) ^ k :=
      Nat.pow_le_pow_right (Nat.mul_pos (by decide) hd) (hc g hg)
    have h2 : (4 * d) ^ k ≤ g.card * (4 * d) ^ k := Nat.le_mul_of_pos_left _ (hne g hg)
    exact le_trans h1 h2
  calc (∑ g ∈ parts, d ^ g.card * (2 ^ g.card) ^ 2)
      ≤ ∑ g ∈ parts, g.card * (4 * d) ^ k := Finset.sum_le_sum hterm
    _ = (∑ g ∈ parts, g.card) * (4 * d) ^ k := by rw [Finset.sum_mul]
    _ = n * (4 * d) ^ k := by
        rw [card_sum_eq_card hdisj hcover, Fintype.card_fin]

/-- At fixed locality `k` the global list grows exponentially in the number of groups. -/
theorem global_entries_pow (d q k : ℕ) : (4 * d) ^ (q * k) = ((4 * d) ^ k) ^ q := by
  rw [Nat.mul_comm q k, pow_mul]

end Qatlib.Papers.LocalDualKor26.MainResults.LocalRepresentation
