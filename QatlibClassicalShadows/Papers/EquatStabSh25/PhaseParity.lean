module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
import Lean.Elab.Tactic.Omega

/-! # Quadratic phase parity on at most six configuration words

For the third tensor moment in Eq. (18) of [EquatStabSh25], retain the
configuration words occurring an odd number of times across the six indices.
Survival under all real diagonal and off-diagonal phases requires even counts
on every coordinate and every coordinate pair. An even set of distinct words
with these counts either is empty or has at least eight members.
-/

public section

set_option autoImplicit false

namespace QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParity

open Finset

private theorem split_nonempty {I : Type} {S : Finset (I → Bool)} {x y : I → Bool}
    (hx : x ∈ S) (hy : y ∈ S) (i : I) (different : x i ≠ y i) :
    (S.filter fun z => z i = true).Nonempty ∧ (S.filter fun z => z i ≠ true).Nonempty := by
  by_cases hx' : x i = true
  · have hy' : y i ≠ true := fun h => different (hx'.trans h.symm)
    exact ⟨⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩, ⟨y, mem_filter.mpr ⟨hy, hy'⟩⟩⟩
  · have hy' : y i = true := by
      by_contra h
      exact different ((Bool.eq_false_of_not_eq_true hx').trans
        (Bool.eq_false_of_not_eq_true h).symm)
    exact ⟨⟨y, mem_filter.mpr ⟨hy, hy'⟩⟩, ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩⟩

private theorem slice_ge_four {I : Type} (S : Finset (I → Bool)) (hne : S.Nonempty)
    (hS : Even S.card) (hbit : ∀ i, Even (S.filter fun z => z i = true).card) :
    4 ≤ S.card := by
  have hpos := card_pos.mpr hne
  obtain ⟨k, hk⟩ := hS
  obtain ⟨x, y, hx, hy, distinct⟩ := one_lt_card_iff.mp (show 1 < S.card by omega)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp distinct
  obtain ⟨hs, ht⟩ := split_nonempty hx hy i hi
  have hsplit : (S.filter fun z => z i = true).card +
      (S.filter fun z => z i ≠ true).card = S.card :=
    S.card_filter_add_card_filter_not (fun z => z i = true)
  have hposS := card_pos.mpr hs
  have hposT := card_pos.mpr ht
  obtain ⟨l, hl⟩ := hbit i
  have hlo : 2 ≤ (S.filter fun z => z i = true).card := by omega
  have heven : Even (S.filter fun z => z i ≠ true).card := ⟨k - l, by omega⟩
  obtain ⟨m, hm⟩ := heven
  have hhi : 2 ≤ (S.filter fun z => z i ≠ true).card := by omega
  exact (Nat.add_le_add hlo hhi).trans_eq hsplit

/-- A nonempty set whose constant, linear and quadratic binary tests all have even
counts has at least eight distinct words. -/
theorem eight_le_card {I : Type} (S : Finset (I → Bool)) (hne : S.Nonempty)
    (hS : Even S.card) (hbit : ∀ i, Even (S.filter fun z => z i = true).card)
    (hpair : ∀ i j, Even (S.filter fun z => z i = true ∧ z j = true).card) : 8 ≤ S.card := by
  have hpos := card_pos.mpr hne
  obtain ⟨k, hk⟩ := hS
  obtain ⟨x, y, hx, hy, distinct⟩ := one_lt_card_iff.mp (show 1 < S.card by omega)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp distinct
  obtain ⟨hs, ht⟩ := split_nonempty hx hy i hi
  let left := S.filter fun z => z i = true
  let right := S.filter fun z => z i ≠ true
  have hsplit : left.card + right.card = S.card :=
    S.card_filter_add_card_filter_not (fun z => z i = true)
  have hright : Even right.card := by
    have hleft : Even left.card := hbit i
    obtain ⟨l, hl⟩ := hleft
    exact ⟨k - l, by omega⟩
  have hleftBit (j : I) : Even (left.filter fun z => z j = true).card := by
    simpa only [left, filter_filter] using hpair i j
  have hrightBit (j : I) : Even (right.filter fun z => z j = true).card := by
    let selected := S.filter fun z => z j = true
    have split : (left.filter fun z => z j = true).card +
        (right.filter fun z => z j = true).card = selected.card := by
      simpa only [left, right, selected, filter_filter, and_comm] using
        selected.card_filter_add_card_filter_not (fun z => z i = true)
    obtain ⟨a, ha⟩ := hleftBit j
    have heven : Even selected.card := hbit j
    obtain ⟨b, hb⟩ := heven
    exact ⟨b - a, by omega⟩
  have hlo := slice_ge_four left hs (hbit i) hleftBit
  have hhi := slice_ge_four right ht hright hrightBit
  omega

/-- In a sixth-order phase average, quadratic parity leaves an empty odd support. -/
theorem small_odd_support_empty {I : Type} (S : Finset (I → Bool)) (hsize : S.card ≤ 6)
    (hS : Even S.card) (hbit : ∀ i, Even (S.filter fun z => z i = true).card)
    (hpair : ∀ i j, Even (S.filter fun z => z i = true ∧ z j = true).card) : S = ∅ := by
  by_contra h
  have hlarge := eight_le_card S (nonempty_iff_ne_empty.mpr h) hS hbit hpair
  omega

end QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParity
