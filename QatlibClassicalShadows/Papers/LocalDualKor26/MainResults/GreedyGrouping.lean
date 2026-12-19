/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! # Greedy grouping with a size cap

Korhonen et al., arXiv:2511.02555v2, §IV.A steps 1–4. Qubits are grouped greedily: seed a group
from a pair, grow it one qubit at a time while it has fewer than `k` members, then move on to the
remaining qubits. The mutual-information scores only fix the priority order of the candidate
moves, which is an input here. Every feasible move preserves the grouping invariant, so the
procedure outputs disjoint groups of at most `k` qubits; once every pair has been considered as a
seed and `k ≥ 2`, at most one qubit is left unassigned, and the final singleton pass turns the
result into a partition of all qubits.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.LocalDualKor26.MainResults.GreedyGrouping

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A partial grouping of qubits into nonempty pairwise disjoint blocks of size at most `k`. -/
structure Grouping (Q : Type) (k : ℕ) (blocks : Finset (Finset Q)) : Prop where
  nonempty : ∀ g ∈ blocks, g.Nonempty
  cap : ∀ g ∈ blocks, g.card ≤ k
  disjoint : Set.PairwiseDisjoint (↑blocks : Set (Finset Q)) id

/-- The qubit is assigned to some block. -/
def coveredBy (blocks : Finset (Finset Q)) (q : Q) : Prop := ∃ g ∈ blocks, q ∈ g

/-- A greedy move: seed a new block from two qubits, or grow an existing block by one qubit. -/
inductive Move (Q : Type) where
  | start (q₁ q₂ : Q)
  | grow (g : Finset Q) (q : Q)

open Classical in
/-- Apply a move when it is feasible for the cap `k`; otherwise keep the current blocks. -/
noncomputable def step (k : ℕ) (m : Move Q) (blocks : Finset (Finset Q)) : Finset (Finset Q) :=
  match m with
  | .start q₁ q₂ =>
      if q₁ ≠ q₂ ∧ ¬ coveredBy blocks q₁ ∧ ¬ coveredBy blocks q₂ ∧ 2 ≤ k then
        insert {q₁, q₂} blocks else blocks
  | .grow g q =>
      if g ∈ blocks ∧ ¬ q ∈ g ∧ ¬ coveredBy blocks q ∧ g.card < k then
        insert (insert q g) (Finset.erase blocks g) else blocks

omit [Fintype Q] [DecidableEq Q] in
/-- The empty state is a grouping. -/
theorem empty_grouping (k : ℕ) : Grouping Q k ∅ :=
  ⟨by simp, by simp, by simp⟩

omit [Fintype Q] in
/-- Assignment only grows. -/
theorem coveredBy_step (k : ℕ) (m : Move Q) {blocks : Finset (Finset Q)} {q : Q}
    (h : coveredBy blocks q) : coveredBy (step k m blocks) q := by
  obtain ⟨g, hg, hq⟩ := h
  cases m with
  | start q₁ q₂ =>
    simp only [step]
    split
    · exact ⟨g, Finset.mem_insert_of_mem hg, hq⟩
    · exact ⟨g, hg, hq⟩
  | grow g' q' =>
    simp only [step]
    split
    · by_cases hgg : g = g'
      · subst hgg
        exact ⟨insert q' g, by simp, Finset.mem_insert_of_mem hq⟩
      · exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgg, hg⟩), hq⟩
    · exact ⟨g, hg, hq⟩

omit [Fintype Q] in
/-- Every feasible move preserves the grouping invariant. -/
theorem step_grouping (k : ℕ) (m : Move Q) {blocks : Finset (Finset Q)}
    (hb : Grouping Q k blocks) : Grouping Q k (step k m blocks) := by
  cases m with
  | start q₁ q₂ =>
    simp only [step]
    split
    · next hcond =>
      obtain ⟨hne, h₁, h₂, hk⟩ := hcond
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        by_cases hmem : g = {q₁, q₂}
        · subst hmem
          exact ⟨q₁, by simp⟩
        · exact hb.nonempty g ((Finset.mem_insert.mp hg).resolve_left hmem)
      · intro g hg
        by_cases hmem : g = {q₁, q₂}
        · subst hmem
          rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
          simpa using hk
        · exact hb.cap g ((Finset.mem_insert.mp hg).resolve_left hmem)
      · simp only [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hb.disjoint, fun b hb' _ => ?_⟩
        rw [Finset.disjoint_right]
        intro x hxb hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact h₁ ⟨b, hb', hxb⟩
        · exact h₂ ⟨b, hb', (Finset.mem_singleton.mp hmem') ▸ hxb⟩
    · exact hb
  | grow g' q' =>
    simp only [step]
    split
    · next hcond =>
      obtain ⟨hg, hq, hc, hk⟩ := hcond
      refine ⟨?_, ?_, ?_⟩
      · intro g gmem
        by_cases hmem : g = insert q' g'
        · subst hmem
          exact ⟨q', by simp⟩
        · exact hb.nonempty g
            ((Finset.mem_erase.mp ((Finset.mem_insert.mp gmem).resolve_left hmem)).2)
      · intro g gmem
        by_cases hmem : g = insert q' g'
        · subst hmem
          rw [Finset.card_insert_of_notMem hq]
          exact Nat.succ_le_of_lt hk
        · exact hb.cap g
            ((Finset.mem_erase.mp ((Finset.mem_insert.mp gmem).resolve_left hmem)).2)
      · simp only [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨?_, fun b hb' _ => ?_⟩
        · intro a ha b hb' hne
          exact hb.disjoint ((Finset.mem_erase.mp ha).2) ((Finset.mem_erase.mp hb').2) hne
        · rw [Finset.disjoint_right]
          intro x hx
          have hxb : x ∈ b := hx
          have hbmem : b ∈ blocks := (Finset.mem_erase.mp hb').2
          have hbg : b ≠ g' := (Finset.mem_erase.mp hb').1
          have hxg : x ∉ g' := fun hmem =>
            Finset.disjoint_left.mp (hb.disjoint hbmem hg hbg) hxb hmem
          have hxq : x ≠ q' := fun h => hc ⟨b, hbmem, h ▸ hxb⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact hxq rfl
          · exact hxg hmem'
    · exact hb

/-- Run a priority-ordered list of candidate moves from an initial grouping. -/
noncomputable def run (k : ℕ) (moves : List (Move Q)) (blocks : Finset (Finset Q)) :
    Finset (Finset Q) :=
  List.foldl (fun b m => step k m b) blocks moves

omit [Fintype Q] in
/-- Running a move followed by the remaining moves equals running the remaining moves on the
stepped blocks. -/
theorem run_cons (k : ℕ) (m : Move Q) (moves : List (Move Q)) (blocks : Finset (Finset Q)) :
    run k (m :: moves) blocks = run k moves (step k m blocks) := rfl

omit [Fintype Q] in
/-- Assignment only grows along a run. -/
theorem coveredBy_run (k : ℕ) (moves : List (Move Q)) {blocks : Finset (Finset Q)} {q : Q}
    (h : coveredBy blocks q) : coveredBy (run k moves blocks) q := by
  induction moves generalizing blocks with
  | nil => exact h
  | cons m ms ih =>
    rw [run_cons]
    exact ih (coveredBy_step k m h)

omit [Fintype Q] in
/-- A run preserves the grouping invariant. -/
theorem run_grouping (k : ℕ) (moves : List (Move Q)) {blocks : Finset (Finset Q)}
    (hb : Grouping Q k blocks) : Grouping Q k (run k moves blocks) := by
  induction moves generalizing blocks with
  | nil => exact hb
  | cons m ms ih =>
    rw [run_cons]
    exact ih (step_grouping k m hb)

omit [Fintype Q] in
/-- With `k ≥ 2`, after the move list has considered the pair as a seed, two qubits cannot both
remain unassigned. -/
theorem run_uncovered_unique (k : ℕ) (hk : 2 ≤ k) (moves : List (Move Q))
    {blocks : Finset (Finset Q)} (hb : Grouping Q k blocks) :
    ∀ q₁ q₂ : Q, Move.start q₁ q₂ ∈ moves →
      ¬ coveredBy (run k moves blocks) q₁ → ¬ coveredBy (run k moves blocks) q₂ → q₁ = q₂ := by
  induction moves generalizing blocks with
  | nil =>
    intro q₁ q₂ hmem
    exact absurd hmem (List.not_mem_nil)
  | cons m ms ih =>
    intro q₁ q₂ hmem h₁ h₂
    rw [run_cons] at h₁ h₂
    rcases List.mem_cons.mp hmem with hm | hmem
    · subst hm
      by_cases hne : q₁ = q₂
      · exact hne
      · exfalso
        have hu1 : ¬ coveredBy blocks q₁ := fun hc =>
          h₁ (coveredBy_run k ms (coveredBy_step k _ hc))
        have hu2 : ¬ coveredBy blocks q₂ := fun hc =>
          h₂ (coveredBy_run k ms (coveredBy_step k _ hc))
        have hs : step k (Move.start q₁ q₂) blocks = insert {q₁, q₂} blocks := by
          simp only [step]
          exact ite_eq_left ⟨hne, hu1, hu2, hk⟩
        rw [hs] at h₁
        exact h₁ (coveredBy_run k ms ⟨{q₁, q₂}, by simp, by simp⟩)
    · exact ih (step_grouping k m hb) q₁ q₂ hmem h₁ h₂

open Classical in
/-- Add every unassigned qubit as a singleton block. -/
noncomputable def finalize (blocks : Finset (Finset Q)) : Finset (Finset Q) :=
  blocks ∪ (Finset.univ.filter (fun q => ¬ coveredBy blocks q)).image (fun q => {q})

open Classical in
/-- The final singleton pass keeps the grouping invariant when `k ≥ 1`. -/
theorem finalize_grouping (k : ℕ) (hk : 1 ≤ k) {blocks : Finset (Finset Q)} (hb : Grouping Q k blocks) :
    Grouping Q k (finalize blocks) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · exact hb.nonempty g h
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨q, by simp⟩
  · intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · exact hb.cap g h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      simpa using hk
  · unfold finalize
    simp only [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨hb.disjoint, ?_, ?_⟩
    · intro a ha b hb' hne
      obtain ⟨qa, hqa, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨qb, hqb, rfl⟩ := Finset.mem_image.mp hb'
      show Disjoint ({qa} : Finset Q) {qb}
      rw [Finset.disjoint_right]
      intro x hx
      have hxq : x = qb := Finset.mem_singleton.mp hx
      subst hxq
      intro hmem
      exact hne (Finset.singleton_inj.mpr (Finset.mem_singleton.mp hmem).symm)
    · intro a ha b hb' _
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb'
      show Disjoint (a : Finset Q) {q}
      rw [Finset.disjoint_right]
      intro x hx
      have hxq : x = q := Finset.mem_singleton.mp hx
      subst hxq
      exact fun hmem => (Finset.mem_filter.mp hq).2 ⟨a, ha, hmem⟩

open Classical in
/-- After the singleton pass every qubit is assigned. -/
theorem finalize_covers (blocks : Finset (Finset Q)) (q : Q) : coveredBy (finalize blocks) q := by
  by_cases hc : coveredBy blocks q
  · obtain ⟨g, hg, hq⟩ := hc
    exact ⟨g, Finset.mem_union_left _ hg, hq⟩
  · exact ⟨{q}, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hc⟩, rfl⟩), by simp⟩

/-- The greedy procedure followed by the singleton pass yields a partition of all qubits into
blocks of size at most `k`. -/
theorem greedy_partition (k : ℕ) (hk : 2 ≤ k) (moves : List (Move Q))
    (hpairs : ∀ q₁ q₂ : Q, Move.start q₁ q₂ ∈ moves) :
    (∀ g ∈ finalize (run k moves ∅), g.Nonempty ∧ g.card ≤ k) ∧
      Set.PairwiseDisjoint (↑(finalize (run k moves ∅)) : Set (Finset Q)) id ∧
      (finalize (run k moves ∅)).biUnion id = Finset.univ ∧
      ∀ q₁ q₂ : Q, ¬ coveredBy (run k moves ∅) q₁ → ¬ coveredBy (run k moves ∅) q₂ → q₁ = q₂ := by
  have hb := run_grouping k moves (empty_grouping k)
  have hf := finalize_grouping k (by omega) hb
  refine ⟨fun g hg => ⟨hf.nonempty g hg, hf.cap g hg⟩, hf.disjoint, ?_, ?_⟩
  · rw [Finset.eq_univ_iff_forall]
    intro q
    exact Finset.mem_biUnion.mpr (finalize_covers _ q)
  · exact fun q₁ q₂ => run_uncovered_unique k hk moves (empty_grouping k) q₁ q₂ (hpairs q₁ q₂)

end Qatlib.Papers.LocalDualKor26.MainResults.GreedyGrouping
