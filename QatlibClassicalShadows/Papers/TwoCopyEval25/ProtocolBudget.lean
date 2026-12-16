/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Copies and Gibbs evaluations of the three-stage protocol

[TwoCopyEval25], Fig. 1, Section II and Algorithms 1–2, use two copies of the
unknown state on each magnitude shot, one on each intermediate Pauli shot,
and one alongside a mimicking-state copy on each terminal Bell shot. An
adaptive update may compute several Gibbs candidates through backtracking.
These costs count the schedule and preserve all failed trials.

[Versioned source](https://arxiv.org/abs/2508.11744v1)
-/

@[expose] public section
namespace Qatlib.Papers.TwoCopyEval25

/-- A measured Hamiltonian update records its single-copy budget and all tried Gibbs candidates. -/
structure HamiltonianUpdate where
  pauliShots : ℕ
  gibbsTrials : ℕ

/-- The schedule of the three stages, with the actual list of performed updates. -/
structure ProtocolSchedule where
  magnitudeShots : ℕ
  updates : List HamiltonianUpdate
  signShots : ℕ

/-- A counted protocol event distinguishes the two Bell inputs and the update measurements. -/
inductive ProtocolEvent
  | magnitudeBell
  | updatePauli
  | gibbsTrial
  | signBell

/-- Evaluate candidate Gibbs states until a trial passes or the step-size cutoff is reached.
An entry is true exactly when either stopping condition is met at that trial. -/
def gibbsAttempts : List Bool → ℕ
  | [] => 0
  | stopped :: rest => 1 + if stopped then 0 else gibbsAttempts rest

/-- Every rejected attempt is charged, including the trials preceding an accepted update. -/
theorem gibbs_attempts_rejected_prefix (rejects : ℕ) (later : List Bool) :
    gibbsAttempts (List.replicate rejects false ++ true :: later) = rejects + 1 := by
  induction rejects with
  | zero => simp [gibbsAttempts]
  | succ n ih => simp [List.replicate_succ, gibbsAttempts, ih, Nat.add_comm]

/-- Form an update from the actual Pauli repetition count and tested candidate sequence. -/
def HamiltonianUpdate.ofAttempts (pauliShots : ℕ) (stopTests : List Bool) :
    HamiltonianUpdate :=
  ⟨pauliShots, gibbsAttempts stopTests⟩

/-- The event list of a Hamiltonian update, retaining repetitions of both kinds. -/
def HamiltonianUpdate.events (update : HamiltonianUpdate) : List ProtocolEvent :=
  List.replicate update.pauliShots .updatePauli ++
    List.replicate update.gibbsTrials .gibbsTrial

/-- The ordered event list of the two Bell experiments and intervening updates. -/
def ProtocolSchedule.events (schedule : ProtocolSchedule) : List ProtocolEvent :=
  List.replicate schedule.magnitudeShots .magnitudeBell ++
    schedule.updates.flatMap HamiltonianUpdate.events ++
    List.replicate schedule.signShots .signBell

/-- The number of fresh copies of the unknown state consumed by one event. -/
def ProtocolEvent.unknownCopies : ProtocolEvent → ℕ
  | .magnitudeBell => 2
  | .updatePauli | .signBell => 1
  | .gibbsTrial => 0

/-- Only a terminal Bell shot consumes a fresh copy of the mimicking state. -/
def ProtocolEvent.mimicCopies : ProtocolEvent → ℕ
  | .signBell => 1
  | _ => 0

/-- Each successful or rejected Gibbs evaluation contributes one computation. -/
def ProtocolEvent.gibbsComputations : ProtocolEvent → ℕ
  | .gibbsTrial => 1
  | _ => 0

/-- Mapping and summing the actual update events preserves the per-update costs. -/
private theorem update_event_cost {cost : ProtocolEvent → ℕ}
    (updates : List HamiltonianUpdate) :
    ((updates.flatMap HamiltonianUpdate.events).map cost).sum =
      (updates.map fun u => u.pauliShots * cost .updatePauli + u.gibbsTrials * cost .gibbsTrial).sum := by
  induction updates with
  | nil => rfl
  | cons update rest ih =>
    simp [HamiltonianUpdate.events, ih, Nat.add_assoc]

/-- The full schedule accounts for unknown copies, mimicking copies, and all Gibbs evaluations. -/
theorem protocol_cost (schedule : ProtocolSchedule) :
    (schedule.events.map ProtocolEvent.unknownCopies).sum =
      2 * schedule.magnitudeShots + (schedule.updates.map HamiltonianUpdate.pauliShots).sum +
        schedule.signShots ∧
    (schedule.events.map ProtocolEvent.mimicCopies).sum = schedule.signShots ∧
    (schedule.events.map ProtocolEvent.gibbsComputations).sum =
      (schedule.updates.map HamiltonianUpdate.gibbsTrials).sum := by
  simp [ProtocolSchedule.events, update_event_cost, ProtocolEvent.unknownCopies,
    ProtocolEvent.mimicCopies, ProtocolEvent.gibbsComputations, Nat.mul_comm, Nat.add_assoc]

/-- The number of updates allowed by the printed loop, which adds one to the ceiling bound. -/
def updateWindow (ceilingBound : ℕ) (updates : List HamiltonianUpdate) :
    List HamiltonianUpdate :=
  updates.take (ceilingBound + 1)

/-- The first T attempted updates contribute at most T times their per-update Pauli budget. -/
theorem update_shot_cap (ceilingBound budget : ℕ) (updates : List HamiltonianUpdate)
    (h : ∀ update ∈ updates, update.pauliShots ≤ budget) :
    ((updateWindow ceilingBound updates).map HamiltonianUpdate.pauliShots).sum
      ≤ (ceilingBound + 1) * budget := by
  have hs : ∀ l : List HamiltonianUpdate, (∀ u ∈ l, u.pauliShots ≤ budget) →
      (l.map HamiltonianUpdate.pauliShots).sum ≤ l.length * budget := by
    intro l hl
    induction l with
    | nil => simp
    | cons u rest ih =>
      simpa [Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add (hl u (by simp)) (ih fun v hv => hl v (by simp [hv]))
  exact (hs _ fun u hu => h u (List.mem_of_mem_take hu)).trans
    (Nat.mul_le_mul_right _ (by simp))

end Qatlib.Papers.TwoCopyEval25
