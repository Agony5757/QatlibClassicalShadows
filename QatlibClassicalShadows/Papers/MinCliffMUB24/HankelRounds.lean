/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# Parallel rounds for the Hankel Clifford word

[MinCliffMUB24], Algorithm 1, uses phase gates on diagonal entries and
controlled-Z gates on off-diagonal pairs. The module index is the sum
of both endpoints. Grouping module indices with equal residue produces
parallel rounds, followed by one layer of Hadamard gates.
-/

namespace Qatlib.Papers.MinCliffMUB24.HankelRounds

/-- An ordered pair represents a CZ gate, with a repeated endpoint representing S. -/
structure PhaseGate (wires : ℕ) where
  low : Fin wires
  high : Fin wires
  ordered : low ≤ high

/-- Module k acts on precisely the pairs whose endpoints sum to k. -/
def moduleIndex {wires : ℕ} (gate : PhaseGate wires) : ℕ := gate.low.val + gate.high.val

/-- The source places modules with equal residues in the same parallel round. -/
def phaseRound {wires : ℕ} (gate : PhaseGate wires) : Fin wires := gate.low + gate.high

/-- A diagonal gate uses either one wire or both endpoints of the represented edge. -/
def touches {wires : ℕ} (gate : PhaseGate wires) (wire : Fin wires) : Prop :=
  wire = gate.low ∨ wire = gate.high

/-- The anti-diagonal indices stay inside the 2n−1 entries of Algorithm 1. -/
theorem module_index_bound {wires : ℕ} (gate : PhaseGate wires) :
    moduleIndex gate < 2 * wires - 1 := by
  have hlo := gate.low.isLt
  have hhi := gate.high.isLt
  unfold moduleIndex
  omega

/-- The residue used by the schedule is the source anti-diagonal modulo the wire count. -/
theorem phase_round_residue {wires : ℕ} (gate : PhaseGate wires) :
    (phaseRound gate).val = moduleIndex gate % wires :=
  rfl

/-- The endpoints determine every field of the gate including its order certificate. -/
private theorem gate_ext {wires : ℕ} (g h : PhaseGate wires)
    (low_eq : g.low = h.low) (high_eq : g.high = h.high) : g = h := by
  cases g
  cases h
  cases low_eq
  cases high_eq
  rfl

/-- The ordered endpoints also prevent a second orientation of the same interaction. -/
private theorem reversed_gate {wires : ℕ} (g h : PhaseGate wires)
    (low_high : g.low = h.high) (high_low : g.high = h.low) : g = h := by
  have reverse_order : g.high ≤ g.low := calc
    g.high = h.low := high_low
    _ ≤ h.high := h.ordered
    _ = g.low := low_high.symm
  have equal : g.low = g.high := Fin.ext (Nat.le_antisymm g.ordered reverse_order)
  exact gate_ext g h (equal.trans high_low) (equal.symm.trans low_high)

/-- Grouping modules separated by n never overlaps on a wire. -/
theorem phase_round_conflict {wires : ℕ} [NeZero wires] (g h : PhaseGate wires)
    (wire : Fin wires) (same : phaseRound g = phaseRound h)
    (used_g : touches g wire) (used_h : touches h wire) : g = h := by
  change g.low + g.high = h.low + h.high at same
  rcases used_g with gl | gh <;> rcases used_h with hl | hh
  · have hlow : g.low = h.low := gl.symm.trans hl
    have hhigh : g.high = h.high := add_left_cancel (by simpa only [hlow] using same)
    exact gate_ext g h hlow hhigh
  · have shared : g.low = h.high := gl.symm.trans hh
    have other : g.high = h.low := add_left_cancel (by simpa only [shared, add_comm h.low h.high] using same)
    exact reversed_gate g h shared other
  · have shared : g.high = h.low := gh.symm.trans hl
    have other : g.low = h.high := add_right_cancel (by simpa only [← shared, add_comm g.high h.high] using same)
    exact reversed_gate g h other shared
  · have hhigh : g.high = h.high := gh.symm.trans hh
    have hlow : g.low = h.low := add_right_cancel (by simpa only [hhigh] using same)
    exact gate_ext g h hlow hhigh

/-- There are n diagonal phase slots and one final slot for all Hadamard gates. -/
theorem phase_before_hadamard {wires : ℕ} (gate : PhaseGate wires) :
    (phaseRound gate).castSucc < Fin.last wires :=
  (phaseRound gate).isLt

end Qatlib.Papers.MinCliffMUB24.HankelRounds
