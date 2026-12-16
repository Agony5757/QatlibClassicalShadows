/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Std

/-! # An interior two-cycle of the printed synchronous diagonal update

Hadfield et al., arXiv:2006.15788v1, p.7, Eqs.(19)-(20). There are three qubits
and three Pauli strings XXX, YYY and ZZZ. The squared coefficients are 27,7,27.
All sites have the same strictly positive distribution over the three axes.

See [HadfieldLoc20].
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.DiagonalUpdate

/-- The probabilities for sampling X, Y and Z, in that order. -/
abbrev P := Rat × Rat × Rat

/-- Sum the three diagonal terms in Eq.(16) with one factor per occupied site. -/
def cost (b : P) : Rat := 27 / b.1^3 + 7 / b.2.1^3 + 27 / b.2.2^3

/-- The normalized closed updates in Eq.(20) for this three-term Hamiltonian. -/
def closed (b : P) : P :=
  (27 / b.1^3 / cost b, 7 / b.2.1^3 / cost b, 27 / b.2.2^3 / cost b)

/-- Eq.(19) at the admitted damping factor 7/10. -/
def step (b : P) : P :=
  let t := closed b
  (3/10*b.1+7/10*t.1,3/10*b.2.1+7/10*t.2.1,3/10*b.2.2+7/10*t.2.2)

/-- A strictly interior distribution. -/
def a : P := (1/5,1/5,3/5)

/-- The other strictly interior distribution in the orbit. -/
def b : P := (3/5,1/5,1/5)

/-- A feasible interior comparison distribution with smaller diagonal objective. -/
def mid : P := (2/5,1/5,2/5)

/-- The two settings are distinct, normalized and strictly positive. -/
theorem admitted : a ≠ b ∧ a.1+a.2.1+a.2.2=1 ∧ b.1+b.2.1+b.2.2=1 ∧
    0<a.1 ∧ 0<a.2.1 ∧ 0<a.2.2 ∧ 0<b.1 ∧ 0<b.2.1 ∧ 0<b.2.2 := by decide +kernel

/-- Every synchronous iteration repeats an exact two-cycle. Its costs lie above
the feasible midpoint's, despite the constant positive damping and normalization. -/
theorem two_cycle : step a = b ∧ step b = a ∧ cost mid < cost a ∧ cost mid < cost b := by
  decide +kernel

/-- After any number of full pairs of updates the orbit returns to its start. -/
theorem iterate_pairs (n : Nat) : Nat.rec a (fun _ p => step (step p)) n = a := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun p => step (step p)) ih).trans (by rw [two_cycle.1,two_cycle.2.1])

end Qatlib.Papers.HadfieldShad20.MainResults.DiagonalUpdate
