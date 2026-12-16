/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.GroupedExamples

/-!
# A Pauli term with zero sampling probability

[HadfieldLoc20], Algorithm 2 and equations (4), (6) and (7). The requested observable Z
has expectation one on the zero state. The only basis that is sampled is X.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.Papers.HadfieldShad20.MainResults.SupportBoundary
open Qatlib.Papers.HadfieldShad20.MainResults.GroupedExamples

/-- The three nonidentity local Pauli axes. -/
inductive Axis | x | y | z deriving DecidableEq

/-- A normalized local basis distribution with no mass on Z. -/
def beta : Axis → Rat | .x => 1 | .y | .z => 0

/-- Eq. (4) for the nonidentity observable Z using the printed zero convention. -/
def coeff (s : Axis) : Rat := if s = .z then 1 / beta s else 0

/-- Mean computed from the actual X spectral readout of the zero state. -/
def shotMean : Rat :=
  beta .x * (tr (mul rho (effect false false)) * coeff .x -
             tr (mul rho (effect false true)) * coeff .x)

/-- This admitted basis law has mean score zero for Z, whereas the physical
Z expectation is one. Both possible X outcomes have probability one-half. -/
theorem missing_axis_mean :
    beta .x + beta .y + beta .z = 1 ∧ beta .z = 0 ∧
    tr (mul rho (effect false false)) = 1/2 ∧ tr (mul rho (effect false true)) = 1/2 ∧
    shotMean = 0 ∧ tr (mul rho (pauli true)) = 1 := by decide +kernel

end Qatlib.Papers.HadfieldShad20.MainResults.SupportBoundary
