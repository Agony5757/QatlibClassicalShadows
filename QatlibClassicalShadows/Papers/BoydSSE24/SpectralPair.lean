/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Rat.Lemmas

/-!
# Zero-time spectral pair from shadow subspace expansion

At time zero the exponential factors in Appendix B of arXiv:2406.11533v1
are one. A real two-level state and a rank-one projection give an exact
rational example. Both off-diagonal entries appear in Eq. (B1).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BoydSSE24.SpectralPair

/-- The two real amplitudes in the energy basis. -/
def amplitude (level : Bool) : Rat :=
  if level then 4 / 5 else 3 / 5

/-- Orthogonal projection onto the equal-amplitude direction. -/
def effect (_row _column : Bool) : Rat :=
  1 / 2

/-- The source's bilinear intensity with real amplitudes. -/
def intensity (row column : Bool) : Rat :=
  amplitude row * effect row column * amplitude column

/-- The diagonal contribution to the common expectation. -/
def diagonal : Rat :=
  intensity false false + intensity true true

/-- At time zero all four ordered pairs occur in Eq. (B1). -/
def exactZero : Rat :=
  diagonal + intensity false true + intensity true false

/-- At time zero the printed Eq. (B2) includes only one off-diagonal intensity. -/
def printedZero : Rat :=
  diagonal + intensity false true

/-- The source state is normalized, and the chosen effect is a real orthogonal projection. -/
theorem physical_input :
    amplitude false ^ 2 + amplitude true ^ 2 = 1 ∧
    ∀ i j, effect i j = effect j i ∧
      effect i false * effect false j + effect i true * effect true j = effect i j := by
  refine ⟨by decide +kernel, ?_⟩
  intro i j
  cases i <;> cases j <;> decide +kernel

/-- A fixed witness of the missing factor in the printed unordered-pair expression. -/
def MissingPair : Prop :=
  exactZero = 49 / 50 ∧ printedZero = 37 / 50 ∧ exactZero - printedZero = 6 / 25

/-- Eq. (B1) and the printed Eq. (B2) differ on this normalized state and projection. -/
theorem missing_pair : MissingPair := by
  unfold MissingPair
  decide +kernel

/-- Restoring the second off-diagonal term gives the exact zero-time expectation. -/
theorem doubled_pair : exactZero = diagonal + 2 * intensity false true :=
  by decide +kernel

end Qatlib.Papers.BoydSSE24.SpectralPair
