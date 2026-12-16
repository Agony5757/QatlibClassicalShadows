/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.List.Basic

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ContractShad24.ContractiveSize

/-- Single-site Pauli symbols in the contractive-unitary action of arXiv:2412.01850v1. -/
inductive Pauli where
  | I | X | Y | Z
  deriving DecidableEq, Repr

open Pauli

/-- Number of `X` and `Y` letters, denoted `NXY` in the paper. -/
def countXY : List Pauli → ℕ
  | [] => 0
  | X :: xs => 1 + countXY xs
  | Y :: xs => 1 + countXY xs
  | _ :: xs => countXY xs

/-- Number of identity letters in a Pauli word. -/
def countI : List Pauli → ℕ
  | [] => 0
  | I :: xs => 1 + countI xs
  | _ :: xs => countI xs

/-- Operator size: the number of nonidentity letters. -/
def size : List Pauli → ℕ
  | [] => 0
  | I :: xs => size xs
  | _ :: xs => 1 + size xs

/-- The single-site action described before Eq. (3): for odd `NXY`, `Z ↔ I`;
for even `NXY`, every letter is unchanged. -/
def contractLetter (odd : Bool) : Pauli → Pauli
  | X => X
  | Y => Y
  | Z => if odd then I else Z
  | I => if odd then Z else I

/-- The global contractive action uses the parity of `NXY` of the input word. -/
def contractString (xs : List Pauli) : List Pauli :=
  xs.map (contractLetter (countXY xs % 2 == 1))

/-- In the odd branch the letter map turns every identity into `Z` and every `Z` into
`I`, so the resulting word has size `NXY` plus the number of inserted identities. -/
theorem size_map_true (xs : List Pauli) :
    size (xs.map (contractLetter true)) = countXY xs + countI xs := by
  induction xs with
  | nil => simp [size, countXY, countI]
  | cons p xs ih =>
    cases p <;> simp [contractLetter, size, countXY, countI, ih] <;> ac_rfl

/-- In the even branch the letter map is the identity on every letter, so it preserves
the operator size. -/
theorem size_map_false (xs : List Pauli) :
    size (xs.map (contractLetter false)) = size xs := by
  induction xs with
  | nil => simp [size]
  | cons p xs ih => cases p <;> simp [contractLetter, size, ih]

/-- Eq. (3), odd branch, including the following identity-insertion rule: the output
size is `NXY` plus the number of identities in the input word. -/
theorem contractString_size_odd (xs : List Pauli) (h : countXY xs % 2 = 1) :
    size (contractString xs) = countXY xs + countI xs := by
  have hb : (countXY xs % 2 == 1) = true := by simp [h]
  simp only [contractString, hb]
  exact size_map_true xs

/-- Eq. (3), even branch: contractive evolution leaves the operator size unchanged. -/
theorem contractString_size_even (xs : List Pauli) (h : countXY xs % 2 = 0) :
    size (contractString xs) = size xs := by
  have hb : (countXY xs % 2 == 1) = false := by simp [h]
  simp only [contractString, hb]
  exact size_map_false xs

end Qatlib.Papers.ContractShad24.ContractiveSize
