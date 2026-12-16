/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Basic

/-!
# Polynomial support transfer for a dual-unitary gate

A phase-free Pauli label records the two X components and two Z components.
The canonical dual-unitary gate is a swap followed by a ZZ rotation, up to an
overall phase. Commuting words have one output. A word anticommuting with ZZ
has two orthogonal outputs with squared weights (1-s,s), where
(s=\cos^2(2J)). This file computes the finite support transfer of those
branches.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DualUnitShad24.SupportTransfer

/-- The phase-free binary coordinates of a Pauli word on a pair of qubits. -/
structure PauliLabel where
  leftX : Bool
  leftZ : Bool
  rightX : Bool
  rightZ : Bool
  deriving DecidableEq

/-- A pair of coefficients denotes the affine weight (a+b s). -/
abbrev AffineWeight := ℚ × ℚ

/-- Occupancy at the two sites, in lattice order. -/
def support (word : PauliLabel) : Bool × Bool :=
  (word.leftX || word.leftZ, word.rightX || word.rightZ)

/-- The phase-free conjugation by SWAP. -/
def swap (word : PauliLabel) : PauliLabel :=
  ⟨word.rightX, word.rightZ, word.leftX, word.leftZ⟩

/-- Multiplication by a ZZ word, omitting the scalar phase. -/
def timesZZ (word : PauliLabel) : PauliLabel :=
  ⟨word.leftX, !word.leftZ, word.rightX, !word.rightZ⟩

/-- The two possible squared-coefficient branches are distinct for an anticommuting word. -/
def squaredBranches (word : PauliLabel) : List (PauliLabel × AffineWeight) :=
  if word.leftX == word.rightX then
    [(swap word, (1, 0))]
  else
    [(swap word, (1, -1)), (swap (timesZZ word), (0, 1))]

/-- Enumerate the sixteen Pauli labels, including the identity word. -/
def allWords : List PauliLabel :=
  [false, true].flatMap fun leftX =>
    [false, true].flatMap fun leftZ =>
      [false, true].flatMap fun rightX =>
        [false, true].map fun rightZ => ⟨leftX, leftZ, rightX, rightZ⟩

/-- The order used by the printed transfer matrix is 00, 01, 10, 11. -/
def sectors : List (Bool × Bool) :=
  [(false,false), (false,true), (true,false), (true,true)]

/-- Sum and average the two squared-coefficient branches over the uniformly chosen
input Pauli labels of a given support. -/
def transferEntry (input output : Bool × Bool) : AffineWeight :=
  let words := allWords.filter fun word => support word == input
  let branches := (words.flatMap squaredBranches).filter fun row => support row.1 == output
  let total := branches.foldl (fun a row => (a.1 + row.2.1, a.2 + row.2.2)) ((0, 0) : AffineWeight)
  (total.1 / words.length, total.2 / words.length)

/-- The support transfer arranged by input column and then output row. -/
def transferColumns : List (List AffineWeight) :=
  sectors.map fun input => sectors.map (transferEntry input)

/-- The finite squared-branch calculation yields every entry of Eq. (42) after the
substitution `α = 2s/3` from Eq. (43). -/
theorem dual_unitary_transfer_columns :
    transferColumns =
      [[(1,0), (0,0), (0,0), (0,0)],
       [(0,0), (0,0), (1,-2/3), (0,2/3)],
       [(0,0), (1,-2/3), (0,0), (0,2/3)],
       [(0,0), (0,2/9), (0,2/9), (1,-4/9)]] := by
  decide +kernel

end Qatlib.Papers.DualUnitShad24.SupportTransfer
