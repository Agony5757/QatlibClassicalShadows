/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Rat

/-!
# A finite Born counterexample for the printed Pauli-role convention

The exact one-qubit amplitude-damping channel with population survival
one quarter is evaluated over every signed preparation and measurement
record in arXiv:2602.14694v1, p. 5, Eqs. (11)–(14). For identity input
and Pauli Z output, the printed preparation-sign statistic does not
estimate the specified Pauli transfer entry.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.LindShadExp26.PauliRoleKraus

/-- Exact complex numbers with rational real and imaginary parts. -/
structure GQ where
  re : Rat
  im : Rat
  deriving DecidableEq

namespace GQ

/-- Embed a rational number with zero imaginary part. -/
def real (a : Rat) : GQ := ⟨a, 0⟩

/-- Exact complex addition. -/
def add (a b : GQ) : GQ := ⟨a.re + b.re, a.im + b.im⟩

/-- Exact complex multiplication. -/
def mul (a b : GQ) : GQ := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Exact complex conjugation. -/
def conj (a : GQ) : GQ := ⟨a.re, -a.im⟩

end GQ

/-- A two-dimensional matrix in row-major order. -/
structure Mat2 where
  a : GQ
  b : GQ
  c : GQ
  d : GQ
  deriving DecidableEq

namespace Mat2

/-- Matrix addition in the energy basis. -/
def add (x y : Mat2) : Mat2 := ⟨x.a.add y.a, x.b.add y.b, x.c.add y.c, x.d.add y.d⟩

/-- Matrix multiplication in the energy basis. -/
def mul (x y : Mat2) : Mat2 :=
  ⟨(x.a.mul y.a).add (x.b.mul y.c), (x.a.mul y.b).add (x.b.mul y.d),
   (x.c.mul y.a).add (x.d.mul y.c), (x.c.mul y.b).add (x.d.mul y.d)⟩

/-- Conjugate transpose of a two-dimensional matrix. -/
def dagger (x : Mat2) : Mat2 := ⟨x.a.conj, x.c.conj, x.b.conj, x.d.conj⟩

/-- Multiply every matrix entry by a real rational scalar. -/
def scale (s : Rat) (x : Mat2) : Mat2 :=
  ⟨(GQ.real s).mul x.a, (GQ.real s).mul x.b, (GQ.real s).mul x.c, (GQ.real s).mul x.d⟩

/-- Trace as the sum of the two physical diagonal entries. -/
def trace (x : Mat2) : GQ := x.a.add x.d

end Mat2

/-- The three physical Pauli measurement axes. -/
inductive Axis where | x | y | z
  deriving DecidableEq

/-- Identity matrix. -/
def id2 : Mat2 := ⟨GQ.real 1, GQ.real 0, GQ.real 0, GQ.real 1⟩

/-- The standard complex Pauli matrices. -/
def pauli : Axis → Mat2
  | .x => ⟨GQ.real 0, GQ.real 1, GQ.real 1, GQ.real 0⟩
  | .y => ⟨GQ.real 0, ⟨0, -1⟩, ⟨0, 1⟩, GQ.real 0⟩
  | .z => ⟨GQ.real 1, GQ.real 0, GQ.real 0, GQ.real (-1)⟩

/-- The recorded eigenvalue sign. -/
def sign (b : Bool) : Rat := if b then 1 else -1

/-- A signed Pauli preparation or binary measurement effect. -/
def projector (axis : Axis) (b : Bool) : Mat2 :=
  (id2.add ((pauli axis).scale (sign b))).scale (1 / 2)

/-- The no-jump Kraus matrix with survival amplitude one half. -/
def noJump : Mat2 := ⟨GQ.real 1, GQ.real 0, GQ.real 0, GQ.real (1 / 2)⟩

/-- The lowering matrix before its nonnegative jump coefficient. -/
def lower : Mat2 := ⟨GQ.real 0, GQ.real 1, GQ.real 0, GQ.real 0⟩

/-- The Kraus terms sum to the identity, with jump probability three quarters. -/
theorem kraus_complete : (noJump.dagger.mul noJump).add ((lower.dagger.mul lower).scale (3 / 4)) = id2 := by
  decide +kernel

/-- The exact Kraus action on a density matrix or Pauli input. -/
def damping (input : Mat2) : Mat2 :=
  ((noJump.mul input).mul noJump.dagger).add
    (((lower.mul input).mul lower.dagger).scale (3 / 4))

/-- One preparation, initialization sign, measurement basis and readout sign. -/
abbrev Record := Axis × Bool × Axis × Bool

/-- The actual Born mass conditional on the preparation and measurement basis. -/
def born (r : Record) : Rat :=
  (Mat2.trace ((projector r.2.2.1 r.2.2.2).mul (damping (projector r.1 r.2.1)))).re

/-- Enumerate all six preparations, three measurements and two readout signs. -/
def records : List Record :=
  ([Axis.x, Axis.y, Axis.z]).flatMap fun p =>
    ([false, true]).flatMap fun s =>
      ([Axis.x, Axis.y, Axis.z]).flatMap fun b =>
        ([false, true]).map fun a => (p, s, b, a)

/-- The conditional Born masses are averaged over the eighteen uniform settings. -/
def average (score : Record → Rat) : Rat :=
  (records.foldl (fun sum r => sum + born r * score r) 0) / 18

/-- The preparation sign is assigned to the Z role under the printed Eq. (12). -/
def printedScore (r : Record) : Rat := if r.1 = .z then 3 * sign r.2.1 else 0

/-- The measurement sign is assigned to Z when Z denotes the output. -/
def outputScore (r : Record) : Rat :=
  if r.2.2.1 = .z then 3 * sign r.2.2.2 else 0

/-- Eq. (11) for identity input and the Z output of the same Kraus map. -/
def transferZI : Rat := ((pauli .z).mul (damping (id2.scale (1 / 2)))).trace.re

/-- The complete finite Born calculation disagrees with the printed estimator. -/
theorem printed_mismatch : average printedScore = 0 ∧
    average outputScore = transferZI ∧ transferZI = 3 / 4 := by
  decide +kernel

/-- The complete fixed-channel comparison, including trace preservation of the Kraus map. -/
def PauliRoleMismatch : Prop :=
  (noJump.dagger.mul noJump).add ((lower.dagger.mul lower).scale (3 / 4)) = id2 ∧
    average printedScore = 0 ∧ average outputScore = transferZI ∧ transferZI = 3 / 4

/-- Both exact arithmetic results witness the fixed-channel source comparison. -/
theorem source_mismatch : PauliRoleMismatch := ⟨kraus_complete, printed_mismatch⟩

end Qatlib.Papers.LindShadExp26.PauliRoleKraus
