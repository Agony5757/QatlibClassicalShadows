/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LindShadExp26.PauliRoleKraus
import all QatlibClassicalShadows.Papers.LindShadExp26.PauliRoleKraus

/-!
# Pauli indices in the one-qubit dissipator and transfer derivative

On p. 3 of arXiv:2602.14694v1 the factor multiplying `P ρ Q` in Eq. (3)
reverses the coefficient indices obtained by expanding the jump of Eq. (1).
The displayed matrix pairing following Eq. (8) also reverses the input and
output roles used in Eqs. (5)–(7). The lowering jump distinguishes both
orientations using exact rational matrix arithmetic.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.LindShadExp26.PauliIndexedJump

open Qatlib.Papers.LindShadExp26.PauliRoleKraus

/-- Complex scalar multiplication of a two-dimensional matrix. -/
def scaleC (s : GQ) (x : Mat2) : Mat2 := ⟨s.mul x.a, s.mul x.b, s.mul x.c, s.mul x.d⟩

/-- The coefficients of the jump `(X + i Y) / 2` in the fixed Pauli basis. -/
def coeff : Axis → GQ
  | .x => GQ.real (1 / 2)
  | .y => ⟨0, 1 / 2⟩
  | .z => GQ.real 0

/-- The nonidentity axes needed for the expansion. -/
def axes : List Axis := [.x, .y, .z]

/-- Sum the weighted Pauli terms to recover the actual jump. -/
def expandedJump : Mat2 :=
  axes.foldl (fun acc a => acc.add (scaleC (coeff a) (pauli a))) (id2.scale 0)

/-- The Eq. (1) dissipator evaluated at a given operator with no Hamiltonian term. -/
def dissipator (J ρ : Mat2) : Mat2 :=
  let rate := J.dagger.mul J
  ((J.mul ρ).mul J.dagger).add (((rate.mul ρ).add (ρ.mul rate)).scale (-1 / 2))

/-- The matrix factor multiplying each scalar coefficient in Eq. (3). -/
def pairTerm (P Q ρ : Mat2) : Mat2 :=
  let rate := Q.mul P
  ((P.mul ρ).mul Q).add (((rate.mul ρ).add (ρ.mul rate)).scale (-1 / 2))

/-- The finite Pauli expansion with a specified ordering of the coefficient indices. -/
def expandedDissipator (weight : Axis → Axis → GQ) (ρ : Mat2) : Mat2 :=
  axes.foldl (fun acc p => axes.foldl (fun part q =>
    part.add (scaleC (weight p q) (pairTerm (pauli p) (pauli q) ρ))) acc) (id2.scale 0)

/-- With complex jump coefficients the two weight conventions give opposite results on identity. -/
def DissipationOrder : Prop :=
  expandedJump = lower ∧ dissipator lower id2 = pauli .z ∧
    expandedDissipator (fun p q => (coeff p).mul (coeff q).conj) id2 = pauli .z ∧
    expandedDissipator (fun p q => (coeff q).mul (coeff p).conj) id2 = (pauli .z).scale (-1)

/-- Eq. (1) agrees with the corrected coefficient order for the exact lowering jump. -/
theorem dissipation_order : DissipationOrder := by
  unfold DissipationOrder
  decide +kernel

/-- The left pairing uses the input inside the generator, as in Eq. (7). -/
def TransferOrder : Prop :=
  ((pauli .z).mul (dissipator lower id2)).trace = GQ.real 2 ∧
    (id2.mul (dissipator lower (pauli .z))).trace = GQ.real 0

/-- The Eq. (7) and post-Eq. (8) pairings give different derivatives for identity input and Z output. -/
theorem transfer_order : TransferOrder := by
  unfold TransferOrder
  decide +kernel

end Qatlib.Papers.LindShadExp26.PauliIndexedJump
