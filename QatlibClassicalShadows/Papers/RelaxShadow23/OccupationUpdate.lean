/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-site Pauli occupation update

Equation (S14) of the [fixed supplement](https://arxiv.org/abs/2212.11963v3)
updates the occupation pair by an operation that fixes the identity and is
uniform over nonidentity phase-free Pauli labels on a nonempty input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.RelaxShadow23.OccupationUpdate

open scoped BigOperators Classical

/-- The traceless labels at one site, with the identity omitted. -/
abbrev Active (q : ℕ) := Fin (q ^ 2 - 1)

/-- Nonidentity pairs split into first-only, second-only and both-active pairs. -/
abbrev OccupiedPair (q : ℕ) := (Active q ⊕ Active q) ⊕ (Active q × Active q)

/-- The actual pair of local labels, using `none` for the identity. -/
def pairLabels {q : ℕ} (input : Unit ⊕ OccupiedPair q) : (Option (Active q)) × (Option (Active q)) :=
  match input with
  | .inl _ => (none, none)
  | .inr (.inl (.inl x)) => (some x, none)
  | .inr (.inl (.inr y)) => (none, some y)
  | .inr (.inr (x,y)) => (some x, some y)

/-- Every two-site label pair has a unique representation by its occupation class. -/
def pairLabelsEquiv (q : ℕ) :
    (Unit ⊕ OccupiedPair q) ≃ (Option (Active q)) × (Option (Active q)) where
  toFun := pairLabels
  invFun
    | (none,none) => .inl ()
    | (some x,none) => .inr (.inl (.inl x))
    | (none,some y) => .inr (.inl (.inr y))
    | (some x,some y) => .inr (.inr (x,y))
  left_inv := by
    rintro (_ | ((x | y) | ⟨x,y⟩)) <;> rfl
  right_inv := by
    rintro ⟨x,y⟩
    cases x <;> cases y <;> rfl

/-- The number of labels in each support class in the basis of Eq. (S14). -/
def classCount (q : ℕ) (row : Fin 4) : ℕ :=
  if row = 0 then 0
  else if row = 1 then Fintype.card (Active q)
  else if row = 2 then Fintype.card (Active q)
  else Fintype.card (Active q × Active q)

/-- The denominator counts every nonidentity two-site label exactly once. -/
theorem occupied_count (q : ℕ) :
    Fintype.card (OccupiedPair q) = (q ^ 2 - 1) + (q ^ 2 - 1) + (q ^ 2 - 1) * (q ^ 2 - 1) := by
  simp

/-- The matrix obtained by uniformly selecting a nonidentity pair on occupied input. -/
def countUpdate (q : ℕ) (row column : Fin 4) : ℚ :=
  if column = 0 then (if row = 0 then 1 else 0)
  else (classCount q row : ℚ) / Fintype.card (OccupiedPair q)

/-- The coefficient denoted by `a` in the source. -/
def singleWeight (q : ℕ) : ℚ := 1 / ((q : ℚ) ^ 2 + 1)

/-- The entries displayed in the source's Eq. (S14). -/
def printedUpdate (q : ℕ) (row column : Fin 4) : ℚ :=
  if column = 0 then (if row = 0 then 1 else 0)
  else if row = 0 then 0
  else if row = 1 then singleWeight q
  else if row = 2 then singleWeight q
  else 1 - 2 * singleWeight q

/-- The conditional count gives the exact four-by-four update at every integer local dimension. -/
theorem count_update_eq (q : ℕ) (hq : 2 ≤ q) (row column : Fin 4) :
    countUpdate q row column = printedUpdate q row column := by
  have hqR : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqN : 1 ≤ q ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hb : (q : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hc : (q : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  have hc' : 1 + (q : ℚ) ^ 2 ≠ 0 := by positivity
  by_cases h : column = 0
  · simp [countUpdate, printedUpdate, h]
  · fin_cases row <;> simp [countUpdate, printedUpdate, h, classCount, singleWeight,
      Fintype.card_prod, Nat.cast_sub hqN] <;>
      field_simp [hb, hc, hc'] <;> ring

/-- The positive local occupation law of a uniformly chosen phase-free label. -/
def localActive (q : ℕ) : ℚ := 1 - 1 / (q : ℚ) ^ 2

/-- The independent two-site occupation weights for the uniform product label law. -/
def productOccupation (q : ℕ) (row : Fin 4) : ℚ :=
  if row = 0 then (1 - localActive q) ^ 2
  else if row = 1 then localActive q * (1 - localActive q)
  else if row = 2 then (1 - localActive q) * localActive q
  else localActive q ^ 2

/-- The product occupation with density one minus the reciprocal squared dimension is stationary
under a single local update. -/
theorem product_occupation_stationary (q : ℕ) (hq : 2 ≤ q) (row : Fin 4) :
    (∑ column, countUpdate q row column * productOccupation q column) =
      productOccupation q row := by
  have hqR : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hn : (q : ℚ) ≠ 0 := by linarith
  have hc : (q : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  simp_rw [count_update_eq q hq]
  fin_cases row <;>
    norm_num [Fin.sum_univ_succ, printedUpdate, productOccupation, singleWeight, localActive] <;>
    field_simp [hn, hc] <;> ring

/-- The exact local update and stationary product weights from the finite two-site model. -/
def OccupationUpdateLaw : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    (∀ row column, countUpdate q row column = printedUpdate q row column) ∧
    (∀ row, (∑ column, countUpdate q row column * productOccupation q column) =
      productOccupation q row)

/-- The matrix of Eq. (S14) preserves the finite uniform-product occupation law. -/
theorem occupation_update_law : OccupationUpdateLaw := by
  intro q hq
  exact ⟨count_update_eq q hq, product_occupation_stationary q hq⟩

end Qatlib.Papers.RelaxShadow23.OccupationUpdate
