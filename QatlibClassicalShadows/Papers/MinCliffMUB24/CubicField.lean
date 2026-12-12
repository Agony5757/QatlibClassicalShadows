module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.ThreeWireMasks
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NormNum

/-! # The source's three-qubit finite field

Appendix B.5 chooses x³+x+1. It has neither binary element as a root,
so its quotient is a field. Its polynomial basis witnesses the displayed
three-wire tableaus without a hypothesis about the existence of that model.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Module
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
open QatlibClassicalShadows.Papers.MinCliffMUB24.ThreeWireMasks

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.CubicField

/-- The fixed primitive polynomial selected in Appendix B.5. -/
def cubic : Polynomial (ZMod 2) := X^3 + (X + C 1)

/-- The quotient has polynomial degree three, fixing the number of wires. -/
theorem cubic_degree : cubic.natDegree = 3 := by
  rw [cubic, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

/-- The source polynomial is irreducible over the binary field. -/
theorem cubic_irreducible : Irreducible cubic := by
  apply irreducible_of_degree_le_three_of_not_isRoot (p := cubic)
  · simp [cubic_degree]
  · intro x
    have bits : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
    rcases bits x with rfl | rfl <;> simp [IsRoot, cubic]
    decide

instance : Fact (Irreducible cubic) := ⟨cubic_irreducible⟩

/-- The eight-element field in the explicit example. -/
abbrev BinaryCubic := AdjoinRoot cubic

/-- Root represented by the polynomial indeterminate. -/
def alpha : BinaryCubic := AdjoinRoot.root cubic

/-- The ordered basis 1, alpha, alpha² on the three physical wires. -/
def cubicBasis : Basis (Fin 3) (ZMod 2) BinaryCubic :=
  (AdjoinRoot.powerBasis cubic_irreducible.ne_zero).basis.reindex (finCongr cubic_degree)

private theorem cubic_powers (i : Fin 3) : cubicBasis i = alpha^(i:ℕ) := by
  rw [cubicBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem cubic_relation : alpha^3 = alpha + 1 := by
  let _ : CharP BinaryCubic 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) BinaryCubic).injective 2
  have h : aeval alpha cubic = 0 := by rw [alpha, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hr : alpha^3 + (alpha+1) = 0 := by simpa [cubic] using h
  calc
    _ = alpha^3 + ((alpha+1) + (alpha+1)) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by rw [← add_assoc, hr, zero_add]

/-- The three generator masks of the concrete quotient are exactly the matrices of Eq. (B19). -/
theorem cubic_masks (r : Fin 3) : mask cubicBasis 0 (alpha^(r:ℕ)) = generators r :=
  three_masks cubicBasis alpha cubic_powers cubic_relation r

end QatlibClassicalShadows.Papers.MinCliffMUB24.CubicField
