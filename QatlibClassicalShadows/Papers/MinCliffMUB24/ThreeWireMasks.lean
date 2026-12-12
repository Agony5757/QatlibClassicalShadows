module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three-wire masks for the polynomial x³ + x + 1

Appendix B.5 of [MinCliffMUB24] computes three generating masks for
eight phase circuits. The constant coordinates here are obtained by
reduction in the polynomial basis, before assembling the matrices.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Module
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.ThreeWireMasks

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The three matrices printed in Eq. (B19), indexed by field basis element. -/
def generators : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ![!![1,0,0;0,0,1;0,1,0], !![0,0,1;0,1,0;1,0,1], !![0,1,0;1,0,1;0,1,1]]

private theorem coeff_recur (b : Basis (Fin 3) (ZMod 2) K) (a : K)
    (ha : a^3 = a+1) (e : ℕ) :
    b.coord 0 (a^(e+3)) = b.coord 0 (a^(e+1)) + b.coord 0 (a^e) := by
  rw [pow_add, ha, mul_add, mul_one, map_add, pow_succ]

/-- Reduction by x³ = x + 1 gives all seven anti-diagonal bits needed for Eq. (B19). -/
theorem constant_bits (b : Basis (Fin 3) (ZMod 2) K) (a : K)
    (hb : ∀ i : Fin 3, b i = a ^ (i : ℕ)) (ha : a^3 = a+1) (i : Fin 7) :
    b.coord 0 (a^(i : ℕ)) = ![1,0,0,1,0,1,1] i := by
  have first (i : Fin 3) : b.coord 0 (a^(i : ℕ)) = if i = 0 then 1 else 0 := by
    rw [← hb, Basis.coord_apply, Basis.repr_self_apply]
  have h0 := first 0
  have h1 := first 1
  have h2 := first 2
  have h3 := coeff_recur b a ha 0
  have h4 := coeff_recur b a ha 1
  have h5 := coeff_recur b a ha 2
  have h6 := coeff_recur b a ha 3
  norm_num at h0 h1 h2 h3 h4 h5 h6
  fin_cases i <;> norm_num [h3,h4,h5,h6,h2,h1,h0]

/-- All three field-generated masks agree with the source matrices entry by entry. -/
theorem three_masks (b : Basis (Fin 3) (ZMod 2) K) (a : K)
    (hb : ∀ i : Fin 3, b i = a ^ (i : ℕ)) (ha : a^3 = a+1) (r : Fin 3) :
    mask b 0 (a^(r : ℕ)) = generators r := by
  ext i j
  rw [power_mask_entry b a hb, ← pow_add]
  let k : Fin 7 := ⟨r.val + (i.val+j.val), by omega⟩
  change b.coord 0 (a ^ k.val) = _
  rw [constant_bits b a hb ha k]
  fin_cases r <;> fin_cases i <;> fin_cases j <;> rfl

end QatlibClassicalShadows.Papers.MinCliffMUB24.ThreeWireMasks
