module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

/-! # Finite-field labels for the minimal Clifford Z-tableau

Appendix B of [MinCliffMUB24] writes the binary Gram matrix of field
multiplication in a polynomial basis. The paper uses coordinate zero in
Eq. (8). Any one basis coordinate is a nonzero functional, so the same
field argument proves separation in each such coordinate.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Module

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau

variable {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The coordinate of the triple field product that encodes the graph-state tableau. -/
def mask (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (v : K) :
    Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => b.coord k (v * b i * b j)

/-- Each tableau is symmetric, so its off-diagonal bits specify undirected CZ gates. -/
theorem mask_symmetric (b : Basis (Fin n) (ZMod 2) K) (k i j : Fin n) (v : K) :
    mask b k v i j = mask b k v j i := by
  unfold mask
  congr 1
  ring

/-- Adding two finite-field setting labels XORs their binary masks entrywise. -/
theorem mask_add (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (u v : K) :
    mask b k (u+v) = mask b k u + mask b k v := by
  ext i j
  simp [mask, add_mul]

/-- Proposition 3: in a polynomial basis the entry depends only on the
anti-diagonal i+j, including indices whose power requires field reduction. -/
theorem power_mask_entry (b : Basis (Fin n) (ZMod 2) K) (a : K)
    (hb : ∀ i : Fin n, b i = a ^ (i : ℕ)) (k i j : Fin n) (v : K) :
    mask b k v i j = b.coord k (v * a ^ ((i : ℕ) + (j : ℕ))) := by
  simp [mask, hb, pow_add, mul_assoc]

/-- The binary row action is exactly multiplication by the setting label
followed by the product-coordinate pairing in Eq. (B4). -/
theorem row_action (b : Basis (Fin n) (ZMod 2) K) (k j : Fin n)
    (v : K) (x : Fin n → ZMod 2) :
    (∑ i, x i * mask b k v i j) = b.coord k ((v * b.equivFun.symm x) * b j) := by
  rw [b.equivFun_symm_apply]
  simp [mask, Finset.mul_sum, Finset.sum_mul]

private theorem coordinate_separates (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (v : K)
    (h : ∀ j, b.coord k (v * b j) = 0) : v = 0 := by
  have hz (z : K) : b.coord k (v*z) = 0 := by
    calc
      _ = b.coord k (v * ∑ i, b.repr z i • b i) := by rw [b.sum_repr]
      _ = ∑ i, b.repr z i * b.coord k (v * b i) := by
        rw [Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_smul_comm, map_smul, smul_eq_mul]
      _ = 0 := by simp [h]
  by_contra hv
  have contra := hz (v⁻¹ * b k)
  rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul] at contra
  simp [Basis.coord_apply, Basis.repr_self] at contra

/-- Distinct finite-field labels cannot give the same Z component for
any nonzero X word. This is the nonintersection assertion after Eq. (B9). -/
theorem label_injective (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    Function.Injective (fun v : K => fun j => ∑ i, x i * mask b k v i j) := by
  intro u v h
  have annihilates (j : Fin n) : b.coord k (((u-v) * b.equivFun.symm x) * b j) = 0 := by
    have same := congrFun h j
    simp only [row_action] at same
    rw [sub_mul, sub_mul, map_sub, sub_eq_zero]
    exact same
  have hz := coordinate_separates b k _ annihilates
  have nonzero : b.equivFun.symm x ≠ 0 := fun hz' =>
    hx (b.equivFun.symm.injective (hz'.trans b.equivFun.symm.map_zero.symm))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right nonzero)

/-- A nonzero X word occurs in precisely one finite-field setting for each Z word. -/
theorem unique_setting [Fintype K] (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (x z : Fin n → ZMod 2) (hx : x ≠ 0) :
    ∃! v : K, (fun j => ∑ i, x i * mask b k v i j) = z := by
  let f := fun v : K => fun j => ∑ i, x i * mask b k v i j
  have hi : Function.Injective f := label_injective b k x hx
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hi, Fintype.card_congr b.equivFun.toEquiv⟩
  obtain ⟨v,hv⟩ := hb.2 z
  exact ⟨v,hv,fun w hw => hi (hw.trans hv.symm)⟩

end QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
