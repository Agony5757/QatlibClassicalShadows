/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bipartite partial traces, the swap operator, and reduction-map positivity

arXiv:2604.13165v2, Sec. II, Eqs. (2.1)-(2.2) projects the reduction criterion
`R_A(ρ) = ρ_A ⊗ I_B − ρ` onto the operator tuple `V = {I, ρ_A ⊗ I_B, I_A ⊗ ρ_B, ρ}`.
This module provides the bipartite linear-algebra layer for that construction:
partial traces over either factor of `Matrix (κ × n) (κ × n) ℂ`, the trace rule
`Tr[(X ⊗ I) Y] = Tr[X · Tr_B(Y)]`, the swap operator on `ι × ι`, and the positivity
core of the reduction criterion: `Tr(B) • I − B` is positive semidefinite for every
positive semidefinite `B`, hence both reduction maps are positive semidefinite on
separable operators. It also records that `partialTransposeRef` preserves
separability and gives the pure-state idempotence helper used by the witness
modules. Separability and `partialTransposeRef` are taken from
`Qatlib.Foundations.PPTMatrix.OperatorCones`.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace Qatlib.Papers.ThirdOrderEnt26.BipartiteTrace

open Qatlib.Foundations.PPTMatrix.OperatorCones

variable {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Partial traces over the two factors -/

/-- The partial trace over the second factor `n` of a bipartite operator. -/
def trB (X : Matrix (κ × n) (κ × n) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun i j => ∑ a : n, X (i, a) (j, a)

/-- The partial trace over the first factor `κ` of a bipartite operator. -/
def trA (X : Matrix (κ × n) (κ × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑ a : κ, X (a, i) (a, j)

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- Entry of the partial trace over the second factor. -/
@[simp] theorem trB_apply (X : Matrix (κ × n) (κ × n) ℂ) (i j : κ) :
    trB X i j = ∑ a : n, X (i, a) (j, a) :=
  rfl

omit [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Entry of the partial trace over the first factor. -/
@[simp] theorem trA_apply (X : Matrix (κ × n) (κ × n) ℂ) (i j : n) :
    trA X i j = ∑ a : κ, X (a, i) (a, j) :=
  rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- The partial trace over the second factor commutes with finite sums. -/
theorem trB_sum {ι' : Type*} [Fintype ι'] (X : ι' → Matrix (κ × n) (κ × n) ℂ) :
    trB (∑ i, X i) = ∑ i, trB (X i) := by
  ext i j
  simp [Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- The partial trace over the first factor commutes with finite sums. -/
theorem trA_sum {ι' : Type*} [Fintype ι'] (X : ι' → Matrix (κ × n) (κ × n) ℂ) :
    trA (∑ i, X i) = ∑ i, trA (X i) := by
  ext i j
  simp [Matrix.sum_apply]
  exact Finset.sum_comm

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- The partial trace over the second factor commutes with scalar multiplication. -/
theorem trB_smul (c : ℂ) (X : Matrix (κ × n) (κ × n) ℂ) : trB (c • X) = c • trB X := by
  ext i j
  simp [Finset.mul_sum]

omit [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- The partial trace over the first factor commutes with scalar multiplication. -/
theorem trA_smul (c : ℂ) (X : Matrix (κ × n) (κ × n) ℂ) : trA (c • X) = c • trA X := by
  ext i j
  simp [Finset.mul_sum]

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- Partial trace of a Kronecker product over the second factor: `Tr_B(A ⊗ B) = Tr(B) • A`. -/
theorem trB_kronecker (A : Matrix κ κ ℂ) (B : Matrix n n ℂ) :
    trB (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp only [trB_apply, Matrix.kronecker_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.smul_apply, ← Finset.mul_sum]
  ring

omit [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Partial trace of a Kronecker product over the first factor: `Tr_A(A ⊗ B) = Tr(A) • B`. -/
theorem trA_kronecker (A : Matrix κ κ ℂ) (B : Matrix n n ℂ) :
    trA (A ⊗ₖ B) = A.trace • B := by
  ext i j
  simp only [trA_apply, Matrix.kronecker_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.smul_apply, ← Finset.sum_mul]
  ring

omit [DecidableEq κ] [DecidableEq n] in
/-- The partial trace over the second factor preserves the full trace. -/
theorem trace_trB (X : Matrix (κ × n) (κ × n) ℂ) : (trB X).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag_apply, trB, Fintype.sum_prod_type]

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- The partial trace over the second factor preserves positive semidefiniteness. -/
theorem trB_posSemidef {X : Matrix (κ × n) (κ × n) ℂ} (hX : X.PosSemidef) :
    (trB X).PosSemidef := by
  have hsum : trB X = ∑ a : n, X.submatrix (fun i => (i, a)) (fun i => (i, a)) := by
    ext i j
    simp [trB, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum]
  exact Matrix.posSemidef_sum _ fun a _ => hX.submatrix _

omit [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- The partial trace over the first factor preserves positive semidefiniteness. -/
theorem trA_posSemidef {X : Matrix (κ × n) (κ × n) ℂ} (hX : X.PosSemidef) :
    (trA X).PosSemidef := by
  have hsum : trA X = ∑ a : κ, X.submatrix (fun j => (a, j)) (fun j => (a, j)) := by
    ext i j
    simp [trA, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum]
  exact Matrix.posSemidef_sum _ fun a _ => hX.submatrix _

omit [DecidableEq κ] in
/-- Trace rule for the left factor, the identity `Tr[(X_A ⊗ I_B) Y] = Tr[X_A Tr_B(Y)]`
used throughout Sec. III of the source. -/
theorem trace_kronecker_one_mul (A : Matrix κ κ ℂ) (X : Matrix (κ × n) (κ × n) ℂ) :
    Matrix.trace ((A ⊗ₖ (1 : Matrix n n ℂ)) * X) = Matrix.trace (A * trB X) := by
  have key : ∀ (i : κ) (a : n) (j : κ),
      (∑ b : n, A i j * (if a = b then (1 : ℂ) else 0) * X (j, b) (i, a))
        = A i j * X (j, a) (i, a) := by
    intro i a j
    have hterm : ∀ b : n, A i j * (if a = b then (1 : ℂ) else 0) * X (j, b) (i, a)
        = (if a = b then A i j * X (j, b) (i, a) else 0) := by
      intro b
      by_cases hab : a = b <;> simp [hab]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, trB_apply, Fintype.sum_prod_type, key]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ### The swap operator on a product basis -/

/-- The swap operator on `ι × ι`: it exchanges the two tensor factors in the product basis. -/
def swapMat (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

omit [Fintype ι] in
/-- Entry of the swap operator. -/
@[simp] theorem swapMat_apply (x y : ι × ι) :
    swapMat ι x y = if x.1 = y.2 ∧ x.2 = y.1 then (1 : ℂ) else 0 :=
  rfl

/-- The swap operator is an involution. -/
theorem swapMat_mul_swapMat : swapMat ι * swapMat ι = 1 := by
  ext x y
  simp only [Matrix.mul_apply, swapMat_apply, Matrix.one_apply]
  have hsingle : ∀ z : ι × ι, z ≠ (x.2, x.1) →
      (if x.1 = z.2 ∧ x.2 = z.1 then (1 : ℂ) else 0)
        * (if z.1 = y.2 ∧ z.2 = y.1 then (1 : ℂ) else 0) = 0 := by
    intro z hz
    have hfalse : ¬ (x.1 = z.2 ∧ x.2 = z.1) := by
      intro hcon
      exact hz (Prod.ext (show z.1 = x.2 from hcon.2.symm)
        (show z.2 = x.1 from hcon.1.symm))
    simp [hfalse]
  rw [Finset.sum_eq_single_of_mem (x.2, x.1) (Finset.mem_univ _) (fun z _ => hsingle z)]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hxy' : ¬ (x.2 = y.2 ∧ x.1 = y.1) := fun hcon => hxy (Prod.ext hcon.2 hcon.1)
    simp [hxy', hxy]

/-- The trace of the swap operator on `ι × ι` is the cardinality of `ι`. -/
theorem swapMat_trace :
    (swapMat ι).trace = ((Fintype.card ι : ℕ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, swapMat_apply]
  have hterm : ∀ a b : ι, (if a = b ∧ b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
    intro a b
    by_cases hab : a = b <;> simp [hab]
  simp only [Fintype.sum_prod_type, hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp

/-- Tracing the swap operator over the second factor gives the identity. -/
theorem trB_swapMat : trB (swapMat ι) = 1 := by
  ext i j
  simp only [trB_apply, swapMat_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hsingle : ∀ b : ι, b ≠ i → (if i = b ∧ b = i then (1 : ℂ) else 0) = 0 := by
      intro b hb
      simp [hb]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun b _ => hsingle b)]
    simp
  · have hfalse : ∀ b : ι, ¬ (i = b ∧ b = j) := fun b h => hij (h.1.trans h.2)
    rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb := hfalse b
    simp [hb]

/-! ### Positivity of the reduction core -/

/-- A complex number times its conjugate is its norm squared, in `star` form. -/
theorem star_mul_self (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) :=
  (Complex.normSq_eq_conj_mul_self (z := z)).symm

omit [DecidableEq ι] in
/-- The `B`-factor quadratic form `⟪v, B v⟫` written as a real sum of squared moduli. -/
theorem star_dotProduct_self (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  show ∑ i, star (v i) * v i = _
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => star_mul_self (v i)

omit [DecidableEq ι] in
/-- Adjointness of `mulVec` against the conjugate transpose, in dot-product form. -/
theorem star_dotProduct_conjTranspose_mulVec (M : Matrix ι ι ℂ) (v w : ι → ℂ) :
    star v ⬝ᵥ (Mᴴ *ᵥ w) = star (M *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.mulVec_conjTranspose, Matrix.star_dotProduct_star, ← Matrix.dotProduct_mulVec,
    Matrix.star_dotProduct, star_star]

/-- A real scalar is self-adjoint after coercion to `ℂ`, phrased with `star`. -/
theorem star_ofReal (r : ℝ) : star ((r : ℂ)) = (r : ℂ) :=
  Complex.conj_ofReal r

/-- **Reduction core.** For a positive semidefinite `B`, the operator
`Tr(B) • I − B` is positive semidefinite; this is the positivity heart of the
reduction criterion in Eq. (2.1) of the source. -/
theorem posSemidef_trace_smul_one_sub {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    (((Matrix.trace B).re : ℂ) • (1 : Matrix ι ι ℂ) - B).PosSemidef := by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : Matrix ι ι ℂ, B = Sᴴ * S :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have htrace : ((Sᴴ * S).trace).re = ∑ i, ∑ j, Complex.normSq (S i j) := by
    have h : (Sᴴ * S).trace = ((∑ i, ∑ j, Complex.normSq (S j i) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_mul_self, ← Complex.ofReal_sum]
    rw [h, Complex.ofReal_re, Finset.sum_comm]
  have hrow : ∀ (i : ι) (v : ι → ℂ),
      Complex.normSq ((S *ᵥ v) i) ≤ (∑ j, Complex.normSq (S i j)) * ∑ j, Complex.normSq (v j) := by
    intro i v
    have h1 : ‖(S *ᵥ v) i‖ ≤ ∑ j, ‖S i j‖ * ‖v j‖ := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine le_trans (norm_sum_le Finset.univ fun j => S i j * v j) ?_
      exact Finset.sum_le_sum fun j _ => (Complex.norm_mul _ _).le
    have h2 : (∑ j, ‖S i j‖ * ‖v j‖) ^ 2 ≤ (∑ j, ‖S i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have h3 : Complex.normSq ((S *ᵥ v) i) = ‖(S *ᵥ v) i‖ ^ 2 := by
      rw [← Complex.norm_mul_self_eq_normSq, ← pow_two]
    have h4 : (∑ j, ‖S i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2
        = (∑ j, Complex.normSq (S i j)) * ∑ j, Complex.normSq (v j) := by
      simp only [← Complex.norm_mul_self_eq_normSq, sq]
    have hnonneg : 0 ≤ ∑ j, ‖S i j‖ * ‖v j‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc Complex.normSq ((S *ᵥ v) i) = ‖(S *ᵥ v) i‖ ^ 2 := h3
      _ ≤ (∑ j, ‖S i j‖ * ‖v j‖) ^ 2 := by nlinarith [h1, hnonneg, norm_nonneg ((S *ᵥ v) i)]
      _ ≤ (∑ j, ‖S i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := h2
      _ = (∑ j, Complex.normSq (S i j)) * ∑ j, Complex.normSq (v j) := h4
  have hsum : ∀ v : ι → ℂ,
      (∑ i, Complex.normSq ((S *ᵥ v) i))
        ≤ ((∑ i, ∑ j, Complex.normSq (S i j))) * ∑ j, Complex.normSq (v j) := by
    intro v
    have hstep : ∑ i, Complex.normSq ((S *ᵥ v) i)
        ≤ ∑ i, (∑ j, Complex.normSq (S i j)) * ∑ j, Complex.normSq (v j) :=
      Finset.sum_le_sum fun i _ => hrow i v
    rw [← Finset.sum_mul] at hstep
    exact hstep
  have hq : ∀ v : ι → ℂ,
      star v ⬝ᵥ (((((Sᴴ * S).trace).re : ℂ) • (1 : Matrix ι ι ℂ) - Sᴴ * S) *ᵥ v)
      = ((((Sᴴ * S).trace).re * ∑ i, Complex.normSq (v i)
          - ∑ i, Complex.normSq ((S *ᵥ v) i) : ℝ) : ℂ) := by
    intro v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self, ← Matrix.mulVec_mulVec,
      star_dotProduct_conjTranspose_mulVec, star_dotProduct_self, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      star_ofReal]
  · intro v
    rw [hq v]
    refine Complex.nonneg_iff.mpr ⟨?_, (Complex.ofReal_im _).symm⟩
    rw [Complex.ofReal_re, htrace]
    exact sub_nonneg.mpr (hsum v)

/-! ### The reduction maps of the source, Eq. (2.1) -/

/-- The reduction map on the `A` orientation: `R_A(ρ) = ρ_A ⊗ I_B − ρ`. -/
def reductionA (ρ : Matrix (κ × n) (κ × n) ℂ) : Matrix (κ × n) (κ × n) ℂ :=
  trB ρ ⊗ₖ (1 : Matrix n n ℂ) - ρ

/-- The reduction map on the `B` orientation: `R_B(ρ) = I_A ⊗ ρ_B − ρ`. -/
def reductionB (ρ : Matrix (κ × n) (κ × n) ℂ) : Matrix (κ × n) (κ × n) ℂ :=
  (1 : Matrix κ κ ℂ) ⊗ₖ trA ρ - ρ

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Kronecker products distribute over subtraction on the right factor. -/
theorem kronecker_sub_right (A : Matrix κ κ ℂ) (X Y : Matrix n n ℂ) :
    A ⊗ₖ (X - Y) = A ⊗ₖ X - A ⊗ₖ Y := by
  ext p q
  simp [Matrix.sub_apply, mul_sub]

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Kronecker products distribute over subtraction on the left factor. -/
theorem kronecker_sub_left (X Y : Matrix κ κ ℂ) (B : Matrix n n ℂ) :
    (X - Y) ⊗ₖ B = X ⊗ₖ B - Y ⊗ₖ B := by
  ext p q
  simp [Matrix.sub_apply, sub_mul]

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- A Kronecker product with a sum on the left factor equals the sum of Kronecker products. -/
theorem sum_kronecker {ι' : Type*} [Fintype ι'] (Ms : ι' → Matrix κ κ ℂ)
    (B : Matrix n n ℂ) : (∑ i, Ms i) ⊗ₖ B = ∑ i, Ms i ⊗ₖ B := by
  ext p q
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- A Kronecker product with a sum on the right factor equals the sum of Kronecker products. -/
theorem kronecker_sum {ι' : Type*} [Fintype ι'] (A : Matrix κ κ ℂ)
    (Ns : ι' → Matrix n n ℂ) : A ⊗ₖ (∑ i, Ns i) = ∑ i, A ⊗ₖ Ns i := by
  ext p q
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [DecidableEq ι] in
/-- A positive semidefinite matrix has real trace, hence the complex trace equals its
real part cast to `ℂ`. -/
theorem trace_eq_real_of_posSemidef {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    B.trace = ((B.trace).re : ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  exact (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm

omit [DecidableEq κ] in
/-- Every separable operator has positive semidefinite `A`-reduction map, Eq. (2.1). -/
theorem reductionA_posSemidef {ρ : Matrix (κ × n) (κ × n) ℂ} (hρ : IsSeparable ρ) :
    (reductionA ρ).PosSemidef := by
  obtain ⟨N, A, B, hA, hB, rfl⟩ := hρ
  have htr : trB (∑ i, A i ⊗ₖ B i) = ∑ i, (((B i).trace).re : ℂ) • A i := by
    rw [trB_sum]
    simp only [trB_kronecker]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_eq_real_of_posSemidef (hB i), Complex.ofReal_re]
  have hstep : trB (∑ i, A i ⊗ₖ B i) ⊗ₖ (1 : Matrix n n ℂ) - ∑ i, A i ⊗ₖ B i
      = ∑ i, A i ⊗ₖ ((((B i).trace).re : ℂ) • (1 : Matrix n n ℂ) - B i) := by
    rw [htr, sum_kronecker, ← Finset.sum_sub_distrib]
    simp only [kronecker_sub_right, Matrix.smul_kronecker, Matrix.kronecker_smul]
  unfold reductionA
  rw [hstep]
  exact Matrix.posSemidef_sum _ fun i _ =>
    (hA i).kronecker (posSemidef_trace_smul_one_sub (hB i))

omit [DecidableEq n] in
/-- Every separable operator has positive semidefinite `B`-reduction map, Eq. (2.1). -/
theorem reductionB_posSemidef {ρ : Matrix (κ × n) (κ × n) ℂ} (hρ : IsSeparable ρ) :
    (reductionB ρ).PosSemidef := by
  obtain ⟨N, A, B, hA, hB, rfl⟩ := hρ
  have htr : trA (∑ i, A i ⊗ₖ B i) = ∑ i, (((A i).trace).re : ℂ) • B i := by
    rw [trA_sum]
    simp only [trA_kronecker]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_eq_real_of_posSemidef (hA i), Complex.ofReal_re]
  have hstep : (1 : Matrix κ κ ℂ) ⊗ₖ trA (∑ i, A i ⊗ₖ B i) - ∑ i, A i ⊗ₖ B i
      = ∑ i, ((((A i).trace).re : ℂ) • (1 : Matrix κ κ ℂ) - A i) ⊗ₖ B i := by
    rw [htr, kronecker_sum, ← Finset.sum_sub_distrib]
    simp only [Matrix.kronecker_smul, kronecker_sub_left, ← Matrix.smul_kronecker]
  unfold reductionB
  rw [hstep]
  exact Matrix.posSemidef_sum _ fun i _ =>
    (posSemidef_trace_smul_one_sub (hA i)).kronecker (hB i)

/-! ### Partial transposition preserves separability -/

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Partial transposition on the first factor passes through Kronecker products. -/
theorem partialTransposeRef_kronecker (A : Matrix κ κ ℂ) (B : Matrix n n ℂ) :
    partialTransposeRef (A ⊗ₖ B) = Aᵀ ⊗ₖ B := by
  ext x y
  simp

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Partial transposition on the first factor commutes with finite sums. -/
theorem partialTransposeRef_sum {ι' : Type*} [Fintype ι']
    (X : ι' → Matrix (κ × n) (κ × n) ℂ) :
    partialTransposeRef (∑ i, X i) = ∑ i, partialTransposeRef (X i) := by
  ext x y
  simp [Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Partial transposition on the first factor preserves separability, the observation
between Eqs. (3.10) and (3.11) of the source. -/
theorem isSeparable_partialTransposeRef {ρ : Matrix (κ × n) (κ × n) ℂ}
    (hρ : IsSeparable ρ) : IsSeparable (partialTransposeRef ρ) := by
  obtain ⟨N, A, B, hA, hB, rfl⟩ := hρ
  rw [partialTransposeRef_sum]
  simp only [partialTransposeRef_kronecker]
  exact isSeparable_sum_kronecker (fun i => (A i)ᵀ) B (fun i => (hA i).transpose) hB

/-! ### Pure-state helpers -/

omit [DecidableEq ι] in
/-- A normalized vector's pure operator is idempotent. -/
theorem pureState_mul_self {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    pureState v * pureState v = pureState v := by
  unfold pureState
  rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]

end Qatlib.Papers.ThirdOrderEnt26.BipartiteTrace
