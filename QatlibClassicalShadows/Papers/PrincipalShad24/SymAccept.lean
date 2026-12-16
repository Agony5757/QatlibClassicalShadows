/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric acceptance in principal eigenstate classical shadows

The fixed arXiv:2405.13939v1 describes a joint measurement whose successful
outcome is the average of permutation matrices on the input copies.
Theorem 2 bounds its trace against the product spectrum from below.
The calculation uses the all-principal word and the words with one
exceptional factor. This module covers the coarse acceptance probability.
-/

@[expose] public section
namespace Qatlib.Papers.PrincipalShad24.SymAccept

open scoped BigOperators
open Equiv Matrix
set_option autoImplicit false
set_option warningAsError true

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The matrix permuting copy registers in the product eigenbasis. -/
def copyPerm {n : ℕ} (g : Perm (Fin n)) : Matrix (Fin n → α) (Fin n → α) ℝ :=
  Matrix.of fun y x => if y = x ∘ g.symm then 1 else 0

/-- The symmetric outcome effect is the normalized average of the copy permutations. -/
noncomputable def symProjector (n : ℕ) : Matrix (Fin n → α) (Fin n → α) ℝ :=
  ((Fintype.card (Perm (Fin n)) : ℝ)⁻¹) • ∑ g : Perm (Fin n), copyPerm g

/-- The diagonal product-state weight in its product eigenbasis. -/
def wordWeight {n : ℕ} (p : α → ℝ) (w : Fin n → α) : ℝ := ∏ j, p (w j)

/-- The probability of the symmetric outcome on the tensor power of a diagonal spectrum. -/
noncomputable def symSuccess (n : ℕ) (p : α → ℝ) : ℝ :=
  ((symProjector n) * Matrix.diagonal (wordWeight p)).trace

/-- The symmetric outcome is the sum of diagonal effects weighted by the product spectrum. -/
theorem sym_success_trace (n : ℕ) (p : α → ℝ) :
    symSuccess n p = ∑ w : Fin n → α, symProjector n w w * wordWeight p w := by
  simp only [symSuccess, Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

omit [Fintype α] in
/-- Every computational diagonal entry of the symmetric projector is nonnegative. -/
theorem sym_diagonal_nonneg (n : ℕ) (w : Fin n → α) : 0 ≤ symProjector n w w := by
  classical
  simp only [symProjector, smul_apply, smul_eq_mul, Matrix.sum_apply, copyPerm, of_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg ?_)
  intro g _
  split <;> norm_num

omit [Fintype α] in
/-- The all-principal word is fixed by every copy permutation. -/
theorem all_principal_diagonal (n : ℕ) (a : α) :
    symProjector n (fun _ => a) (fun _ => a) = 1 := by
  have hg : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [symProjector, smul_apply, smul_eq_mul, Matrix.sum_apply, copyPerm, of_apply,
    Function.comp_def, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hg

/-- A product eigenbasis word with one exceptional factor. -/
def singleWord {n : ℕ} (a b : α) (i : Fin n) (j : Fin n) : α :=
  if j = i then b else a

omit [Fintype α] [DecidableEq α] in
/-- A copy permutation fixes a one-exception word exactly when it fixes the exception site. -/
theorem single_word_fixed {n : ℕ} (a b : α) (hab : b ≠ a) (i : Fin n) (g : Perm (Fin n)) :
    singleWord a b i = singleWord a b i ∘ g.symm ↔ g i = i := by
  constructor
  · intro h
    have hi := congrFun h (g i)
    change singleWord a b i (g i) = singleWord a b i (g.symm (g i)) at hi
    rw [Equiv.symm_apply_apply] at hi
    by_contra hne
    exact hab (by simpa [singleWord, hne] using hi.symm)
  · intro h
    funext j
    have hj : g.symm j = i ↔ j = i := by
      constructor
      · intro hj
        rw [← h, ← hj, Equiv.apply_symm_apply]
      · intro hj
        subst j
        nth_rw 1 [← h]
        exact g.symm_apply_apply i
    simp [singleWord, hj]

/-- Permutations factor into a destination for a marked site and a permutation fixing it. -/
def siteDecomp {n : ℕ} (i : Fin n) :
    Fin n × {g : Perm (Fin n) // g i = i} ≃ Perm (Fin n) where
  toFun x := Equiv.swap i x.1 * x.2.val
  invFun g := (g i, ⟨Equiv.swap i (g i) * g, by simp [Equiv.Perm.mul_apply]⟩)
  left_inv := by
    rintro ⟨j, ⟨g, hg⟩⟩
    have h : (Equiv.swap i j * g) i = j := by simp [Equiv.Perm.mul_apply, hg]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change Equiv.swap i ((Equiv.swap i j * g) i) * (Equiv.swap i j * g) = g
      rw [h, Equiv.swap_mul_self_mul]
  right_inv g := by
    change Equiv.swap i (g i) * (Equiv.swap i (g i) * g) = g
    rw [Equiv.swap_mul_self_mul]

omit [Fintype α] in
/-- For n+1 copies the genuine symmetric acceptance of a single exceptional word is 1/(n+1). -/
theorem single_word_diagonal (n : ℕ) (a b : α) (hab : b ≠ a) (i : Fin (n + 1)) :
    symProjector (n + 1) (singleWord a b i) (singleWord a b i) = ((n : ℝ) + 1)⁻¹ := by
  classical
  have hcard : (n + 1) * Fintype.card {g : Perm (Fin (n + 1)) // g i = i} =
      Fintype.card (Perm (Fin (n + 1))) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr (siteDecomp i)
  have hg : (Fintype.card {g : Perm (Fin (n + 1)) // g i = i} : ℝ) ≠ 0 := by
    let : Nonempty {g : Perm (Fin (n + 1)) // g i = i} := ⟨⟨1, rfl⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  simp only [symProjector, smul_apply, smul_eq_mul, Matrix.sum_apply, copyPerm, of_apply,
    single_word_fixed a b hab i]
  have hs : (∑ g : Perm (Fin (n + 1)), if g i = i then (1 : ℝ) else 0) =
      (Fintype.card {g : Perm (Fin (n + 1)) // g i = i} : ℝ) := by
    rw [Fintype.card_subtype, ← Finset.sum_filter]
    simp
  rw [hs, ← hcard, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_assoc,
    inv_mul_cancel₀ hg, mul_one]

omit [Fintype α] [DecidableEq α] in
/-- The single-exception product weight has n principal factors and one residual factor. -/
theorem single_word_weight (n : ℕ) (p : α → ℝ) (a b : α) (i : Fin (n + 1)) :
    wordWeight p (singleWord a b i) = p a ^ n * p b := by
  classical
  rw [wordWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i, p (singleWord a b i j)) =
      ∏ _j ∈ Finset.univ.erase i, p a := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [singleWord, (Finset.mem_erase.mp hj).1]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  simp [singleWord, mul_comm]

/-- The all-principal and one-exception words prove the source lower bound. -/
theorem principal_success_lower (n : ℕ) (p : α → ℝ) (a : α)
    (hp : ∀ b, 0 ≤ p b) (hnorm : ∑ b, p b = 1) :
    p a ^ n ≤ symSuccess (n + 1) p := by
  classical
  let const : Fin (n + 1) → α := fun _ => a
  let mark := fun x : Fin (n + 1) × {b : α // b ≠ a} => singleWord a x.2.val x.1
  have hinj : Function.Injective mark := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := by
      by_contra hne
      exact x.prop (by simpa [mark, singleWord, hne] using congrFun h i)
    subst j
    exact Prod.ext rfl (Subtype.ext (by simpa [mark, singleWord] using congrFun h i))
  have hnot : const ∉ Finset.univ.image mark := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact x.2.prop (by simpa [const, mark, singleWord] using congrFun hx x.1)
  let contribution := fun w : Fin (n + 1) → α => symProjector (n + 1) w w * wordWeight p w
  have hnonneg (w : Fin (n + 1) → α) : 0 ≤ contribution w :=
    mul_nonneg (sym_diagonal_nonneg _ _) (Finset.prod_nonneg fun j _ => hp (w j))
  have hconst : contribution const = p a ^ (n + 1) := by
    simp [contribution, const, all_principal_diagonal, wordWeight]
  have hmass (i : Fin (n + 1)) (b : {x : α // x ≠ a}) :
      contribution (mark (i, b))
        = ((n : ℝ) + 1)⁻¹ * (p a ^ n * p b.val) := by
    change symProjector (n + 1) (singleWord a b.val i) (singleWord a b.val i) *
      wordWeight p (singleWord a b.val i) = _
    rw [single_word_diagonal n a b.val b.prop, single_word_weight]
  have hrest : (∑ b : {b : α // b ≠ a}, p b.val) = 1 - p a := by
    let : Fintype {b : α // b = a} := Subtype.fintype (fun b : α => b = a)
    have hsplit :
        (∑ b : {b : α // b = a}, p b.val) + (∑ b : {b : α // b ≠ a}, p b.val) =
          ∑ b, p b := Fintype.sum_subtype_add_sum_subtype (fun b : α => b = a) p
    have heq : (∑ b : {b : α // b = a}, p b.val) = p a := by
      simp only [show ∀ b : {b : α // b = a}, p b.val = p a from fun b => congrArg p b.prop,
        Finset.sum_const, Finset.card_univ, Fintype.card_subtype_eq, one_nsmul]
    calc
      _ = (∑ b, p b) - (∑ b : {b : α // b = a}, p b.val) :=
        eq_sub_of_add_eq' hsplit
      _ = _ := by rw [heq, hnorm]
  have hex : (∑ x, contribution (mark x)) = p a ^ n * (1 - p a) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hmass]
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrest, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    calc
      _ = (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)) * (p a ^ n * (1 - p a)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
  have hselected : (∑ w ∈ insert const (Finset.univ.image mark), contribution w)
      = p a ^ n := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => hinj h), hconst, hex, pow_succ]
    ring
  rw [sym_success_trace, ← hselected]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hnonneg w)

/-- The fixed Theorem 2 bound in the eigenbasis for every finite spectrum. -/
def PrincipalAcceptLaw : Prop :=
  ∀ (d n : ℕ) (p : Fin d → ℝ) (a : Fin d),
    (∀ b, 0 ≤ p b) → (∑ b, p b = 1) → p a ^ n ≤ symSuccess (n + 1) p

/-- The standard symmetric effect has at least the stated principal acceptance probability. -/
theorem principal_acceptance_law : PrincipalAcceptLaw :=
  fun _ n p a hp hnorm => principal_success_lower n p a hp hnorm

end Qatlib.Papers.PrincipalShad24.SymAccept
end
