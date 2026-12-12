module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexRealMatrix
public import QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Independent fourth roots and their coupling to real signs -/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix

namespace QatlibClassicalShadows.Papers.EquatStabSh25.IndependentRoots

private theorem I_square : Complex.I ^ (2 : ℤ) = -1 := by
  rw [zpow_ofNat, pow_two, Complex.I_mul_I]

private theorem I_fourth : Complex.I ^ (4 : ℤ) = 1 := by
  change Complex.I ^ ((2 : ℤ) * 2) = 1
  rw [_root_.zpow_mul, I_square]
  norm_num

private theorem I_frequency (e : ℤ) : Complex.I ^ e = 1 ↔ (4 : ℤ) ∣ e := by
  have hd : e = 4 * (e / 4) + e % 4 := by omega
  have hI : Complex.I ^ e = Complex.I ^ (e % 4) := by
    conv_lhs => rw [hd]
    rw [zpow_add₀ Complex.I_ne_zero, _root_.zpow_mul, I_fourth, _root_.one_zpow, one_mul]
  rw [hI]
  have hm : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · simp [h, Int.dvd_iff_emod_eq_zero]
  · rw [h, zpow_one]
    have hne : Complex.I ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      norm_num at hr
    simp [hne, Int.dvd_iff_emod_eq_zero, h]
  · norm_num [h, Int.dvd_iff_emod_eq_zero]
  · have hcubic : Complex.I ^ (3 : ℤ) = -Complex.I := by
      change Complex.I ^ ((2 : ℤ) + 1) = _
      rw [zpow_add₀ Complex.I_ne_zero, I_square, zpow_one, neg_one_mul]
    have hne : -Complex.I ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      norm_num at hr
    simp [h, hcubic, hne, Int.dvd_iff_emod_eq_zero]

/-- The four equally likely values of a single independent equatorial root. -/
def root (k : Fin 4) : ℂ := Complex.I ^ (k.val : ℤ)

/-- A signed frequency survives uniform averaging of a fourth root exactly modulo four. -/
theorem uniform_root_zpow (e : ℤ) :
    (∑ k, root k ^ e) / 4 = if (4 : ℤ) ∣ e then 1 else 0 := by
  have ht (k : Fin 4) : root k ^ e = (Complex.I ^ e) ^ k.val := by
    rw [root, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
  simp only [ht]
  let x := Complex.I ^ e
  have hx4 : x ^ (4 : ℕ) = 1 := by
    change (Complex.I ^ e) ^ (4 : ℤ) = 1
    rw [← _root_.zpow_mul, mul_comm, _root_.zpow_mul, I_fourth, _root_.one_zpow]
  change (∑ k : Fin 4, x ^ k.val) / 4 = _
  by_cases hd : (4 : ℤ) ∣ e
  · have hx : x = 1 := (I_frequency e).mpr hd
    norm_num [hx, hd]
  · have hx : x ≠ 1 := fun h => hd ((I_frequency e).mp h)
    have hsum : x ^ 0 + x ^ 1 + x ^ 2 + x ^ 3 = 0 := by
      have hp : (x - 1) * (x ^ 0 + x ^ 1 + x ^ 2 + x ^ 3) = 0 := by
        calc
          _ = x ^ 4 - 1 := by ring
          _ = _ := by rw [hx4, sub_self]
      exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hx)
    have hsum' : (∑ k : Fin 4, x ^ k.val) = 0 := by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero, add_zero]
      convert hsum using 1
      ring
    simp [hsum', hd]

open Qatlib.Foundations.BooleanFourier.CubeExpansion

/-- The four complex roots are the four pairs of real signs after a common rotation. -/
def rootIndex : Bool × Bool ≃ Fin 4 where
  toFun b := match b with
    | (true, true) => 0
    | (false, true) => 1
    | (false, false) => 2
    | (true, false) => 3
  invFun k := if k = 0 then (true, true) else if k = 1 then (false, true)
    else if k = 2 then (false, false) else (true, false)
  left_inv := by decide
  right_inv := by decide

private theorem one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num at h'

private theorem I_cube : Complex.I ^ (3 : ℤ) = -Complex.I := by
  change Complex.I ^ ((2 : ℤ) + 1) = _
  rw [zpow_add₀ Complex.I_ne_zero, I_square, zpow_one, neg_one_mul]

/-- Independent signs are mapped bijectively to a uniform unit phase with the displayed amplitudes. -/
theorem root_index_value (b : Bool × Bool) :
    root (rootIndex b) = ((boolSign b.1 : ℂ) + Complex.I * (boolSign b.2 : ℂ)) / (1 + Complex.I) := by
  apply (eq_div_iff one_add_I_ne_zero).mpr
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [rootIndex, root, boolSign, I_square, I_cube, mul_add, Complex.I_mul_I] <;> ring

/-- A sign assignment on two copies of the computational coordinates is equivalent
to an independent fourth-root index assignment on one copy. -/
def rootsOnSigns (J : Type) : (Bool × J → Bool) ≃ (J → Fin 4) where
  toFun x j := rootIndex (x (false,j), x (true,j))
  invFun r b := if b.1 then (rootIndex.symm (r b.2)).2 else (rootIndex.symm (r b.2)).1
  left_inv x := by
    funext p
    rcases p with ⟨t,j⟩
    cases t <;> simp
  right_inv r := by
    funext j
    simp

open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexRealMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract

section
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Under the uniform sign-to-root equivalence, the physical complex quadratic is the real block quadratic. -/
theorem root_block_quadratic (A : Matrix J J ℂ) (x : SignCube (Bool × J)) :
    (complexQuad A (fun j => root (rootsOnSigns J x j))).re =
      quad (realBlock A) x := by
  let v : Bool × J → ℝ := fun i => boolSign (x i)
  let c : ℂ := 1 / (1 + Complex.I)
  have hvec : (fun j => root (rootsOnSigns J x j)) = c • complexVector v := by
    funext j
    change root (rootIndex (x (false,j), x (true,j))) = c * complexVector v j
    rw [root_index_value]
    have hv :
        (boolSign (x (false, j)) : ℂ) + Complex.I * (boolSign (x (true, j)) : ℂ) =
          complexVector v j := by
      apply Complex.ext <;> simp [v, complexVector, Complex.mul_re, Complex.mul_im]
    rw [hv]
    change complexVector v j / (1 + Complex.I) = (1 / (1 + Complex.I)) * complexVector v j
    rw [div_eq_mul_inv, one_div, mul_comm]
  have hscale : star c * c = ((1 / 2 : ℝ) : ℂ) := by
    simp only [c, Complex.star_def, map_div₀, map_one, map_add, Complex.conj_I,
      div_mul_div_comm, one_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    congr 1
    calc
      _ = 1 - Complex.I * Complex.I := by ring
      _ = 2 := by rw [Complex.I_mul_I]; norm_num
  rw [hvec, quad_eq_dot]
  change (complexQuad A (c • complexVector v)).re = v ⬝ᵥ (realBlock A *ᵥ v)
  rw [block_quadratic]
  simp only [complexQuad, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, mul_comm c (star c), hscale, Complex.re_ofReal_mul]
  ring

end

open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport

variable {I : Type} [Fintype I] [LinearOrder I]

private theorem root_ne_zero (k : Fin 4) : root k ≠ 0 :=
  zpow_ne_zero _ Complex.I_ne_zero

private theorem root_conj (k : Fin 4) : (starRingEnd ℂ) (root k) = (root k)⁻¹ := by
  have hI : (starRingEnd ℂ) Complex.I = Complex.I⁻¹ := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [mul_inv_cancel₀ Complex.I_ne_zero, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  rw [root, map_zpow₀, hI, _root_.inv_zpow]

private theorem root_triple (ket bra : Fin 3 → I → Bool) (r : (I → Bool) → Fin 4) :
    (∏ k, root (r (ket k))) * (∏ k, (starRingEnd ℂ) (root (r (bra k)))) =
      ∏ w, root (r w) ^ ((wordCount ket w : ℤ) - wordCount bra w) := by
  rw [← Finset.prod_fiberwise' univ ket (fun w => root (r w)),
    ← Finset.prod_fiberwise' univ bra (fun w => (starRingEnd ℂ) (root (r w)))]
  simp only [prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [root_conj, ← _root_.zpow_natCast, ← _root_.zpow_natCast, _root_.inv_zpow, ← _root_.zpow_neg,
    ← _root_.zpow_add₀ (root_ne_zero (r w))]
  rfl

omit [LinearOrder I] in
private theorem counts_at_most_three (t : Fin 3 → I → Bool) (w : I → Bool) :
    wordCount t w ≤ 3 := by
  unfold wordCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

omit [LinearOrder I] in
private theorem frequencies_zero (ket bra : Fin 3 → I → Bool) :
    (∀ w, (4 : ℤ) ∣ (wordCount ket w : ℤ) - wordCount bra w) ↔
      wordCount ket = wordCount bra := by
  constructor
  · intro h
    funext w
    have hk := counts_at_most_three ket w
    have hb := counts_at_most_three bra w
    have hdiv := h w
    omega
  · intro he w
    rw [he, sub_self]
    exact dvd_zero _

/-- Uniform independent fourth roots have the same unnormalized third projector
moment support as the complex equatorial ensemble. -/
theorem independent_triple_entry (ket bra : Fin 3 → I → Bool) :
    (∑ r : (I → Bool) → Fin 4,
      (∏ k, root (r (ket k))) * (∏ k, (starRingEnd ℂ) (root (r (bra k))))) /
      (Fintype.card ((I → Bool) → Fin 4) : ℂ) =
        if wordCount ket = wordCount bra then 1 else 0 := by
  simp only [root_triple]
  have hprod : (∑ r : (I → Bool) → Fin 4,
      ∏ w, root (r w) ^ ((wordCount ket w : ℤ) - wordCount bra w)) =
      ∏ w, ∑ k : Fin 4, root k ^ ((wordCount ket w : ℤ) - wordCount bra w) :=
    (Fintype.prod_sum (fun w (k : Fin 4) => root k ^ ((wordCount ket w : ℤ) - wordCount bra w))).symm
  rw [hprod]
  have card : (Fintype.card ((I → Bool) → Fin 4) : ℂ) = (4 : ℂ) ^ Fintype.card (I → Bool) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  rw [card]
  let e (w : I → Bool) : ℤ := (wordCount ket w : ℤ) - wordCount bra w
  change (∏ w, ∑ k, root k ^ e w) / (4 : ℂ) ^ Fintype.card (I → Bool) = _
  by_cases hm : wordCount ket = wordCount bra
  · have all (w : I → Bool) : (∑ k, root k ^ e w) = (4 : ℂ) := by
      have hroot := uniform_root_zpow (e w)
      rw [ite_eq_left ((frequencies_zero ket bra).mpr hm w)] at hroot
      simpa using (div_eq_iff (show (4 : ℂ) ≠ 0 by norm_num)).mp hroot
    simp only [all, Finset.prod_const, Finset.card_univ, ite_eq_left hm]
    exact div_self (pow_ne_zero _ (show (4 : ℂ) ≠ 0 by norm_num))
  · have hn : ∃ w, ¬ (4 : ℤ) ∣ e w := by
      by_contra! h
      exact hm ((frequencies_zero ket bra).mp h)
    obtain ⟨w, hw⟩ := hn
    have hroot := uniform_root_zpow (e w)
    rw [ite_eq_right hw] at hroot
    have hzero : (∑ k, root k ^ e w) = 0 := by
      simpa using (div_eq_iff (show (4 : ℂ) ≠ 0 by norm_num)).mp hroot
    rw [Finset.prod_eq_zero (mem_univ w) hzero, zero_div, ite_eq_right hm]

end QatlibClassicalShadows.Papers.EquatStabSh25.IndependentRoots
