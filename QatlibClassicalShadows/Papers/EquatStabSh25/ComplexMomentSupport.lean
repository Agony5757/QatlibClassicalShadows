module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
public import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw

/-! # Support of complex equatorial third moments

For two triples, the real parity condition and the modulo-four diagonal
tests force their computational words to have matching multiplicities.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option autoImplicit false

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem heavy_word_unique (c : (I → Bool) → ℕ) (h : ∑ w, c w = 3)
    {a b : I → Bool} (ha : 2 ≤ c a) (hb : 2 ≤ c b) : a = b := by
  by_contra hab
  have hsum : ∑ v ∈ ({a, b} : Finset (I → Bool)), c v ≤ ∑ v, c v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hab, h] at hsum
  omega

/-- For two triples of bit words, even total multiplicities and the modulo-four
diagonal phase tests force the ket and bra multiplicities to match. -/
private theorem signed_support_eq (ket bra : (I → Bool) → ℕ)
    (hket : ∑ w, ket w = 3) (hbra : ∑ w, bra w = 3)
    (hpar : ∀ w, Even (ket w + bra w))
    (hdiag : ∀ i, (4 : ℤ) ∣ ∑ w : I → Bool, if w i then (ket w : ℤ) - bra w else 0) :
    ket = bra := by
  let diff (w : I → Bool) : ℤ := ket w - (bra w : ℤ)
  have diff_sum : ∑ w, diff w = 0 := by simp [diff, Finset.sum_sub_distrib, ← Nat.cast_sum, hket, hbra]
  have possibilities (w : I → Bool) : diff w = 0 ∨ diff w = 2 ∨ diff w = -2 := by
    have hk : ket w ≤ 3 := hket ▸ Finset.single_le_sum (f := ket) (fun _ _ => Nat.zero_le _) (mem_univ w)
    have hb : bra w ≤ 3 := hbra ▸ Finset.single_le_sum (f := bra) (fun _ _ => Nat.zero_le _) (mem_univ w)
    obtain ⟨k, hkpar⟩ := hpar w
    dsimp [diff]
    omega
  have opposite (a : I → Bool) (ha : diff a = 2) : ∃ b, diff b = -2 := by
    by_contra! hb
    have hnonneg (w : I → Bool) : 0 ≤ diff w := by
      have hbw := hb w
      rcases possibilities w with h | h | h <;> omega
    have h := Finset.single_le_sum (f := diff) (fun w _ => hnonneg w) (mem_univ a)
    rw [diff_sum, ha] at h
    omega
  have no_pair (a b : I → Bool) (ha : diff a = 2) (hb : diff b = -2) : False := by
    have hab : a ≠ b := by rintro rfl; omega
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    have only (w : I → Bool) (hwa : w ≠ a) (hwb : w ≠ b) : diff w = 0 := by
      rcases possibilities w with hw | hw | hw
      · exact hw
      · exact (hwa (heavy_word_unique ket hket (by dsimp [diff] at hw; omega)
          (by dsimp [diff] at ha; omega))).elim
      · exact (hwb (heavy_word_unique bra hbra (by dsimp [diff] at hw; omega)
          (by dsimp [diff] at hb; omega))).elim
    have support (w : I → Bool) :
        diff w = (if w = a then 2 else 0) + (if w = b then -2 else 0) := by
      rcases eq_or_ne w a with rfl | hwa
      · simp [ha, hab]
      rcases eq_or_ne w b with rfl | hwb
      · simp [hb, hwa]
      · simp [hwa, hwb, only w hwa hwb]
    have phase_sum :
        (∑ w : I → Bool, if w i then diff w else 0) =
          (if a i then 2 else 0) + (if b i then -2 else 0) := by
      simp only [support, ite_add_zero, sum_add_distrib]
      have flip (x : I → Bool) (t : ℤ) (w : I → Bool) :
          (if w i then if w = x then t else 0 else 0) =
            if w = x then (if x i then t else 0) else 0 := by
        by_cases hw : w = x
        · subst w
          simp
        · simp [hw]
      simp only [flip, sum_ite_eq', mem_univ, ite_true]
    have htest : (4 : ℤ) ∣ ∑ w : I → Bool, if w i then diff w else 0 := hdiag i
    rw [phase_sum] at htest
    cases hia : a i <;> cases hib : b i <;> simp_all
  have all_zero (a : I → Bool) : diff a = 0 := by
    rcases possibilities a with h | h | h
    · exact h
    · obtain ⟨b, hb⟩ := opposite a h
      exact (no_pair a b h hb).elim
    · have ⟨b, hb⟩ : ∃ b, diff b = 2 := by
        by_contra! hb
        have hnonpos (w : I → Bool) : diff w ≤ 0 := by
          have hbw := hb w
          rcases possibilities w with hw | hw | hw <;> omega
        have hle := Finset.single_le_sum (f := fun w => -diff w) (fun w _ => by have := hnonpos w; omega)
          (mem_univ a)
        rw [Finset.sum_neg_distrib, diff_sum, h] at hle
        omega
      exact (no_pair b a hb h).elim
  funext w
  have h := all_zero w
  dsimp [diff] at h
  omega

end QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport

open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The multiplicity of a computational word in a string of configuration labels. -/
def wordCount {n : ℕ} (word : Fin n → I → Bool) (z : I → Bool) : ℕ :=
  (univ.filter fun i => word i = z).card

/-- The signed diagonal exponent at a coordinate for two triples. -/
def diagDiff (ket bra : Fin 3 → I → Bool) (i : I) : ℤ :=
  ∑ w : I → Bool, if w i then (wordCount ket w : ℤ) - wordCount bra w else 0

private theorem sum_wordCount {n : ℕ} (t : Fin n → I → Bool) : (∑ w, wordCount t w) = n := by
  unfold wordCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

omit [LinearOrder I] in
private theorem wordCount_append (ket bra : Fin 3 → I → Bool) (w : I → Bool) :
    wordCount (Fin.append ket bra) w = wordCount ket w + wordCount bra w := by
  simp only [wordCount, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem oddWords_empty_iff (ket bra : Fin 3 → I → Bool) :
    oddWords (Fin.append ket bra) = ∅ ↔ ∀ w, Even (wordCount ket w + wordCount bra w) := by
  simp only [Finset.eq_empty_iff_forall_notMem, oddWords, mem_filter, mem_univ, true_and, not_not]
  change (∀ w, Even (wordCount (Fin.append ket bra) w)) ↔ _
  simp only [wordCount_append]

/-- The parity and fourth-root diagonal tests have precisely the equal-multiset support. -/
theorem complex_support_iff (ket bra : Fin 3 → I → Bool) :
    (oddWords (Fin.append ket bra) = ∅ ∧ ∀ i, (4 : ℤ) ∣ diagDiff ket bra i) ↔
      wordCount ket = wordCount bra := by
  rw [oddWords_empty_iff]
  constructor
  · rintro ⟨hp, hd⟩
    exact signed_support_eq _ _ (sum_wordCount ket) (sum_wordCount bra) hp hd
  · intro h
    constructor
    · intro w
      rw [h]
      exact ⟨wordCount bra w, rfl⟩
    · simp [diagDiff, h]

/-- Even word multiplicities leave only even signed diagonal frequencies. -/
theorem diag_diff_even (ket bra : Fin 3 → I → Bool)
    (h : oddWords (Fin.append ket bra) = ∅) (i : I) : Even (diagDiff ket bra i) := by
  have hp := (oddWords_empty_iff ket bra).mp h
  let f (w : I → Bool) : ℤ := if w i then (wordCount ket w : ℤ) - wordCount bra w else 0
  change Even (∑ w, f w)
  refine ⟨∑ w, f w / 2, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨k, hk⟩ := hp w
  by_cases hw : w i = true
  · simp only [f, hw, ite_true]
    omega
  · simp [f, hw]

end QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
