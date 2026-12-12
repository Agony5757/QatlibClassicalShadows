module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
public import QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Third projector moment of the complex equatorial ensemble

Each diagonal residue has a low bit and a high bit. The high bits and the
quadratic coefficients give the real signs, and the low bits impose the
remaining modulo-four constraint in the normalized Eq. (19).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment

private theorem I_sq_int : Complex.I ^ (2 : ℤ) = -1 := by
  rw [zpow_ofNat, pow_two, Complex.I_mul_I]

private theorem I_four_int : Complex.I ^ (4 : ℤ) = 1 := by
  change Complex.I ^ ((2 : ℤ) * 2) = 1
  rw [zpow_mul, I_sq_int]
  norm_num

private theorem fourth_val (e : ℤ) (he : Even e) :
    Complex.I ^ e = if (4 : ℤ) ∣ e then 1 else -1 := by
  by_cases h : (4 : ℤ) ∣ e
  · obtain ⟨k, rfl⟩ := h
    rw [zpow_mul, I_four_int, one_zpow, ite_eq_left (dvd_mul_right _ _)]
  · have hmod : e = 4 * (e / 4) + 2 := by
      obtain ⟨k, hk⟩ := he
      omega
    rw [ite_eq_right h]
    conv_lhs => rw [hmod]
    rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, I_four_int, one_zpow, one_mul, I_sq_int]

/-- The low diagonal bits kill every even signed frequency that is nonzero modulo four. -/
private theorem low_bit_mean {I : Type} [Fintype I] [DecidableEq I]
    (frequency : I → ℤ) (he : ∀ i, Even (frequency i)) :
    (∑ b : I → Bool, ∏ i, if b i then Complex.I ^ frequency i else 1) /
        (Fintype.card (I → Bool) : ℂ) =
      if ∀ i, (4 : ℤ) ∣ frequency i then 1 else 0 := by
  classical
  have hsum : (∑ b : I → Bool, ∏ i, if b i then Complex.I ^ frequency i else 1) =
      ∏ i, (1 + Complex.I ^ frequency i) := by
    calc
      _ = ∏ i, ∑ b : Bool, if b then Complex.I ^ frequency i else 1 :=
        (Fintype.prod_sum (fun i (b : Bool) => if b then Complex.I ^ frequency i else 1)).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [add_comm]
  rw [hsum]
  by_cases h : ∀ i, (4 : ℤ) ∣ frequency i
  · have hf (i : I) : (1 : ℂ) + Complex.I ^ frequency i = 2 := by
      rw [fourth_val _ (he i), ite_eq_left (h i)]
      norm_num
    rw [ite_eq_left h]
    simp only [hf, Finset.prod_const, Finset.card_univ]
    rw [card_signCube, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (pow_ne_zero _ (show (2 : ℂ) ≠ 0 by norm_num))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : (1 : ℂ) + Complex.I ^ frequency i = 0 := by
      rw [fourth_val _ (he i), ite_eq_right hi]
      norm_num
    rw [Finset.prod_eq_zero (mem_univ i) hz, zero_div, ite_eq_right (fun ha => hi (ha i))]


variable {I : Type} [Fintype I] [LinearOrder I]

private theorem sum_word_bits (t : Fin 3 → I → Bool) (i : I) :
    (∑ w : I → Bool, if w i then (wordCount t w : ℤ) else 0) =
      ∑ k, if t k i then 1 else 0 := by
  rw [← Finset.sum_fiberwise' univ t (fun w => if w i then (1 : ℤ) else 0)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [sum_const, nsmul_eq_mul, wordCount]
  split <;> simp_all

/-- The signed diagonal frequency combines the two terminal word triples pointwise. -/
private theorem diag_diff_count (x y : Fin 3 → I → Bool) (i : I) :
    diagDiff x y i = (∑ k, if x k i then (1 : ℤ) else 0) - ∑ k, if y k i then 1 else 0 := by
  unfold diagDiff
  have hterm (w : I → Bool) :
      (if w i then (wordCount x w : ℤ) - wordCount y w else 0) =
        (if w i then (wordCount x w : ℤ) else 0) - (if w i then (wordCount y w : ℤ) else 0) := by
    cases w i <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib, sum_word_bits]

/-- Averaging the real sign part and the low-diagonal phase part gives exactly the
unnormalized equal-multiset indicator for a pair of complex equatorial triples. -/
private theorem mixed_phase_mean (x y : Fin 3 → I → Bool) :
    (∑ seed : (PhaseCoefficients I → Bool) × (I → Bool),
      ((∏ k, phaseSign (liftPhase seed.1 true) (Fin.append x y k) : ℝ) : ℂ) *
        ∏ i, if seed.2 i then Complex.I ^ diagDiff x y i else 1) /
          (Fintype.card ((PhaseCoefficients I → Bool) × (I → Bool)) : ℂ) =
      if wordCount x = wordCount y then 1 else 0 := by
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have hsep :
      (∑ a : PhaseCoefficients I → Bool,
        ((∏ k, phaseSign (liftPhase a true) (Fin.append x y k) : ℝ) : ℂ) *
          ∑ b : I → Bool, ∏ i, if b i then Complex.I ^ diagDiff x y i else 1) =
        (∑ a : PhaseCoefficients I → Bool,
          ((∏ k, phaseSign (liftPhase a true) (Fin.append x y k) : ℝ) : ℂ)) *
          ∑ b : I → Bool, ∏ i, if b i then Complex.I ^ diagDiff x y i else 1 :=
    (Finset.sum_mul _ _ _).symm
  rw [hsep, ← div_mul_div_comm]
  have hs :
      (∑ x_1 : PhaseCoefficients I → Bool,
        ((∏ k, phaseSign (liftPhase x_1 true) (Fin.append x y k) : ℝ) : ℂ)) /
          (Fintype.card (PhaseCoefficients I → Bool) : ℂ) =
        if oddWords (Fin.append x y) = ∅ then 1 else 0 := by
    have hh := congrArg ((↑) : ℝ → ℂ) (physical_tuple_mean (Fin.append x y))
    rw [uniformMean, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast] at hh
    split_ifs with h
    · simpa [h] using hh
    · simpa [h] using hh
  rw [hs]
  by_cases h : oddWords (Fin.append x y) = ∅
  · have hm := low_bit_mean (diagDiff x y) (diag_diff_even x y h)
    have hiff : (∀ i, (4 : ℤ) ∣ diagDiff x y i) ↔ wordCount x = wordCount y := by
      simpa [h] using complex_support_iff x y
    rw [ite_eq_left h, one_mul, hm]
    by_cases he : wordCount x = wordCount y
    · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
    · rw [ite_eq_right (fun hd => he (hiff.mp hd)), ite_eq_right he]
  · have hn : wordCount x ≠ wordCount y := fun hs => h ((complex_support_iff x y).mpr hs).1
    simp [h, hn]


/-- The unnormalized phase with an independent low bit on each diagonal residue. -/
def complexPhase (s : (PhaseCoefficients I → Bool) × (I → Bool)) (w : I → Bool) : ℂ :=
  (phaseSign (liftPhase s.1 true) w : ℂ) *
    ∏ i, Complex.I ^ (if s.2 i && w i then (1 : ℤ) else 0)

private theorem I_conj_inv : (starRingEnd ℂ) Complex.I = Complex.I⁻¹ := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_inv_cancel₀ Complex.I_ne_zero, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]

private theorem I_conj_pow (e : ℤ) : (starRingEnd ℂ) (Complex.I ^ e) = Complex.I ^ (-e) := by
  rw [map_zpow₀, I_conj_inv, inv_zpow, zpow_neg]

private theorem conj_phase (s : (PhaseCoefficients I → Bool) × (I → Bool)) (w : I → Bool) :
    (starRingEnd ℂ) (complexPhase s w) =
      (phaseSign (liftPhase s.1 true) w : ℂ) *
        ∏ i, Complex.I ^ (-(if s.2 i && w i then (1 : ℤ) else 0)) := by
  simp only [complexPhase, map_mul, map_prod, Complex.conj_ofReal, I_conj_pow]

private theorem I_prod {J : Type} (s : Finset J) (f : J → ℤ) :
    (∏ j ∈ s, Complex.I ^ f j) = Complex.I ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ Complex.I_ne_zero]

private theorem phase_factors (s : (PhaseCoefficients I → Bool) × (I → Bool)) (x y : Fin 3 → I → Bool) :
    (∏ k, complexPhase s (x k)) * (∏ k, (starRingEnd ℂ) (complexPhase s (y k))) =
      ((∏ k, phaseSign (liftPhase s.1 true) (Fin.append x y k) : ℝ) : ℂ) *
        ∏ i, if s.2 i then Complex.I ^ diagDiff x y i else 1 := by
  simp_rw [conj_phase]
  simp only [complexPhase, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]
  have high :
      (∏ k, (phaseSign (liftPhase s.1 true) (x k) : ℂ)) *
        (∏ k, (phaseSign (liftPhase s.1 true) (y k) : ℂ)) =
        ((∏ k, phaseSign (liftPhase s.1 true) (Fin.append x y k) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_add, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
    simp only [Fin.append_left, Fin.append_right]
  rw [high]
  congr 1
  have lowX :
      (∏ k, ∏ i, Complex.I ^ (if s.2 i && x k i then (1 : ℤ) else 0)) =
      ∏ i, ∏ k, Complex.I ^ (if s.2 i && x k i then (1 : ℤ) else 0) := Finset.prod_comm
  have lowY :
      (∏ k, ∏ i, Complex.I ^ (-(if s.2 i && y k i then (1 : ℤ) else 0))) =
      ∏ i, ∏ k, Complex.I ^ (-(if s.2 i && y k i then (1 : ℤ) else 0)) := Finset.prod_comm
  rw [lowX, lowY, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [I_prod]
  cases s.2 i
  · simp
  · simp only [Bool.true_and, ite_true, Finset.sum_neg_distrib]
    rw [← zpow_add₀ Complex.I_ne_zero, diag_diff_count, sub_eq_add_neg]

/-- Entrywise third projector moment of the physical complex ensemble before normalization. -/
private theorem complex_phase_entry (x y : Fin 3 → I → Bool) :
    (∑ s : (PhaseCoefficients I → Bool) × (I → Bool),
      (∏ k, complexPhase s (x k)) * (∏ k, (starRingEnd ℂ) (complexPhase s (y k)))) /
          (Fintype.card ((PhaseCoefficients I → Bool) × (I → Bool)) : ℂ) =
      if wordCount x = wordCount y then 1 else 0 := by
  simp only [phase_factors]
  exact mixed_phase_mean x y

/-- The normalized phase vector with a modulo-four diagonal and binary off-diagonal coefficients. -/
def complexPhaseVector
    (s : (PhaseCoefficients I → Bool) × (I → Bool)) (w : I → Bool) : ℂ :=
  complexPhase s w / (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)

/-- Every complex equatorial phase vector has unit squared norm. -/
theorem complex_phase_unit (s : (PhaseCoefficients I → Bool) × (I → Bool)) :
    (∑ w, ‖complexPhaseVector s w‖ ^ 2) = 1 := by
  have word_nonempty : 0 < (Fintype.card (I → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := I → Bool)
  have phase_unit (w : I → Bool) : ‖complexPhase s w‖ = 1 := by
    have hs : ‖(phaseSign (liftPhase s.1 true) w : ℂ)‖ = 1 := by
      rw [Complex.norm_real, ← sign_bits]
      cases phaseBits (liftPhase s.1 true) w <;> norm_num [boolSign]
    rw [complexPhase, norm_mul, hs, one_mul, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    cases s.2 i <;> cases w i <;> simp [Complex.norm_I]
  have square_norm (w : I → Bool) :
      ‖complexPhaseVector s w‖ ^ 2 = (Fintype.card (I → Bool) : ℝ)⁻¹ := by
    rw [complexPhaseVector, norm_div, phase_unit, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt word_nonempty.le, one_div]
  simp only [square_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ word_nonempty.ne'

/-- The complex ensemble's third projector moment at any ket and bra from Lemma 1. -/
theorem complex_tensor_entry (x y : Fin 3 → I → Bool) :
    (∑ s : (PhaseCoefficients I → Bool) × (I → Bool),
      (∏ k, complexPhaseVector s (x k)) * (∏ k, (starRingEnd ℂ) (complexPhaseVector s (y k)))) /
          (Fintype.card ((PhaseCoefficients I → Bool) × (I → Bool)) : ℂ) =
      if wordCount x = wordCount y then ((Fintype.card (I → Bool) : ℂ) ^ 3)⁻¹ else 0 := by
  have hroot := congrArg (fun t : ℝ => (t : ℂ)) (Real.sq_sqrt
    (Nat.cast_nonneg (Fintype.card (I → Bool)) : 0 ≤ (Fintype.card (I → Bool) : ℝ)))
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast] at hroot
  have hpow : (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ) ^ (3 + 3) =
      (Fintype.card (I → Bool) : ℂ) ^ 3 := by
    calc
      _ = (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ) ^ (2 * 3) := rfl
      _ = _ := by rw [pow_mul, hroot]
  have scale (s : (PhaseCoefficients I → Bool) × (I → Bool)) :
      (∏ k, complexPhaseVector s (x k)) * (∏ k, (starRingEnd ℂ) (complexPhaseVector s (y k))) =
        ((∏ k, complexPhase s (x k)) * (∏ k, (starRingEnd ℂ) (complexPhase s (y k)))) /
          (Fintype.card (I → Bool) : ℂ) ^ 3 := by
    simp only [complexPhaseVector, map_div₀, Complex.conj_ofReal, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_mul_div_comm]
    rw [← pow_add, hpow]
  simp only [scale, ← Finset.sum_div]
  have div_swap (a b c : ℂ) : a / b / c = a / c / b := by ring
  rw [div_swap, complex_phase_entry]
  split <;> simp


end QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
