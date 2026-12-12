module

public import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Third projector moment of the real equatorial ensemble

Entrywise form of Eq. (18), including its dimension factor and the exact
physical coefficient average.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction

set_option autoImplicit false

namespace QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment

variable {I : Type} [Fintype I] [LinearOrder I]

private theorem global_word_product (word : Fin 6 → I → Bool) (s : PhaseCoefficients I → Bool)
    (b : Bool) :
    (∏ i, phaseSign (liftPhase s b) (word i)) = ∏ i, phaseSign (liftPhase s true) (word i) := by
  simp only [phase_global_sign s b, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  cases b <;> norm_num [boolSign]

/-- The uniform sign moment is unchanged when the auxiliary common bit is removed. -/
theorem physical_tuple_mean (word : Fin 6 → I → Bool) :
    uniformMean (fun s : PhaseCoefficients I → Bool => ∏ i, phaseSign (liftPhase s true) (word i)) =
      if oddWords word = ∅ then 1 else 0 := by
  have h := tuple_phase_mean word (by decide)
  have hsum :
      (∑ t : PhaseTerm I → Bool, ∏ i, phaseSign t (word i)) =
        2 * ∑ s : PhaseCoefficients I → Bool, ∏ i, phaseSign (liftPhase s true) (word i) := by
    calc
      _ = ∑ p : Bool × (PhaseCoefficients I → Bool), ∏ i, phaseSign (liftPhase p.2 p.1) (word i) :=
        ((liftPhaseEquiv I).symm.sum_comp fun t => ∏ i, phaseSign t (word i)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [global_word_product, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_ofNat]
  rw [uniformMean, hsum, lifted_card, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [uniformMean, ← h]
  have hpos : 0 < (Fintype.card (PhaseCoefficients I → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := PhaseCoefficients I → Bool)
  field_simp

/-- The normalized third projector moment of the physical real ensemble, at any ket and bra. -/
theorem real_tensor_entry (x y : Fin 3 → I → Bool) :
    uniformMean (fun s : PhaseCoefficients I → Bool =>
      (∏ i, realPhaseVector (liftPhase s true) (x i)) *
        ∏ i, realPhaseVector (liftPhase s true) (y i)) =
      if oddWords (Fin.append x y) = ∅ then ((Fintype.card (I → Bool) : ℝ) ^ 3)⁻¹ else 0 := by
  have hgroup (s : PhaseCoefficients I → Bool) :
      (∏ i, realPhaseVector (liftPhase s true) (x i)) *
        (∏ i, realPhaseVector (liftPhase s true) (y i)) =
      ∏ i, realPhaseVector (liftPhase s true) (Fin.append x y i) := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have hroot : Real.sqrt (Fintype.card (I → Bool) : ℝ) ^ 2 = (Fintype.card (I → Bool) : ℝ) := by
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have scale (s : PhaseCoefficients I → Bool) :
      (∏ i, realPhaseVector (liftPhase s true) (Fin.append x y i)) =
        ((Fintype.card (I → Bool) : ℝ) ^ 3)⁻¹ *
          ∏ i, phaseSign (liftPhase s true) (Fin.append x y i) := by
    simp only [realPhaseVector, Pi.smul_apply, smul_eq_mul, sign_bits, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hscale : Real.sqrt (Fintype.card (I → Bool) : ℝ) ^ (3 + 3) =
        (Fintype.card (I → Bool) : ℝ) ^ 3 := by
      calc
        _ = Real.sqrt (Fintype.card (I → Bool) : ℝ) ^ (2 * 3) := rfl
        _ = _ := by rw [pow_mul, hroot]
    rw [inv_pow, hscale]
  simp only [hgroup, scale]
  rw [uniformMean, ← Finset.mul_sum, mul_div_assoc, ← uniformMean, physical_tuple_mean]
  split <;> simp_all

end QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment
