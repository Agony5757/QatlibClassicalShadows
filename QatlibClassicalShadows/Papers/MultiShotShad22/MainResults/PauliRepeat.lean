/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.SharedSettingRecords
import Mathlib.Tactic

/-!
# Repeated measurements in a fixed local Pauli basis

[ZhouLiuMulti23], Proposition 1 and Theorem 2, arXiv:2212.11068v2, use independent
uniform Pauli axes at each site and fresh preparations at a shared setting. The
conditional sign law here is the physical tensor Pauli Born law normalized at
the selected axes. It applies to arbitrary density operators, including
entangled inputs.
-/

@[expose] public section

namespace Qatlib.Papers.MultiShotShad22.MainResults

open Qatlib Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The setting is uniform over all strings of local Pauli axes. -/
noncomputable def pauliAxisLaw (n : ℕ) : FinDist (Fin n → Fin 3) where
  prob _ := 1 / (3 : ℝ) ^ n
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_one_div_cancel (by positivity)

/-- The physical sign record conditional on one string of local Pauli axes. -/
noncomputable def pauliSignLaw (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (a : Fin n → Fin 3) : FinDist (Reg n) where
  prob b := (3 : ℝ) ^ n * (tensorPauliLaw n ρ hρ).prob (fun i => (a i, b i))
  nonneg b := mul_nonneg (by positivity) ((tensorPauliLaw n ρ hρ).nonneg _)
  sum_one := by
    rw [← Finset.mul_sum, tensorPauliLaw_axis_mass]
    exact mul_one_div_cancel (by positivity)

/-- The weight of a selected axis in the conditional single-site Pauli score. -/
private def localAxisScale : Option (Fin 3) → Fin 3 → ℝ
  | none, _ => 1
  | some selected, a => if a = selected then 3 else 0

/-- The product of the axis weights contributing to a Pauli word. -/
private def axisScale {n : ℕ} (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3) : ℝ :=
  ∏ i, localAxisScale (w i) (a i)

/-- A single-setting shot is scored by the original tensor Pauli snapshot pairing. -/
def pauliShotValue {n : ℕ} (w : Fin n → Option (Fin 3))
    (a : Fin n → Fin 3) (b : Reg n) : ℝ :=
  tensorPauliValue w (fun i => (a i, b i))

/-- At fixed axes the estimator square is independent of all outcome signs. -/
private theorem pauliShotValue_sq {n : ℕ} (w : Fin n → Option (Fin 3))
    (a : Fin n → Fin 3) (b : Reg n) :
    pauliShotValue w a b ^ 2 = axisScale w a ^ 2 := by
  simp only [pauliShotValue, tensorPauliValue, axisScale, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : w i with
  | none => simp [tensorPauliLocalValue, localAxisScale]
  | some selected =>
    by_cases ha : a i = selected <;> cases hb : b i <;>
      norm_num [hi, ha, hb, tensorPauliLocalValue, localAxisScale]

/-- Summing the local score against the projectors gives the axis weight times the word factor. -/
private theorem localScoreEffect (w : Option (Fin 3)) (a : Fin 3) :
    (∑ b : Bool, (tensorPauliLocalValue w (a, b) : ℂ) • PauliProjector a b) =
      (localAxisScale w a : ℂ) • tensorPauliWordFactor w := by
  cases w with
  | none =>
    simpa [tensorPauliLocalValue, localAxisScale, tensorPauliWordFactor] using pauliProjector_sum a
  | some selected =>
    by_cases ha : a = selected
    · subst selected
      rw [sum_bool]
      simp only [tensorPauliLocalValue, localAxisScale, Bool.false_eq_true,
        ite_false, ite_true, mul_one, mul_neg, Complex.ofReal_neg, Complex.ofReal_ofNat,
        tensorPauliWordFactor, neg_smul, PauliProjector]
      module
    · simp [tensorPauliLocalValue, localAxisScale, ha]

/-- The conditional Born mean is the Pauli expectation multiplied by the selected axis weight. -/
private theorem pauliConditionalMean (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3) :
    (pauliSignLaw n ρ hρ a).expect (pauliShotValue w a) =
      axisScale w a * (Matrix.trace (tensorPauliWord n w * ρ)).re := by
  have hEffect (b : Reg n) :
      (3 : ℂ) ^ n • ((tensorPauliKraus n (fun i => (a i, b i)))ᴴ *
        tensorPauliKraus n (fun i => (a i, b i))) =
        tensorPauliProduct n (fun i => PauliProjector (a i) (b i)) := by
    rw [tensorPauliKraus_effect, tensorPauliProduct_smul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
    rw [← mul_pow]
    norm_num
  have hmass (b : Reg n) :
      ((pauliSignLaw n ρ hρ a).prob b : ℂ) =
        Matrix.trace ((tensorPauliProduct n fun i => PauliProjector (a i) (b i)) * ρ) := by
    change ((3 ^ n * (tensorPauliLaw n ρ hρ).prob (fun i => (a i, b i)) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, tensorPauliLaw_complex_mass,
      ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hEffect]
  have hscore (b : Reg n) :
      (pauliShotValue w a b : ℂ) • tensorPauliProduct n (fun i => PauliProjector (a i) (b i)) =
        tensorPauliProduct n (fun i =>
          (tensorPauliLocalValue (w i) (a i, b i) : ℂ) • PauliProjector (a i) (b i)) := by
    rw [tensorPauliProduct_smul]
    simp only [pauliShotValue, tensorPauliValue, Complex.ofReal_prod]
  have hsum :
      (∑ b : Reg n, (pauliShotValue w a b : ℂ) •
        tensorPauliProduct n (fun i => PauliProjector (a i) (b i))) =
          (axisScale w a : ℂ) • tensorPauliWord n w := by
    simp_rw [hscore]
    rw [tensorPauliProduct_sum (n := n) (fun (i : Fin n) (b : Bool) =>
      (tensorPauliLocalValue (w i) (a i, b) : ℂ) • PauliProjector (a i) b)]
    simp only [localScoreEffect, tensorPauliProduct_smul, tensorPauliWord, axisScale,
      Complex.ofReal_prod]
  have h := congrArg (fun A : Operator (2 ^ n) => (Matrix.trace (A * ρ)).re) hsum
  simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← hmass, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  simpa only [FinDist.expect, mul_comm] using h

/-- The uniform axis mass factors into the independent single-site masses. -/
private theorem axisMass_prod (n : ℕ) :
    1 / (3 : ℝ) ^ n = ∏ _ : Fin n, (1 / 3 : ℝ) := by
  simp

/-- The product of the one-site first axis averages is one. -/
private theorem axisScale_mean {n : ℕ} (w : Fin n → Option (Fin 3)) :
    (pauliAxisLaw n).expect (axisScale w) = 1 := by
  have h (x : Option (Fin 3)) :
      ∑ a : Fin 3, (1 / 3 : ℝ) * localAxisScale x a = 1 := by
    cases x with
    | none => norm_num [localAxisScale]
    | some selected => simp [localAxisScale, mul_ite]
  unfold FinDist.expect axisScale
  simp only [pauliAxisLaw, axisMass_prod]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : Fin 3) =>
    (1 / 3 : ℝ) * localAxisScale (w i) a)]
  simp only [h, Finset.prod_const_one]

/-- The product of the one-site squared axis averages is three to the Pauli weight. -/
private theorem axisScale_second {n : ℕ} (w : Fin n → Option (Fin 3)) :
    (pauliAxisLaw n).expect (fun a => axisScale w a ^ 2) =
      (3 : ℝ) ^ tensorPauliWeight w := by
  have h (x : Option (Fin 3)) :
      ∑ a : Fin 3, (1 / 3 : ℝ) * localAxisScale x a ^ 2 =
        (3 : ℝ) ^ (if x.isSome then 1 else 0) := by
    cases x with
    | none => norm_num [localAxisScale]
    | some selected =>
      simp only [localAxisScale, Option.isSome_some, ite_true, pow_one, apply_ite (fun y : ℝ => y ^ 2),
        zero_pow (by decide : 2 ≠ 0), mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      norm_num
  unfold FinDist.expect axisScale
  simp only [pauliAxisLaw, axisMass_prod, ← Finset.prod_pow]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : Fin 3) =>
    (1 / 3 : ℝ) * localAxisScale (w i) a ^ 2)]
  simp only [h, Finset.prod_pow_eq_pow_sum, tensorPauliWeight]

/-- For independent uniform local Pauli settings, every repeated shot uses the actual conditional
Born sign law. Its average has Theorem 2's exact variance for all positive group and shot counts. -/
theorem pauli_repeat_variance (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) :
    let moment := (Matrix.trace (tensorPauliWord n w * ρ)).re
    (independentSampleLaw (fun _ : Fin M => settingShots (pauliAxisLaw n)
      (pauliSignLaw n ρ hρ) K)).variance (FinDist.avg (groupAverage (pauliShotValue w))) =
      ((3 : ℝ) ^ tensorPauliWeight w / K +
        (1 - 1 / (K : ℝ)) * ((3 : ℝ) ^ tensorPauliWeight w * moment ^ 2) -
        moment ^ 2) / M := by
  intro moment
  rw [multi_shot_variance _ _ _ hM hK, shared_setting_product]
  have hsecond (a : Fin n → Fin 3) :
      (pauliSignLaw n ρ hρ a).expect (fun b => pauliShotValue w a b ^ 2) =
        axisScale w a ^ 2 := by
    simp_rw [pauliShotValue_sq]
    rw [FinDist.expect, ← Finset.sum_mul, (pauliSignLaw n ρ hρ a).sum_one, one_mul]
  have expect_mul_const (f : (Fin n → Fin 3) → ℝ) (c : ℝ) :
      (pauliAxisLaw n).expect (fun a => f a * c) =
        (pauliAxisLaw n).expect f * c := by
    simp only [FinDist.expect, Finset.sum_mul, mul_assoc]
  have hmean :
      (pauliAxisLaw n).expect
        (fun a => (pauliSignLaw n ρ hρ a).expect (pauliShotValue w a)) = moment := by
    simp_rw [pauliConditionalMean]
    rw [expect_mul_const, axisScale_mean, one_mul]
  have hpair :
      (pauliAxisLaw n).expect (fun a =>
        (pauliSignLaw n ρ hρ a).expect (pauliShotValue w a) *
          (pauliSignLaw n ρ hρ a).expect (pauliShotValue w a)) =
          (3 : ℝ) ^ tensorPauliWeight w * moment ^ 2 := by
    simp_rw [pauliConditionalMean, ← pow_two, mul_pow]
    rw [expect_mul_const, axisScale_second]
  simp_rw [hsecond]
  rw [axisScale_second, hmean, hpair]

end Qatlib.Papers.MultiShotShad22.MainResults
