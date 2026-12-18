/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HomodyneShad25.InformationalCompleteness
public import QatlibClassicalShadows.Papers.CvShadowPrec22.MultimodeAndLocalBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variance Bounds, Machine-Checked Erratum `e002`, and Multi-Mode Homodyne Shadows

Formalizes §§V–VI (pp. 7–10, Theorem V.1, Eqs. (49)–(69)) of [HomodyneShad25] (`2512.13146v1`,
Yang, Sun, and Zhou, *Practical Homodyne Shadow Estimation*), covering claims `c003` and `c004`
together with machine-checked Erratum `e002`:

1. **Machine-Checked Erratum `e002` (§V pp. 7–9, Theorem V.1 Eq. (49) & Eqs. (50)–(53), (60)–(65))**:
   - The derivation of Eq. (53) (`λ_min(C_E) ≥ 1 / (N L)`) uses `∑_{i=1}^M Tr(ρ Π_{i,k}) = 1/N`,
     which holds ONLY for unit-trace operators (`Tr ρ = 1`) and fails for traceless Hermitian
     operators (`Tr A = 0`), where `∑_i Tr(A Π_{i,k}) = 0`.
   - On the exact full real-line `n_max = 1, N = 3, M = 2` homodyne IC-POVM (`I₁ = (-∞, c)`,
     `I₂ = [c, ∞)` with `c > 0`, `∑_{i,k} Π_{i,k} = I₂` identically, zero tail deficit):
     - `erratum_e002_lambda_min_refutation`: for EVERY `c > 0` and EVERY equal bin weight `w > 0`
       (`L = 2 w`), the unit-HS traceless operator `A = (|0⟩⟨0| - |1⟩⟨1|)/√2` has Rayleigh quotient
       `⟪C_E A, A⟫_ℝ = c² e^{-2c²} / (3 π w) < 1 / (6 w) = 1 / (N L)`, refuting Eq. (53)
       unconditionally.
     - `erratum_e002_theoremV1_refutation`: at `c = 1/10`, for `X = |0⟩⟨0| - |1⟩⟨1|` (`‖X‖_∞ = 1`)
       and `ρ = I₂/2`, EVERY unbiased dual frame `D` (including `homodyneSnapshot` for any positive
       weights `w`) satisfies `var(X̂) ≥ 45 > 24 = N (n_max + 1) M² ‖X‖_∞²`, refuting unconditional
       Theorem V.1 Eq. (49).
     - `erratum_e002_symmetric_M3_refutation`: on the symmetric 3-bin full-line IC-POVM
       `(-∞, -3), [-3, 3), [3, ∞)` (`n_max = 1, N = 3, M = 3`), both Eq. (53) and Eq. (49) fail
       (`var(X̂) > 133 > 54 = N (n_max + 1) M² ‖X‖_∞²`).
2. **Repaired Theorem V.1, Valid Derivation Steps, and Asymptotic Comparison (`c003`)**:
   - `density_rayleigh_ge_inv_NL`: isolates what Eqs. (50)–(52) actually prove (`⟪C_E ρ, ρ⟫_ℝ ≥ 1/(N L)`
     for unit-trace `Tr ρ = 1`).
   - `effect_hs_sq_le_inv_N`: proves Eqs. (64)–(65) (`‖Π_{i,k}‖_HS² ≤ (n_max + 1)/N² ≤ 1/N` for
     `N ≥ n_max + 1`).
   - `repaired_theoremV1_spectral`: proves the valid spectral-floor bound (Eqs. (54)–(63))
     `var(X̂) ≤ ‖X‖_E ≤ (n_max + 1) ‖X‖_∞² B` where `B ≥ max_{i,k} (‖Π_{i,k}‖_HS² / (λ_min² w_i²))`
     for any true spectral floor `λ_min > 0` of `C_E`.
   - `conditional_theoremV1_equalWidth`: recovers Eq. (49) `N (n_max + 1) M² ‖X‖_∞²` conditionally
     under `λ_min ≥ 1/(N L)` and equal bin weights `w_i = L / M`.
   - `conditional_asymptotic_O_nmax4` and `asymptotic_nmax4_beats_nmax13over3_log`: formalizes
     the `O(n_max^4)` scaling at `N = 2 n_max + 1, M = n_max + 1` and its strict asymptotic
     improvement over `[13] CvShadowPrec22`'s `O(n_max^{13/3} log n_max)`.
3. **Multi-Mode Scenario (`c004`, §VI pp. 9–10, Eqs. (66)–(69))**:
   - Product POVM `multiModeEffect` (Eq. (66)), tensor-product snapshot `multiModeSnapshot` (Eq. (67)),
     exact unbiasedness `multiMode_snapshot_unbiased` for arbitrary (possibly entangled) multi-mode
     density operators `ρ`.
   - Exact shadow-norm factorization `multiMode_varOp_eq_product`, `multiMode_shadowNorm_eq_prod`,
     and `multiMode_variance_le_prod` (Eq. (68)): `‖X̃_multi‖_∞ = ∏_{j} ‖X_j‖_{E, j}` and
     `var_ρ(X̂) ≤ ∏_{j} ‖X_j‖_{E, j}`.
   - Support-only `V ⊆ Fin S` local estimator: `multiMode_local_marginalized_unbiased` and
     `multiMode_local_marginalized_variance_le` (exact `S`-independent bound `∏_{j ∈ V} ‖X_j‖_{E, j}`
     for ANY dual frames, even when `Tr(ρ̂_j) ≠ 1`), plus `tracePreserving_identity_shadowNorm_eq_one`
     (`Tr(ρ̂_j) = 1 ⇒ ‖I_j‖_{E, j} = 1`), and Chebyshev / median-of-means multi-mode sample complexity
     Eq. (69) (`multiMode_local_chebyshev_guarantee`, `multiMode_local_medianOfMeans_guarantee`).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Topology Matrix
open scoped BigOperators InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.CvShadowPrec22.TensorMoments
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
open QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
open QatlibClassicalShadows.Papers.CvShadowPrec22.MultimodeAndLocalBounds
open QatlibClassicalShadows.Papers.HomodyneShad25.HomodynePOVMAndShadow
open QatlibClassicalShadows.Papers.HomodyneShad25.InformationalCompleteness

namespace QatlibClassicalShadows.Papers.HomodyneShad25.VarianceAndMultimode

/-! ## Section 1: Exact `n_max = 1` Integrals and Machine-Checked Erratum `e002` (§V) -/

private theorem tendsto_mul_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ => x * Real.exp (-(x ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := by linarith
  have hexp : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hxpos, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  calc x * (Real.exp (x ^ 2))⁻¹
      ≤ x * (1 + x ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ hxpos.le
          exact inv_anti₀ (by positivity) hexp
    _ ≤ 1 / x := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hxpos]
          nlinarith

private theorem tendsto_mul_exp_neg_sq_atBot :
    Tendsto (fun x : ℝ => x * Real.exp (-(x ^ 2))) atBot (𝓝 0) := by
  have h := tendsto_mul_exp_neg_sq_atTop.comp tendsto_neg_atBot_atTop
  have hneg := h.neg
  simp only [neg_zero] at hneg
  refine hneg.congr fun x => ?_
  simp only [Function.comp_apply, neg_sq, neg_mul, neg_neg]

private theorem tendsto_neg_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ => -Real.exp (-(x ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := by linarith
  have hexp : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
  rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  calc (Real.exp (x ^ 2))⁻¹
      ≤ (1 + x ^ 2)⁻¹ := inv_anti₀ (by positivity) hexp
    _ ≤ 1 / x := by
          rw [one_div, inv_le_inv₀ (by positivity) hxpos]
          nlinarith

private theorem tendsto_neg_exp_neg_sq_atBot :
    Tendsto (fun x : ℝ => -Real.exp (-(x ^ 2))) atBot (𝓝 0) := by
  have h := tendsto_neg_exp_neg_sq_atTop.comp tendsto_neg_atBot_atTop
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, neg_sq]

private theorem hermitianMat_sum_mat {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → HermitianMat α ℂ) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.mat_add, ih]

private theorem posSemidef_finset_sum {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem hasDerivAt_mul_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-(y ^ 2)))
      ((1 - 2 * x ^ 2) * Real.exp (-(x ^ 2))) x := by
  have hd_exp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2)))
      (Real.exp (-(x ^ 2)) * (-2 * x)) x := by
    have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).neg
    have h1 : -(2 * x ^ (2 - 1)) = -2 * x := by ring
    rw [h1] at hsq
    exact hsq.exp
  have hmul : HasDerivAt (fun y : ℝ => y * Real.exp (-(y ^ 2)))
      (1 * Real.exp (-(x ^ 2)) + x * (Real.exp (-(x ^ 2)) * (-2 * x))) x :=
    (hasDerivAt_id x).mul hd_exp
  convert hmul using 1
  ring

private theorem hasDerivAt_neg_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => -Real.exp (-(y ^ 2)))
      ((2 * x) * Real.exp (-(x ^ 2))) x := by
  have hd_exp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2)))
      (Real.exp (-(x ^ 2)) * (-2 * x)) x := by
    have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).neg
    have h1 : -(2 * x ^ (2 - 1)) = -2 * x := by ring
    rw [h1] at hsq
    exact hsq.exp
  convert hd_exp.neg using 1
  ring

/-- Exact improper integral `∫_{-∞}^c (1 - 2x²) e^{-x²} dx = c e^{-c²}`. -/
theorem integral_one_sub_two_sq_exp_Iio (c : ℝ) :
    (∫ x in Set.Iio c, (1 - 2 * x ^ 2) * Real.exp (-(x ^ 2))) = c * Real.exp (-(c ^ 2)) := by
  rw [← integral_Iic_eq_integral_Iio]
  have hint : Integrable (fun x : ℝ => (1 - 2 * x ^ 2) * Real.exp (-(x ^ 2))) := by
    have h := integrable_poly_mul_gaussian (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := c)
    (fun x _ => hasDerivAt_mul_exp_neg_sq x) hint.integrableOn tendsto_mul_exp_neg_sq_atBot
  linarith

/-- Exact improper integral `∫_c^{+∞} (1 - 2x²) e^{-x²} dx = -c e^{-c²}`. -/
theorem integral_one_sub_two_sq_exp_Ici (c : ℝ) :
    (∫ x in Set.Ici c, (1 - 2 * x ^ 2) * Real.exp (-(x ^ 2))) = -(c * Real.exp (-(c ^ 2))) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hint : Integrable (fun x : ℝ => (1 - 2 * x ^ 2) * Real.exp (-(x ^ 2))) := by
    have h := integrable_poly_mul_gaussian (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c)
    (fun x _ => hasDerivAt_mul_exp_neg_sq x) hint.integrableOn tendsto_mul_exp_neg_sq_atTop
  linarith

/-- Exact improper integral `∫_{-∞}^c 2x e^{-x²} dx = -e^{-c²}`. -/
theorem integral_two_mul_exp_Iio (c : ℝ) :
    (∫ x in Set.Iio c, (2 * x) * Real.exp (-(x ^ 2))) = -(Real.exp (-(c ^ 2))) := by
  rw [← integral_Iic_eq_integral_Iio]
  have hint : Integrable (fun x : ℝ => (2 * x) * Real.exp (-(x ^ 2))) := by
    have h := integrable_poly_mul_gaussian (Polynomial.C 2 * Polynomial.X)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := c)
    (fun x _ => hasDerivAt_neg_exp_neg_sq x) hint.integrableOn tendsto_neg_exp_neg_sq_atBot
  linarith

/-- Exact improper integral `∫_c^{+∞} 2x e^{-x²} dx = e^{-c²}`. -/
theorem integral_two_mul_exp_Ici (c : ℝ) :
    (∫ x in Set.Ici c, (2 * x) * Real.exp (-(x ^ 2))) = Real.exp (-(c ^ 2)) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hint : Integrable (fun x : ℝ => (2 * x) * Real.exp (-(x ^ 2))) := by
    have h := integrable_poly_mul_gaussian (Polynomial.C 2 * Polynomial.X)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c)
    (fun x _ => hasDerivAt_neg_exp_neg_sq x) hint.integrableOn tendsto_neg_exp_neg_sq_atTop
  linarith

private theorem fockWavefn_zero_sub_one_sq (x : ℝ) :
    fockWavefn 0 x * fockWavefn 0 x - fockWavefn 1 x * fockWavefn 1 x =
      (Real.sqrt Real.pi)⁻¹ * ((1 - 2 * x ^ 2) * Real.exp (-(x ^ 2))) := by
  rw [fockWavefn_mul_eq, fockWavefn_mul_eq, physHermite_zero, physHermite_one]
  simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    one_mul]
  have h0 : hermiteNormConst 0 * hermiteNormConst 0 = (Real.sqrt Real.pi)⁻¹ := by
    unfold hermiteNormConst
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_div, ← mul_inv]
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)]
  have h1 : hermiteNormConst 1 * hermiteNormConst 1 = (2 * Real.sqrt Real.pi)⁻¹ := by
    unfold hermiteNormConst
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, one_div, ← mul_inv]
    rw [Real.mul_self_sqrt (by positivity)]
  rw [h0, h1, mul_inv]
  ring

private theorem fockWavefn_zero_mul_one (x : ℝ) :
    fockWavefn 0 x * fockWavefn 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ((2 * x) * Real.exp (-(x ^ 2))) := by
  rw [fockWavefn_mul_eq, physHermite_zero, physHermite_one]
  simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    one_mul]
  have h01 : hermiteNormConst 0 * hermiteNormConst 1 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    unfold hermiteNormConst
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
      mul_one, one_div, ← mul_inv]
    congr 1
    rw [← Real.sqrt_mul (Real.sqrt_nonneg Real.pi)]
    congr 1
    calc Real.sqrt Real.pi * (2 * Real.sqrt Real.pi)
        = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
      _ = 2 * Real.pi := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  rw [h01]

/-- Exact diagonal difference `H_{(-∞, c)}^{(0,0)} - H_{(-∞, c)}^{(1,1)} = (c / √π) e^{-c²}`. -/
theorem homodyneIntegral_Iio_diag_diff (c : ℝ) :
    homodyneIntegral (Set.Iio c) 0 0 - homodyneIntegral (Set.Iio c) 1 1 =
      (c / Real.sqrt Real.pi) * Real.exp (-(c ^ 2)) := by
  unfold homodyneIntegral
  rw [← integral_sub (integrable_fockWavefn_mul 0 0).integrableOn
    (integrable_fockWavefn_mul 1 1).integrableOn]
  simp_rw [fockWavefn_zero_sub_one_sq]
  rw [integral_const_mul, integral_one_sub_two_sq_exp_Iio]
  ring

/-- Exact diagonal difference `H_{[c, ∞)}^{(0,0)} - H_{[c, ∞)}^{(1,1)} = -(c / √π) e^{-c²}`. -/
theorem homodyneIntegral_Ici_diag_diff (c : ℝ) :
    homodyneIntegral (Set.Ici c) 0 0 - homodyneIntegral (Set.Ici c) 1 1 =
      -((c / Real.sqrt Real.pi) * Real.exp (-(c ^ 2))) := by
  unfold homodyneIntegral
  rw [← integral_sub (integrable_fockWavefn_mul 0 0).integrableOn
    (integrable_fockWavefn_mul 1 1).integrableOn]
  simp_rw [fockWavefn_zero_sub_one_sq]
  rw [integral_const_mul, integral_one_sub_two_sq_exp_Ici]
  ring

/-- Exact off-diagonal integral `H_{(-∞, c)}^{(0,1)} = -e^{-c²} / √(2π)`. -/
theorem homodyneIntegral_Iio_offdiag (c : ℝ) :
    homodyneIntegral (Set.Iio c) 0 1 = -(Real.exp (-(c ^ 2)) / Real.sqrt (2 * Real.pi)) := by
  unfold homodyneIntegral
  simp_rw [fockWavefn_zero_mul_one]
  rw [integral_const_mul, integral_two_mul_exp_Iio]
  ring

/-- Exact off-diagonal integral `H_{[c, ∞)}^{(0,1)} = e^{-c²} / √(2π)`. -/
theorem homodyneIntegral_Ici_offdiag (c : ℝ) :
    homodyneIntegral (Set.Ici c) 0 1 = Real.exp (-(c ^ 2)) / Real.sqrt (2 * Real.pi) := by
  unfold homodyneIntegral
  simp_rw [fockWavefn_zero_mul_one]
  rw [integral_const_mul, integral_two_mul_exp_Ici]
  ring

/-- Exact 2-bin full real-line partition `I₀ = (-∞, c)`, `I₁ = [c, ∞)`. -/
def twoBinPartition (c : ℝ) : RealLinePartition 2 where
  pos := by norm_num
  cut _ := c
  mono _ _ _ := le_rfl

/-- Exact normalized `n_max = 1, N = 3, M = 2` full-line homodyne POVM (`∑_{i,k} Π_{i,k} = I₂`). -/
def twoBinHomodynePOVM (c : ℝ) : FinitePOVM (Fin 2 × Fin 3) 2 :=
  homodynePOVM 1 3 2 (by norm_num) (twoBinPartition c)

theorem twoBinPartition_bin0 (c : ℝ) : (twoBinPartition c).bin 0 = Set.Iio c := by
  simp [twoBinPartition, RealLinePartition.bin]

theorem twoBinPartition_bin1 (c : ℝ) : (twoBinPartition c).bin 1 = Set.Ici c := by
  simp [twoBinPartition, RealLinePartition.bin]

/-- For every `c > 0`, `twoBinHomodynePOVM c` is genuinely informationally complete (`IsIC`). -/
theorem twoBinHomodynePOVM_isIC {c : ℝ} (hc : 0 < c) : IsIC (twoBinHomodynePOVM c) := by
  have hblocks : HermiteBlocksFullRank 1 2 (twoBinPartition c).bin := by
    intro a ha q hq
    have ha_cases : a = 0 ∨ a = 1 := by omega
    rcases ha_cases with rfl | rfl
    · have h0 := hq 0
      have h1 := hq 1
      rw [Fin.sum_univ_two, twoBinPartition_bin0] at h0
      rw [Fin.sum_univ_two, twoBinPartition_bin1] at h1
      simp only [Fin.val_zero, Fin.val_one, add_zero] at h0 h1
      have hsum0 : homodyneIntegral (Set.Iio c) 0 0 + homodyneIntegral (Set.Ici c) 0 0 = 1 := by
        have := sum_homodyneIntegral_realLinePartition (twoBinPartition c) 0 0
        rw [Fin.sum_univ_two, twoBinPartition_bin0, twoBinPartition_bin1] at this
        simpa using this
      have hsum1 : homodyneIntegral (Set.Iio c) 1 1 + homodyneIntegral (Set.Ici c) 1 1 = 1 := by
        have := sum_homodyneIntegral_realLinePartition (twoBinPartition c) 1 1
        rw [Fin.sum_univ_two, twoBinPartition_bin0, twoBinPartition_bin1] at this
        simpa using this
      have hadd : q 0 + q 1 = 0 := by
        have htot : (homodyneIntegral (Set.Iio c) 0 0 + homodyneIntegral (Set.Ici c) 0 0) * q 0 +
            (homodyneIntegral (Set.Iio c) 1 1 + homodyneIntegral (Set.Ici c) 1 1) * q 1 = 0 := by
          linarith
        rw [hsum0, hsum1, one_mul, one_mul] at htot
        exact htot
      have hq1 : q 1 = -q 0 := by linarith
      have hdiff0 : (homodyneIntegral (Set.Iio c) 0 0 - homodyneIntegral (Set.Iio c) 1 1) * q 0 = 0 := by
        rw [hq1] at h0; linarith
      rw [homodyneIntegral_Iio_diag_diff c] at hdiff0
      have hpos : 0 < (c / Real.sqrt Real.pi) * Real.exp (-(c ^ 2)) := by
        have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        positivity
      have hq0 : q 0 = 0 := (mul_eq_zero.mp hdiff0).resolve_left hpos.ne'
      funext m
      match m with
      | 0 => exact hq0
      | 1 => change q 1 = 0; linarith
    · have h1 := hq 1
      rw [Fin.sum_univ_one, twoBinPartition_bin1] at h1
      simp only [Fin.val_zero, zero_add] at h1
      rw [homodyneIntegral_Ici_offdiag c] at h1
      have hpos : 0 < Real.exp (-(c ^ 2)) / Real.sqrt (2 * Real.pi) := by
        have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        positivity
      have hq0 : q 0 = 0 := (mul_eq_zero.mp h1).resolve_left hpos.ne'
      funext m; fin_cases m; exact hq0
  intro x hx
  apply Subtype.ext
  refine homodyne_effects_complete_of_blocks (nmax := 1) (N := 3) (M := 2) (by norm_num)
    (twoBinPartition c).bin hblocks x.mat (fun i k => ?_)
  have hre : ((homodyneEffect 1 3 ((twoBinPartition c).bin i) k * x.mat).trace).re = 0 := by
    have h0 := hx (i, k)
    rw [HermitianMat.inner_eq_re_trace] at h0
    exact h0
  have hherm : ((homodyneEffect 1 3 ((twoBinPartition c).bin i) k * x.mat).trace).im = 0 := by
    have h1 := homodyneEffect_isHermitian 1 3 ((twoBinPartition c).bin i) k
    have h2 := x.H
    have hconj : star (homodyneEffect 1 3 ((twoBinPartition c).bin i) k * x.mat).trace =
        (homodyneEffect 1 3 ((twoBinPartition c).bin i) k * x.mat).trace := by
      calc star (homodyneEffect 1 3 ((twoBinPartition c).bin i) k * x.mat).trace
          = ((homodyneEffect 1 3 ((twoBinPartition c).bin i) k * x.mat)ᴴ).trace :=
              (Matrix.trace_conjTranspose _).symm
        _ = (x.matᴴ * (homodyneEffect 1 3 ((twoBinPartition c).bin i) k)ᴴ).trace := by
              rw [Matrix.conjTranspose_mul]
        _ = (x.mat * homodyneEffect 1 3 ((twoBinPartition c).bin i) k).trace := by
              rw [h1.eq, h2.eq]
        _ = (homodyneEffect 1 3 ((twoBinPartition c).bin i) k * x.mat).trace :=
              Matrix.trace_mul_comm _ _
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact Complex.ext hre hherm

/-- Pauli-Z Hermitian observable `Z = |0⟩⟨0| - |1⟩⟨1|` on the `n_max = 1` qubit Fock subspace. -/
def fockPauliZ : HermitianMat (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![1, -1], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

theorem fockPauliZ_opNorm : ‖fockPauliZ.mat‖ = 1 := by
  change ‖Matrix.diagonal (![(1 : ℂ), -1])‖ = 1
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ.sup fun b : Fin 2 => ‖(![(1 : ℂ), -1] : Fin 2 → ℂ) b‖₊) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun b _ => ?_
      fin_cases b <;> simp
    · exact le_trans (by simp) (Finset.le_sup (f := fun b : Fin 2 => ‖(![(1 : ℂ), -1] : Fin 2 → ℂ) b‖₊)
        (Finset.mem_univ (0 : Fin 2)))
  rw [hsup]; simp

theorem fockPauliZ_inner_self : ⟪fockPauliZ, fockPauliZ⟫_ℝ = 2 := by
  rw [HermitianMat.inner_eq_re_trace]
  change (Matrix.diagonal (![(1 : ℂ), -1]) * Matrix.diagonal (![(1 : ℂ), -1])).trace.re = 2
  unfold Matrix.trace Matrix.diag
  rw [Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- Normalized traceless test operator `A = Z / √2` with `‖A‖_HS = 1` (`⟪A, A⟫_ℝ = 1`). -/
def unitTracelessZ : HermitianMat (Fin 2) ℂ :=
  (1 / Real.sqrt 2) • fockPauliZ

theorem unitTracelessZ_norm_sq : ⟪unitTracelessZ, unitTracelessZ⟫_ℝ = 1 := by
  unfold unitTracelessZ
  rw [real_inner_smul_left, real_inner_smul_right, fockPauliZ_inner_self]
  have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  linarith

theorem unitTracelessZ_trace : unitTracelessZ.mat.trace = 0 := by
  rw [unitTracelessZ, HermitianMat.mat_smul, Matrix.trace_smul]
  have htr : fockPauliZ.mat.trace = 0 := by
    simp [fockPauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr, smul_zero]

private def homodyneEffectHerm (nmax N : ℕ) (S : Set ℝ) (k : Fin N) :
    HermitianMat (Fin (nmax + 1)) ℂ :=
  ⟨homodyneEffect nmax N S k, homodyneEffect_isHermitian nmax N S k⟩

private theorem inner_homodyneEffect_fockPauliZ (N : ℕ) (S : Set ℝ) (k : Fin N) :
    ⟪homodyneEffectHerm 1 N S k, fockPauliZ⟫_ℝ =
      (1 / (N : ℝ)) * (homodyneIntegral S 0 0 - homodyneIntegral S 1 1) := by
  rw [HermitianMat.inner_eq_re_trace]
  change (homodyneEffect 1 N S k * Matrix.diagonal (![(1 : ℂ), -1])).trace.re = _
  have htr : (homodyneEffect 1 N S k * Matrix.diagonal (![(1 : ℂ), -1])).trace =
      ((1 / (N : ℝ) : ℝ) : ℂ) * (homodyneIntegral S 0 0 : ℂ) -
      ((1 / (N : ℝ) : ℝ) : ℂ) * (homodyneIntegral S 1 1 : ℂ) := by
    unfold Matrix.trace Matrix.diag
    rw [Fin.sum_univ_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, homodyneEffect]
    ring
  rw [htr]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Erratum `e002`, Part 1 (Refutation of §V p. 8 Eq. (53))**:
on the exact normalized full real-line `n_max = 1, N = 3, M = 2` homodyne IC-POVM
`twoBinHomodynePOVM c`, for EVERY `c > 0` and EVERY equal bin weight `w > 0` (`L = 2 w`),
the unit-HS traceless operator `A = (|0⟩⟨0| - |1⟩⟨1|)/√2` (`⟪A, A⟫_ℝ = 1, Tr A = 0`) satisfies
`⟪C_E A, A⟫_ℝ = c² e^{-2c²} / (3 π w) < 1 / (6 w) = 1 / (N L)`, unconditionally refuting the
paper's spectral lower bound `λ_min(C_E) ≥ 1 / (N L)` of Eq. (53). -/
theorem erratum_e002_lambda_min_refutation {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    IsIC (twoBinHomodynePOVM c) ∧
    ⟪unitTracelessZ, unitTracelessZ⟫_ℝ = 1 ∧
    unitTracelessZ.mat.trace = 0 ∧
    ⟪homodyneFrameMap (twoBinHomodynePOVM c) (fun _ => w) unitTracelessZ, unitTracelessZ⟫_ℝ =
      c ^ 2 * Real.exp (-(2 * c ^ 2)) / (3 * Real.pi * w) ∧
    ⟪homodyneFrameMap (twoBinHomodynePOVM c) (fun _ => w) unitTracelessZ, unitTracelessZ⟫_ℝ <
      1 / ((3 : ℝ) * (2 * w)) := by
  have hic := twoBinHomodynePOVM_isIC hc
  have hval :
      ⟪homodyneFrameMap (twoBinHomodynePOVM c) (fun _ => w) unitTracelessZ, unitTracelessZ⟫_ℝ =
        c ^ 2 * Real.exp (-(2 * c ^ 2)) / (3 * Real.pi * w) := by
    unfold homodyneFrameMap
    rw [frame_form, Fintype.sum_prod_type]
    have hterm (i : Fin 2) (k : Fin 3) :
        ⟪effectVector (twoBinHomodynePOVM c) (i, k), unitTracelessZ⟫_ℝ ^ 2 / w =
          c ^ 2 * Real.exp (-(2 * c ^ 2)) / (18 * Real.pi * w) := by
      have hi : ⟪effectVector (twoBinHomodynePOVM c) (i, k), unitTracelessZ⟫_ℝ =
          (1 / Real.sqrt 2) *
            ((1 / (3 : ℝ)) * (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
              homodyneIntegral ((twoBinPartition c).bin i) 1 1)) := by
        unfold unitTracelessZ
        rw [real_inner_smul_right]
        congr 1
        exact inner_homodyneEffect_fockPauliZ 3 ((twoBinPartition c).bin i) k
      rw [hi]
      have hsq_diff :
          (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
            homodyneIntegral ((twoBinPartition c).bin i) 1 1) ^ 2 =
            c ^ 2 * Real.exp (-(2 * c ^ 2)) / Real.pi := by
        match i with
        | 0 =>
          rw [twoBinPartition_bin0, homodyneIntegral_Iio_diag_diff]
          rw [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
          ring_nf
        | 1 =>
          rw [twoBinPartition_bin1, homodyneIntegral_Ici_diag_diff]
          rw [neg_sq, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
          ring_nf
      have hsq2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      calc ((1 / Real.sqrt 2) * ((1 / 3) * (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
              homodyneIntegral ((twoBinPartition c).bin i) 1 1))) ^ 2 / w
          = (1 / Real.sqrt 2) ^ 2 * (1 / 3) ^ 2 *
              (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
                homodyneIntegral ((twoBinPartition c).bin i) 1 1) ^ 2 / w := by ring
        _ = (1 / 2) * (1 / 9) * (c ^ 2 * Real.exp (-(2 * c ^ 2)) / Real.pi) / w := by
              rw [hsq2, hsq_diff]; ring
        _ = c ^ 2 * Real.exp (-(2 * c ^ 2)) / (18 * Real.pi * w) := by ring
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨hic, unitTracelessZ_norm_sq, unitTracelessZ_trace, hval, ?_⟩
  rw [hval]
  have hexp : 2 * c ^ 2 * Real.exp (-(2 * c ^ 2)) < 1 := by
    have h1 : 1 + 2 * c ^ 2 ≤ Real.exp (2 * c ^ 2) := by linarith [Real.add_one_le_exp (2 * c ^ 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3piw : 0 < 3 * Real.pi * w := by positivity
  have h6w : 0 < (3 : ℝ) * (2 * w) := by positivity
  rw [div_lt_div_iff₀ h3piw h6w]
  nlinarith

/-- Maximally mixed qubit density operator `I₂ / 2`. -/
def maxMixedQubit : Operator 2 := ((1 / 2 : ℝ) : ℂ) • (1 : Operator 2)

theorem maxMixedQubit_isDensity : IsDensityOperator maxMixedQubit := by
  refine ⟨?_, ?_⟩
  · have h : maxMixedQubit = (1 / 2 : ℝ) • (1 : Operator 2) := by
      ext i j; simp [maxMixedQubit, Complex.real_smul]
    rw [h]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  · simp [maxMixedQubit, Matrix.trace, Matrix.diag]

private theorem prob_maxMixedQubit_eq {M N : ℕ} (hN : 0 < N) (P : RealLinePartition M)
    (i : Fin M) (k : Fin N) :
    (povmRecordLaw (homodynePOVM 1 N M hN P) maxMixedQubit maxMixedQubit_isDensity).prob (i, k) =
      (1 / (2 * (N : ℝ))) * (homodyneIntegral (P.bin i) 0 0 + homodyneIntegral (P.bin i) 1 1) := by
  change (homodyneEffect 1 N (P.bin i) k * maxMixedQubit).trace.re = _
  have htr : (homodyneEffect 1 N (P.bin i) k * maxMixedQubit).trace =
      ((1 / 2 : ℝ) : ℂ) * (homodyneEffect 1 N (P.bin i) k).trace := by
    simp only [maxMixedQubit, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdiag : (homodyneEffect 1 N (P.bin i) k).trace =
      ((1 / (N : ℝ) : ℝ) : ℂ) * (homodyneIntegral (P.bin i) 0 0 : ℂ) +
      ((1 / (N : ℝ) : ℝ) : ℂ) * (homodyneIntegral (P.bin i) 1 1 : ℂ) := by
    unfold Matrix.trace Matrix.diag
    rw [Fin.sum_univ_two]
    simp [homodyneEffect]
  rw [hdiag]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private theorem homodyneIntegral_Ico_vacuum_lower {a b : ℝ} (hab : a ≤ b)
    (ha : -1 ≤ a) (hb : b ≤ 1) :
    (b - a) / (6 : ℝ) ≤ homodyneIntegral (Set.Ico a b) 0 0 := by
  unfold homodyneIntegral
  have hle : ∀ x ∈ Set.Ico a b, (1 / 6 : ℝ) ≤ fockWavefn 0 x * fockWavefn 0 x := by
    intro x hx
    rw [fockWavefn_mul_eq, physHermite_zero, Polynomial.eval_one, one_mul]
    have h0 : hermiteNormConst 0 * hermiteNormConst 0 = (Real.sqrt Real.pi)⁻¹ := by
      unfold hermiteNormConst
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_div, ← mul_inv]
      rw [Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)]
    rw [h0]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(x ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpi4 : Real.sqrt Real.pi < 2 := by
      have : Real.pi < 2 ^ 2 := by linarith [Real.pi_lt_four]
      exact (Real.sqrt_lt' (by norm_num)).mpr this
    have hprod : Real.sqrt Real.pi * Real.exp 1 < 6 := by
      have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hep : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    have hinv : (1 / 6 : ℝ) ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1) := by
      rw [Real.exp_neg, ← mul_inv, one_div]
      exact inv_anti₀ (by positivity) hprod.le
    have hmono : (Real.sqrt Real.pi)⁻¹ * Real.exp (-1) ≤
        (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))
    linarith
  have hint_const : IntegrableOn (fun _ : ℝ => (1 / 6 : ℝ)) (Set.Ico a b) :=
    integrableOn_const (by simp [Real.volume_Ico])
  have hmono := setIntegral_mono_on hint_const (integrable_fockWavefn_mul 0 0).integrableOn
    measurableSet_Ico hle
  rw [setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul] at hmono
  linarith

private theorem homodyneIntegral_nonneg_diag (S : Set ℝ) (m : ℕ) :
    0 ≤ homodyneIntegral S m m := by
  unfold homodyneIntegral
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun x => mul_self_nonneg _)

private theorem homodyneIntegral_mono_diag {S T : Set ℝ} (hST : S ⊆ T) (m : ℕ) :
    homodyneIntegral S m m ≤ homodyneIntegral T m m := by
  unfold homodyneIntegral
  exact setIntegral_mono_set (integrable_fockWavefn_mul m m).integrableOn
    (Filter.Eventually.of_forall fun x => mul_self_nonneg _) hST.eventuallyLE

/-- General Cauchy–Schwarz variance lower bound for ANY unbiased dual frame `D` on a state `ρ`
and traceless/zero-mean observable `X` with strictly positive Born probabilities `p_α > 0`. -/
private theorem obsVariance_ge_of_cauchySchwarz {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (X : HermitianMat (Fin d) ℂ)
    (hmean : ⟪X, densityHerm ρ hρ⟫_ℝ = 0)
    (hp_pos : ∀ α : J, 0 < (povmRecordLaw E ρ hρ).prob α) :
    ⟪X, X⟫_ℝ ^ 2 ≤
      (∑ α : J, ⟪effectVector E α, X⟫_ℝ ^ 2 / (povmRecordLaw E ρ hρ).prob α) *
        obsVariance E D (densityHerm ρ hρ) X := by
  classical
  let p := (povmRecordLaw E ρ hρ).prob
  have hvar : obsVariance E D (densityHerm ρ hρ) X = ∑ α : J, p α * ⟪X, D α⟫_ℝ ^ 2 := by
    rw [← povmRecordLaw_variance_eq E D hD hρ X, FinDist.variance_eq_expect_sq_sub,
      povmRecordLaw_expect_eq E D hD hρ X, hmean, sq, mul_zero, sub_zero]
    rfl
  have hreconst : (∑ α : J, ⟪effectVector E α, X⟫_ℝ * ⟪X, D α⟫_ℝ) = ⟪X, X⟫_ℝ := by
    have hrec := hD X
    have hinner := congrArg (fun Y : HermitianMat (Fin d) ℂ => ⟪X, Y⟫_ℝ) hrec
    rw [inner_sum] at hinner
    simp_rw [real_inner_smul_right] at hinner
    exact hinner
  rw [hvar, ← hreconst]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun α : J => ⟪effectVector E α, X⟫_ℝ / Real.sqrt (p α))
    (fun α : J => Real.sqrt (p α) * ⟪X, D α⟫_ℝ)
  have hlhs : (∑ α : J, (⟪effectVector E α, X⟫_ℝ / Real.sqrt (p α)) *
      (Real.sqrt (p α) * ⟪X, D α⟫_ℝ)) = ∑ α : J, ⟪effectVector E α, X⟫_ℝ * ⟪X, D α⟫_ℝ := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsqpos : Real.sqrt (p α) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos α)).ne'
    field_simp [hsqpos]
  have hrhs1 : (∑ α : J, (⟪effectVector E α, X⟫_ℝ / Real.sqrt (p α)) ^ 2) =
      ∑ α : J, ⟪effectVector E α, X⟫_ℝ ^ 2 / p α := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [div_pow, Real.sq_sqrt (hp_pos α).le]
  have hrhs2 : (∑ α : J, (Real.sqrt (p α) * ⟪X, D α⟫_ℝ) ^ 2) =
      ∑ α : J, p α * ⟪X, D α⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_pow, Real.sq_sqrt (hp_pos α).le]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **Erratum `e002`, Part 2 (Refutation of Unconditional Theorem V.1 Eq. (49))**:
on the exact normalized full real-line `n_max = 1, N = 3, M = 2` homodyne IC-POVM
`twoBinHomodynePOVM (1 / 10)` (`∑_{i,k} Π_{i,k} = I₂`), for the bounded Hermitian observable
`X = |0⟩⟨0| - |1⟩⟨1|` (`‖X‖_∞ = 1`) and state `ρ = I₂/2`, EVERY unbiased dual frame `D`
(including the canonical snapshot `homodyneSnapshot` for ANY positive bin weights `w > 0`) violates
Theorem V.1 Eq. (49):
`N * (n_max + 1) * M² * ‖X‖_∞² = 24 < 45 ≤ obsVariance E D ρ X ≤ shadowNorm E D X`. -/
theorem erratum_e002_theoremV1_refutation
    (D : Fin 2 × Fin 3 → HermitianMat (Fin 2) ℂ)
    (hD : IsDualFrame (effectVector (twoBinHomodynePOVM (1 / 10))) D) :
    IsIC (twoBinHomodynePOVM (1 / 10)) ∧
    ‖fockPauliZ.mat‖ = 1 ∧
    ((3 : ℝ) * ((1 : ℕ) + 1 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * ‖fockPauliZ.mat‖ ^ 2) <
      obsVariance (twoBinHomodynePOVM (1 / 10)) D (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ ∧
    ((3 : ℝ) * ((1 : ℕ) + 1 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * ‖fockPauliZ.mat‖ ^ 2) <
      shadowNorm (by norm_num) (twoBinHomodynePOVM (1 / 10)) D fockPauliZ := by
  let c : ℝ := 1 / 10
  have hc : 0 < c := by norm_num [c]
  have hic := twoBinHomodynePOVM_isIC hc
  have hmean : ⟪fockPauliZ, densityHerm maxMixedQubit maxMixedQubit_isDensity⟫_ℝ = 0 := by
    rw [HermitianMat.inner_eq_re_trace]
    simp [fockPauliZ, densityHerm, maxMixedQubit, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hp_ge (α : Fin 2 × Fin 3) :
      (1 / 40 : ℝ) ≤ (povmRecordLaw (twoBinHomodynePOVM c) maxMixedQubit maxMixedQubit_isDensity).prob α := by
    rcases α with ⟨i, k⟩
    rw [twoBinHomodynePOVM, prob_maxMixedQubit_eq (by norm_num) (twoBinPartition c) i k]
    have h1nonneg : 0 ≤ homodyneIntegral ((twoBinPartition c).bin i) 1 1 :=
      homodyneIntegral_nonneg_diag _ 1
    match i with
    | 0 =>
      rw [twoBinPartition_bin0] at h1nonneg ⊢
      have hsub : Set.Ico (-1 : ℝ) 0 ⊆ Set.Iio c := fun x hx => lt_of_lt_of_le hx.2 (by norm_num [c])
      have h0 := le_trans (homodyneIntegral_Ico_vacuum_lower (a := -1) (b := 0) (by norm_num) (by norm_num) (by norm_num))
        (homodyneIntegral_mono_diag hsub 0)
      push_cast; linarith
    | 1 =>
      rw [twoBinPartition_bin1] at h1nonneg ⊢
      have hsub : Set.Ico c (1 : ℝ) ⊆ Set.Ici c := fun x hx => hx.1
      have h0 := le_trans (homodyneIntegral_Ico_vacuum_lower (a := c) (b := 1) (by norm_num [c]) (by norm_num [c]) (by norm_num))
        (homodyneIntegral_mono_diag hsub 0)
      dsimp only [c] at h0 h1nonneg ⊢
      push_cast; linarith
  have hp_pos (α : Fin 2 × Fin 3) :
      0 < (povmRecordLaw (twoBinHomodynePOVM c) maxMixedQubit maxMixedQubit_isDensity).prob α :=
    lt_of_lt_of_le (by norm_num) (hp_ge α)
  have hcs := obsVariance_ge_of_cauchySchwarz (twoBinHomodynePOVM c) D hD
    maxMixedQubit_isDensity fockPauliZ hmean hp_pos
  rw [fockPauliZ_inner_self] at hcs
  -- Upper bound ∑ ⟪Π, Z⟫² / p < 4 / 45
  have hsum_lt :
      (∑ α : Fin 2 × Fin 3,
        ⟪effectVector (twoBinHomodynePOVM c) α, fockPauliZ⟫_ℝ ^ 2 /
          (povmRecordLaw (twoBinHomodynePOVM c) maxMixedQubit maxMixedQubit_isDensity).prob α) <
        4 / 45 := by
    have hterm_le (α : Fin 2 × Fin 3) :
        ⟪effectVector (twoBinHomodynePOVM c) α, fockPauliZ⟫_ℝ ^ 2 /
          (povmRecordLaw (twoBinHomodynePOVM c) maxMixedQubit maxMixedQubit_isDensity).prob α ≤
          (1 / (900 * Real.pi)) * 40 := by
      rcases α with ⟨i, k⟩
      have hnum : ⟪effectVector (twoBinHomodynePOVM c) (i, k), fockPauliZ⟫_ℝ ^ 2 ≤ 1 / (900 * Real.pi) := by
        have hi : ⟪effectVector (twoBinHomodynePOVM c) (i, k), fockPauliZ⟫_ℝ =
            (1 / (3 : ℝ)) * (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
              homodyneIntegral ((twoBinPartition c).bin i) 1 1) :=
          inner_homodyneEffect_fockPauliZ 3 ((twoBinPartition c).bin i) k
        rw [hi]
        have hsq : (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
            homodyneIntegral ((twoBinPartition c).bin i) 1 1) ^ 2 ≤ c ^ 2 / Real.pi := by
          have hexp1 : Real.exp (-(c ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg c])
          have hexp2 : Real.exp (-(c ^ 2)) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-(c ^ 2))]
          match i with
          | 0 =>
            rw [twoBinPartition_bin0, homodyneIntegral_Iio_diag_diff, mul_pow, div_pow,
              Real.sq_sqrt Real.pi_pos.le]
            exact mul_le_of_le_one_right (by positivity) hexp2
          | 1 =>
            rw [twoBinPartition_bin1, homodyneIntegral_Ici_diag_diff, neg_sq, mul_pow, div_pow,
              Real.sq_sqrt Real.pi_pos.le]
            exact mul_le_of_le_one_right (by positivity) hexp2
        calc ((1 / 3 : ℝ) * (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
                homodyneIntegral ((twoBinPartition c).bin i) 1 1)) ^ 2
            = (1 / 9 : ℝ) * (homodyneIntegral ((twoBinPartition c).bin i) 0 0 -
                homodyneIntegral ((twoBinPartition c).bin i) 1 1) ^ 2 := by ring
          _ ≤ (1 / 9 : ℝ) * (c ^ 2 / Real.pi) := by linarith
          _ = 1 / (900 * Real.pi) := by dsimp [c]; ring
      have h1 : ⟪effectVector (twoBinHomodynePOVM c) (i, k), fockPauliZ⟫_ℝ ^ 2 /
            (povmRecordLaw (twoBinHomodynePOVM c) maxMixedQubit maxMixedQubit_isDensity).prob (i, k) ≤
          (1 / (900 * Real.pi)) / (1 / 40) :=
        div_le_div₀ (by positivity) hnum (by norm_num) (hp_ge (i, k))
      linarith
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2 × Fin 3))) fun α _ => hterm_le α
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at htot
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hfinal : ((2 * 3 : ℕ) : ℝ) * (1 / (900 * Real.pi) * 40) < 4 / 45 := by
      have hsimp : ((2 * 3 : ℕ) : ℝ) * (1 / (900 * Real.pi) * 40) = 4 / (15 * Real.pi) := by
        push_cast; ring
      rw [hsimp, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt htot hfinal
  have hvar_gt : 45 < obsVariance (twoBinHomodynePOVM c) D
      (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ := by
    have hvar_nonneg : 0 ≤ obsVariance (twoBinHomodynePOVM c) D
        (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ := by
      rw [← povmRecordLaw_variance_eq (twoBinHomodynePOVM c) D hD maxMixedQubit_isDensity fockPauliZ]
      unfold FinDist.variance FinDist.expect
      exact Finset.sum_nonneg fun α _ =>
        mul_nonneg ((povmRecordLaw (twoBinHomodynePOVM c) maxMixedQubit maxMixedQubit_isDensity).nonneg α)
          (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hsum_lt.le hvar_nonneg]
  have hshad : obsVariance (twoBinHomodynePOVM c) D
      (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ ≤
      shadowNorm (by norm_num) (twoBinHomodynePOVM c) D fockPauliZ := by
    rw [← povmRecordLaw_variance_eq (twoBinHomodynePOVM c) D hD maxMixedQubit_isDensity fockPauliZ]
    exact variance_le_shadowNorm (by norm_num) (twoBinHomodynePOVM c) D hD maxMixedQubit_isDensity fockPauliZ
  refine ⟨hic, fockPauliZ_opNorm, ?_, ?_⟩
  · rw [fockPauliZ_opNorm]; norm_num; linarith
  · rw [fockPauliZ_opNorm]; norm_num; linarith

/-- Exact symmetric 3-bin full real-line partition `(-∞, -a), [-a, a), [a, ∞)` for `a ≥ 0`. -/
def threeBinPartition {a : ℝ} (ha : 0 ≤ a) : RealLinePartition 3 where
  pos := by norm_num
  cut i := if i.1 = 0 then -a else a
  mono i j hij := by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp; linarith
    · exfalso; exact not_lt_of_ge hij (by decide)
    · exact le_rfl

/-- Symmetric 3-bin `n_max = 1, N = 3, M = 3` full-line homodyne POVM. -/
def threeBinHomodynePOVM {a : ℝ} (ha : 0 ≤ a) : FinitePOVM (Fin 3 × Fin 3) 2 :=
  homodynePOVM 1 3 3 (by norm_num) (threeBinPartition ha)

theorem threeBinPartition_bin0 {a : ℝ} (ha : 0 ≤ a) :
    (threeBinPartition ha).bin 0 = Set.Iio (-a) := by
  simp [threeBinPartition, RealLinePartition.bin]

theorem threeBinPartition_bin1 {a : ℝ} (ha : 0 ≤ a) :
    (threeBinPartition ha).bin 1 = Set.Ico (-a) a := by
  simp [threeBinPartition, RealLinePartition.bin]

theorem threeBinPartition_bin2 {a : ℝ} (ha : 0 ≤ a) :
    (threeBinPartition ha).bin 2 = Set.Ici a := by
  simp [threeBinPartition, RealLinePartition.bin]

/-- For every `a > 0`, the symmetric 3-bin `threeBinHomodynePOVM ha.le` is informationally complete. -/
theorem threeBinHomodynePOVM_isIC {a : ℝ} (ha : 0 < a) : IsIC (threeBinHomodynePOVM ha.le) := by
  have hblocks : HermiteBlocksFullRank 1 3 (threeBinPartition ha.le).bin := by
    intro d hd q hq
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with rfl | rfl
    · have h0 := hq 0; have h1 := hq 1; have h2 := hq 2
      rw [Fin.sum_univ_two, threeBinPartition_bin0] at h0
      rw [Fin.sum_univ_two, threeBinPartition_bin1] at h1
      rw [Fin.sum_univ_two, threeBinPartition_bin2] at h2
      simp only [Fin.val_zero, Fin.val_one, add_zero] at h0 h1 h2
      have hsum0 : homodyneIntegral (Set.Iio (-a)) 0 0 + homodyneIntegral (Set.Ico (-a) a) 0 0 +
          homodyneIntegral (Set.Ici a) 0 0 = 1 := by
        have := sum_homodyneIntegral_realLinePartition (threeBinPartition ha.le) 0 0
        rw [Fin.sum_univ_three, threeBinPartition_bin0, threeBinPartition_bin1,
          threeBinPartition_bin2] at this
        simpa using this
      have hsum1 : homodyneIntegral (Set.Iio (-a)) 1 1 + homodyneIntegral (Set.Ico (-a) a) 1 1 +
          homodyneIntegral (Set.Ici a) 1 1 = 1 := by
        have := sum_homodyneIntegral_realLinePartition (threeBinPartition ha.le) 1 1
        rw [Fin.sum_univ_three, threeBinPartition_bin0, threeBinPartition_bin1,
          threeBinPartition_bin2] at this
        simpa using this
      have hadd : q 0 + q 1 = 0 := by
        have htot : (homodyneIntegral (Set.Iio (-a)) 0 0 + homodyneIntegral (Set.Ico (-a) a) 0 0 +
              homodyneIntegral (Set.Ici a) 0 0) * q 0 +
            (homodyneIntegral (Set.Iio (-a)) 1 1 + homodyneIntegral (Set.Ico (-a) a) 1 1 +
              homodyneIntegral (Set.Ici a) 1 1) * q 1 = 0 := by linarith
        rw [hsum0, hsum1, one_mul, one_mul] at htot
        exact htot
      have hq1 : q 1 = -q 0 := by linarith
      have hdiff2 : (homodyneIntegral (Set.Ici a) 0 0 - homodyneIntegral (Set.Ici a) 1 1) * q 0 = 0 := by
        rw [hq1] at h2; linarith
      rw [homodyneIntegral_Ici_diag_diff a] at hdiff2
      have hpos : 0 < (a / Real.sqrt Real.pi) * Real.exp (-(a ^ 2)) := by
        have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        positivity
      have hq0 : q 0 = 0 := (mul_eq_zero.mp hdiff2).resolve_left (neg_ne_zero.mpr hpos.ne')
      funext m
      match m with
      | 0 => exact hq0
      | 1 => change q 1 = 0; linarith
    · have h2 := hq 2
      rw [Fin.sum_univ_one, threeBinPartition_bin2] at h2
      simp only [Fin.val_zero, zero_add] at h2
      rw [homodyneIntegral_Ici_offdiag a] at h2
      have hpos : 0 < Real.exp (-(a ^ 2)) / Real.sqrt (2 * Real.pi) := by
        have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        positivity
      have hq0 : q 0 = 0 := (mul_eq_zero.mp h2).resolve_left hpos.ne'
      funext m; fin_cases m; exact hq0
  intro x hx
  apply Subtype.ext
  refine homodyne_effects_complete_of_blocks (nmax := 1) (N := 3) (M := 3) (by norm_num)
    (threeBinPartition ha.le).bin hblocks x.mat (fun i k => ?_)
  have hre : ((homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k * x.mat).trace).re = 0 := by
    have h0 := hx (i, k)
    rw [HermitianMat.inner_eq_re_trace] at h0
    exact h0
  have hherm : ((homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k * x.mat).trace).im = 0 := by
    have h1 := homodyneEffect_isHermitian 1 3 ((threeBinPartition ha.le).bin i) k
    have h2 := x.H
    have hconj : star (homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k * x.mat).trace =
        (homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k * x.mat).trace := by
      calc star (homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k * x.mat).trace
          = ((homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k * x.mat)ᴴ).trace :=
              (Matrix.trace_conjTranspose _).symm
        _ = (x.matᴴ * (homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k)ᴴ).trace := by
              rw [Matrix.conjTranspose_mul]
        _ = (x.mat * homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k).trace := by
              rw [h1.eq, h2.eq]
        _ = (homodyneEffect 1 3 ((threeBinPartition ha.le).bin i) k * x.mat).trace :=
              Matrix.trace_mul_comm _ _
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact Complex.ext hre hherm

private theorem tail_mass_sum_ge_Ici (a : ℝ) :
    Real.exp (-(a ^ 2)) / Real.sqrt Real.pi ≤
      homodyneIntegral (Set.Ici a) 0 0 + homodyneIntegral (Set.Ici a) 1 1 := by
  unfold homodyneIntegral
  rw [← integral_add (integrable_fockWavefn_mul 0 0).integrableOn
    (integrable_fockWavefn_mul 1 1).integrableOn]
  have hsum_fn (x : ℝ) :
      fockWavefn 0 x * fockWavefn 0 x + fockWavefn 1 x * fockWavefn 1 x =
        (Real.sqrt Real.pi)⁻¹ * ((1 + 2 * x ^ 2) * Real.exp (-(x ^ 2))) := by
    rw [fockWavefn_mul_eq, fockWavefn_mul_eq, physHermite_zero, physHermite_one]
    simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      one_mul]
    have h0 : hermiteNormConst 0 * hermiteNormConst 0 = (Real.sqrt Real.pi)⁻¹ := by
      unfold hermiteNormConst
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_div, ← mul_inv]
      rw [Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)]
    have h1 : hermiteNormConst 1 * hermiteNormConst 1 = (2 * Real.sqrt Real.pi)⁻¹ := by
      unfold hermiteNormConst
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, one_div, ← mul_inv]
      rw [Real.mul_self_sqrt (by positivity)]
    rw [h0, h1, mul_inv]; ring
  simp_rw [hsum_fn]
  rw [integral_const_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [← integral_two_mul_exp_Ici a]
  have hint1 : Integrable (fun x : ℝ => (2 * x) * Real.exp (-(x ^ 2))) := by
    have h := integrable_poly_mul_gaussian (Polynomial.C 2 * Polynomial.X)
    exact h.congr (Filter.Eventually.of_forall fun x => by simp)
  have hint2 : Integrable (fun x : ℝ => (1 + 2 * x ^ 2) * Real.exp (-(x ^ 2))) := by
    have h := integrable_poly_mul_gaussian (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X ^ 2)
    exact h.congr (Filter.Eventually.of_forall fun x => by simp)
  refine setIntegral_mono_on hint1.integrableOn hint2.integrableOn measurableSet_Ici fun x _ => ?_
  have hpoly : 2 * x ≤ 1 + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

private theorem tail_mass_sum_ge_Iio (a : ℝ) :
    Real.exp (-(a ^ 2)) / Real.sqrt Real.pi ≤
      homodyneIntegral (Set.Iio (-a)) 0 0 + homodyneIntegral (Set.Iio (-a)) 1 1 := by
  have hsymm (m : ℕ) : homodyneIntegral (Set.Iio (-a)) m m = homodyneIntegral (Set.Ici a) m m := by
    unfold homodyneIntegral
    rw [integral_Ici_eq_integral_Ioi]
    have heven (x : ℝ) : fockWavefn m (-x) * fockWavefn m (-x) = fockWavefn m x * fockWavefn m x := by
      simp_rw [fockWavefn_mul_eq, physHermite_parity, neg_sq]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      linear_combination (hermiteNormConst m * hermiteNormConst m *
        ((physHermite m).eval x * (physHermite m).eval x * Real.exp (-(x ^ 2)))) * hsq
    have hcomp :
        (∫ x in Set.Iio (-a), fockWavefn m x * fockWavefn m x) =
        ∫ x in (fun y : ℝ => -y) ⁻¹' Set.Iio (-a),
          fockWavefn m (-x) * fockWavefn m (-x) :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun x => fockWavefn m x * fockWavefn m x)
        (Set.Iio (-a))).symm
    rw [hcomp]
    have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iio (-a) = Set.Ioi a := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    rw [hpre]
    congr 1; funext x; exact heven x
  rw [hsymm 0, hsymm 1]
  exact tail_mass_sum_ge_Ici a

/-- **Erratum `e002`, Part 3 (Symmetric 3-Bin Full-Line Refutation of Theorem V.1 Eq. (49))**:
even for the symmetric 3-bin partition `(-∞, -3), [-3, 3), [3, ∞)` (`n_max = 1, N = 3, M = 3`),
`threeBinHomodynePOVM` is informationally complete, yet for `X = |0⟩⟨0| - |1⟩⟨1|` (`‖X‖_∞ = 1`)
and `ρ = I₂/2`, EVERY unbiased dual frame `D` violates Theorem V.1 Eq. (49):
`N * (n_max + 1) * M² * ‖X‖_∞² = 54 < obsVariance E D ρ X ≤ shadowNorm E D X`. -/
theorem erratum_e002_symmetric_M3_refutation
    (D : Fin 3 × Fin 3 → HermitianMat (Fin 2) ℂ)
    (hD : IsDualFrame (effectVector (threeBinHomodynePOVM (a := 3) (by norm_num))) D) :
    IsIC (threeBinHomodynePOVM (a := 3) (by norm_num)) ∧
    ((3 : ℝ) * ((1 : ℕ) + 1 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 * ‖fockPauliZ.mat‖ ^ 2) <
      obsVariance (threeBinHomodynePOVM (a := 3) (by norm_num)) D
        (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ ∧
    ((3 : ℝ) * ((1 : ℕ) + 1 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 * ‖fockPauliZ.mat‖ ^ 2) <
      shadowNorm (by norm_num) (threeBinHomodynePOVM (a := 3) (by norm_num)) D fockPauliZ := by
  let E := threeBinHomodynePOVM (a := 3) (by norm_num)
  have hic : IsIC E := threeBinHomodynePOVM_isIC (a := 3) (by norm_num)
  have hmean : ⟪fockPauliZ, densityHerm maxMixedQubit maxMixedQubit_isDensity⟫_ℝ = 0 := by
    rw [HermitianMat.inner_eq_re_trace]
    simp [fockPauliZ, densityHerm, maxMixedQubit, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  -- Lower bounds on Born probabilities for all 3 bins
  have hp0_ge (k : Fin 3) :
      Real.exp (-9) / (6 * Real.sqrt Real.pi) ≤
        (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (0, k) := by
    change (povmRecordLaw (homodynePOVM 1 3 3 (by norm_num) (threeBinPartition (a := 3) (by norm_num)))
      maxMixedQubit maxMixedQubit_isDensity).prob (0, k) ≥ _
    rw [prob_maxMixedQubit_eq (by norm_num) _ 0 k, threeBinPartition_bin0]
    have ht := tail_mass_sum_ge_Iio 3
    have h9 : -((3 : ℝ) ^ 2) = -9 := by norm_num
    rw [h9] at ht
    have hmul : (1 / (2 * (3 : ℝ))) * (Real.exp (-9) / Real.sqrt Real.pi) =
        Real.exp (-9) / (6 * Real.sqrt Real.pi) := by ring
    push_cast
    linarith
  have hp2_ge (k : Fin 3) :
      Real.exp (-9) / (6 * Real.sqrt Real.pi) ≤
        (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (2, k) := by
    change (povmRecordLaw (homodynePOVM 1 3 3 (by norm_num) (threeBinPartition (a := 3) (by norm_num)))
      maxMixedQubit maxMixedQubit_isDensity).prob (2, k) ≥ _
    rw [prob_maxMixedQubit_eq (by norm_num) _ 2 k, threeBinPartition_bin2]
    have ht := tail_mass_sum_ge_Ici 3
    have h9 : -((3 : ℝ) ^ 2) = -9 := by norm_num
    rw [h9] at ht
    have hmul : (1 / (2 * (3 : ℝ))) * (Real.exp (-9) / Real.sqrt Real.pi) =
        Real.exp (-9) / (6 * Real.sqrt Real.pi) := by ring
    push_cast
    linarith
  have hp1_ge (k : Fin 3) :
      (1 / 18 : ℝ) ≤ (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (1, k) := by
    change (povmRecordLaw (homodynePOVM 1 3 3 (by norm_num) (threeBinPartition (a := 3) (by norm_num)))
      maxMixedQubit maxMixedQubit_isDensity).prob (1, k) ≥ _
    rw [prob_maxMixedQubit_eq (by norm_num) _ 1 k, threeBinPartition_bin1]
    have h1nonneg : 0 ≤ homodyneIntegral (Set.Ico (-3 : ℝ) 3) 1 1 :=
      homodyneIntegral_nonneg_diag _ 1
    have hsub : Set.Ico (-1 : ℝ) 1 ⊆ Set.Ico (-3 : ℝ) 3 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h0 := le_trans (homodyneIntegral_Ico_vacuum_lower (a := -1) (b := 1) (by norm_num) (by norm_num) (by norm_num))
      (homodyneIntegral_mono_diag hsub 0)
    linarith
  have hp_pos (α : Fin 3 × Fin 3) :
      0 < (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob α := by
    rcases α with ⟨i, k⟩
    fin_cases i
    · exact lt_of_lt_of_le (by have := Real.sqrt_pos.mpr Real.pi_pos; positivity) (hp0_ge k)
    · exact lt_of_lt_of_le (by norm_num) (hp1_ge k)
    · exact lt_of_lt_of_le (by have := Real.sqrt_pos.mpr Real.pi_pos; positivity) (hp2_ge k)
  have hcs := obsVariance_ge_of_cauchySchwarz E D hD maxMixedQubit_isDensity fockPauliZ hmean hp_pos
  rw [fockPauliZ_inner_self] at hcs
  -- Show exp(-9) < 1/3800 via (5/2)^9 > 3814
  have hexp9 : Real.exp (-9) < 1 / 3800 := by
    have he25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h9 : (3800 : ℝ) < Real.exp 9 := by
      calc (3800 : ℝ) < (5 / 2 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he25 9
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 9) (by norm_num)]
    exact h9
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hspi1 : (1 : ℝ) < Real.sqrt Real.pi := by
    have : (1 : ℝ) ^ 2 < Real.pi := by linarith
    exact (Real.lt_sqrt (by norm_num)).mpr this
  -- Center bin diagonal difference: H_{[-3, 3)}^{(0,0)} - H_{[-3, 3)}^{(1,1)} = (6 / √π) e^{-9}
  have hdiff1 :
      homodyneIntegral (Set.Ico (-3 : ℝ) 3) 0 0 - homodyneIntegral (Set.Ico (-3 : ℝ) 3) 1 1 =
        (6 / Real.sqrt Real.pi) * Real.exp (-9) := by
    have hsum0 := sum_homodyneIntegral_realLinePartition (threeBinPartition (a := 3) (by norm_num)) 0 0
    have hsum1 := sum_homodyneIntegral_realLinePartition (threeBinPartition (a := 3) (by norm_num)) 1 1
    rw [Fin.sum_univ_three, threeBinPartition_bin0, threeBinPartition_bin1, threeBinPartition_bin2] at hsum0 hsum1
    simp only [↓reduceIte] at hsum0 hsum1
    have hd0 := homodyneIntegral_Iio_diag_diff (-3)
    have hd2 := homodyneIntegral_Ici_diag_diff 3
    have h9 : -((3 : ℝ) ^ 2) = -9 := by norm_num
    have h9' : -((-3 : ℝ) ^ 2) = -9 := by norm_num
    rw [h9'] at hd0
    rw [h9] at hd2
    have hcomb : -((-3 : ℝ) / Real.sqrt Real.pi * Real.exp (-9)) -
        (-((3 : ℝ) / Real.sqrt Real.pi * Real.exp (-9))) =
        6 / Real.sqrt Real.pi * Real.exp (-9) := by ring
    linarith
  have hsum_lt :
      (∑ α : Fin 3 × Fin 3,
        ⟪effectVector E α, fockPauliZ⟫_ℝ ^ 2 /
          (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob α) <
        1 / 20 := by
    rw [Fintype.sum_prod_type]
    have hb0 : (∑ k : Fin 3,
        ⟪effectVector E (0, k), fockPauliZ⟫_ℝ ^ 2 /
          (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (0, k)) ≤
        18 * Real.exp (-9) / Real.sqrt Real.pi := by
      have ht (k : Fin 3) :
          ⟪effectVector E (0, k), fockPauliZ⟫_ℝ ^ 2 /
            (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (0, k) ≤
            6 * Real.exp (-9) / Real.sqrt Real.pi := by
        have hnum : ⟪effectVector E (0, k), fockPauliZ⟫_ℝ ^ 2 =
            Real.exp (-9) ^ 2 / Real.pi := by
          have hi : ⟪effectVector E (0, k), fockPauliZ⟫_ℝ =
              (1 / (3 : ℝ)) * (homodyneIntegral (Set.Iio (-3 : ℝ)) 0 0 -
                homodyneIntegral (Set.Iio (-3 : ℝ)) 1 1) := by
            have h := inner_homodyneEffect_fockPauliZ 3 ((threeBinPartition (a := 3) (by norm_num)).bin 0) k
            rw [threeBinPartition_bin0] at h
            exact h
          rw [hi, homodyneIntegral_Iio_diag_diff (-3)]
          have h9 : -((-3 : ℝ) ^ 2) = -9 := by norm_num
          rw [h9]
          simp only [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
          ring
        rw [hnum]
        calc (Real.exp (-9) ^ 2 / Real.pi) /
              (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (0, k)
            ≤ (Real.exp (-9) ^ 2 / Real.pi) / (Real.exp (-9) / (6 * Real.sqrt Real.pi)) :=
              div_le_div_of_nonneg_left (by positivity)
                (by have := Real.sqrt_pos.mpr Real.pi_pos; positivity) (hp0_ge k)
          _ = 6 * Real.exp (-9) / Real.sqrt Real.pi := by
              have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
              have hexpne : Real.exp (-9) ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hsp, hexpne]
              rw [Real.sq_sqrt Real.pi_pos.le]
      calc ∑ k : Fin 3, _ ≤ ∑ _k : Fin 3, (6 * Real.exp (-9) / Real.sqrt Real.pi) :=
            Finset.sum_le_sum fun k _ => ht k
        _ = 18 * Real.exp (-9) / Real.sqrt Real.pi := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hb2 : (∑ k : Fin 3,
        ⟪effectVector E (2, k), fockPauliZ⟫_ℝ ^ 2 /
          (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (2, k)) ≤
        18 * Real.exp (-9) / Real.sqrt Real.pi := by
      have ht (k : Fin 3) :
          ⟪effectVector E (2, k), fockPauliZ⟫_ℝ ^ 2 /
            (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (2, k) ≤
            6 * Real.exp (-9) / Real.sqrt Real.pi := by
        have hnum : ⟪effectVector E (2, k), fockPauliZ⟫_ℝ ^ 2 =
            Real.exp (-9) ^ 2 / Real.pi := by
          have hi : ⟪effectVector E (2, k), fockPauliZ⟫_ℝ =
              (1 / (3 : ℝ)) * (homodyneIntegral (Set.Ici (3 : ℝ)) 0 0 -
                homodyneIntegral (Set.Ici (3 : ℝ)) 1 1) := by
            have h := inner_homodyneEffect_fockPauliZ 3 ((threeBinPartition (a := 3) (by norm_num)).bin 2) k
            rw [threeBinPartition_bin2] at h
            exact h
          rw [hi, homodyneIntegral_Ici_diag_diff 3]
          have h9 : -((3 : ℝ) ^ 2) = -9 := by norm_num
          rw [h9]
          simp only [mul_pow, neg_sq, div_pow, Real.sq_sqrt Real.pi_pos.le]
          ring
        rw [hnum]
        calc (Real.exp (-9) ^ 2 / Real.pi) /
              (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (2, k)
            ≤ (Real.exp (-9) ^ 2 / Real.pi) / (Real.exp (-9) / (6 * Real.sqrt Real.pi)) :=
              div_le_div_of_nonneg_left (by positivity)
                (by have := Real.sqrt_pos.mpr Real.pi_pos; positivity) (hp2_ge k)
          _ = 6 * Real.exp (-9) / Real.sqrt Real.pi := by
              have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
              have hexpne : Real.exp (-9) ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hsp, hexpne]
              rw [Real.sq_sqrt Real.pi_pos.le]
      calc ∑ k : Fin 3, _ ≤ ∑ _k : Fin 3, (6 * Real.exp (-9) / Real.sqrt Real.pi) :=
            Finset.sum_le_sum fun k _ => ht k
        _ = 18 * Real.exp (-9) / Real.sqrt Real.pi := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hb1 : (∑ k : Fin 3,
        ⟪effectVector E (1, k), fockPauliZ⟫_ℝ ^ 2 /
          (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (1, k)) ≤
        216 * Real.exp (-9) ^ 2 / Real.pi := by
      have ht (k : Fin 3) :
          ⟪effectVector E (1, k), fockPauliZ⟫_ℝ ^ 2 /
            (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (1, k) ≤
            72 * Real.exp (-9) ^ 2 / Real.pi := by
        have hnum : ⟪effectVector E (1, k), fockPauliZ⟫_ℝ ^ 2 =
            4 * Real.exp (-9) ^ 2 / Real.pi := by
          have hi : ⟪effectVector E (1, k), fockPauliZ⟫_ℝ =
              (1 / (3 : ℝ)) * (homodyneIntegral (Set.Ico (-3 : ℝ) 3) 0 0 -
                homodyneIntegral (Set.Ico (-3 : ℝ) 3) 1 1) := by
            have h := inner_homodyneEffect_fockPauliZ 3 ((threeBinPartition (a := 3) (by norm_num)).bin 1) k
            rw [threeBinPartition_bin1] at h
            exact h
          rw [hi, hdiff1]
          simp only [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
          ring
        rw [hnum]
        calc (4 * Real.exp (-9) ^ 2 / Real.pi) /
              (povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).prob (1, k)
            ≤ (4 * Real.exp (-9) ^ 2 / Real.pi) / (1 / 18) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (hp1_ge k)
          _ = 72 * Real.exp (-9) ^ 2 / Real.pi := by ring
      calc ∑ k : Fin 3, _ ≤ ∑ _k : Fin 3, (72 * Real.exp (-9) ^ 2 / Real.pi) :=
            Finset.sum_le_sum fun k _ => ht k
        _ = 216 * Real.exp (-9) ^ 2 / Real.pi := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [Fin.sum_univ_three]
    have ht1 : 18 * Real.exp (-9) / Real.sqrt Real.pi < 18 / 3800 := by
      have h1 : 18 * Real.exp (-9) / Real.sqrt Real.pi ≤ 18 * Real.exp (-9) :=
        div_le_self (by positivity) hspi1.le
      linarith
    have ht2 : 216 * Real.exp (-9) ^ 2 / Real.pi < 72 / 3800 := by
      have hexp_sq : Real.exp (-9) ^ 2 ≤ Real.exp (-9) := by
        have hpos := Real.exp_pos (-9 : ℝ)
        nlinarith
      have h1 : 216 * Real.exp (-9) ^ 2 / Real.pi ≤ 72 * Real.exp (-9) := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith
      linarith
    linarith
  have hvar_gt : 80 < obsVariance E D (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ := by
    have hvar_nonneg : 0 ≤ obsVariance E D (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ := by
      rw [← povmRecordLaw_variance_eq E D hD maxMixedQubit_isDensity fockPauliZ]
      unfold FinDist.variance FinDist.expect
      exact Finset.sum_nonneg fun α _ =>
        mul_nonneg ((povmRecordLaw E maxMixedQubit maxMixedQubit_isDensity).nonneg α) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hsum_lt.le hvar_nonneg]
  have hshad : obsVariance E D (densityHerm maxMixedQubit maxMixedQubit_isDensity) fockPauliZ ≤
      shadowNorm (by norm_num) E D fockPauliZ := by
    rw [← povmRecordLaw_variance_eq E D hD maxMixedQubit_isDensity fockPauliZ]
    exact variance_le_shadowNorm (by norm_num) E D hD maxMixedQubit_isDensity fockPauliZ
  refine ⟨hic, ?_, ?_⟩
  · rw [fockPauliZ_opNorm]; norm_num; linarith
  · rw [fockPauliZ_opNorm]; norm_num; linarith

/-! ## Section 2: Repaired Theorem V.1, Valid Derivation Steps, and Asymptotic Comparison (`c003`) -/

/-- **Valid content of Eqs. (50)–(52) (`c003`)**: for ANY full-line partition `P`, positive bin
weights `w_i > 0` with `L = ∑_i w_i`, and ANY unit-trace Hermitian operator `ρ` (`Tr ρ = 1`),
Cauchy–Schwarz gives `⟪C_E ρ, ρ⟫_ℝ ≥ 1 / (N L)`. (As proved in `erratum_e002_lambda_min_refutation`,
this does NOT extend to traceless operators and hence does NOT imply `λ_min(C_E) ≥ 1 / (N L)`.) -/
theorem density_rayleigh_ge_inv_NL {nmax N M : ℕ} (hN : 0 < N) (P : RealLinePartition M)
    (w : Fin M → ℝ) (hw : ∀ i, 0 < w i)
    (ρ : HermitianMat (Fin (nmax + 1)) ℂ) (htr : ⟪idHerm (nmax + 1), ρ⟫_ℝ = 1) :
    1 / ((N : ℝ) * ∑ i : Fin M, w i) ≤
      ⟪homodyneFrameMap (homodynePOVM nmax N M hN P) (fun p => w p.1) ρ, ρ⟫_ℝ := by
  let L : ℝ := ∑ i : Fin M, w i
  have hMpos : 0 < M := P.pos
  have hLpos : 0 < L :=
    Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
  unfold homodyneFrameMap
  rw [frame_form, Fintype.sum_prod_type_right]
  have hper_k (k : Fin N) :
      1 / ((N : ℝ) ^ 2 * L) ≤
        ∑ i : Fin M, ⟪effectVector (homodynePOVM nmax N M hN P) (i, k), ρ⟫_ℝ ^ 2 / w i := by
    have hsum_i :
        (∑ i : Fin M, ⟪effectVector (homodynePOVM nmax N M hN P) (i, k), ρ⟫_ℝ) = 1 / (N : ℝ) := by
      rw [← sum_inner]
      have hmat : (∑ i : Fin M, effectVector (homodynePOVM nmax N M hN P) (i, k)) =
          (1 / (N : ℝ)) • idHerm (nmax + 1) := by
        apply Subtype.ext
        change (∑ i : Fin M, effectVector (homodynePOVM nmax N M hN P) (i, k)).mat =
          ((1 / (N : ℝ)) • idHerm (nmax + 1)).mat
        rw [hermitianMat_sum_mat, HermitianMat.mat_smul]
        change (∑ i : Fin M, homodyneEffect nmax N (P.bin i) k) =
          (1 / (N : ℝ)) • (1 : Operator (nmax + 1))
        rw [homodyneEffect_sum_phase_eq P k]
        ext a b; simp [Complex.real_smul]
      rw [hmat, real_inner_smul_left, htr, mul_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin M => Real.sqrt (w i))
      (fun i : Fin M => ⟪effectVector (homodynePOVM nmax N M hN P) (i, k), ρ⟫_ℝ / Real.sqrt (w i))
    have hlhs : (∑ i : Fin M, Real.sqrt (w i) *
        (⟪effectVector (homodynePOVM nmax N M hN P) (i, k), ρ⟫_ℝ / Real.sqrt (w i))) =
        1 / (N : ℝ) := by
      rw [← hsum_i]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwne : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
      field_simp [hwne]
    have hrhs1 : (∑ i : Fin M, (Real.sqrt (w i)) ^ 2) = L := by
      refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw i).le
    have hrhs2 : (∑ i : Fin M,
        (⟪effectVector (homodynePOVM nmax N M hN P) (i, k), ρ⟫_ℝ / Real.sqrt (w i)) ^ 2) =
        ∑ i : Fin M, ⟪effectVector (homodynePOVM nmax N M hN P) (i, k), ρ⟫_ℝ ^ 2 / w i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, Real.sq_sqrt (hw i).le]
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ (by positivity)]
    have hsq : (1 / (N : ℝ)) ^ 2 = 1 / (N : ℝ) ^ 2 := by ring
    rw [hsq] at hcs
    have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)
    have hleft : (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 2) = 1 := by field_simp [hNpos.ne']
    rw [hleft] at this
    linarith
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun k _ => hper_k k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsimp : (N : ℝ) * (1 / ((N : ℝ) ^ 2 * L)) = 1 / ((N : ℝ) * L) := by
    field_simp [hNpos.ne', hLpos.ne']
  rw [hsimp] at htot
  exact htot

/-- **Equations (64)–(65) (`c003`)**: for every bin `i` and phase `k` of a full-line homodyne POVM,
`‖Π_{i,k}‖_HS² ≤ (n_max + 1) / N²`, and whenever `N ≥ n_max + 1`, `‖Π_{i,k}‖_HS² ≤ 1 / N`. -/
theorem effect_hs_sq_le_inv_N {nmax N M : ℕ} (hN : 0 < N) (P : RealLinePartition M)
    (i : Fin M) (k : Fin N) :
    ‖effectVector (homodynePOVM nmax N M hN P) (i, k)‖ ^ 2 ≤ ((nmax + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2 ∧
    (nmax + 1 ≤ N → ‖effectVector (homodynePOVM nmax N M hN P) (i, k)‖ ^ 2 ≤ 1 / (N : ℝ)) := by
  let Eik := homodyneEffect nmax N (P.bin i) k
  have hEik_psd : Eik.PosSemidef := homodyneEffect_posSemidef nmax N (P.bin i) k
  have hrem_psd : (((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Operator (nmax + 1)) - Eik).PosSemidef := by
    have hsum := homodyneEffect_sum_phase_eq (nmax := nmax) (N := N) P k
    have hdiff : ((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Operator (nmax + 1)) - Eik =
        ∑ j ∈ Finset.univ.erase i, homodyneEffect nmax N (P.bin j) k := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      abel
    rw [hdiff]
    exact posSemidef_finset_sum _ _ fun j _ => homodyneEffect_posSemidef nmax N (P.bin j) k
  -- Step 1: Tr(Eik²) ≤ (1/N) Tr(Eik)
  have htr1 : (Eik * Eik).trace.re ≤ (1 / (N : ℝ)) * Eik.trace.re := by
    have hnn := posSemidef_trace_mul_nonneg hEik_psd hrem_psd
    have hre : 0 ≤ (Eik * (((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Operator (nmax + 1)) - Eik)).trace.re :=
      (Complex.nonneg_iff.mp hnn).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    linarith
  -- Step 2: Tr(Eik) ≤ (nmax + 1) / N
  have htr2 : Eik.trace.re ≤ ((nmax + 1 : ℕ) : ℝ) / (N : ℝ) := by
    have hnn := posSemidef_trace_mul_nonneg Matrix.PosSemidef.one hrem_psd
    have hre : 0 ≤ ((1 : Operator (nmax + 1)) *
        (((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Operator (nmax + 1)) - Eik)).trace.re :=
      (Complex.nonneg_iff.mp hnn).1
    rw [Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
      Fintype.card_fin, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.natCast_re] at hre
    have hmul : (1 / (N : ℝ)) * ((nmax + 1 : ℕ) : ℝ) = ((nmax + 1 : ℕ) : ℝ) / (N : ℝ) := by ring
    linarith
  have hnorm_eq : ‖effectVector (homodynePOVM nmax N M hN P) (i, k)‖ ^ 2 = (Eik * Eik).trace.re := by
    rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
    rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbound : ‖effectVector (homodynePOVM nmax N M hN P) (i, k)‖ ^ 2 ≤
      ((nmax + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
    rw [hnorm_eq]
    calc (Eik * Eik).trace.re
        ≤ (1 / (N : ℝ)) * Eik.trace.re := htr1
      _ ≤ (1 / (N : ℝ)) * (((nmax + 1 : ℕ) : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left htr2 (by positivity)
      _ = ((nmax + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2 := by ring
  refine ⟨hbound, fun hle => ?_⟩
  have hleR : ((nmax + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  calc ‖effectVector (homodynePOVM nmax N M hN P) (i, k)‖ ^ 2
      ≤ ((nmax + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2 := hbound
    _ ≤ (N : ℝ) / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hleR (by positivity)
    _ = 1 / (N : ℝ) := by field_simp [hNpos.ne']

/-- Hilbert–Schmidt norm bound from operator norm: `‖X‖_HS² ≤ d · ‖X‖_∞²` for Hermitian `X`. -/
theorem hermitian_hs_sq_le_dim_mul_opNorm_sq {d : ℕ} (X : HermitianMat (Fin d) ℂ) :
    ‖X‖ ^ 2 ≤ (d : ℝ) * ‖X.mat‖ ^ 2 := by
  have hle : X.mat * X.mat ≤ (‖X.mat‖ ^ 2) • (1 : Operator d) := by
    have h := conjTranspose_mul_self_le_sq_norm X.mat
    rwa [X.H.eq] at h
  have hpsd : ((‖X.mat‖ ^ 2) • (1 : Operator d) - X.mat * X.mat).PosSemidef := Matrix.le_iff.mp hle
  have hnn := posSemidef_trace_mul_nonneg Matrix.PosSemidef.one hpsd
  have hre : 0 ≤ (((‖X.mat‖ ^ 2) • (1 : Operator d) - X.mat * X.mat)).trace.re := by
    have := (Complex.nonneg_iff.mp hnn).1
    rwa [Matrix.one_mul] at this
  have htr : (((‖X.mat‖ ^ 2) • (1 : Operator d) - X.mat * X.mat)).trace.re =
      (d : ℝ) * ‖X.mat‖ ^ 2 - ‖X‖ ^ 2 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.sub_re]
    have h1 : ((‖X.mat‖ ^ 2) • ((d : ℕ) : ℂ)).re = (d : ℝ) * ‖X.mat‖ ^ 2 := by
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im]
      ring
    have h2 : (X.mat * X.mat).trace.re = ‖X‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
      rfl
    rw [h1, h2]
  linarith

/-- **Repaired Theorem V.1 (`c003`, valid Eqs. (54)–(63))**: for ANY finite IC-POVM `E` on `ℂ^d`
(`d ≥ 1`), positive weights `w_α > 0`, and ANY true spectral lower bound `lmin > 0` satisfying
`lmin ‖x‖_HS² ≤ ⟪C_E x, x⟫_ℝ` for all Hermitian `x`, if `B` upper-bounds
`‖Π_α‖_HS² / (lmin² w_α²)` over all `α`, then for every Hermitian observable `X` and density `ρ`:
`var_ρ(X̂) ≤ ‖X‖_E ≤ d · ‖X‖_∞² · B`. -/
theorem repaired_theoremV1_spectral {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (w : J → ℝ) (hw : ∀ α, 0 < w α) (hic : IsIC E)
    {lmin B : ℝ} (hlmin : 0 < lmin)
    (hspec : ∀ x : HermitianMat (Fin d) ℂ, lmin * ‖x‖ ^ 2 ≤ ⟪homodyneFrameMap E w x, x⟫_ℝ)
    (hB : ∀ α : J, ‖effectVector E α‖ ^ 2 / (lmin ^ 2 * w α ^ 2) ≤ B)
    (X : HermitianMat (Fin d) ℂ) :
    shadowNorm hd E (homodyneSnapshot E w hw hic) X ≤ (d : ℝ) * ‖X.mat‖ ^ 2 * B ∧
    ∀ {ρ : Operator d} (hρ : IsDensityOperator ρ),
      obsVariance E (homodyneSnapshot E w hw hic) (densityHerm ρ hρ) X ≤
        (d : ℝ) * ‖X.mat‖ ^ 2 * B := by
  let D := homodyneSnapshot E w hw hic
  -- Step 1 (Eqs. (55)–(58)): ‖C_E⁻¹(X)‖_HS ≤ ‖X‖_HS / lmin
  let Y := weightedFrameInverse w (effectVector E) hw hic X
  have hCY : homodyneFrameMap E w Y = X :=
    LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (frame w (effectVector E)) (frame_bijective w (effectVector E) hw hic)) X
  have hY_norm : ‖Y‖ ≤ ‖X‖ / lmin := by
    have h1 : lmin * ‖Y‖ ^ 2 ≤ ⟪X, Y⟫_ℝ := by
      have := hspec Y
      rwa [hCY] at this
    have h2 : ⟪X, Y⟫_ℝ ≤ ‖X‖ * ‖Y‖ := real_inner_le_norm X Y
    have h3 : lmin * ‖Y‖ ^ 2 ≤ ‖X‖ * ‖Y‖ := le_trans h1 h2
    by_cases hY0 : ‖Y‖ = 0
    · rw [hY0]; positivity
    · have hYpos : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg Y) (Ne.symm hY0)
      rw [le_div_iff₀ hlmin]
      nlinarith
  -- Step 2 (Eq. (59)): |⟪X, D α⟫_ℝ|² ≤ d · ‖X‖_∞² · B for every α
  have hcoeff_sq (α : J) : ⟪X, D α⟫_ℝ ^ 2 ≤ (d : ℝ) * ‖X.mat‖ ^ 2 * B := by
    have hcoef : ⟪X, D α⟫_ℝ = ⟪effectVector E α, Y⟫_ℝ / w α := by
      rw [real_inner_comm]
      exact weighted_dual_coefficient w (effectVector E) hw hic α X
    have habs : |⟪X, D α⟫_ℝ| ≤ (‖X‖ / lmin) * (‖effectVector E α‖ / w α) := by
      rw [hcoef, abs_div, abs_of_pos (hw α)]
      calc |⟪effectVector E α, Y⟫_ℝ| / w α
          ≤ (‖effectVector E α‖ * ‖Y‖) / w α :=
            div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (hw α).le
        _ ≤ (‖effectVector E α‖ * (‖X‖ / lmin)) / w α :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hY_norm (norm_nonneg _)) (hw α).le
        _ = (‖X‖ / lmin) * (‖effectVector E α‖ / w α) := by ring
    have hsq : ⟪X, D α⟫_ℝ ^ 2 ≤ ‖X‖ ^ 2 * (‖effectVector E α‖ ^ 2 / (lmin ^ 2 * w α ^ 2)) := by
      calc ⟪X, D α⟫_ℝ ^ 2 = |⟪X, D α⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ ((‖X‖ / lmin) * (‖effectVector E α‖ / w α)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ‖X‖ ^ 2 * (‖effectVector E α‖ ^ 2 / (lmin ^ 2 * w α ^ 2)) := by ring
    calc ⟪X, D α⟫_ℝ ^ 2
        ≤ ‖X‖ ^ 2 * (‖effectVector E α‖ ^ 2 / (lmin ^ 2 * w α ^ 2)) := hsq
      _ ≤ ‖X‖ ^ 2 * B := mul_le_mul_of_nonneg_left (hB α) (sq_nonneg _)
      _ ≤ ((d : ℝ) * ‖X.mat‖ ^ 2) * B := by
          have hBnn : 0 ≤ B := le_trans (by positivity) (hB α)
          exact mul_le_mul_of_nonneg_right (hermitian_hs_sq_le_dim_mul_opNorm_sq X) hBnn
  -- Step 3 (Eqs. (60)–(63)): C • I - varOp E D X = ∑ (C - |⟪X, D α⟫|²) • Π_α ≥ 0
  let C : ℝ := (d : ℝ) * ‖X.mat‖ ^ 2 * B
  have hloew : ((C : ℂ) • (1 : Operator d) - (varOp E D X).mat).PosSemidef := by
    have hdecomp : (C : ℂ) • (1 : Operator d) - (varOp E D X).mat =
        ∑ α : J, (C - ⟪X, D α⟫_ℝ ^ 2) • E.effect α := by
      have hvar_mat : (varOp E D X).mat = ∑ α : J, (⟪X, D α⟫_ℝ ^ 2) • E.effect α := by
        unfold varOp
        rw [hermitianMat_sum_mat]
        refine Finset.sum_congr rfl fun α _ => rfl
      rw [hvar_mat, ← E.effect_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ext i j; simp [Complex.real_smul, sub_mul]
    rw [hdecomp]
    exact posSemidef_finset_sum _ _ fun α _ =>
      (E.effect_posSemidef α).smul (sub_nonneg.mpr (hcoeff_sq α))
  have hshad : shadowNorm hd E D X ≤ C := shadowNorm_le_of_loewner hd E D X hloew
  refine ⟨hshad, fun hρ => ?_⟩
  have hdual : IsDualFrame (effectVector E) D := fun x =>
    weighted_dual_reconstruct w (effectVector E) hw hic x
  rw [← povmRecordLaw_variance_eq E D hdual hρ X]
  exact le_trans (variance_le_shadowNorm hd E D hdual hρ X) hshad

/-- **Conditional Recovery of Theorem V.1 Eq. (49) (`c003`)**:
under the explicit spectral-floor hypothesis `∀ x, (1 / (N L)) ‖x‖_HS² ≤ ⟪C_E x, x⟫_ℝ`, equal bin
weights `w_i = L / M` (`L > 0`), and `N ≥ n_max + 1`, the shadow norm and variance satisfy
`var_ρ(X̂) ≤ ‖X‖_E ≤ N (n_max + 1) M² ‖X‖_∞²`. -/
theorem conditional_theoremV1_equalWidth {nmax N M : ℕ} (hN : nmax + 1 ≤ N)
    (P : RealLinePartition M) {L : ℝ} (hL : 0 < L)
    (hic : IsIC (homodynePOVM nmax N M (by omega) P))
    (hspec : ∀ x : HermitianMat (Fin (nmax + 1)) ℂ,
      (1 / ((N : ℝ) * L)) * ‖x‖ ^ 2 ≤
        ⟪homodyneFrameMap (homodynePOVM nmax N M (by omega) P) (fun _ => L / (M : ℝ)) x, x⟫_ℝ)
    (X : HermitianMat (Fin (nmax + 1)) ℂ) :
    let w : Fin M × Fin N → ℝ := fun _ => L / (M : ℝ)
    let hw : ∀ α, 0 < w α := fun _ => div_pos hL (by exact_mod_cast P.pos)
    shadowNorm (Nat.succ_pos nmax) (homodynePOVM nmax N M (by omega) P)
        (homodyneSnapshot (homodynePOVM nmax N M (by omega) P) w hw hic) X ≤
      (N : ℝ) * ((nmax + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 * ‖X.mat‖ ^ 2 ∧
    ∀ {ρ : Operator (nmax + 1)} (hρ : IsDensityOperator ρ),
      obsVariance (homodynePOVM nmax N M (by omega) P)
          (homodyneSnapshot (homodynePOVM nmax N M (by omega) P) w hw hic)
          (densityHerm ρ hρ) X ≤
        (N : ℝ) * ((nmax + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 * ‖X.mat‖ ^ 2 := by
  intro w hw
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast P.pos
  have hrep := repaired_theoremV1_spectral (Nat.succ_pos nmax)
    (homodynePOVM nmax N M (by omega) P) w hw hic
    (lmin := 1 / ((N : ℝ) * L)) (B := (N : ℝ) * (M : ℝ) ^ 2)
    (by positivity) hspec (fun ⟨i, k⟩ => ?_) X
  · have heq : ((nmax + 1 : ℕ) : ℝ) * ‖X.mat‖ ^ 2 * ((N : ℝ) * (M : ℝ) ^ 2) =
        (N : ℝ) * ((nmax + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 * ‖X.mat‖ ^ 2 := by ring
    rw [heq] at hrep
    exact hrep
  · have hhs := (effect_hs_sq_le_inv_N (by omega) P i k).2 hN
    calc ‖effectVector (homodynePOVM nmax N M (by omega) P) (i, k)‖ ^ 2 /
          ((1 / ((N : ℝ) * L)) ^ 2 * (L / (M : ℝ)) ^ 2)
        ≤ (1 / (N : ℝ)) / ((1 / ((N : ℝ) * L)) ^ 2 * (L / (M : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_right hhs (by positivity)
      _ = (N : ℝ) * (M : ℝ) ^ 2 := by
          field_simp [hNpos.ne', hL.ne', hMpos.ne']

/-- Conditional `O(n_max^4)` scaling (p. 9): at `N = 2 n_max + 1` and `M = n_max + 1` (`n_max ≥ 1`),
`N (n_max + 1) M² ≤ 24 n_max^4`. -/
theorem conditional_asymptotic_O_nmax4 {nmax : ℕ} (hn : 1 ≤ nmax) :
    ((2 * nmax + 1 : ℕ) : ℝ) * ((nmax + 1 : ℕ) : ℝ) * ((nmax + 1 : ℕ) : ℝ) ^ 2 ≤
      24 * (nmax : ℝ) ^ 4 := by
  have hnR : (1 : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hn
  push_cast
  have h1 : (2 * (nmax : ℝ) + 1) ≤ 3 * (nmax : ℝ) := by linarith
  have h2 : ((nmax : ℝ) + 1) ≤ 2 * (nmax : ℝ) := by linarith
  have h12 : (2 * (nmax : ℝ) + 1) * ((nmax : ℝ) + 1) ≤ (3 * (nmax : ℝ)) * (2 * (nmax : ℝ)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsq : ((nmax : ℝ) + 1) ^ 2 ≤ (2 * (nmax : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  calc (2 * (nmax : ℝ) + 1) * ((nmax : ℝ) + 1) * ((nmax : ℝ) + 1) ^ 2
      ≤ ((3 * (nmax : ℝ)) * (2 * (nmax : ℝ))) * (2 * (nmax : ℝ)) ^ 2 :=
        mul_le_mul h12 hsq (by positivity) (by positivity)
    _ = 24 * (nmax : ℝ) ^ 4 := by ring

/-- **Asymptotic comparison against `[13] CvShadowPrec22` (p. 9, `c003`)**:
`n_max^4 / (n_max^{13/3} log n_max) → 0` as `n_max → ∞`. -/
theorem asymptotic_nmax4_beats_nmax13over3_log :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ (4 : ℝ)) / ((n : ℝ) ^ ((13 : ℝ) / 3) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hnat : Tendsto (fun n : ℕ => ((n : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hnat
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he3 : Real.exp 1 ≤ (n : ℝ) := le_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le hn3
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he3
  have hdiv : ((n : ℝ) ^ (4 : ℝ)) / ((n : ℝ) ^ ((13 : ℝ) / 3) * Real.log (n : ℝ)) =
      ((n : ℝ) ^ (-(1 / 3 : ℝ))) / Real.log (n : ℝ) := by
    rw [div_mul_eq_div_div, ← Real.rpow_sub hnpos]
    norm_num
  rw [Real.norm_eq_abs, hdiv, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hnpos.le _) (by linarith))]
  exact div_le_self (Real.rpow_nonneg hnpos.le _) hlog1

/-! ## Section 3: Multi-Mode Homodyne Shadow Estimation (`c004`, §VI Eqs. (66)–(69)) -/

/-- Multi-mode product POVM element `Π_o = ⊗_{j : Fin S} Π_{j, o_j}` (Eq. (66)). -/
def multiModeEffect {S : ℕ} {d : Fin S → ℕ} {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j)) (o : ∀ j, J j) :
    Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ :=
  productMatrix fun j => (E j).effect (o j)

/-- Multi-mode tensor-product classical shadow snapshot `ρ̂_o = ⊗_{j : Fin S} ρ̂_{j, o_j}` (Eq. (67)). -/
def multiModeSnapshot {S : ℕ} {d : Fin S → ℕ} {J : Fin S → Type}
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ) (o : ∀ j, J j) :
    Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ :=
  productMatrix fun j => (D j (o j)).mat

/-- Multi-mode joint Born probability distribution over `∀ j, J j` (Eq. (66)). -/
def multiModeBornDist {S : ℕ} {d : Fin S → ℕ} {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (ρ : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    FinDist (∀ j, J j) :=
  multimodeBornDist ρ hρ_psd hρ_tr
    (fun j o => (E j).effect o) (fun j o => (E j).effect_posSemidef o) (fun j => (E j).effect_sum)

/-- Helper: local dual frame condition implies exact complex-matrix entrywise completeness
`∑_o (Π_o)_{b, a} (D_o)_{x, y} = δ_{a, x} δ_{b, y}` for all complex matrices. -/
private theorem isDualFrame_complex_matrix {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    (M : Operator d) :
    (∑ α : J, (M * E.effect α).trace • (D α).mat) = M := by
  -- Decompose M = H₁ + i H₂ into Hermitian parts
  let H1 : HermitianMat (Fin d) ℂ :=
    ⟨((1 / 2 : ℝ) : ℂ) • (M + Mᴴ), by
      change (((1 / 2 : ℝ) : ℂ) • (M + Mᴴ))ᴴ = ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Complex.star_def, map_mul, map_add, Complex.conj_ofReal, starRingEnd_self_apply]
      ring⟩
  let H2 : HermitianMat (Fin d) ℂ :=
    ⟨((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (M - Mᴴ)), by
      change (((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (M - Mᴴ)))ᴴ =
        ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (M - Mᴴ))
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Complex.star_def, map_mul, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I,
        starRingEnd_self_apply]
      ring⟩
  have hM_eq : M = H1.mat + Complex.I • H2.mat := by
    ext i j
    change M i j = ((1 / 2 : ℝ) : ℂ) * (M i j + star (M j i)) +
      Complex.I * (((1 / 2 : ℝ) : ℂ) * (-Complex.I * (M i j - star (M j i))))
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination ((1 / 2 : ℂ) * (M i j - star (M j i))) * hI2
  have hHerm_rec (H : HermitianMat (Fin d) ℂ) :
      (∑ α : J, (H.mat * E.effect α).trace • (D α).mat) = H.mat := by
    have hrec : (∑ α : J, (⟪effectVector E α, H⟫_ℝ : ℝ) • (D α).mat) = H.mat := by
      have h := congrArg HermitianMat.mat (hD H)
      rw [hermitianMat_sum_mat] at h
      simpa only [HermitianMat.mat_smul] using h
    calc (∑ α : J, (H.mat * E.effect α).trace • (D α).mat)
        = ∑ α : J, (⟪effectVector E α, H⟫_ℝ : ℝ) • (D α).mat := by
          refine Finset.sum_congr rfl fun α _ => ?_
          have htr_real : (H.mat * E.effect α).trace = ((⟪effectVector E α, H⟫_ℝ : ℝ) : ℂ) := by
            rw [HermitianMat.inner_eq_re_trace]
            change (H.mat * E.effect α).trace = (((E.effect α * H.mat).trace.re : ℝ) : ℂ)
            rw [Matrix.trace_mul_comm (E.effect α) H.mat]
            have hconj : star (H.mat * E.effect α).trace = (H.mat * E.effect α).trace := by
              calc star (H.mat * E.effect α).trace
                  = ((H.mat * E.effect α)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
                _ = ((E.effect α)ᴴ * H.matᴴ).trace := by rw [Matrix.conjTranspose_mul]
                _ = (E.effect α * H.mat).trace := by rw [(E.effect_isHermitian α).eq, H.H.eq]
                _ = (H.mat * E.effect α).trace := Matrix.trace_mul_comm _ _
            have him : (H.mat * E.effect α).trace.im = 0 := by
              have := congrArg Complex.im hconj
              simp only [Complex.star_def, Complex.conj_im] at this
              linarith
            exact Complex.ext rfl (by simp [him])
          rw [htr_real]
          ext i j; simp [Complex.real_smul]
      _ = H.mat := hrec
  rw [hM_eq]
  simp_rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, add_smul,
    smul_eq_mul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  rw [hHerm_rec H1, hHerm_rec H2]

/-- **Equation (67) (`c004`)**: exact multi-mode snapshot unbiasedness
`𝔼[⊗_j ρ̂_{j, o_j}] = ρ` for EVERY (arbitrary, possibly entangled!) multi-mode density operator `ρ`. -/
theorem multiMode_snapshot_unbiased {S : ℕ} {d : Fin S → ℕ} {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (hD : ∀ j, IsDualFrame (effectVector (E j)) (D j))
    (ρ : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    (∑ o : ∀ j, J j, (multiModeBornDist E ρ hρ_psd hρ_tr).prob o • multiModeSnapshot D o) = ρ := by
  have hjoint_psd : ∀ o : ∀ j, J j, (multiModeEffect E o).PosSemidef :=
    (product_effects_form_povm (fun j o => (E j).effect o)
      (fun j o => (E j).effect_posSemidef o) (fun j => (E j).effect_sum)).1
  have hreal := born_real_smul_eq_shadowMean ρ hρ_psd
    (multiModeEffect E) (multiModeSnapshot D) hjoint_psd
  change (∑ o : ∀ j, J j,
      (Matrix.trace (ρ * multiModeEffect E o)).re • multiModeSnapshot D o) = ρ
  rw [hreal]
  -- Entrywise check using local completeness on matrix units
  have hunit (j : Fin S) (u v x y : Fin (d j)) :
      (∑ α : J j, (E j).effect α v u * (D j α).mat x y) =
        if u = x ∧ v = y then 1 else 0 := by
    let Euv : Operator (d j) := Matrix.single u v (1 : ℂ)
    have hrec := congrArg (fun M : Operator (d j) => M x y)
      (isDualFrame_complex_matrix (E j) (D j) (hD j) Euv)
    have htr (α : J j) : (Euv * (E j).effect α).trace = (E j).effect α v u := by
      simp only [Euv, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, htr] at hrec
    rw [hrec]
    simp [Euv, Matrix.single_apply]
  ext x y
  simp only [shadowMean, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, multiModeEffect,
    multiModeSnapshot, Matrix.trace, Matrix.diag, Matrix.mul_apply, productMatrix]
  calc ∑ o : ∀ j, J j,
        (∑ u : ∀ j, Fin (d j), ∑ v : ∀ j, Fin (d j), ρ u v * ∏ j, (E j).effect (o j) (v j) (u j)) *
          ∏ j, (D j (o j)).mat (x j) (y j)
      = ∑ u : ∀ j, Fin (d j), ∑ v : ∀ j, Fin (d j), ρ u v *
          ∑ o : ∀ j, J j, ∏ j, ((E j).effect (o j) (v j) (u j) * (D j (o j)).mat (x j) (y j)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.prod_mul_distrib, mul_assoc]
    _ = ∑ u : ∀ j, Fin (d j), ∑ v : ∀ j, Fin (d j), ρ u v *
          ∏ j, (if u j = x j ∧ v j = y j then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          congr 1
          rw [(Fintype.prod_sum fun j α => (E j).effect α (v j) (u j) * (D j α).mat (x j) (y j)).symm]
          refine Finset.prod_congr rfl fun j _ => hunit j (u j) (v j) (x j) (y j)
    _ = ρ x y := by
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single y]
            · simp
            · intro v _ hvy
              have ⟨j, hj⟩ : ∃ j, v j ≠ y j := Function.ne_iff.mp hvy
              have h0 : (∏ j, if x j = x j ∧ v j = y j then (1 : ℂ) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
              rw [h0, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro u _ hux
            refine Finset.sum_eq_zero fun v _ => ?_
            have ⟨j, hj⟩ : ∃ j, u j ≠ x j := Function.ne_iff.mp hux
            have h0 : (∏ j, if u j = x j ∧ v j = y j then (1 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
            rw [h0, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Multi-mode variance operator `X̃_multi = ∑_o (∏_j ⟪X_j, ρ̂_{j, o_j}⟫)² (⊗_j Π_{j, o_j})` (Eq. (68)). -/
def multiModeVarOp {S : ℕ} {d : Fin S → ℕ} {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (X : ∀ j, HermitianMat (Fin (d j)) ℂ) :
    Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ :=
  ∑ o : ∀ j, J j, (∏ j, ⟪X j, D j (o j)⟫_ℝ ^ 2) • multiModeEffect E o

/-- Exact factorization of the multi-mode variance operator: `X̃_multi = ⊗_j X̃_j` (Eq. (68)). -/
theorem multiModeVarOp_eq_product {S : ℕ} {d : Fin S → ℕ} {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (X : ∀ j, HermitianMat (Fin (d j)) ℂ) :
    multiModeVarOp E D X = productMatrix fun j => (varOp (E j) (D j) (X j)).mat := by
  unfold multiModeVarOp multiModeEffect
  have hsmul (o : ∀ j, J j) :
      (∏ j, ⟪X j, D j (o j)⟫_ℝ ^ 2) • productMatrix (fun j => (E j).effect (o j)) =
        productMatrix fun j => (⟪X j, D j (o j)⟫_ℝ ^ 2) • (E j).effect (o j) := by
    ext x y
    simp only [Matrix.smul_apply, productMatrix, Complex.real_smul, Complex.ofReal_prod,
      Finset.prod_mul_distrib]
  simp_rw [hsmul]
  rw [productMatrix_sum (fun j α => (⟪X j, D j α⟫_ℝ ^ 2) • (E j).effect α)]
  congr 1; funext j
  unfold varOp
  rw [hermitianMat_sum_mat]
  refine Finset.sum_congr rfl fun α _ => rfl

private theorem varOp_le_shadowNorm_smul_one {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (X : HermitianMat (Fin d) ℂ) :
    (varOp E D X).mat ≤ shadowNorm hd E D X • (1 : Operator d) := by
  have hcf : varOp E D X ≤ shadowNorm hd E D X • (1 : HermitianMat (Fin d) ℂ) := by
    rw [← sub_nonneg]
    have heq : shadowNorm hd E D X • (1 : HermitianMat (Fin d) ℂ) - varOp E D X =
        (varOp E D X).cfc (fun y : ℝ => shadowNorm hd E D X - y) := by
      rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_id']
    rw [heq, HermitianMat.cfc_nonneg_iff]
    intro i
    exact sub_nonneg.mpr (Finset.le_sup' (varOp E D X).H.eigenvalues (Finset.mem_univ i))
  apply Matrix.le_iff.mpr
  have h := HermitianMat.le_iff.mp hcf
  simpa only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one] using h

/-- **Equation (68) (`c004`)**: exact multi-mode shadow-norm factorization
`‖X̃_multi‖_∞ = ∏_{j : Fin S} ‖X_j‖_{E, j}` and variance bound
`var_ρ(X̂) ≤ ∏_{j : Fin S} ‖X_j‖_{E, j}` for EVERY (possibly entangled) multi-mode state `ρ`. -/
theorem multiMode_shadowNorm_eq_prod {S : ℕ} {d : Fin S → ℕ} (hd : ∀ j, 1 ≤ d j)
    {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (X : ∀ j, HermitianMat (Fin (d j)) ℂ) :
    ‖multiModeVarOp E D X‖ = ∏ j, shadowNorm (hd j) (E j) (D j) (X j) := by
  have hprod_eq := multiModeVarOp_eq_product E D X
  have hpsd_multi : (multiModeVarOp E D X).PosSemidef := by
    rw [hprod_eq]
    exact productMatrix_psd _ fun j => varOp_posSemidef (E j) (D j) (X j)
  have hle_loew : multiModeVarOp E D X ≤
      (∏ j, shadowNorm (hd j) (E j) (D j) (X j)) •
        (1 : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ) := by
    rw [hprod_eq]
    exact productMatrix_posSemidef_le _ _
      (fun j => varOp_posSemidef (E j) (D j) (X j))
      (fun j => shadowNorm_nonneg (hd j) (E j) (D j) (X j))
      (fun j => varOp_le_shadowNorm_smul_one (hd j) (E j) (D j) (X j))
  have hupper : ‖multiModeVarOp E D X‖ ≤ ∏ j, shadowNorm (hd j) (E j) (D j) (X j) :=
    opNorm_le_of_posSemidef_le_smul_one _ hpsd_multi
      (Finset.prod_nonneg fun j _ => shadowNorm_nonneg (hd j) (E j) (D j) (X j)) hle_loew
  -- Lower bound via tensor product of top eigenvectors
  have hlower : ∏ j, shadowNorm (hd j) (E j) (D j) (X j) ≤ ‖multiModeVarOp E D X‖ := by
    have hmax (j : Fin S) : ∃ k : Fin (d j),
        (varOp (E j) (D j) (X j)).H.eigenvalues k = shadowNorm (hd j) (E j) (D j) (X j) := by
      rcases Finset.exists_mem_eq_sup' (⟨⟨0, hd j⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin (d j))).Nonempty)
        (varOp (E j) (D j) (X j)).H.eigenvalues with ⟨k, _, hk⟩
      exact ⟨k, hk.symm⟩
    choose kmax hkmax using hmax
    let vj (j : Fin S) : Fin (d j) → ℂ := (varOp (E j) (D j) (X j)).H.eigenvectorBasis (kmax j)
    let v : (∀ j, Fin (d j)) → ℂ := fun x => ∏ j, vj j (x j)
    have hvj_norm (j : Fin S) : star (vj j) ⬝ᵥ vj j = 1 := by
      have horth := (varOp (E j) (D j) (X j)).H.eigenvectorBasis.orthonormal.1 (kmax j)
      rw [EuclideanSpace.norm_eq] at horth
      have hsq : ∑ i : Fin (d j), ‖vj j i‖ ^ 2 = 1 := by
        have h1 : (Real.sqrt (∑ i : Fin (d j), ‖vj j i‖ ^ 2)) ^ 2 = 1 ^ 2 := by rw [horth]
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h1
      have hdot : star (vj j) ⬝ᵥ vj j = ((∑ i : Fin (d j), ‖vj j i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
      rw [hdot, hsq, Complex.ofReal_one]
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 : star v ⬝ᵥ v = ∏ j, (star (vj j) ⬝ᵥ vj j) := by
        simp only [dotProduct, Pi.star_apply, v, star_prod, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun j a => star (vj j a) * vj j a).symm
      rw [h1]
      simp [hvj_norm]
    have hv_eig : (multiModeVarOp E D X).mulVec v =
        ((∏ j, shadowNorm (hd j) (E j) (D j) (X j) : ℝ) : ℂ) • v := by
      rw [hprod_eq]
      ext x
      simp only [Matrix.mulVec, dotProduct, productMatrix, Pi.smul_apply, smul_eq_mul, v,
        Complex.ofReal_prod]
      have hfac : (∑ y : ∀ j, Fin (d j), (∏ j, (varOp (E j) (D j) (X j)).mat (x j) (y j)) *
            ∏ j, vj j (y j)) =
          ∏ j, ∑ a : Fin (d j), (varOp (E j) (D j) (X j)).mat (x j) a * vj j a := by
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun j a => (varOp (E j) (D j) (X j)).mat (x j) a * vj j a).symm
      rw [hfac, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have heig := congrFun ((varOp (E j) (D j) (X j)).H.mulVec_eigenvectorBasis (kmax j)) (x j)
      simpa [Matrix.mulVec, dotProduct, vj, hkmax j] using heig
    have hle_norm : multiModeVarOp E D X ≤
        ‖multiModeVarOp E D X‖ • (1 : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ) :=
      hermitian_le_opNorm_smul_one_gen _ hpsd_multi.1
    have hdiff_psd := Matrix.le_iff.mp hle_norm
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff_psd).2 v
    have heval :
        star v ⬝ᵥ ((‖multiModeVarOp E D X‖ •
            (1 : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ) - multiModeVarOp E D X).mulVec v) =
          ((‖multiModeVarOp E D X‖ - ∏ j, shadowNorm (hd j) (E j) (D j) (X j) : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
      simp [Complex.real_smul]
    rw [heval] at hnn
    linarith [Complex.zero_le_real.mp hnn]
  exact le_antisymm hupper hlower

/-- **Multi-mode variance bound (Eq. (68), `c004`)**: for ANY multi-mode density state `ρ`,
the single-shot variance of the product estimator `X̂(o) = ∏_j ⟪X_j, ρ̂_{j, o_j}⟫` is bounded by
`∏_j ‖X_j‖_{E, j}`. -/
theorem multiMode_variance_le_prod {S : ℕ} {d : Fin S → ℕ} (hd : ∀ j, 1 ≤ d j)
    {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (X : ∀ j, HermitianMat (Fin (d j)) ℂ)
    (ρ : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    (multiModeBornDist E ρ hρ_psd hρ_tr).variance (fun o => ∏ j, ⟪X j, D j (o j)⟫_ℝ) ≤
      ∏ j, shadowNorm (hd j) (E j) (D j) (X j) := by
  classical
  let p := multiModeBornDist E ρ hρ_psd hρ_tr
  have hvar_le_sq : p.variance (fun o => ∏ j, ⟪X j, D j (o j)⟫_ℝ) ≤
      p.expect (fun o => (∏ j, ⟪X j, D j (o j)⟫_ℝ) ^ 2) := by
    rw [FinDist.variance_eq_expect_sq_sub]
    linarith [sq_nonneg (p.expect fun o => ∏ j, ⟪X j, D j (o j)⟫_ℝ)]
  have hexp_eq : p.expect (fun o => (∏ j, ⟪X j, D j (o j)⟫_ℝ) ^ 2) =
      (Matrix.trace (ρ * multiModeVarOp E D X)).re := by
    calc p.expect (fun o => (∏ j, ⟪X j, D j (o j)⟫_ℝ) ^ 2)
        = ∑ o : ∀ j, J j, (Matrix.trace (ρ * multiModeEffect E o)).re *
            (∏ j, ⟪X j, D j (o j)⟫_ℝ) ^ 2 := rfl
      _ = ∑ o : ∀ j, J j, (Matrix.trace (ρ * ((∏ j, ⟪X j, D j (o j)⟫_ℝ ^ 2) •
            multiModeEffect E o))).re := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, Finset.prod_pow, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
      _ = (Matrix.trace (ρ * multiModeVarOp E D X)).re := by
          unfold multiModeVarOp
          rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hle_loew : multiModeVarOp E D X ≤
      (∏ j, shadowNorm (hd j) (E j) (D j) (X j)) •
        (1 : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ) := by
    rw [multiModeVarOp_eq_product]
    exact productMatrix_posSemidef_le _ _
      (fun j => varOp_posSemidef (E j) (D j) (X j))
      (fun j => shadowNorm_nonneg (hd j) (E j) (D j) (X j))
      (fun j => varOp_le_shadowNorm_smul_one (hd j) (E j) (D j) (X j))
  have htr_le : (Matrix.trace (ρ * multiModeVarOp E D X)).re ≤
      ∏ j, shadowNorm (hd j) (E j) (D j) (X j) := by
    have hnn := posSemidef_trace_mul_nonneg hρ_psd (Matrix.le_iff.mp hle_loew)
    have hre := (Complex.nonneg_iff.mp hnn).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      hρ_tr, Complex.sub_re] at hre
    have h1 : ((∏ j, shadowNorm (hd j) (E j) (D j) (X j)) • (1 : ℂ)).re =
        ∏ j, shadowNorm (hd j) (E j) (D j) (X j) := by
      rw [Complex.real_smul, mul_one, Complex.ofReal_re]
    linarith
  exact le_trans hvar_le_sq (hexp_eq ▸ htr_le)

/-- **Local `k`-mode marginalized estimator (`c004`, §VI p. 10 Eq. (69))**:
for any subset of active modes `V ⊆ Fin S` and observable `X_V = (⊗_{j ∈ V} X_j) ⊗ (⊗_{j ∉ V} I_j)`,
the marginalized estimator `f_V(o) = ∏_{j ∈ V} ⟪X_j, ρ̂_{j, o_j}⟫` is ALWAYS unbiased and has
variance bounded by `∏_{j ∈ V} ‖X_j‖_{E, j}` — strictly independent of total mode count `S`
and valid for ANY dual frames (even when `Tr(ρ̂_j) ≠ 1` on asymmetric bins). -/
theorem multiMode_local_marginalized_unbiased_and_var {S : ℕ} {d : Fin S → ℕ} (hd : ∀ j, 1 ≤ d j)
    {J : Fin S → Type} [∀ j, Fintype (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (hD : ∀ j, IsDualFrame (effectVector (E j)) (D j))
    (V : Finset (Fin S)) (X : ∀ j, HermitianMat (Fin (d j)) ℂ)
    (ρ : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    let X_loc : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ :=
      productMatrix fun j => if j ∈ V then (X j).mat else (1 : Operator (d j))
    let f_V : (∀ j, J j) → ℝ := fun o => ∏ j ∈ V, ⟪X j, D j (o j)⟫_ℝ
    (multiModeBornDist E ρ hρ_psd hρ_tr).expect f_V = (Matrix.trace (ρ * X_loc)).re ∧
    (multiModeBornDist E ρ hρ_psd hρ_tr).variance f_V ≤
      ∏ j ∈ V, shadowNorm (hd j) (E j) (D j) (X j) := by
  intro X_loc f_V
  classical
  let p := multiModeBornDist E ρ hρ_psd hρ_tr
  -- Unbiasedness: ∑_o p(o) f_V(o) = Re Tr(ρ X_loc)
  have hexp : p.expect f_V = (Matrix.trace (ρ * X_loc)).re := by
    have hcoeff (j : Fin S) :
        (∑ α : J j, (if j ∈ V then (⟪X j, D j α⟫_ℝ : ℂ) else 1) • (E j).effect α) =
          if j ∈ V then (X j).mat else (1 : Operator (d j)) := by
      by_cases hj : j ∈ V
      · simp only [hj, ↓reduceIte]
        have hrec := congrArg HermitianMat.mat ((isDualFrame_iff_adjoint (effectVector (E j)) (D j)).mp (hD j) (X j))
        rw [hermitianMat_sum_mat] at hrec
        rw [← hrec]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [HermitianMat.mat_smul]
        change (⟪X j, D j α⟫_ℝ : ℂ) • (E j).effect α = ⟪D j α, X j⟫_ℝ • (E j).effect α
        ext a b; simp [Complex.real_smul, real_inner_comm]
      · simp only [hj, ↓reduceIte, one_smul]
        exact (E j).effect_sum
    have hsum_op :
        (∑ o : ∀ j, J j, (f_V o : ℂ) • multiModeEffect E o) = X_loc := by
      have hterm (o : ∀ j, J j) :
          (f_V o : ℂ) • multiModeEffect E o =
            productMatrix fun j => (if j ∈ V then (⟪X j, D j (o j)⟫_ℝ : ℂ) else 1) • (E j).effect (o j) := by
        rw [product_matrix_smul]
        congr 1
        dsimp only [f_V]
        rw [Complex.ofReal_prod]
        have hite := Finset.prod_ite_mem (Finset.univ : Finset (Fin S)) V
          (fun j => (⟪X j, D j (o j)⟫_ℝ : ℂ))
        simpa only [Finset.univ_inter] using hite.symm
      simp_rw [hterm]
      rw [productMatrix_sum (fun j α => (if j ∈ V then (⟪X j, D j α⟫_ℝ : ℂ) else 1) • (E j).effect α)]
      congr 1; funext j; exact hcoeff j
    calc p.expect f_V
        = ∑ o : ∀ j, J j, (Matrix.trace (ρ * multiModeEffect E o)).re * f_V o := rfl
      _ = ∑ o : ∀ j, J j, (Matrix.trace (ρ * ((f_V o : ℂ) • multiModeEffect E o))).re := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
      _ = (Matrix.trace (ρ * ∑ o : ∀ j, J j, (f_V o : ℂ) • multiModeEffect E o)).re := by
          rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      _ = (Matrix.trace (ρ * X_loc)).re := by rw [hsum_op]
  -- Variance bound: Var(f_V) ≤ ∏_{j ∈ V} ‖X_j‖_{E, j}
  have hvar : p.variance f_V ≤ ∏ j ∈ V, shadowNorm (hd j) (E j) (D j) (X j) := by
    let Bmat : ∀ j, Operator (d j) := fun j =>
      if j ∈ V then (varOp (E j) (D j) (X j)).mat else (1 : Operator (d j))
    let c : Fin S → ℝ := fun j =>
      if j ∈ V then shadowNorm (hd j) (E j) (D j) (X j) else 1
    have hvarOp_V :
        (∑ o : ∀ j, J j, (f_V o ^ 2) • multiModeEffect E o) = productMatrix Bmat := by
      have hterm (o : ∀ j, J j) :
          (f_V o ^ 2) • multiModeEffect E o =
            productMatrix fun j => (if j ∈ V then ⟪X j, D j (o j)⟫_ℝ ^ 2 else 1) • (E j).effect (o j) := by
        have hsq : f_V o ^ 2 = ∏ j : Fin S, (if j ∈ V then ⟪X j, D j (o j)⟫_ℝ ^ 2 else 1) := by
          dsimp only [f_V]
          rw [← Finset.prod_pow]
          have hite := Finset.prod_ite_mem (Finset.univ : Finset (Fin S)) V
            (fun j => ⟪X j, D j (o j)⟫_ℝ ^ 2)
          simpa only [Finset.univ_inter] using hite.symm
        rw [hsq]
        ext x y
        simp only [Matrix.smul_apply, multiModeEffect, productMatrix, Complex.real_smul,
          Complex.ofReal_prod, Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [productMatrix_sum (fun j α => (if j ∈ V then ⟪X j, D j α⟫_ℝ ^ 2 else 1) • (E j).effect α)]
      congr 1; funext j
      by_cases hj : j ∈ V
      · simp only [Bmat, hj, ↓reduceIte]
        unfold varOp
        rw [hermitianMat_sum_mat]
        refine Finset.sum_congr rfl fun α _ => rfl
      · simp [Bmat, hj, (E j).effect_sum]
    have hle_loew : productMatrix Bmat ≤
        (∏ j, c j) • (1 : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ) := by
      refine productMatrix_posSemidef_le Bmat c
        (fun j => by by_cases hj : j ∈ V <;> simp [Bmat, hj, varOp_posSemidef, Matrix.PosSemidef.one])
        (fun j => by by_cases hj : j ∈ V <;> simp [c, hj, shadowNorm_nonneg])
        (fun j => ?_)
      by_cases hj : j ∈ V
      · simp only [Bmat, c, hj, ↓reduceIte]
        exact varOp_le_shadowNorm_smul_one (hd j) (E j) (D j) (X j)
      · simp [Bmat, c, hj]
    have hc_prod : (∏ j : Fin S, c j) = ∏ j ∈ V, shadowNorm (hd j) (E j) (D j) (X j) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ V)]
      have h1 : Finset.univ.filter (fun j => j ∈ V) = V := by ext j; simp
      have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬j ∈ V), c j = 1 :=
        Finset.prod_eq_one fun j hj => by simp [c, (Finset.mem_filter.mp hj).2]
      rw [h1, h2, mul_one]
      exact Finset.prod_congr rfl fun j hj => by simp [c, hj]
    have hvar_le_sq : p.variance f_V ≤ p.expect (fun o => f_V o ^ 2) := by
      rw [FinDist.variance_eq_expect_sq_sub]
      linarith [sq_nonneg (p.expect f_V)]
    have hexp_sq : p.expect (fun o => f_V o ^ 2) = (Matrix.trace (ρ * productMatrix Bmat)).re := by
      rw [← hvarOp_V]
      calc p.expect (fun o => f_V o ^ 2)
          = ∑ o : ∀ j, J j, (Matrix.trace (ρ * multiModeEffect E o)).re * (f_V o ^ 2) := rfl
        _ = ∑ o : ∀ j, J j, (Matrix.trace (ρ * ((f_V o ^ 2) • multiModeEffect E o))).re := by
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
        _ = (Matrix.trace (ρ * ∑ o : ∀ j, J j, (f_V o ^ 2) • multiModeEffect E o)).re := by
            rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have htr_le : (Matrix.trace (ρ * productMatrix Bmat)).re ≤ ∏ j, c j := by
      have hnn := posSemidef_trace_mul_nonneg hρ_psd (Matrix.le_iff.mp hle_loew)
      have hre := (Complex.nonneg_iff.mp hnn).1
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        hρ_tr, Complex.sub_re] at hre
      have h1 : ((∏ j, c j) • (1 : ℂ)).re = ∏ j, c j := by
        rw [Complex.real_smul, mul_one, Complex.ofReal_re]
      linarith
    exact le_trans hvar_le_sq (hexp_sq ▸ (hc_prod ▸ htr_le))
  exact ⟨hexp, hvar⟩

/-- **Trace-preserving dual identity shadow norm (`c004`, §VI p. 10)**:
whenever every snapshot `D α` has unit trace `Tr(D α) = 1`, `varOp E D I = I` and therefore
`‖I‖_E = 1`, so full-tensor shadow norms on `k`-local observables reduce automatically to
`∏_{j ∈ V} ‖X_j‖_{E, j}` without marginalization. -/
theorem tracePreserving_identity_shadowNorm_eq_one {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ)
    (htr : ∀ α : J, ⟪idHerm d, D α⟫_ℝ = 1) :
    (varOp E D (idHerm d)).mat = (1 : Operator d) ∧
    shadowNorm hd E D (idHerm d) = 1 := by
  have hvar : (varOp E D (idHerm d)).mat = (1 : Operator d) := by
    unfold varOp
    rw [hermitianMat_sum_mat]
    have hrew : (∑ α : J, ((⟪idHerm d, D α⟫_ℝ ^ 2) • effectVector E α).mat) =
        ∑ α : J, E.effect α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [HermitianMat.mat_smul, htr α, one_pow, one_smul]; rfl
    rw [hrew]
    exact E.effect_sum
  refine ⟨hvar, ?_⟩
  have hle : shadowNorm hd E D (idHerm d) ≤ 1 := by
    apply shadowNorm_le_of_loewner hd E D (idHerm d)
    rw [hvar, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hge : 1 ≤ shadowNorm hd E D (idHerm d) := by
    have h0 := Finset.le_sup' (varOp E D (idHerm d)).H.eigenvalues (Finset.mem_univ ⟨0, hd⟩)
    let v : Fin d → ℂ := (varOp E D (idHerm d)).H.eigenvectorBasis ⟨0, hd⟩
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have horth := (varOp E D (idHerm d)).H.eigenvectorBasis.orthonormal.1 ⟨0, hd⟩
      rw [EuclideanSpace.norm_eq] at horth
      have hsq : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
        have h1 : (Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2)) ^ 2 = 1 ^ 2 := by rw [horth]
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h1
      have hdot : star v ⬝ᵥ v = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
      rw [hdot, hsq, Complex.ofReal_one]
    have heig : (varOp E D (idHerm d)).mat.mulVec v =
        ((varOp E D (idHerm d)).H.eigenvalues ⟨0, hd⟩ : ℂ) • v := by
      simpa [v] using (varOp E D (idHerm d)).H.mulVec_eigenvectorBasis ⟨0, hd⟩
    have hone : (varOp E D (idHerm d)).mat.mulVec v = v := by
      rw [hvar, Matrix.one_mulVec]
    have heq_v : v = ((varOp E D (idHerm d)).H.eigenvalues ⟨0, hd⟩ : ℂ) • v := hone.symm.trans heig
    have hdot := congrArg (fun w => star v ⬝ᵥ w) heq_v
    rw [dotProduct_smul, hv_norm, smul_eq_mul, mul_one] at hdot
    have heq1 : (varOp E D (idHerm d)).H.eigenvalues ⟨0, hd⟩ = 1 := by
      have := congrArg Complex.re hdot
      simpa using this.symm
    unfold shadowNorm
    linarith
  exact le_antisymm hle hge

/-- **Multi-mode local Chebyshev sample complexity (Eq. (69), `c004`)**:
`T ≥ (∏_{j ∈ V} ‖X_j‖_{E, j}) / (ε² δ)` samples suffice to estimate a `|V|`-local observable
within additive error `ε` and failure probability `≤ δ`, independently of total mode count `S`. -/
theorem multiMode_local_chebyshev_guarantee {S : ℕ} {d : Fin S → ℕ} (hd : ∀ j, 1 ≤ d j)
    {J : Fin S → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (hD : ∀ j, IsDualFrame (effectVector (E j)) (D j))
    (V : Finset (Fin S)) (X : ∀ j, HermitianMat (Fin (d j)) ℂ)
    (ρ : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {T : ℕ} (hTpos : 0 < T)
    (hT : (∏ j ∈ V, shadowNorm (hd j) (E j) (D j) (X j)) / (ε ^ 2 * δ) ≤ (T : ℝ)) :
    let X_loc : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ :=
      productMatrix fun j => if j ∈ V then (X j).mat else (1 : Operator (d j))
    let f_V : (∀ j, J j) → ℝ := fun o => ∏ j ∈ V, ⟪X j, D j (o j)⟫_ℝ
    ((multiModeBornDist E ρ hρ_psd hρ_tr).probEvent fun z : Fin T → (∀ j, J j) =>
      ε < |FinDist.avg f_V z - (Matrix.trace (ρ * X_loc)).re|) ≤ δ := by
  intro X_loc f_V
  rcases multiMode_local_marginalized_unbiased_and_var hd E D hD V X ρ hρ_psd hρ_tr with
    ⟨hexp, hvar⟩
  rw [← hexp]
  have hcheb := (multiModeBornDist E ρ hρ_psd hρ_tr).chebyshev_avg f_V hTpos ε hε
  refine le_trans hcheb ?_
  have hT_r : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  rw [div_le_iff₀ (by positivity)]
  have h1 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * δ)).mp hT
  nlinarith

/-- **Multi-mode shared-record median-of-means guarantee for `M_obs` local observables (Eq. (69),
`c004`)**: ONE shared stream of `medianShotBudget |Z| v ε δ = (2 * r + 1) * m` copies simultaneously
estimates all `Z` local observables within error `ε` and failure probability `≤ δ`, with budget
`O(v · log(|Z| / δ) / ε²)` strictly independent of the total mode count `S`. -/
theorem multiMode_local_medianOfMeans_guarantee {S : ℕ} {d : Fin S → ℕ} (hd : ∀ j, 1 ≤ d j)
    {J : Fin S → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (E : ∀ j, FinitePOVM (J j) (d j))
    (D : ∀ j, J j → HermitianMat (Fin (d j)) ℂ)
    (hD : ∀ j, IsDualFrame (effectVector (E j)) (D j))
    (Vs : Z → Finset (Fin S)) (Xs : Z → ∀ j, HermitianMat (Fin (d j)) ℂ)
    (ρ : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    {v ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hv : ∀ z : Z, (∏ j ∈ Vs z, shadowNorm (hd j) (E j) (D j) (Xs z j)) ≤ v) :
    let m := medianBlockSize v ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z : Z,
          let X_loc : Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ :=
            productMatrix fun j => if j ∈ Vs z then (Xs z j).mat else (1 : Operator (d j))
          let f_z : (∀ j, J j) → ℝ := fun o => ∏ j ∈ Vs z, ⟪Xs z j, D j (o j)⟫_ℝ
          ε < |sharedShotMedian f_z r m record - (Matrix.trace (ρ * X_loc)).re|),
      (sharedShotLaw (multiModeBornDist E ρ hρ_psd hρ_tr) r m).prob record) ≤ δ :=
  shared_shot_median_confidence (multiModeBornDist E ρ hρ_psd hρ_tr)
    (fun z o => ∏ j ∈ Vs z, ⟪Xs z j, D j (o j)⟫_ℝ)
    (fun z => (Matrix.trace (ρ * productMatrix fun j =>
      if j ∈ Vs z then (Xs z j).mat else (1 : Operator (d j)))).re)
    hε hδ
    (fun z => (multiMode_local_marginalized_unbiased_and_var hd E D hD (Vs z) (Xs z) ρ hρ_psd hρ_tr).1)
    (fun z => le_trans
      (multiMode_local_marginalized_unbiased_and_var hd E D hD (Vs z) (Xs z) ρ hρ_psd hρ_tr).2
      (hv z))

/-- **Conditional single-mode `O(n_max^4 ‖X‖_∞² / (ε² δ))` copy complexity (Eq. (65), `c003`)**:
combines `conditional_theoremV1_equalWidth`, `conditional_asymptotic_O_nmax4`, and
`homodyne_chebyshev_sample_guarantee` at `N = 2 n_max + 1`, `M = n_max + 1` (`n_max ≥ 1`). -/
theorem conditional_singleMode_copy_complexity {nmax : ℕ} (hn : 1 ≤ nmax)
    (P : RealLinePartition (nmax + 1)) {L : ℝ} (hL : 0 < L)
    (hic : IsIC (homodynePOVM nmax (2 * nmax + 1) (nmax + 1) (by omega) P))
    (hspec : ∀ x : HermitianMat (Fin (nmax + 1)) ℂ,
      (1 / (((2 * nmax + 1 : ℕ) : ℝ) * L)) * ‖x‖ ^ 2 ≤
        ⟪homodyneFrameMap (homodynePOVM nmax (2 * nmax + 1) (nmax + 1) (by omega) P)
          (fun _ => L / ((nmax + 1 : ℕ) : ℝ)) x, x⟫_ℝ)
    {ρ : Operator (nmax + 1)} (hρ : IsDensityOperator ρ) (X : HermitianMat (Fin (nmax + 1)) ℂ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {T : ℕ} (hTpos : 0 < T)
    (hT : (24 * (nmax : ℝ) ^ 4 * ‖X.mat‖ ^ 2) / (ε ^ 2 * δ) ≤ (T : ℝ)) :
    let E := homodynePOVM nmax (2 * nmax + 1) (nmax + 1) (by omega) P
    let w : Fin (nmax + 1) × Fin (2 * nmax + 1) → ℝ := fun _ => L / ((nmax + 1 : ℕ) : ℝ)
    let hw : ∀ α, 0 < w α := fun _ => div_pos hL (by exact_mod_cast P.pos)
    ((povmRecordLaw E ρ hρ).probEvent fun z : Fin T → Fin (nmax + 1) × Fin (2 * nmax + 1) =>
      ε < |FinDist.avg (fun α => ⟪X, homodyneSnapshot E w hw hic α⟫_ℝ) z -
        ⟪X, densityHerm ρ hρ⟫_ℝ|) ≤ δ := by
  intro E w hw
  have hcond := (conditional_theoremV1_equalWidth (nmax := nmax) (N := 2 * nmax + 1)
    (M := nmax + 1) (by omega) P hL hic hspec X).1
  have hasym := conditional_asymptotic_O_nmax4 hn
  have hshad_le : shadowNorm (Nat.succ_pos nmax) E (homodyneSnapshot E w hw hic) X ≤
      24 * (nmax : ℝ) ^ 4 * ‖X.mat‖ ^ 2 := by
    calc shadowNorm (Nat.succ_pos nmax) E (homodyneSnapshot E w hw hic) X
        ≤ ((2 * nmax + 1 : ℕ) : ℝ) * ((nmax + 1 : ℕ) : ℝ) * ((nmax + 1 : ℕ) : ℝ) ^ 2 * ‖X.mat‖ ^ 2 := hcond
      _ ≤ (24 * (nmax : ℝ) ^ 4) * ‖X.mat‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hasym (sq_nonneg _)
  refine homodyne_chebyshev_sample_guarantee (Nat.succ_pos nmax) E w hw hic hρ X hε hδ hTpos ?_
  exact le_trans (div_le_div_of_nonneg_right hshad_le (by positivity)) hT

/-- **Conditional multi-mode `O((∏_{j ∈ V} n_max,j^4 ‖X_j‖_∞²) / (ε² δ))` local copy complexity
(Eq. (69), `c004`)**: when each active mode `j ∈ V` satisfies the conditional single-mode spectral
floor with `N_j = 2 n_max,j + 1`, `M_j = n_max,j + 1`, the Chebyshev sample count scales with
`∏_{j ∈ V} 24 n_max,j^4 ‖X_j‖_∞²`, strictly independent of total mode count `S`. -/
theorem conditional_multiMode_local_copy_complexity {S : ℕ} (nmax : Fin S → ℕ)
    (hn : ∀ j, 1 ≤ nmax j) (P : ∀ j, RealLinePartition (nmax j + 1))
    (L : Fin S → ℝ) (hL : ∀ j, 0 < L j)
    (hic : ∀ j, IsIC (homodynePOVM (nmax j) (2 * nmax j + 1) (nmax j + 1) (by omega) (P j)))
    (hspec : ∀ j (x : HermitianMat (Fin (nmax j + 1)) ℂ),
      (1 / (((2 * nmax j + 1 : ℕ) : ℝ) * L j)) * ‖x‖ ^ 2 ≤
        ⟪homodyneFrameMap (homodynePOVM (nmax j) (2 * nmax j + 1) (nmax j + 1) (by omega) (P j))
          (fun _ => L j / ((nmax j + 1 : ℕ) : ℝ)) x, x⟫_ℝ)
    (V : Finset (Fin S)) (X : ∀ j, HermitianMat (Fin (nmax j + 1)) ℂ)
    (ρ : Matrix (∀ j, Fin (nmax j + 1)) (∀ j, Fin (nmax j + 1)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {T : ℕ} (hTpos : 0 < T)
    (hT : (∏ j ∈ V, (24 * (nmax j : ℝ) ^ 4 * ‖(X j).mat‖ ^ 2)) / (ε ^ 2 * δ) ≤ (T : ℝ)) :
    let E : ∀ j, FinitePOVM (Fin (nmax j + 1) × Fin (2 * nmax j + 1)) (nmax j + 1) :=
      fun j => homodynePOVM (nmax j) (2 * nmax j + 1) (nmax j + 1) (by omega) (P j)
    let w : ∀ j, Fin (nmax j + 1) × Fin (2 * nmax j + 1) → ℝ :=
      fun j _ => L j / ((nmax j + 1 : ℕ) : ℝ)
    let hw : ∀ j α, 0 < w j α := fun j _ => div_pos (hL j) (by exact_mod_cast (P j).pos)
    let D := fun j => homodyneSnapshot (E j) (w j) (hw j) (hic j)
    let X_loc : Matrix (∀ j, Fin (nmax j + 1)) (∀ j, Fin (nmax j + 1)) ℂ :=
      productMatrix fun j => if j ∈ V then (X j).mat else (1 : Operator (nmax j + 1))
    let f_V : (∀ j, Fin (nmax j + 1) × Fin (2 * nmax j + 1)) → ℝ :=
      fun o => ∏ j ∈ V, ⟪X j, D j (o j)⟫_ℝ
    ((multiModeBornDist E ρ hρ_psd hρ_tr).probEvent fun z : Fin T → _ =>
      ε < |FinDist.avg f_V z - (Matrix.trace (ρ * X_loc)).re|) ≤ δ := by
  intro E w hw D X_loc f_V
  have hD : ∀ j, IsDualFrame (effectVector (E j)) (D j) := fun j x =>
    weighted_dual_reconstruct (w j) (effectVector (E j)) (hw j) (hic j) x
  have hprod_le : (∏ j ∈ V, shadowNorm (Nat.succ_pos (nmax j)) (E j) (D j) (X j)) ≤
      ∏ j ∈ V, (24 * (nmax j : ℝ) ^ 4 * ‖(X j).mat‖ ^ 2) := by
    have hstep : ∀ j : Fin S,
        shadowNorm (Nat.succ_pos (nmax j)) (E j) (D j) (X j) ≤
          24 * (nmax j : ℝ) ^ 4 * ‖(X j).mat‖ ^ 2 := fun j => by
      have hcond := (conditional_theoremV1_equalWidth (nmax := nmax j) (N := 2 * nmax j + 1)
        (M := nmax j + 1) (by omega) (P j) (hL j) (hic j) (hspec j) (X j)).1
      have hasym := conditional_asymptotic_O_nmax4 (hn j)
      exact le_trans hcond (mul_le_mul_of_nonneg_right hasym (sq_nonneg _))
    have hall : ∀ W : Finset (Fin S),
        (∏ j ∈ W, shadowNorm (Nat.succ_pos (nmax j)) (E j) (D j) (X j)) ≤
          ∏ j ∈ W, (24 * (nmax j : ℝ) ^ 4 * ‖(X j).mat‖ ^ 2) := by
      intro W
      induction W using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hstep a) ih
          (Finset.prod_nonneg fun j _ => shadowNorm_nonneg (Nat.succ_pos (nmax j)) (E j) (D j) (X j))
          (by positivity)
    exact hall V
  refine multiMode_local_chebyshev_guarantee (fun j => Nat.succ_pos (nmax j)) E D hD V X ρ
    hρ_psd hρ_tr hε hδ hTpos ?_
  exact le_trans (div_le_div_of_nonneg_right hprod_le (by positivity)) hT

end QatlibClassicalShadows.Papers.HomodyneShad25.VarianceAndMultimode
