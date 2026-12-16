/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bias and variance for a rescaled shadow mean

[Biased Estimator Channels for Classical Shadows](https://arxiv.org/pdf/2402.09511v2),
Eqs. (11)–(14) and Appendix D. The input experiment consists of independent
records drawn from the same finite law. The estimator rescales the classical
sample average. The tensor Pauli specialization uses the physical Born law,
including for entangled inputs. The signal-to-noise ratio requires a nonzero
signal and positive unscaled noise.
-/

@[expose] public section

namespace Qatlib.Papers.BiasedEstShad24.MainResults

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- Expected squared error about the population mean after rescaling the sample average
by `1 - α`. The sampling law retains the original independent records. -/
noncomputable def shadowMeanLoss {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  (independentSampleLaw (fun _ : Fin N => p)).expect
    (fun ω => ((1 - α) * FinDist.avg f ω - p.expect f) ^ 2)

/-- The finite-record loss is squared bias plus the rescaled variance of the average. -/
theorem shadow_mean_loss_eq {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) {N : ℕ} (hN : 0 < N) (α : ℝ) :
    shadowMeanLoss p f N α =
      α ^ 2 * (p.expect f) ^ 2 + (1 - α) ^ 2 * (p.variance f / N) := by
  let q := independentSampleLaw (fun _ : Fin N => p)
  let μ := p.expect f
  have hmean : q.expect (FinDist.avg f) = μ := p.expect_avg f hN
  have hcenter : (∑ ω, q.prob ω * (FinDist.avg f ω - μ)) = 0 := by
    simpa only [hmean] using q.sum_sub_mean (FinDist.avg f)
  have hsecond : (∑ ω, q.prob ω * (FinDist.avg f ω - μ) ^ 2) = p.variance f / N := by
    exact p.expect_avg_sub_sq f hN
  change (∑ ω, q.prob ω * ((1 - α) * FinDist.avg f ω - μ) ^ 2) = _
  calc
    _ = ∑ ω, ((α ^ 2 * μ ^ 2) * q.prob ω +
        (1 - α) ^ 2 * (q.prob ω * (FinDist.avg f ω - μ) ^ 2) -
        (2 * α * (1 - α) * μ) * (q.prob ω * (FinDist.avg f ω - μ))) := by
          apply Finset.sum_congr rfl
          intro ω _
          ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, q.sum_one, hsecond, hcenter]
      ring

/-- The bias factor minimizing quadratic risk, with `v` the variance of the unscaled average. -/
noncomputable def optimalBias (μ v : ℝ) : ℝ := v / (μ ^ 2 + v)

/-- Completing the square identifies the optimal risk and the exact cost of using
a different bias factor. -/
theorem bias_quadratic_complete (μ v α : ℝ) (h : μ ^ 2 + v ≠ 0) :
    α ^ 2 * μ ^ 2 + (1 - α) ^ 2 * v =
      μ ^ 2 * v / (μ ^ 2 + v) + (μ ^ 2 + v) * (α - optimalBias μ v) ^ 2 := by
  unfold optimalBias
  field_simp
  ring

/-- Positive variance permits strictly lower risk. The quadratic minimum is unique,
including at zero signal where the minimizing bias factor is one. -/
theorem optimal_bias_risk (μ v : ℝ) (hv : 0 < v) :
    optimalBias μ v ∈ Set.Icc (0 : ℝ) 1 ∧
      μ ^ 2 * v / (μ ^ 2 + v) < v ∧
      ∀ α : ℝ, μ ^ 2 * v / (μ ^ 2 + v) ≤ α ^ 2 * μ ^ 2 + (1 - α) ^ 2 * v ∧
        (α ^ 2 * μ ^ 2 + (1 - α) ^ 2 * v = μ ^ 2 * v / (μ ^ 2 + v) ↔
          α = optimalBias μ v) := by
  have hd : 0 < μ ^ 2 + v := by linarith [sq_nonneg μ]
  refine ⟨⟨div_nonneg hv.le hd.le, (div_le_one hd).2 (by linarith [sq_nonneg μ])⟩, ?_, ?_⟩
  · apply (div_lt_iff₀ hd).2
    nlinarith [mul_pos hv hv]
  · intro α
    rw [bias_quadratic_complete μ v α hd.ne']
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
    · constructor
      · intro h
        by_contra hne
        have hpos : 0 < (μ ^ 2 + v) * (α - optimalBias μ v) ^ 2 :=
          mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        linarith
      · rintro rfl
        simp

/-- A positive bias improves the quadratic risk precisely when it is
strictly below twice the optimum. -/
theorem improvement_iff_below_twice_optimum (μ v α : ℝ) (hv : 0 < v) (hα : 0 < α) :
    α ^ 2 * μ ^ 2 + (1 - α) ^ 2 * v < v ↔ α < 2 * optimalBias μ v := by
  have hd : 0 < μ ^ 2 + v := by linarith [sq_nonneg μ]
  have gap :
      α ^ 2 * μ ^ 2 + (1 - α) ^ 2 * v - v =
        ((μ ^ 2 + v) * α) * (α - 2 * optimalBias μ v) := by
    unfold optimalBias
    field_simp
    ring
  calc
    _ ↔ α ^ 2 * μ ^ 2 + (1 - α) ^ 2 * v - v < 0 := sub_neg.symm
    _ ↔ α - 2 * optimalBias μ v < 0 := by
      rw [gap]
      have hscale := mul_pos hd hα
      constructor
      · intro h
        by_contra hn
        exact (not_lt_of_ge (mul_nonneg hscale.le (le_of_not_gt hn))) h
      · exact mul_neg_of_pos_of_neg hscale
    _ ↔ _ := sub_neg

/-- When the unscaled estimator is exact, rescaling gives only squared bias.
At zero signal and zero variance every bias factor has zero loss. -/
theorem zero_variance_loss {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) {N : ℕ} (hN : 0 < N) (hvar : p.variance f = 0) (α : ℝ) :
    shadowMeanLoss p f N α = α ^ 2 * (p.expect f) ^ 2 := by
  rw [shadow_mean_loss_eq p f hN, hvar, zero_div, mul_zero, add_zero]

/-- At nonzero signal and positive unscaled noise, the optimal bias is
`1 / (1 + β)` and the optimally rescaled SNR is `1 + β`. -/
theorem optimal_bias_snr (μ v : ℝ) (hμ : μ ≠ 0) (hv : 0 < v) :
    optimalBias μ v = 1 / (1 + μ ^ 2 / v) ∧
      μ ^ 2 / (μ ^ 2 * v / (μ ^ 2 + v)) = 1 + μ ^ 2 / v := by
  have hd : μ ^ 2 + v ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg μ) hv).ne'
  have hsnr : 1 + μ ^ 2 / v ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg μ) hv.le)).ne'
  have hrisk : μ ^ 2 * v / (μ ^ 2 + v) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hμ) hv.ne') hd
  constructor
  · unfold optimalBias
    field_simp
    ring
  · field_simp
    ring

/-- For the physical tensor Pauli law, the loss of the rescaled word estimate
has the exact finite-shot bias and variance of Eq. (12). -/
theorem pauli_shadow_mean_loss (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin n → Option (Fin 3)) {N : ℕ} (hN : 0 < N) (α : ℝ) :
    let μ := (Matrix.trace (tensorPauliWord n w * ρ)).re
    shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N α =
      α ^ 2 * μ ^ 2 +
        (1 - α) ^ 2 * (((3 : ℝ) ^ tensorPauliWeight w - μ ^ 2) / N) := by
  intro μ
  obtain ⟨_, hmean, _, hvar⟩ := tensor_pauli_word_exact_moments n ρ hρ w
  rw [shadow_mean_loss_eq _ _ hN, hmean, hvar]

/-- In the nondegenerate regime, the exact relative gain in SNR equals one
plus the ratio of unscaled shot noise to the squared Pauli signal. -/
theorem pauli_relative_snr_gain (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin n → Option (Fin 3)) {N : ℕ} (hN : 0 < N) :
    let μ := (Matrix.trace (tensorPauliWord n w * ρ)).re
    let v := (((3 : ℝ) ^ tensorPauliWeight w - μ ^ 2) / N)
    μ ≠ 0 → 0 < v →
      let loss := shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N
      (μ ^ 2 / loss (optimalBias μ v)) / (μ ^ 2 / loss 0) =
        1 + ((3 : ℝ) ^ tensorPauliWeight w / μ ^ 2 - 1) / N := by
  intro μ v hμ hv loss
  have hbest : loss (optimalBias μ v) = μ ^ 2 * v / (μ ^ 2 + v) := by
    change shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N
      (optimalBias μ v) = _
    rw [pauli_shadow_mean_loss n ρ hρ w hN]
    exact ((optimal_bias_risk μ v hv).2.2 (optimalBias μ v)).2.mpr rfl
  have hzero : loss 0 = v := by
    change shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N 0 = _
    rw [pauli_shadow_mean_loss n ρ hρ w hN]
    change (0 : ℝ) ^ 2 * μ ^ 2 + (1 - 0) ^ 2 * v = v
    simp
  rw [hbest, hzero, (optimal_bias_snr μ v hμ hv).2]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hsignal : μ ^ 2 ≠ 0 := pow_ne_zero _ hμ
  have hratio : μ ^ 2 / v ≠ 0 := div_ne_zero hsignal hv.ne'
  change (1 + μ ^ 2 / v) / (μ ^ 2 / v) = _
  calc
    _ = 1 + v / μ ^ 2 := by
      field_simp [hratio, hv.ne', hsignal]
      ring
    _ = _ := by
      unfold v
      field_simp [hNreal, hsignal]

end Qatlib.Papers.BiasedEstShad24.MainResults
