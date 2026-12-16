/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BiasedEstShad24.MainResults.Shrinkage
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Consistency of finite oracle shrinkage

The proof follows the fixed nonzero-signal regime below Eq. (12) in
[Biased Estimator Channels for Classical Shadows](https://arxiv.org/pdf/2402.09511v2).
The noise is the single-record variance divided by the number of independent
shots. The rescaling uses the population mean and variance.
-/

@[expose] public section

namespace Qatlib.Papers.BiasedEstShad24.MainResults

open Filter
open scoped Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false
set_option warningAsError true

/-- For a fixed nonzero signal, the oracle bias factor tends to zero. -/
theorem optimal_bias_tendsto_zero (μ σ₂ : ℝ) (hμ : μ ≠ 0) :
    Tendsto (fun N : ℕ => optimalBias μ (σ₂ / (N : ℝ))) atTop (𝓝 0) := by
  have hnoise : Tendsto (fun N : ℕ => σ₂ / (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop σ₂
  have hden : Tendsto (fun N : ℕ => μ ^ 2 + σ₂ / (N : ℝ)) atTop (𝓝 (μ ^ 2 + 0)) :=
    tendsto_const_nhds.add hnoise
  simpa [optimalBias, Pi.div_def] using hnoise.div hden (by simpa using pow_ne_zero 2 hμ)

/-- The actual oracle rescaled estimator converges to the population value
in mean square for a fixed nonzero signal. -/
theorem oracle_mean_loss_tendsto_zero {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (hμ : p.expect f ≠ 0) :
    Tendsto (fun N : ℕ => shadowMeanLoss p f N
        (optimalBias (p.expect f) (p.variance f / (N : ℝ)))) atTop (𝓝 0) := by
  let μ := p.expect f
  let σ₂ := p.variance f
  have hnoise : Tendsto (fun N : ℕ => σ₂ / (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop σ₂
  have hden : Tendsto (fun N : ℕ => μ ^ 2 + σ₂ / (N : ℝ)) atTop (𝓝 (μ ^ 2 + 0)) :=
    tendsto_const_nhds.add hnoise
  have hnum : Tendsto (fun N : ℕ => μ ^ 2 * (σ₂ / (N : ℝ))) atTop (𝓝 (μ ^ 2 * 0)) :=
    tendsto_const_nhds.mul hnoise
  have hx : Tendsto (fun N : ℕ => μ ^ 2 * (σ₂ / (N : ℝ)) / (μ ^ 2 + σ₂ / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa [Pi.div_def] using hnum.div hden (by simpa using pow_ne_zero 2 hμ)
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hσ₂ : 0 ≤ σ₂ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)
  have hdenN : μ ^ 2 + σ₂ / (N : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hμ)
      (div_nonneg hσ₂ (Nat.cast_nonneg N))).ne'
  rw [shadow_mean_loss_eq p f hN]
  change _ = optimalBias μ (σ₂ / (N : ℝ)) ^ 2 * μ ^ 2 +
    (1 - optimalBias μ (σ₂ / (N : ℝ))) ^ 2 * (σ₂ / (N : ℝ))
  rw [bias_quadratic_complete μ (σ₂ / (N : ℝ)) _ hdenN]
  simp

end Qatlib.Papers.BiasedEstShad24.MainResults
