/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BiasedEstShad24.MainResults.Shrinkage
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowVariance.SparsePauliCovariance
import Mathlib.Tactic.Linarith

/-!
# The finite relative gain at nonzero Pauli signal

For physical Pauli expectations the absolute value of the signal is at most
one. The relative SNR gain in Eq. (14) is minimized at unit signal
magnitude when the unscaled noise is positive.
-/

@[expose] public section

namespace Qatlib.Papers.BiasedEstShad24.MainResults

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
set_option warningAsError true

/-- The finite relative SNR gain for actual Pauli snapshots is at least the
value at unit signal magnitude, within the domain of the SNR quotient. -/
theorem pauli_relative_snr_gain_lower_bound (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) {N : ℕ}
    (hN : 0 < N) :
    let μ := (Matrix.trace (tensorPauliWord n w * ρ)).re
    let v := (((3 : ℝ) ^ tensorPauliWeight w - μ ^ 2) / N)
    let loss := shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N
    μ ≠ 0 → 0 < v →
      1 + ((3 : ℝ) ^ tensorPauliWeight w - 1) / N ≤
        (μ ^ 2 / loss (optimalBias μ v)) / (μ ^ 2 / loss 0) := by
  intro μ v loss hμ hv
  rw [pauli_relative_snr_gain n ρ hρ w hN hμ hv]
  have hμabs : |μ| ≤ 1 := sparsePauliWord_expectation_abs_le_one n ρ hρ w
  have hsquare : μ ^ 2 ≤ 1 := by
    have hsq := mul_le_mul hμabs hμabs (abs_nonneg μ) zero_le_one
    simpa [← pow_two, sq_abs] using hsq
  have hpow : (3 : ℝ) ^ tensorPauliWeight w ≤ (3 : ℝ) ^ tensorPauliWeight w / μ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_ne_zero hμ)).2 (mul_le_mul_of_nonneg_left hsquare (by positivity) |>.trans_eq (mul_one _))
  have hgap := div_le_div_of_nonneg_right (sub_le_sub_right hpow (1 : ℝ)) (Nat.cast_nonneg N)
  change 1 + ((3 : ℝ) ^ tensorPauliWeight w - 1) / N ≤
    1 + ((3 : ℝ) ^ tensorPauliWeight w / μ ^ 2 - 1) / N
  linarith only [hgap]

end Qatlib.Papers.BiasedEstShad24.MainResults
