/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.WeightedFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The zero-observable boundary for dual-frame scores

The universal scalar-score representation after equation (C1) of [InnocentiEtAl2023]
needs a qualification at the zero observable. This example uses a genuine informationally
complete two-outcome measurement on a one-dimensional system.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.GenFrameShad23.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open scoped BigOperators InnerProductSpace ComplexOrder

/-- The two equal effects on the one-dimensional Hilbert space. -/
noncomputable def splitScalarPOVM : FinitePOVM Bool 1 where
  effect := fun _ => ((1 / 2 : ℝ) : ℂ) • 1
  effect_sum := by
    rw [show (Finset.univ : Finset Bool) = {false, true} from by decide, Finset.sum_pair (by decide)]
    rw [← add_smul, ← Complex.ofReal_add]
    norm_num
  weight := fun _ => 1 / 2
  weight_nonneg := fun _ => by norm_num
  factor := fun _ => 1
  effect_eq_factor := fun _ => by simp

/-- This physical measurement spans the real Hermitian operator space in dimension one. -/
theorem split_scalar_informationally_complete (A : HermitianMat (Fin 1) ℂ)
    (hA : ∀ i, ⟪effectVector splitScalarPOVM i, A⟫_ℝ = 0) : A = 0 := by
  have h := hA true
  rw [HermitianMat.inner_eq_re_trace] at h
  change (Matrix.trace ((((1 / 2 : ℝ) : ℂ) • (1 : Operator 1)) * A.mat)).re = 0 at h
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  have hre : (A.mat 0 0).re = 0 := by
    have htrace := (mul_eq_zero.mp h).resolve_left (by norm_num)
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_one] using htrace
  have hs := congrArg Complex.im (A.H.apply 0 0)
  change (starRingEnd ℂ (A.mat 0 0)).im = (A.mat 0 0).im at hs
  rw [Complex.conj_im] at hs
  have him : (A.mat 0 0).im = 0 := by linarith
  apply HermitianMat.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  change A.mat 0 0 = 0
  exact Complex.ext hre him

/-- Every physical input gives Born probability one half to either split outcome. -/
theorem split_scalar_born_probability (ρ : Operator 1) (hρ : IsDensityOperator ρ) (i : Bool) :
    (povmRecordLaw splitScalarPOVM ρ hρ).prob i = 1 / 2 := by
  rw [povmRecordLaw_prob]
  change (Matrix.trace ((((1 / 2 : ℝ) : ℂ) • (1 : Operator 1)) * ρ)).re = _
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hρ.2, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- A nonconstant score whose mean under the split Born law is zero. -/
def zeroObservableScore (b : Bool) : ℝ := if b then 1 else -1

/-- A nonzero unbiased score for the zero observable is not its pairing with any outcome frame. -/
theorem zero_observable_score_boundary :
    (∀ (ρ : Operator 1) (hρ : IsDensityOperator ρ),
      (povmRecordLaw splitScalarPOVM ρ hρ).expect zeroObservableScore =
        (Matrix.trace ((0 : Operator 1) * ρ)).re) ∧
    ¬ (∃ G : Bool → HermitianMat (Fin 1) ℂ,
      ∀ b, zeroObservableScore b = ⟪G b, (0 : HermitianMat (Fin 1) ℂ)⟫_ℝ) := by
  constructor
  · intro ρ hρ
    unfold FinDist.expect
    simp only [split_scalar_born_probability, zero_mul, Matrix.trace_zero, Complex.zero_re]
    rw [show (Finset.univ : Finset Bool) = {false, true} from by decide, Finset.sum_pair (by decide)]
    norm_num [zeroObservableScore]
  · rintro ⟨G, hG⟩
    have h := hG true
    norm_num [zeroObservableScore, inner_zero_right] at h

/-- The witness has an ordinary trace-one positive input, so the all-state condition is inhabited. -/
theorem split_scalar_identity_is_density : IsDensityOperator (1 : Operator 1) := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  norm_num [Matrix.trace_one, Fintype.card_fin]

end Qatlib.Papers.GenFrameShad23.MainResults
