/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.WeightedFrame

/-!
# A variance-optimal dual frame for a known state

For the positive-probability domain of [Korhonen et al., Eqs. (9)–(10)](https://arxiv.org/pdf/2511.02555v2#page=3),
one dual family works for all Hermitian observables. The comparison is against
every fixed dual frame on the same measurement. Each variance is computed under
the physical Born distribution of the supplied state.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.LocalDualKor26.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open scoped BigOperators InnerProductSpace

/-- Simultaneous state-dependent variance optimality on informationally complete measurements
whose outcome probabilities are strictly positive. -/
def OptimalDualVariance : Prop :=
  ∀ {I : Type} [Fintype I] {d : ℕ} (E : FinitePOVM I d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ),
    (∀ i, 0 < (povmRecordLaw E ρ hρ).prob i) →
    (∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪WeightedFrame.effectVector E i,x⟫_ℝ = 0) → x = 0) →
    ∃ D : I → HermitianMat (Fin d) ℂ,
      (∀ A : HermitianMat (Fin d) ℂ, (∑ i, ⟪D i,A⟫_ℝ • WeightedFrame.effectVector E i) = A) ∧
      ∀ D' : I → HermitianMat (Fin d) ℂ,
        (∀ A : HermitianMat (Fin d) ℂ, (∑ i, ⟪D' i,A⟫_ℝ • WeightedFrame.effectVector E i) = A) →
        ∀ A : HermitianMat (Fin d) ℂ, (povmRecordLaw E ρ hρ).variance (fun i => ⟪D i,A⟫_ℝ) ≤
          (povmRecordLaw E ρ hρ).variance (fun i => ⟪D' i,A⟫_ℝ)

/-- Inverse Born weighting constructs an optimal dual for the complete measurement law. -/
theorem optimal_dual_variance : OptimalDualVariance := by
  intro I inst d E ρ hρ positive complete
  obtain ⟨D,h⟩ := WeightedFrame.born_variance_optimum E ρ hρ positive complete
  exact ⟨D,fun A => (h A).1,fun D' valid A => (h A).2 _ (valid A)⟩

end Qatlib.Papers.LocalDualKor26.MainResults
