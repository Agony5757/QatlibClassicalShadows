/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowVariance.SparsePauliCovariance
import Mathlib.Tactic.Ring

/-!
# Mean-square loss of a correction measured on the same records

Appendix E of [Biased Estimator Channels for Classical Shadows](https://arxiv.org/pdf/2402.09511v2)
combines a low-weight estimate with a shrunk correction. If they use the
same Pauli snapshots, the loss has a covariance term. The formula below uses
one joint score on each independent shot and retains that cross term.
-/

@[expose] public section

namespace Qatlib.Papers.BiasedEstShad24.MainResults

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

/-- A sample mean has variance per shot plus squared bias about an arbitrary target. -/
theorem mean_loss_at_target {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) {N : ℕ} (hN : 0 < N) (target : ℝ) :
    (independentSampleLaw (fun _ : Fin N => p)).expect (fun ω => (FinDist.avg f ω - target) ^ 2) =
      p.variance f / N + (p.expect f - target) ^ 2 := by
  let q := independentSampleLaw (fun _ : Fin N => p)
  let μ := p.expect f
  let b := μ - target
  have hcenter : (∑ ω, q.prob ω * (FinDist.avg f ω - μ)) = 0 := by
    simpa only [show q.expect (FinDist.avg f) = μ from p.expect_avg f hN]
      using q.sum_sub_mean (FinDist.avg f)
  have hv : (∑ ω, q.prob ω * (FinDist.avg f ω - μ) ^ 2) = p.variance f / N :=
    p.expect_avg_sub_sq f hN
  change q.expect (fun ω => (FinDist.avg f ω - target) ^ 2) = p.variance f / N + b ^ 2
  calc
    _ = ∑ ω, (q.prob ω * (FinDist.avg f ω - μ) ^ 2 +
          (2 * b) * (q.prob ω * (FinDist.avg f ω - μ)) + b ^ 2 * q.prob ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      dsimp only [b]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hv, hcenter, q.sum_one]
      ring

/-- The variance of two scores on a common draw retains their centered mixed moment. -/
theorem sum_variance_with_covariance {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (a b : X → ℝ) (scale : ℝ) :
    p.variance (fun x => a x + scale * b x) =
      p.variance a + scale ^ 2 * p.variance b +
        2 * scale * p.expect (fun x => (a x - p.expect a) * (b x - p.expect b)) := by
  have hm : p.expect (fun x => a x + scale * b x) = p.expect a + scale * p.expect b := by
    simp only [FinDist.expect, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [FinDist.variance, hm]
  calc
    _ = ∑ x, (p.prob x * (a x - p.expect a) ^ 2 +
        scale ^ 2 * (p.prob x * (b x - p.expect b) ^ 2) +
        (2 * scale) * (p.prob x * ((a x - p.expect a) * (b x - p.expect b)))) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [FinDist.expect, Finset.sum_add_distrib, Finset.mul_sum]

/-- At positive shot count, the low-weight score and its shrunk correction
contribute the two variances, the shared-record covariance, and the correction bias. -/
theorem shared_correction_mean_loss {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (a b : X → ℝ) {N : ℕ} (hN : 0 < N) (α : ℝ) :
    (independentSampleLaw (fun _ : Fin N => p)).expect
      (fun ω => (FinDist.avg (fun x => a x + (1 - α) * b x) ω - (p.expect a + p.expect b)) ^ 2) =
      (p.variance a + (1 - α) ^ 2 * p.variance b +
        2 * (1 - α) * p.expect (fun x => (a x - p.expect a) * (b x - p.expect b))) / N
        + α ^ 2 * (p.expect b) ^ 2 := by
  rw [mean_loss_at_target _ _ hN, sum_variance_with_covariance]
  have hm : p.expect (fun x => a x + (1 - α) * b x) = p.expect a + (1 - α) * p.expect b := by
    simp only [FinDist.expect, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hm]
  ring

/-- Centering two scores subtracts the product of their means from the mixed moment. -/
theorem centered_mixed_moment {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (a b : X → ℝ) :
    p.expect (fun x => (a x - p.expect a) * (b x - p.expect b)) =
      p.expect (fun x => a x * b x) - p.expect a * p.expect b := by
  let μa := p.expect a
  let μb := p.expect b
  change p.expect (fun x => (a x - μa) * (b x - μb)) = _
  calc
    _ = ∑ x, (p.prob x * (a x * b x) - μb * (p.prob x * a x) -
        μa * (p.prob x * b x) + (μa * μb) * p.prob x) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_one]
      change _ = (∑ x, p.prob x * (a x * b x)) - μa * μb
      change (∑ x, p.prob x * (a x * b x)) - μb * μa - μa * μb + (μa * μb) * 1 = _
      ring

/-- For two Pauli words evaluated on each physical snapshot, the mixed
moment comes from the actual Born law and its Pauli support overlap. -/
theorem shared_pauli_correction_mean_loss (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (u v : Fin n → Option (Fin 3)) {N : ℕ} (hN : 0 < N)
    (α : ℝ) :
    let p := tensorPauliLaw n ρ hρ
    let μu := (Matrix.trace (tensorPauliWord n u * ρ)).re
    let μv := (Matrix.trace (tensorPauliWord n v * ρ)).re
    (independentSampleLaw (fun _ : Fin N => p)).expect
      (fun ω => (FinDist.avg (fun x => tensorPauliValue u x + (1 - α) * tensorPauliValue v x)
        ω - (μu + μv)) ^ 2) =
      (((3 : ℝ) ^ tensorPauliWeight u - μu ^ 2) +
        (1 - α) ^ 2 * ((3 : ℝ) ^ tensorPauliWeight v - μv ^ 2) +
        2 * (1 - α) * (sparsePauliMoment ρ u v - μu * μv)) / N + α ^ 2 * μv ^ 2 := by
  intro p μu μv
  obtain ⟨_, hu, _, hvu⟩ := tensor_pauli_word_exact_moments n ρ hρ u
  obtain ⟨_, hv, _, hvv⟩ := tensor_pauli_word_exact_moments n ρ hρ v
  have hcross := tensor_pauli_actual_cross_moment n ρ hρ u v
  change p.expect (tensorPauliValue u) = μu at hu
  change p.expect (tensorPauliValue v) = μv at hv
  change p.variance (tensorPauliValue u) = (3 : ℝ) ^ tensorPauliWeight u - μu ^ 2 at hvu
  change p.variance (tensorPauliValue v) = (3 : ℝ) ^ tensorPauliWeight v - μv ^ 2 at hvv
  change p.expect (fun x => tensorPauliValue u x * tensorPauliValue v x) = _ at hcross
  rw [← hu] at hvu
  rw [← hv] at hvv
  rw [← hu, ← hv]
  rw [shared_correction_mean_loss _ _ _ hN, centered_mixed_moment, hcross, hvu, hvv]

end Qatlib.Papers.BiasedEstShad24.MainResults
