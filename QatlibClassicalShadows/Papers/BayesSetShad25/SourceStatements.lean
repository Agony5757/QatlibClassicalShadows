/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BayesSetShad25.GhzShadowVariance
public import QatlibClassicalShadows.Papers.BayesSetShad25.BayesPosterior
public import QatlibClassicalShadows.Papers.BayesSetShad25.BipartiteSwap

@[expose] public section

/-!
# Exact source statements for the Bayesian shadow tomography paper

[BayesSetShad25], Sec. IV A–E, Observation IV.1, IV.3, IV.4, and Eq. (4)
([arXiv:2509.18674v2](https://arxiv.org/abs/2509.18674v2)). Each proposition below records the
content of one statement of the source at its fixed locator: the per-shot variance law and
vanishing limit of the GHZ direct-fidelity shadow statistic, the N-shot mean squared error of
Eq. (4), the permutation invariance of the Bayes posterior and posterior mean, the posterior
mean's exact optimality for the squared loss, and the bipartite swap contraction identity of
the Rényi entanglement estimator.

## Main statements

* `GhzDfeVarianceLaw`: Observation IV.3, Eq. (3) with its fidelity limit.
* `GhzDfeMseLaw`: Eq. (4), the N-shot estimator mean squared error.
* `PosteriorRecordInvariance`: Observation IV.1 for the posterior and posterior mean.
* `PosteriorMeanRiskLaw`: the squared-loss optimality and risk decomposition of the
  posterior mean.
* `BipartiteSwapPairLaw`: Observation IV.4, the Appendix J swap contraction identity.

## References

* [Cha, Kim and Lee, 2025][BayesSetShad25]
-/

set_option autoImplicit false

namespace Qatlib.Papers.BayesSetShad25.SourceStatements

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Papers.BayesSetShad25.GhzShadowVariance
open Qatlib.Papers.BayesSetShad25.BayesPosterior
open Qatlib.Papers.BayesSetShad25.BipartiteSwap
open Qatlib.Papers.NoisyLearn26.MainResults.SwapTrick
open Matrix

/-- Observation IV.3, Eq. (3): the per-shot statistic of Algorithm 2 is supported on
`{3/4, -3/4}` with expectation `f - 1/4`, its variance is `(1 + 2f)(1 - f) / 2`, and that
bound tends to zero as the fidelity tends to one. -/
def GhzDfeVarianceLaw : Prop :=
  (∀ {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (F : X → ℝ) (f : ℝ),
      (∀ x, F x = 3 / 4 ∨ F x = -3 / 4) → expect p F = f - 1 / 4 →
      variance p F = (1 + 2 * f) * (1 - f) / 2)
  ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ℝ, |f - 1| < δ → |(1 + 2 * f) * (1 - f) / 2| < ε

/-- Eq. (4): the N-shot estimator of Algorithm 2 averages the per-shot statistic and adds
one quarter, and its mean squared error is the per-shot variance of Eq. (3) divided by the
shot count. -/
def GhzDfeMseLaw : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (F : X → ℝ) (f : ℝ) (L : ℕ),
    0 < L → (∀ x, F x = 3 / 4 ∨ F x = -3 / 4) → expect p F = f - 1 / 4 →
    ∑ ω : Fin L → X, p.probOf ω * (avg F ω + 1 / 4 - f) ^ 2
      = (1 + 2 * f) * (1 - f) / (2 * L)

/-- Observation IV.1: the Bayes posterior over the state parameter and the posterior mean of
any real parameter function are invariant under permutations of the measurement record, for
any prior, any per-shot likelihood table and any record length. -/
def PosteriorRecordInvariance : Prop :=
  ∀ {Θ : Type} [Fintype Θ] {V : Type} [Fintype V] (prior : FinDist Θ) (ℓ : Θ → V → ℝ)
    (h : Θ → ℝ) {N : ℕ} (ω : Fin N → V) (e : Equiv.Perm (Fin N)) (θ : Θ),
    posteriorProb prior ℓ (fun k => ω (e k)) θ = posteriorProb prior ℓ ω θ
      ∧ posteriorMean prior ℓ h (fun k => ω (e k)) = posteriorMean prior ℓ h ω

/-- Sec. IV A: with nonnegative per-shot likelihoods and any parameter-free record weight,
the posterior mean minimizes the mean squared error, and the risk of every estimator exceeds
that of the posterior mean by its record-weighted squared deviation from it. -/
def PosteriorMeanRiskLaw : Prop :=
  ∀ {Θ : Type} [Fintype Θ] {V : Type} [Fintype V] (prior : FinDist Θ) (ℓ : Θ → V → ℝ),
    (∀ θ v, 0 ≤ ℓ θ v) → ∀ {N : ℕ} (α : (Fin N → V) → ℝ), (∀ ω, 0 ≤ α ω) →
    ∀ (h : Θ → ℝ) (est : (Fin N → V) → ℝ),
    bayesRisk prior ℓ α h (posteriorMean prior ℓ h) ≤ bayesRisk prior ℓ α h est
      ∧ bayesRisk prior ℓ α h est
        = bayesRisk prior ℓ α h (posteriorMean prior ℓ h)
          + ∑ ω, α ω * posteriorMass prior ℓ ω * (est ω - posteriorMean prior ℓ h ω) ^ 2

/-- Observation IV.4, Appendix J: the trace of the `A`-swap contraction of the two-copy
matrix of two distinct snapshots equals the trace of the product of their partial traces,
and for product snapshots with unit-trace second blocks it reduces to the trace of the
product of the `A` blocks. -/
def BipartiteSwapPairLaw : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {C : Type} [Fintype C] [DecidableEq C]
    (X Y : Matrix (I × C) (I × C) ℂ),
    Matrix.trace (swapOp (I := I) (C := C) * kron2 X Y)
      = Matrix.trace (partialTrace X * partialTrace Y)
      ∧ ∀ (X_A Y_A : Matrix I I ℂ) (X_B Y_B : Matrix C C ℂ),
        Matrix.trace X_B = 1 → Matrix.trace Y_B = 1 →
        Matrix.trace (swapOp (I := I) (C := C) * kron2 (tensorAB X_A X_B) (tensorAB Y_A Y_B))
          = Matrix.trace (X_A * Y_A)

/-- The paper proof module establishes the entire versioned proposition of Observation IV.3. -/
theorem ghz_dfe_variance_exact : GhzDfeVarianceLaw :=
  ⟨fun {X} [Fintype X] [DecidableEq X] p F f hF hmean =>
      ghz_dfe_variance p F f hF hmean,
    ghz_dfe_variance_limit⟩

/-- The paper proof module establishes the entire versioned proposition of Eq. (4). -/
theorem ghz_dfe_mse_exact : GhzDfeMseLaw :=
  fun {X} [Fintype X] [DecidableEq X] p F f L hL hF hmean =>
    ghz_dfe_estimator_mse_formula p F f L hL hF hmean

/-- The paper proof module establishes the entire versioned proposition of
Observation IV.1. -/
theorem posterior_record_invariance_exact : PosteriorRecordInvariance :=
  fun {Θ} [Fintype Θ] {V} [Fintype V] prior ℓ h {_N} ω e θ =>
    ⟨posterior_prob_perm prior ℓ ω e θ, posterior_mean_perm prior ℓ h ω e⟩

/-- The paper proof module establishes the entire versioned proposition of the squared-loss
optimality of the posterior mean. -/
theorem posterior_mean_risk_exact : PosteriorMeanRiskLaw :=
  fun {Θ} [Fintype Θ] {V} [Fintype V] prior ℓ hℓ {_N} α hα h est =>
    ⟨posterior_mean_minimal prior ℓ hℓ α hα h est,
      bayes_risk_decomposition prior ℓ hℓ α h est⟩

/-- The paper proof module establishes the entire versioned proposition of
Observation IV.4. -/
theorem bipartite_swap_pair_exact : BipartiteSwapPairLaw :=
  fun {I} [Fintype I] [DecidableEq I] {C} [Fintype C] [DecidableEq C] X Y =>
    ⟨swap_pair_trick X Y,
      fun X_A Y_A X_B Y_B hX hY => swap_pair_product_unit_trace X_A Y_A X_B Y_B hX hY⟩

end Qatlib.Papers.BayesSetShad25.SourceStatements
