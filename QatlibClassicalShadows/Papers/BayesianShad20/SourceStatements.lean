/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.BayesianShad20.FinitePosterior
public import QatlibClassicalShadows.Papers.BayesianShad20.ShadowKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Empirical shadows and exact finite Bayesian risk

These laws describe Eqs. (1)–(6) of the
[fixed preprint](https://arxiv.org/abs/2012.08997v1).
The empirical estimate is evaluated on the measured vectors. The Bayesian
statement uses a finite prior and the actual Born law at each fixed setting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.BayesianShad20

open Matrix Qatlib.Foundations.PureStateMath
open FinitePosterior ShadowKernel
open scoped BigOperators ComplexOrder Classical

/-- The recorded shadow is the affine average of the observed rank-one effects,
with a minus-one eigenspace of dimension at least the dimension minus the shot count. -/
def EmpiricalShadowLaw : Prop :=
  ∀ (d m : ℕ) (records : Fin m → Fin d → ℂ), 0 < m →
    estimatedDensity records =
      (((d : ℂ) + 1) / m) • (∑ i, recordedEffect (records i)) - 1 ∧
    ∃ S : Submodule ℂ (Fin d → ℂ),
      d - m ≤ Module.finrank ℂ S ∧ ∀ v ∈ S, estimatedDensity records *ᵥ v = -v

/-- The estimator and the lower bound on its minus-one multiplicity hold on the actual records. -/
theorem empirical_shadow_law : EmpiricalShadowLaw := by
  intro d m records _
  refine ⟨?_, minus_one_subspace records⟩
  rw [estimatedDensity, gram_eq_effect_sum]
  rfl

/-- Lift the observations made at specified settings to the actual positive effects. -/
def recordEffects {O : Type} {d m : ℕ} (setting : Fin m → O → Fin d → ℂ)
    (tape : Fin m → O) : Fin m → Operator d :=
  fun i => recordedEffect (setting i (tape i))

/-- The sum of the rank-one Born probabilities over a complete setting is one. -/
private theorem complete_born_sum {O : Type} [Fintype O] {d : ℕ}
    (ρ : DensityOperator d) (vectors : O → Fin d → ℂ)
    (complete : (∑ o, recordedEffect (vectors o)) = 1) :
    (∑ o, born ρ.1 (recordedEffect (vectors o))) = 1 := by
  unfold born
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, complete, one_mul, ρ.2.2]
  norm_num

/-- Completeness at each chosen setting normalizes the full vector of observations. -/
theorem recorded_likelihood_mass {O : Type} [Fintype O] {d m : ℕ}
    (ρ : DensityOperator d) (setting : Fin m → O → Fin d → ℂ)
    (complete : ∀ i, (∑ o, recordedEffect (setting i o)) = 1) :
    (∑ tape : Fin m → O, likelihood ρ.1 (recordEffects setting tape)) = 1 := by
  simp only [likelihood, recordEffects]
  rw [← Fintype.prod_sum (fun (i : Fin m) o => born ρ.1 (recordedEffect (setting i o)))]
  exact Finset.prod_eq_one fun i _ => complete_born_sum ρ (setting i) (complete i)

/-- The average squared loss is taken over the joint prior and all observed tapes. -/
def jointRisk {Θ O : Type} [Fintype Θ] [Fintype O] {d m : ℕ} (prior : Θ → ℝ)
    (states : Θ → DensityOperator d) (setting : Fin m → O → Fin d → ℂ)
    (obs : Operator d) (guess : (Fin m → O) → ℝ) : ℝ :=
  ∑ tape, squareRisk (jointMass prior states (recordEffects setting tape))
    (fun θ => born (states θ).1 obs) (guess tape)

/-- The Bayes action for a recorded tape is the trace estimate of its posterior density. -/
def bayesAction {Θ O : Type} [Fintype Θ] {d m : ℕ} (prior : Θ → ℝ)
    (states : Θ → DensityOperator d) (setting : Fin m → O → Fin d → ℂ)
    (obs : Operator d) (tape : Fin m → O) : ℝ :=
  born (posteriorDensity prior states (recordEffects setting tape)) obs

/-- A nonnegative weight with positive total mass recovers its unnormalized risk by scaling. -/
private theorem scale_posterior_risk {Θ : Type} [Fintype Θ] {d m : ℕ} (prior : Θ → ℝ)
    (states : Θ → DensityOperator d) (record : Fin m → Operator d)
    (signal : Θ → ℝ) (action : ℝ)
    (evidence : 0 < ∑ θ, jointMass prior states record θ) :
    squareRisk (jointMass prior states record) signal action =
      (∑ θ, jointMass prior states record θ) *
        squareRisk (posteriorWeight prior states record) signal action := by
  unfold squareRisk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [← mul_assoc]
  congr 1
  unfold posteriorWeight
  field_simp [evidence.ne']

/-- Positive-evidence posterior optimality extends to the unconditioned joint risk,
including tapes of zero probability. -/
theorem joint_bayes_optimal {Θ O : Type} [Fintype Θ] [Fintype O] {d m : ℕ}
    (prior : Θ → ℝ) (prior_nonneg : ∀ θ, 0 ≤ prior θ)
    (states : Θ → DensityOperator d) (setting : Fin m → O → Fin d → ℂ)
    (obs : Operator d) (guess : (Fin m → O) → ℝ) :
    jointRisk prior states setting obs (bayesAction prior states setting obs) ≤
      jointRisk prior states setting obs guess := by
  unfold jointRisk
  apply Finset.sum_le_sum
  intro tape _
  let record := recordEffects setting tape
  let weight := jointMass prior states record
  have nonneg (θ : Θ) : 0 ≤ weight θ :=
    mul_nonneg (prior_nonneg θ) (Finset.prod_nonneg fun i _ =>
      born_nonneg (states θ) (record i) (recorded_effect_positive _))
  change squareRisk weight _ (bayesAction prior states setting obs tape) ≤ squareRisk weight _ (guess tape)
  by_cases hi : 0 < ∑ θ, weight θ
  · rw [scale_posterior_risk prior states record _ _ hi,
      scale_posterior_risk prior states record _ _ hi]
    exact mul_le_mul_of_nonneg_left
      (posterior_optimal prior states record obs hi (guess tape)) hi.le
  · have zero_sum : ∑ θ, weight θ = 0 :=
      le_antisymm (le_of_not_gt hi) (Finset.sum_nonneg fun θ _ => nonneg θ)
    have zero (θ : Θ) : weight θ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nonneg x)).mp zero_sum θ (Finset.mem_univ θ)
    simp [squareRisk, zero]

/-- Exact finite normalization, physical posterior averaging, linear-observable evaluation,
and joint-risk optimality for the fixed chosen settings. -/
def FiniteBornBayesLaw : Prop :=
  ∀ (Θ O : Type) [Fintype Θ] [Fintype O] (d m : ℕ) (prior : Θ → ℝ),
    (∀ θ, 0 ≤ prior θ) → (∑ θ, prior θ) = 1 →
    ∀ (states : Θ → DensityOperator d) (setting : Fin m → O → Fin d → ℂ),
    (∀ i, (∑ o, recordedEffect (setting i o)) = 1) →
    (∑ tape : Fin m → O, ∑ θ, jointMass prior states (recordEffects setting tape) θ) = 1 ∧
    (∀ tape, 0 < (∑ θ, jointMass prior states (recordEffects setting tape) θ) →
      IsDensityOperator (posteriorDensity prior states (recordEffects setting tape)) ∧
      ∀ obs, bayesAction prior states setting obs tape =
        ∑ θ, posteriorWeight prior states (recordEffects setting tape) θ * born (states θ).1 obs) ∧
    ∀ obs guess, jointRisk prior states setting obs (bayesAction prior states setting obs) ≤
      jointRisk prior states setting obs guess

/-- The Born posterior and joint risk statements hold for every complete sequence of settings. -/
theorem finite_born_bayes_law : FiniteBornBayesLaw := by
  intro Θ O _ _ d m prior hprior hmass states setting complete
  refine ⟨?_, ?_, fun obs guess => joint_bayes_optimal prior hprior states setting obs guess⟩
  · rw [Finset.sum_comm]
    simp_rw [jointMass, ← Finset.mul_sum, recorded_likelihood_mass _ setting complete, mul_one]
    exact hmass
  · intro tape evidence
    exact ⟨posterior_density prior states (recordEffects setting tape) hprior
      (fun _ => recorded_effect_positive _) evidence,
      posterior_observable prior states (recordEffects setting tape)⟩

end Qatlib.Papers.BayesianShad20
