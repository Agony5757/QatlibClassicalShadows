/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Mathlib.Basic.Complex.BigOperators
import QuantumInfo.Channels.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Born posterior means

Equations (3)–(6) of [BayesianShad20] use a product of the Born probabilities
at the recorded settings, normalize the joint mass, and minimize squared
error by its conditional mean. Here the prior has finite support and the
record has positive evidence.
-/

namespace Qatlib.Papers.BayesianShad20.FinitePosterior

open Matrix Qatlib.Foundations.PureStateMath
open scoped ComplexOrder BigOperators

/-- The actual Born factor at a recorded positive effect. -/
noncomputable def born {dim : ℕ} (ρ effect : Operator dim) : ℝ :=
  (Matrix.trace (effect * ρ)).re

/-- The rank-one recorded effect associated to the detected vector. -/
def recordedEffect {dim : ℕ} (state : Fin dim → ℂ) : Operator dim :=
  Matrix.vecMulVec state (star state)

/-- Every recorded rank-one effect is positive semidefinite. -/
theorem recorded_effect_positive {dim : ℕ} (state : Fin dim → ℂ) :
    (recordedEffect state).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star state

/-- The projectorized trace factor is the Born quadratic form in Eq. (3). -/
theorem recorded_born {dim : ℕ} (ρ : Operator dim) (state : Fin dim → ℂ) :
    born ρ (recordedEffect state) = ((star state) ⬝ᵥ (ρ *ᵥ state)).re := by
  unfold born recordedEffect
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Born factors of physical densities and positive effects are nonnegative. -/
theorem born_nonneg {dim : ℕ} (ρ : DensityOperator dim) (effect : Operator dim)
    (positive : effect.PosSemidef) : 0 ≤ born ρ.1 effect :=
  (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg positive ρ.2.1)).1

/-- The product likelihood in Eq. (3) conditioned on the chosen settings. -/
noncomputable def likelihood {dim shots : ℕ} (ρ : Operator dim) (record : Fin shots → Operator dim) :
    ℝ := ∏ index, born ρ (record index)

/-- Probability mass of the record and parameter before posterior normalization. -/
noncomputable def jointMass {dim shots : ℕ} {θ : Type*} (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim) (parameter : θ) : ℝ :=
  prior parameter * likelihood (states parameter).1 record

/-- Equation (4) restricted to a finite prior and the fixed observed record. -/
noncomputable def posteriorWeight {dim shots : ℕ} {θ : Type*} [Fintype θ] (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim) (parameter : θ) : ℝ :=
  jointMass prior states record parameter / (∑ y, jointMass prior states record y)

/-- At positive evidence, posterior weights are nonnegative. -/
theorem posterior_nonneg {dim shots : ℕ} {θ : Type*} [Fintype θ] (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim)
    (prior_nonneg : ∀ y, 0 ≤ prior y) (record_positive : ∀ i, (record i).PosSemidef)
    (evidence : 0 < ∑ y, jointMass prior states record y) (parameter : θ) :
    0 ≤ posteriorWeight prior states record parameter := by
  apply div_nonneg _ evidence.le
  exact mul_nonneg (prior_nonneg _) (Finset.prod_nonneg fun i _ =>
    born_nonneg (states parameter) (record i) (record_positive i))

/-- Positive evidence normalizes the posterior weights to total one. -/
theorem posterior_mass {dim shots : ℕ} {θ : Type*} [Fintype θ] (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim)
    (evidence : 0 < ∑ y, jointMass prior states record y) :
    (∑ x, posteriorWeight prior states record x) = 1 := by
  unfold posteriorWeight
  rw [← Finset.sum_div, div_self evidence.ne']

/-- The density-valued Bayes estimator in Eq. (5). -/
noncomputable def posteriorDensity {dim shots : ℕ} {θ : Type*} [Fintype θ] (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim) : Operator dim :=
  ∑ x, posteriorWeight prior states record x • (states x).1

/-- The positive-evidence posterior mean is a physical density. -/
theorem posterior_density {dim shots : ℕ} {θ : Type*} [Fintype θ] (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim)
    (prior_nonneg : ∀ y, 0 ≤ prior y) (record_positive : ∀ i, (record i).PosSemidef)
    (evidence : 0 < ∑ y, jointMass prior states record y) :
    IsDensityOperator (posteriorDensity prior states record) := by
  constructor
  · apply Matrix.posSemidef_sum
    intro y _
    exact (states y).2.1.smul
      (posterior_nonneg prior states record prior_nonneg record_positive evidence y)
  · unfold posteriorDensity
    simp only [Matrix.trace_sum, Matrix.trace_smul]
    have state_trace (x : θ) : Matrix.trace (states x).1 = 1 := (states x).2.2
    simp only [state_trace, Complex.real_smul, mul_one]
    rw [← Complex.ofReal_sum, posterior_mass prior states record evidence]
    norm_num

/-- The posterior mean of any real observable is its trace against the mean density. -/
theorem posterior_observable {dim shots : ℕ} {θ : Type*} [Fintype θ] (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim) (obs : Operator dim) :
    born (posteriorDensity prior states record) obs =
      ∑ x, posteriorWeight prior states record x * born (states x).1 obs := by
  unfold born posteriorDensity
  rw [Finset.mul_sum, Matrix.trace_sum]
  change Complex.reAddGroupHom (∑ x, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  change (Matrix.trace (obs * (posteriorWeight prior states record y • (states y).1))).re = _
  simp [Matrix.trace_smul, Complex.real_smul, Complex.mul_re]

/-- Mean of a finite weighted real observable. -/
noncomputable def weightedMean {θ : Type*} [Fintype θ] (weight signal : θ → ℝ) : ℝ :=
  ∑ x, weight x * signal x

/-- The conditional square loss of a real action. -/
noncomputable def squareRisk {θ : Type*} [Fintype θ] (weight signal : θ → ℝ) (action : ℝ) : ℝ :=
  ∑ x, weight x * (action - signal x)^2

/-- The exact excess conditional loss is the squared deviation from the posterior mean. -/
theorem risk_decomposition {θ : Type*} [Fintype θ] (weight signal : θ → ℝ)
    (mass : ∑ x, weight x = 1) (action : ℝ) :
    squareRisk weight signal action =
      squareRisk weight signal (weightedMean weight signal) + (action - weightedMean weight signal)^2 := by
  set mean := weightedMean weight signal
  have centered : ∑ x, weight x * (mean - signal x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul]
    exact sub_self mean
  have expansion (x : θ) :
      weight x * (action - signal x)^2 =
        (weight x * (mean - signal x)^2 + weight x * (action - mean)^2) +
          (2 * (action - mean)) * (weight x * (mean - signal x)) := by ring
  simp only [squareRisk, expansion, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, mass, centered, one_mul, mul_zero, add_zero]

/-- The trace estimate minimizes the square loss at every positive-evidence observed record. -/
theorem posterior_optimal {dim shots : ℕ} {θ : Type*} [Fintype θ] (prior : θ → ℝ)
    (states : θ → DensityOperator dim) (record : Fin shots → Operator dim)
    (obs : Operator dim) (evidence : 0 < ∑ y, jointMass prior states record y) (action : ℝ) :
    squareRisk (posteriorWeight prior states record) (fun x => born (states x).1 obs)
        (born (posteriorDensity prior states record) obs) ≤
      squareRisk (posteriorWeight prior states record) (fun x => born (states x).1 obs) action := by
  rw [posterior_observable]
  change squareRisk _ _ (weightedMean _ _) ≤ _
  rw [risk_decomposition _ _ (posterior_mass prior states record evidence) action]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Qatlib.Papers.BayesianShad20.FinitePosterior
