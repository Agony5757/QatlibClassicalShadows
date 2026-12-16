/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
import Mathlib.Tactic

/-!
# Local Pauli-word variance under gate-dependent noise

[GateNoiseShad23](https://arxiv.org/abs/2310.19947v3), Theorem 4 and Appendix E,
Eq. (E37). Independent uniform Pauli axes determine the product measurement.
The record retains a further gate label sampled conditionally on those axes.
An arbitrary trace-preserving completely positive map indexed by both inputs
acts on the prepared state before the ideal measurement. The Pauli-word
estimator uses the ideal local inverse.

Its squared score depends only on the axes. Summing the actual Born law over
signs yields an exact second moment and a variance bound independently of
any noise calibration. The reduction from a specific Clifford implementation
to the signed Pauli measurement, and general observable bounds, are separate.
-/

@[expose] public section

namespace Qatlib.Papers.GateNoiseShad23.MainResults.LocalPauliVariance

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A uniform draw of one of the three measurement axes. -/
noncomputable def axisUniform : FinDist (Fin 3) where
  prob _ := 1 / 3
  nonneg _ := by norm_num
  sum_one := by norm_num

/-- The label, measurement axes and signs retained by one shot. -/
abbrev GateRecord (G : Type) (n : ℕ) := (Fin n → Fin 3) × G × Reg n

/-- The Born law of the signs conditional on fixed local axes. -/
noncomputable def signLaw (n : ℕ) (a : Fin n → Fin 3) (σ : Operator (2 ^ n))
    (hσ : IsDensityOperator σ) : FinDist (Reg n) where
  prob b := (3 : ℝ) ^ n * (tensorPauliLaw n σ hσ).prob (fun i => (a i, b i))
  nonneg b := mul_nonneg (by positivity) ((tensorPauliLaw n σ hσ).nonneg _)
  sum_one := by
    rw [← Finset.mul_sum, tensorPauliLaw_axis_mass]
    exact mul_one_div_cancel (by positivity)

/-- The conditional sign mass is the Born probability of the fixed-axis circuit branch. -/
theorem sign_law_prob (n : ℕ) (a : Fin n → Fin 3) (σ : Operator (2 ^ n))
    (hσ : IsDensityOperator σ) (b : Reg n) :
    (signLaw n a σ hσ).prob b =
      let leaf := observedLeaf 1 (tensorPauliProgram n a) (tensorPauliLeaf n a b)
      (Matrix.trace (leaf.operator * σ * leaf.operatorᴴ)).re := by
  change (3 : ℝ) ^ n * (tensorPauliLaw n σ hσ).prob (fun i => (a i, b i)) = _
  rw [(tensor_pauli_born_record_law n σ hσ (fun i => (a i, b i))).2.1]
  simp only [_root_.zpow_neg, zpow_natCast, ← mul_assoc]
  rw [mul_inv_cancel₀ (by positivity : (3 : ℝ) ^ n ≠ 0), one_mul]

/-- Uniform axes followed by a retained conditional gate label and an actual right-noise
density update before the ideal readout. -/
noncomputable def noisyRecord {G : Type} [Fintype G] (n : ℕ)
    (labels : (Fin n → Fin 3) → FinDist G)
    (noise : (Fin n → Fin 3) → G → QuantumChannel (2 ^ n) (2 ^ n))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) : FinDist (GateRecord G n) :=
  jointLaw (independentSampleLaw (fun _ : Fin n => axisUniform)) (fun a =>
    jointLaw (labels a) (fun g =>
      signLaw n a ((noise a g).map ρ) ((noise a g).preservesDensity hρ)))

/-- The gate label and the signs are generated from the same noisy measurement branch. -/
theorem noisy_record_prob {G : Type} [Fintype G] (n : ℕ)
    (labels : (Fin n → Fin 3) → FinDist G)
    (noise : (Fin n → Fin 3) → G → QuantumChannel (2 ^ n) (2 ^ n))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (a : Fin n → Fin 3) (g : G) (b : Reg n) :
    (noisyRecord n labels noise ρ hρ).prob (a, g, b) =
      (1 / (3 : ℝ) ^ n) * (labels a).prob g *
        (Matrix.trace ((observedLeaf 1 (tensorPauliProgram n a)
          (tensorPauliLeaf n a b)).operator * (noise a g).map ρ *
          (observedLeaf 1 (tensorPauliProgram n a)
            (tensorPauliLeaf n a b)).operatorᴴ)).re := by
  have ha : (independentSampleLaw (fun _ : Fin n => axisUniform)).prob a =
      1 / (3 : ℝ) ^ n := by
    simp [independentSampleLaw, axisUniform]
  simp only [noisyRecord, jointLaw, ha, sign_law_prob, mul_assoc]

/-- The ideal inverse score for a Pauli word, evaluated on the retained noisy record. -/
def wordScore {G : Type} {n : ℕ} (w : Fin n → Option (Fin 3)) (z : GateRecord G n) : ℝ :=
  tensorPauliValue w (fun i => (z.1 i, z.2.2 i))

/-- The second moment's local payoff is independent of the reported sign. -/
def localSquare : Option (Fin 3) → Fin 3 → ℝ
  | none, _ => 1
  | some p, a => if a = p then 9 else 0

/-- Squaring the Pauli-word score removes all dependence on the observed signs and gate label. -/
theorem word_score_sq {G : Type} {n : ℕ} (w : Fin n → Option (Fin 3)) (z : GateRecord G n) :
    wordScore w z ^ 2 = ∏ i, localSquare (w i) (z.1 i) := by
  simp only [wordScore, tensorPauliValue, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [tensorPauliLocalValue_sq]
  cases w i <;> rfl

/-- The uniform one-axis squared payoff averages to three for a nonidentity factor. -/
private theorem local_square_average (p : Option (Fin 3)) :
    (∑ a, axisUniform.prob a * localSquare p a) = 3 ^ (if p.isSome then 1 else 0 : ℕ) := by
  cases p with
  | none => norm_num [axisUniform, localSquare]
  | some p =>
    simp only [axisUniform, localSquare, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Option.isSome_some, pow_one]
    norm_num

/-- Conditional expectations sum the retained joint probability in order. -/
private theorem joint_expect {S A : Type} [Fintype S] [Fintype A]
    (μ : FinDist S) (p : S → FinDist A) (f : S × A → ℝ) :
    (jointLaw μ p).expect f = μ.expect (fun s => (p s).expect (fun a => f (s, a))) := by
  simp only [FinDist.expect, jointLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The true second moment remains three to the support size under arbitrary right CPTP maps
indexed by the retained local gate. -/
theorem noisy_pauli_second_moment {G : Type} [Fintype G] (n : ℕ)
    (labels : (Fin n → Fin 3) → FinDist G)
    (noise : (Fin n → Fin 3) → G → QuantumChannel (2 ^ n) (2 ^ n))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) :
    (noisyRecord n labels noise ρ hρ).expect (fun z => wordScore w z ^ 2) =
      (3 : ℝ) ^ tensorPauliWeight w := by
  classical
  unfold noisyRecord
  simp only [joint_expect, word_score_sq, FinDist.expect_const]
  rw [independentSampleLaw_expect_prod]
  simp only [local_square_average, Finset.prod_pow_eq_pow_sum, tensorPauliWeight]

/-- The local Pauli-word variance equals the noise-independent second moment minus the
square of the actual noisy mean. -/
theorem noisy_pauli_variance {G : Type} [Fintype G] (n : ℕ)
    (labels : (Fin n → Fin 3) → FinDist G)
    (noise : (Fin n → Fin 3) → G → QuantumChannel (2 ^ n) (2 ^ n))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) :
    (noisyRecord n labels noise ρ hρ).variance (wordScore w) =
      (3 : ℝ) ^ tensorPauliWeight w - ((noisyRecord n labels noise ρ hρ).expect (wordScore w)) ^ 2 := by
  classical
  rw [FinDist.variance_eq_expect_sq_sub, noisy_pauli_second_moment]

/-- The source's Pauli-word variance upper bound on the measured gate-dependent law. -/
theorem noisy_pauli_variance_le {G : Type} [Fintype G] (n : ℕ)
    (labels : (Fin n → Fin 3) → FinDist G)
    (noise : (Fin n → Fin 3) → G → QuantumChannel (2 ^ n) (2 ^ n))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)) :
    (noisyRecord n labels noise ρ hρ).variance (wordScore w) ≤
      (3 : ℝ) ^ tensorPauliWeight w := by
  classical
  rw [noisy_pauli_variance]
  exact sub_le_self _ (sq_nonneg _)

/-- A closed source target for the real local Pauli-word score of Theorem 4. -/
def LocalPauliVarianceSpec : Prop :=
  ∀ (G : Type) [Fintype G] (n : ℕ) (labels : (Fin n → Fin 3) → FinDist G)
    (noise : (Fin n → Fin 3) → G → QuantumChannel (2 ^ n) (2 ^ n))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3)),
    (noisyRecord n labels noise ρ hρ).expect (fun z => wordScore w z ^ 2) =
        (3 : ℝ) ^ tensorPauliWeight w ∧
      (noisyRecord n labels noise ρ hρ).variance (wordScore w) ≤ (3 : ℝ) ^ tensorPauliWeight w

/-- The actual Born-record second moment implies the stated variance target. -/
theorem proves_local_pauli_variance : LocalPauliVarianceSpec :=
  fun _ _ n labels noise ρ hρ w =>
    ⟨noisy_pauli_second_moment n labels noise ρ hρ w,
      noisy_pauli_variance_le n labels noise ρ hρ w⟩

end Qatlib.Papers.GateNoiseShad23.MainResults.LocalPauliVariance
