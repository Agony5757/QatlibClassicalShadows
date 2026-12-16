/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.FrameMeans
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator

/-!
# Two-way sample splitting for overcomplete POVMs

The data reuse in [MalmiEtAl2024], p. 3 of the
[fixed preprint](https://arxiv.org/pdf/2401.18049v1), gives two scores on the same pair of
independent shot blocks. Each direction fits a valid dual on one block and uses the other
block for empirical scoring. A fixed affine combination has the same Born mean.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.OvercompPovm24.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LocalDualKor26.MainResults.FrameMeans
open scoped BigOperators

variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The original POVM on independent copies of the same density operator. -/
noncomputable def shotBlock (E : FinitePOVM X d) (ρ : Operator d) (hρ : IsDensityOperator ρ) (n : ℕ) :
    FinDist (Fin n → X) :=
  independentSampleLaw (fun _ : Fin n => povmRecordLaw E ρ hρ)

/-- The fitted dual applied to the empirical frequencies of a held-out block. -/
noncomputable def heldOutMean {n : ℕ} (D : X → Operator d) (A : Operator d) (ω : Fin n → X) : ℝ :=
  weightedSampleSum (fun _ => (n : ℝ)⁻¹) (fun _ => coefficient D A) ω

/-- Expand a finite product expectation as an iterated expectation. -/
private theorem pair_expect {T Y : Type} [Fintype T] [Fintype Y]
    (p : FinDist T) (q : FinDist Y) (f : T → Y → ℝ) :
    (FinDist.independentPair p q).expect (fun xy => f xy.1 xy.2) =
      ∑ x, p.prob x * q.expect (f x) := by
  simp [FinDist.expect, Fintype.sum_prod_type, FinDist.independentPair_prob,
    Finset.mul_sum, mul_assoc]

/-- For any fixed training record the held-out empirical average has the same mean
as its single-shot score. -/
theorem held_out_block_mean (E : FinitePOVM X d) (ρ A : Operator d)
    (hρ : IsDensityOperator ρ) (D : X → Operator d) {n : ℕ} (hn : 0 < n) :
    (shotBlock E ρ hρ n).expect (heldOutMean D A) =
      (povmRecordLaw E ρ hρ).expect (coefficient D A) := by
  unfold shotBlock heldOutMean
  rw [independent_weighted_expectation]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Train on an independent block and apply the valid fitted dual to all held-out shots. -/
theorem independent_fit_block_mean {T : Type} [Fintype T] (train : FinDist T)
    (E : FinitePOVM X d) (ρ A : Operator d) (hρ : IsDensityOperator ρ)
    (hA : A.IsHermitian) (D : T → X → Operator d) (valid : ∀ t, IsDual E (D t))
    {n : ℕ} (hn : 0 < n) :
    (FinDist.independentPair train (shotBlock E ρ hρ n)).expect
      (fun xy => heldOutMean (D xy.1) A xy.2) = (Matrix.trace (A * ρ)).re := by
  rw [pair_expect train _ (fun t ω => heldOutMean (D t) A ω)]
  have h := independent_fit_mean train E D valid ρ A hρ hA
  rw [pair_expect train _ (fun t x => coefficient (D t) A x)] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (fun value => train.prob t * value) (held_out_block_mean E ρ A hρ (D t) hn)

/-- Average the two directions on the original, shared pair of shot blocks. -/
noncomputable def crossFitScore {n m : ℕ} (D₁ : (Fin n → X) → X → Operator d)
    (D₂ : (Fin m → X) → X → Operator d) (A : Operator d)
    (weight : ℝ) (xy : (Fin n → X) × (Fin m → X)) : ℝ :=
  weight * heldOutMean (D₁ xy.1) A xy.2 + (1 - weight) * heldOutMean (D₂ xy.2) A xy.1

/-- Source endpoint for the two-way independent split of valid dual-frame fits. -/
def CrossFitMeanSpec : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {d n m : ℕ} (_hn : 0 < n) (_hm : 0 < m)
    (E : FinitePOVM X d) (ρ A : Operator d) (hρ : IsDensityOperator ρ)
    (_hA : A.IsHermitian) (D₁ : (Fin n → X) → X → Operator d)
    (D₂ : (Fin m → X) → X → Operator d)
    (_valid₁ : ∀ x, IsDual E (D₁ x)) (_valid₂ : ∀ y, IsDual E (D₂ y)) (weight : ℝ),
    (FinDist.independentPair (shotBlock E ρ hρ n) (shotBlock E ρ hρ m)).expect
      (crossFitScore D₁ D₂ A weight) = (Matrix.trace (A * ρ)).re

/-- Swapping the two independent shot blocks preserves the fixed affine combination's Born
mean. The two reported scores are both computed on the original pair of blocks. -/
theorem measured_cross_fit_mean : CrossFitMeanSpec := by
  intro X instX decX d n m hn hm E ρ A hρ hA D₁ D₂ valid₁ valid₂ weight
  let p := shotBlock E ρ hρ n
  let q := shotBlock E ρ hρ m
  let forward : (Fin n → X) × (Fin m → X) → ℝ := fun xy =>
    heldOutMean (D₁ xy.1) A xy.2
  let backward : (Fin n → X) × (Fin m → X) → ℝ := fun xy =>
    heldOutMean (D₂ xy.2) A xy.1
  have hForward : (FinDist.independentPair p q).expect forward = (Matrix.trace (A * ρ)).re :=
    independent_fit_block_mean p E ρ A hρ hA D₁ valid₁ hm
  have hSwapped : (FinDist.independentPair p q).expect backward =
      (FinDist.independentPair q p).expect (fun yx => heldOutMean (D₂ yx.1) A yx.2) := by
    change (FinDist.independentPair p q).expect (fun xy => heldOutMean (D₂ xy.2) A xy.1) = _
    rw [pair_expect p q (fun x y => heldOutMean (D₂ y) A x),
      pair_expect q p (fun y x => heldOutMean (D₂ y) A x)]
    simp only [FinDist.expect, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      rw [mul_comm (p.prob x) (q.prob y)]
  have hBackward : (FinDist.independentPair p q).expect backward = (Matrix.trace (A * ρ)).re := by
    rw [hSwapped]
    exact independent_fit_block_mean q E ρ A hρ hA D₂ valid₂ hn
  change (FinDist.independentPair p q).expect
    (fun xy => weight * forward xy + (1 - weight) * backward xy) = _
  have linear :
      (FinDist.independentPair p q).expect (fun xy => weight * forward xy + (1 - weight) * backward xy) =
        weight * (FinDist.independentPair p q).expect forward +
        (1 - weight) * (FinDist.independentPair p q).expect backward := by
    simp only [FinDist.expect, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [linear, hForward, hBackward]
  ring

end Qatlib.Papers.OvercompPovm24.MainResults
