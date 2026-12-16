/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MultiShotShad22.MainResults.PauliRepeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Born mean of the inverse-coverage Pauli estimator

Section III B, Eqs. (11) and (12), of the [fixed preprint](https://arxiv.org/abs/2312.07497v1)
weights the product of the measured signs on the supported Pauli sites. The basis
distribution is arbitrary and the conditional outcomes come from the same
physical density operator. A target word needs positive coverage.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Qatlib.Papers.DuttCSHORE23

open Matrix Qatlib
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.MultiShotShad22.MainResults
open scoped BigOperators Classical

/-- A setting hits a Pauli word when it agrees with every nonidentity factor. -/
def Covers {n : ℕ} (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3) : Prop :=
  ∀ i j, w i = some j → a i = j

/-- The marginal eigenvalue sign read from a single local-basis outcome. -/
def wordSign {n : ℕ} (w : Fin n → Option (Fin 3)) (b : Reg n) : ℝ :=
  ∏ i, if (w i).isSome then (if b i then 1 else -1) else 1

/-- The probability that a basis drawn from the query distribution covers the word. -/
def pauliCoverage {n : ℕ} (β : FinDist (Fin n → Fin 3)) (w : Fin n → Option (Fin 3)) : ℝ :=
  ∑ a, if Covers w a then β.prob a else 0

/-- The weighted score of an actual record from Eq. (12). -/
def weightedPauliRecord {n : ℕ} (β : FinDist (Fin n → Fin 3)) (w : Fin n → Option (Fin 3))
    (z : (Fin n → Fin 3) × Reg n) : ℝ :=
  if Covers w z.1 then wordSign w z.2 / pauliCoverage β w else 0

/-- The eigenvalue sign measured at one site, with identity sites omitted. -/
private def localSign (w : Option (Fin 3)) (b : Bool) : ℝ :=
  if w.isSome then (if b then 1 else -1) else 1

/-- For a covering axis the signed local effects sum to the Pauli factor. -/
private theorem local_sign_effect (w : Option (Fin 3)) (a : Fin 3)
    (cover : ∀ j, w = some j → a = j) :
    (∑ b : Bool, (localSign w b : ℂ) • PauliProjector a b) = tensorPauliWordFactor w := by
  cases w with
  | none =>
    simpa [localSign, tensorPauliWordFactor] using pauliProjector_sum a
  | some j =>
    have ha := cover j rfl
    subst a
    rw [sum_bool]
    simp only [localSign, Option.isSome_some, ite_true, Bool.false_eq_true, ite_false,
      Complex.ofReal_neg, Complex.ofReal_one, tensorPauliWordFactor, neg_smul, PauliProjector]
    module

/-- The conditional outcome distribution is the Born law of the product of basis projectors. -/
private theorem conditional_born_mass (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (a : Fin n → Fin 3) (b : Reg n) :
    ((pauliSignLaw n ρ hρ a).prob b : ℂ) =
      Matrix.trace ((tensorPauliProduct n fun i => PauliProjector (a i) (b i)) * ρ) := by
  have heffect :
      (3 : ℂ) ^ n • ((tensorPauliKraus n (fun i => (a i, b i)))ᴴ *
        tensorPauliKraus n (fun i => (a i, b i))) =
        tensorPauliProduct n (fun i => PauliProjector (a i) (b i)) := by
    rw [tensorPauliKraus_effect, tensorPauliProduct_smul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
    rw [← mul_pow]
    norm_num
  change ((3 ^ n * (tensorPauliLaw n ρ hρ).prob (fun i => (a i, b i)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, tensorPauliLaw_complex_mass,
    ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, heffect]

/-- In every covering basis, the actual marginal sign has the target Pauli expectation. -/
theorem covering_basis_mean (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3) (covers : Covers w a) :
    (pauliSignLaw n ρ hρ a).expect (wordSign w) = (Matrix.trace (tensorPauliWord n w * ρ)).re := by
  have score (b : Reg n) :
      (wordSign w b : ℂ) • tensorPauliProduct n (fun i => PauliProjector (a i) (b i)) =
        tensorPauliProduct n (fun i => (localSign (w i) (b i) : ℂ) • PauliProjector (a i) (b i)) := by
    rw [tensorPauliProduct_smul]
    simp only [wordSign, localSign, Complex.ofReal_prod]
  have total :
      (∑ b : Reg n, (wordSign w b : ℂ) •
        tensorPauliProduct n (fun i => PauliProjector (a i) (b i))) = tensorPauliWord n w := by
    simp_rw [score]
    rw [tensorPauliProduct_sum (n := n) (fun (i : Fin n) (b : Bool) =>
      (localSign (w i) b : ℂ) • PauliProjector (a i) b)]
    simp only [local_sign_effect (w _) (a _) (covers _), tensorPauliWord]
  have h := congrArg (fun A : Operator (2 ^ n) => (Matrix.trace (A * ρ)).re) total
  simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← conditional_born_mass n ρ hρ a, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h
  simpa only [FinDist.expect, mul_comm] using h

/-- The retained basis and local sign record produced by a single weighted shot. -/
def bornWeightedLaw (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (β : FinDist (Fin n → Fin 3)) : FinDist ((Fin n → Fin 3) × Reg n) :=
  jointLaw β (pauliSignLaw n ρ hρ)

/-- Dividing a covering sign by the coverage probability gives an unbiased single shot. -/
theorem weighted_born_mean (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (β : FinDist (Fin n → Fin 3)) (w : Fin n → Option (Fin 3)) (h : 0 < pauliCoverage β w) :
    (bornWeightedLaw n ρ hρ β).expect (weightedPauliRecord β w) =
      (Matrix.trace (tensorPauliWord n w * ρ)).re := by
  let mean := (Matrix.trace (tensorPauliWord n w * ρ)).re
  have hmean (a : Fin n → Fin 3) :
      (pauliSignLaw n ρ hρ a).expect (fun b => weightedPauliRecord β w (a,b)) =
        if Covers w a then mean / pauliCoverage β w else 0 := by
    by_cases ha : Covers w a
    · simp_rw [weightedPauliRecord, ha, ite_true]
      simp only [FinDist.expect, ← mul_div_assoc, ← Finset.sum_div]
      rw [← FinDist.expect, covering_basis_mean n ρ hρ w a ha]
    · simp [FinDist.expect, weightedPauliRecord, ha]
  change (jointLaw β (pauliSignLaw n ρ hρ)).expect (weightedPauliRecord β w) = mean
  have expand :
      (jointLaw β (pauliSignLaw n ρ hρ)).expect (weightedPauliRecord β w) =
        β.expect (fun a => (pauliSignLaw n ρ hρ a).expect (fun b => weightedPauliRecord β w (a,b))) := by
    simp only [FinDist.expect, jointLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rw [expand]
  simp_rw [hmean]
  calc
    _ = pauliCoverage β w * (mean / pauliCoverage β w) := by
      unfold FinDist.expect pauliCoverage
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : Covers w a <;> simp [ha]
    _ = mean := by field_simp

/-- The Born-record formulation of the source average for every positive sampling budget. -/
def WeightedPauliLaw : Prop :=
  ∀ (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (β : FinDist (Fin n → Fin 3)) (w : Fin n → Option (Fin 3)),
    0 < pauliCoverage β w → ∀ M : ℕ, 0 < M →
    (independentSampleLaw (fun _ : Fin M => bornWeightedLaw n ρ hρ β)).expect
      (FinDist.avg (weightedPauliRecord β w)) = (Matrix.trace (tensorPauliWord n w * ρ)).re

/-- The empirical average in Eq. (12) has the correct Born mean. -/
theorem weighted_pauli_law : WeightedPauliLaw := by
  intro n ρ hρ β w h M hM
  change (∑ ω : Fin M → ((Fin n → Fin 3) × Reg n),
      (bornWeightedLaw n ρ hρ β).probOf ω * (FinDist.avg (weightedPauliRecord β w)) ω) = _
  rw [(bornWeightedLaw n ρ hρ β).expect_avg (weightedPauliRecord β w) hM]
  exact weighted_born_mean n ρ hρ β w h

end Qatlib.Papers.DuttCSHORE23
