/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.MeasurementStatisticsExt
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
import Mathlib.Tactic

/-!
# Signed finite POVM records for probabilistic error cancellation

[QemShadows23](https://arxiv.org/abs/2305.04956v2), Lemma 1, Theorem 1,
and Lemmas 2–3. A real quasiprobability decomposition represents the target
density operator as a signed sum of realizable density operators. A shot
samples one term by its normalized absolute coefficient and measures that term
with a common finite POVM. Its reconstruction uses the inverse frame of that
same POVM; the sign and overhead are applied in classical postprocessing.

The signed first moment recovers the target. The second moment uses the
absolute-coefficient mixture of the physical term laws. A calibrated or ideal
measurement may be supplied as the common actual POVM with a bijective frame.
Learning that measurement or finding the circuit decomposition is separate.
-/

@[expose] public section

namespace Qatlib.Papers.QemShadows23.MainResults.SignedPovm

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped BigOperators ComplexOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {K O : Type} [Fintype K] [Fintype O] {D : ℕ}

/-- The one-norm of the quasiprobability coefficients. -/
noncomputable def overhead (g : K → ℝ) : ℝ := ∑ k, |g k|

/-- The term-drawing probability is the absolute coefficient divided by the nonzero overhead. -/
noncomputable def termLaw (g : K → ℝ) (hg : 0 < overhead g) : FinDist K where
  prob k := |g k| / overhead g
  nonneg k := div_nonneg (abs_nonneg _) hg.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hg.ne'

/-- The signed postprocessing multiplier, including the zero-coefficient convention. -/
noncomputable def gain (g : K → ℝ) (k : K) : ℝ :=
  if g k < 0 then -overhead g else if g k = 0 then 0 else overhead g

/-- A signed reweighting of the term probability recovers the original coefficient. -/
theorem term_prob_mul_gain (g : K → ℝ) (hg : 0 < overhead g) (k : K) :
    (termLaw g hg).prob k * gain g k = g k := by
  change |g k| / overhead g * gain g k = g k
  rcases lt_trichotomy (g k) 0 with h | h | h
  · simp only [gain, h, ite_true, abs_of_neg h]
    field_simp [hg.ne']
  · simp [gain, h]
  · simp only [gain, not_lt.mpr h.le, h.ne', ite_false, abs_of_pos h]
    exact div_mul_cancel₀ _ hg.ne'

/-- Squaring the gain leaves only the squared overhead on every positive-mass term. -/
theorem term_prob_mul_gain_sq (g : K → ℝ) (hg : 0 < overhead g) (k : K) :
    (termLaw g hg).prob k * gain g k ^ 2 = overhead g ^ 2 * (termLaw g hg).prob k := by
  change |g k| / overhead g * gain g k ^ 2 =
    overhead g ^ 2 * (|g k| / overhead g)
  rcases lt_trichotomy (g k) 0 with h | h | h
  · simp only [gain, h, ite_true, neg_sq]
    ring
  · simp [gain, h]
  · simp only [gain, not_lt.mpr h.le, h.ne', ite_false]
    ring

/-- The physical record retains both the drawn circuit index and its Born outcome. -/
noncomputable def pecRecord (E : FinitePOVM O D) (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k)) : FinDist (K × O) :=
  jointLaw (termLaw g hg) (fun k => povmRecordLaw E (ρ k) (hρ k))

/-- The joint mass is the term probability times the Born trace for that same circuit. -/
theorem pec_record_prob (E : FinitePOVM O D) (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k)) (k : K) (o : O) :
    (pecRecord E g hg ρ hρ).prob (k, o) =
      (|g k| / overhead g) * (Matrix.trace (E.effect o * ρ k)).re := rfl

/-- The signed snapshot is a classical matrix scaled after measurement. -/
noncomputable def signedSnapshot (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (z : K × O) : Operator D :=
  (gain g z.1 : ℂ) • povmSnapshot E hM z.2

/-- The real signed estimator of an observable on one measured record. -/
noncomputable def signedScore (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (A : Operator D)
    (z : K × O) : ℝ := gain g z.1 * povmStatistic E hM A z.2

/-- The signed score is the real trace pairing of the source's signed snapshot. -/
theorem signed_score_trace (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (A : Operator D)
    (z : K × O) :
    signedScore E hM g A z = (Matrix.trace (A * signedSnapshot E hM g z)).re := by
  simp [signedScore, signedSnapshot, povmStatistic, Matrix.trace_smul, Complex.mul_re]

/-- The unsigned sampling mixture of circuit outputs. Its coefficients are the physical term probabilities. -/
noncomputable def averagePreparation (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) : Operator D := ∑ k, ((termLaw g hg).prob k : ℂ) • ρ k

/-- The absolute-coefficient mixture is a physical density operator. -/
theorem average_preparation_density (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k)) :
    IsDensityOperator (averagePreparation g hg ρ) := by
  unfold averagePreparation
  constructor
  · apply Matrix.posSemidef_sum
    intro k _
    exact (hρ k).1.smul (Complex.zero_le_real.mpr ((termLaw g hg).nonneg k))
  · rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, fun k => (hρ k).2, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, (termLaw g hg).sum_one, Complex.ofReal_one]

/-- Matrix trace pairing with a finite real linear combination. -/
private theorem trace_real_sum (A : Operator D) (c : K → ℝ) (B : K → Operator D) :
    (Matrix.trace (A * ∑ k, (c k : ℂ) • B k)).re =
      ∑ k, c k * (Matrix.trace (A * B k)).re := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.trace_smul, Complex.mul_re]

/-- Conditional expectations sum the retained joint probabilities in order. -/
private theorem joint_expect {S T : Type} [Fintype S] [Fintype T]
    (μ : FinDist S) (p : S → FinDist T) (f : S × T → ℝ) :
    (jointLaw μ p).expect f = μ.expect (fun s => (p s).expect (fun y => f (s, y))) := by
  simp only [FinDist.expect, jointLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Pulling a fixed scalar through the expectation of a real score. -/
private theorem expect_mul (p : FinDist O) (c : ℝ) (v : O → ℝ) :
    p.expect (fun o => c * v o) = c * p.expect v := by
  unfold FinDist.expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  ring

/-- The exact signed snapshot mean is the signed sum of the realized circuit outputs. -/
theorem signed_snapshot_mean (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k)) :
    ∑ z : K × O, ((pecRecord E g hg ρ hρ).prob z : ℂ) • signedSnapshot E hM g z =
      ∑ k, (g k : ℂ) • ρ k := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ o : O, ((((termLaw g hg).prob k * gain g k : ℝ) : ℂ) •
        (((povmRecordLaw E (ρ k) (hρ k)).prob o : ℂ) • povmSnapshot E hM o)) := by
      apply Finset.sum_congr rfl
      intro o _
      simp only [pecRecord, jointLaw, signedSnapshot, Complex.ofReal_mul, smul_smul]
      congr 1
      ring
    _ = _ := by rw [← Finset.smul_sum, povmSnapshot_reconstruction, term_prob_mul_gain]

/-- The signed score is unbiased whenever the physical preparations realize the signed decomposition. -/
theorem signed_score_mean (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k))
    (ideal A : Operator D) (hdecomp : ∑ k, (g k : ℂ) • ρ k = ideal) :
    (pecRecord E g hg ρ hρ).expect (signedScore E hM g A) = (Matrix.trace (A * ideal)).re := by
  unfold pecRecord
  rw [joint_expect, ← hdecomp, trace_real_sum]
  simp only [signedScore, expect_mul, povm_expect_statistic]
  unfold FinDist.expect
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, term_prob_mul_gain]

/-- The exact signed raw second moment is the squared overhead times the moment effect
evaluated on the unsigned sampling mixture. -/
theorem signed_score_second_moment (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k)) (A : Operator D) :
    (pecRecord E g hg ρ hρ).expect (fun z => signedScore E hM g A z ^ 2) =
      overhead g ^ 2 * (Matrix.trace (povmMomentEffect E hM A * averagePreparation g hg ρ)).re := by
  unfold pecRecord averagePreparation
  rw [joint_expect, trace_real_sum]
  simp only [signedScore, mul_pow, expect_mul, povm_expect_statistic_sq]
  unfold FinDist.expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, term_prob_mul_gain_sq, mul_assoc]

/-- The source's squared shadow norm as the supremum of real second moments over density inputs. -/
noncomputable def shadowBound (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (A : Operator D) : ℝ :=
  sSup {x : ℝ | ∃ σ : Operator D, IsDensityOperator σ ∧
    x = (Matrix.trace (povmMomentEffect E hM A * σ)).re}

/-- Raw POVM moments are bounded above uniformly by the sum of the squared scores. -/
private theorem shadow_values_bounded (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (A : Operator D) :
    BddAbove {x : ℝ | ∃ σ : Operator D, IsDensityOperator σ ∧
      x = (Matrix.trace (povmMomentEffect E hM A * σ)).re} := by
  refine ⟨∑ o : O, povmStatistic E hM A o ^ 2, ?_⟩
  intro x hx
  rcases hx with ⟨σ, hσ, rfl⟩
  rw [← povm_expect_statistic_sq E hM σ hσ A]
  unfold FinDist.expect
  apply Finset.sum_le_sum
  intro o _
  have probability_le_one : (povmRecordLaw E σ hσ).prob o ≤ 1 := by
    calc
      _ ≤ ∑ z : O, (povmRecordLaw E σ hσ).prob z :=
        Finset.single_le_sum (fun z _ => (povmRecordLaw E σ hσ).nonneg z) (Finset.mem_univ o)
      _ = 1 := (povmRecordLaw E σ hσ).sum_one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right probability_le_one (sq_nonneg _)

/-- The signed variance is bounded by the squared overhead times the source's density-state
second-moment supremum. -/
theorem signed_score_variance_le (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k)) (A : Operator D) :
    (pecRecord E g hg ρ hρ).variance (signedScore E hM g A) ≤
      overhead g ^ 2 * shadowBound E hM A := by
  classical
  rw [FinDist.variance_eq_expect_sq_sub, signed_score_second_moment]
  refine (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [averagePreparation, trace_real_sum]
  calc
    _ ≤ ∑ k, (termLaw g hg).prob k * shadowBound E hM A := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ ((termLaw g hg).nonneg k)
      exact le_csSup (shadow_values_bounded E hM A) ⟨ρ k, hρ k, rfl⟩
    _ = _ := by rw [← Finset.sum_mul, (termLaw g hg).sum_one, one_mul]

/-- The closed source target for signed reconstruction and observable variance on measured records. -/
def SignedPovmSpec : Prop :=
  ∀ (K O : Type) [Fintype K] [Fintype O] (D : ℕ) (E : FinitePOVM O D)
    (hM : Function.Bijective (povmMeasurementMap E)) (g : K → ℝ) (hg : 0 < overhead g)
    (ρ : K → Operator D) (hρ : ∀ k, IsDensityOperator (ρ k)) (ideal A : Operator D),
    (∑ k, (g k : ℂ) • ρ k = ideal) →
      (∑ z : K × O, ((pecRecord E g hg ρ hρ).prob z : ℂ) • signedSnapshot E hM g z = ideal) ∧
      (pecRecord E g hg ρ hρ).expect (signedScore E hM g A) = (Matrix.trace (A * ideal)).re ∧
      (pecRecord E g hg ρ hρ).variance (signedScore E hM g A) ≤ overhead g ^ 2 * shadowBound E hM A

/-- The exact measured snapshot and score mean and the variance bound discharge the source target. -/
theorem proves_signed_povm : SignedPovmSpec :=
  fun _ _ _ _ _ E hM g hg ρ hρ ideal A hdecomp =>
    ⟨(signed_snapshot_mean E hM g hg ρ hρ).trans hdecomp,
      signed_score_mean E hM g hg ρ hρ ideal A hdecomp,
      signed_score_variance_le E hM g hg ρ hρ A⟩

end Qatlib.Papers.QemShadows23.MainResults.SignedPovm
