/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.RotatedBornRecords
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.BatchMedianConfidence
import Mathlib.Tactic

/-!
# Symmetry calibration of the noisy shadow ratio

[ZhaoMiyakeSym24], equations (66)–(69), (76) and Appendix A. The fixed
channel acts after the sampled ideal rotation. The observed setting and
computational readout feed both scores. A common population sector gain
cancels in the ratio. Relative errors below one keep the empirical
denominator separated from zero.

[Fixed source](https://arxiv.org/pdf/2310.03071v3)
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.SymAdjShadow24.SymmetryRatio

open Qatlib Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical ComplexOrder

set_option autoImplicit false

/-- Unitary conjugation preserves both positivity and the trace of the state. -/
theorem rotation_density {D : ℕ} {U ρ : Operator D}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hρ : IsDensityOperator ρ) :
    IsDensityOperator (U * ρ * Uᴴ) := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hU
  change Uᴴ * U = 1 at h
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_comm (U * ρ) Uᴴ, ← Matrix.mul_assoc, h, one_mul, hρ.2]

/-- The sampled unitary label and the computational readout after one fixed channel. -/
def noisyShadowRecord {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (E : QuantumChannel D D) (ρ : Operator D) (hρ : IsDensityOperator ρ) : FinDist (S × Fin D) :=
  jointLaw μ fun u => rotatedBornLaw (fun _ : Unit => (1 : Operator D))
    (fun _ => by simp)
    (E.map (U u * ρ * (U u)ᴴ)) (E.preservesDensity (rotation_density (hU u) hρ)) ()

/-- The actual record weight is the setting mass times the diagonal of the
post-rotation noisy state. -/
theorem noisy_record_born {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (E : QuantumChannel D D) (ρ : Operator D) (hρ : IsDensityOperator ρ) (u : S) (b : Fin D) :
    (noisyShadowRecord μ U hU E ρ hρ).prob (u, b) =
      μ.prob u * (E.map (U u * ρ * (U u)ᴴ) b b).re := by
  simp [noisyShadowRecord, jointLaw, rotated_born_prob]

/-- Averaging ideal inverse snapshots with the actual noisy record probabilities. -/
def noisyEffectiveState {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (E : QuantumChannel D D) (ρ : Operator D) (hρ : IsDensityOperator ρ) : Operator D :=
  ∑ z, ((noisyShadowRecord μ U hU E ρ hρ).prob z : ℂ) • ensembleSnapshot μ U hM z

/-- The noisy population score is the trace pairing with the effective shadow state. -/
theorem noisy_score_expect {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (E : QuantumChannel D D) (ρ O : Operator D) (hρ : IsDensityOperator ρ) :
    (noisyShadowRecord μ U hU E ρ hρ).expect (ensembleStatistic μ U hM O) =
      (Matrix.trace (O * noisyEffectiveState μ U hU hM E ρ hρ)).re := by
  simp only [FinDist.expect, ensembleStatistic, noisyEffectiveState, Finset.mul_sum,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The known nonzero symmetry rescales the calibration score on each record. -/
def normalizedSymmetryScore {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (A : Operator D) (s : ℝ) (z : S × Fin D) : ℝ :=
  ensembleStatistic μ U hM A z / s

/-- Normalizing the symmetry score divides its noisy population mean by the known scalar. -/
theorem normalized_score_expect {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (E : QuantumChannel D D) (ρ A : Operator D) (hρ : IsDensityOperator ρ) (s : ℝ) :
    (noisyShadowRecord μ U hU E ρ hρ).expect (normalizedSymmetryScore μ U hM A s) =
      (Matrix.trace (A * noisyEffectiveState μ U hU hM E ρ hρ)).re / s := by
  rw [← noisy_score_expect μ U hU hM E ρ A hρ]
  simp only [FinDist.expect, normalizedSymmetryScore, Finset.sum_div, mul_div_assoc]

/-- Under common sector action the ratio of the population means cancels the gain,
including when the real gain is negative. -/
theorem population_ratio {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (E : QuantumChannel D D) (ρ O A : Operator D) (hρ : IsDensityOperator ρ) (ξ : ℝ)
    (hξ : ξ ≠ 0) (hs : (Matrix.trace (A * ρ)).re ≠ 0)
    (ho : (Matrix.trace (O * noisyEffectiveState μ U hU hM E ρ hρ)).re =
      ξ * (Matrix.trace (O * ρ)).re)
    (ha : (Matrix.trace (A * noisyEffectiveState μ U hU hM E ρ hρ)).re =
      ξ * (Matrix.trace (A * ρ)).re) :
    let p := noisyShadowRecord μ U hU E ρ hρ
    p.expect (ensembleStatistic μ U hM O) /
      p.expect (normalizedSymmetryScore μ U hM A (Matrix.trace (A * ρ)).re) =
      (Matrix.trace (O * ρ)).re := by
  intro p
  rw [normalized_score_expect μ U hU hM E ρ A hρ,
    noisy_score_expect μ U hU hM E ρ O hρ, ho, ha]
  field_simp

/-- Two relative error events imply an explicit ratio error and a nonzero denominator.
The implication applies to scores from the same tape. -/
theorem ratio_error {x y ξ t ε : ℝ} (hξ : 0 < ξ) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hx : |x - ξ * t| ≤ ξ * ε) (hy : |y - ξ| ≤ ξ * ε) :
    0 < y ∧ |x / y - t| ≤ (1 + |t|) * ε / (1 - ε) := by
  have hlower : ξ * (1 - ε) ≤ y := by
    nlinarith [(abs_le.mp hy).1]
  have hpos : 0 < ξ * (1 - ε) := mul_pos hξ (sub_pos.mpr hε₁)
  have hypos := hpos.trans_le hlower
  refine ⟨hypos, ?_⟩
  have hn : |x - t * y| ≤ (1 + |t|) * (ξ * ε) := by
    rw [show x - t * y = (x - ξ * t) - t * (y - ξ) by ring]
    calc
      |x - ξ * t - t * (y - ξ)| ≤ |x - ξ * t| + |t * (y - ξ)| :=
        by simpa using abs_sub_le (x - ξ * t) 0 (t * (y - ξ))
      _ ≤ ξ * ε + |t| * (ξ * ε) := by
        rw [abs_mul]
        exact add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ = (1 + |t|) * (ξ * ε) := by ring
  have hratio : x / y - t = (x - t * y) / y := by
    apply (eq_div_iff hypos.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hypos.ne']
  rw [hratio, abs_div, abs_of_pos hypos]
  calc
    _ ≤ ((1 + |t|) * (ξ * ε)) / y := div_le_div_of_nonneg_right hn hypos.le
    _ ≤ ((1 + |t|) * (ξ * ε)) / (ξ * (1 - ε)) :=
      div_le_div_of_nonneg_left (by positivity) hpos hlower
    _ = _ := by field_simp [hξ.ne', (sub_pos.mpr hε₁).ne']

/-- Every point of the interpolation segment satisfies the positive-margin lower
bound. The bound is zero when the allowed interval could reach zero. -/
theorem interpolation_margin {y ξ ε b : ℝ} (hy : |y - ξ| ≤ ε)
    (hb : b ∈ Set.Icc (min y ξ) (max y ξ)) :
    max 0 (ξ - ε) ≤ |b| := by
  have hylo : ξ - ε ≤ y := by linarith [(abs_le.mp hy).1]
  have he : 0 ≤ ε := (abs_nonneg (y - ξ)).trans hy
  have hξlo : ξ - ε ≤ ξ := sub_le_self _ he
  exact max_le (abs_nonneg _) (((le_min hylo hξlo).trans hb.1).trans (le_abs_self b))

/-- Appendix A's displayed interpolation inequality can fail before the
positive-margin condition is imposed. -/
theorem interpolation_counterexample :
    ∃ y ξ ε b : ℝ, 0 < ξ ∧ 0 < ε ∧ ε < 1 ∧ |y - ξ| ≤ ε ∧
      b ∈ Set.Icc (min y ξ) (max y ξ) ∧ |b| < min ξ |ξ - ε| := by
  refine ⟨1 / 8, 1 / 4, 1 / 2, 1 / 8, ?_⟩
  norm_num [Set.mem_Icc, min_def, max_def]

/-- Sum failure probabilities of scores from a common tape by comparing
indicators. The coordinate events themselves need not be independent. -/
private theorem batch_cover {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (p : FinDist X) {B L : ℕ} (E : (Fin B → Fin L → X) → Prop)
    (bad : I → (Fin B → Fin L → X) → Prop)
    (cover : ∀ ω, E ω → ∃ i, bad i ω) :
    batchMass p E ≤ ∑ i, batchMass p (bad i) := by
  let q := independentSampleLaw (fun _ : Fin L => p)
  have mass (F : (Fin B → Fin L → X) → Prop) :
      batchMass p F = ∑ ω, q.probOf ω * (if F ω then (1 : ℝ) else 0) := by
    simp only [batchMass, FinDist.probEvent, q, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have major (ω : Fin B → Fin L → X) :
      (if E ω then (1 : ℝ) else 0) ≤ ∑ i, if bad i ω then (1 : ℝ) else 0 := by
    by_cases he : E ω
    · obtain ⟨i, hi⟩ := cover ω he
      simpa only [ite_eq_left he, ite_eq_left hi] using
        (Finset.single_le_sum
          (f := fun j => if bad j ω then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i))
    · simpa only [ite_eq_right he] using
        (Finset.sum_nonneg (s := (Finset.univ : Finset I))
          (f := fun j => if bad j ω then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num))
  rw [mass E]
  calc
    _ ≤ ∑ ω, q.probOf ω * (∑ i, if bad i ω then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (major ω) (Finset.prod_nonneg fun j _ => q.nonneg (ω j))
    _ = _ := by
      simp only [mass, Finset.mul_sum]
      exact Finset.sum_comm

/-- Each target uses the calibration median of its own sector, computed
from the very same measured batches. -/
def calibratedMedian {X : Type} [Fintype X] [DecidableEq X] {B L : ℕ}
    (p : FinDist X) (f g : X → ℝ) (ω : Fin B → Fin L → X) : ℝ :=
  p.medianOfMeans f ω / p.medianOfMeans g ω

/-- Finite version of Appendix A's simultaneous ratio guarantee for the
observable and normalized symmetry scores. The block budgets are in terms
of true one-shot variances, and the event also checks every denominator. -/
theorem calibrated_medians_confidence {X I J : Type}
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
    (p : FinDist X) (f : I → X → ℝ) (g : J → X → ℝ) (sector : I → J)
    (truth : I → ℝ) (gain : J → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hgain : ∀ j, γ ≤ gain j)
    (hf : ∀ i, p.expect (f i) = gain (sector i) * truth i)
    (hg : ∀ j, p.expect (g j) = gain j)
    {B L : ℕ} (hB : 0 < B) (hL : 0 < L)
    (hvf : ∀ i, 16 * p.variance (f i) ≤ (L : ℝ) * (γ * ε)^2)
    (hvg : ∀ j, 16 * p.variance (g j) ≤ (L : ℝ) * (γ * ε)^2) :
    batchMass p (fun ω : Fin B → Fin L → X => ∃ i,
      p.medianOfMeans (g (sector i)) ω ≤ 0 ∨
      (1 + |truth i|) * ε / (1 - ε) <
        |calibratedMedian p (f i) (g (sector i)) ω - truth i|) ≤
      ((Fintype.card I : ℝ) + Fintype.card J) * (1 / 2 : ℝ)^B := by
  let badObs (i : I) (ω : Fin B → Fin L → X) :=
    γ * ε < |p.medianOfMeans (f i) ω - p.expect (f i)|
  let badCal (j : J) (ω : Fin B → Fin L → X) :=
    γ * ε < |p.medianOfMeans (g j) ω - p.expect (g j)|
  let bad : I ⊕ J → (Fin B → Fin L → X) → Prop := Sum.elim badObs badCal
  have covers (ω : Fin B → Fin L → X) (h : ∃ i,
      p.medianOfMeans (g (sector i)) ω ≤ 0 ∨
      (1 + |truth i|) * ε / (1 - ε) <
        |calibratedMedian p (f i) (g (sector i)) ω - truth i|) :
      ∃ j, bad j ω := by
    obtain ⟨i, hi⟩ := h
    by_cases hobs : badObs i ω
    · exact ⟨Sum.inl i, hobs⟩
    by_cases hcal : badCal (sector i) ω
    · exact ⟨Sum.inr (sector i), hcal⟩
    exfalso
    have hmargin := mul_le_mul_of_nonneg_right (hgain (sector i)) hε.le
    have hx : |p.medianOfMeans (f i) ω - gain (sector i) * truth i| ≤
        gain (sector i) * ε := by
      rw [← hf i]
      exact (le_of_not_gt hobs).trans hmargin
    have hy : |p.medianOfMeans (g (sector i)) ω - gain (sector i)| ≤
        gain (sector i) * ε := by
      have hc := le_of_not_gt hcal
      change |p.medianOfMeans (g (sector i)) ω - p.expect (g (sector i))| ≤ γ * ε at hc
      rw [hg (sector i)] at hc
      exact hc.trans hmargin
    have bound := ratio_error (hγ.trans_le (hgain (sector i))) hε.le hε₁ hx hy
    exact hi.elim (not_le.mpr bound.1) (not_lt.mpr bound.2)
  calc
    _ ≤ ∑ j, batchMass p (bad j) := batch_cover p _ bad covers
    _ ≤ ∑ _ : I ⊕ J, (1 / 2 : ℝ)^B := by
      apply Finset.sum_le_sum
      intro j _
      cases j with
      | inl i => exact small_variance_median p (f i) hL hB _ (mul_pos hγ hε) (hvf i)
      | inr j => exact small_variance_median p (g j) hL hB _ (mul_pos hγ hε) (hvg j)
    _ = _ := by simp

/-- The finite noisy Born version of the simultaneous symmetry calibration bound. -/
def SharedRatioConfidence : Prop :=
  ∀ {S I J : Type} [Fintype S] [DecidableEq S]
    [Fintype I] [Fintype J] {D : ℕ} (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (E : QuantumChannel D D) (ρ : Operator D) (hρ : IsDensityOperator ρ)
    (O : I → Operator D) (A : J → Operator D) (sector : I → J)
    (gain : J → ℝ) (γ ε : ℝ),
    0 < γ → 0 < ε → ε < 1 →
    (∀ j, γ ≤ gain j) →
    (∀ j, (Matrix.trace (A j * ρ)).re ≠ 0) →
    (∀ i, (Matrix.trace (O i * noisyEffectiveState μ U hU hM E ρ hρ)).re =
      gain (sector i) * (Matrix.trace (O i * ρ)).re) →
    (∀ j, (Matrix.trace (A j * noisyEffectiveState μ U hU hM E ρ hρ)).re =
      gain j * (Matrix.trace (A j * ρ)).re) →
    ∀ {B L : ℕ}, 0 < B → 0 < L →
    let p := noisyShadowRecord μ U hU E ρ hρ
    let f := fun i => ensembleStatistic μ U hM (O i)
    let g := fun j => normalizedSymmetryScore μ U hM (A j) (Matrix.trace (A j * ρ)).re
    let t := fun i => (Matrix.trace (O i * ρ)).re
    (∀ i, 16 * p.variance (f i) ≤ (L : ℝ) * (γ * ε)^2) →
    (∀ j, 16 * p.variance (g j) ≤ (L : ℝ) * (γ * ε)^2) →
    batchMass p (fun ω : Fin B → Fin L → S × Fin D => ∃ i,
      p.medianOfMeans (g (sector i)) ω ≤ 0 ∨
      (1 + |t i|) * ε / (1 - ε) <
        |calibratedMedian p (f i) (g (sector i)) ω - t i|) ≤
      ((Fintype.card I : ℝ) + Fintype.card J) * (1 / 2 : ℝ)^B

/-- Actual noisy Born snapshots achieve the calibrated bound on independent
shot records, with both scores using the same tape. -/
theorem noisy_calibrated_confidence : SharedRatioConfidence := by
  intro S I J _ _ _ _ D μ U hU hM E ρ hρ O A sector gain γ ε hγ hε hε₁
    hgain hs ho ha B L hB hL p f g t hvf hvg
  refine calibrated_medians_confidence p f g sector t gain γ ε hγ hε hε₁ hgain ?_ ?_
    hB hL hvf hvg
  · intro i
    exact (noisy_score_expect μ U hU hM E ρ (O i) hρ).trans (ho i)
  · intro j
    change p.expect (normalizedSymmetryScore μ U hM (A j) (Matrix.trace (A j * ρ)).re) = gain j
    rw [normalized_score_expect μ U hU hM E ρ (A j) hρ, ha j, mul_div_cancel_right₀ _ (hs j)]

end Qatlib.Papers.SymAdjShadow24.SymmetryRatio
