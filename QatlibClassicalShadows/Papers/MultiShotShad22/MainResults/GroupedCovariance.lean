/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MultiShotShad22.MainResults.MedianPrediction
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.MixedRecordMoments
import Mathlib.Tactic

/-!
# Covariance and variance budgets from the common multi-shot tape

[ZhouLiuMulti23], Appendix B, equations (27)–(31). The linear estimators
share their settings and shots. The confidence statement uses a median of
block means only after bounding the ordinary single-setting variance.
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.MultiShotShad22.MainResults

open Qatlib Matrix Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical BigOperators ComplexOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [Fintype S] {D : ℕ}

/-- The inverse-channel observable after rotation into the measurement basis. -/
def rotatedScore (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (O : Operator D)
    (u : S) (b : Fin D) : ℝ :=
  ((U u * (ensembleMeasurementEquiv μ U hM).symm O * (U u)ᴴ) b b).re

/-- One outcome with one likelihood contributes both score factors in Eq. (27). -/
def gammaOnePair (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O P : Operator D) : ℝ :=
  μ.expect fun u => ∑ b, ((U u * ρ * (U u)ᴴ) b b).re *
    (rotatedScore μ U hM O u b * rotatedScore μ U hM P u b)

/-- Independent shots at the same setting each contribute one likelihood in Eq. (27). -/
def gammaTwoPair (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O P : Operator D) : ℝ :=
  μ.expect fun u => ∑ b, ∑ c,
    (((U u * ρ * (U u)ᴴ) b b).re * rotatedScore μ U hM O u b) *
    (((U u * ρ * (U u)ᴴ) c c).re * rotatedScore μ U hM P u c)

/-- The arithmetic mean of one inverse shadow score on the recorded tape. -/
def shadowMean (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (O : Operator D) {M K : ℕ}
    (ω : Fin M → S × (Fin K → Fin D)) : ℝ :=
  groupedMean (fun u b => ensembleStatistic μ U hM O (u,b)) ω

/-- The tape of independent groups, each containing the common setting and its fresh shots. -/
def shadowTape (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (M K : ℕ) :
    FinDist (Fin M → S × (Fin K → Fin D)) :=
  independentSampleLaw (fun _ : Fin M => settingShots μ (rotatedBornLaw U hU ρ hρ) K)

/-- The source's two mixed moments are moments of the actual Born records. -/
theorem born_mixed_moments (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O P : Operator D)
    (hρ : IsDensityOperator ρ) :
    let p := rotatedBornLaw U hU ρ hρ
    let f := fun u b => ensembleStatistic μ U hM O (u,b)
    let g := fun u b => ensembleStatistic μ U hM P (u,b)
    sameMixed μ p f g = gammaOnePair μ U hM ρ O P ∧
      pairMixed μ p f g = gammaTwoPair μ U hM ρ O P := by
  intro p f g
  constructor
  · simp only [p, f, g, sameMixed, gammaOnePair, FinDist.expect, rotated_born_prob,
      rotatedScore, inverse_score_diagonal]
  · rw [pairMixed, shared_setting_product]
    unfold gammaTwoPair
    apply congrArg μ.expect
    funext u
    simp only [p, f, g, FinDist.expect, rotated_born_prob, rotatedScore, inverse_score_diagonal]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

/-- Eq. (29) for two observables read from the very same finite Born tape. -/
theorem born_shadow_covariance (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O P : Operator D)
    (hρ : IsDensityOperator ρ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K) :
    recordCov (shadowTape μ U hU ρ hρ M K) (shadowMean μ U hM O) (shadowMean μ U hM P) =
      (gammaOnePair μ U hM ρ O P / K + (1 - 1 / (K : ℝ)) * gammaTwoPair μ U hM ρ O P -
        (Matrix.trace (O * ρ)).re * (Matrix.trace (P * ρ)).re) / M := by
  let p := rotatedBornLaw U hU ρ hρ
  let f := fun u b => ensembleStatistic μ U hM O (u,b)
  let g := fun u b => ensembleStatistic μ U hM P (u,b)
  change recordCov (independentSampleLaw (fun _ : Fin M => settingShots μ p K))
    (groupedMean f) (groupedMean g) = _
  have hmean (H : Operator D) :
      μ.expect (fun u => (p u).expect (fun b => ensembleStatistic μ U hM H (u,b))) =
        (Matrix.trace (H * ρ)).re :=
    (group_mean μ p _ hk).symm.trans (grouped_shadow_expect μ U hU hM ρ H hρ hk)
  have hf : μ.expect (fun u => (p u).expect (f u)) = (Matrix.trace (O * ρ)).re := hmean O
  have hg : μ.expect (fun u => (p u).expect (g u)) = (Matrix.trace (P * ρ)).re := hmean P
  have hmix := born_mixed_moments μ U hU hM ρ O P hρ
  change sameMixed μ p f g = gammaOnePair μ U hM ρ O P ∧
    pairMixed μ p f g = gammaTwoPair μ U hM ρ O P at hmix
  calc
    _ = (sameMixed μ p f g / K + (1 - 1 / (K : ℝ)) * pairMixed μ p f g -
        μ.expect (fun u => (p u).expect (f u)) * μ.expect (fun u => (p u).expect (g u))) / M :=
      grouped_record_cov μ p f g hm hk
    _ = _ := by rw [hmix.1, hmix.2, hf, hg]

/-- The same outcome is used in the scores of all terms in a sum. -/
private theorem inverse_score_sum (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) {L : ℕ}
    (O : Fin L → Operator D) (u : S) (b : Fin D) :
    ensembleStatistic μ U hM (∑ i, O i) (u,b) =
      ∑ i, ensembleStatistic μ U hM (O i) (u,b) := by
  simp only [ensembleStatistic, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- A real factor scales the real inverse score of each outcome. -/
private theorem inverse_score_scale (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (a : ℝ) (O : Operator D)
    (u : S) (b : Fin D) :
    ensembleStatistic μ U hM ((a : ℂ) • O) (u,b) =
      a * ensembleStatistic μ U hM O (u,b) := by
  simp only [ensembleStatistic, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The measured arithmetic estimator is additive in the observable family. -/
theorem shadow_mean_sum (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) {L M K : ℕ}
    (O : Fin L → Operator D) (ω : Fin M → S × (Fin K → Fin D)) :
    shadowMean μ U hM (∑ i, O i) ω = ∑ i, shadowMean μ U hM (O i) ω := by
  simp only [shadowMean, inverse_score_sum, grouped_mean_sum]

/-- A real coefficient can be applied to the observable before computing its mean. -/
theorem shadow_mean_scale (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (a : ℝ) (O : Operator D)
    {M K : ℕ} (ω : Fin M → S × (Fin K → Fin D)) :
    shadowMean μ U hM ((a : ℂ) • O) ω = a * shadowMean μ U hM O ω := by
  simp only [shadowMean, inverse_score_scale, grouped_mean_scale]

/-- Eq. (28) for the arithmetic estimator of a sum on the one physical tape. -/
theorem born_sum_variance (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) {L : ℕ} (O : Fin L → Operator D) (M K : ℕ) :
    let p := shadowTape μ U hU ρ hρ M K
    let f := fun i => shadowMean (M := M) (K := K) μ U hM (O i)
    p.variance (shadowMean μ U hM (∑ i, O i)) =
      (∑ i, p.variance (f i)) + 2 * (∑ i, ∑ j, if i < j then recordCov p (f i) (f j) else 0) := by
  intro p f
  rw [show shadowMean μ U hM (∑ i, O i) = fun ω => ∑ i, f i ω from
    funext (shadow_mean_sum μ U hM O)]
  exact variance_sum_cov p f

/-- Both Eq. (30) bounds for a weighted observable sum on the physical tape.
The common bound is the maximum of unscaled coordinate variances. -/
theorem born_weighted_variance (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) {L : ℕ} (hl : 0 < L)
    (O : Fin L → Operator D) (a : Fin L → ℝ) (M K : ℕ) :
    let p := shadowTape μ U hU ρ hρ M K
    let f := fun i => shadowMean (M := M) (K := K) μ U hM (O i)
    let W := Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun i => p.variance (f i))
    p.variance (shadowMean μ U hM (∑ i, (a i : ℂ) • O i)) ≤
      (∑ i, Real.sqrt (p.variance (fun x => a i * f i x)))^2 ∧
      (∑ i, Real.sqrt (p.variance (fun x => a i * f i x)))^2 ≤ (∑ i, |a i|)^2 * W := by
  intro p f W
  have hW (i : Fin L) : p.variance (f i) ≤ W :=
    Finset.le_sup' (f := fun j => p.variance (f j)) (Finset.mem_univ i)
  have hn : 0 ≤ W := (record_var_nonneg p (f ⟨0, hl⟩)).trans (hW ⟨0, hl⟩)
  have hsum : shadowMean μ U hM (∑ i, (a i : ℂ) • O i) = fun ω =>
      ∑ i, a i * f i ω := by
    funext ω
    simp only [shadow_mean_sum, shadow_mean_scale, f]
  constructor
  · rw [hsum]
    exact variance_sum_le p (fun i x => a i * f i x)
  · exact weighted_deviation_le p f a W hn hW

/-- The source's l1-squared variance ceiling evaluated on one setting group,
using actual per-observable scores rather than a concentration parameter. -/
def singleVarCap (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) {L : ℕ} (hl : 0 < L)
    (O : Fin L → Operator D) (a : Fin L → ℝ) (K : ℕ) : ℝ :=
  let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
  (∑ i, |a i|)^2 * Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun i =>
    p.variance (groupAverage (fun u b => ensembleStatistic μ U hM (O i) (u,b))))

/-- The variance ceiling applies to the measured score for (H) on one
setting group before the confidence calculation. -/
theorem group_variance_cap (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) {L : ℕ} (hl : 0 < L)
    (O : Fin L → Operator D) (a : Fin L → ℝ) (K : ℕ) :
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
    let H := ∑ i, (a i : ℂ) • O i
    p.variance (groupAverage (fun u b => ensembleStatistic μ U hM H (u,b))) ≤
      singleVarCap μ U hU hM ρ hρ hl O a K := by
  intro p H
  let f := fun i => groupAverage (K := K) (fun u b => ensembleStatistic μ U hM (O i) (u,b))
  let V := Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun i => p.variance (f i))
  have hV (i : Fin L) : p.variance (f i) ≤ V :=
    Finset.le_sup' (f := fun j => p.variance (f j)) (Finset.mem_univ i)
  have hv : 0 ≤ V := (record_var_nonneg p (f ⟨0, hl⟩)).trans (hV ⟨0, hl⟩)
  have hsum : groupAverage (fun u b => ensembleStatistic μ U hM H (u,b)) =
      fun x => ∑ i, a i * f i x := by
    funext x
    simp only [H, inverse_score_sum, inverse_score_scale, group_average_sum, group_average_scale, f]
  rw [hsum]
  exact (variance_sum_le p (fun i x => a i * f i x)).trans (weighted_deviation_le p f a V hv hV)

/-- A positive integer realization of the direct Eq. (31) confidence budget.
The counts are read from the tape consumed by the estimator. -/
theorem cap_median_prediction (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) {L K : ℕ} (hl : 0 < L) (hk : 0 < K)
    (O : Fin L → Operator D) (a : Fin L → ℝ) (ε δ : ℝ)
    (he : 0 < ε) (hd : 0 < δ) :
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
    let H := ∑ i, (a i : ℂ) • O i
    let B := predictionBatchCount 1 δ
    let m := predictionBatchSize (singleVarCap μ U hU hM ρ hρ hl O a K) ε
    let f := groupAverage (fun u b => ensembleStatistic μ U hM H (u,b))
    batchMass p (fun ω : Fin B → Fin m → _ =>
      ε < |p.medianOfMeans f ω - (Matrix.trace (H * ρ)).re|) ≤ δ ∧
    ∀ ω : Fin B → Fin m → S × (Fin K → Fin D),
      let records := (List.ofFn fun i : Fin B =>
        List.ofFn fun j : Fin m => ((ω i j).1, List.ofFn (ω i j).2)).flatten
      records.length = B*m ∧ (records.map (fun z => z.2.length)).sum = B*m*K := by
  intro p H B m f
  have hB : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hb : 2 * Real.log (2 / δ) ≤ (B : ℝ) := by
    simpa only [B, predictionBatchCount, Nat.cast_one, mul_one] using
      (Nat.le_ceil (2 * Real.log (2 * (↑(1 : ℕ) : ℝ) / δ))).trans
        (Nat.cast_le.mpr (le_max_right 1 _))
  have hv := group_variance_cap μ U hU hM ρ hρ hl O a K
  have hm' : 34 * singleVarCap μ U hU hM ρ hρ hl O a K ≤ (m : ℝ) * ε^2 :=
    (div_le_iff₀ (sq_pos_of_pos he)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
  refine ⟨direct_median_prediction μ U hU hM ρ H hρ hk hB hm ε δ he hd hb ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hv (by norm_num)).trans hm'
  · exact median_prediction_counts

/-- Closed source target for the finite physical covariance in Eq. (29). -/
def eq29Spec : Prop :=
  ∀ (Setting : Type) [Fintype Setting] (d M K : ℕ) (μ : FinDist Setting)
    (U : Setting → Operator d) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O P : Operator d)
    (hρ : IsDensityOperator ρ), 0 < M → 0 < K →
    recordCov (shadowTape μ U hU ρ hρ M K) (shadowMean μ U hM O) (shadowMean μ U hM P) =
      (gammaOnePair μ U hM ρ O P / K + (1 - 1 / (K : ℝ)) * gammaTwoPair μ U hM ρ O P -
        (Matrix.trace (O * ρ)).re * (Matrix.trace (P * ρ)).re) / M

/-- A certificate for the finite same-record covariance target. -/
theorem eq29_certificate : eq29Spec := by
  intro Setting fintype d M K μ U hU hM ρ O P hρ hm hk
  exact born_shadow_covariance μ U hU hM ρ O P hρ hm hk

/-- Closed source target for the rounded direct-median confidence and actual shot count. -/
def eq31Spec : Prop :=
  ∀ (S : Type) [Fintype S] (D : ℕ) (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (L K : ℕ) (hl : 0 < L) (_hk : 0 < K)
    (O : Fin L → Operator D) (a : Fin L → ℝ) (ε δ : ℝ)
    (_he : 0 < ε) (_hd : 0 < δ),
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
    let H := ∑ i, (a i : ℂ) • O i
    let B := predictionBatchCount 1 δ
    let m := predictionBatchSize (singleVarCap μ U hU hM ρ hρ hl O a K) ε
    let f := groupAverage (fun u b => ensembleStatistic μ U hM H (u,b))
    batchMass p (fun ω : Fin B → Fin m → _ =>
      ε < |p.medianOfMeans f ω - (Matrix.trace (H * ρ)).re|) ≤ δ ∧
    ∀ ω : Fin B → Fin m → S × (Fin K → Fin D),
      let records := (List.ofFn fun i : Fin B =>
        List.ofFn fun j : Fin m => ((ω i j).1, List.ofFn (ω i j).2)).flatten
      records.length = B*m ∧ (records.map (fun z => z.2.length)).sum = B*m*K

/-- A certificate for the direct source budget on one physical tape. -/
theorem eq31_certificate : eq31Spec := by
  intro Setting fintype d μ U hU hM ρ hρ L K hl hk O a ε δ he hd
  exact cap_median_prediction μ U hU hM ρ hρ hl hk O a ε δ he hd

end Qatlib.Papers.MultiShotShad22.MainResults
