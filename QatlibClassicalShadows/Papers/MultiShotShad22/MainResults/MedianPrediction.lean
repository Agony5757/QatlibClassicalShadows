/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.GroupedShadowMeans
public import QatlibClassicalShadows.Papers.MultiShotShad22.MainResults.CrossShadowVariance
import Mathlib.Tactic

/-!
# Median predictions for a sum of observables

[ZhouLiuMulti23], Appendix B, Corollary 1 and the direct prediction before
equation (31). Both choices use M₁M₂ independent settings and K shots per
setting. Coordinatewise medians share the very same measured data.
-/

@[expose] public section
namespace Qatlib.Papers.MultiShotShad22.MainResults
open Qatlib Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
variable {S : Type} [Fintype S] {D K M₁ M₂ : ℕ}

/-- Flatten the measured tape while retaining each sampled setting and all K
of its readouts. The resulting list uses M₁M₂ settings and M₁M₂K shots,
independently of which of the median predictions is computed. -/
theorem median_prediction_counts {S A : Type} {B m K : ℕ}
    (ω : Fin B → Fin m → S × (Fin K → A)) :
    let records := (List.ofFn fun i : Fin B =>
      List.ofFn fun j : Fin m => ((ω i j).1, List.ofFn (ω i j).2)).flatten
    records.length = B*m ∧ (records.map (fun z => z.2.length)).sum = B*m*K := by
  simp [List.length_flatten, List.map_flatten, List.map_ofFn,
    Function.comp_def, List.ofFn_const, List.sum_replicate, mul_assoc]

/-- The actual one-setting group variance is the M=1 endpoint of the existing
physical variance theorem, independently of the later median batching. -/
theorem single_group_variance {K : ℕ} (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) (hk : 0<K) :
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
    let f := groupAverage (fun u b => ensembleStatistic μ U hM O (u,b))
    let O₀ := O - (O.trace / D) • 1
    p.variance f = gammaOne μ U hM ρ O₀ / K +
      (1-1/(K:ℝ))*gammaTwo μ U hM ρ O₀ - (Matrix.trace (O₀*ρ)).re^2 := by
  intro p f O₀
  have h := grouped_variance_eq μ U hU hM ρ O hρ (M:=1) (by decide) hk
  dsimp only at h
  have singleton : (independentSampleLaw (fun _ : Fin 1 => p)).variance (FinDist.avg f) =
      p.variance f := by
    change (∑ ω : Fin 1 → _, p.probOf ω * (FinDist.avg f ω -
      (∑ τ : Fin 1 → _, p.probOf τ * FinDist.avg f τ))^2) = _
    rw [p.expect_avg f (by decide : 0<1)]
    simpa using p.expect_avg_sub_sq f (by decide : 0<1)
  simpa only [p, f, O₀, singleton, Nat.cast_one, div_one] using h

/-- Computing a single median for the full observable gives the direct
Appendix B confidence bound with the source constants 2 and 34. -/
theorem direct_median_prediction (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ H : Operator D)
    (hρ : IsDensityOperator ρ) (hk : 0<K) (hb : 0<M₁) (hm : 0<M₂)
    (ε δ : ℝ) (he : 0<ε) (hd : 0<δ) (hcount : 2*Real.log (2/δ) ≤ M₁)
    (hsize : 34 * (settingShots μ (rotatedBornLaw U hU ρ hρ) K).variance
      (groupAverage (fun u b => ensembleStatistic μ U hM H (u,b))) ≤ (M₂:ℝ)*ε^2) :
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
    let f := groupAverage (fun u b => ensembleStatistic μ U hM H (u,b))
    batchMass p (fun ω : Fin M₁ → Fin M₂ → S × (Fin K → Fin D) =>
      ε < |p.medianOfMeans f ω-(Matrix.trace (H*ρ)).re|) ≤ δ := by
  intro p f
  rw [← grouped_shadow_expect μ U hU hM ρ H hρ hk]
  have hn : 0 ≤ p.variance f := Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)
  change 34*p.variance f ≤ _ at hsize
  refine (small_variance_median p f hm hb ε he (by linarith)).trans (half_power_confidence hd ?_)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<1/δ)
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) hd.le)
  linarith

/-- At positive coordinate weights the variance ratio maximum is taken over
the actual standardised one-setting group predictions. -/
noncomputable def largestVarianceRatio {L : ℕ} (hl : 0<L) {X : Type} [Fintype X]
    (p : FinDist X) (f : Fin L → X → ℝ) (w : Fin L → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0,hl⟩,Finset.mem_univ _⟩ (fun i => p.variance (f i)/(w i)^2)

/-- The norm-weighted error allocation in Corollary 1 uses the maximum
standardised variance, a common batch tape, and the larger log(2L/δ)
confidence budget. Zero summands can be omitted before normalising. -/
theorem coordinate_median_prediction {L : ℕ} (hl : 0<L) (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ : Operator D) (O : Fin L → Operator D)
    (hρ : IsDensityOperator ρ) (hnorm : ∀ i, 0<‖O i‖) (hk : 0<K) (hb : 0<M₁) (hm : 0<M₂)
    (ε δ : ℝ) (he : 0<ε) (hd : 0<δ) (hcount : 2*Real.log (2*(L:ℝ)/δ) ≤ M₁)
    (hsize : let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
      let f := fun i => groupAverage (fun u b => ensembleStatistic μ U hM (O i) (u,b))
      34*(∑ i, ‖O i‖)^2 * largestVarianceRatio hl p f (fun i => ‖O i‖) ≤ (M₂:ℝ)*ε^2) :
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
    let f := fun i => groupAverage (fun u b => ensembleStatistic μ U hM (O i) (u,b))
    batchMass p (fun ω : Fin M₁ → Fin M₂ → S × (Fin K → Fin D) =>
      ε < |(∑ i, p.medianOfMeans (f i) ω)-(Matrix.trace ((∑ i, O i)*ρ)).re|) ≤ δ := by
  intro p f
  let w := fun i => ‖O i‖
  let W := ∑ i, w i
  let eps := fun i => ε*w i/W
  let target := fun i => (Matrix.trace (O i*ρ)).re
  have wpos : 0<W := lt_of_lt_of_le (hnorm ⟨0,hl⟩)
    (Finset.single_le_sum (f:=w) (fun i _ => (hnorm i).le) (Finset.mem_univ _))
  have esum : ∑ i, eps i = ε := by
    simp only [eps, ← Finset.sum_div, ← Finset.mul_sum, ← show (∑ i, w i)=W from rfl]
    change ε * W / W = ε
    field_simp
  have per (i : Fin L) : batchMass p (fun ω : Fin M₁ → Fin M₂ → _ =>
      eps i < |p.medianOfMeans (f i) ω-target i|) ≤ (1/2:ℝ)^M₁ := by
    have mean : p.expect (f i) = target i := grouped_shadow_expect μ U hU hM ρ (O i) hρ hk
    rw [←mean]
    have hs : p.variance (f i)/(w i)^2 ≤ largestVarianceRatio hl p f w :=
      Finset.le_sup' (f:=fun j => p.variance (f j)/(w j)^2) (Finset.mem_univ i)
    have wi := hnorm i
    change 0 < w i at wi
    have hv := (div_le_iff₀ (sq_pos_of_pos wi)).mp hs
    have nn : 0 ≤ p.variance (f i) := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)
    change 34*W^2*largestVarianceRatio hl p f w ≤ (M₂:ℝ)*ε^2 at hsize
    apply small_variance_median p (f i) hm hb _ (div_pos (mul_pos he wi) wpos)
    change 16*p.variance (f i) ≤ (M₂:ℝ)*(ε*w i/W)^2
    rw [div_pow, ←mul_div_assoc, le_div_iff₀ (sq_pos_of_pos wpos)]
    calc
      _ ≤ 34 * (largestVarianceRatio hl p f w * (w i)^2) * W^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (34*W^2*largestVarianceRatio hl p f w)*(w i)^2 := by ring
      _ ≤ ((M₂:ℝ)*ε^2)*(w i)^2 := mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
      _ = _ := by ring
  let q := independentSampleLaw (fun _ : Fin M₁ => independentSampleLaw (fun _ : Fin M₂ => p))
  have total : (Matrix.trace ((∑ i, O i)*ρ)).re = ∑ i, target i := by
    simp only [target, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have sub (ω : Fin M₁ → Fin M₂ → _) (hout : ε < |(∑ i, p.medianOfMeans (f i) ω)-∑ i, target i|) :
      ∃ i, eps i < |p.medianOfMeans (f i) ω-target i| := by
    by_contra! h
    have hle := (Finset.abs_sum_le_sum_abs (fun i => p.medianOfMeans (f i) ω-target i) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => h i)
    rw [Finset.sum_sub_distrib, esum] at hle
    linarith
  rw [total]
  change (∑ ω ∈ Finset.univ.filter _, q.prob ω) ≤ δ
  calc
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, eps i < |p.medianOfMeans (f i) ω-target i|), q.prob ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub ω (Finset.mem_filter.mp hω).2⟩) (fun ω _ _ => q.nonneg ω)
    _ ≤ ∑ i, batchMass p (fun ω : Fin M₁ → Fin M₂ → _ =>
        eps i < |p.medianOfMeans (f i) ω-target i|) := fintype_union_bound_mass q.prob q.nonneg _
    _ ≤ ∑ _ : Fin L, (1/2:ℝ)^M₁ := Finset.sum_le_sum fun i _ => per i
    _ ≤ δ := by
      have lpos : (0:ℝ)<L := by exact_mod_cast hl
      have htail := half_power_confidence (B:=M₁) (div_pos hd lpos) (by
        have h1 : 1/(δ/(L:ℝ)) = L/δ := by field_simp
        rw [h1]
        have hlog := Real.log_le_log (div_pos lpos hd)
          (div_le_div_of_nonneg_right (by linarith : (L:ℝ) ≤ 2*L) hd.le)
        linarith)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [(le_div_iff₀ lpos).mp htail]

/-- Positive integer realisation of the logarithmic number of batches for
one or more predictions. -/
noncomputable def predictionBatchCount (L : ℕ) (δ : ℝ) : ℕ :=
  max 1 ⌈2*Real.log (2*(L:ℝ)/δ)⌉₊

/-- Positive integer number of independent setting groups per batch. A
zero-variance observable still has a nonempty mean. -/
noncomputable def predictionBatchSize (varianceBudget ε : ℝ) : ℕ :=
  max 1 ⌈34*varianceBudget/ε^2⌉₊

/-- The executable natural-number schedule meets the sufficient real budgets
for every positive tolerance, including zero variance. -/
private theorem rounded_budgets (L : ℕ) (δ V ε : ℝ) (he : 0<ε) :
    0 < predictionBatchCount L δ ∧ 0 < predictionBatchSize V ε ∧
    2*Real.log (2*(L:ℝ)/δ) ≤ predictionBatchCount L δ ∧
    34*V ≤ (predictionBatchSize V ε:ℝ)*ε^2 := by
  refine ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)), ?_⟩
  exact (div_le_iff₀ (sq_pos_of_pos he)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

/-- Both Appendix B schemes with all sample counts chosen from the actual
group variances. The coordinatewise scheme has its own batch count and
norm-weighted variance budget. The direct scheme uses the variance of the
summed observable. Each retained setting in either tape has K physical shots. -/
theorem integer_prediction_budgets {L : ℕ} (hl : 0<L) (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ : Operator D) (O : Fin L → Operator D)
    (hρ : IsDensityOperator ρ) (hw : ∀ i, 0<‖O i‖) (hk : 0<K)
    (ε δ : ℝ) (he : 0<ε) (hd : 0<δ) :
    let p := settingShots μ (rotatedBornLaw U hU ρ hρ) K
    let score := fun A : Operator D => groupAverage (fun u b => ensembleStatistic μ U hM A (u,b))
    let H := ∑ i, O i
    let W := (∑ i, ‖O i‖)^2 * largestVarianceRatio hl p (fun i => score (O i)) (fun i => ‖O i‖)
    (batchMass p (fun ω : Fin (predictionBatchCount L δ) → Fin (predictionBatchSize W ε) → _ =>
      ε < |(∑ i, p.medianOfMeans (score (O i)) ω)-(Matrix.trace (H*ρ)).re|) ≤ δ) ∧
    batchMass p (fun ω : Fin (predictionBatchCount 1 δ) → Fin (predictionBatchSize (p.variance (score H)) ε) → _ =>
      ε < |p.medianOfMeans (score H) ω-(Matrix.trace (H*ρ)).re|) ≤ δ := by
  intro p score H W
  obtain ⟨bc,sc,confC,sizeC⟩ := rounded_budgets L δ W ε he
  obtain ⟨bd,sd,confD,sizeD⟩ := rounded_budgets 1 δ (p.variance (score H)) ε he
  constructor
  · apply coordinate_median_prediction hl μ U hU hM ρ O hρ hw hk bc sc ε δ he hd confC
    simpa only [W, mul_assoc] using sizeC
  · apply direct_median_prediction μ U hU hM ρ H hρ hk bd sd ε δ he hd _ sizeD
    simpa only [Nat.cast_one, mul_one] using confD

end Qatlib.Papers.MultiShotShad22.MainResults
