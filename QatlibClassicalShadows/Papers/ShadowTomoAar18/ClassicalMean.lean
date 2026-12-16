/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous estimates from a common sample

The empirical-mean branch of [ShadowTomoAar18], Proposition 17,
uses the same independent draws to estimate all known
Boolean queries. The proof allows bounded real queries and requires
independence between draws, with no independence assumption among the queries.
-/

@[expose] public section

namespace Qatlib.Papers.ShadowTomoAar18.ClassicalMean

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {Ω A I : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype I]

/-- The empirical average of one query evaluated on the common sample. -/
noncomputable def sampleMean {n : ℕ} (draw : Fin n → Ω → A) (query : A → ℝ) (ω : Ω) : ℝ :=
  (∑ j, query (draw j ω)) / n

/-- Independent bounded observations on one sample have a simultaneous
failure bound of twice the query count times the Hoeffding tail.
The proof centers at each query's common population expectation. -/
theorem simultaneous_sample_mean {n : ℕ} (hn : 0 < n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (draw : Fin n → Ω → A) (hdraw : iIndepFun draw μ)
    (query : I → A → ℝ) (hquery : ∀ i, Measurable (query i))
    (hbound : ∀ i a, query i a ∈ Set.Icc (0 : ℝ) 1)
    (mean : I → ℝ) (hmean : ∀ i j, (∫ ω, query i (draw j ω) ∂μ) = mean i)
    (hm : ∀ j, AEMeasurable (draw j) μ) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i, ε ≤ |sampleMean draw (query i) ω - mean i|} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (- (2 * n * ε ^ 2)) := by
  classical
  let bad (i : I) : Set Ω := {ω | ε ≤ |sampleMean draw (query i) ω - mean i|}
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfixed (i : I) : μ.real (bad i) ≤ 2 * Real.exp (- (2 * n * ε ^ 2)) := by
    let X (j : Fin n) (ω : Ω) := query i (draw j ω) - mean i
    have hi : iIndepFun X μ := by
      have hex := hdraw.comp (fun (_ : Fin n) a => query i a - mean i)
        (fun _ => (hquery i).sub_const (mean i))
      exact hex
    have hsub (j : Fin n) : HasSubgaussianMGF (X j) (1 / 4 : ℝ≥0) μ := by
      have h := hasSubgaussianMGF_of_mem_Icc ((hquery i).comp_aemeasurable (hm j))
        (ae_of_all μ fun ω => hbound i (draw j ω))
      simp only [Function.comp_apply] at h
      rw [hmean i j] at h
      convert h using 1
      norm_num
    have hs : HasSubgaussianMGF (fun ω => ∑ j, X j ω)
        (∑ _ : Fin n, (1 / 4 : ℝ≥0)) μ :=
      HasSubgaussianMGF.sum_of_iIndepFun hi (fun j _ => hsub j)
    let g (ω : Ω) := ∑ j, X j ω
    have hg (ω : Ω) : g ω = (n : ℝ) * (sampleMean draw (query i) ω - mean i) := by
      simp only [g, X, sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have ha : -(n * ε) ^ 2 / (2 * (∑ _ : Fin n, (1 / 4 : ℝ≥0)) : ℝ) =
        -(2 * n * ε ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
      field_simp
      ring
    have ht : 0 ≤ (n : ℝ) * ε := mul_nonneg hpos.le hε
    have hup : μ.real {ω | (n : ℝ) * ε ≤ g ω} ≤ Real.exp (- (2 * n * ε ^ 2)) := by
      simpa only [g, ha] using hs.measure_ge_le ht
    have hlo : μ.real {ω | (n : ℝ) * ε ≤ -g ω} ≤ Real.exp (- (2 * n * ε ^ 2)) := by
      simpa only [g, Pi.neg_apply, ha] using hs.neg.measure_ge_le ht
    let up : Set Ω := {ω | (n : ℝ) * ε ≤ g ω}
    let down : Set Ω := {ω | (n : ℝ) * ε ≤ -g ω}
    have hb : bad i ⊆ up ∪ down := by
      intro ω h
      change ε ≤ |sampleMean draw (query i) ω - mean i| at h
      have hab := mul_le_mul_of_nonneg_left h hpos.le
      rw [← abs_of_nonneg hpos.le, ← abs_mul, ← hg] at hab
      by_cases hgpos : 0 ≤ g ω
      · exact Or.inl (by simpa only [up, Set.mem_ofPred_eq, abs_of_nonneg hgpos, abs_of_pos hpos]
          using hab)
      · exact Or.inr (by simpa only [down, Set.mem_ofPred_eq, abs_of_neg (lt_of_not_ge hgpos), abs_of_pos hpos]
          using hab)
    calc
      μ.real (bad i) ≤ μ.real (up ∪ down) := measureReal_mono hb
      _ ≤ μ.real up + μ.real down := measureReal_union_le up down
      _ ≤ 2 * Real.exp (- (2 * n * ε ^ 2)) := by linarith [hup, hlo]
  have hunion : {ω | ∃ i, ε ≤ |sampleMean draw (query i) ω - mean i|} = ⋃ i, bad i := by
    ext ω
    simp [bad]
  rw [hunion]
  calc
    μ.real (⋃ i, bad i) ≤ ∑ i, μ.real (bad i) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : I, 2 * Real.exp (- (2 * n * ε ^ 2)) :=
      Finset.sum_le_sum fun i _ => hfixed i
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Under a common sampling law, the centered values in the shared-sample
bound have precisely the query expectations of that law. -/
theorem shared_draw_failure {n : ℕ} (hn : 0 < n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (draw : Fin n → Ω → A) (hdraw : iIndepFun draw μ)
    (law : Measure A) (hlaw : ∀ j, Measure.map (draw j) μ = law)
    (hm : ∀ j, AEMeasurable (draw j) μ) (query : I → A → ℝ)
    (hquery : ∀ i, Measurable (query i)) (hbound : ∀ i a, query i a ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i, ε ≤ |sampleMean draw (query i) ω - ∫ a, query i a ∂law|} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (- (2 * n * ε ^ 2)) := by
  refine simultaneous_sample_mean hn μ draw hdraw query hquery hbound
    (fun i => ∫ a, query i a ∂law) ?_ hm ε hε
  intro i j
  rw [← hlaw j]
  exact (integral_map (hm j) (hquery i).aestronglyMeasurable).symm

/-- The logarithmic sample condition yields the simultaneous confidence
bound in the empirical-mean branch of Proposition 17. -/
theorem log_budget_bounds_tail [Nonempty I] (n : ℕ) (ε δ : ℝ) (hδ : 0 < δ)
    (hbudget : Real.log (2 * (Fintype.card I : ℝ) / δ) ≤ 2 * n * ε ^ 2) :
    2 * (Fintype.card I : ℝ) * Real.exp (- (2 * n * ε ^ 2)) ≤ δ := by
  let m : ℝ := 2 * Fintype.card I
  have hm : 0 < m := mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have hratio : 0 < m / δ := div_pos hm hδ
  have hexp : Real.exp (- (2 * n * ε ^ 2)) ≤ Real.exp (- Real.log (m / δ)) :=
    Real.exp_le_exp.2 (neg_le_neg hbudget)
  change m * Real.exp (- (2 * n * ε ^ 2)) ≤ δ
  calc
    m * Real.exp (- (2 * n * ε ^ 2)) ≤ m * Real.exp (- Real.log (m / δ)) :=
      mul_le_mul_of_nonneg_left hexp hm.le
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log hratio]
      field_simp

end Qatlib.Papers.ShadowTomoAar18.ClassicalMean
