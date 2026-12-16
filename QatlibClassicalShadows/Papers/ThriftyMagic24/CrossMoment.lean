/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.MultiShotShadow
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.GroupedShadowMeans
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The four-copy moment of repeated shadow measurements

[ChenZhuThrifty24], equations (1)–(3). The same finite random setting is used
for two fresh Born measurements. The four-copy operator is independent of the
state and the observable. The covariance is the variance of the conditional
inverse-channel score. This identity does not assume a unitary design.

[Fixed source](https://arxiv.org/pdf/2410.23977v1)
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.ThriftyMagic24.CrossMoment

open Qatlib Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped BigOperators Classical ComplexOrder Kronecker

set_option autoImplicit false

variable {S : Type} [Fintype S] {D : ℕ}

/-- The outcome projectors for two fresh shots, each duplicated on its score and state copy. -/
def crossProjectors (U : S → Operator D) (u : S) (a b : Fin D) :
    Matrix ((Fin D × Fin D) × (Fin D × Fin D)) ((Fin D × Fin D) × (Fin D × Fin D)) ℂ :=
  let A := ensembleProjector U (u, a)
  let B := ensembleProjector U (u, b)
  (A ⊗ₖ A) ⊗ₖ (B ⊗ₖ B)

/-- The fourth cross moment averages a single setting over both copies of each outcome projector. -/
def fourthCrossMoment (μ : FinDist S) (U : S → Operator D) :
    Matrix ((Fin D × Fin D) × (Fin D × Fin D)) ((Fin D × Fin D) × (Fin D × Fin D)) ℂ :=
  ∑ u, (μ.prob u : ℂ) • ∑ a, ∑ b, crossProjectors U u a b

/-- The real variance of the conditional Born score as the setting varies. -/
def settingVariance (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ O : Operator D) (hρ : IsDensityOperator ρ) : ℝ :=
  μ.variance fun u => (rotatedBornLaw U hU ρ hρ u).expect fun b =>
    ensembleStatistic μ U hM O (u, b)

/-- The diagonal of a rotated Hermitian matrix equals the complex embedding of its real part. -/
private theorem diagonal_real (U : Operator D) {A : Operator D}
    (hA : A.IsHermitian) (b : Fin D) :
    (U * A * Uᴴ) b b = (((U * A * Uᴴ) b b).re : ℂ) := by
  have he : (U * A * Uᴴ)ᴴ = U * A * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hb := congrFun (congrFun he b) b
  change star ((U * A * Uᴴ) b b) = (U * A * Uᴴ) b b at hb
  have him := congrArg Complex.im hb
  rw [Complex.star_def, Complex.conj_im] at him
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

/-- Contracting the fourth cross moment reproduces the second moment of the actual conditional score. -/
theorem conditional_second_moment (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) (hO : O.IsHermitian) :
    let A := (ensembleMeasurementEquiv μ U hM).symm O
    let s := fun u => (rotatedBornLaw U hU ρ hρ u).expect fun b =>
      ensembleStatistic μ U hM O (u, b)
    (Matrix.trace (fourthCrossMoment μ U * ((A ⊗ₖ ρ) ⊗ₖ (A ⊗ₖ ρ)))).re =
      μ.expect (fun u => (s u)^2) := by
  intro A s
  have hA : A.IsHermitian := by
    apply hM.injective
    rw [ensembleMeasurementMap_conjTranspose]
    change ((ensembleMeasurementEquiv μ U hM) A)ᴴ = (ensembleMeasurementEquiv μ U hM) A
    rw [(ensembleMeasurementEquiv μ U hM).apply_symm_apply O, hO.eq]
  let w := fun u b => ((U u * ρ * (U u)ᴴ) b b).re
  let f := fun u b => ((U u * A * (U u)ᴴ) b b).re
  have hterm (u : S) (a b : Fin D) :
      (Matrix.trace (crossProjectors U u a b * ((A ⊗ₖ ρ) ⊗ₖ (A ⊗ₖ ρ)))).re =
        (w u a * f u a) * (w u b * f u b) := by
    simp only [crossProjectors, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      rotated_trace_diagonal]
    rw [diagonal_real (U u) hA a, diagonal_real (U u) hA b,
      diagonal_real (U u) hρ.1.isHermitian a, diagonal_real (U u) hρ.1.isHermitian b]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, w, f]
    ring
  have hscore (u : S) : s u = ∑ b, w u b * f u b := by
    simp only [s, FinDist.expect, rotated_born_prob, inverse_score_diagonal, w, f, A]
  simp only [fourthCrossMoment, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, FinDist.expect, hscore]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  simp only [hterm, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The finite form of equations (1)–(3) for a Hermitian observable and a physical density operator. -/
theorem setting_variance_trace (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) (hO : O.IsHermitian) :
    let A := (ensembleMeasurementEquiv μ U hM).symm O
    settingVariance μ U hU hM ρ O hρ =
      (Matrix.trace (fourthCrossMoment μ U * ((A ⊗ₖ ρ) ⊗ₖ (A ⊗ₖ ρ)))).re -
        (Matrix.trace (O * ρ)).re^2 := by
  intro A
  have hm := (group_mean μ (rotatedBornLaw U hU ρ hρ)
    (fun u b => ensembleStatistic μ U hM O (u, b)) (K := 1) (by decide)).symm.trans
    (grouped_shadow_expect μ U hU hM ρ O hρ (R := 1) (by decide))
  rw [settingVariance, μ.variance_eq_expect_sq_sub, hm]
  exact congrArg (fun x : ℝ => x - (Matrix.trace (O * ρ)).re^2)
    (conditional_second_moment μ U hU hM ρ O hρ hO).symm

/-- At one reused setting the variance interpolates between a single shot and the setting variance.
Each additional outcome uses a fresh copy of the density operator. -/
theorem repeated_shot_variance (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) {R : ℕ} (hR : 0 < R) :
    let p := rotatedBornLaw U hU ρ hρ
    let f := fun u b => ensembleStatistic μ U hM O (u, b)
    (settingShots μ p R).variance (groupAverage f) =
      (ensembleRecordLaw μ U hU ρ hρ).variance (ensembleStatistic μ U hM O) / R +
        (1 - 1 / (R : ℝ)) * settingVariance μ U hU hM ρ O hρ := by
  intro p f
  let q := settingShots μ p R
  let g := groupAverage f (K := R)
  have singleton : (independentSampleLaw (fun _ : Fin 1 => q)).variance (FinDist.avg g) =
      q.variance g := by
    change (∑ ω : Fin 1 → _, q.probOf ω * (FinDist.avg g ω -
      (∑ τ : Fin 1 → _, q.probOf τ * FinDist.avg g τ))^2) = _
    rw [q.expect_avg g (by decide : 0 < 1)]
    simpa using q.expect_avg_sub_sq g (by decide : 0 < 1)
  have hsecond :
      (ensembleRecordLaw μ U hU ρ hρ).expect (fun o => (ensembleStatistic μ U hM O o)^2) =
        μ.expect (fun u => (p u).expect (fun b => (f u b)^2)) := by
    simp only [FinDist.expect, Fintype.sum_prod_type, p, f,
      (finite_ensemble_actual_kraus_born S D μ U hU).2 ρ hρ, Finset.mul_sum, mul_assoc]
    rfl
  have hmean := (group_mean μ p f hR).symm.trans (grouped_shadow_expect μ U hU hM ρ O hρ hR)
  have h := multi_shot_variance μ p f (M := 1) (K := R) (by decide) hR
  change (independentSampleLaw (fun _ : Fin 1 => q)).variance (FinDist.avg g) = _ at h
  rw [singleton, shared_setting_product] at h
  change q.variance g = _
  rw [h, settingVariance, FinDist.variance_eq_expect_sq_sub (ensembleRecordLaw μ U hU ρ hρ),
    FinDist.variance_eq_expect_sq_sub μ, hsecond, ensemble_expect_statistic μ U hU hM ρ hρ O]
  change _ = _ + _ * (μ.expect (fun u => ((p u).expect (f u))^2) -
    (μ.expect (fun u => (p u).expect (f u)))^2)
  rw [hmean]
  simp only [Nat.cast_one, div_one, pow_two]
  ring

/-- Sum out the last tensor index while keeping the other three outcomes. -/
def traceLastCopy :
    Matrix ((Fin D × Fin D) × (Fin D × Fin D)) ((Fin D × Fin D) × (Fin D × Fin D)) ℂ →ₗ[ℂ]
      Matrix ((Fin D × Fin D) × Fin D) ((Fin D × Fin D) × Fin D) ℂ where
  toFun A i j := ∑ k, A (i.1, (i.2, k)) (j.1, (j.2, k))
  map_add' A B := by
    ext i j
    change (∑ k : Fin D, (A (i.1, (i.2, k)) (j.1, (j.2, k)) +
      B (i.1, (i.2, k)) (j.1, (j.2, k)))) =
      (∑ k : Fin D, A (i.1, (i.2, k)) (j.1, (j.2, k))) +
        ∑ k : Fin D, B (i.1, (i.2, k)) (j.1, (j.2, k))
    exact Finset.sum_add_distrib
  map_smul' c A := by
    ext i j
    change (∑ k : Fin D, c * A (i.1, (i.2, k)) (j.1, (j.2, k))) =
      c * ∑ k : Fin D, A (i.1, (i.2, k)) (j.1, (j.2, k))
    rw [Finset.mul_sum]

/-- In the computational-basis version of Appendix E.4, tracing out the fourth copy
leaves the second moment on the first two copies and the identity on the third. -/
theorem trace_last_copy (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    traceLastCopy (fourthCrossMoment μ U) =
      ∑ u, (μ.prob u : ℂ) •
        ((∑ a : Fin D, ensembleProjector U (u, a) ⊗ₖ ensembleProjector U (u, a)) ⊗ₖ
          (1 : Operator D)) := by
  have hterm (u : S) (a b : Fin D) :
      traceLastCopy (crossProjectors U u a b) =
        (ensembleProjector U (u, a) ⊗ₖ ensembleProjector U (u, a)) ⊗ₖ
          ensembleProjector U (u, b) := by
    ext ⟨i, v⟩ ⟨j, w⟩
    let A := ensembleProjector U (u, a)
    let B := ensembleProjector U (u, b)
    change ∑ k : Fin D, (A i.1 j.1 * A i.2 j.2) * (B v w * B k k) =
      (A i.1 j.1 * A i.2 j.2) * B v w
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
    change (A i.1 j.1 * A i.2 j.2 * B v w) * Matrix.trace B = _
    rw [ensembleProjector_trace U hU (u, b), mul_one]
  simp only [fourthCrossMoment, map_sum, map_smul, hterm]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  ext ⟨i, v⟩ ⟨j, w⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.mul_sum]
  rw [← Matrix.sum_apply, ensembleProjector_sum_axis U hU u, Finset.sum_mul]

/-- The centered four-copy formula for the physical finite repeated-measurement protocol. -/
def FourCopyVariance : Prop :=
  ∀ {S : Type} [Fintype S] {D : ℕ} (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D),
    ∀ (hρ : IsDensityOperator ρ), O.IsHermitian →
      let A := (ensembleMeasurementEquiv μ U hM).symm O
      settingVariance μ U hU hM ρ O hρ =
        (Matrix.trace (fourthCrossMoment μ U * ((A ⊗ₖ ρ) ⊗ₖ (A ⊗ₖ ρ)))).re -
          (Matrix.trace (O * ρ)).re^2

/-- Equations (2)–(3) hold for every finite physical ensemble with an inverse
measurement map and every Hermitian observable. -/
theorem four_copy_variance : FourCopyVariance := by
  intro S _ D μ U hU hM ρ O hρ hO
  exact setting_variance_trace μ U hU hM ρ O hρ hO

end Qatlib.Papers.ThriftyMagic24.CrossMoment
