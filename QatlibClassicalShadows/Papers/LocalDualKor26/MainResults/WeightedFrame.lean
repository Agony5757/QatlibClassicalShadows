/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.MeasurementStatisticsDefs
public import QuantumInfo.ForMathlib.HermitianMat.Inner
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Minimum weighted second moment of a fixed frame estimator

Korhonen et al., arXiv:2511.02555v2, §II.B–C, Eqs. (7)–(10). In the
Hermitian operator application the real inner product is the trace pairing,
the frame vectors are the POVM effects, and the weights are the probabilities
of its outcomes on the state used to choose the dual.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators InnerProductSpace ComplexOrder
namespace Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame

variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real frame map weighted by the inverse of each positive outcome probability. -/
noncomputable def frame (p : I → ℝ) (e : I → V) : V →ₗ[ℝ] V where
  toFun x := ∑ i, (⟪e i,x⟫_ℝ / p i) • e i
  map_add' x y := by simp [inner_add_right, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [real_inner_smul_right, mul_div_assoc, Finset.smul_sum, smul_smul]

/-- Its quadratic form is the nonnegative weighted sum of the squared frame coefficients. -/
theorem frame_form (p : I → ℝ) (e : I → V) (x : V) :
    ⟪frame p e x,x⟫_ℝ = ∑ i, ⟪e i,x⟫_ℝ^2/p i := by
  change ⟪∑ i, (⟪e i,x⟫_ℝ/p i) • e i,x⟫_ℝ = _
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]
  ring

/-- On a finite real operator space an informationally complete family and strictly
positive probabilities suffice for existence and uniqueness of each weighted-frame inverse. -/
theorem frame_bijective [FiniteDimensional ℝ V] (p : I → ℝ) (e : I → V)
    (hp : ∀ i, 0 < p i) (ic : ∀ x : V, (∀ i, ⟪e i,x⟫_ℝ = 0) → x = 0) :
    Function.Bijective (frame p e) := by
  have inj : Function.Injective (frame p e) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply ic x
    have hz := frame_form p e x
    rw [hx,inner_zero_left] at hz
    have hn (i : I) : 0 ≤ ⟪e i,x⟫_ℝ^2/p i := div_nonneg (sq_nonneg _) (hp i).le
    intro i
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz.symm i (Finset.mem_univ i)
    exact (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ht).resolve_right (hp i).ne'))
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩

/-- For every other dual coefficient vector giving the same operator, the extra
second moment is exactly a sum of squared residuals. -/
theorem second_moment_gap (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (x : V) (w : I → ℝ) (reconstruct : ∑ i, w i • e i = frame p e x) :
    (∑ i, p i*(w i)^2) - (∑ i, p i*(⟪e i,x⟫_ℝ/p i)^2) =
      ∑ i, p i*(w i-⟪e i,x⟫_ℝ/p i)^2 := by
  have orth := congrArg (fun y : V => ⟪y,x⟫_ℝ) reconstruct
  simp only [sum_inner, real_inner_smul_left, frame_form] at orth
  have split : ∀ i, p i*(w i-⟪e i,x⟫_ℝ/p i)^2 =
      p i*(w i)^2 - p i*(⟪e i,x⟫_ℝ/p i)^2 -
      2*(w i*⟪e i,x⟫_ℝ-⟪e i,x⟫_ℝ^2/p i) := by
    intro i
    field_simp [(hp i).ne']
    ring
  simp_rw [split]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, orth]
  ring

/-- The inverse-frame coefficients truly minimize the second moment among all reconstructions. -/
theorem coefficients_minimize (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (x : V) (w : I → ℝ) (reconstruct : ∑ i, w i • e i = frame p e x) :
    ∑ i, p i*(⟪e i,x⟫_ℝ/p i)^2 ≤ ∑ i, p i*(w i)^2 := by
  have h := second_moment_gap p e hp x w reconstruct
  have hn : 0 ≤ ∑ i, p i*(w i-⟪e i,x⟫_ℝ/p i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
  linarith


/-- The Born-weighted real frame map is symmetric for the real trace pairing. -/
theorem frame_symm (p : I → ℝ) (e : I → V) (x y : V) :
    ⟪frame p e x,y⟫_ℝ = ⟪x,frame p e y⟫_ℝ := by
  change ⟪∑ i, (⟪e i,x⟫_ℝ/p i) • e i,y⟫_ℝ = ⟪x,∑ i, (⟪e i,y⟫_ℝ/p i) • e i⟫_ℝ
  rw [sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (e i)]
  ring

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt

variable {J : Type 0} [Fintype J]

/-- A physical measurement effect viewed as a vector for the Hermitian trace pairing. -/
def effectVector {d : ℕ} (E : FinitePOVM J d) (i : J) : HermitianMat (Fin d) ℂ :=
  ⟨E.effect i,E.effect_isHermitian i⟩

/-- One state-dependent family of dual operators attains minimum second moment
for every observable, among unbiased operator reconstructions, on the positive Born support. -/
theorem physical_optimal_dual {d : ℕ} (E : FinitePOVM J d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 < (povmRecordLaw E ρ hρ).prob i)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i,x⟫_ℝ = 0) → x = 0) :
    ∃ D : J → HermitianMat (Fin d) ℂ, ∀ A : HermitianMat (Fin d) ℂ,
      (∑ i, ⟪D i,A⟫_ℝ • effectVector E i) = A ∧
      ∀ w : J → ℝ, (∑ i, w i • effectVector E i) = A →
        (∑ i, (povmRecordLaw E ρ hρ).prob i * ⟪D i,A⟫_ℝ^2) ≤
          ∑ i, (povmRecordLaw E ρ hρ).prob i * (w i)^2 := by
  classical
  let p := (povmRecordLaw E ρ hρ).prob
  let e := effectVector E
  have onto := (frame_bijective p e hp hic).2
  choose z hz using fun i => onto (e i)
  refine ⟨fun i => (p i)⁻¹ • z i, ?_⟩
  intro A
  obtain ⟨x,hx⟩ := onto A
  have hcoeff (i : J) : ⟪(p i)⁻¹ • z i,A⟫_ℝ = ⟪e i,x⟫_ℝ / p i := by
    rw [real_inner_smul_left, ← hx, ← frame_symm, hz]
    ring
  simp_rw [hcoeff]
  refine ⟨hx,?_⟩
  intro w hw
  exact coefficients_minimize p e hp x w (hw.trans hx.symm)


open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Reconstructing one Hermitian observable fixes the expected score for every physical state. -/
theorem reconstruction_mean {d : ℕ} (E : FinitePOVM J d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) (A : HermitianMat (Fin d) ℂ) (w : J → ℝ)
    (hw : ∑ i, w i • effectVector E i = A) :
    (povmRecordLaw E ρ hρ).expect w = (A.mat*ρ).trace.re := by
  let state : HermitianMat (Fin d) ℂ := ⟨ρ,hρ.1.isHermitian⟩
  have he (i : J) : ⟪effectVector E i,state⟫_ℝ = (povmRecordLaw E ρ hρ).prob i := by
    rw [HermitianMat.inner_eq_re_trace]
    rfl
  have H := congrArg (fun v : HermitianMat (Fin d) ℂ => ⟪v,state⟫_ℝ) hw
  simp only [sum_inner, real_inner_smul_left, he] at H
  rw [HermitianMat.inner_eq_re_trace] at H
  change (∑ i, w i * (povmRecordLaw E ρ hρ).prob i) = (A.mat * ρ).trace.re at H
  simpa only [FinDist.expect, mul_comm] using H

/-- On a faithful POVM outcome law one dual family simultaneously minimizes the
actual Born variance for every Hermitian observable and every exact competitor. -/
theorem born_variance_optimum {d : ℕ} (E : FinitePOVM J d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 < (povmRecordLaw E ρ hρ).prob i)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i,x⟫_ℝ = 0) → x = 0) :
    ∃ D : J → HermitianMat (Fin d) ℂ, ∀ A : HermitianMat (Fin d) ℂ,
      (∑ i, ⟪D i,A⟫_ℝ • effectVector E i) = A ∧
      ∀ w : J → ℝ, (∑ i, w i • effectVector E i) = A →
        (povmRecordLaw E ρ hρ).variance (fun i => ⟪D i,A⟫_ℝ) ≤ (povmRecordLaw E ρ hρ).variance w := by
  classical
  obtain ⟨D,hD⟩ := physical_optimal_dual E ρ hρ hp hic
  refine ⟨D,fun A => ⟨(hD A).1,?_⟩⟩
  intro w hw
  rw [FinDist.variance_eq_expect_sq_sub, FinDist.variance_eq_expect_sq_sub,
    reconstruction_mean E ρ hρ A _ (hD A).1, reconstruction_mean E ρ hρ A w hw]
  exact sub_le_sub_right ((hD A).2 w hw) _

end Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
