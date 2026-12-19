/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.InverseWeightedDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp

/-! # State estimation error of a dual frame

Korhonen et al., arXiv:2511.02555v2, Eq. (10) and Appendix A, Eqs. (A2)–(A3). The state
estimation mean squared error of a Hermitian dual is the total, over any real orthonormal
basis of observables, of the one-shot Born variances. Hence the inverse weighted dual
minimizes it among all duals, and its second moment for an observable is the quadratic form
of the weighted frame map on a preimage of that observable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators InnerProductSpace ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.LocalDualKor26.MainResults.StateMSE

open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.LocalDualKor26.MainResults.InverseWeightedDual

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [Fintype X]

/-- Any real inner product space of finite dimension has a finite orthonormal basis. -/
theorem exists_orthonormalBasis : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :=
  ⟨InnerProductSpace.gramSchmidtOrthonormalBasis (by simp) (Module.finBasis ℝ V)⟩

omit [FiniteDimensional ℝ V] in
/-- Parseval: a weighted squared norm is the total of the squared basis coefficients. -/
theorem weighted_norm_sq_eq_sum (p : X → ℝ) (D : X → V) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    (∑ x, p x * ⟪D x, D x⟫_ℝ) = ∑ i, ∑ x, p x * ⟪D x, b i⟫_ℝ^2 := by
  have hpair : ∀ x, ⟪D x, D x⟫_ℝ = ∑ i, ⟪D x, b i⟫_ℝ * ⟪b i, D x⟫_ℝ :=
    fun x => (b.sum_inner_mul_inner (D x) (D x)).symm
  rw [Finset.sum_congr rfl fun x _ => by rw [hpair x, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_comm (b i) (D x)]
  ring

/-- Eq. (10): the second moment of the inverse weighted dual for a vector with frame preimage
`y` is the quadratic form `⟪frame p e y, y⟫`. -/
theorem inverseWeightedDual_second_moment (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (y : V) :
    (∑ x, p x * ⟪inverseWeightedDual p e hp hic x, frame p e y⟫_ℝ^2) = ⟪frame p e y, y⟫_ℝ := by
  simp_rw [inverseWeightedDual_inner]
  rw [frame_form]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp [(hp x).ne']

/-- Among duals, the inverse weighted dual has the least weighted squared operator norm. -/
theorem inverseWeightedDual_min_norm (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (D : X → V)
    (hD : ∀ A : V, (∑ x, ⟪D x,A⟫_ℝ • e x) = A) :
    (∑ x, p x * ⟪inverseWeightedDual p e hp hic x, inverseWeightedDual p e hp hic x⟫_ℝ) ≤
      ∑ x, p x * ⟪D x, D x⟫_ℝ := by
  obtain ⟨b⟩ := exists_orthonormalBasis (V := V)
  rw [weighted_norm_sq_eq_sum p (fun x => inverseWeightedDual p e hp hic x) b,
    weighted_norm_sq_eq_sum p D b]
  refine Finset.sum_le_sum fun i _ => ?_
  have hy : frame p e ((frameInverse p e hp hic).symm (b i)) = b i := frame_frameInverse_symm p e hp hic _
  have hw : (∑ x, ⟪D x, b i⟫_ℝ • e x) = frame p e ((frameInverse p e hp hic).symm (b i)) := by
    rw [hy]; exact hD (b i)
  have h := inverseWeightedDual_minimize p e hp hic _ (fun x => ⟪D x, b i⟫_ℝ) hw
  rwa [hy] at h

variable {d : ℕ}

/-- A density operator as a Hermitian operator. -/
noncomputable def stateHermitian (ρ : Operator d) (hρ : IsDensityOperator ρ) :
    HermitianMat (Fin d) ℂ := ⟨ρ, hρ.1.isHermitian⟩

/-- The matrix of a density operator viewed as a Hermitian operator. -/
theorem stateHermitian_mat (ρ : Operator d) (hρ : IsDensityOperator ρ) :
    (stateHermitian ρ hρ).mat = ρ := rfl

/-- State estimation mean squared error of Eq. (A2) for a dual `D` on the state `ρ`. -/
noncomputable def stateMSE (E : FinitePOVM X d) (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (D : X → HermitianMat (Fin d) ℂ) : ℝ :=
  (∑ x, (povmRecordLaw E ρ hρ).prob x * ⟪D x, D x⟫_ℝ) -
    ⟪stateHermitian ρ hρ, stateHermitian ρ hρ⟫_ℝ

variable [DecidableEq X] in
/-- For a dual, the MSE is the total over an orthonormal basis of the one-shot Born variances
of the basis observables. -/
theorem stateMSE_eq_sum_variance (E : FinitePOVM X d) (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (D : X → HermitianMat (Fin d) ℂ) (hD : ∀ A : HermitianMat (Fin d) ℂ,
      (∑ x, ⟪D x,A⟫_ℝ • effectVector E x) = A) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (HermitianMat (Fin d) ℂ)) :
    stateMSE E ρ hρ D =
      ∑ i, (povmRecordLaw E ρ hρ).variance (fun x => ⟪D x, b i⟫_ℝ) := by
  have hvar : ∀ i, (povmRecordLaw E ρ hρ).variance (fun x => ⟪D x, b i⟫_ℝ) =
      (∑ x, (povmRecordLaw E ρ hρ).prob x * ⟪D x, b i⟫_ℝ^2) -
        ⟪b i, stateHermitian ρ hρ⟫_ℝ^2 := by
    intro i
    rw [FinDist.variance_eq_expect_sq_sub, reconstruction_mean E ρ hρ (b i) _ (hD (b i))]
    rfl
  simp_rw [hvar]
  unfold stateMSE
  rw [Finset.sum_sub_distrib, ← weighted_norm_sq_eq_sum (povmRecordLaw E ρ hρ).prob D b]
  have hp : ∀ i, ⟪b i, stateHermitian ρ hρ⟫_ℝ^2 =
      ⟪stateHermitian ρ hρ, b i⟫_ℝ *
        ⟪b i, stateHermitian ρ hρ⟫_ℝ := by
    intro i
    rw [real_inner_comm]
    ring
  simp_rw [hp]
  rw [← b.sum_inner_mul_inner]

/-- Eq. (A3): the inverse weighted dual of the Born law minimizes the state estimation MSE
among all Hermitian duals. -/
theorem born_inverseWeightedDual_min_mse (E : FinitePOVM X d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) (hp : ∀ x, 0 < (povmRecordLaw E ρ hρ).prob x)
    (hic : ∀ y : HermitianMat (Fin d) ℂ, (∀ x, ⟪effectVector E x,y⟫_ℝ = 0) → y = 0)
    (D : X → HermitianMat (Fin d) ℂ) (hD : ∀ A : HermitianMat (Fin d) ℂ,
      (∑ x, ⟪D x,A⟫_ℝ • effectVector E x) = A) :
    stateMSE E ρ hρ
        (inverseWeightedDual (povmRecordLaw E ρ hρ).prob (effectVector E) hp hic) ≤
      stateMSE E ρ hρ D := by
  unfold stateMSE
  exact sub_le_sub_right (inverseWeightedDual_min_norm _ _ hp hic D hD) _

variable [DecidableEq X] in
/-- Eq. (10) for the Born law: the variance of the optimal dual for the observable with
frame preimage `y` is the frame quadratic form minus the squared expectation. -/
theorem born_inverseWeightedDual_variance_eq (E : FinitePOVM X d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) (hp : ∀ x, 0 < (povmRecordLaw E ρ hρ).prob x)
    (hic : ∀ y : HermitianMat (Fin d) ℂ, (∀ x, ⟪effectVector E x,y⟫_ℝ = 0) → y = 0)
    (y : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).variance (fun x => ⟪inverseWeightedDual (povmRecordLaw E ρ hρ).prob
        (effectVector E) hp hic x, frame (povmRecordLaw E ρ hρ).prob (effectVector E) y⟫_ℝ) =
      ⟪frame (povmRecordLaw E ρ hρ).prob (effectVector E) y, y⟫_ℝ -
        ⟪frame (povmRecordLaw E ρ hρ).prob (effectVector E) y,
          stateHermitian ρ hρ⟫_ℝ^2 := by
  rw [FinDist.variance_eq_expect_sq_sub,
    reconstruction_mean E ρ hρ _ _ (inverseWeightedDual_reconstruct _ _ hp hic y)]
  change (∑ x, (povmRecordLaw E ρ hρ).prob x * ⟪inverseWeightedDual (povmRecordLaw E ρ hρ).prob
      (effectVector E) hp hic x, frame (povmRecordLaw E ρ hρ).prob (effectVector E) y⟫_ℝ^2) - _ = _
  rw [inverseWeightedDual_second_moment]
  rfl

end Qatlib.Papers.LocalDualKor26.MainResults.StateMSE
