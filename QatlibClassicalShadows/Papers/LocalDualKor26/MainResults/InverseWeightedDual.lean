/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.WeightedFrame
import Mathlib.Tactic.Linarith

/-! # Duals built from the inverse weighted frame

For strictly positive outcome weights on a complete effect frame, the inverse of the weighted
frame map applied to each effect and divided by that weight is a dual whose coefficients
minimize the weighted second moment among all reconstructions of the same observable. The
division by the weight is forced by the reconstruction identity; Korhonen et al.,
arXiv:2511.02555v2, Eqs. (7) and (9) print the duals without it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators InnerProductSpace ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.LocalDualKor26.MainResults.InverseWeightedDual

open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [Fintype X]

/-- The weighted frame map as an equivalence, available for positive weights on a complete frame;
its `symm` is the inverse weighted frame map. -/
noncomputable def frameInverse (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) : V ≃ V :=
  Equiv.ofBijective (frame p e) (frame_bijective p e hp hic)

/-- The frame equivalence maps a vector to its weighted frame image. -/
theorem frameInverse_apply (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (y : V) :
    frameInverse p e hp hic y = frame p e y := rfl

/-- Applying the frame map to the inverse image recovers the vector. -/
theorem frame_frameInverse_symm (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (y : V) :
    frame p e ((frameInverse p e hp hic).symm y) = y :=
  (frameInverse p e hp hic).apply_symm_apply y

/-- Two vectors with the same weighted frame image coincide. -/
theorem frame_injective (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (y y' : V)
    (h : frame p e y = frame p e y') : y = y' :=
  (frame_bijective p e hp hic).1 h

/-- The dual operators of the inverse weighted frame. -/
noncomputable def inverseWeightedDual (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) : X → V :=
  fun x => (p x)⁻¹ • (frameInverse p e hp hic).symm (e x)

/-- The coefficient of the inverse weighted dual is the frame coefficient divided by the
outcome weight. -/
theorem inverseWeightedDual_inner (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (y : V) (x : X) :
    ⟪inverseWeightedDual p e hp hic x, frame p e y⟫_ℝ = ⟪e x, y⟫_ℝ / p x := by
  have hz : frame p e ((frameInverse p e hp hic).symm (e x)) = e x :=
    frame_frameInverse_symm p e hp hic (e x)
  simp only [inverseWeightedDual, real_inner_smul_left]
  rw [← frame_symm p e ((frameInverse p e hp hic).symm (e x)) y, hz, inv_mul_eq_div]

/-- The inverse weighted dual reconstructs every vector in the image of the frame map. -/
theorem inverseWeightedDual_reconstruct (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (y : V) :
    (∑ x, ⟪inverseWeightedDual p e hp hic x, frame p e y⟫_ℝ • e x) = frame p e y := by
  simp_rw [inverseWeightedDual_inner]
  rfl

/-- Its coefficients minimize the weighted second moment among all reconstructions. -/
theorem inverseWeightedDual_minimize (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (y : V) (w : X → ℝ)
    (hw : (∑ x, w x • e x) = frame p e y) :
    (∑ x, p x * ⟪inverseWeightedDual p e hp hic x, frame p e y⟫_ℝ^2) ≤ ∑ x, p x * (w x)^2 := by
  simp_rw [inverseWeightedDual_inner]
  exact coefficients_minimize p e hp y w hw

/-- On a complete frame the weighted frame map is onto, so the inverse weighted dual is a dual
and is simultaneously second-moment optimal for every vector. -/
theorem inverseWeightedDual_optimal (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (A : V) :
    (∑ x, ⟪inverseWeightedDual p e hp hic x, A⟫_ℝ • e x) = A ∧
      ∀ w : X → ℝ, (∑ x, w x • e x) = A →
        (∑ x, p x * ⟪inverseWeightedDual p e hp hic x, A⟫_ℝ^2) ≤ ∑ x, p x * (w x)^2 := by
  have hA : frame p e ((frameInverse p e hp hic).symm A) = A := frame_frameInverse_symm p e hp hic A
  rw [← hA]
  exact ⟨inverseWeightedDual_reconstruct p e hp hic _,
    fun w hw => inverseWeightedDual_minimize p e hp hic _ w hw⟩

/-- Any dual minimizing every weighted second moment coincides with the inverse weighted dual. -/
theorem eq_inverseWeightedDual (p : X → ℝ) (e : X → V) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) (D : X → V)
    (hD : ∀ A : V, (∑ x, ⟪D x,A⟫_ℝ • e x) = A)
    (hmin : ∀ A : V, ∀ w : X → ℝ, (∑ x, w x • e x) = A →
      (∑ x, p x * ⟪D x,A⟫_ℝ^2) ≤ ∑ x, p x * (w x)^2) :
    D = inverseWeightedDual p e hp hic := by
  funext x
  have hcoeff : ∀ A : V, ⟪D x,A⟫_ℝ = ⟪inverseWeightedDual p e hp hic x,A⟫_ℝ := by
    intro A
    obtain ⟨y, hy⟩ := (frame_bijective p e hp hic).2 A
    have hyD : (∑ x', ⟪D x',frame p e y⟫_ℝ • e x') = frame p e y := by
      rw [hy]; exact hD A
    have hyS : (∑ x', ⟪inverseWeightedDual p e hp hic x',frame p e y⟫_ℝ • e x') = frame p e y :=
      inverseWeightedDual_reconstruct p e hp hic y
    have hle : (∑ x', p x' * ⟪D x',frame p e y⟫_ℝ^2) ≤
        ∑ x', p x' * ⟪inverseWeightedDual p e hp hic x',frame p e y⟫_ℝ^2 := by
      have h := hmin A (fun x' => ⟪inverseWeightedDual p e hp hic x',A⟫_ℝ) (by
        rw [← hy]; exact hyS)
      rw [← hy] at h
      exact h
    have hgap := second_moment_gap p e hp y (fun x' => ⟪D x',frame p e y⟫_ℝ) hyD
    simp_rw [← inverseWeightedDual_inner p e hp hic y] at hgap
    have hnn : 0 ≤ (∑ x', p x' *
        (⟪D x',frame p e y⟫_ℝ - ⟪inverseWeightedDual p e hp hic x',frame p e y⟫_ℝ)^2) :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (hp x').le (sq_nonneg _)
    have hzero : (∑ x', p x' *
        (⟪D x',frame p e y⟫_ℝ - ⟪inverseWeightedDual p e hp hic x',frame p e y⟫_ℝ)^2) = 0 := by
      linarith
    have hterm : p x * (⟪D x,frame p e y⟫_ℝ -
        ⟪inverseWeightedDual p e hp hic x,frame p e y⟫_ℝ)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => mul_nonneg (hp x').le (sq_nonneg _))).mp
        hzero x (Finset.mem_univ x)
    have hs : (⟪D x,frame p e y⟫_ℝ - ⟪inverseWeightedDual p e hp hic x,frame p e y⟫_ℝ)^2 = 0 := by
      rcases mul_eq_zero.mp hterm with h | h
      · exact absurd h (hp x).ne'
      · exact h
    rw [hy] at hs
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hdiff : ⟪D x - inverseWeightedDual p e hp hic x,
      D x - inverseWeightedDual p e hp hic x⟫_ℝ = 0 := by
    simp only [inner_sub_left, inner_sub_right, hcoeff]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

variable {d : ℕ}

/-- Any Hermitian dual of the effects gives the Born mean of every observable on every
physical state, so a dual fitted from other data stays unbiased on independent evaluation
records (Appendix C). -/
theorem dual_born_mean (E : FinitePOVM X d) (D : X → HermitianMat (Fin d) ℂ)
    (hD : ∀ A : HermitianMat (Fin d) ℂ, (∑ x, ⟪D x,A⟫_ℝ • effectVector E x) = A)
    (ρ : Operator d) (hρ : IsDensityOperator ρ) (A : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).expect (fun x => ⟪D x,A⟫_ℝ) = ⟪A, ⟨ρ, hρ.1.isHermitian⟩⟫_ℝ :=
  reconstruction_mean E ρ hρ A _ (hD A)

/-- The dual fitted from arbitrary strictly positive outcome weights is a dual and minimizes
the weighted second moment for every observable. -/
theorem weighted_optimal_dual (E : FinitePOVM X d) (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (hic : ∀ y : HermitianMat (Fin d) ℂ, (∀ x, ⟪effectVector E x,y⟫_ℝ = 0) → y = 0) :
    ∃ D : X → HermitianMat (Fin d) ℂ, ∀ A : HermitianMat (Fin d) ℂ,
      (∑ x, ⟪D x,A⟫_ℝ • effectVector E x) = A ∧
      ∀ w : X → ℝ, (∑ x, w x • effectVector E x) = A →
        (∑ x, p x * ⟪D x,A⟫_ℝ^2) ≤ ∑ x, p x * (w x)^2 :=
  ⟨inverseWeightedDual p (effectVector E) hp hic,
    fun A => inverseWeightedDual_optimal p (effectVector E) hp hic A⟩

variable [DecidableEq X] in
/-- With the Born weights of a state, the inverse weighted dual is the state-optimal dual of
Eqs. (9)–(10): it reconstructs every observable and attains the minimum Born variance. -/
theorem born_inverseWeightedDual_variance (E : FinitePOVM X d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) (hp : ∀ x, 0 < (povmRecordLaw E ρ hρ).prob x)
    (hic : ∀ y : HermitianMat (Fin d) ℂ, (∀ x, ⟪effectVector E x,y⟫_ℝ = 0) → y = 0) :
    (∀ A : HermitianMat (Fin d) ℂ,
      (∑ x, ⟪inverseWeightedDual (povmRecordLaw E ρ hρ).prob (effectVector E) hp hic x,A⟫_ℝ •
        effectVector E x) = A) ∧
      ∀ A : HermitianMat (Fin d) ℂ, ∀ w : X → ℝ, (∑ x, w x • effectVector E x) = A →
        (povmRecordLaw E ρ hρ).variance
            (fun x => ⟪inverseWeightedDual (povmRecordLaw E ρ hρ).prob (effectVector E) hp hic x,A⟫_ℝ) ≤
          (povmRecordLaw E ρ hρ).variance w := by
  refine ⟨fun A => (inverseWeightedDual_optimal _ _ hp hic A).1, fun A w hw => ?_⟩
  rw [FinDist.variance_eq_expect_sq_sub, FinDist.variance_eq_expect_sq_sub,
    reconstruction_mean E ρ hρ A _ ((inverseWeightedDual_optimal _ _ hp hic A).1),
    reconstruction_mean E ρ hρ A w hw]
  exact sub_le_sub_right ((inverseWeightedDual_optimal _ _ hp hic A).2 w hw) _
