/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.StateMSE
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Two-group product frames and k-locally optimal duals

Korhonen et al., arXiv:2511.02555v2, §III and Appendix A, Eqs. (A4)–(A8). For a product frame
`e₁ ⊗ e₂` with product weights `p₁ • p₂`, the Born law of a product state on a product POVM,
the weighted frame map is the Kronecker product of the factor maps. Hence the inverse weighted
dual of the product is the Kronecker product of the factor duals and is the optimal dual of the
product law for every observable on the paired system. The weighted squared norm of a product
dual factorizes, which gives the two-group form of Eq. (A8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators InnerProductSpace ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.LocalDualKor26.MainResults.ProductFrame

open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.LocalDualKor26.MainResults.InverseWeightedDual
open Qatlib.Papers.LocalDualKor26.MainResults.StateMSE

open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The trace pairing of Hermitian Kronecker products factorizes. -/
theorem HermitianMat.kronecker_inner (A C : HermitianMat ι ℂ) (B D : HermitianMat κ ℂ) :
    ⟪A.kronecker B, C.kronecker D⟫_ℝ = ⟪A, C⟫_ℝ * ⟪B, D⟫_ℝ := by
  have h1 := HermitianMat.inner_eq_re_trace (A.kronecker B) (C.kronecker D)
  rw [HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, ← HermitianMat.inner_eq_trace_rc A C,
    ← HermitianMat.inner_eq_trace_rc B D, ← RCLike.ofReal_mul, RCLike.ofReal_re] at h1
  exact h1

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Real scalars pull out of the left Kronecker factor. -/
theorem HermitianMat.kronecker_smul (r : ℝ) (A : HermitianMat ι ℂ) (B : HermitianMat κ ℂ) :
    (r • A).kronecker B = r • A.kronecker B := by
  apply HermitianMat.ext
  show (r • A.mat) ⊗ₖ B.mat = r • (A.mat ⊗ₖ B.mat)
  exact Matrix.kroneckerMap_smul_left _ r
    (fun a b => by rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]) _ _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Real scalars pull out of the right Kronecker factor. -/
theorem HermitianMat.smul_kronecker (r : ℝ) (A : HermitianMat ι ℂ) (B : HermitianMat κ ℂ) :
    A.kronecker (r • B) = r • A.kronecker B := by
  apply HermitianMat.ext
  show A.mat ⊗ₖ (r • B.mat) = r • (A.mat ⊗ₖ B.mat)
  exact Matrix.kroneckerMap_smul_right _ r
    (fun a b => by rw [Algebra.smul_def, Algebra.smul_def]; ring) _ _

/-- Kronecker multiplication by a fixed right factor as a real linear map. -/
def kroneckerLeft (B : HermitianMat κ ℂ) :
    HermitianMat ι ℂ →ₗ[ℝ] HermitianMat (ι × κ) ℂ where
  toFun A := A.kronecker B
  map_add' A₁ A₂ := HermitianMat.add_kronecker _ _ _
  map_smul' r A := by rw [HermitianMat.kronecker_smul, RingHom.id_apply]

/-- Kronecker multiplication by a fixed left factor as a real linear map. -/
def kroneckerRight (A : HermitianMat ι ℂ) :
    HermitianMat κ ℂ →ₗ[ℝ] HermitianMat (ι × κ) ℂ where
  toFun B := A.kronecker B
  map_add' B₁ B₂ := HermitianMat.kronecker_add _ _ _
  map_smul' r B := by rw [HermitianMat.smul_kronecker, RingHom.id_apply]

omit [Fintype ι] [Fintype κ] in
/-- A sum of Kronecker products over a product type factorizes. -/
theorem sum_kronecker_sum {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (f : X₁ → HermitianMat ι ℂ) (g : X₂ → HermitianMat κ ℂ) :
    (∑ p : X₁ × X₂, (f p.1).kronecker (g p.2)) = (∑ x₁, f x₁).kronecker (∑ x₂, g x₂) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x₁ : X₁, (∑ x₂, (f x₁).kronecker (g x₂)) = (f x₁).kronecker (∑ x₂, g x₂) := by
    intro x₁
    change (∑ x₂, (kroneckerRight (f x₁)) (g x₂)) = (kroneckerRight (f x₁)) (∑ x₂, g x₂)
    rw [map_sum]
  have h2 : (∑ x₁, (f x₁).kronecker (∑ x₂, g x₂)) = (∑ x₁, f x₁).kronecker (∑ x₂, g x₂) := by
    change (∑ x₁, (kroneckerLeft (∑ x₂, g x₂)) (f x₁)) =
      (kroneckerLeft (∑ x₂, g x₂)) (∑ x₁, f x₁)
    rw [map_sum]
  simp_rw [h1]
  exact h2

/-- A real linear functional vanishing on a spanning family vanishes everywhere. -/
theorem linearMap_eq_zero_of_span {V : Type*} [AddCommGroup V] [Module ℝ V] {X : Type} [Fintype X]
    (e : X → V) (hspan : Submodule.span ℝ (Set.range e) = ⊤) (f : V →ₗ[ℝ] ℝ)
    (hf : ∀ x, f (e x) = 0) : ∀ v, f v = 0 := by
  have hf' : ∀ v ∈ Submodule.span ℝ (Set.range e), f v = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => f v = 0) ?_ ?_ ?_ ?_ hv
    · intro v hv'
      obtain ⟨x, rfl⟩ := hv'
      exact hf x
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_eq_mul, mul_zero]
  intro v
  have hv : v ∈ (⊤ : Submodule ℝ V) := Submodule.mem_top
  rw [← hspan] at hv
  exact hf' v hv

/-- In a finite-dimensional real inner product space, a family with no nonzero vector
orthogonal to all of it spans. -/
theorem span_eq_top_of_orthogonal_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {X : Type} [Fintype X] (e : X → V)
    (hic : ∀ y : V, (∀ x, ⟪e x,y⟫_ℝ = 0) → y = 0) :
    Submodule.span ℝ (Set.range e) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  have hy' : ∀ x ∈ Submodule.span ℝ (Set.range e), (⟪(x : V), y⟫_ℝ : ℝ) = 0 := hy
  exact hic y (fun x => hy' (e x) (Submodule.subset_span (Set.mem_range_self x)))

/-- Hermitian part of a square matrix. -/
noncomputable def hermitianPart (M : Matrix ι ι ℂ) : HermitianMat ι ℂ :=
  ⟨(1 / 2 : ℂ) • (M + Mᴴ), by
    show ((1 / 2 : ℂ) • (M + Mᴴ))ᴴ = (1 / 2 : ℂ) • (M + Mᴴ)
    norm_num [Matrix.conjTranspose_smul, add_comm]⟩

/-- Skew-Hermitian part of a square matrix, rotated by `i`. -/
noncomputable def skewHermitianPart (M : Matrix ι ι ℂ) : HermitianMat ι ℂ :=
  ⟨(Complex.I / 2 : ℂ) • (Mᴴ - M), by
    show ((Complex.I / 2 : ℂ) • (Mᴴ - M))ᴴ = (Complex.I / 2 : ℂ) • (Mᴴ - M)
    norm_num [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, neg_smul, smul_sub, neg_sub]
    module⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Every square matrix is its Hermitian part plus `i` times a Hermitian matrix. -/
theorem matrix_eq_hermitian_part (M : Matrix ι ι ℂ) :
    M = (hermitianPart M).mat + Complex.I • (skewHermitianPart M).mat := by
  show M = (1 / 2 : ℂ) • (M + Mᴴ) + Complex.I • ((Complex.I / 2 : ℂ) • (Mᴴ - M))
  rw [smul_smul]
  have hI : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
    ring_nf
    norm_num
  rw [hI]
  module

/-- Hermitian Kronecker products span: a Hermitian operator orthogonal to all of them
vanishes. -/
theorem eq_zero_of_orthogonal_kronecker {W : HermitianMat (ι × κ) ℂ}
    (hW : ∀ A : HermitianMat ι ℂ, ∀ B : HermitianMat κ ℂ, ⟪A.kronecker B, W⟫_ℝ = 0) : W = 0 := by
  have h0 : ∀ A : HermitianMat ι ℂ, ∀ B : HermitianMat κ ℂ,
      Matrix.trace ((A.mat ⊗ₖ B.mat) * W.mat) = 0 := by
    intro A B
    have h := HermitianMat.inner_eq_trace_rc (A.kronecker B) W
    rw [HermitianMat.kronecker_mat, hW A B] at h
    exact h.symm
  have hcomplex : ∀ M : Matrix ι ι ℂ, ∀ N : Matrix κ κ ℂ,
      Matrix.trace ((M ⊗ₖ N) * W.mat) = 0 := by
    intro M N
    rw [matrix_eq_hermitian_part M, matrix_eq_hermitian_part N]
    simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
      Matrix.kronecker_smul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Matrix.smul_mul, h0, mul_zero, add_zero]
  have hX : ∀ X : Matrix (ι × κ) (ι × κ) ℂ, Matrix.trace (X * W.mat) = 0 := by
    intro X
    rw [Matrix.matrix_eq_sum_single X]
    simp only [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rcases i with ⟨a, c⟩
    rcases j with ⟨b, d⟩
    have hsingle : Matrix.single (a, c) (b, d) (X (a, c) (b, d)) =
        (Matrix.single a b (X (a, c) (b, d))) ⊗ₖ (Matrix.single c d (1 : ℂ)) := by
      rw [Matrix.single_kronecker_single]
      simp
    rw [hsingle]
    exact hcomplex _ _
  have hW2 : ⟪W, W⟫_ℝ = 0 := by
    rw [HermitianMat.inner_eq_re_trace, hX W.mat]
    rfl
  exact inner_self_eq_zero.mp hW2

/-- Pairing on the left with a fixed Hermitian operator, as a real linear functional. -/
noncomputable def innerLeft (W : HermitianMat (ι × κ) ℂ) :
    HermitianMat (ι × κ) ℂ →ₗ[ℝ] ℝ where
  toFun X := ⟪X, W⟫_ℝ
  map_add' X Y := by rw [inner_add_left]
  map_smul' r X := by rw [real_inner_smul_left, RingHom.id_apply, smul_eq_mul]

/-- Completeness of a product frame follows from completeness of both factor frames. -/
theorem product_complete {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (e₁ : X₁ → HermitianMat ι ℂ) (e₂ : X₂ → HermitianMat κ ℂ)
    (hic₁ : ∀ y : HermitianMat ι ℂ, (∀ x, ⟪e₁ x,y⟫_ℝ = 0) → y = 0)
    (hic₂ : ∀ y : HermitianMat κ ℂ, (∀ x, ⟪e₂ x,y⟫_ℝ = 0) → y = 0) :
    ∀ W : HermitianMat (ι × κ) ℂ,
      (∀ x₁ : X₁, ∀ x₂ : X₂, ⟪(e₁ x₁).kronecker (e₂ x₂), W⟫_ℝ = 0) → W = 0 := by
  intro W hW
  refine eq_zero_of_orthogonal_kronecker (fun A B => ?_)
  have h1 : ∀ x₂ : X₂, ∀ A : HermitianMat ι ℂ, ⟪A.kronecker (e₂ x₂), W⟫_ℝ = 0 := by
    intro x₂ A
    have hf : ∀ x₁ : X₁, ((innerLeft W).comp (kroneckerLeft (e₂ x₂))) (e₁ x₁) = 0 :=
      fun x₁ => hW x₁ x₂
    exact linearMap_eq_zero_of_span e₁ (span_eq_top_of_orthogonal_eq_zero e₁ hic₁) _ hf A
  exact linearMap_eq_zero_of_span e₂ (span_eq_top_of_orthogonal_eq_zero e₂ hic₂)
    ((innerLeft W).comp (kroneckerRight A)) (fun x₂ => h1 x₂ A) B

/-- Pair-indexed form of `product_complete`, as required by the completeness hypothesis of
the pair-indexed product frame. -/
theorem product_complete' {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (e₁ : X₁ → HermitianMat ι ℂ) (e₂ : X₂ → HermitianMat κ ℂ)
    (hic₁ : ∀ y : HermitianMat ι ℂ, (∀ x, ⟪e₁ x,y⟫_ℝ = 0) → y = 0)
    (hic₂ : ∀ y : HermitianMat κ ℂ, (∀ x, ⟪e₂ x,y⟫_ℝ = 0) → y = 0) :
    ∀ y : HermitianMat (ι × κ) ℂ,
      (∀ x : X₁ × X₂, ⟪(e₁ x.1).kronecker (e₂ x.2), y⟫_ℝ = 0) → y = 0 :=
  fun y hy => product_complete e₁ e₂ hic₁ hic₂ y (fun x₁ x₂ => hy (x₁, x₂))

/-- The weighted frame map of a product frame is the Kronecker product of the factor frame
maps. -/
theorem frame_kronecker {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (e₁ : X₁ → HermitianMat ι ℂ) (e₂ : X₂ → HermitianMat κ ℂ)
    (A : HermitianMat ι ℂ) (B : HermitianMat κ ℂ) :
    frame (fun q : X₁ × X₂ => p₁ q.1 * p₂ q.2) (fun q => (e₁ q.1).kronecker (e₂ q.2))
        (A.kronecker B) = (frame p₁ e₁ A).kronecker (frame p₂ e₂ B) := by
  have hscalar : ∀ a b c d : ℝ, a * b / (c * d) = (a / c) * (b / d) := by
    intro a b c d
    field_simp
  have hterm : ∀ x₁ : X₁, ∀ x₂ : X₂,
      (⟪(e₁ x₁).kronecker (e₂ x₂), A.kronecker B⟫_ℝ / (p₁ x₁ * p₂ x₂)) •
          (e₁ x₁).kronecker (e₂ x₂) =
        ((⟪e₁ x₁,A⟫_ℝ / p₁ x₁) • e₁ x₁).kronecker ((⟪e₂ x₂,B⟫_ℝ / p₂ x₂) • e₂ x₂) := by
    intro x₁ x₂
    rw [HermitianMat.kronecker_inner, HermitianMat.kronecker_smul,
      HermitianMat.smul_kronecker, smul_smul, hscalar]
  show (∑ q : X₁ × X₂, (⟪(e₁ q.1).kronecker (e₂ q.2), A.kronecker B⟫_ℝ / (p₁ q.1 * p₂ q.2)) •
      (e₁ q.1).kronecker (e₂ q.2)) = _
  exact (Finset.sum_congr rfl fun q _ => hterm q.1 q.2).trans (sum_kronecker_sum _ _)

/-- The inverse weighted dual of a product frame is the Kronecker product of the factor
inverse weighted duals. -/
theorem inverseWeightedDual_kronecker {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x)
    (e₁ : X₁ → HermitianMat ι ℂ) (e₂ : X₂ → HermitianMat κ ℂ)
    (hic₁ : ∀ y : HermitianMat ι ℂ, (∀ x, ⟪e₁ x,y⟫_ℝ = 0) → y = 0)
    (hic₂ : ∀ y : HermitianMat κ ℂ, (∀ x, ⟪e₂ x,y⟫_ℝ = 0) → y = 0) (x₁ : X₁) (x₂ : X₂) :
    inverseWeightedDual (fun q : X₁ × X₂ => p₁ q.1 * p₂ q.2) (fun q => (e₁ q.1).kronecker (e₂ q.2))
        (fun q => mul_pos (hp₁ q.1) (hp₂ q.2)) (product_complete' e₁ e₂ hic₁ hic₂) (x₁, x₂) =
      (inverseWeightedDual p₁ e₁ hp₁ hic₁ x₁).kronecker (inverseWeightedDual p₂ e₂ hp₂ hic₂ x₂) := by
  have hpre : frame (fun q : X₁ × X₂ => p₁ q.1 * p₂ q.2) (fun q => (e₁ q.1).kronecker (e₂ q.2))
      (((frameInverse p₁ e₁ hp₁ hic₁).symm (e₁ x₁)).kronecker
        ((frameInverse p₂ e₂ hp₂ hic₂).symm (e₂ x₂))) = (e₁ x₁).kronecker (e₂ x₂) := by
    rw [frame_kronecker, frame_frameInverse_symm, frame_frameInverse_symm]
  have hsymm : (frameInverse (fun q : X₁ × X₂ => p₁ q.1 * p₂ q.2)
        (fun q => (e₁ q.1).kronecker (e₂ q.2)) (fun q => mul_pos (hp₁ q.1) (hp₂ q.2))
        (product_complete' e₁ e₂ hic₁ hic₂)).symm ((e₁ x₁).kronecker (e₂ x₂)) =
      ((frameInverse p₁ e₁ hp₁ hic₁).symm (e₁ x₁)).kronecker
        ((frameInverse p₂ e₂ hp₂ hic₂).symm (e₂ x₂)) := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    exact hpre.symm
  show ((p₁ x₁ * p₂ x₂)⁻¹ • (frameInverse (fun q : X₁ × X₂ => p₁ q.1 * p₂ q.2)
        (fun q => (e₁ q.1).kronecker (e₂ q.2)) (fun q => mul_pos (hp₁ q.1) (hp₂ q.2))
        (product_complete' e₁ e₂ hic₁ hic₂)).symm ((e₁ x₁).kronecker (e₂ x₂))) =
    ((p₁ x₁)⁻¹ • (frameInverse p₁ e₁ hp₁ hic₁).symm (e₁ x₁)).kronecker
      ((p₂ x₂)⁻¹ • (frameInverse p₂ e₂ hp₂ hic₂).symm (e₂ x₂))
  have hinv : ((p₁ x₁ * p₂ x₂ : ℝ))⁻¹ = (p₁ x₁)⁻¹ * (p₂ x₂)⁻¹ := by simp [mul_comm]
  rw [hsymm, hinv, mul_smul, ← HermitianMat.smul_kronecker, ← HermitianMat.kronecker_smul]

/-- Two groups: the Kronecker product of the local optimal duals reconstructs every
observable and minimizes the product-law variance for every observable, which is the k-LO
optimality for the product state of §III. -/
theorem product_optimal {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x)
    (e₁ : X₁ → HermitianMat ι ℂ) (e₂ : X₂ → HermitianMat κ ℂ)
    (hic₁ : ∀ y : HermitianMat ι ℂ, (∀ x, ⟪e₁ x,y⟫_ℝ = 0) → y = 0)
    (hic₂ : ∀ y : HermitianMat κ ℂ, (∀ x, ⟪e₂ x,y⟫_ℝ = 0) → y = 0) :
    ∀ W : HermitianMat (ι × κ) ℂ,
      (∑ q : X₁ × X₂, ⟪(inverseWeightedDual p₁ e₁ hp₁ hic₁ q.1).kronecker
          (inverseWeightedDual p₂ e₂ hp₂ hic₂ q.2), W⟫_ℝ •
        (e₁ q.1).kronecker (e₂ q.2)) = W ∧
      ∀ w : X₁ × X₂ → ℝ, (∑ q : X₁ × X₂, w q • (e₁ q.1).kronecker (e₂ q.2)) = W →
        (∑ q : X₁ × X₂, (p₁ q.1 * p₂ q.2) * ⟪(inverseWeightedDual p₁ e₁ hp₁ hic₁ q.1).kronecker
            (inverseWeightedDual p₂ e₂ hp₂ hic₂ q.2), W⟫_ℝ^2) ≤
          ∑ q : X₁ × X₂, (p₁ q.1 * p₂ q.2) * (w q)^2 := by
  intro W
  have h := inverseWeightedDual_optimal (fun q : X₁ × X₂ => p₁ q.1 * p₂ q.2)
    (fun q => (e₁ q.1).kronecker (e₂ q.2)) (fun q => mul_pos (hp₁ q.1) (hp₂ q.2))
    (product_complete' e₁ e₂ hic₁ hic₂) W
  simp_rw [inverseWeightedDual_kronecker p₁ p₂ hp₁ hp₂ e₁ e₂ hic₁ hic₂] at h
  exact ⟨h.1, fun w hw => h.2 w hw⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- For product observables the coefficient of the product dual factorizes. -/
theorem product_coefficient {X₁ : Type} {X₂ : Type} (D₁ : X₁ → HermitianMat ι ℂ)
    (D₂ : X₂ → HermitianMat κ ℂ) (A : HermitianMat ι ℂ) (B : HermitianMat κ ℂ) (x₁ : X₁)
    (x₂ : X₂) :
    ⟪(D₁ x₁).kronecker (D₂ x₂), A.kronecker B⟫_ℝ = ⟪D₁ x₁,A⟫_ℝ * ⟪D₂ x₂,B⟫_ℝ :=
  HermitianMat.kronecker_inner _ _ _ _

omit [DecidableEq ι] [DecidableEq κ] in
/-- The weighted squared norm of a product dual factorizes. -/
theorem product_norm_sq {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (D₁ : X₁ → HermitianMat ι ℂ) (D₂ : X₂ → HermitianMat κ ℂ) :
    (∑ q : X₁ × X₂, (p₁ q.1 * p₂ q.2) * ⟪(D₁ q.1).kronecker (D₂ q.2), (D₁ q.1).kronecker (D₂ q.2)⟫_ℝ) =
      (∑ x₁, p₁ x₁ * ⟪D₁ x₁, D₁ x₁⟫_ℝ) * (∑ x₂, p₂ x₂ * ⟪D₂ x₂, D₂ x₂⟫_ℝ) := by
  simp only [Fintype.sum_prod_type, HermitianMat.kronecker_inner]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Eq. (A8) for two groups: the Kronecker product of the local inverse weighted duals
minimizes the product weighted squared norm among all products of local duals. -/
theorem product_norm_sq_min {X₁ : Type} [Fintype X₁] {X₂ : Type} [Fintype X₂]
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x)
    (e₁ : X₁ → HermitianMat ι ℂ) (e₂ : X₂ → HermitianMat κ ℂ)
    (hic₁ : ∀ y : HermitianMat ι ℂ, (∀ x, ⟪e₁ x,y⟫_ℝ = 0) → y = 0)
    (hic₂ : ∀ y : HermitianMat κ ℂ, (∀ x, ⟪e₂ x,y⟫_ℝ = 0) → y = 0)
    (D₁ : X₁ → HermitianMat ι ℂ) (D₂ : X₂ → HermitianMat κ ℂ)
    (hD₁ : ∀ A : HermitianMat ι ℂ, (∑ x, ⟪D₁ x,A⟫_ℝ • e₁ x) = A)
    (hD₂ : ∀ A : HermitianMat κ ℂ, (∑ x, ⟪D₂ x,A⟫_ℝ • e₂ x) = A) :
    (∑ q : X₁ × X₂, (p₁ q.1 * p₂ q.2) * ⟪(inverseWeightedDual p₁ e₁ hp₁ hic₁ q.1).kronecker
        (inverseWeightedDual p₂ e₂ hp₂ hic₂ q.2),
        (inverseWeightedDual p₁ e₁ hp₁ hic₁ q.1).kronecker (inverseWeightedDual p₂ e₂ hp₂ hic₂ q.2)⟫_ℝ) ≤
      ∑ q : X₁ × X₂, (p₁ q.1 * p₂ q.2) * ⟪(D₁ q.1).kronecker (D₂ q.2), (D₁ q.1).kronecker (D₂ q.2)⟫_ℝ := by
  rw [product_norm_sq, product_norm_sq]
  exact mul_le_mul (inverseWeightedDual_min_norm p₁ e₁ hp₁ hic₁ D₁ hD₁)
    (inverseWeightedDual_min_norm p₂ e₂ hp₂ hic₂ D₂ hD₂)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hp₂ _).le real_inner_self_nonneg)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hp₁ _).le real_inner_self_nonneg)

/-- Two factors that both minimize their local norms minimize the product; conversely, a
product attaining that value has both factors locally minimal when all four quantities are
positive. -/
theorem mul_eq_of_le_of_le {S₁ S₂ T₁ T₂ : ℝ} (h1 : T₁ ≤ S₁) (h2 : T₂ ≤ S₂) (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) (h : S₁ * S₂ ≤ T₁ * T₂) : S₁ = T₁ ∧ S₂ = T₂ := by
  have hS₁ : 0 < S₁ := lt_of_lt_of_le hT₁ h1
  have hA : T₁ * T₂ ≤ S₁ * T₂ := mul_le_mul_of_nonneg_right h1 hT₂.le
  have hB : S₁ * T₂ ≤ S₁ * S₂ := mul_le_mul_of_nonneg_left h2 hS₁.le
  have heq : S₁ * S₂ = T₁ * T₂ := le_antisymm h (le_trans hA hB)
  have e1 : S₁ * T₂ = T₁ * T₂ := by linarith
  have e2 : S₁ * S₂ = S₁ * T₂ := by linarith
  constructor
  · have hz : (S₁ - T₁) * T₂ = 0 := by rw [sub_mul, e1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hT₂.ne')
  · have hz : S₁ * (S₂ - T₂) = 0 := by rw [mul_sub, e2, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hS₁.ne')

omit [DecidableEq ι] [DecidableEq κ] in
/-- The Born weight of a product effect on a product state factorizes. -/
theorem trace_kronecker_mul_kronecker (E₁ : Matrix ι ι ℂ) (E₂ : Matrix κ κ ℂ)
    (ρ₁ : Matrix ι ι ℂ) (ρ₂ : Matrix κ κ ℂ) :
    Matrix.trace ((E₁ ⊗ₖ E₂) * (ρ₁ ⊗ₖ ρ₂)) =
      Matrix.trace (E₁ * ρ₁) * Matrix.trace (E₂ * ρ₂) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The product-state MSE of Eq. (A8) in terms of the local norms `S_g` and the local
purities `c_g`: `E₁E₂ + E₁c₂ + E₂c₁ = S₁S₂ - c₁c₂` where `E_g = S_g - c_g`. -/
theorem product_mse_eq (S₁ S₂ c₁ c₂ : ℝ) :
    (S₁ - c₁) * (S₂ - c₂) + (S₁ - c₁) * c₂ + (S₂ - c₂) * c₁ = S₁ * S₂ - c₁ * c₂ := by
  ring

end Qatlib.Papers.LocalDualKor26.MainResults.ProductFrame
