/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.CvShadowPrec22.TensorMoments
public import QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
public import QatlibClassicalShadows.Papers.CvShadowPrec22.PNRAndParityShadows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multimode CV shadows, `k`-local reduced-state bounds, observable estimation, and Erratum `e001`

This module formalizes Section IV (Eqs. (26)–(34)) of Gandhari, Albert, Gerrits, Taylor, and
Gullans, *Precision Bounds on Continuous-Variable State Tomography using Classical Shadows*
(`arXiv:2211.05149v2`), directly reusing and extending the locked upstream Qatlib module
`Qatlib.Papers.CvShadowPrec22.TensorMoments`.

* Proves operator-norm submultiplicativity `‖productMatrix A‖ ≤ ∏ mode, ‖A mode‖` for arbitrary
  finite tensor families of complex matrices, plus reindexing isometry to `Operator (N^M)`.
* Bridges `TensorMoments.tensor_moment_law` to a concrete multimode Born `FinDist`, proving
  unbiasedness (Eqs. (28a)–(28d)), the multimode second-moment bound `ν_M² ≤ ν₁^{2M} ∑ |c_α|`
  (Eqs. (30a)–(30f)), separable/convex simplification `∑ |c_α| = 1`, and Theorem IV.1 (Eq. (29)).
* Proves Corollary IV.1.1 (Eq. (31)) both for any fixed `k`-mode reduced state and simultaneously
  across all `binom M k` `k`-local subsystems via union bound (`O(k log M)` scaling in `M`).
* Proves the matrix Hölder inequality (Eq. (33)) and the repaired Corollary IV.1.2 with the
  required quadratic factor `‖O_i‖₁²` and separable-expansion weight `∑ |c_α|`.
* Registers Erratum `e001`: gives both an algebraic discrepancy proof against the p. 8 exponential
  bound and an explicit finite-sample Paley–Zygmund counterexample (`N = 2, M = 1, k = 1, ρ = I/2,
  O = λ Z, ε = 1/2, δ = 1/8`) refuting the printed linear `‖O_i‖₁` sample budget of Eq. (34).
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace QatlibClassicalShadows.Papers.CvShadowPrec22.MultimodeAndLocalBounds

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.CvShadowPrec22.TensorMoments
open QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
open QatlibClassicalShadows.Papers.CvShadowPrec22.PNRAndParityShadows
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

noncomputable section

/-! ### Part 1: Operator-norm submultiplicativity of `productMatrix` and reindexing isometry -/

/-- Any Hermitian matrix on a finite index type satisfies `H ≤ ‖H‖ • 1` in Loewner order. -/
theorem hermitian_le_opNorm_smul_one_gen {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    A ≤ ‖A‖ • (1 : Matrix α α ℂ) := by
  by_cases hne : Nonempty α
  · let H : HermitianMat α ℂ := ⟨A, hA⟩
    have hH : H.mat = A := rfl
    have hcf : H ≤ ‖A‖ • (1 : HermitianMat α ℂ) := by
      have hf : H.cfc id ≤ H.cfc (fun _ : ℝ => ‖A‖) := by
        rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
        intro i
        have hEig : |H.H.eigenvalues i| ≤ ‖A‖ := by
          simpa only [Real.norm_eq_abs] using!
            spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i)
        exact sub_nonneg.mpr ((le_abs_self _).trans hEig)
      have hid : H.cfc id = H := HermitianMat.cfc_id' H
      have hconst : H.cfc (fun _ : ℝ => ‖A‖) = ‖A‖ • (1 : HermitianMat α ℂ) := by
        simp [HermitianMat.cfc_const]
      rwa [hid, hconst] at hf
    apply Matrix.le_iff.mpr
    have hh := HermitianMat.le_iff.mp hcf
    simpa only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, hH] using hh
  · have : IsEmpty α := not_nonempty_iff.mp hne
    have hzero : ‖A‖ • (1 : Matrix α α ℂ) - A = 0 := Subsingleton.elim _ _
    rw [Matrix.le_iff, hzero]
    exact Matrix.PosSemidef.zero

/-- A positive semidefinite matrix bounded in Loewner order by `r • 1` (`0 ≤ r`) has operator
norm at most `r`. -/
theorem opNorm_le_of_posSemidef_le_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    (hle : A ≤ r • (1 : Matrix α α ℂ)) :
    ‖A‖ ≤ r := by
  by_cases hne : Nonempty α
  · have hn : ‖A‖ = ‖fun i => (hA.1.eigenvalues i : ℂ)‖ := by
      conv_lhs => rw [hA.1.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
      rfl
    rw [hn]
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)]
    let H : HermitianMat α ℂ := ⟨A, hA.1⟩
    have hH : H.mat = A := rfl
    have hcf_nonneg : 0 ≤ H.cfc (fun y : ℝ => r - y) := by
      have heq : H.cfc (fun y : ℝ => r - y) = r • (1 : HermitianMat α ℂ) - H := by
        rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_id']
      rw [heq, HermitianMat.zero_le_iff]
      have hpsd : (r • (1 : Matrix α α ℂ) - A).PosSemidef := Matrix.le_iff.mp hle
      simpa only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, hH] using hpsd
    rw [HermitianMat.cfc_nonneg_iff] at hcf_nonneg
    have heig : 0 ≤ r - hA.1.eigenvalues i := hcf_nonneg i
    linarith
  · have : IsEmpty α := not_nonempty_iff.mp hne
    have hA0 : A = 0 := Subsingleton.elim _ _
    rw [hA0, norm_zero]
    exact hr

/-- For any square complex matrix `A`, `Aᴴ * A ≤ ‖A‖² • 1`. -/
theorem conjTranspose_mul_self_le_sq_norm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    Aᴴ * A ≤ (‖A‖ ^ 2) • (1 : Matrix α α ℂ) := by
  have hH : (Aᴴ * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hnorm : ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by
    have h := CStarRing.norm_star_mul_self (x := A)
    simpa [Matrix.star_eq_conjTranspose, pow_two] using h
  simpa only [hnorm] using hermitian_le_opNorm_smul_one_gen (Aᴴ * A) hH

/-- Updating a single coordinate in `productMatrix` by a difference equals the difference of the
two corresponding `productMatrix` evaluations. -/
theorem productMatrix_update_sub {M : Type*} [Fintype M] [DecidableEq M]
    {I : M → Type*} (F : ∀ m, Matrix (I m) (I m) ℂ) (a : M)
    (X Y : Matrix (I a) (I a) ℂ) :
    productMatrix (Function.update F a (X - Y)) =
      productMatrix (Function.update F a X) - productMatrix (Function.update F a Y) := by
  ext x y
  simp only [productMatrix, Matrix.sub_apply]
  have hsplit : ∀ Z : Matrix (I a) (I a) ℂ,
      (∏ m : M, Function.update F a Z m (x m) (y m)) =
        Z (x a) (y a) * ∏ m ∈ Finset.univ.erase a, F m (x m) (y m) := by
    intro Z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro m hm
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [hsplit (X - Y), hsplit X, hsplit Y, Matrix.sub_apply, sub_mul]

/-- Loewner monotonicity of `productMatrix` for positive semidefinite component matrices bounded
by scalar multiples of the identity. -/
theorem productMatrix_posSemidef_le {M : Type*} [Fintype M] [DecidableEq M]
    {I : M → Type*} [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    (B : ∀ m, Matrix (I m) (I m) ℂ) (c : M → ℝ)
    (hB : ∀ m, (B m).PosSemidef) (hc : ∀ m, 0 ≤ c m)
    (hle : ∀ m, B m ≤ (c m) • (1 : Matrix (I m) (I m) ℂ)) :
    productMatrix B ≤ (∏ m, c m) • (1 : Matrix (∀ m, I m) (∀ m, I m) ℂ) := by
  let P : Finset M → Matrix (∀ m, I m) (∀ m, I m) ℂ := fun s =>
    productMatrix (fun m => if m ∈ s then B m else (c m) • (1 : Matrix (I m) (I m) ℂ))
  have hstep : ∀ s : Finset M, P s ≤ P ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert a s ha ih =>
      refine le_trans ?_ ih
      let F : ∀ m, Matrix (I m) (I m) ℂ := fun m =>
        if m ∈ s then B m else (c m) • (1 : Matrix (I m) (I m) ℂ)
      have hPs : P s = productMatrix (Function.update F a ((c a) • (1 : Matrix (I a) (I a) ℂ))) := by
        dsimp only [P, F]
        congr 1
        funext m
        by_cases hma : m = a
        · subst hma; simp [ha]
        · simp [Function.update_of_ne hma]
      have hPins : P (insert a s) = productMatrix (Function.update F a (B a)) := by
        dsimp only [P, F]
        congr 1
        funext m
        by_cases hma : m = a
        · subst hma; simp
        · simp [hma]
      rw [Matrix.le_iff, hPs, hPins, ← productMatrix_update_sub]
      apply productMatrix_psd
      intro m
      by_cases hma : m = a
      · subst hma
        simp only [Function.update_self]
        exact Matrix.le_iff.mp (hle m)
      · rw [Function.update_of_ne hma]
        dsimp only [F]
        split_ifs
        · exact hB m
        · exact Matrix.PosSemidef.one.smul (hc m)
  have huniv : P Finset.univ = productMatrix B := by
    dsimp only [P]
    congr 1
    funext m
    simp
  have hempty : P ∅ = (∏ m, c m) • (1 : Matrix (∀ m, I m) (∀ m, I m) ℂ) := by
    have hsmul :
        P ∅ = productMatrix (fun m => ((c m : ℂ)) • (1 : Matrix (I m) (I m) ℂ)) := by
      dsimp only [P]
      ext x y
      simp [productMatrix, Complex.real_smul]
    rw [hsmul, product_matrix_smul, productMatrix_one]
    ext x y
    simp [Complex.real_smul, Complex.ofReal_prod]
  rw [← huniv, ← hempty]
  exact hstep Finset.univ

/-- Operator-norm submultiplicativity of `productMatrix`:
`‖productMatrix A‖_∞ ≤ ∏ mode, ‖A mode‖_∞` for any finite family of square complex matrices
(underpinning Eq. (30d)). -/
theorem productMatrix_opNorm_le {M : Type*} [Fintype M] [DecidableEq M]
    {I : M → Type*} [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    (A : ∀ m, Matrix (I m) (I m) ℂ) :
    ‖productMatrix A‖ ≤ ∏ m, ‖A m‖ := by
  have hle :
      (productMatrix A)ᴴ * productMatrix A ≤
        ((∏ m, ‖A m‖) ^ 2) • (1 : Matrix (∀ m, I m) (∀ m, I m) ℂ) := by
    rw [productMatrix_adjoint, productMatrix_mul, ← Finset.prod_pow]
    exact productMatrix_posSemidef_le
      (fun m => (A m)ᴴ * A m)
      (fun m => ‖A m‖ ^ 2)
      (fun m => Matrix.posSemidef_conjTranspose_mul_self (A m))
      (fun m => sq_nonneg _)
      (fun m => conjTranspose_mul_self_le_sq_norm (A m))
  have hnorm_sq : ‖productMatrix A‖ ^ 2 ≤ (∏ m, ‖A m‖) ^ 2 := by
    have h := opNorm_le_of_posSemidef_le_smul_one _
      (Matrix.posSemidef_conjTranspose_mul_self (productMatrix A))
      (sq_nonneg _) hle
    have hcs : ‖(productMatrix A)ᴴ * productMatrix A‖ = ‖productMatrix A‖ ^ 2 := by
      simpa [Matrix.star_eq_conjTranspose, pow_two] using
        CStarRing.norm_star_mul_self (x := productMatrix A)
    rwa [hcs] at h
  have hprod_nonneg : 0 ≤ ∏ m, ‖A m‖ := Finset.prod_nonneg fun m _ => norm_nonneg _
  nlinarith [norm_nonneg (productMatrix A)]

/-- Reindexing a square matrix along an equivalence `e : α ≃ β` preserves Loewner order. -/
theorem reindex_le_iff {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A ≤ Matrix.reindex e e B ↔ A ≤ B := by
  constructor
  · intro h
    rw [Matrix.le_iff] at h ⊢
    have hsub : Matrix.reindex e.symm e.symm (Matrix.reindex e e B - Matrix.reindex e e A) = B - A := by
      ext i j; simp
    rw [← hsub]
    exact h.submatrix e
  · intro h
    rw [Matrix.le_iff] at h ⊢
    have hsub : Matrix.reindex e e B - Matrix.reindex e e A = Matrix.reindex e e (B - A) := by
      ext i j; simp
    rw [hsub]
    exact h.submatrix e.symm

private theorem reindex_opNorm_le {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (f : γ ≃ δ) (X : Matrix γ γ ℂ) :
    ‖Matrix.reindex f f X‖ ≤ ‖X‖ := by
  have h1 := conjTranspose_mul_self_le_sq_norm X
  have h2 : Matrix.reindex f f (Xᴴ * X) ≤ Matrix.reindex f f ((‖X‖ ^ 2) • (1 : Matrix γ γ ℂ)) :=
    (reindex_le_iff f _ _).mpr h1
  have hmul : Matrix.reindex f f (Xᴴ * X) = (Matrix.reindex f f X)ᴴ * Matrix.reindex f f X := by
    rw [Matrix.conjTranspose_reindex]
    exact (Matrix.reindexAlgEquiv ℂ ℂ f).map_mul Xᴴ X
  have hone : Matrix.reindex f f ((‖X‖ ^ 2) • (1 : Matrix γ γ ℂ)) =
      (‖X‖ ^ 2) • (1 : Matrix δ δ ℂ) := by
    ext i j
    simp [Matrix.one_apply, f.symm.injective.eq_iff]
  rw [hmul, hone] at h2
  have hsq := opNorm_le_of_posSemidef_le_smul_one _
    (Matrix.posSemidef_conjTranspose_mul_self (Matrix.reindex f f X))
    (sq_nonneg _) h2
  have hcs : ‖(Matrix.reindex f f X)ᴴ * Matrix.reindex f f X‖ = ‖Matrix.reindex f f X‖ ^ 2 := by
    simpa [Matrix.star_eq_conjTranspose, pow_two] using
      CStarRing.norm_star_mul_self (x := Matrix.reindex f f X)
  rw [hcs] at hsq
  nlinarith [norm_nonneg (Matrix.reindex f f X), norm_nonneg X]

/-- Reindexing a square complex matrix along a bijection `e : α ≃ β` is an `L2Operator` isometry. -/
theorem reindex_opNorm_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  apply le_antisymm (reindex_opNorm_le e A)
  have hback : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
    ext i j; simp
  simpa [hback] using reindex_opNorm_le e.symm (Matrix.reindex e e A)

/-- The trace of a product of two positive semidefinite complex matrices is nonnegative real. -/
theorem posSemidef_trace_mul_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  let H : HermitianMat α ℂ := ⟨A, hA.1⟩
  let S : Matrix α α ℂ := (H ^ (1 / 2 : ℝ)).mat
  have hS : Sᴴ * S = A := by
    have hH : 0 ≤ H := HermitianMat.zero_le_iff.mpr hA
    dsimp only [S]
    rw [HermitianMat.conjTranspose_mat, HermitianMat.pow_half_mul hH]
    rfl
  rw [← hS, Matrix.mul_assoc, Matrix.trace_mul_comm Sᴴ (S * B)]
  exact (hB.mul_mul_conjTranspose_same S).trace_nonneg

/-! ### Part 2: Multimode Born distribution, unbiasedness (Eq. (28)), and variance (Eq. (30)) -/

/-- Joint Born probability distribution over local measurement outcomes `o : ∀ m, Ω m`
constructed from local POVMs `E` via `TensorMoments.product_effects_form_povm`. -/
def multimodeBornDist {M : Type} [Fintype M] [DecidableEq M]
    {I Ω : M → Type} [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [∀ m, Fintype (Ω m)]
    (ρ : Matrix (∀ m, I m) (∀ m, I m) ℂ) (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    (E : ∀ m, Ω m → Matrix (I m) (I m) ℂ)
    (hE_psd : ∀ m o, (E m o).PosSemidef)
    (hE_comp : ∀ m, (∑ o, E m o) = 1) : FinDist (∀ m, Ω m) where
  prob o := (Matrix.trace (ρ * productMatrix (fun m => E m (o m)))).re
  nonneg o := by
    have hjoint := (product_effects_form_povm E hE_psd hE_comp).1 o
    have htr := posSemidef_trace_mul_nonneg hρ_psd hjoint
    exact (Complex.nonneg_iff.mp htr).1
  sum_one := by
    have hcomp := (product_effects_form_povm E hE_psd hE_comp).2
    calc
      ∑ o : ∀ m, Ω m, (Matrix.trace (ρ * productMatrix (fun m => E m (o m)))).re
          = (Matrix.trace (ρ * ∑ o : ∀ m, Ω m, productMatrix (fun m => E m (o m)))).re := by
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      _ = (Matrix.trace (ρ * 1)).re := by rw [hcomp]
      _ = 1 := by rw [Matrix.mul_one, hρ_tr, Complex.one_re]

/-- For a PSD density matrix `ρ` and PSD effects `E_o`, the Born probability
`Tr(ρ E_o)` is real, so real-scalar weighting matches complex `shadowMean`. -/
theorem born_real_smul_eq_shadowMean {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
    (ρ : Matrix α α ℂ) (hρ : ρ.PosSemidef)
    (E S : Ω → Matrix α α ℂ) (hE : ∀ o, (E o).PosSemidef) :
    (∑ o, (Matrix.trace (ρ * E o)).re • S o) = shadowMean ρ E S := by
  unfold shadowMean
  apply Finset.sum_congr rfl
  intro o _
  have him : (Matrix.trace (ρ * E o)).im = 0 :=
    (Complex.nonneg_iff.mp (posSemidef_trace_mul_nonneg hρ (hE o))).2.symm
  have hreal : ((Matrix.trace (ρ * E o)).re : ℂ) = Matrix.trace (ρ * E o) := by
    apply Complex.ext
    · simp
    · simp [him]
  ext i j
  simp [Complex.real_smul, hreal]

/-- Equations (28a)–(28d): unbiased multimode shadow reconstruction directly invoking
`Qatlib.Papers.CvShadowPrec22.TensorMoments.tensor_moment_law`. -/
theorem multimode_shadow_unbiased {M A : Type} [Fintype M] [DecidableEq M] [Fintype A]
    {I Ω : M → Type} [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [∀ m, Fintype (Ω m)]
    (c : A → ℂ) (ρ : A → ∀ m, Matrix (I m) (I m) ℂ)
    (E S : ∀ m, Ω m → Matrix (I m) (I m) ℂ)
    (hE_psd : ∀ m o, (E m o).PosSemidef)
    (hE_comp : ∀ m, (∑ o, E m o) = 1)
    (hlocal : ∀ a m, shadowMean (ρ a m) (E m) (S m) = ρ a m)
    (hρ_psd : (∑ a, c a • productMatrix (ρ a)).PosSemidef)
    (hρ_tr : Matrix.trace (∑ a, c a • productMatrix (ρ a)) = 1) :
    let ρ_tot := ∑ a, c a • productMatrix (ρ a)
    let p := multimodeBornDist ρ_tot hρ_psd hρ_tr E hE_psd hE_comp
    ∑ o : ∀ m, Ω m, p.prob o • productMatrix (fun m => S m (o m)) = ρ_tot := by
  intro ρ_tot p
  have hlaw := tensor_moment_law M A I Ω c ρ E S hE_psd hE_comp hlocal
  have hjoint_psd := hlaw.1
  have hrec := hlaw.2.2.1
  change (∑ o : ∀ m, Ω m,
      (Matrix.trace (ρ_tot * productMatrix (fun m => E m (o m)))).re •
        productMatrix (fun m => S m (o m))) = ρ_tot
  have hb := born_real_smul_eq_shadowMean ρ_tot hρ_psd
    (fun o : ∀ m, Ω m => productMatrix (fun m => E m (o m)))
    (fun o : ∀ m, Ω m => productMatrix (fun m => S m (o m))) hjoint_psd
  exact hb.trans hrec

/-- Equations (30a)–(30f): multimode second-moment operator-norm bound
`ν_M² = ‖𝔼[(⊗_m S_m)²]‖_∞ ≤ ν₁^(2 M) ∑_α |c_α|` via `TensorMoments.signed_product_second_moment`
and `productMatrix_opNorm_le`. -/
theorem multimode_second_moment_bound {M A : Type} [Fintype M] [DecidableEq M] [Fintype A]
    {I Ω : M → Type} [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [∀ m, Fintype (Ω m)]
    (c : A → ℂ) (ρ : A → ∀ m, Matrix (I m) (I m) ℂ)
    (E S : ∀ m, Ω m → Matrix (I m) (I m) ℂ)
    (hE_psd : ∀ m o, (E m o).PosSemidef)
    (hE_comp : ∀ m, (∑ o, E m o) = 1)
    (hρ_psd : (∑ a, c a • productMatrix (ρ a)).PosSemidef)
    (hρ_tr : Matrix.trace (∑ a, c a • productMatrix (ρ a)) = 1)
    {ν₁ : ℝ} (_hν₁ : 0 ≤ ν₁)
    (hlocal_var : ∀ a m, ‖shadowMean (ρ a m) (E m) (fun o => S m o * S m o)‖ ≤ ν₁ ^ 2) :
    let ρ_tot := ∑ a, c a • productMatrix (ρ a)
    let p := multimodeBornDist ρ_tot hρ_psd hρ_tr E hE_psd hE_comp
    ‖∑ o : ∀ m, Ω m, p.prob o • (productMatrix (fun m => S m (o m))) ^ 2‖ ≤
      ν₁ ^ (2 * Fintype.card M) * ∑ a, ‖c a‖ := by
  intro ρ_tot p
  have hjoint_psd := (product_effects_form_povm E hE_psd hE_comp).1
  have hpow : ∀ o : ∀ m, Ω m,
      (productMatrix (fun m => S m (o m))) ^ 2 =
        productMatrix (fun m => S m (o m)) * productMatrix (fun m => S m (o m)) :=
    fun _ => pow_two _
  simp_rw [hpow]
  have hsm :
      (∑ o : ∀ m, Ω m, p.prob o •
          (productMatrix (fun m => S m (o m)) * productMatrix (fun m => S m (o m)))) =
        ∑ a, c a • productMatrix (fun m => shadowMean (ρ a m) (E m) (fun o => S m o * S m o)) := by
    change (∑ o : ∀ m, Ω m,
        (Matrix.trace (ρ_tot * productMatrix (fun m => E m (o m)))).re •
          (productMatrix (fun m => S m (o m)) * productMatrix (fun m => S m (o m)))) = _
    have hb := born_real_smul_eq_shadowMean ρ_tot hρ_psd
      (fun o : ∀ m, Ω m => productMatrix (fun m => E m (o m)))
      (fun o : ∀ m, Ω m =>
        productMatrix (fun m => S m (o m)) * productMatrix (fun m => S m (o m)))
      hjoint_psd
    exact hb.trans (signed_product_second_moment c ρ E S)
  rw [hsm]
  calc
    ‖∑ a, c a • productMatrix (fun m => shadowMean (ρ a m) (E m) (fun o => S m o * S m o))‖
        ≤ ∑ a, ‖c a • productMatrix (fun m => shadowMean (ρ a m) (E m) (fun o => S m o * S m o))‖ :=
      norm_sum_le _ _
    _ = ∑ a, ‖c a‖ * ‖productMatrix (fun m => shadowMean (ρ a m) (E m) (fun o => S m o * S m o))‖ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [norm_smul]
    _ ≤ ∑ a, ‖c a‖ * ∏ m, ‖shadowMean (ρ a m) (E m) (fun o => S m o * S m o)‖ := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (productMatrix_opNorm_le _) (norm_nonneg _)
    _ ≤ ∑ a, ‖c a‖ * ∏ _m : M, ν₁ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      gcongr with m
      exact hlocal_var a m
    _ = ν₁ ^ (2 * Fintype.card M) * ∑ a, ‖c a‖ := by
      simp only [Finset.prod_const, Finset.card_univ, ← pow_mul, ← Finset.sum_mul, mul_comm]

/-- Separable / convex-combination remark (p. 8 lines 974–982): when all expansion coefficients
are real nonnegative and sum to `1`, `∑_α |c_α| = 1`, incurring no entanglement overhead. -/
theorem separable_expansion_weight_one {A : Type*} [Fintype A] (c : A → ℂ)
    (hre : ∀ a, 0 ≤ (c a).re) (him : ∀ a, (c a).im = 0) (hsum : ∑ a, (c a).re = 1) :
    ∑ a, ‖c a‖ = 1 := by
  have heq : ∀ a, ‖c a‖ = (c a).re := by
    intro a
    have hc : c a = ((c a).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him a]
    rw [hc]
    simp [Real.norm_of_nonneg (hre a)]
  simp_rw [heq]
  exact hsum

/-! ### Part 3: Theorem IV.1 (Eq. (29)) — Full `M`-mode sample complexity -/

/-- Logarithmic inequality `log(2 N^M) ≤ M log(2 N)` for `1 ≤ M` and `1 ≤ N`. -/
theorem log_two_mul_pow_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    Real.log (2 * (N : ℝ) ^ M) ≤ (M : ℝ) * Real.log (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [Real.log_mul (by norm_num) (pow_pos hNpos M).ne', Real.log_pow,
    Real.log_mul (by norm_num) hNpos.ne']
  nlinarith

/-- Printed Theorem IV.1 Eq. (29) sample budget for `M`-mode `N`-cutoff shadows:
`(2 N^(2M) (ν₁^(2M) C + R ε / (3 N^M)) / ε²) (M log(2N) + log(1/δ))`. -/
def multimodeSampleBudgetEq29 (M N : ℕ) (ν₁ C R ε δ : ℝ) : ℝ :=
  2 * (N : ℝ) ^ (2 * M) * (ν₁ ^ (2 * M) * C + R * ε / (3 * (N : ℝ) ^ M)) / ε ^ 2 *
    ((M : ℝ) * Real.log (2 * (N : ℝ)) + Real.log (1 / δ))

/-- Equivalence between `Fin M → Fin N` and `Fin (N ^ M)`. -/
def multimodeIndexEquiv (M N : ℕ) : (Fin M → Fin N) ≃ Fin (N ^ M) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])

/-- Theorem IV.1 (p. 7, Eq. (29)): for an `M`-mode `N`-cutoff state `ρ = ∑ c_α ⊗_m ρ_α^m`
estimated via local product POVMs `E_m` and Hermitian snapshots `S_m`, any sample size
`T ≥ multimodeSampleBudgetEq29 M N ν₁ (∑ ‖c_α‖) R ε δ` guarantees
`Pr(‖σ_T - ρ‖_∞ ≤ ε) ≥ 1 - δ` (as well as the trace-norm bound `‖σ_T - ρ‖_1 ≤ ε`). -/
theorem theorem_IV_1_multimode {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {A : Type} [Fintype A] {Ω : Fin M → Type} [∀ m, Fintype (Ω m)]
    (c : A → ℂ) (ρ : A → ∀ _m : Fin M, Operator N)
    (E S : ∀ m : Fin M, Ω m → Operator N)
    (hE_psd : ∀ m o, (E m o).PosSemidef)
    (hE_comp : ∀ m, (∑ o, E m o) = 1)
    (hS_herm : ∀ m o, (S m o).IsHermitian)
    (hlocal : ∀ a m, shadowMean (ρ a m) (E m) (S m) = ρ a m)
    (hρ_psd : (∑ a, c a • productMatrix (ρ a)).PosSemidef)
    (hρ_tr : Matrix.trace (∑ a, c a • productMatrix (ρ a)) = 1)
    {ν₁ R ε δ : ℝ} (hν₁ : 0 < ν₁) (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ) (_hδ1 : δ < 1)
    (hC_pos : 0 < ∑ a, ‖c a‖)
    (hlocal_var : ∀ a m, ‖shadowMean (ρ a m) (E m) (fun o => S m o * S m o)‖ ≤ ν₁ ^ 2)
    (hrange : ∀ o : ∀ m, Ω m,
      ‖productMatrix (fun m => S m (o m)) - ∑ a, c a • productMatrix (ρ a)‖ ≤ R)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : multimodeSampleBudgetEq29 M N ν₁ (∑ a, ‖c a‖) R ε δ ≤ (T : ℝ)) :
    let ρ_tot := ∑ a, c a • productMatrix (ρ a)
    let p := multimodeBornDist ρ_tot hρ_psd hρ_tr E hE_psd hE_comp
    let S_prod : (∀ m, Ω m) → Matrix (Fin M → Fin N) (Fin M → Fin N) ℂ :=
      fun o => productMatrix (fun m => S m (o m))
    1 - δ ≤ p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
      ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, S_prod (z t)) - ρ_tot‖ ≤ ε) := by
  intro ρ_tot p S_prod
  let e : (Fin M → Fin N) ≃ Fin (N ^ M) := multimodeIndexEquiv M N
  let S_op : (∀ m, Ω m) → Operator (N ^ M) := fun o => Matrix.reindex e e (S_prod o)
  let ρ_op : Operator (N ^ M) := Matrix.reindex e e ρ_tot
  have hd : 0 < N ^ M := pow_pos (by omega) M
  have hS_op_herm : ∀ o, (S_op o).IsHermitian := by
    intro o
    dsimp only [S_op, S_prod]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex]
    congr 1
    rw [productMatrix_adjoint]
    congr 1
    funext m
    exact (hS_herm m (o m)).eq
  have hunbiased_raw := multimode_shadow_unbiased c ρ E S hE_psd hE_comp hlocal hρ_psd hρ_tr
  have hunbiased_op : ∑ o, p.prob o • S_op o = ρ_op := by
    have hre : Matrix.reindex e e (∑ o, p.prob o • S_prod o) = Matrix.reindex e e ρ_tot :=
      congrArg (Matrix.reindex e e) hunbiased_raw
    dsimp only [ρ_op]
    rw [← hre]
    ext i j
    simp [S_op, Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply]
  have hrange_op : ∀ o, ‖S_op o - ρ_op‖ ≤ R := by
    intro o
    have hsub : S_op o - ρ_op = Matrix.reindex e e (S_prod o - ρ_tot) := by
      ext i j; simp [S_op, ρ_op]
    rw [hsub, reindex_opNorm_eq]
    exact hrange o
  have hsec_raw := multimode_second_moment_bound c ρ E S hE_psd hE_comp hρ_psd hρ_tr
    hν₁.le hlocal_var
  simp only [Fintype.card_fin] at hsec_raw
  have hsec_op_eq : finiteMatrixSecond p S_op =
      Matrix.reindex e e (∑ o, p.prob o • (S_prod o) ^ 2) := by
    unfold finiteMatrixSecond
    ext i j
    have hsq : ∀ o, (S_op o) ^ 2 = Matrix.reindex e e ((S_prod o) ^ 2) := by
      intro o
      simp only [pow_two, S_op]
      exact ((Matrix.reindexAlgEquiv ℂ ℂ e).map_mul (S_prod o) (S_prod o)).symm
    simp [hsq, Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply]
  let νsq : ℝ := ν₁ ^ (2 * M) * ∑ a, ‖c a‖
  have hνsq : 0 < νsq := mul_pos (pow_pos hν₁ (2 * M)) hC_pos
  have hvar_op : finiteMatrixSecond p (fun o => S_op o - ρ_op) ≤ νsq • (1 : Operator (N ^ M)) := by
    have h1 := centered_second_moment_le_uncentered_norm p S_op hS_op_herm
    rw [hunbiased_op] at h1
    have h2 : ‖finiteMatrixSecond p S_op‖ ≤ νsq := by
      rw [hsec_op_eq, reindex_opNorm_eq]
      exact hsec_raw
    exact h1.trans (smul_le_smul_of_nonneg_right h2 (show (0 : Operator (N ^ M)) ≤ 1 from zero_le_one))
  have hT_lem :
      2 * ((N ^ M : ℕ) : ℝ) ^ 2 * (νsq + R * ε / (3 * ((N ^ M : ℕ) : ℝ))) / ε ^ 2 *
        (Real.log (2 * ((N ^ M : ℕ) : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ) := by
    refine le_trans ?_ hT
    unfold multimodeSampleBudgetEq29
    have hpow_cast : ((N ^ M : ℕ) : ℝ) = (N : ℝ) ^ M := by push_cast; rfl
    have hpow_sq : ((N : ℝ) ^ M) ^ 2 = (N : ℝ) ^ (2 * M) := by rw [← pow_mul, mul_comm M 2]
    rw [hpow_cast, hpow_sq]
    have hlog := log_two_mul_pow_le hM hN
    have hpref : 0 ≤ 2 * (N : ℝ) ^ (2 * M) * (νsq + R * ε / (3 * (N : ℝ) ^ M)) / ε ^ 2 := by
      positivity
    exact mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) hpref
  have hres := (lemma_II_1_traceNorm hd p S_op ρ_op hS_op_herm hunbiased_op hR hνsq hε hδ
    hrange_op hvar_op T hT_pos hT_lem).2
  refine hres.trans (probEvent_mono p fun z hz => ?_)
  have heq_diff :
      shadowAverage S_op z - ρ_op =
        Matrix.reindex e e (((T : ℝ)⁻¹ : ℝ) • (∑ t, S_prod (z t)) - ρ_tot) := by
    ext i j
    simp [shadowAverage, S_op, ρ_op, Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply]
  rw [heq_diff, reindex_opNorm_eq] at hz
  exact hz

/-! ### Part 4: Corollary IV.1.1 (Eq. (31)) — `k`-local reduced density matrices & union bound -/

/-- Reduced state on a mode subset `K : Finset (Fin M)` obtained by tracing out all modes outside
`K` from a separable-operator expansion `∑_α c_α ⊗_m ρ_α^m`. -/
def subsetReducedState {M N : ℕ} {A : Type} [Fintype A]
    (c : A → ℂ) (ρ : A → ∀ _m : Fin M, Operator N) (K : Finset (Fin M)) :
    Matrix (∀ _m : K, Fin N) (∀ _m : K, Fin N) ℂ :=
  ∑ a, (c a * ∏ m ∈ Kᶜ, Matrix.trace (ρ a m)) • productMatrix (fun m : K => ρ a m.1)

/-- When every factor `ρ_α^m` has unit trace, tracing out `Kᶜ` preserves the exact expansion
coefficients `c_α` (Corollary IV.1.1, p. 8). -/
theorem subsetReducedState_unit_trace {M N : ℕ} {A : Type} [Fintype A]
    (c : A → ℂ) (ρ : A → ∀ _m : Fin M, Operator N) (K : Finset (Fin M))
    (htr : ∀ a m, Matrix.trace (ρ a m) = 1) :
    subsetReducedState c ρ K = ∑ a, c a • productMatrix (fun m : K => ρ a m.1) := by
  unfold subsetReducedState
  apply Finset.sum_congr rfl
  intro a _
  simp [htr]

/-- Restricting a full-register outcome vector `o : ∀ m, Ω m` to a mode subset `K`. -/
def restrictOutcome {M : ℕ} {Ω : Fin M → Type} (K : Finset (Fin M))
    (o : ∀ m, Ω m) : ∀ m : K, Ω m.1 :=
  fun m => o m.1

/-- Marginalizing the multimode Born distribution onto a subset `K` equals the `|K|`-mode Born
distribution of `subsetReducedState c ρ K` when local effects form POVMs (`∑ E_m = 1`). -/
theorem multimodeBornDist_marginal_eq {M N : ℕ} {A : Type} [Fintype A]
    {Ω : Fin M → Type} [∀ m, Fintype (Ω m)]
    (c : A → ℂ) (ρ : A → ∀ _m : Fin M, Operator N)
    (E : ∀ m : Fin M, Ω m → Operator N)
    (hE_comp : ∀ m, (∑ o, E m o) = 1)
    (K : Finset (Fin M)) (oK : ∀ m : K, Ω m.1) :
    (∑ o ∈ Finset.univ.filter (fun o : ∀ m, Ω m => restrictOutcome K o = oK),
      Matrix.trace ((∑ a, c a • productMatrix (ρ a)) * productMatrix (fun m => E m (o m)))) =
      Matrix.trace (subsetReducedState c ρ K * productMatrix (fun m : K => E m.1 (oK m))) := by
  let splitEquiv : (∀ m : Fin M, Ω m) ≃ (∀ m : K, Ω m.1) × (∀ m : (Kᶜ : Finset (Fin M)), Ω m.1) :=
    { toFun := fun o => (fun m => o m.1, fun m => o m.1)
      invFun := fun p m => if hm : m ∈ K then p.1 ⟨m, hm⟩ else p.2 ⟨m, Finset.mem_compl.mpr hm⟩
      left_inv := fun o => by
        funext m
        by_cases hm : m ∈ K <;> simp [hm]
      right_inv := fun p => by
        ext m
        · simp [m.2]
        · have hnot : m.1 ∉ K := Finset.mem_compl.mp m.2
          simp [hnot] }
  have hsum_filter :
      ∀ f : (∀ m : Fin M, Ω m) → ℂ,
        (∑ o ∈ Finset.univ.filter (fun o => restrictOutcome K o = oK), f o) =
          ∑ oC : ∀ m : (Kᶜ : Finset (Fin M)), Ω m.1, f (splitEquiv.symm (oK, oC)) := by
    intro f
    refine Finset.sum_nbij'
      (fun o => (splitEquiv o).2)
      (fun oC => splitEquiv.symm (oK, oC))
      (fun _ _ => Finset.mem_univ _)
      (fun oC _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext m
        simp [restrictOutcome, splitEquiv, m.2])
      (fun o ho => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        have hpair : splitEquiv o = (oK, (splitEquiv o).2) := by
          ext m
          · exact congrFun ho m
          · rfl
        rw [← hpair, splitEquiv.symm_apply_apply])
      (fun oC _ => by
        funext m
        have hnot : m.1 ∉ K := Finset.mem_compl.mp m.2
        simp [splitEquiv, hnot])
      (fun o ho => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        have hpair : splitEquiv o = (oK, (splitEquiv o).2) := by
          ext m
          · exact congrFun ho m
          · rfl
        have hback : o = splitEquiv.symm (oK, (splitEquiv o).2) := by
          rw [← hpair, splitEquiv.symm_apply_apply]
        exact congrArg f hback)
  rw [hsum_filter]
  have hfactor : ∀ (a : A) (oC : ∀ m : (Kᶜ : Finset (Fin M)), Ω m.1),
      Matrix.trace (productMatrix (ρ a) * productMatrix (fun m => E m (splitEquiv.symm (oK, oC) m))) =
        (∏ m : K, Matrix.trace (ρ a m.1 * E m.1 (oK m))) *
          (∏ m : (Kᶜ : Finset (Fin M)), Matrix.trace (ρ a m.1 * E m.1 (oC m))) := by
    intro a oC
    rw [productMatrix_mul, productMatrix_trace]
    rw [← Finset.prod_mul_prod_compl K]
    congr 1
    · rw [← Finset.prod_coe_sort K]
      apply Finset.prod_congr rfl
      intro m _
      simp [splitEquiv, m.2]
    · rw [← Finset.prod_coe_sort Kᶜ]
      apply Finset.prod_congr rfl
      intro m _
      have hnot : m.1 ∉ K := Finset.mem_compl.mp m.2
      simp [splitEquiv, hnot]
  calc
    ∑ oC : ∀ m : (Kᶜ : Finset (Fin M)), Ω m.1,
        Matrix.trace ((∑ a, c a • productMatrix (ρ a)) *
          productMatrix (fun m => E m (splitEquiv.symm (oK, oC) m)))
        = ∑ a, c a * ∑ oC : ∀ m : (Kᶜ : Finset (Fin M)), Ω m.1,
            Matrix.trace (productMatrix (ρ a) *
              productMatrix (fun m => E m (splitEquiv.symm (oK, oC) m))) := by
      simp_rw [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum]
    _ = ∑ a, c a * ((∏ m : K, Matrix.trace (ρ a m.1 * E m.1 (oK m))) *
          ∑ oC : ∀ m : (Kᶜ : Finset (Fin M)), Ω m.1,
            ∏ m : (Kᶜ : Finset (Fin M)), Matrix.trace (ρ a m.1 * E m.1 (oC m))) := by
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [hfactor a, ← Finset.mul_sum]
    _ = ∑ a, c a * ((∏ m : K, Matrix.trace (ρ a m.1 * E m.1 (oK m))) *
          ∏ m ∈ Kᶜ, Matrix.trace (ρ a m)) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 2
      have hps := (Fintype.prod_sum
        (fun (m : (Kᶜ : Finset (Fin M))) (o : Ω m.1) =>
          Matrix.trace (ρ a m.1 * E m.1 o))).symm
      rw [hps, ← Finset.prod_coe_sort Kᶜ]
      apply Finset.prod_congr rfl
      intro m _
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, hE_comp m.1, Matrix.mul_one]
    _ = Matrix.trace (subsetReducedState c ρ K * productMatrix (fun m : K => E m.1 (oK m))) := by
      unfold subsetReducedState
      simp_rw [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        productMatrix_mul, productMatrix_trace, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- Finite union bound for `probEvent` over a finite index set `ι`. -/
theorem probEvent_exists_le_sum {Ω ι : Type} [Fintype Ω] (p : FinDist Ω) {T : ℕ}
    (s : Finset ι) (E : ι → (Fin T → Ω) → Prop) [∀ i, DecidablePred (E i)] :
    p.probEvent (fun z => ∃ i ∈ s, E i z) ≤ ∑ i ∈ s, p.probEvent (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [FinDist.probEvent]
  | @insert a s ha ih =>
    have hsplit :
        p.probEvent (fun z => ∃ i ∈ insert a s, E i z) ≤
          p.probEvent (E a) + p.probEvent (fun z => ∃ i ∈ s, E i z) := by
      unfold FinDist.probEvent
      have hsub :
          Finset.univ.filter (fun z : Fin T → Ω => ∃ i ∈ insert a s, E i z) ⊆
            Finset.univ.filter (E a) ∪ Finset.univ.filter (fun z => ∃ i ∈ s, E i z) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union] at hz ⊢
        rcases hz with ⟨i, rfl | his, hi⟩
        · exact Or.inl hi
        · exact Or.inr ⟨i, his, hi⟩
      calc
        ∑ z ∈ Finset.univ.filter (fun z => ∃ i ∈ insert a s, E i z), p.probOf z
            ≤ ∑ z ∈ Finset.univ.filter (E a) ∪ Finset.univ.filter (fun z => ∃ i ∈ s, E i z),
                p.probOf z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
            Finset.prod_nonneg fun t _ => p.nonneg (z t)
        _ ≤ (∑ z ∈ Finset.univ.filter (E a), p.probOf z) +
              (∑ z ∈ Finset.univ.filter (fun z => ∃ i ∈ s, E i z), p.probOf z) := by
          have hui := Finset.sum_union_inter
            (s₁ := Finset.univ.filter (E a))
            (s₂ := Finset.univ.filter (fun z => ∃ i ∈ s, E i z))
            (f := fun z => p.probOf z)
          have hinter : 0 ≤ ∑ z ∈ Finset.univ.filter (E a) ∩
              Finset.univ.filter (fun z => ∃ i ∈ s, E i z), p.probOf z :=
            Finset.sum_nonneg fun z _ => Finset.prod_nonneg fun t _ => p.nonneg (z t)
          linarith
    rw [Finset.sum_insert ha]
    linarith

/-- Marginal pushforward identity: for any event depending only on the `K`-restricted outcomes,
its probability under `T` independent full-register draws equals its probability under `T`
independent draws from the `K`-marginal distribution. -/
theorem probEvent_marginal_eq {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
    (p : FinDist Ω) (q : FinDist Ω') (f : Ω → Ω')
    (hmarg : ∀ y : Ω', (∑ x : Ω, if f x = y then p.prob x else 0) = q.prob y)
    {T : ℕ} (E : (Fin T → Ω') → Prop) [DecidablePred E] :
    p.probEvent (fun z : Fin T → Ω => E (fun t => f (z t))) = q.probEvent E := by
  unfold FinDist.probEvent
  have hfiber : ∀ w : Fin T → Ω',
      (∑ z ∈ Finset.univ.filter (fun z : Fin T → Ω => (fun t => f (z t)) = w), p.probOf z) =
        q.probOf w := by
    intro w
    have hset :
        Finset.univ.filter (fun z : Fin T → Ω => (fun t => f (z t)) = w) =
          Fintype.piFinset (fun t : Fin T => Finset.univ.filter (fun x : Ω => f x = w t)) := by
      ext z
      simp [Fintype.mem_piFinset, funext_iff]
    rw [hset]
    unfold FinDist.probOf
    rw [← Finset.prod_univ_sum]
    apply Finset.prod_congr rfl
    intro t _
    rw [Finset.sum_filter]
    exact hmarg (w t)
  have hsum :
      ∑ z ∈ Finset.univ.filter (fun z : Fin T → Ω => E (fun t => f (z t))), p.probOf z =
        ∑ w ∈ Finset.univ.filter E,
          ∑ z ∈ Finset.univ.filter (fun z : Fin T → Ω => (fun t => f (z t)) = w), p.probOf z := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hz; exact ⟨fun t => f (z t), hz, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact hw
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      exact hne (hz₁.symm.trans hz₂)
  rw [hsum]
  exact Finset.sum_congr rfl fun w _ => hfiber w

/-- Corollary IV.1.1 (fixed `k`-mode subset, Eq. (31)):
for any subset `K ⊆ Fin M` of size `k ≥ 1`, local measurements on all `M` modes reconstruct the
reduced state `ρ_K` with sample budget depending only on `k` (independent of total mode count `M`):
`T ≥ multimodeSampleBudgetEq29 k N ν₁ (∑ ‖c_α‖) R_K ε δ`. -/
theorem corollary_IV_1_1_fixed_subset {M N k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    {A : Type} [Fintype A] {Ω : Fin M → Type} [∀ m, Fintype (Ω m)]
    (c : A → ℂ) (ρ : A → ∀ _m : Fin M, Operator N)
    (E S : ∀ m : Fin M, Ω m → Operator N)
    (hE_psd : ∀ m o, (E m o).PosSemidef)
    (hE_comp : ∀ m, (∑ o, E m o) = 1)
    (hS_herm : ∀ m o, (S m o).IsHermitian)
    (hlocal : ∀ a m, shadowMean (ρ a m) (E m) (S m) = ρ a m)
    (htr : ∀ a m, Matrix.trace (ρ a m) = 1)
    (hρ_psd : (∑ a, c a • productMatrix (ρ a)).PosSemidef)
    (hρ_tr : Matrix.trace (∑ a, c a • productMatrix (ρ a)) = 1)
    (K : Finset (Fin M)) (hK_card : K.card = k)
    (hρK_psd : (subsetReducedState c ρ K).PosSemidef)
    (hρK_tr : Matrix.trace (subsetReducedState c ρ K) = 1)
    {ν₁ R ε δ : ℝ} (hν₁ : 0 < ν₁) (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC_pos : 0 < ∑ a, ‖c a‖)
    (hlocal_var : ∀ a m, ‖shadowMean (ρ a m) (E m) (fun o => S m o * S m o)‖ ≤ ν₁ ^ 2)
    (hrange : ∀ oK : ∀ m : K, Ω m.1,
      ‖productMatrix (fun m : K => S m.1 (oK m)) - subsetReducedState c ρ K‖ ≤ R)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : multimodeSampleBudgetEq29 k N ν₁ (∑ a, ‖c a‖) R ε δ ≤ (T : ℝ)) :
    let ρ_tot := ∑ a, c a • productMatrix (ρ a)
    let p := multimodeBornDist ρ_tot hρ_psd hρ_tr E hE_psd hE_comp
    let S_K : (∀ m, Ω m) → Matrix (∀ _m : K, Fin N) (∀ _m : K, Fin N) ℂ :=
      fun o => productMatrix (fun m : K => S m.1 (o m.1))
    1 - δ ≤ p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
      ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, S_K (z t)) - subsetReducedState c ρ K‖ ≤ ε) := by
  intro ρ_tot p S_K
  let eK : Fin k ≃ K := (Fintype.equivFinOfCardEq (by simp [hK_card])).symm
  let ρ_K_fin : A → ∀ _j : Fin k, Operator N := fun a j => ρ a (eK j).1
  let E_K_fin : ∀ j : Fin k, Ω (eK j).1 → Operator N := fun j => E (eK j).1
  let S_K_fin : ∀ j : Fin k, Ω (eK j).1 → Operator N := fun j => S (eK j).1
  -- Transport `subsetReducedState` along `eK` via pi-type equivalence `eIdx`.
  let eIdx : (∀ _m : K, Fin N) ≃ (Fin k → Fin N) :=
    { toFun := fun x j => x (eK j)
      invFun := fun y m => y (eK.symm m)
      left_inv := fun x => by funext m; simp
      right_inv := fun y => by funext j; simp }
  have hprod_reindex : ∀ (F : ∀ m : K, Operator N),
      Matrix.reindex eIdx eIdx (productMatrix F) = productMatrix (fun j : Fin k => F (eK j)) := by
    intro F
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, productMatrix, eIdx]
    exact (Equiv.prod_comp eK (fun m : K => F m (x (eK.symm m)) (y (eK.symm m)))).symm.trans
      (Finset.prod_congr rfl fun j _ => by simp)
  have hρK_eq : subsetReducedState c ρ K = ∑ a, c a • productMatrix (fun m : K => ρ a m.1) :=
    subsetReducedState_unit_trace c ρ K htr
  have hρK_reindex : Matrix.reindex eIdx eIdx (subsetReducedState c ρ K) =
      ∑ a, c a • productMatrix (ρ_K_fin a) := by
    rw [hρK_eq]
    have hlin : Matrix.reindex eIdx eIdx (∑ a, c a • productMatrix (fun m : K => ρ a m.1)) =
        ∑ a, c a • Matrix.reindex eIdx eIdx (productMatrix (fun m : K => ρ a m.1)) := by
      ext x y; simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply]
    rw [hlin]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    exact hprod_reindex (fun m : K => ρ a m.1)
  have hρK_fin_psd : (∑ a, c a • productMatrix (ρ_K_fin a)).PosSemidef := by
    rw [← hρK_reindex]
    exact hρK_psd.submatrix eIdx.symm
  have hρK_fin_tr : Matrix.trace (∑ a, c a • productMatrix (ρ_K_fin a)) = 1 := by
    rw [← hρK_reindex, Matrix.reindex_apply, Matrix.trace_submatrix]
    exact hρK_tr
  let q := multimodeBornDist (∑ a, c a • productMatrix (ρ_K_fin a)) hρK_fin_psd hρK_fin_tr
    E_K_fin (fun j o => hE_psd (eK j).1 o) (fun j => hE_comp (eK j).1)
  let proj : (∀ m : Fin M, Ω m) → (∀ j : Fin k, Ω (eK j).1) := fun o j => o (eK j).1
  have hmarg : ∀ y : (∀ m : Fin k, Ω (eK m).1),
      (∑ x : ∀ m : Fin M, Ω m, if proj x = y then p.prob x else 0) = q.prob y := by
    intro y
    rw [← Finset.sum_filter]
    let oK : ∀ m : K, Ω m.1 := fun m => cast (by rw [eK.apply_symm_apply]) (y (eK.symm m))
    have hfilt :
        Finset.univ.filter (fun x : ∀ m, Ω m => proj x = y) =
          Finset.univ.filter (fun x : ∀ m, Ω m => restrictOutcome K x = oK) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, restrictOutcome, funext_iff]
      constructor
      · intro hx m
        have h1 := hx (eK.symm m)
        dsimp [oK]
        have h2 : HEq (x (eK (eK.symm m)).1) (y (eK.symm m)) := heq_of_eq h1
        have h3 : HEq (x m.1) (x (eK (eK.symm m)).1) := by
          rw [eK.apply_symm_apply]
        have h4 : HEq (y (eK.symm m)) (cast (by rw [eK.apply_symm_apply]) (y (eK.symm m))) :=
          (cast_heq _ _).symm
        exact eq_of_heq ((h3.trans h2).trans h4)
      · intro hx j
        have h1 := hx (eK j)
        dsimp [oK] at h1
        have h2 : HEq (y (eK.symm (eK j))) (y j) := by rw [eK.symm_apply_apply]
        have h3 : HEq (cast (by rw [eK.apply_symm_apply]) (y (eK.symm (eK j)))) (y (eK.symm (eK j))) :=
          cast_heq _ _
        exact eq_of_heq ((heq_of_eq h1).trans (h3.trans h2))
    rw [hfilt]
    dsimp [p, q, multimodeBornDist]
    rw [← Complex.re_sum, multimodeBornDist_marginal_eq c ρ E hE_comp K oK]
    congr 1
    rw [← hρK_reindex]
    have hE_reindex :
        productMatrix (fun j : Fin k => E_K_fin j (y j)) =
          Matrix.reindex eIdx eIdx (productMatrix (fun m : K => E m.1 (oK m))) := by
      rw [hprod_reindex]
      congr 1
      funext j
      dsimp [E_K_fin, oK]
      have h2 : HEq (y (eK.symm (eK j))) (y j) := by rw [eK.symm_apply_apply]
      have h3 : HEq (cast (by rw [eK.apply_symm_apply]) (y (eK.symm (eK j)))) (y (eK.symm (eK j))) :=
        cast_heq _ _
      have hy : cast (by rw [eK.apply_symm_apply]) (y (eK.symm (eK j))) = y j :=
        eq_of_heq (h3.trans h2)
      rw [hy]
    rw [hE_reindex]
    have hmul :
        Matrix.reindex eIdx eIdx (subsetReducedState c ρ K * productMatrix (fun m : K => E m.1 (oK m))) =
          Matrix.reindex eIdx eIdx (subsetReducedState c ρ K) *
            Matrix.reindex eIdx eIdx (productMatrix (fun m : K => E m.1 (oK m))) :=
      (Matrix.reindexAlgEquiv ℂ ℂ eIdx).map_mul _ _
    rw [← hmul, Matrix.reindex_apply, Matrix.trace_submatrix]
  have hrange_fin : ∀ y : (∀ m : Fin k, Ω (eK m).1),
      ‖productMatrix (fun j : Fin k => S_K_fin j (y j)) -
        ∑ a, c a • productMatrix (ρ_K_fin a)‖ ≤ R := by
    intro y
    let oK : ∀ m : K, Ω m.1 := fun m => cast (by rw [eK.apply_symm_apply]) (y (eK.symm m))
    have hS_re : productMatrix (fun j : Fin k => S_K_fin j (y j)) =
        Matrix.reindex eIdx eIdx (productMatrix (fun m : K => S m.1 (oK m))) := by
      rw [hprod_reindex]
      congr 1
      funext j
      dsimp [S_K_fin, oK]
      have hy : cast (by rw [eK.apply_symm_apply]) (y (eK.symm (eK j))) = y j := by
        apply eq_of_heq
        exact (cast_heq _ _).trans (by rw [eK.symm_apply_apply])
      rw [hy]
    rw [hS_re, ← hρK_reindex]
    have hsub : Matrix.reindex eIdx eIdx (productMatrix (fun m : K => S m.1 (oK m))) -
        Matrix.reindex eIdx eIdx (subsetReducedState c ρ K) =
        Matrix.reindex eIdx eIdx (productMatrix (fun m : K => S m.1 (oK m)) -
          subsetReducedState c ρ K) := by
      ext i j; simp
    rw [hsub, reindex_opNorm_eq]
    exact hrange oK
  have hthm := theorem_IV_1_multimode hk hN c ρ_K_fin E_K_fin S_K_fin
    (fun j o => hE_psd (eK j).1 o) (fun j => hE_comp (eK j).1) (fun j o => hS_herm (eK j).1 o)
    (fun a j => hlocal a (eK j).1) hρK_fin_psd hρK_fin_tr hν₁ hR hε hδ hδ1 hC_pos
    (fun a j => hlocal_var a (eK j).1) hrange_fin T hT_pos hT
  dsimp only at hthm
  have heq_prob := probEvent_marginal_eq p q proj (fun y => by convert hmarg y)
    (fun w : Fin T → (∀ j : Fin k, Ω (eK j).1) =>
      ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun j : Fin k => S_K_fin j (w t j))) -
        ∑ a, c a • productMatrix (ρ_K_fin a)‖ ≤ ε)
  change 1 - δ ≤ q.probEvent _ at hthm
  rw [← heq_prob] at hthm
  refine hthm.trans (probEvent_mono p fun z hz => ?_)
  have hdiff :
      ((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun j : Fin k => S_K_fin j (proj (z t) j))) -
        ∑ a, c a • productMatrix (ρ_K_fin a) =
      Matrix.reindex eIdx eIdx (((T : ℝ)⁻¹ : ℝ) • (∑ t, S_K (z t)) - subsetReducedState c ρ K) := by
    rw [← hρK_reindex]
    have hterm : ∀ t : Fin T,
        productMatrix (fun j : Fin k => S_K_fin j (proj (z t) j)) =
          Matrix.reindex eIdx eIdx (S_K (z t)) := by
      intro t
      exact (hprod_reindex (fun m : K => S m.1 (z t m.1))).symm
    simp_rw [hterm]
    ext i j
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply]
  rw [hdiff, reindex_opNorm_eq] at hz
  exact hz

/-- Corollary IV.1.1 (simultaneous union bound over all `binom M k` `k`-local reduced states,
p. 8 lines 969–973): replacing `δ` by `δ / binom M k` adds at most `k log M` to the logarithmic
factor, yielding sample complexity logarithmic (hence polynomial) in total mode count `M` and
exponential in `k`. -/
theorem corollary_IV_1_1_all_k_local {M N k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hkM : k ≤ M)
    (hN : 1 ≤ N)
    {A : Type} [Fintype A] {Ω : Fin M → Type} [∀ m, Fintype (Ω m)]
    (c : A → ℂ) (ρ : A → ∀ _m : Fin M, Operator N)
    (E S : ∀ m : Fin M, Ω m → Operator N)
    (hE_psd : ∀ m o, (E m o).PosSemidef)
    (hE_comp : ∀ m, (∑ o, E m o) = 1)
    (hS_herm : ∀ m o, (S m o).IsHermitian)
    (hlocal : ∀ a m, shadowMean (ρ a m) (E m) (S m) = ρ a m)
    (htr : ∀ a m, Matrix.trace (ρ a m) = 1)
    (hρ_psd : (∑ a, c a • productMatrix (ρ a)).PosSemidef)
    (hρ_tr : Matrix.trace (∑ a, c a • productMatrix (ρ a)) = 1)
    (hsub_psd : ∀ K ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      (subsetReducedState c ρ K).PosSemidef)
    (hsub_tr : ∀ K ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      Matrix.trace (subsetReducedState c ρ K) = 1)
    {ν₁ R ε δ : ℝ} (hν₁ : 0 < ν₁) (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC_pos : 0 < ∑ a, ‖c a‖)
    (hlocal_var : ∀ a m, ‖shadowMean (ρ a m) (E m) (fun o => S m o * S m o)‖ ≤ ν₁ ^ 2)
    (hrange : ∀ K ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      ∀ oK : ∀ m : K, Ω m.1,
        ‖productMatrix (fun m : K => S m.1 (oK m)) - subsetReducedState c ρ K‖ ≤ R)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 2 * (N : ℝ) ^ (2 * k) * (ν₁ ^ (2 * k) * (∑ a, ‖c a‖) + R * ε / (3 * (N : ℝ) ^ k)) / ε ^ 2 *
        ((k : ℝ) * Real.log (2 * (N : ℝ) * (M : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    let ρ_tot := ∑ a, c a • productMatrix (ρ a)
    let p := multimodeBornDist ρ_tot hρ_psd hρ_tr E hE_psd hE_comp
    1 - δ ≤ p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
      ∀ K ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
          subsetReducedState c ρ K‖ ≤ ε) := by
  intro ρ_tot p
  let subSets := (Finset.univ : Finset (Fin M)).powersetCard k
  have hcard : subSets.card = Nat.choose M k := by
    simp [subSets]
  have hchoose_pos : 0 < Nat.choose M k := Nat.choose_pos hkM
  have hchoose_ge : (1 : ℝ) ≤ (Nat.choose M k : ℝ) := by exact_mod_cast hchoose_pos
  have hchoose_le : (Nat.choose M k : ℝ) ≤ (M : ℝ) ^ k :=
    (Nat.choose_le_pow_div k M).trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k))
  let δ' : ℝ := δ / (Nat.choose M k : ℝ)
  have hδ' : 0 < δ' := div_pos hδ (by exact_mod_cast hchoose_pos)
  have hδ'1 : δ' < 1 := (div_lt_one (by exact_mod_cast hchoose_pos)).mpr (lt_of_lt_of_le hδ1 hchoose_ge)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_step :
      (k : ℝ) * Real.log (2 * (N : ℝ)) + Real.log (1 / δ') ≤
        (k : ℝ) * Real.log (2 * (N : ℝ) * (M : ℝ)) + Real.log (1 / δ) := by
    have h1 : Real.log (1 / δ') = Real.log (1 / δ) + Real.log (Nat.choose M k : ℝ) := by
      dsimp [δ']
      rw [one_div_div, div_eq_mul_inv, mul_comm (Nat.choose M k : ℝ),
        Real.log_mul (inv_pos.mpr hδ).ne' (by exact_mod_cast hchoose_pos.ne'), one_div]
    have h2 : Real.log (Nat.choose M k : ℝ) ≤ (k : ℝ) * Real.log (M : ℝ) := by
      calc
        Real.log (Nat.choose M k : ℝ) ≤ Real.log ((M : ℝ) ^ k) :=
          Real.log_le_log (by exact_mod_cast hchoose_pos) hchoose_le
        _ = (k : ℝ) * Real.log (M : ℝ) := Real.log_pow _ _
    have h3 : Real.log (2 * (N : ℝ) * (M : ℝ)) = Real.log (2 * (N : ℝ)) + Real.log (M : ℝ) :=
      Real.log_mul (by positivity) hMpos.ne'
    rw [h1, h3]
    linarith
  have hT_sub : multimodeSampleBudgetEq29 k N ν₁ (∑ a, ‖c a‖) R ε δ' ≤ (T : ℝ) := by
    refine le_trans ?_ hT
    unfold multimodeSampleBudgetEq29
    have hpref : 0 ≤ 2 * (N : ℝ) ^ (2 * k) *
        (ν₁ ^ (2 * k) * (∑ a, ‖c a‖) + R * ε / (3 * (N : ℝ) ^ k)) / ε ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hlog_step hpref
  have hbad_each : ∀ K ∈ subSets,
      p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
        ε < ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
          subsetReducedState c ρ K‖) ≤ δ' := by
    intro K hK
    have hK_card : K.card = k := (Finset.mem_powersetCard.mp hK).2
    have hgood := corollary_IV_1_1_fixed_subset hk hN c ρ E S hE_psd hE_comp hS_herm
      hlocal htr hρ_psd hρ_tr K hK_card (hsub_psd K hK) (hsub_tr K hK)
      hν₁ hR hε hδ' hδ'1 hC_pos hlocal_var (hrange K hK) T hT_pos hT_sub
    have hcompl := probEvent_compl p (fun z : Fin T → (∀ m, Ω m) =>
      ε < ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
        subsetReducedState c ρ K‖)
    simp only [not_lt] at hcompl
    linarith
  have hfail_total :
      p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
        ∃ K ∈ subSets,
          ε < ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
            subsetReducedState c ρ K‖) ≤ δ := by
    calc
      _ ≤ ∑ K ∈ subSets, p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
            ε < ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
              subsetReducedState c ρ K‖) :=
        probEvent_exists_le_sum p subSets _
      _ ≤ ∑ _K ∈ subSets, δ' := Finset.sum_le_sum hbad_each
      _ = (subSets.card : ℝ) * δ' := by simp
      _ = δ := by
        rw [hcard]
        dsimp [δ']
        exact mul_div_cancel₀ δ (by exact_mod_cast hchoose_pos.ne')
  have hcompl_all := probEvent_compl p (fun z : Fin T → (∀ m, Ω m) =>
    ∃ K ∈ subSets,
      ε < ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
        subsetReducedState c ρ K‖)
  have hmono_good :
      p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
        ¬ ∃ K ∈ subSets,
          ε < ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
            subsetReducedState c ρ K‖) ≤
      p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
        ∀ K ∈ subSets,
          ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K => S m.1 (z t m.1))) -
            subsetReducedState c ρ K‖ ≤ ε) :=
    probEvent_mono p fun z hz K hK => not_lt.mp fun hlt => hz ⟨K, hK, hlt⟩
  linarith

/-! ### Part 5: Matrix Hölder inequality (Eq. (33)) and repaired Corollary IV.1.2 -/

/-- Matrix Hölder inequality Eq. (33): for any Hermitian observable `O` and matrix `A`,
`|Tr(O A)| ≤ ‖O‖_1 ‖A‖_∞`. -/
theorem matrix_holder_trace_le {d : ℕ} (O A : Operator d) (hO : O.IsHermitian) :
    ‖Matrix.trace (O * A)‖ ≤ hermitianTraceNorm O hO * ‖A‖ := by
  let U : Matrix.unitaryGroup (Fin d) ℂ := hO.eigenvectorUnitary
  have hspec : O = (U : Operator d) * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) *
      star (U : Operator d) := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hO.spectral_theorem
  let B : Operator d := star (U : Operator d) * A * (U : Operator d)
  have hB_norm : ‖B‖ = ‖A‖ := by
    dsimp [B]
    have heq : star (U : Operator d) = ((star U : Matrix.unitaryGroup (Fin d) ℂ) : Operator d) := rfl
    rw [heq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have htr : Matrix.trace (O * A) = ∑ i : Fin d, (hO.eigenvalues i : ℂ) * B i i := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
    have hconj : star (U : Operator d) * A * (U : Operator d) = B := rfl
    rw [hconj]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hentry : ∀ i : Fin d, ‖B i i‖ ≤ ‖B‖ := by
    intro i
    let e_i : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i 1
    have he_norm : ‖e_i‖ = 1 := by simp [e_i]
    have hlin : ‖B.toEuclideanLin e_i‖ ≤ ‖B‖ * ‖e_i‖ := by
      simpa [Matrix.l2_opNorm_def] using
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin B).toContinuousLinearMap e_i
    rw [he_norm, mul_one] at hlin
    have hcoord : ‖B i i‖ ≤ ‖B.toEuclideanLin e_i‖ := by
      have h1 : (B.toEuclideanLin e_i) i = B i i := by
        simp [e_i, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
      rw [← h1]
      exact PiLp.norm_apply_le (B.toEuclideanLin e_i) i
    exact hcoord.trans hlin
  rw [htr]
  calc
    ‖∑ i : Fin d, (hO.eigenvalues i : ℂ) * B i i‖
        ≤ ∑ i : Fin d, ‖(hO.eigenvalues i : ℂ) * B i i‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |hO.eigenvalues i| * ‖B i i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, |hO.eigenvalues i| * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hB_norm ▸ hentry i) (abs_nonneg _)
    _ = hermitianTraceNorm O hO * ‖A‖ := by
      rw [← Finset.sum_mul]
      rfl

/-- Repaired Corollary IV.1.2 sample budget for one observable `O` of trace norm `L₁ > 0`
supported on `k` modes (correcting printed Eq. (34)'s missing square `L₁²`, separable expansion
weight `C = ∑ |c_α|`, and Bernstein linear term `R ε / (3 N^k L₁)`). -/
def repairedObservableBudget (k N L : ℕ) (L₁ ν₁ C R ε δ : ℝ) : ℝ :=
  2 * L₁ ^ 2 * (N : ℝ) ^ (2 * k) *
      (ν₁ ^ (2 * k) * C + R * ε / (3 * (N : ℝ) ^ k * L₁)) / ε ^ 2 *
    ((k : ℝ) * Real.log (2 * (N : ℝ)) + Real.log ((L : ℝ) / δ))

/-- Repaired Corollary IV.1.2 (Eqs. (32)–(34) corrected):
for `L ≥ 1` Hermitian observables `O_i` (each supported on a `k_i`-mode subset `K_i` with positive
trace norm `‖O_i‖₁ > 0`), any sample size `T` dominating `repairedObservableBudget` for every `i`
guarantees simultaneous `ε`-accuracy `∀ i, |Tr(O_i (σ_{T,K_i} - ρ_{K_i}))| ≤ ε` with probability
at least `1 - δ`. -/
theorem corollary_IV_1_2_repaired {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {A : Type} [Fintype A] {Ω : Fin M → Type} [∀ m, Fintype (Ω m)]
    (c : A → ℂ) (ρ : A → ∀ _m : Fin M, Operator N)
    (E S : ∀ m : Fin M, Ω m → Operator N)
    (hE_psd : ∀ m o, (E m o).PosSemidef)
    (hE_comp : ∀ m, (∑ o, E m o) = 1)
    (hS_herm : ∀ m o, (S m o).IsHermitian)
    (hlocal : ∀ a m, shadowMean (ρ a m) (E m) (S m) = ρ a m)
    (htr : ∀ a m, Matrix.trace (ρ a m) = 1)
    (hρ_psd : (∑ a, c a • productMatrix (ρ a)).PosSemidef)
    (hρ_tr : Matrix.trace (∑ a, c a • productMatrix (ρ a)) = 1)
    (K : Fin L → Finset (Fin M)) (k : Fin L → ℕ)
    (hk_pos : ∀ i, 1 ≤ k i) (hK_card : ∀ i, (K i).card = k i)
    (hρK_psd : ∀ i, (subsetReducedState c ρ (K i)).PosSemidef)
    (hρK_tr : ∀ i, Matrix.trace (subsetReducedState c ρ (K i)) = 1)
    (O : ∀ i : Fin L, Operator (N ^ k i)) (hO_herm : ∀ i, (O i).IsHermitian)
    (hO_pos : ∀ i, 0 < hermitianTraceNorm (O i) (hO_herm i))
    {ν₁ R ε δ : ℝ} (hν₁ : 0 < ν₁) (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC_pos : 0 < ∑ a, ‖c a‖)
    (hlocal_var : ∀ a m, ‖shadowMean (ρ a m) (E m) (fun o => S m o * S m o)‖ ≤ ν₁ ^ 2)
    (hrange : ∀ i (oK : ∀ m : K i, Ω m.1),
      ‖productMatrix (fun m : K i => S m.1 (oK m)) - subsetReducedState c ρ (K i)‖ ≤ R)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ i : Fin L,
      repairedObservableBudget (k i) N L (hermitianTraceNorm (O i) (hO_herm i))
        ν₁ (∑ a, ‖c a‖) R ε δ ≤ (T : ℝ)) :
    let ρ_tot := ∑ a, c a • productMatrix (ρ a)
    let p := multimodeBornDist ρ_tot hρ_psd hρ_tr E hE_psd hE_comp
    1 - δ ≤ p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
      ∀ i : Fin L,
        let eI : (∀ _m : K i, Fin N) ≃ Fin (N ^ k i) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, hK_card i])
        ‖Matrix.trace (O i * Matrix.reindex eI eI
          (((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K i => S m.1 (z t m.1))) -
            subsetReducedState c ρ (K i)))‖ ≤ ε) := by
  intro ρ_tot p
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let δ' : ℝ := δ / (L : ℝ)
  have hδ' : 0 < δ' := div_pos hδ hLpos
  have hδ'1 : δ' < 1 := (div_lt_one hLpos).mpr (lt_of_lt_of_le hδ1 hL1)
  let Bad : Fin L → (Fin T → (∀ m, Ω m)) → Prop := fun i z =>
    let eI : (∀ _m : K i, Fin N) ≃ Fin (N ^ k i) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, hK_card i])
    ε < ‖Matrix.trace (O i * Matrix.reindex eI eI
      (((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K i => S m.1 (z t m.1))) -
        subsetReducedState c ρ (K i)))‖
  have hbad_each : ∀ i : Fin L, p.probEvent (Bad i) ≤ δ' := by
    intro i
    let L₁ : ℝ := hermitianTraceNorm (O i) (hO_herm i)
    have hL₁ : 0 < L₁ := hO_pos i
    let ε_i : ℝ := ε / L₁
    have hε_i : 0 < ε_i := div_pos hε hL₁
    have hbudget_eq :
        multimodeSampleBudgetEq29 (k i) N ν₁ (∑ a, ‖c a‖) R ε_i δ' =
          repairedObservableBudget (k i) N L L₁ ν₁ (∑ a, ‖c a‖) R ε δ := by
      unfold multimodeSampleBudgetEq29 repairedObservableBudget
      dsimp [ε_i, δ']
      rw [one_div_div]
      have hNpow : (N : ℝ) ^ k i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show N ≠ 0 by omega))
      field_simp [hL₁.ne', hε.ne', hNpow]
    have hT_i : multimodeSampleBudgetEq29 (k i) N ν₁ (∑ a, ‖c a‖) R ε_i δ' ≤ (T : ℝ) := by
      rw [hbudget_eq]
      exact hT i
    have hgood := corollary_IV_1_1_fixed_subset (hk_pos i) hN c ρ E S hE_psd hE_comp hS_herm
      hlocal htr hρ_psd hρ_tr (K i) (hK_card i) (hρK_psd i) (hρK_tr i)
      hν₁ hR hε_i hδ' hδ'1 hC_pos hlocal_var (hrange i) T hT_pos hT_i
    have hgood_obs :
        1 - δ' ≤ p.probEvent (fun z : Fin T → (∀ m, Ω m) => ¬ Bad i z) := by
      refine hgood.trans (probEvent_mono p fun z hz => ?_)
      dsimp only [Bad]
      rw [not_lt]
      let eI : (∀ _m : K i, Fin N) ≃ Fin (N ^ k i) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, hK_card i])
      have hhold := matrix_holder_trace_le (O i)
        (Matrix.reindex eI eI (((T : ℝ)⁻¹ : ℝ) •
          (∑ t, productMatrix (fun m : K i => S m.1 (z t m.1))) -
            subsetReducedState c ρ (K i))) (hO_herm i)
      rw [reindex_opNorm_eq] at hhold
      calc
        _ ≤ L₁ * ‖((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K i => S m.1 (z t m.1))) -
              subsetReducedState c ρ (K i)‖ := hhold
        _ ≤ L₁ * (ε / L₁) := mul_le_mul_of_nonneg_left hz hL₁.le
        _ = ε := mul_div_cancel₀ ε hL₁.ne'
    have hcompl := probEvent_compl p (Bad i)
    linarith
  have hfail_total :
      p.probEvent (fun z : Fin T → (∀ m, Ω m) => ∃ i ∈ (Finset.univ : Finset (Fin L)), Bad i z) ≤ δ := by
    have h1 := probEvent_exists_le_sum p (Finset.univ : Finset (Fin L)) Bad
    have h2 : (∑ i ∈ (Finset.univ : Finset (Fin L)), p.probEvent (Bad i)) ≤ δ := by
      calc
        ∑ i ∈ (Finset.univ : Finset (Fin L)), p.probEvent (Bad i)
            ≤ ∑ _i ∈ (Finset.univ : Finset (Fin L)), δ' :=
          Finset.sum_le_sum fun i _ => hbad_each i
        _ = (L : ℝ) * δ' := by simp
        _ = δ := mul_div_cancel₀ δ hLpos.ne'
    exact le_trans (by convert le_rfl) (h1.trans h2)
  have hcompl_all := probEvent_compl p (fun z : Fin T → (∀ m, Ω m) =>
    ∃ i ∈ (Finset.univ : Finset (Fin L)), Bad i z)
  have hmono_good :
      p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
        ¬ ∃ i ∈ (Finset.univ : Finset (Fin L)), Bad i z) ≤
      p.probEvent (fun z : Fin T → (∀ m, Ω m) =>
        ∀ i : Fin L,
          let eI : (∀ _m : K i, Fin N) ≃ Fin (N ^ k i) :=
            Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, hK_card i])
          ‖Matrix.trace (O i * Matrix.reindex eI eI
            (((T : ℝ)⁻¹ : ℝ) • (∑ t, productMatrix (fun m : K i => S m.1 (z t m.1))) -
              subsetReducedState c ρ (K i)))‖ ≤ ε) :=
    probEvent_mono p fun z hz i => not_lt.mp fun hlt => hz ⟨i, Finset.mem_univ i, hlt⟩
  linarith

/-! ### Part 6: Erratum `e001` — Machine-checked counterexample to printed Eq. (34) -/

/-- The literal Eq. (34) sample budget printed on p. 9 (linear in `‖O‖₁`, omitting the square
`‖O‖₁²` as well as `∑ |c_α|` and the Bernstein linear term). -/
def printedEq34Budget (k N L : ℕ) (L₁ ν₁ ε δ : ℝ) : ℝ :=
  2 * L₁ * (N : ℝ) ^ (2 * k) * ν₁ ^ (2 * k) / ε ^ 2 *
    ((k : ℝ) * Real.log (2 * (N : ℝ)) + Real.log ((L : ℝ) / δ))

/-- Algebraic discrepancy of Erratum `e001`: plugging the printed Eq. (34) budget `T_lit`
(linear in `L₁ = ‖O‖₁`) into the paper's own p. 8 exponential tail yields failure exponent
`-(k log(2N) + log(L/δ)) / L₁` (strictly too small whenever `L₁ > 1`), instead of
`-(k log(2N) + log(L/δ))`. -/
theorem erratum_e001_eq34_exponent_gap {k N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {L₁ ν₁ R ε δ : ℝ} (hL₁ : 1 < L₁) (hν₁ : 0 < ν₁) (hR : 0 ≤ R) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    let T_lit := printedEq34Budget k N L L₁ ν₁ ε δ
    let B_log := (k : ℝ) * Real.log (2 * (N : ℝ)) + Real.log ((L : ℝ) / δ)
    T_lit * (ε / L₁) ^ 2 /
      (2 * (N : ℝ) ^ (2 * k) * (ν₁ ^ (2 * k) + R * ε / (3 * (N : ℝ) ^ k * L₁))) ≤
        B_log / L₁ ∧
    B_log / L₁ < B_log := by
  intro T_lit B_log
  have hL₁_pos : 0 < L₁ := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL1_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hB_pos : 0 < B_log := by
    dsimp [B_log]
    have h1 : 0 ≤ (k : ℝ) * Real.log (2 * (N : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith))
    have h2 : 0 < Real.log ((L : ℝ) / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (lt_of_lt_of_le hδ1 hL1_ge))
    linarith
  have hden_ge : 2 * (N : ℝ) ^ (2 * k) * ν₁ ^ (2 * k) ≤
      2 * (N : ℝ) ^ (2 * k) * (ν₁ ^ (2 * k) + R * ε / (3 * (N : ℝ) ^ k * L₁)) := by
    have hnonneg : 0 ≤ R * ε / (3 * (N : ℝ) ^ k * L₁) := by positivity
    have hpref : 0 ≤ 2 * (N : ℝ) ^ (2 * k) := by positivity
    nlinarith
  have hT_nonneg : 0 ≤ T_lit * (ε / L₁) ^ 2 := by
    dsimp [T_lit, printedEq34Budget]
    positivity
  have hratio_eq :
      T_lit * (ε / L₁) ^ 2 / (2 * (N : ℝ) ^ (2 * k) * ν₁ ^ (2 * k)) = B_log / L₁ := by
    dsimp [T_lit, B_log, printedEq34Budget]
    have hNp : (N : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hNpos.ne'
    have hνp : ν₁ ^ (2 * k) ≠ 0 := pow_ne_zero _ hν₁.ne'
    field_simp [hL₁_pos.ne', hε.ne', hNp, hνp]
  constructor
  · calc
      T_lit * (ε / L₁) ^ 2 /
          (2 * (N : ℝ) ^ (2 * k) * (ν₁ ^ (2 * k) + R * ε / (3 * (N : ℝ) ^ k * L₁)))
          ≤ T_lit * (ε / L₁) ^ 2 / (2 * (N : ℝ) ^ (2 * k) * ν₁ ^ (2 * k)) :=
        div_le_div_of_nonneg_left hT_nonneg (by positivity) hden_ge
      _ = B_log / L₁ := hratio_eq
  · exact (div_lt_iff₀ hL₁_pos).mpr (by nlinarith)

/-- Uniform fair-coin distribution on `Bool`. -/
def fairCoinDist : FinDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by simp

/-- Rademacher sign `±1`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Exact odd, second, and fourth moments of i.i.d. Rademacher sums of length `T`. -/
theorem rademacher_sum_moments (T : ℕ) :
    (∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t))) = 0 ∧
    (∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 2) = (T : ℝ) ∧
    (∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 3) = 0 ∧
    (∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 4) =
      3 * (T : ℝ) ^ 2 - 2 * (T : ℝ) := by
  induction T with
  | zero =>
    simp [FinDist.probOf]
  | succ T ih =>
    rcases ih with ⟨hm1, hm2, hm3, hm4⟩
    have hm0 : ∑ z : Fin T → Bool, fairCoinDist.probOf z = 1 := fairCoinDist.sum_probOf T
    let E := Fin.consEquiv (fun _ : Fin (T + 1) => Bool)
    have hsplit : ∀ f : ℝ → ℝ,
        (∑ z : Fin (T + 1) → Bool, fairCoinDist.probOf z * f (∑ t, rademacherSign (z t))) =
          (1 / 2 : ℝ) * ∑ z : Fin T → Bool, fairCoinDist.probOf z *
            (f (1 + ∑ t, rademacherSign (z t)) + f (-1 + ∑ t, rademacherSign (z t))) := by
      intro f
      rw [← E.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ b : Bool, ∀ z : Fin T → Bool,
          fairCoinDist.probOf (E (b, z)) * f (∑ t, rademacherSign (E (b, z) t)) =
            (1 / 2 : ℝ) * (fairCoinDist.probOf z *
              f (rademacherSign b + ∑ t, rademacherSign (z t))) := by
        intro b z
        rw [FinDist.probOf, Fin.prod_univ_succ, Fin.sum_univ_succ]
        change (fairCoinDist.prob b * fairCoinDist.probOf z) *
            f (rademacherSign b + ∑ t, rademacherSign (z t)) = _
        dsimp [fairCoinDist]
        ring
      simp_rw [hterm]
      rw [Fintype.sum_bool]
      have ht : rademacherSign true = 1 := rfl
      have hf : rademacherSign false = -1 := rfl
      simp_rw [ht, hf]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1s := hsplit (fun x => x)
      rw [h1s]
      have h1 : ∀ x : ℝ, (1 + x) + (-1 + x) = 2 * x := fun x => by ring
      simp_rw [h1]
      have hpull :
          (∑ z : Fin T → Bool, fairCoinDist.probOf z * (2 * ∑ t, rademacherSign (z t))) =
            2 * ∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hm1]
      ring
    · rw [hsplit (fun x => x ^ 2)]
      have h2 : ∀ x : ℝ, (1 + x) ^ 2 + (-1 + x) ^ 2 = 2 + 2 * x ^ 2 := fun x => by ring
      simp_rw [h2]
      have hpull :
          (∑ z : Fin T → Bool, fairCoinDist.probOf z * (2 + 2 * (∑ t, rademacherSign (z t)) ^ 2)) =
            2 * (∑ z : Fin T → Bool, fairCoinDist.probOf z) +
              2 * ∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hm0, hm2]
      push_cast
      ring
    · rw [hsplit (fun x => x ^ 3)]
      have h3 : ∀ x : ℝ, (1 + x) ^ 3 + (-1 + x) ^ 3 = 6 * x + 2 * x ^ 3 := fun x => by ring
      simp_rw [h3]
      have hpull :
          (∑ z : Fin T → Bool, fairCoinDist.probOf z *
              (6 * (∑ t, rademacherSign (z t)) + 2 * (∑ t, rademacherSign (z t)) ^ 3)) =
            6 * (∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t))) +
              2 * ∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 3 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hm1, hm3]
      ring
    · rw [hsplit (fun x => x ^ 4)]
      have h4 : ∀ x : ℝ, (1 + x) ^ 4 + (-1 + x) ^ 4 = 2 + 12 * x ^ 2 + 2 * x ^ 4 := fun x => by ring
      simp_rw [h4]
      have hpull :
          (∑ z : Fin T → Bool, fairCoinDist.probOf z *
              (2 + 12 * (∑ t, rademacherSign (z t)) ^ 2 + 2 * (∑ t, rademacherSign (z t)) ^ 4)) =
            2 * (∑ z : Fin T → Bool, fairCoinDist.probOf z) +
              12 * (∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 2) +
              2 * ∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 4 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hm0, hm2, hm4]
      push_cast
      ring

/-- Finite-sample Paley–Zygmund lower bound for i.i.d. Rademacher sums:
for EVERY positive integer `T ≥ 1`, `Pr((∑_{t=1}^T ξ_t)² > T / 4) ≥ 3 / 16`. -/
theorem rademacher_sum_paley_zygmund {T : ℕ} (hT : 0 < T) :
    (3 / 16 : ℝ) ≤
      fairCoinDist.probEvent (fun z : Fin T → Bool =>
        (T : ℝ) / 4 < (∑ t, rademacherSign (z t)) ^ 2) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rcases rademacher_sum_moments T with ⟨_, hm2, _, hm4⟩
  let Y : (Fin T → Bool) → ℝ := fun z => (∑ t, rademacherSign (z t)) ^ 2
  let Aset : Finset (Fin T → Bool) := Finset.univ.filter (fun z => (T : ℝ) / 4 < Y z)
  let Bset : Finset (Fin T → Bool) := Finset.univ.filter (fun z => ¬ ((T : ℝ) / 4 < Y z))
  have hsplit : (∑ z ∈ Aset, fairCoinDist.probOf z * Y z) +
      (∑ z ∈ Bset, fairCoinDist.probOf z * Y z) = (T : ℝ) := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hm2
  have hB_le : ∑ z ∈ Bset, fairCoinDist.probOf z * Y z ≤ (T : ℝ) / 4 := by
    calc
      ∑ z ∈ Bset, fairCoinDist.probOf z * Y z
          ≤ ∑ z ∈ Bset, fairCoinDist.probOf z * ((T : ℝ) / 4) := by
        apply Finset.sum_le_sum
        intro z hz
        have hnot : Y z ≤ (T : ℝ) / 4 := not_lt.mp (Finset.mem_filter.mp hz).2
        have hp : 0 ≤ fairCoinDist.probOf z :=
          Finset.prod_nonneg fun t _ => fairCoinDist.nonneg (z t)
        exact mul_le_mul_of_nonneg_left hnot hp
      _ = (∑ z ∈ Bset, fairCoinDist.probOf z) * ((T : ℝ) / 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ z : Fin T → Bool, fairCoinDist.probOf z) * ((T : ℝ) / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_univ_sum_of_nonneg fun z =>
          Finset.prod_nonneg fun t _ => fairCoinDist.nonneg (z t)
      _ = (T : ℝ) / 4 := by rw [fairCoinDist.sum_probOf, one_mul]
  have hA_ge : 3 * (T : ℝ) / 4 ≤ ∑ z ∈ Aset, fairCoinDist.probOf z * Y z := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Aset
    (fun z => Real.sqrt (fairCoinDist.probOf z))
    (fun z => Real.sqrt (fairCoinDist.probOf z) * Y z)
  have hlhs_eq :
      (∑ z ∈ Aset, Real.sqrt (fairCoinDist.probOf z) * (Real.sqrt (fairCoinDist.probOf z) * Y z)) =
        ∑ z ∈ Aset, fairCoinDist.probOf z * Y z := by
    apply Finset.sum_congr rfl
    intro z _
    have hp : 0 ≤ fairCoinDist.probOf z := Finset.prod_nonneg fun t _ => fairCoinDist.nonneg (z t)
    rw [← mul_assoc, Real.mul_self_sqrt hp]
  have hrhs1 :
      (∑ z ∈ Aset, Real.sqrt (fairCoinDist.probOf z) ^ 2) =
        fairCoinDist.probEvent (fun z : Fin T → Bool => (T : ℝ) / 4 < Y z) := by
    unfold FinDist.probEvent
    apply Finset.sum_congr rfl
    intro z _
    exact Real.sq_sqrt (Finset.prod_nonneg fun t _ => fairCoinDist.nonneg (z t))
  have hrhs2 :
      (∑ z ∈ Aset, (Real.sqrt (fairCoinDist.probOf z) * Y z) ^ 2) ≤ 3 * (T : ℝ) ^ 2 := by
    have heq :
        (∑ z ∈ Aset, (Real.sqrt (fairCoinDist.probOf z) * Y z) ^ 2) =
          ∑ z ∈ Aset, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 4 := by
      apply Finset.sum_congr rfl
      intro z _
      have hp : 0 ≤ fairCoinDist.probOf z := Finset.prod_nonneg fun t _ => fairCoinDist.nonneg (z t)
      rw [mul_pow, Real.sq_sqrt hp]
      dsimp [Y]
      ring
    rw [heq]
    calc
      ∑ z ∈ Aset, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 4
          ≤ ∑ z : Fin T → Bool, fairCoinDist.probOf z * (∑ t, rademacherSign (z t)) ^ 4 :=
        Finset.sum_le_univ_sum_of_nonneg fun z =>
          mul_nonneg (Finset.prod_nonneg fun t _ => fairCoinDist.nonneg (z t)) (by positivity)
      _ = 3 * (T : ℝ) ^ 2 - 2 * (T : ℝ) := hm4
      _ ≤ 3 * (T : ℝ) ^ 2 := by linarith
  rw [hlhs_eq, hrhs1] at hcs
  have hsq_ge : (3 * (T : ℝ) / 4) ^ 2 ≤ (∑ z ∈ Aset, fairCoinDist.probOf z * Y z) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA_ge 2
  have hprob_nonneg : 0 ≤ fairCoinDist.probEvent (fun z : Fin T → Bool => (T : ℝ) / 4 < Y z) :=
    Finset.sum_nonneg fun z _ => Finset.prod_nonneg fun t _ => fairCoinDist.nonneg (z t)
  have hchain : (3 * (T : ℝ) / 4) ^ 2 ≤
      fairCoinDist.probEvent (fun z : Fin T → Bool => (T : ℝ) / 4 < Y z) * (3 * (T : ℝ) ^ 2) :=
    (hsq_ge.trans hcs).trans (mul_le_mul_of_nonneg_left hrhs2 hprob_nonneg)
  have hden : 0 < 3 * (T : ℝ) ^ 2 := by positivity
  have hdiv := (div_le_iff₀ hden).mpr hchain
  have hconst : (3 * (T : ℝ) / 4) ^ 2 / (3 * (T : ℝ) ^ 2) = 3 / 16 := by
    field_simp [hTpos.ne']
    ring
  rwa [hconst] at hdiv

/-- Computational-basis projector snapshots `|0⟩⟨0|` (`true`) and `|1⟩⟨1|` (`false`) for `N = 2`. -/
def qubitBasisSnap (b : Bool) : Operator 2 :=
  Matrix.diagonal fun i : Fin 2 =>
    if (b ∧ i = 0) ∨ (!b ∧ i = 1) then (1 : ℂ) else 0

/-- Scaled Pauli-`Z` observable `λ Z` on `Fin 2`. -/
def scaledPauliZ (lam : ℝ) : Operator 2 :=
  Matrix.diagonal fun i : Fin 2 => if i = 0 then (lam : ℂ) else -(lam : ℂ)

theorem scaledPauliZ_isHermitian (lam : ℝ) : (scaledPauliZ lam).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledPauliZ]

/-- Exact trace norm of `λ Z` (`0 ≤ λ`) is `2 λ`. -/
theorem scaledPauliZ_traceNorm {lam : ℝ} (hlam : 0 ≤ lam) :
    hermitianTraceNorm (scaledPauliZ lam) (scaledPauliZ_isHermitian lam) = 2 * lam := by
  let hH := scaledPauliZ_isHermitian lam
  -- Sum of absolute eigenvalues via `|Tr(H²)|` / direct 2×2 trace-and-det eigenvalue pairing:
  have hsum : ∑ i : Fin 2, hH.eigenvalues i = 0 := by
    have htr := hH.trace_eq_sum_eigenvalues
    have h0 : Matrix.trace (scaledPauliZ lam) = 0 := by
      simp [scaledPauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [h0] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hsq : ∑ i : Fin 2, (hH.eigenvalues i) ^ 2 = 2 * lam ^ 2 := by
    let H : HermitianMat (Fin 2) ℂ := ⟨scaledPauliZ lam, hH⟩
    have htr2 := H.trace_cfc_eq (fun x : ℝ => x ^ 2)
    have hpow : H.cfc (fun x : ℝ => x ^ 2) = H ^ 2 := HermitianMat.cfc_pow H (n := 2)
    rw [hpow, HermitianMat.trace_eq_re_trace, HermitianMat.mat_pow] at htr2
    have hmat2 : H.mat ^ 2 = Matrix.diagonal (fun _ : Fin 2 => ((lam ^ 2 : ℝ) : ℂ)) := by
      change (scaledPauliZ lam) ^ 2 = _
      rw [pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [scaledPauliZ, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
    rw [hmat2] at htr2
    have htr_val : RCLike.re (Matrix.trace (Matrix.diagonal fun _ : Fin 2 => ((lam ^ 2 : ℝ) : ℂ))) =
        2 * lam ^ 2 := by
      simp [Matrix.trace, Matrix.diag]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [htr_val] at htr2
    exact htr2.symm
  rw [Fin.sum_univ_two] at hsum hsq
  have heig0 : hH.eigenvalues 1 = -hH.eigenvalues 0 := by linarith
  rw [heig0] at hsq
  have habs0 : |hH.eigenvalues 0| = lam := by
    have hsq0 : (hH.eigenvalues 0) ^ 2 = lam ^ 2 := by linarith
    have habs_sq : |hH.eigenvalues 0| ^ 2 = lam ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (hH.eigenvalues 0)]
  unfold hermitianTraceNorm
  rw [Fin.sum_univ_two, heig0, abs_neg, habs0]
  ring

/-- Machine-checked Erratum `e001` counterexample to Corollary IV.1.2 / Eq. (34):
There exists a valid single-mode (`M = 1, k = 1, N = 2`) POVM shadow protocol for the maximally
mixed state `ρ = (1/2) I` (`∑ |c_α| = 1`, `ν₁² = 1/2`, `R = 1/2`), precision `ε = 1/2`,
confidence `1 - δ = 7/8` (`δ = 1/8`), Hermitian observable `O = 200 Z` (`‖O‖₁ = 400`), and
sample size `T` satisfying the printed Eq. (34) condition
`T ≥ (2 ‖O‖₁ N^(2k) ν₁^(2k) / ε²) (k log(2N) + log(L/δ))`,
yet the empirical shadow estimate violates the claimed `1 - δ` confidence guarantee:
`Pr(|Tr(O (σ_T - ρ))| ≤ ε) ≤ 13 / 16 < 7 / 8 = 1 - δ`. -/
theorem erratum_e001_eq34_counterexample :
    let ρ : Operator 2 := (1 / 2 : ℝ) • (1 : Operator 2)
    let O : Operator 2 := scaledPauliZ 200
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 8
    let ν₁ : ℝ := Real.sqrt (1 / 2)
    let T : ℕ := Nat.ceil (printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200)) ν₁ ε δ)
    (∀ b, (qubitBasisSnap b).PosSemidef) ∧
    (∑ b : Bool, qubitBasisSnap b) = 1 ∧
    (∀ b, (qubitBasisSnap b).IsHermitian) ∧
    (∑ b : Bool, fairCoinDist.prob b • qubitBasisSnap b) = ρ ∧
    ‖finiteMatrixSecond fairCoinDist qubitBasisSnap‖ ≤ ν₁ ^ 2 ∧
    0 < T ∧
    printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200)) ν₁ ε δ ≤ (T : ℝ) ∧
    fairCoinDist.probEvent (fun z : Fin T → Bool =>
      ‖Matrix.trace (O * (shadowAverage qubitBasisSnap z - ρ))‖ ≤ ε) < 1 - δ := by
  intro ρ O ε δ ν₁ T
  have hO_tr : hermitianTraceNorm O (scaledPauliZ_isHermitian 200) = 400 := by
    dsimp only [O]
    rw [scaledPauliZ_traceNorm (lam := 200) (by norm_num)]
    norm_num
  have hν_sq : ν₁ ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsnap_psd : ∀ b, (qubitBasisSnap b).PosSemidef := by
    intro b
    unfold qubitBasisSnap
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases b <;> fin_cases i <;> simp
  have hsnap_sum : (∑ b : Bool, qubitBasisSnap b) = 1 := by
    rw [Fintype.sum_bool]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubitBasisSnap]
  have hsnap_herm : ∀ b, (qubitBasisSnap b).IsHermitian := fun b => (hsnap_psd b).1
  have hsnap_mean : (∑ b : Bool, fairCoinDist.prob b • qubitBasisSnap b) = ρ := by
    rw [Fintype.sum_bool]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fairCoinDist, qubitBasisSnap, ρ, Complex.real_smul]
  have hsnap_sec : ‖finiteMatrixSecond fairCoinDist qubitBasisSnap‖ ≤ ν₁ ^ 2 := by
    have heq : finiteMatrixSecond fairCoinDist qubitBasisSnap =
        Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
      unfold finiteMatrixSecond
      rw [Fintype.sum_bool]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [fairCoinDist, qubitBasisSnap, pow_two, Complex.real_smul]
    rw [heq, Matrix.l2_opNorm_diagonal, hν_sq]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    simp
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have hexp_ge : (2 : ℝ) < Real.exp (7 / 10) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_ge
  have hlog_eq : (1 : ℝ) * Real.log (2 * (2 : ℝ)) + Real.log ((1 : ℝ) / (1 / 8)) =
      5 * Real.log 2 := by
    have h4 : (2 * (2 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h8 : (1 : ℝ) / (1 / 8) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [one_mul, h4, h8, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hbudget_val :
      printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200)) ν₁ ε δ =
        32000 * Real.log 2 := by
    unfold printedEq34Budget
    rw [hO_tr]
    dsimp [ε, δ]
    have hν2 : ν₁ ^ (2 * 1) = 1 / 2 := by simpa using hν_sq
    rw [hν2]
    push_cast
    rw [hlog_eq]
    ring
  have hbudget_pos :
      0 < printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200)) ν₁ ε δ := by
    rw [hbudget_val]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hT_pos : 0 < T := Nat.ceil_pos.mpr hbudget_pos
  have hT_ge : printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200)) ν₁ ε δ ≤
      (T : ℝ) := Nat.le_ceil _
  have hT_lt : (T : ℝ) < 40000 := by
    have hceil_lt : (T : ℝ) <
        printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200)) ν₁ ε δ + 1 :=
      Nat.ceil_lt_add_one hbudget_pos.le
    rw [hbudget_val] at hceil_lt
    linarith
  have htr_snap : ∀ b : Bool,
      Matrix.trace (O * (qubitBasisSnap b - ρ)) = ((200 * rademacherSign b : ℝ) : ℂ) := by
    intro b
    fin_cases b <;>
      simp [O, scaledPauliZ, qubitBasisSnap, ρ, rademacherSign, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;>
      norm_num
  have htr_avg : ∀ z : Fin T → Bool,
      Matrix.trace (O * (shadowAverage qubitBasisSnap z - ρ)) =
        (((200 / (T : ℝ)) * ∑ t, rademacherSign (z t) : ℝ) : ℂ) := by
    intro z
    have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
    have hsub : shadowAverage qubitBasisSnap z - ρ =
        ((T : ℝ)⁻¹ : ℝ) • ∑ t, (qubitBasisSnap (z t) - ρ) := by
      simp only [shadowAverage, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hTne, one_smul]
    rw [hsub, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
    simp_rw [htr_snap]
    rw [← Complex.ofReal_sum, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    rw [← Finset.mul_sum]
    ring
  have hpz := rademacher_sum_paley_zygmund hT_pos
  have hfail_ge :
      (3 / 16 : ℝ) ≤ fairCoinDist.probEvent (fun z : Fin T → Bool =>
        ε < ‖Matrix.trace (O * (shadowAverage qubitBasisSnap z - ρ))‖) := by
    refine hpz.trans (probEvent_mono fairCoinDist fun z hz => ?_)
    rw [htr_avg z, Complex.norm_real, Real.norm_eq_abs]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hsq_gt : ε ^ 2 < ((200 / (T : ℝ)) * ∑ t, rademacherSign (z t)) ^ 2 := by
      rw [mul_pow, div_pow]
      have hmul : (200 ^ 2 / (T : ℝ) ^ 2) * ((T : ℝ) / 4) <
          (200 ^ 2 / (T : ℝ) ^ 2) * (∑ t, rademacherSign (z t)) ^ 2 :=
        mul_lt_mul_of_pos_left hz (by positivity)
      have hsimp : (200 ^ 2 / (T : ℝ) ^ 2) * ((T : ℝ) / 4) = 10000 / (T : ℝ) := by
        field_simp [hTpos.ne']
        ring
      rw [hsimp] at hmul
      have hquarter : ε ^ 2 < 10000 / (T : ℝ) := by
        dsimp [ε]
        rw [lt_div_iff₀ hTpos]
        linarith
      rw [div_pow]
      linarith
    have habs_sq : |200 / (T : ℝ) * ∑ t, rademacherSign (z t)| ^ 2 =
        (200 / (T : ℝ) * ∑ t, rademacherSign (z t)) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (200 / (T : ℝ) * ∑ t, rademacherSign (z t))]
  have hcompl := probEvent_compl fairCoinDist (fun z : Fin T → Bool =>
    ε < ‖Matrix.trace (O * (shadowAverage qubitBasisSnap z - ρ))‖)
  have hle_good :
      fairCoinDist.probEvent (fun z : Fin T → Bool =>
        ‖Matrix.trace (O * (shadowAverage qubitBasisSnap z - ρ))‖ ≤ ε) ≤
      fairCoinDist.probEvent (fun z : Fin T → Bool =>
        ¬ (ε < ‖Matrix.trace (O * (shadowAverage qubitBasisSnap z - ρ))‖)) :=
    probEvent_mono fairCoinDist fun _ hz => not_lt.mpr hz
  refine ⟨hsnap_psd, hsnap_sum, hsnap_herm, hsnap_mean, hsnap_sec, hT_pos, hT_ge, ?_⟩
  dsimp only [δ]
  linarith

end

end QatlibClassicalShadows.Papers.CvShadowPrec22.MultimodeAndLocalBounds
