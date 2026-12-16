/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ProjectedCS25.ProjectionError
public import QatlibClassicalShadows.Papers.ProjectedCS25.SourceStatements
public import QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restricted Frobenius norm, ε-net reduction, Bernstein concentration, and Theorems 1–2

This module formalizes Section III (Eqs. (6)–(10), Theorems 1–2), Appendix B (Eqs. (B1)–(B10)),
and Appendix E Lemma 1 (Eq. (E1)) of Qin, Lukens, Kirby, and Zhu, *Enhancing Quantum State
Reconstruction with Structured Classical Shadows* (`arXiv:2501.03144v2`), directly importing and
extending `Qatlib.Papers.ProjectedCS25.ProjectionError` and `SourceStatements`.

* Proves the convex variational inequality giving exact factor-1 Eq. (B2)
  `‖ρ_PCS - ρ⋆‖_F ≤ ‖ρ_CS - ρ⋆‖_{F, X̂}` for every convex target set `X` (such as `X_simplex`),
  the universal factor-2 bound `‖ρ_PCS - ρ⋆‖_F ≤ 2 ‖ρ_CS - ρ⋆‖_{F, X̂}` valid for every
  (possibly nonconvex) target set `X`, and an explicit 2-state counterexample witness showing that
  factor-1 Eq. (B2) fails for nonconvex `X` (Erratum `e001`).
* Proves the `ε`-net factor-`(1 - ε)⁻¹` reduction (Eqs. (B3)–(B4), specializing to factor `2` at
  `ε = 1/2`), Appendix E Lemma 1 (classical Bernstein inequality from raw moment bounds, Eq. (E1)),
  the Eq. (B6)–(B7) algebraic moment bounds `(d + 1)^a / C(d + a - 1, a) · 2^a ≤ 6 · 2^(a - 2) a!`
  and Eq. (B8) `2 exp(-M t² / 28)` tail, the net union bound Eq. (B9) `2 |N_{1/2}| exp(-M t² / 112)`,
  Theorem 1 (Eq. (8)), and Theorem 2 (Eq. (10)) under restricted-norm `α`-quasi-optimality
  (along with an explicit boundary witness showing why ambient Eq. (9) alone cannot suppress
  noise orthogonal to `span(X)`).
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace QatlibClassicalShadows.Papers.ProjectedCS25.RestrictedNetConcentration

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ProjectedCS25.ProjectionError
open Qatlib.Papers.ProjectedCS25.SourceStatements
open QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
open scoped BigOperators ComplexOrder Classical

noncomputable section

/-! ### Part 1: Bridge to upstream `ProjectionError` and restricted Frobenius norm (Eqs. (6)–(7), (B1)–(B2)) -/

/-- Direct reuse bridge to locked upstream `Qatlib.Papers.ProjectedCS25.SourceStatements.ProjectionTwiceLaw`. -/
theorem upstream_projection_twice_bridge : ProjectionTwiceLaw :=
  projection_error_twice_exact

/-- Frobenius nearest-point projection predicate `P_X(ρ_CS) = argmin_{ρ ∈ X} ‖ρ - ρ_CS‖_F` (Eq. (6)). -/
def IsFrobProjection {d : ℕ} (X : Set (Operator d)) (P : Operator d → Operator d) : Prop :=
  ∀ A : Operator d, P A ∈ X ∧ ∀ Y ∈ X, frobNorm (P A - A) ≤ frobNorm (Y - A)

/-- Normalized difference-direction set `X̂` (Eq. (7)): unit-Frobenius directions
`(ρ₁ - ρ₂) / ‖ρ₁ - ρ₂‖_F` for distinct `ρ₁, ρ₂ ∈ X`, plus `0`. -/
def normalizedDiffSet {d : ℕ} (X : Set (Operator d)) : Set (Operator d) :=
  { Z : Operator d |
      Z = 0 ∨ ∃ ρ₁ ∈ X, ∃ ρ₂ ∈ X, ρ₁ ≠ ρ₂ ∧ Z = ((frobNorm (ρ₁ - ρ₂))⁻¹ : ℝ) • (ρ₁ - ρ₂) }

theorem mem_normalizedDiffSet_unit {d : ℕ} {X : Set (Operator d)} {ρ₁ ρ₂ : Operator d}
    (h1 : ρ₁ ∈ X) (h2 : ρ₂ ∈ X) (hne : ρ₁ ≠ ρ₂) :
    ((frobNorm (ρ₁ - ρ₂))⁻¹ : ℝ) • (ρ₁ - ρ₂) ∈ normalizedDiffSet X :=
  Or.inr ⟨ρ₁, h1, ρ₂, h2, hne, rfl⟩

theorem frobNorm_le_one_of_mem_normalizedDiffSet {d : ℕ} {X : Set (Operator d)}
    {Z : Operator d} (hZ : Z ∈ normalizedDiffSet X) :
    frobNorm Z ≤ 1 := by
  rcases hZ with rfl | ⟨ρ₁, _, ρ₂, _, hne, rfl⟩
  · simp [frobNorm_zero]
  · have hpos : 0 < frobNorm (ρ₁ - ρ₂) := by
      have hne0 : frobNorm (ρ₁ - ρ₂) ≠ 0 := by
        intro h
        exact hne (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h))
      exact lt_of_le_of_ne (frobNorm_nonneg _) hne0.symm
    rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Restricted Frobenius norm `‖A‖_{F, S} = sup_{Z ∈ S} Re⟨A, Z⟩` (Appendix B Eq. (B1)). -/
def restrictedFrobNorm {d : ℕ} (S : Set (Operator d)) (A : Operator d) : ℝ :=
  sSup ((fun Z => (hsInner A Z).re) '' S)

theorem restrictedFrobNorm_bddAbove {d : ℕ} {S : Set (Operator d)}
    (hS : ∀ Z ∈ S, frobNorm Z ≤ 1) (A : Operator d) :
    BddAbove ((fun Z => (hsInner A Z).re) '' S) := by
  refine ⟨frobNorm A, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  calc
    (hsInner A Z).re ≤ |(hsInner A Z).re| := le_abs_self _
    _ ≤ frobNorm A * frobNorm Z := re_hsInner_le_frobNorm A Z
    _ ≤ frobNorm A * 1 := mul_le_mul_of_nonneg_left (hS Z hZ) (frobNorm_nonneg A)
    _ = frobNorm A := mul_one _

theorem le_restrictedFrobNorm {d : ℕ} {S : Set (Operator d)}
    (hS : ∀ Z ∈ S, frobNorm Z ≤ 1) (A : Operator d) {Z : Operator d} (hZ : Z ∈ S) :
    (hsInner A Z).re ≤ restrictedFrobNorm S A :=
  le_csSup (restrictedFrobNorm_bddAbove hS A) ⟨Z, hZ, rfl⟩

theorem restrictedFrobNorm_nonneg {d : ℕ} {S : Set (Operator d)}
    (h0 : (0 : Operator d) ∈ S) (hS : ∀ Z ∈ S, frobNorm Z ≤ 1) (A : Operator d) :
    0 ≤ restrictedFrobNorm S A := by
  have h := le_restrictedFrobNorm hS A h0
  simpa [hsInner] using h

/-- Equation (B1): for any `ρ₁, ρ₂ ∈ X`, `‖ρ₁ - ρ₂‖_F = ‖ρ₁ - ρ₂‖_{F, X̂}`. -/
theorem frobNorm_eq_restrictedFrobNorm_diff {d : ℕ} {X : Set (Operator d)}
    {ρ₁ ρ₂ : Operator d} (h1 : ρ₁ ∈ X) (h2 : ρ₂ ∈ X) :
    frobNorm (ρ₁ - ρ₂) = restrictedFrobNorm (normalizedDiffSet X) (ρ₁ - ρ₂) := by
  have hbound : ∀ Z ∈ normalizedDiffSet X, frobNorm Z ≤ 1 := fun _ hZ =>
    frobNorm_le_one_of_mem_normalizedDiffSet hZ
  apply le_antisymm
  · by_cases hEq : ρ₁ = ρ₂
    · subst hEq
      simp only [sub_self, frobNorm_zero]
      exact restrictedFrobNorm_nonneg (Or.inl rfl) hbound 0
    · have hpos : 0 < frobNorm (ρ₁ - ρ₂) := by
        have hne0 : frobNorm (ρ₁ - ρ₂) ≠ 0 := fun h =>
          hEq (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h))
        exact lt_of_le_of_ne (frobNorm_nonneg _) hne0.symm
      let Z := ((frobNorm (ρ₁ - ρ₂))⁻¹ : ℝ) • (ρ₁ - ρ₂)
      have hZ : Z ∈ normalizedDiffSet X := mem_normalizedDiffSet_unit h1 h2 hEq
      have hval : (hsInner (ρ₁ - ρ₂) Z).re = frobNorm (ρ₁ - ρ₂) := by
        dsimp [Z]
        rw [hsInner_real_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        change (frobNorm (ρ₁ - ρ₂))⁻¹ * frobNormSq (ρ₁ - ρ₂) = frobNorm (ρ₁ - ρ₂)
        rw [← frobNorm_sq, pow_two]
        field_simp [hpos.ne']
      rw [← hval]
      exact le_restrictedFrobNorm hbound (ρ₁ - ρ₂) hZ
  · apply csSup_le
    · exact ⟨0, 0, Or.inl rfl, by simp [hsInner]⟩
    · rintro _ ⟨Z, hZ, rfl⟩
      calc
        (hsInner (ρ₁ - ρ₂) Z).re ≤ |(hsInner (ρ₁ - ρ₂) Z).re| := le_abs_self _
        _ ≤ frobNorm (ρ₁ - ρ₂) * frobNorm Z := re_hsInner_le_frobNorm _ _
        _ ≤ frobNorm (ρ₁ - ρ₂) * 1 := mul_le_mul_of_nonneg_left (hbound Z hZ) (frobNorm_nonneg _)
        _ = frobNorm (ρ₁ - ρ₂) := mul_one _

/-- Convex variational inequality for Frobenius projection onto a convex set `X`:
`Re⟨A - P A, Y - P A⟩ ≤ 0` for every `Y ∈ X`. -/
theorem convex_frobProjection_variational {d : ℕ} {X : Set (Operator d)} {P : Operator d → Operator d}
    (hconv : Convex ℝ X) (hP : IsFrobProjection X P) (A : Operator d) {Y : Operator d} (hY : Y ∈ X) :
    (hsInner (A - P A) (Y - P A)).re ≤ 0 := by
  have hPA : P A ∈ X := (hP A).1
  by_contra hpos
  push Not at hpos
  let u : Operator d := P A - A
  let v : Operator d := Y - P A
  have huv_neg : (hsInner u v).re < 0 := by
    have hneg : hsInner u v = -hsInner (A - P A) (Y - P A) := by
      dsimp [u, v]
      have : P A - A = -(A - P A) := by abel
      rw [this, hsInner, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]
      rfl
    rw [hneg, Complex.neg_re]
    linarith
  have hv_pos : 0 < frobNormSq v := by
    by_contra h0
    have hv0 : frobNormSq v = 0 := le_antisymm (not_lt.mp h0) (frobNormSq_nonneg v)
    have hv_eq : v = 0 := (frobNormSq_eq_zero_iff v).mp hv0
    rw [hv_eq] at huv_neg
    simp [hsInner] at huv_neg
  let t : ℝ := min (1 / 2) (-(hsInner u v).re / frobNormSq v)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hv_pos)
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_le_opt : t ≤ -(hsInner u v).re / frobNormSq v := min_le_right _ _
  have hmem : (1 - t) • P A + t • Y ∈ X := hconv hPA hY (by linarith) ht_pos.le (by ring)
  have hopt := (hP A).2 _ hmem
  have hsq_opt : frobNormSq (P A - A) ≤ frobNormSq ((1 - t) • P A + t • Y - A) := by
    rw [← frobNorm_sq, ← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) hopt 2
  have hdecomp : (1 - t) • P A + t • Y - A = u + t • v := by
    dsimp [u, v]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [hdecomp, frobNormSq_add, frobNormSq_smul, hsInner_real_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsq_opt
  have hquad_neg : 2 * (t * (hsInner u v).re) + t ^ 2 * frobNormSq v < 0 := by
    have h1 : t * frobNormSq v ≤ -(hsInner u v).re := (le_div_iff₀ hv_pos).mp ht_le_opt
    have h2 : t ^ 2 * frobNormSq v ≤ t * (-(hsInner u v).re) := by
      have := mul_le_mul_of_nonneg_left h1 ht_pos.le
      linarith [show t * (t * frobNormSq v) = t ^ 2 * frobNormSq v by ring]
    nlinarith
  dsimp [u] at hquad_neg
  linarith

/-- Exact factor-1 Appendix B Eq. (B2) for every **convex** target set `X` (e.g. `X_simplex`):
`‖P_X(A) - ρ⋆‖_F ≤ ‖A - ρ⋆‖_{F, X̂}` and nonexpansiveness `‖P_X(A) - ρ⋆‖_F ≤ ‖A - ρ⋆‖_F`. -/
theorem convex_projection_restricted_le {d : ℕ} {X : Set (Operator d)} {P : Operator d → Operator d}
    (hconv : Convex ℝ X) (hP : IsFrobProjection X P) (A : Operator d) {ρ : Operator d} (hρ : ρ ∈ X) :
    frobNorm (P A - ρ) ≤ restrictedFrobNorm (normalizedDiffSet X) (A - ρ) ∧
    frobNorm (P A - ρ) ≤ frobNorm (A - ρ) := by
  have hPA : P A ∈ X := (hP A).1
  have hvar := convex_frobProjection_variational hconv hP A hρ
  have hsq_le : frobNormSq (P A - ρ) ≤ (hsInner (A - ρ) (P A - ρ)).re := by
    have hsplit : hsInner (A - P A) (ρ - P A) =
        -(hsInner (A - ρ) (P A - ρ)) + hsInner (P A - ρ) (P A - ρ) := by
      have h1 : A - P A = (A - ρ) - (P A - ρ) := by abel
      have h2 : ρ - P A = -(P A - ρ) := by abel
      have hneg_r : ∀ X Y : Operator d, hsInner X (-Y) = -hsInner X Y := fun X Y => by
        simp [hsInner]
      rw [h1, h2, hsInner_sub_left, hneg_r, hneg_r]
      ring
    have hre := congrArg Complex.re hsplit
    simp only [Complex.add_re, Complex.neg_re] at hre
    change (hsInner (A - P A) (ρ - P A)).re =
      -(hsInner (A - ρ) (P A - ρ)).re + frobNormSq (P A - ρ) at hre
    linarith
  have hbound : ∀ Z ∈ normalizedDiffSet X, frobNorm Z ≤ 1 := fun _ hZ =>
    frobNorm_le_one_of_mem_normalizedDiffSet hZ
  constructor
  · by_cases hEq : P A = ρ
    · rw [hEq, sub_self, frobNorm_zero]
      exact restrictedFrobNorm_nonneg (Or.inl rfl) hbound (A - ρ)
    · have hpos : 0 < frobNorm (P A - ρ) := by
        have hne0 : frobNorm (P A - ρ) ≠ 0 := fun h =>
          hEq (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h))
        exact lt_of_le_of_ne (frobNorm_nonneg _) hne0.symm
      let Z := ((frobNorm (P A - ρ))⁻¹ : ℝ) • (P A - ρ)
      have hZ : Z ∈ normalizedDiffSet X := mem_normalizedDiffSet_unit hPA hρ hEq
      have hsup := le_restrictedFrobNorm hbound (A - ρ) hZ
      have hZ_re : (hsInner (A - ρ) Z).re = (frobNorm (P A - ρ))⁻¹ * (hsInner (A - ρ) (P A - ρ)).re := by
        dsimp [Z]
        rw [hsInner_real_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hZ_re] at hsup
      have hmul := mul_le_mul_of_nonneg_left hsup hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      have hsq : frobNorm (P A - ρ) * frobNorm (P A - ρ) ≤
          frobNorm (P A - ρ) * restrictedFrobNorm (normalizedDiffSet X) (A - ρ) := by
        rw [← pow_two, frobNorm_sq]
        exact hsq_le.trans hmul
      exact le_of_mul_le_mul_left hsq hpos
  · by_cases hEq : P A = ρ
    · rw [hEq, sub_self, frobNorm_zero]
      exact frobNorm_nonneg _
    · have hpos : 0 < frobNorm (P A - ρ) := by
        have hne0 : frobNorm (P A - ρ) ≠ 0 := fun h =>
          hEq (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h))
        exact lt_of_le_of_ne (frobNorm_nonneg _) hne0.symm
      have hcs : (hsInner (A - ρ) (P A - ρ)).re ≤ frobNorm (A - ρ) * frobNorm (P A - ρ) :=
        (le_abs_self _).trans (re_hsInner_le_frobNorm _ _)
      have hsq : frobNorm (P A - ρ) * frobNorm (P A - ρ) ≤
          frobNorm (A - ρ) * frobNorm (P A - ρ) := by
        rw [← pow_two, frobNorm_sq]
        exact hsq_le.trans hcs
      exact le_of_mul_le_mul_right hsq hpos

/-- Universal Appendix B Eq. (B2) valid for **every** (possibly nonconvex) target set `X`:
`‖P_X(A) - ρ⋆‖_F ≤ 2 ‖A - ρ⋆‖_{F, X̂}`. -/
theorem general_projection_restricted_le {d : ℕ} {X : Set (Operator d)} {P : Operator d → Operator d}
    (hP : IsFrobProjection X P) (A : Operator d) {ρ : Operator d} (hρ : ρ ∈ X) :
    frobNorm (P A - ρ) ≤ 2 * restrictedFrobNorm (normalizedDiffSet X) (A - ρ) := by
  have hPA : P A ∈ X := (hP A).1
  have hbound : ∀ Z ∈ normalizedDiffSet X, frobNorm Z ≤ 1 := fun _ hZ =>
    frobNorm_le_one_of_mem_normalizedDiffSet hZ
  by_cases hEq : P A = ρ
  · rw [hEq, sub_self, frobNorm_zero]
    have := restrictedFrobNorm_nonneg (Or.inl rfl) hbound (A - ρ)
    linarith
  · have hpos : 0 < frobNorm (P A - ρ) := by
      have hne0 : frobNorm (P A - ρ) ≠ 0 := fun h =>
        hEq (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h))
      exact lt_of_le_of_ne (frobNorm_nonneg _) hne0.symm
    have hopt := (hP A).2 ρ hρ
    have hsq_opt : frobNormSq (P A - A) ≤ frobNormSq (ρ - A) := by
      rw [← frobNorm_sq, ← frobNorm_sq]
      exact pow_le_pow_left₀ (frobNorm_nonneg _) hopt 2
    have hsub1 : P A - A = (P A - ρ) - (A - ρ) := by abel
    have hsub2 : frobNormSq (ρ - A) = frobNormSq (A - ρ) := by
      rw [← frobNormSq_neg, neg_sub]
    rw [hsub1, frobNormSq_sub, hsub2] at hsq_opt
    have hsym : (hsInner (P A - ρ) (A - ρ)).re = (hsInner (A - ρ) (P A - ρ)).re := by
      rw [← hsInner_conj_symm (A - ρ) (P A - ρ), Complex.star_def, Complex.conj_re]
    have hsq_le : frobNormSq (P A - ρ) ≤ 2 * (hsInner (A - ρ) (P A - ρ)).re := by linarith
    let Z := ((frobNorm (P A - ρ))⁻¹ : ℝ) • (P A - ρ)
    have hZ : Z ∈ normalizedDiffSet X := mem_normalizedDiffSet_unit hPA hρ hEq
    have hsup := le_restrictedFrobNorm hbound (A - ρ) hZ
    have hZ_re : (hsInner (A - ρ) Z).re = (frobNorm (P A - ρ))⁻¹ * (hsInner (A - ρ) (P A - ρ)).re := by
      dsimp [Z]
      rw [hsInner_real_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hZ_re] at hsup
    have hmul := mul_le_mul_of_nonneg_left hsup hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    have hsq : frobNorm (P A - ρ) * frobNorm (P A - ρ) ≤
        frobNorm (P A - ρ) * (2 * restrictedFrobNorm (normalizedDiffSet X) (A - ρ)) := by
      rw [← pow_two, frobNorm_sq]
      linarith
    exact le_of_mul_le_mul_left hsq hpos

/-- Boundary witness / Erratum on Eq. (B2) for nonconvex `X`: on the 2-state physical subset
`X = {|0⟩⟨0|, |1⟩⟨1|}` with `ρ⋆ = |0⟩⟨0|` and `A = (2/5)|0⟩⟨0| + (3/5)|1⟩⟨1|`, the exact
Frobenius nearest point is `P_X(A) = |1⟩⟨1|`, giving
`‖P_X(A) - ρ⋆‖_F = √2 > (3/5) √2 = ‖A - ρ⋆‖_{F, X̂}`. Thus factor-1 nonexpansiveness in Eq. (B2)
fails for nonconvex `X` (and requires the universal factor-2 bound of
`general_projection_restricted_le`). -/
theorem nonconvex_eqB2_factor_one_counterexample :
    let e0 : Operator 2 := Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0
    let e1 : Operator 2 := Matrix.diagonal fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0
    let X : Set (Operator 2) := {e0, e1}
    let A : Operator 2 := (2 / 5 : ℝ) • e0 + (3 / 5 : ℝ) • e1
    e0 ∈ X ∧ e1 ∈ X ∧
    (∀ Y ∈ X, frobNorm (e1 - A) ≤ frobNorm (Y - A)) ∧
    restrictedFrobNorm (normalizedDiffSet X) (A - e0) < frobNorm (e1 - e0) := by
  intro e0 e1 X A
  have he0 : e0 ∈ X := Set.mem_insert e0 {e1}
  have he1 : e1 ∈ X := Set.mem_insert_of_mem e0 (Set.mem_singleton e1)
  have hf_diff : frobNormSq (e1 - e0) = 2 := by
    rw [frobNormSq_eq_sum_normSq]
    simp [e0, e1, Fin.sum_univ_two]
    norm_num
  have hf_e1_A : frobNormSq (e1 - A) = 8 / 25 := by
    rw [frobNormSq_eq_sum_normSq]
    simp [e0, e1, A, Fin.sum_univ_two, Complex.real_smul]
    norm_num
  have hf_e0_A : frobNormSq (e0 - A) = 18 / 25 := by
    rw [frobNormSq_eq_sum_normSq]
    simp [e0, e1, A, Fin.sum_univ_two, Complex.real_smul]
    norm_num
  have hopt : ∀ Y ∈ X, frobNorm (e1 - A) ≤ frobNorm (Y - A) := by
    intro Y hY
    rcases hY with rfl | rfl
    · unfold frobNorm
      rw [hf_e1_A, hf_e0_A]
      exact Real.sqrt_le_sqrt (by norm_num)
    · exact le_rfl
  have hA_diff : A - e0 = (3 / 5 : ℝ) • (e1 - e0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, e0, e1, Complex.real_smul]
    norm_num
  have hsup_le : restrictedFrobNorm (normalizedDiffSet X) (A - e0) ≤ (3 / 5 : ℝ) * Real.sqrt 2 := by
    apply csSup_le
    · exact ⟨0, 0, Or.inl rfl, by simp [hsInner]⟩
    · rintro _ ⟨Z, hZ, rfl⟩
      have hZ1 : frobNorm Z ≤ 1 := frobNorm_le_one_of_mem_normalizedDiffSet hZ
      have hfA0 : frobNorm (A - e0) = (3 / 5 : ℝ) * Real.sqrt 2 := by
        rw [hA_diff, frobNorm_smul, abs_of_pos (by norm_num), frobNorm, hf_diff]
      calc
        (hsInner (A - e0) Z).re ≤ |(hsInner (A - e0) Z).re| := le_abs_self _
        _ ≤ frobNorm (A - e0) * frobNorm Z := re_hsInner_le_frobNorm _ _
        _ ≤ frobNorm (A - e0) * 1 := mul_le_mul_of_nonneg_left hZ1 (frobNorm_nonneg _)
        _ = (3 / 5 : ℝ) * Real.sqrt 2 := by rw [mul_one, hfA0]
  have hfe10 : frobNorm (e1 - e0) = Real.sqrt 2 := by
    rw [frobNorm, hf_diff]
  refine ⟨he0, he1, hopt, ?_⟩
  rw [hfe10]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### Part 2: `ε`-net factor-`(1 - ε)⁻¹` reduction (Appendix B Eqs. (B3)–(B4)) -/

/-- Equation (B3)–(B4) `ε`-net reduction for any balanced scaling-closed direction set `S`:
if `N_ε` is a finite `ε`-net of `S` (`0 ≤ ε < 1`) such that every nonzero residual
`Z - Z'` (`Z ∈ S, Z' ∈ N_ε`) normalized to unit Frobenius norm lies back in `S`, then
`‖A‖_{F, S} ≤ (1 - ε)⁻¹ * max_{Z' ∈ N_ε} Re⟨A, Z'⟩` (factor `2` at `ε = 1/2`). -/
theorem eps_net_restricted_norm_le {d : ℕ} {S : Set (Operator d)}
    (h0 : (0 : Operator d) ∈ S) (hS : ∀ Z ∈ S, frobNorm Z ≤ 1)
    {N_eps : Finset (Operator d)} (hN_nonempty : N_eps.Nonempty)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcover : ∀ Z ∈ S, ∃ Z' ∈ N_eps, frobNorm (Z - Z') ≤ ε)
    (hcone : ∀ Z ∈ S, ∀ Z' ∈ N_eps, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ S)
    (A : Operator d) :
    restrictedFrobNorm S A ≤
      (1 - ε)⁻¹ * N_eps.sup' hN_nonempty (fun Z' => (hsInner A Z').re) := by
  let M_net : ℝ := N_eps.sup' hN_nonempty (fun Z' => (hsInner A Z').re)
  have hstep : restrictedFrobNorm S A ≤ M_net + ε * restrictedFrobNorm S A := by
    apply csSup_le
    · exact ⟨0, 0, h0, by simp [hsInner]⟩
    · rintro _ ⟨Z, hZ, rfl⟩
      obtain ⟨Z', hZ', hdist⟩ := hcover Z hZ
      have hdecomp : (hsInner A Z).re = (hsInner A Z').re + (hsInner A (Z - Z')).re := by
        have : Z = Z' + (Z - Z') := by abel
        conv_lhs => rw [this]
        rw [hsInner_add_right, Complex.add_re]
      have hnet : (hsInner A Z').re ≤ M_net :=
        Finset.le_sup' (f := fun W => (hsInner A W).re) hZ'
      have hres : (hsInner A (Z - Z')).re ≤ ε * restrictedFrobNorm S A := by
        by_cases hEq : Z = Z'
        · subst hEq
          simp only [sub_self, hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
          exact mul_nonneg hε0 (restrictedFrobNorm_nonneg h0 hS A)
        · have hpos : 0 < frobNorm (Z - Z') := by
            have hne0 : frobNorm (Z - Z') ≠ 0 := fun h =>
              hEq (sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h))
            exact lt_of_le_of_ne (frobNorm_nonneg _) hne0.symm
          have hmem : ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ S := hcone Z hZ Z' hZ' hEq
          have hle := le_restrictedFrobNorm hS A hmem
          rw [hsInner_real_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero] at hle
          have hmul := mul_le_mul_of_nonneg_left hle hpos.le
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
          exact hmul.trans (mul_le_mul_of_nonneg_right hdist (restrictedFrobNorm_nonneg h0 hS A))
      linarith
  have h1m : 0 < 1 - ε := by linarith
  have hprod : (1 - ε) * restrictedFrobNorm S A ≤ M_net := by linarith
  calc
    restrictedFrobNorm S A = (1 - ε)⁻¹ * ((1 - ε) * restrictedFrobNorm S A) := by
      field_simp [h1m.ne']
    _ ≤ (1 - ε)⁻¹ * M_net := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr h1m.le)

/-- Exact Eq. (B4) specialization at `ε = 1/2`:
`‖A‖_{F, S} ≤ 2 * max_{Z' ∈ N_{1/2}} Re⟨A, Z'⟩`. -/
theorem half_net_restricted_norm_le {d : ℕ} {S : Set (Operator d)}
    (h0 : (0 : Operator d) ∈ S) (hS : ∀ Z ∈ S, frobNorm Z ≤ 1)
    {N_half : Finset (Operator d)} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ S, ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ S, ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ S)
    (A : Operator d) :
    restrictedFrobNorm S A ≤
      2 * N_half.sup' hN_nonempty (fun Z' => (hsInner A Z').re) := by
  have h := eps_net_restricted_norm_le h0 hS hN_nonempty (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    hcover hcone A
  norm_num at h
  exact h

/-! ### Part 3: Appendix E Lemma 1 (Bernstein inequality from raw moments, Eq. (E1)) -/

/-- One-draw scalar MGF bound under Bernstein's moment condition `𝔼[|s|^k] ≤ k! R^(k-2) σ² / 2`
for all `k ≥ 2` and `𝔼[s] = 0`. -/
theorem bernstein_moment_mgf_le {Ω : Type} [Fintype Ω] (p : FinDist Ω) (s : Ω → ℝ)
    {R σsq θ : ℝ} (hR : 0 < R) (hσ : 0 < σsq) (hθ : 0 ≤ θ) (hθR : θ * R < 1)
    (hmean : ∑ o, p.prob o * s o = 0)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |s o| ^ k ≤ (k.factorial : ℝ) * R ^ (k - 2) * σsq / 2) :
    ∑ o, p.prob o * Real.exp (θ * s o) ≤
      Real.exp (θ ^ 2 * σsq / (2 * (1 - θ * R))) := by
  have hexp_each : ∀ o : Ω,
      HasSum (fun k : ℕ => p.prob o * ((θ * s o) ^ k / (k.factorial : ℝ)))
        (p.prob o * Real.exp (θ * s o)) := by
    intro o
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (θ * s o)).mul_left (p.prob o)
  have hexp_sum :
      HasSum (fun k : ℕ => ∑ o : Ω, p.prob o * ((θ * s o) ^ k / (k.factorial : ℝ)))
        (∑ o : Ω, p.prob o * Real.exp (θ * s o)) :=
    hasSum_sum fun o _ => hexp_each o
  have hshift :
      HasSum (fun m : ℕ => ∑ o : Ω, p.prob o * ((θ * s o) ^ (m + 2) / ((m + 2).factorial : ℝ)))
        ((∑ o : Ω, p.prob o * Real.exp (θ * s o)) - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hexp_sum
    have h01 :
        ∑ k ∈ Finset.range 2, ∑ o : Ω, p.prob o * ((θ * s o) ^ k / (k.factorial : ℝ)) = 1 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, p.sum_one,
        pow_one, Nat.factorial_one]
      have h1 : ∑ o : Ω, p.prob o * (θ * s o) = θ * ∑ o : Ω, p.prob o * s o := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
      rw [h1, hmean, mul_zero, add_zero]
    rwa [h01] at h
  have hgeom :
      HasSum (fun m : ℕ => (θ ^ 2 * σsq / 2) * (θ * R) ^ m)
        ((θ ^ 2 * σsq / 2) * (1 - θ * R)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hθR).mul_left (θ ^ 2 * σsq / 2)
  have hterm : ∀ m : ℕ,
      (∑ o : Ω, p.prob o * ((θ * s o) ^ (m + 2) / ((m + 2).factorial : ℝ))) ≤
        (θ ^ 2 * σsq / 2) * (θ * R) ^ m := by
    intro m
    have hfact_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) := by positivity
    have hpull :
        (∑ o : Ω, p.prob o * ((θ * s o) ^ (m + 2) / ((m + 2).factorial : ℝ))) ≤
          (θ ^ (m + 2) / ((m + 2).factorial : ℝ)) * ∑ o : Ω, p.prob o * |s o| ^ (m + 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro o _
      have h1 : (θ * s o) ^ (m + 2) ≤ θ ^ (m + 2) * |s o| ^ (m + 2) := by
        calc
          (θ * s o) ^ (m + 2) ≤ |(θ * s o) ^ (m + 2)| := le_abs_self _
          _ = θ ^ (m + 2) * |s o| ^ (m + 2) := by
            rw [abs_pow, abs_mul, abs_of_nonneg hθ, mul_pow]
      have h2 : (θ * s o) ^ (m + 2) / ((m + 2).factorial : ℝ) ≤
          (θ ^ (m + 2) / ((m + 2).factorial : ℝ)) * |s o| ^ (m + 2) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h1 hfact_pos.le
      calc
        p.prob o * ((θ * s o) ^ (m + 2) / ((m + 2).factorial : ℝ))
            ≤ p.prob o * ((θ ^ (m + 2) / ((m + 2).factorial : ℝ)) * |s o| ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left h2 (p.nonneg o)
        _ = (θ ^ (m + 2) / ((m + 2).factorial : ℝ)) * (p.prob o * |s o| ^ (m + 2)) := by ring
    have hm := hmom (m + 2) (by omega)
    simp only [Nat.add_sub_cancel] at hm
    calc
      (∑ o : Ω, p.prob o * ((θ * s o) ^ (m + 2) / ((m + 2).factorial : ℝ)))
          ≤ (θ ^ (m + 2) / ((m + 2).factorial : ℝ)) *
              (((m + 2).factorial : ℝ) * R ^ m * σsq / 2) :=
        hpull.trans (mul_le_mul_of_nonneg_left hm (by positivity))
      _ = (θ ^ 2 * σsq / 2) * (θ * R) ^ m := by
        rw [pow_add, mul_pow]
        field_simp [hfact_pos.ne']
  have hle : (∑ o : Ω, p.prob o * Real.exp (θ * s o)) - 1 ≤
      (θ ^ 2 * σsq / 2) * (1 - θ * R)⁻¹ := by
    rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
    exact Summable.tsum_le_tsum hterm hshift.summable hgeom.summable
  have hrew : (θ ^ 2 * σsq / 2) * (1 - θ * R)⁻¹ = θ ^ 2 * σsq / (2 * (1 - θ * R)) := by
    field_simp
  have h1 : ∑ o : Ω, p.prob o * Real.exp (θ * s o) ≤
      1 + θ ^ 2 * σsq / (2 * (1 - θ * R)) := by linarith
  exact h1.trans (by rw [add_comm]; exact Real.add_one_le_exp _)

/-- Appendix E, Lemma 1 (Classical Bernstein's inequality, Eq. (E1)):
for i.i.d. centered `s_1, …, s_M` obeying `𝔼[|s|^k] ≤ k! R^(k-2) σ² / 2` (`k ≥ 2`) and any `t > 0`,
`Pr(|∑_{m=1}^M s_m| ≥ t) ≤ 2 exp(-(t² / 2) / (M σ² + R t))`. -/
theorem lemma_1_bernstein_moment_tail {Ω : Type} [Fintype Ω] (p : FinDist Ω) (s : Ω → ℝ)
    {R σsq : ℝ} (hR : 0 < R) (hσ : 0 < σsq)
    (hmean : ∑ o, p.prob o * s o = 0)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |s o| ^ k ≤ (k.factorial : ℝ) * R ^ (k - 2) * σsq / 2)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    p.probEvent (fun z : Fin M → Ω => t ≤ |∑ m, s (z m)|) ≤
      2 * Real.exp (-(t ^ 2 / 2) / ((M : ℝ) * σsq + R * t)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let denom : ℝ := (M : ℝ) * σsq + R * t
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let θ : ℝ := t / denom
  have hθ_pos : 0 < θ := div_pos ht hdenom
  have hθR : θ * R < 1 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_lt_one hdenom]
    dsimp [denom]
    nlinarith
  have hmgf_pos := bernstein_moment_mgf_le p s hR hσ hθ_pos.le hθR hmean hmom
  have hmean_neg : ∑ o, p.prob o * (-s o) = 0 := by
    simp [mul_neg, Finset.sum_neg_distrib, hmean]
  have hmom_neg : ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |-s o| ^ k ≤ (k.factorial : ℝ) * R ^ (k - 2) * σsq / 2 := by
    intro k hk; simpa [abs_neg] using hmom k hk
  have hmgf_neg := bernstein_moment_mgf_le p (fun o => -s o) hR hσ hθ_pos.le hθR hmean_neg hmom_neg
  have hprod_bound : ∀ g : Ω → ℝ,
      (∑ o, p.prob o * Real.exp (θ * g o)) ≤ Real.exp (θ ^ 2 * σsq / (2 * (1 - θ * R))) →
      ∑ z : Fin M → Ω, p.probOf z * Real.exp (θ * ∑ m, g (z m)) ≤
        Real.exp ((M : ℝ) * (θ ^ 2 * σsq / (2 * (1 - θ * R)))) := by
    intro g hg
    have hexp_prod : ∀ z : Fin M → Ω,
        Real.exp (θ * ∑ m, g (z m)) = ∏ m : Fin M, Real.exp (θ * g (z m)) := by
      intro z
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hexp_prod]
    rw [p.expect_prod (L := M) (fun _ x => Real.exp (θ * g x))]
    calc
      ∏ _m : Fin M, ∑ o, p.prob o * Real.exp (θ * g o)
          = (∑ o, p.prob o * Real.exp (θ * g o)) ^ M := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Real.exp (θ ^ 2 * σsq / (2 * (1 - θ * R)))) ^ M :=
        pow_le_pow_left₀
          (Finset.sum_nonneg fun o _ => mul_nonneg (p.nonneg o) (Real.exp_pos _).le) hg M
      _ = Real.exp ((M : ℝ) * (θ ^ 2 * σsq / (2 * (1 - θ * R)))) := by
        rw [← Real.exp_nat_mul]
  have hmarkov :
      p.probEvent (fun z : Fin M → Ω => t ≤ |∑ m, s (z m)|) * Real.exp (θ * t) ≤
        (∑ z : Fin M → Ω, p.probOf z * Real.exp (θ * ∑ m, s (z m))) +
        (∑ z : Fin M → Ω, p.probOf z * Real.exp (θ * ∑ m, (-s (z m)))) := by
    unfold FinDist.probEvent
    rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have hp : 0 ≤ p.probOf z := Finset.prod_nonneg fun m _ => p.nonneg (z m)
    by_cases h : t ≤ |∑ m, s (z m)|
    · rw [ite_eq_left h, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hp
      rcases le_abs.mp h with hpos | hneg
      · have h1 : Real.exp (θ * t) ≤ Real.exp (θ * ∑ m, s (z m)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpos hθ_pos.le)
        linarith [Real.exp_pos (θ * ∑ m, -s (z m))]
      · have h1 : Real.exp (θ * t) ≤ Real.exp (θ * ∑ m, -s (z m)) := by
          rw [Finset.sum_neg_distrib]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hneg hθ_pos.le)
        linarith [Real.exp_pos (θ * ∑ m, s (z m))]
    · rw [ite_eq_right h, zero_mul]
      exact add_nonneg (mul_nonneg hp (Real.exp_pos _).le) (mul_nonneg hp (Real.exp_pos _).le)
  have hsum_le :
      p.probEvent (fun z : Fin M → Ω => t ≤ |∑ m, s (z m)|) * Real.exp (θ * t) ≤
        2 * Real.exp ((M : ℝ) * (θ ^ 2 * σsq / (2 * (1 - θ * R)))) := by
    have h1 := hprod_bound s hmgf_pos
    have h2 := hprod_bound (fun o => -s o) hmgf_neg
    linarith
  have hsub : 1 - θ * R = (M : ℝ) * σsq / denom := by
    dsimp [θ, denom]
    field_simp
    ring
  have hexp_eq :
      (M : ℝ) * (θ ^ 2 * σsq / (2 * (1 - θ * R))) - θ * t =
        -(t ^ 2 / 2) / ((M : ℝ) * σsq + R * t) := by
    rw [hsub]
    dsimp [θ, denom]
    field_simp [hMpos.ne', hσ.ne', hdenom.ne']
    ring
  calc
    p.probEvent (fun z : Fin M → Ω => t ≤ |∑ m, s (z m)|)
        ≤ (2 * Real.exp ((M : ℝ) * (θ ^ 2 * σsq / (2 * (1 - θ * R))))) / Real.exp (θ * t) :=
      (le_div_iff₀ (Real.exp_pos _)).2 hsum_le
    _ = 2 * Real.exp (-(t ^ 2 / 2) / ((M : ℝ) * σsq + R * t)) := by
      rw [mul_div_assoc, ← Real.exp_sub, hexp_eq]

/-! ### Part 4: Appendix B Eqs. (B6)–(B9) and Theorems 1–2 (Eqs. (8), (10)) -/

/-- Equation (B6): for any traceless matrix `Z` (`Tr(Z) = 0`),
`⟨(d + 1) ϕ ϕ† - I - ρ⋆, Z⟩ = (d + 1) ⟨ϕ ϕ†, Z - (⟨ρ⋆, Z⟩ / (d + 1)) I⟩`
(for unit vector `ϕ`). -/
theorem cs_inner_rewrite_eqB6 {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitKet v)
    (ρ Z : Operator d) (hZ_tr : Matrix.trace Z = 0) :
    hsInner (csSnapshot d v - ρ) Z =
      ((d + 1 : ℝ) : ℂ) *
        hsInner (rankOneProj v) (Z - (hsInner ρ Z / ((d + 1 : ℝ) : ℂ)) • (1 : Operator d)) := by
  have hd1 : ((d + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hI_Z : hsInner (1 : Operator d) Z = 0 := by
    simp [hsInner, hZ_tr]
  have hphi_I : hsInner (rankOneProj v) (1 : Operator d) = 1 := by
    rw [hsInner, (rankOneProj_isHermitian v).eq, Matrix.mul_one, rankOneProj_trace_of_unit hv]
  unfold csSnapshot
  rw [hsInner_sub_left, hsInner_sub_left, hsInner_smul_left, hI_Z, sub_zero,
    hsInner_sub_right, hsInner_smul_right, hphi_I, mul_one]
  have hstar : star ((d + 1 : ℝ) : ℂ) = ((d + 1 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hstar, mul_sub, mul_div_cancel₀ _ hd1]

/-- Appendix B Eq. (B7) auxiliary Frobenius norm bound:
`‖Z - (⟨ρ⋆, Z⟩ / (d + 1)) I‖_F ≤ 2` whenever `‖Z‖_F ≤ 1` and `‖ρ⋆‖_F ≤ 1`. -/
theorem frobNorm_D_le_two {d : ℕ} (ρ Z : Operator d)
    (hρ : frobNorm ρ ≤ 1) (hZ : frobNorm Z ≤ 1) :
    frobNorm (Z - (hsInner ρ Z / ((d + 1 : ℝ) : ℂ)) • (1 : Operator d)) ≤ 2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hcs : ‖hsInner ρ Z‖ ≤ 1 := by
    calc
      ‖hsInner ρ Z‖ ≤ frobNorm ρ * frobNorm Z := norm_hsInner_le_frobNorm ρ Z
      _ ≤ 1 * 1 := mul_le_mul hρ hZ (frobNorm_nonneg Z) (by norm_num)
      _ = 1 := mul_one 1
  have hI_norm : frobNorm ((hsInner ρ Z / ((d + 1 : ℝ) : ℂ)) • (1 : Operator d)) ≤ 1 := by
    have hf : frobNormSq ((hsInner ρ Z / ((d + 1 : ℝ) : ℂ)) • (1 : Operator d)) =
        ‖hsInner ρ Z‖ ^ 2 * (d : ℝ) / ((d : ℝ) + 1) ^ 2 := by
      unfold frobNormSq
      rw [hsInner_smul_left, hsInner_smul_right, ← mul_assoc, Complex.star_def, Complex.conj_mul',
        norm_div, Complex.norm_real, Real.norm_of_nonneg hd1.le]
      have hcast :
          ((‖hsInner ρ Z‖ / ((d : ℝ) + 1) : ℝ) : ℂ) ^ 2 =
            (((‖hsInner ρ Z‖ ^ 2 / ((d : ℝ) + 1) ^ 2 : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_pow, div_pow]
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (‖hsInner ρ Z‖ ^ 2 / ((d : ℝ) + 1) ^ 2) * frobNormSq (1 : Operator d) = _
      rw [frobNormSq_one]
      ring
    have hsq : frobNormSq ((hsInner ρ Z / ((d + 1 : ℝ) : ℂ)) • (1 : Operator d)) ≤ 1 := by
      rw [hf]
      have h1 : ‖hsInner ρ Z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (hsInner ρ Z)]
      have h2 : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      rw [div_le_one (sq_pos_of_pos hd1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    rw [frobNorm]
    exact (Real.sqrt_le_sqrt hsq).trans (by norm_num)
  exact (frobNorm_sub_le _ _).trans (by linarith)

/-- Appendix B Eq. (B7) symmetric-subspace binomial bound:
for all `d ≥ 2` and `a ≥ 1`, `(d + 1)^a / C(d + a - 1, a) ≤ (3 / 2) a!`. -/
theorem sym_binomial_moment_bound {d : ℕ} (hd : 2 ≤ d) {a : ℕ} (ha : 1 ≤ a) :
    ((d + 1 : ℝ) ^ a) / (Nat.choose (d + a - 1) a : ℝ) ≤ (3 / 2 : ℝ) * (a.factorial : ℝ) := by
  have hch_pos : (0 : ℝ) < (Nat.choose (d + a - 1) a : ℝ) := by
    exact_mod_cast Nat.choose_pos (show a ≤ d + a - 1 by omega)
  rw [div_le_iff₀ hch_pos]
  suffices hnat : 2 * (d + 1) ^ a ≤ 3 * a.factorial * Nat.choose (d + a - 1) a by
    have hreal : (2 : ℝ) * ((d + 1 : ℝ) ^ a) ≤
        3 * (a.factorial : ℝ) * (Nat.choose (d + a - 1) a : ℝ) := by exact_mod_cast hnat
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  clear ha hch_pos
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, Nat.factorial_one, mul_one, Nat.add_sub_cancel,
      Nat.choose_one_right]
    omega
  | succ k ih =>
    have hstep_nat :
        (k + 1 + 1).factorial * Nat.choose (d + (k + 1 + 1) - 1) (k + 1 + 1) =
          (d + k + 1) * ((k + 1).factorial * Nat.choose (d + (k + 1) - 1) (k + 1)) := by
      have h1 : d + (k + 1 + 1) - 1 = (d + k) + 1 := by omega
      have h2 : d + (k + 1) - 1 = d + k := by omega
      rw [h1, h2]
      have hc := Nat.add_one_mul_choose_eq (d + k) (k + 1)
      calc
        (k + 1 + 1).factorial * Nat.choose (d + k + 1) (k + 1 + 1)
            = (k + 1).factorial * (Nat.choose (d + k + 1) (k + 1 + 1) * (k + 1 + 1)) := by
          rw [Nat.factorial_succ]; ring
        _ = (k + 1).factorial * ((d + k + 1) * Nat.choose (d + k) (k + 1)) := by
          rw [← hc]
        _ = (d + k + 1) * ((k + 1).factorial * Nat.choose (d + k) (k + 1)) := by ring
    have hge : d + 1 ≤ d + k + 1 := by omega
    calc
      2 * (d + 1) ^ (k + 1 + 1) = (d + 1) * (2 * (d + 1) ^ (k + 1)) := by rw [pow_succ]; ring
      _ ≤ (d + k + 1) * (3 * (k + 1).factorial * Nat.choose (d + (k + 1) - 1) (k + 1)) :=
        Nat.mul_le_mul hge ih
      _ = 3 * ((d + k + 1) * ((k + 1).factorial * Nat.choose (d + (k + 1) - 1) (k + 1))) := by ring
      _ = 3 * (k + 1 + 1).factorial * Nat.choose (d + (k + 1 + 1) - 1) (k + 1 + 1) := by
        rw [← hstep_nat]; ring

/-- Combining `sym_binomial_moment_bound` and `‖D‖_F ≤ 2` gives the exact Eq. (B7) constant
`6 * 2^(a - 2) * a!` for all `a ≥ 2` and `d ≥ 2`. -/
theorem eqB7_moment_constant {d : ℕ} (hd : 2 ≤ d) {a : ℕ} (ha : 2 ≤ a) :
    ((d + 1 : ℝ) ^ a) / (Nat.choose (d + a - 1) a : ℝ) * (2 : ℝ) ^ a ≤
      6 * (2 : ℝ) ^ (a - 2) * (a.factorial : ℝ) := by
  have h1 := sym_binomial_moment_bound hd (show 1 ≤ a by omega)
  have h2 : (2 : ℝ) ^ a = 4 * (2 : ℝ) ^ (a - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
    simp only [Nat.add_sub_cancel, pow_add]
    norm_num
    ring
  calc
    ((d + 1 : ℝ) ^ a) / (Nat.choose (d + a - 1) a : ℝ) * (2 : ℝ) ^ a
        ≤ ((3 / 2 : ℝ) * (a.factorial : ℝ)) * (2 : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 6 * (2 : ℝ) ^ (a - 2) * (a.factorial : ℝ) := by rw [h2]; ring

/-- Exact Equation (B8): under the Eq. (B7) moment bound `𝔼[|s|^a] ≤ 6 · 2^(a - 2) a!` (`a ≥ 2`)
and `𝔼[s] = 0`, for every `0 < t ≤ 1`,
`Pr(|(1/M) ∑ s_m| ≥ t) ≤ 2 exp(-M t² / 28)`. -/
theorem cs_scalar_bernstein_eqB8 {Ω : Type} [Fintype Ω] (p : FinDist Ω) (s : Ω → ℝ)
    (hmean : ∑ o, p.prob o * s o = 0)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |s o| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    p.probEvent (fun z : Fin M → Ω => t ≤ |((M : ℝ)⁻¹ : ℝ) * ∑ m, s (z m)|) ≤
      2 * Real.exp (-(M : ℝ) * t ^ 2 / 28) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmom' : ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |s o| ^ k ≤ (k.factorial : ℝ) * (2 : ℝ) ^ (k - 2) * (12 : ℝ) / 2 := by
    intro k hk
    have := hmom k hk
    linarith
  have hlem := lemma_1_bernstein_moment_tail p s (R := 2) (σsq := 12) (by norm_num) (by norm_num)
    hmean hmom' hM (t := (M : ℝ) * t) (mul_pos hMpos ht)
  have hevent :
      p.probEvent (fun z : Fin M → Ω => t ≤ |((M : ℝ)⁻¹ : ℝ) * ∑ m, s (z m)|) ≤
        p.probEvent (fun z : Fin M → Ω => (M : ℝ) * t ≤ |∑ m, s (z m)|) := by
    unfold FinDist.probEvent
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [abs_mul, abs_of_pos (inv_pos.mpr hMpos), inv_mul_eq_div, le_div_iff₀ hMpos,
        mul_comm t (M : ℝ)] at hz
      exact hz
    · intro z _ _
      exact Finset.prod_nonneg fun m _ => p.nonneg (z m)
  have hexp_le :
      -((M : ℝ) * t) ^ 2 / 2 / ((M : ℝ) * 12 + 2 * ((M : ℝ) * t)) ≤
        -(M : ℝ) * t ^ 2 / 28 := by
    have hden_pos : 0 < (M : ℝ) * 12 + 2 * ((M : ℝ) * t) := by positivity
    have hden_le : (M : ℝ) * 12 + 2 * ((M : ℝ) * t) ≤ 14 * (M : ℝ) := by nlinarith
    have hstep : ((M : ℝ) * t) ^ 2 / 2 / (14 * (M : ℝ)) ≤
        ((M : ℝ) * t) ^ 2 / 2 / ((M : ℝ) * 12 + 2 * ((M : ℝ) * t)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hleft_eq : ((M : ℝ) * t) ^ 2 / 2 / (14 * (M : ℝ)) = (M : ℝ) * t ^ 2 / 28 := by
      field_simp [hMpos.ne']
      ring
    have hneg_eq : -((M : ℝ) * t) ^ 2 / 2 / ((M : ℝ) * 12 + 2 * ((M : ℝ) * t)) =
        -(((M : ℝ) * t) ^ 2 / 2 / ((M : ℝ) * 12 + 2 * ((M : ℝ) * t))) := by ring
    rw [hneg_eq]
    linarith
  calc
    p.probEvent (fun z : Fin M → Ω => t ≤ |((M : ℝ)⁻¹ : ℝ) * ∑ m, s (z m)|)
        ≤ 2 * Real.exp (-(((M : ℝ) * t) ^ 2 / 2) / ((M : ℝ) * 12 + 2 * ((M : ℝ) * t))) :=
      hevent.trans hlem
    _ ≤ 2 * Real.exp (-(M : ℝ) * t ^ 2 / 28) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have h1 : -(((M : ℝ) * t) ^ 2 / 2) / ((M : ℝ) * 12 + 2 * ((M : ℝ) * t)) =
          -((M : ℝ) * t) ^ 2 / 2 / ((M : ℝ) * 12 + 2 * ((M : ℝ) * t)) := by ring
      rw [h1]
      exact hexp_le

/-- Finite union bound over a net `N_half` (Appendix B Eq. (B9)):
if every net element `Z ∈ N_half` obeys the Eq. (B7) scalar moment bound, then for `0 < t ≤ 2`,
`Pr(∃ Z ∈ N_half, t / 2 ≤ |Re⟨ρ_CS - ρ⋆, Z⟩|) ≤ 2 |N_half| exp(-M t² / 112)`. -/
theorem net_max_tail_eqB9 {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S : Ω → Operator d) (ρ : Operator d)
    (N_half : Finset (Operator d))
    (hunbiased : ∑ o, p.prob o • S o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    p.probEvent (fun z : Fin M → Ω =>
      ∃ Z ∈ N_half, t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) ≤
      2 * (N_half.card : ℝ) * Real.exp (-(M : ℝ) * t ^ 2 / 112) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hlin_avg : ∀ (z : Fin M → Ω) (Z : Operator d),
      (hsInner (csEstimator S z - ρ) Z).re =
        ((M : ℝ)⁻¹ : ℝ) * ∑ m, (hsInner (S (z m) - ρ) Z).re := by
    intro z Z
    have hsub : csEstimator S z - ρ = ((M : ℝ)⁻¹ : ℝ) • ∑ m, (S (z m) - ρ) := by
      simp only [csEstimator, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hMne, one_smul]
    rw [hsub, hsInner_real_smul_left, hsInner_sum_left, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have hmean_Z : ∀ Z : Operator d, ∑ o, p.prob o * (hsInner (S o - ρ) Z).re = 0 := by
    intro Z
    have hzero : ∑ o, p.prob o • (S o - ρ) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hunbiased, ← Finset.sum_smul, p.sum_one,
        one_smul, sub_self]
    have h1 : (hsInner (∑ o, p.prob o • (S o - ρ)) Z).re =
        ∑ o, p.prob o * (hsInner (S o - ρ) Z).re := by
      rw [hsInner_sum_left, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [hsInner_real_smul_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [← h1, hzero]
    simp [hsInner]
  have hunion : ∀ s : Finset (Operator d),
      p.probEvent (fun z : Fin M → Ω =>
        ∃ Z ∈ s, t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) ≤
        ∑ Z ∈ s, p.probEvent (fun z : Fin M → Ω =>
          t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [FinDist.probEvent]
    | @insert Z s hZs ih =>
      rw [Finset.sum_insert hZs]
      have hsub_union :
          Finset.univ.filter (fun z : Fin M → Ω =>
            ∃ W ∈ insert Z s, t / 2 ≤ |(hsInner (csEstimator S z - ρ) W).re|) ⊆
          Finset.univ.filter (fun z : Fin M → Ω =>
            t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) ∪
          Finset.univ.filter (fun z : Fin M → Ω =>
            ∃ W ∈ s, t / 2 ≤ |(hsInner (csEstimator S z - ρ) W).re|) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union] at hz ⊢
        rcases hz with ⟨W, rfl | hWs, hW⟩
        · exact Or.inl hW
        · exact Or.inr ⟨W, hWs, hW⟩
      have hui := Finset.sum_union_inter
        (s₁ := Finset.univ.filter (fun z : Fin M → Ω =>
          t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|))
        (s₂ := Finset.univ.filter (fun z : Fin M → Ω =>
          ∃ W ∈ s, t / 2 ≤ |(hsInner (csEstimator S z - ρ) W).re|))
        (f := fun z => p.probOf z)
      have hinter : 0 ≤ ∑ z ∈
          Finset.univ.filter (fun z : Fin M → Ω =>
            t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) ∩
          Finset.univ.filter (fun z : Fin M → Ω =>
            ∃ W ∈ s, t / 2 ≤ |(hsInner (csEstimator S z - ρ) W).re|), p.probOf z :=
        Finset.sum_nonneg fun z _ => Finset.prod_nonneg fun m _ => p.nonneg (z m)
      have hle_u :
          p.probEvent (fun z : Fin M → Ω =>
            ∃ W ∈ insert Z s, t / 2 ≤ |(hsInner (csEstimator S z - ρ) W).re|) ≤
          p.probEvent (fun z : Fin M → Ω =>
            t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) +
          p.probEvent (fun z : Fin M → Ω =>
            ∃ W ∈ s, t / 2 ≤ |(hsInner (csEstimator S z - ρ) W).re|) := by
        unfold FinDist.probEvent
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := p.probOf) hsub_union fun z _ _ =>
          Finset.prod_nonneg fun m _ => p.nonneg (z m)
        linarith
      linarith
  have heach : ∀ Z ∈ N_half,
      p.probEvent (fun z : Fin M → Ω =>
        t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) ≤
        2 * Real.exp (-(M : ℝ) * t ^ 2 / 112) := by
    intro Z hZ
    have hB8 := cs_scalar_bernstein_eqB8 p (fun o => (hsInner (S o - ρ) Z).re)
      (hmean_Z Z) (hmom Z hZ) hM (t := t / 2) (by linarith) (by linarith)
    have h112 : -(M : ℝ) * (t / 2) ^ 2 / 28 = -(M : ℝ) * t ^ 2 / 112 := by ring
    rw [h112] at hB8
    have heq :
        p.probEvent (fun z : Fin M → Ω => t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) =
          p.probEvent (fun z : Fin M → Ω => t / 2 ≤ |((M : ℝ)⁻¹ : ℝ) * ∑ m, (hsInner (S (z m) - ρ) Z).re|) := by
      unfold FinDist.probEvent
      congr 1
      ext z
      simp [hlin_avg]
    rw [heq]
    exact hB8
  calc
    p.probEvent (fun z : Fin M → Ω =>
      ∃ Z ∈ N_half, t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|)
        ≤ ∑ Z ∈ N_half, p.probEvent (fun z : Fin M → Ω =>
            t / 2 ≤ |(hsInner (csEstimator S z - ρ) Z).re|) := hunion N_half
    _ ≤ ∑ _Z ∈ N_half, (2 * Real.exp (-(M : ℝ) * t ^ 2 / 112)) := Finset.sum_le_sum heach
    _ = 2 * (N_half.card : ℝ) * Real.exp (-(M : ℝ) * t ^ 2 / 112) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Master restricted-norm concentration bound (Appendix B Eqs. (B9)–(B10)):
given a `1/2`-net `N_half` of `S` with `|N_half| ≥ 1`, any confidence exponent `c > 0`, and
`M ≥ 112 (c + 1) log(2 |N_half|)` (ensuring `t ≤ 1`),
`Pr(‖ρ_CS - ρ⋆‖_{F, S} ≤ √(112 (c + 1) log(2 |N_half|) / M)) ≥ 1 - exp(-c log(2 |N_half|))`. -/
theorem restricted_frobNorm_concentration {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator d) (ρ : Operator d)
    (S_dir : Set (Operator d)) (h0 : (0 : Operator d) ∈ S_dir)
    (hS : ∀ Z ∈ S_dir, frobNorm Z ≤ 1)
    {N_half : Finset (Operator d)} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ S_dir, ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ S_dir, ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ S_dir)
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (hM_ge : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤ (M : ℝ)) :
    let t := Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ))
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        restrictedFrobNorm S_dir (csEstimator S_snap z - ρ) ≤ t) := by
  intro t
  have hcard_ge1 : (1 : ℝ) ≤ (N_half.card : ℝ) := by exact_mod_cast hN_nonempty.card_pos
  have h2N_ge2 : (2 : ℝ) ≤ 2 * (N_half.card : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 * (N_half.card : ℝ)) := Real.log_pos (by linarith)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ) :=
    Real.sq_sqrt (by positivity)
  have ht_le1 : t ≤ 1 := by
    have hdiv : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ) ≤ 1 :=
      (div_le_one hMpos).mpr hM_ge
    exact (Real.sqrt_le_sqrt hdiv).trans (by norm_num)
  have hB9 := net_max_tail_eqB9 p S_snap ρ N_half hunbiased hmom hM ht_pos (ht_le1.trans (by norm_num))
  have hrhs_eq :
      2 * (N_half.card : ℝ) * Real.exp (-(M : ℝ) * t ^ 2 / 112) =
        Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) := by
    have h2N_pos : 0 < 2 * (N_half.card : ℝ) := by positivity
    rw [ht_sq]
    conv_lhs => arg 1; rw [← Real.exp_log h2N_pos]
    rw [← Real.exp_add]
    congr 1
    field_simp [hMpos.ne']
    ring
  rw [hrhs_eq] at hB9
  have hbad_le :
      p.probEvent (fun z : Fin M → Ω =>
        t < restrictedFrobNorm S_dir (csEstimator S_snap z - ρ)) ≤
      p.probEvent (fun z : Fin M → Ω =>
        ∃ Z ∈ N_half, t / 2 ≤ |(hsInner (csEstimator S_snap z - ρ) Z).re|) := by
    unfold FinDist.probEvent
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hnet := half_net_restricted_norm_le h0 hS hN_nonempty hcover hcone (csEstimator S_snap z - ρ)
      have hsup_gt : t / 2 < N_half.sup' hN_nonempty (fun Z => (hsInner (csEstimator S_snap z - ρ) Z).re) := by
        linarith
      obtain ⟨Z, hZ, hZ_eq⟩ := Finset.exists_mem_eq_sup' hN_nonempty
        (fun Z => (hsInner (csEstimator S_snap z - ρ) Z).re)
      refine ⟨Z, hZ, ?_⟩
      rw [← hZ_eq]
      exact (le_of_lt hsup_gt).trans (le_abs_self _)
    · intro z _ _
      exact Finset.prod_nonneg fun m _ => p.nonneg (z m)
  have hfail :
      p.probEvent (fun z : Fin M → Ω =>
        t < restrictedFrobNorm S_dir (csEstimator S_snap z - ρ)) ≤
        Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) :=
    hbad_le.trans hB9
  have hcompl :
      p.probEvent (fun z : Fin M → Ω =>
        restrictedFrobNorm S_dir (csEstimator S_snap z - ρ) ≤ t) =
      1 - p.probEvent (fun z : Fin M → Ω =>
        t < restrictedFrobNorm S_dir (csEstimator S_snap z - ρ)) := by
    have hsum :
        p.probEvent (fun z : Fin M → Ω =>
          t < restrictedFrobNorm S_dir (csEstimator S_snap z - ρ)) +
        p.probEvent (fun z : Fin M → Ω =>
          ¬ (t < restrictedFrobNorm S_dir (csEstimator S_snap z - ρ))) = 1 := by
      unfold FinDist.probEvent
      rw [Finset.sum_filter_add_sum_filter_not, p.sum_probOf]
    have heq :
        p.probEvent (fun z : Fin M → Ω =>
          restrictedFrobNorm S_dir (csEstimator S_snap z - ρ) ≤ t) =
        p.probEvent (fun z : Fin M → Ω =>
          ¬ (t < restrictedFrobNorm S_dir (csEstimator S_snap z - ρ))) := by
      unfold FinDist.probEvent
      congr 1
      ext z
      simp [not_lt]
    linarith
  linarith

/-- Theorem 1 (p. 4, Eq. (8)): for any (possibly nonconvex) target class `X` containing `ρ⋆`
with Frobenius projection `P_X` and `1/2`-net `N_half` of `X̂`, with probability at least
`1 - exp(-c log(2 |N_half|))`:
`‖ρ_PCS - ρ⋆‖_F ≤ 2 √(112 (c + 1) log(2 |N_half|) / M)`.
Equivalently, `M ≥ 448 (c + 1) log(2 |N_half|) / ξ²` (with `ξ ≤ 2`) guarantees `ξ`-closeness. -/
theorem theorem_1_pcs_recovery {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator d) {X : Set (Operator d)} {P : Operator d → Operator d}
    (hP : IsFrobProjection X P) {ρ : Operator d} (hρ : ρ ∈ X)
    {N_half : Finset (Operator d)} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet X, ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet X, ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet X)
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (hM_ge : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        frobNorm (P (csEstimator S_snap z) - ρ) ≤
          2 * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ))) := by
  have hconc := restricted_frobNorm_concentration p S_snap ρ (normalizedDiffSet X)
    (Or.inl rfl) (fun _ hZ => frobNorm_le_one_of_mem_normalizedDiffSet hZ)
    hN_nonempty hcover hcone hunbiased hmom hc hM hM_ge
  refine hconc.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hproj := general_projection_restricted_le hP (csEstimator S_snap z) hρ
    linarith
  · intro z _ _
    exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Theorem 1 copy-complexity inversion (p. 4):
`M ≥ 448 (c + 1) log(2 |N_half|) / ξ²` (with `0 < ξ ≤ 2`) guarantees
`Pr(‖ρ_PCS - ρ⋆‖_F ≤ ξ) ≥ 1 - exp(-c log(2 |N_half|))`. -/
theorem theorem_1_pcs_sample_complexity {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator d) {X : Set (Operator d)} {P : Operator d → Operator d}
    (hP : IsFrobProjection X P) {ρ : Operator d} (hρ : ρ ∈ X)
    {N_half : Finset (Operator d)} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ normalizedDiffSet X, ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ normalizedDiffSet X, ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ normalizedDiffSet X)
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (hξ2 : ξ ≤ 2) {M : ℕ} (hM : 0 < M)
    (hbudget : 448 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / ξ ^ 2 ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω => frobNorm (P (csEstimator S_snap z) - ρ) ≤ ξ) := by
  have hcard_ge1 : (1 : ℝ) ≤ (N_half.card : ℝ) := by exact_mod_cast hN_nonempty.card_pos
  have hlog_pos : 0 < Real.log (2 * (N_half.card : ℝ)) := Real.log_pos (by linarith)
  have hξsq_le4 : ξ ^ 2 ≤ 4 := by nlinarith
  have hM_ge : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤ (M : ℝ) := by
    have h1 : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤
        448 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / ξ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hξ)]
      have hpos : 0 < (c + 1) * Real.log (2 * (N_half.card : ℝ)) := mul_pos (by linarith) hlog_pos
      nlinarith
    exact h1.trans hbudget
  have hthm := theorem_1_pcs_recovery p S_snap hP hρ hN_nonempty hcover hcone hunbiased hmom hc hM hM_ge
  have hbound_le :
      2 * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) ≤ ξ := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdiv : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ) ≤ (ξ / 2) ^ 2 := by
      rw [div_le_iff₀ hMpos]
      have hmul := mul_le_mul_of_nonneg_left hbudget (sq_nonneg ξ)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hξ).ne'] at hmul
      linarith [show (ξ / 2) ^ 2 * (M : ℝ) = (ξ ^ 2 * (M : ℝ)) / 4 by ring]
    calc
      2 * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ))
          ≤ 2 * Real.sqrt ((ξ / 2) ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by norm_num)
      _ = ξ := by rw [Real.sqrt_sq (by linarith)]; ring
  refine hthm.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hbound_le
  · intro z _ _
    exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Theorem 2 (p. 4, Eq. (10)) under restricted-norm `α`-quasi-optimality
`‖P̃_X(A) - ρ⋆‖_F ≤ (1 + √α) ‖A - ρ⋆‖_{F, S}` (matching Appendix C Eq. (C3) with `α = 1`
and Appendix D Eq. (D3) with `α = n - 1`):
with probability at least `1 - exp(-c log(2 |N_half|))`,
`‖ρ̃_PCS - ρ⋆‖_F ≤ 2 √(112 (c + 1) α log(2 |N_half|) / M)`. -/
theorem theorem_2_approx_pcs_recovery {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (S_snap : Ω → Operator d) (Ptilde : Operator d → Operator d)
    (ρ : Operator d) (S_dir : Set (Operator d))
    (h0 : (0 : Operator d) ∈ S_dir) (hS : ∀ Z ∈ S_dir, frobNorm Z ≤ 1)
    {α : ℝ} (hα : 1 ≤ α)
    (hquasi : ∀ A : Operator d, frobNorm (Ptilde A - ρ) ≤ (1 + Real.sqrt α) * restrictedFrobNorm S_dir (A - ρ))
    {N_half : Finset (Operator d)} (hN_nonempty : N_half.Nonempty)
    (hcover : ∀ Z ∈ S_dir, ∃ Z' ∈ N_half, frobNorm (Z - Z') ≤ 1 / 2)
    (hcone : ∀ Z ∈ S_dir, ∀ Z' ∈ N_half, Z ≠ Z' →
      ((frobNorm (Z - Z'))⁻¹ : ℝ) • (Z - Z') ∈ S_dir)
    (hunbiased : ∑ o, p.prob o • S_snap o = ρ)
    (hmom : ∀ Z ∈ N_half, ∀ k : ℕ, 2 ≤ k →
      ∑ o, p.prob o * |(hsInner (S_snap o - ρ) Z).re| ^ k ≤ 6 * (2 : ℝ) ^ (k - 2) * (k.factorial : ℝ))
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (hM_ge : 112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) ≤ (M : ℝ)) :
    1 - Real.exp (-c * Real.log (2 * (N_half.card : ℝ))) ≤
      p.probEvent (fun z : Fin M → Ω =>
        frobNorm (Ptilde (csEstimator S_snap z) - ρ) ≤
          2 * Real.sqrt (112 * (c + 1) * α * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ))) := by
  have hconc := restricted_frobNorm_concentration p S_snap ρ S_dir h0 hS
    hN_nonempty hcover hcone hunbiased hmom hc hM hM_ge
  have h1_le_sqrt : 1 ≤ Real.sqrt α := by
    simpa using Real.sqrt_le_sqrt hα
  have hcard_ge1 : (1 : ℝ) ≤ (N_half.card : ℝ) := by exact_mod_cast hN_nonempty.card_pos
  have hlog_nonneg : 0 ≤ Real.log (2 * (N_half.card : ℝ)) := Real.log_nonneg (by linarith)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hprod_sqrt :
      Real.sqrt α * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) =
        Real.sqrt (112 * (c + 1) * α * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    ring
  refine hconc.trans ?_
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hq := hquasi (csEstimator S_snap z)
    have hmul := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1 + Real.sqrt α)
    have h2 : (1 + Real.sqrt α) * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) ≤
        2 * Real.sqrt α * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc
      frobNorm (Ptilde (csEstimator S_snap z) - ρ)
          ≤ (1 + Real.sqrt α) * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) :=
        hq.trans hmul
      _ ≤ 2 * (Real.sqrt α * Real.sqrt (112 * (c + 1) * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ))) := by
        linarith
      _ = 2 * Real.sqrt (112 * (c + 1) * α * Real.log (2 * (N_half.card : ℝ)) / (M : ℝ)) := by
        rw [hprod_sqrt]
  · intro z _ _
    exact Finset.prod_nonneg fun m _ => p.nonneg (z m)

/-- Ambient Eq. (9) boundary witness: in dimension `4`, on `X = {|0⟩⟨0|, |1⟩⟨1|}` with `ρ⋆ = |0⟩⟨0|`
and orthogonal perturbation `A = |0⟩⟨0| + (√2)(|2⟩⟨2| - |3⟩⟨3|)`, we have
`‖A - ρ⋆‖_{F, X̂} = 0` and exact nearest point `P_X(A) = |0⟩⟨0|`, yet `|1⟩⟨1| ∈ X` satisfies the
ambient Eq. (9) condition `‖|1⟩⟨1| - A‖_F ≤ √2 ‖P_X(A) - A‖_F` (`α = 2`) with error
`‖|1⟩⟨1| - ρ⋆‖_F = √2 > 0`. Thus Theorem 2 requires restricted-norm quasi-optimality (as used in
`theorem_2_approx_pcs_recovery` and Appendices C–D), not merely ambient Eq. (9). -/
theorem ambient_eq9_orthogonal_noise_boundary :
    let e0 : Operator 4 := Matrix.diagonal fun i : Fin 4 => if i = 0 then (1 : ℂ) else 0
    let e1 : Operator 4 := Matrix.diagonal fun i : Fin 4 => if i = 1 then (1 : ℂ) else 0
    let eta : Operator 4 := Matrix.diagonal fun i : Fin 4 =>
      if i = 2 then (1 : ℂ) else if i = 3 then (-1 : ℂ) else 0
    let X : Set (Operator 4) := {e0, e1}
    let A : Operator 4 := e0 + eta
    e0 ∈ X ∧ e1 ∈ X ∧
    (∀ Y ∈ X, frobNorm (e0 - A) ≤ frobNorm (Y - A)) ∧
    frobNorm (e1 - A) ≤ Real.sqrt 2 * frobNorm (e0 - A) ∧
    restrictedFrobNorm (normalizedDiffSet X) (A - e0) = 0 ∧
    frobNorm (e1 - e0) = Real.sqrt 2 := by
  intro e0 e1 eta X A
  have he0 : e0 ∈ X := Set.mem_insert e0 {e1}
  have he1 : e1 ∈ X := Set.mem_insert_of_mem e0 (Set.mem_singleton e1)
  have hf_e0_A : frobNormSq (e0 - A) = 2 := by
    rw [frobNormSq_eq_sum_normSq]
    simp [e0, eta, A, Fin.sum_univ_four]
    norm_num
  have hf_e1_A : frobNormSq (e1 - A) = 4 := by
    rw [frobNormSq_eq_sum_normSq]
    simp [e0, e1, eta, A, Fin.sum_univ_four]
    norm_num
  have hf_e1_e0 : frobNormSq (e1 - e0) = 2 := by
    rw [frobNormSq_eq_sum_normSq]
    simp [e0, e1, Fin.sum_univ_four]
    norm_num
  have hopt : ∀ Y ∈ X, frobNorm (e0 - A) ≤ frobNorm (Y - A) := by
    intro Y hY
    rcases hY with rfl | rfl
    · exact le_rfl
    · unfold frobNorm
      rw [hf_e0_A, hf_e1_A]
      exact Real.sqrt_le_sqrt (by norm_num)
  have happrox : frobNorm (e1 - A) ≤ Real.sqrt 2 * frobNorm (e0 - A) := by
    unfold frobNorm
    rw [hf_e1_A, hf_e0_A, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have horth : ∀ Z ∈ normalizedDiffSet X, (hsInner (A - e0) Z).re = 0 := by
    intro Z hZ
    have hA_eq : A - e0 = eta := by dsimp [A]; abel
    rw [hA_eq]
    rcases hZ with rfl | ⟨ρ₁, h1, ρ₂, h2, _, rfl⟩
    · simp [hsInner]
    · rw [hsInner_real_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hinner0 : ∀ Y ∈ X, hsInner eta Y = 0 := by
        intro Y hY
        rcases hY with rfl | rfl
        · simp [hsInner, eta, e0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
        · simp [hsInner, eta, e1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
      rw [hsInner_sub_right, hinner0 ρ₁ h1, hinner0 ρ₂ h2, sub_self, Complex.zero_re, mul_zero]
  have hrest0 : restrictedFrobNorm (normalizedDiffSet X) (A - e0) = 0 := by
    apply le_antisymm
    · unfold restrictedFrobNorm
      apply csSup_le
      · exact ⟨0, 0, Or.inl rfl, by simp [hsInner]⟩
      · rintro _ ⟨Z, hZ, rfl⟩
        dsimp only
        rw [horth Z hZ]
    · exact restrictedFrobNorm_nonneg (Or.inl rfl)
        (fun _ hZ => frobNorm_le_one_of_mem_normalizedDiffSet hZ) (A - e0)
  exact ⟨he0, he1, hopt, happrox, hrest0, by rw [frobNorm, hf_e1_e0]⟩

end

end QatlibClassicalShadows.Papers.ProjectedCS25.RestrictedNetConcentration
