/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.GenFrameShad23.MainResults.BornFrame
public import QatlibClassicalShadows.Papers.GenFrameShad23.MainResults.ZeroObservable
public import QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Measurement frame superoperators, rescaled duals, MSE optimality, and Appendix C / H

Formalizes [GenFrameShad23] (`2301.13229v3`, Innocenti et al., PRX Quantum 4, 040328 (2023)):
1. **Hermitian operator Hilbert–Schmidt basis and superoperator trace**:
   - Explicit orthonormal basis `hermOrthonormalBasis d` of `HermitianMat (Fin d) ℂ` of cardinality
     `d²`, proving `Module.finrank ℝ (HermitianMat (Fin d) ℂ) = d ^ 2`.
   - Superoperator trace `LinearMap.trace ℝ V Φ = ∑ i, ⟪b i, Φ (b i)⟫_ℝ` for any orthonormal
     basis `b`, with exact trace formulas for rank-one superoperators `P(Y) = rankOneMap Y Y`,
     weighted frames `Tr(F_α) = ∑ ‖e_i‖² / α_i` (Eq. (A3)), and inverse frames
     `Tr(F_α⁻¹) = ∑ α_i ‖μ̃_i‖²` (Eq. (A7), Eq. (G7)).
2. **General rescaled frames, duals, MSE matrix, and Loewner optimality (§II–III, Apps. A, B, G)**:
   - Dual frames `IsDualFrame e D`, unbiased state/observable estimation (Eqs. (1)–(2)), and
     arbitrary positive rescalings `F_α`, `μ̃^(α)` (Appendix G Eqs. (G1)–(G7)).
   - MSE superoperator `mseMap p D ρ = ∑ p_i P(D_i) - P(ρ)` (Eqs. (10)–(13), (20)–(21), (A12)–(A13))
     whose trace equals the Hilbert–Schmidt state error `E_ρ` and whose quadratic form `⟪O, C_ρ(O)⟫`
     equals the observable variance `Var[ô | ρ]`.
   - Exact Loewner dominance `C_ρ^opt = F_ρ⁻¹ - P(ρ) ≤ C_ρ` and minimum state MSE
     `E_ρ^opt = Tr(F_ρ⁻¹) - Tr(ρ²) ≤ E_ρ` over ALL dual frames `D` (Appendix B).
   - Physical POVM properties `F_ρ(ρ) = I`, `F_ρ⁻¹(I) = ρ` (Eq. (A4)), and canonical maximally-mixed
     frame `F_{I/d}` with orthogonal identity/traceless splitting
     `F_{I/d} = d P(I/√d) + F̃_{I/d}` and `F_{I/d}⁻¹ = (1/d) P(I/√d) + F̃_{I/d}⁻¹`
     (Eqs. (14)–(15), (23)–(24), (A8)–(A11)).
3. **Appendix C scalar observable duality, Erratum `e001`, and optimality (Eqs. (C1)–(C11))**:
   - Characterization: a scalar score `ô` is unbiased for `O` on all physical densities iff
     `∑ ô(i) μ_i = O`.
   - Repaired Appendix C duality: for EVERY nonzero `O ≠ 0`, every unbiased scalar estimator arises
     as `ô(i) = ⟪O, D i⟫_ℝ` for an explicit dual frame `D`; at `O = 0`, invokes locked Qatlib
     `zero_observable_score_boundary` (Erratum `e001`).
   - Exact minimum-variance characterization: `Var[ô | ρ] ≥ ⟪O, (F_ρ⁻¹ - P(ρ)) O⟫_ℝ`, with equality
     iff `ô(i) = ⟪O, μ̃_i^(ρ)⟫_ℝ` for all `i` (Eqs. (C9)–(C10)).
4. **Appendix H.3 single-qubit minimal IC-POVM example (Eqs. (H5)–(H12))**:
   - Machine-checked canonical duals `(I - X - Y + 5Z)/2` etc., `Z`-scores `(5, -1, -1, -1)`,
     variances `Var[Z|P₀] = 8`, `Var[Z|P₁] = 0`, `Var[X|P₁] = Var[Y|P₁] = 5`, and `A`-operator.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame

namespace QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals

/-! ## Section 1: Rank-One Superoperators, Hermitian Orthonormal Basis, and Superoperator Trace -/

/-- Rank-one real linear superoperator `X ↦ ⟪B, X⟫_ℝ • A`. -/
def rankOneMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A B : V) : V →ₗ[ℝ] V where
  toFun X := ⟪B, X⟫_ℝ • A
  map_add' X Y := by rw [inner_add_right, add_smul]
  map_smul' r X := by rw [real_inner_smul_right, RingHom.id_apply, smul_smul]

/-- Self-adjoint outer-product superoperator `P(Y)(X) = ⟪Y, X⟫_ℝ • Y` (§II p. 3 & Appendix A). -/
def outerMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Y : V) : V →ₗ[ℝ] V :=
  rankOneMap Y Y

theorem outerMap_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Y X : V) :
    outerMap Y X = ⟪Y, X⟫_ℝ • Y := rfl

theorem outerMap_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Y X Z : V) :
    ⟪outerMap Y X, Z⟫_ℝ = ⟪X, outerMap Y Z⟫_ℝ := by
  simp only [outerMap_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm Y X]
  ring

/-- Superoperator trace computed in any finite orthonormal basis (Eq. (13), Eq. (A2)):
`LinearMap.trace ℝ V Φ = ∑ i, ⟪b i, Φ (b i)⟫_ℝ`. -/
theorem superTrace_eq_sum_orthonormal {V ι : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis ι ℝ V) (Φ : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V Φ = ∑ i : ι, ⟪b i, Φ (b i)⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis Φ]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]

/-- Trace of a rank-one superoperator `Tr(X ↦ ⟪B, X⟫ A) = ⟪B, A⟫` (Appendix A p. 11). -/
theorem superTrace_rankOneMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A B : V) :
    LinearMap.trace ℝ V (rankOneMap A B) = ⟪B, A⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ V
  rw [superTrace_eq_sum_orthonormal b]
  have hterm (i : Fin (Module.finrank ℝ V)) :
      ⟪b i, rankOneMap A B (b i)⟫_ℝ = ⟪B, b i⟫_ℝ * ⟪b i, A⟫_ℝ := by
    simp only [rankOneMap, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_right]
  simp_rw [hterm]
  have hrepr : ⟪B, A⟫_ℝ = ∑ i, ⟪B, b i⟫_ℝ * ⟪b i, A⟫_ℝ := by
    conv_lhs => rw [← b.sum_repr A]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, b.repr_apply_apply, mul_comm]
  exact hrepr.symm

/-- Trace of the outer-product superoperator `Tr(P(Y)) = ‖Y‖²` (Appendix A Eq. (A3)). -/
theorem superTrace_outerMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (Y : V) :
    LinearMap.trace ℝ V (outerMap Y) = ‖Y‖ ^ 2 := by
  rw [outerMap, superTrace_rankOneMap, real_inner_self_eq_norm_sq]

/-- Standard Hermitian matrix basis element on `Fin d` indexed by `Fin d × Fin d`:
- `i = j`: `|i⟩⟨i|`
- `i < j`: `(1 / √2) (|i⟩⟨j| + |j⟩⟨i|)`
- `j < i`: `(1 / √2) (i |j⟩⟨i| - i |i⟩⟨j|)` -/
def hermBasisMat (d : ℕ) (p : Fin d × Fin d) : Operator d :=
  if p.1 = p.2 then
    Matrix.of fun a b => if a = p.1 ∧ b = p.1 then 1 else 0
  else if p.1 < p.2 then
    ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.of fun a b => if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then 1 else 0
  else
    ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.of fun a b =>
        if a = p.2 ∧ b = p.1 then Complex.I
        else if a = p.1 ∧ b = p.2 then -Complex.I
        else 0

theorem hermBasisMat_isHermitian (d : ℕ) (p : Fin d × Fin d) :
    (hermBasisMat d p).IsHermitian := by
  ext a b
  unfold hermBasisMat
  split_ifs with h1 h2
  · simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases ha : a = p.1 <;> by_cases hb : b = p.1 <;> simp [ha, hb]
  · simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    congr 1
    by_cases h : (b = p.1 ∧ a = p.2) ∨ (b = p.2 ∧ a = p.1)
    · have h' : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) := by tauto
      simp [h, h']
    · have h' : ¬((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by tauto
      simp [h, h']
  · simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    congr 1
    have hne : p.1 ≠ p.2 := h1
    by_cases hba : b = p.2 ∧ a = p.1
    · rcases hba with ⟨rfl, rfl⟩
      simp [hne, hne.symm]
    · by_cases hab : b = p.1 ∧ a = p.2
      · rcases hab with ⟨rfl, rfl⟩
        simp [hne, hne.symm]
      · have h1' : ¬(a = p.2 ∧ b = p.1) := fun h => hab ⟨h.2, h.1⟩
        have h2' : ¬(a = p.1 ∧ b = p.2) := fun h => hba ⟨h.2, h.1⟩
        simp [hba, hab, h1', h2']

/-- Standard orthonormal basis element as a `HermitianMat (Fin d) ℂ`. -/
def hermBasisElem (d : ℕ) (p : Fin d × Fin d) : HermitianMat (Fin d) ℂ :=
  ⟨hermBasisMat d p, hermBasisMat_isHermitian d p⟩

private theorem hermBasisElem_inner (d : ℕ) (p q : Fin d × Fin d) :
    ⟪hermBasisElem d p, hermBasisElem d q⟫_ℝ = if p = q then 1 else 0 := by
  rw [HermitianMat.inner_eq_re_trace]
  change (hermBasisMat d p * hermBasisMat d q).trace.re = if p = q then 1 else 0
  have hsq2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have htr_elem (A B : Operator d) :
      (A * B).trace = ∑ a : Fin d, ∑ b : Fin d, A a b * B b a := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr_elem]
  -- Evaluate the inner product directly on each of the 3×3 cases of (p, q).
  have hpair (a b : Fin d) (hp : p.1 ≠ p.2) :
      ¬((a = p.1 ∧ b = p.2) ∧ (a = p.2 ∧ b = p.1)) := by
    rintro ⟨⟨rfl, _⟩, ⟨h, _⟩⟩; exact hp h
  by_cases hp_eq : p.1 = p.2
  · have hP : hermBasisMat d p = Matrix.of fun a b => if a = p.1 ∧ b = p.1 then 1 else 0 := by
      simp [hermBasisMat, hp_eq]
    rw [hP]
    simp only [Matrix.of_apply]
    have hsum : (∑ a : Fin d, ∑ b : Fin d,
        (if a = p.1 ∧ b = p.1 then (1 : ℂ) else 0) * hermBasisMat d q b a) =
        hermBasisMat d q p.1 p.1 := by
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.1]
        · simp
        · intro b _ hb; simp [hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]
    by_cases hq_eq : q.1 = q.2
    · have hQ : hermBasisMat d q p.1 p.1 = if p.1 = q.1 then 1 else 0 := by
        simp [hermBasisMat, hq_eq]
      rw [hQ]
      have hiff : p = q ↔ p.1 = q.1 := by
        constructor
        · intro h; rw [h]
        · intro h; exact Prod.ext h (by rw [← hp_eq, ← hq_eq, h])
      by_cases h : p.1 = q.1 <;> simp [h, hiff]
    · have hne : p ≠ q := fun h => hq_eq (h ▸ hp_eq)
      rw [ite_eq_right hne]
      unfold hermBasisMat
      simp only [hq_eq, ↓reduceIte]
      split_ifs with hql
      · have hdiag : ¬((p.1 = q.1 ∧ p.1 = q.2) ∨ (p.1 = q.2 ∧ p.1 = q.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hq_eq (h1.symm.trans h2)
          · exact hq_eq (h2.symm.trans h1)
        simp [hdiag]
      · have h1 : ¬(p.1 = q.2 ∧ p.1 = q.1) := fun h => hq_eq (h.2.symm.trans h.1)
        have h2 : ¬(p.1 = q.1 ∧ p.1 = q.2) := fun h => hq_eq (h.1.symm.trans h.2)
        simp [h1, h2]
  · by_cases hp_lt : p.1 < p.2
    · have hP : hermBasisMat d p = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          Matrix.of fun a b => if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then 1 else 0 := by
        simp [hermBasisMat, hp_eq, hp_lt]
      rw [hP]
      have hsum : (∑ a : Fin d, ∑ b : Fin d,
          (((1 / Real.sqrt 2 : ℝ) : ℂ) •
            Matrix.of fun a b => if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then (1 : ℂ) else 0) a b *
            hermBasisMat d q b a) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (hermBasisMat d q p.2 p.1 + hermBasisMat d q p.1 p.2) := by
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hrow (a : Fin d) :
            (∑ b : Fin d, ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then (1 : ℂ) else 0) *
              hermBasisMat d q b a) =
            (if a = p.1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * hermBasisMat d q p.2 p.1 else 0) +
            (if a = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * hermBasisMat d q p.1 p.2 else 0) := by
          by_cases ha1 : a = p.1
          · subst ha1
            have ha2 : p.1 ≠ p.2 := hp_eq
            rw [ite_eq_left rfl, ite_eq_right ha2, add_zero, Finset.sum_eq_single p.2]
            · simp
            · intro b _ hb; simp [ha2, hb]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · by_cases ha2 : a = p.2
            · subst ha2
              rw [ite_eq_right ha1, ite_eq_left rfl, zero_add, Finset.sum_eq_single p.1]
              · simp
              · intro b _ hb; simp [ha1, hb]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [ite_eq_right ha1, ite_eq_right ha2, add_zero]
              refine Finset.sum_eq_zero fun b _ => by simp [ha1, ha2]
        simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hsum]
      by_cases hq_eq : q.1 = q.2
      · have hne : p ≠ q := fun h => hp_eq (h ▸ hq_eq)
        rw [ite_eq_right hne]
        have h1 : hermBasisMat d q p.2 p.1 = 0 := by
          simp only [hermBasisMat, hq_eq, ↓reduceIte, Matrix.of_apply]
          have : ¬(p.2 = q.2 ∧ p.1 = q.2) := fun h => hp_eq (h.2.trans h.1.symm)
          simp [this]
        have h2 : hermBasisMat d q p.1 p.2 = 0 := by
          simp only [hermBasisMat, hq_eq, ↓reduceIte, Matrix.of_apply]
          have : ¬(p.1 = q.2 ∧ p.2 = q.2) := fun h => hp_eq (h.1.trans h.2.symm)
          simp [this]
        simp [h1, h2]
      · by_cases hq_lt : q.1 < q.2
        · have hQ : hermBasisMat d q = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
              Matrix.of fun a b => if (a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1) then 1 else 0 := by
            simp [hermBasisMat, hq_eq, hq_lt]
          rw [hQ]
          by_cases hpq : p = q
          · subst hpq
            simp only [↓reduceIte, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, and_self,
              true_or, or_true, mul_one]
            have hre : (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ))).re =
                (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) * 2 := by
              rw [← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
              ring
            rw [hre, hsq2]; norm_num
          · rw [ite_eq_right hpq]
            have hc1 : ¬((p.2 = q.1 ∧ p.1 = q.2) ∨ (p.2 = q.2 ∧ p.1 = q.1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · omega
              · exact hpq (Prod.ext h2 h1)
            have hc2 : ¬((p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hpq (Prod.ext h1 h2)
              · omega
            simp [hc1, hc2]
        · have hne : p ≠ q := fun h => hq_lt (h ▸ hp_lt)
          rw [ite_eq_right hne]
          have hQ : hermBasisMat d q = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
              Matrix.of fun a b =>
                if a = q.2 ∧ b = q.1 then Complex.I
                else if a = q.1 ∧ b = q.2 then -Complex.I else 0 := by
            simp [hermBasisMat, hq_eq, hq_lt]
          rw [hQ]
          have hq_gt : q.2 < q.1 := lt_of_le_of_ne (not_lt.mp hq_lt) (Ne.symm hq_eq)
          simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          by_cases hsw : p.1 = q.2 ∧ p.2 = q.1
          · rcases hsw with ⟨h1, h2⟩
            simp [h1, h2, hq_eq]
          · have hc1 : ¬(p.2 = q.2 ∧ p.1 = q.1) := by omega
            have hc2 : ¬(p.2 = q.1 ∧ p.1 = q.2) := fun h => hsw ⟨h.2, h.1⟩
            have hc3 : ¬(p.1 = q.2 ∧ p.2 = q.1) := hsw
            have hc4 : ¬(p.1 = q.1 ∧ p.2 = q.2) := by omega
            simp [hc1, hc2, hc3, hc4]
    · have hp_gt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hp_lt) (Ne.symm hp_eq)
      have hP : hermBasisMat d p = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          Matrix.of fun a b =>
            if a = p.2 ∧ b = p.1 then Complex.I
            else if a = p.1 ∧ b = p.2 then -Complex.I else 0 := by
        simp [hermBasisMat, hp_eq, hp_lt]
      rw [hP]
      have hsum : (∑ a : Fin d, ∑ b : Fin d,
          (((1 / Real.sqrt 2 : ℝ) : ℂ) •
            Matrix.of fun a b =>
              if a = p.2 ∧ b = p.1 then Complex.I
              else if a = p.1 ∧ b = p.2 then -Complex.I else 0) a b *
            hermBasisMat d q b a) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (Complex.I * hermBasisMat d q p.1 p.2 - Complex.I * hermBasisMat d q p.2 p.1) := by
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hrow (a : Fin d) :
            (∑ b : Fin d, ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (if a = p.2 ∧ b = p.1 then Complex.I
               else if a = p.1 ∧ b = p.2 then -Complex.I else 0) *
              hermBasisMat d q b a) =
            (if a = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I * hermBasisMat d q p.1 p.2 else 0) +
            (if a = p.1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I) * hermBasisMat d q p.2 p.1 else 0) := by
          by_cases ha2 : a = p.2
          · subst ha2
            have ha1 : p.2 ≠ p.1 := Ne.symm hp_eq
            rw [ite_eq_left rfl, ite_eq_right ha1, add_zero, Finset.sum_eq_single p.1]
            · simp
            · intro b _ hb; simp [ha1, hb]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · by_cases ha1 : a = p.1
            · subst ha1
              rw [ite_eq_right ha2, ite_eq_left rfl, zero_add, Finset.sum_eq_single p.2]
              · simp [ha2]
              · intro b _ hb; simp [ha2, hb]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [ite_eq_right ha2, ite_eq_right ha1, add_zero]
              refine Finset.sum_eq_zero fun b _ => by simp [ha1, ha2]
        simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hsum]
      by_cases hq_eq : q.1 = q.2
      · have hne : p ≠ q := fun h => hp_eq (h ▸ hq_eq)
        rw [ite_eq_right hne]
        have h1 : hermBasisMat d q p.1 p.2 = 0 := by
          simp only [hermBasisMat, hq_eq, ↓reduceIte, Matrix.of_apply]
          have : ¬(p.1 = q.2 ∧ p.2 = q.2) := fun h => hp_eq (h.1.trans h.2.symm)
          simp [this]
        have h2 : hermBasisMat d q p.2 p.1 = 0 := by
          simp only [hermBasisMat, hq_eq, ↓reduceIte, Matrix.of_apply]
          have : ¬(p.2 = q.2 ∧ p.1 = q.2) := fun h => hp_eq (h.2.trans h.1.symm)
          simp [this]
        simp [h1, h2]
      · by_cases hq_lt : q.1 < q.2
        · have hne : p ≠ q := fun h => hp_lt (h ▸ hq_lt)
          rw [ite_eq_right hne]
          have hQ : hermBasisMat d q = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
              Matrix.of fun a b => if (a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1) then 1 else 0 := by
            simp [hermBasisMat, hq_eq, hq_lt]
          rw [hQ]
          simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          by_cases hsw : p.2 = q.1 ∧ p.1 = q.2
          · rcases hsw with ⟨h1, h2⟩
            simp [h1, h2]
          · have hc1 : ¬((p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · omega
              · exact hsw ⟨h2, h1⟩
            have hc2 : ¬((p.2 = q.1 ∧ p.1 = q.2) ∨ (p.2 = q.2 ∧ p.1 = q.1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hsw ⟨h1, h2⟩
              · omega
            simp [hc1, hc2]
        · have hq_gt : q.2 < q.1 := lt_of_le_of_ne (not_lt.mp hq_lt) (Ne.symm hq_eq)
          have hQ : hermBasisMat d q = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
              Matrix.of fun a b =>
                if a = q.2 ∧ b = q.1 then Complex.I
                else if a = q.1 ∧ b = q.2 then -Complex.I else 0 := by
            simp [hermBasisMat, hq_eq, hq_lt]
          rw [hQ]
          simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          by_cases hpq : p = q
          · subst hpq
            have hneq : ¬(p.1 = p.2 ∧ p.2 = p.1) := fun h => hp_eq h.1
            simp only [↓reduceIte, hneq, and_self]
            have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -Complex.I) -
                  Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) =
                ((2 * ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)) : ℝ) : ℂ) := by
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              push_cast
              simp only [one_div]
              calc
                (↑√2)⁻¹ * (Complex.I * ((↑√2)⁻¹ * -Complex.I) - Complex.I * ((↑√2)⁻¹ * Complex.I))
                    = -(↑√2)⁻¹ * (↑√2)⁻¹ * (Complex.I * Complex.I) -
                        (↑√2)⁻¹ * (↑√2)⁻¹ * (Complex.I * Complex.I) := by ring
                _ = 2 * ((↑√2)⁻¹ * (↑√2)⁻¹) := by rw [hI2]; ring
            rw [hval, Complex.ofReal_re, hsq2]
            norm_num
          · rw [ite_eq_right hpq]
            have hc1 : ¬(p.1 = q.2 ∧ p.2 = q.1) := by omega
            have hc2 : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun h => hpq (Prod.ext h.1 h.2)
            have hc3 : ¬(p.2 = q.2 ∧ p.1 = q.1) := fun h => hpq (Prod.ext h.2 h.1)
            have hc4 : ¬(p.2 = q.1 ∧ p.1 = q.2) := by omega
            simp [hc1, hc2, hc3, hc4]

/-- Explicit orthonormal basis of `HermitianMat (Fin d) ℂ` of cardinality `d²`. -/
def hermOrthonormalBasis (d : ℕ) : OrthonormalBasis (Fin d × Fin d) ℝ (HermitianMat (Fin d) ℂ) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (v := hermBasisElem d)
    (by
      rw [orthonormal_iff_ite]
      intro p q
      exact hermBasisElem_inner d p q)
    (by
      rw [Submodule.eq_bot_iff]
      intro A hA
      have horth (p : Fin d × Fin d) : ⟪hermBasisElem d p, A⟫_ℝ = 0 :=
        hA (hermBasisElem d p) (Submodule.subset_span ⟨p, rfl⟩)
      apply HermitianMat.ext
      ext a b
      have hH := A.H
      have hconj : star (A.mat b a) = A.mat a b := by
        have := congrFun (congrFun hH a) b
        simpa [Matrix.conjTranspose_apply] using this
      by_cases hab : a = b
      · subst hab
        have h0 := horth (a, a)
        rw [HermitianMat.inner_eq_re_trace] at h0
        have htr : (hermBasisMat d (a, a) * A.mat).trace = A.mat a a := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hermBasisMat, ↓reduceIte,
            Matrix.of_apply]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro j _ hj; simp [hj]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        change (hermBasisMat d (a, a) * A.mat).trace.re = 0 at h0
        rw [htr] at h0
        have him : (A.mat a a).im = 0 := by
          have := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        exact Complex.ext h0 him
      · have hsqrt_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
        have hre_zero (u v : Fin d) (huv : u < v) : (A.mat u v).re = 0 ∧ (A.mat u v).im = 0 := by
          have h1 := horth (u, v)
          have h2 := horth (v, u)
          rw [HermitianMat.inner_eq_re_trace] at h1 h2
          have hne : u ≠ v := ne_of_lt huv
          have hnot : ¬(v < u) := not_lt.mpr (le_of_lt huv)
          have htr1 : (hermBasisMat d (u, v) * A.mat).trace =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (A.mat v u + A.mat u v) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hermBasisMat, hne, huv,
              ↓reduceIte, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
            have hrow (i : Fin d) :
                (∑ j : Fin d, ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                  (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then (1 : ℂ) else 0) * A.mat j i) =
                (if i = u then ((1 / Real.sqrt 2 : ℝ) : ℂ) * A.mat v u else 0) +
                (if i = v then ((1 / Real.sqrt 2 : ℝ) : ℂ) * A.mat u v else 0) := by
              by_cases hu : i = u
              · subst hu
                rw [ite_eq_left rfl, ite_eq_right hne, add_zero, Finset.sum_eq_single v]
                · simp
                · intro j _ hj; simp [hne, hj]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · by_cases hv : i = v
                · subst hv
                  rw [ite_eq_right hu, ite_eq_left rfl, zero_add, Finset.sum_eq_single u]
                  · simp
                  · intro j _ hj; simp [hu, hj]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · rw [ite_eq_right hu, ite_eq_right hv, add_zero]
                  refine Finset.sum_eq_zero fun j _ => by simp [hu, hv]
            simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          have htr2 : (hermBasisMat d (v, u) * A.mat).trace =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * A.mat v u - Complex.I * A.mat u v) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hermBasisMat, hne.symm, hnot,
              ↓reduceIte, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
            have hrow (i : Fin d) :
                (∑ j : Fin d, ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                  (if i = u ∧ j = v then Complex.I
                   else if i = v ∧ j = u then -Complex.I else 0) * A.mat j i) =
                (if i = u then ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I * A.mat v u else 0) +
                (if i = v then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I) * A.mat u v else 0) := by
              by_cases hu : i = u
              · subst hu
                rw [ite_eq_left rfl, ite_eq_right hne, add_zero, Finset.sum_eq_single v]
                · simp
                · intro j _ hj; simp [hne, hj]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · by_cases hv : i = v
                · subst hv
                  rw [ite_eq_right hu, ite_eq_left rfl, zero_add, Finset.sum_eq_single u]
                  · simp [hu]
                  · intro j _ hj; simp [hu, hj]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · rw [ite_eq_right hu, ite_eq_right hv, add_zero]
                  refine Finset.sum_eq_zero fun j _ => by simp [hu, hv]
            simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          change (hermBasisMat d (u, v) * A.mat).trace.re = 0 at h1
          change (hermBasisMat d (v, u) * A.mat).trace.re = 0 at h2
          rw [htr1] at h1
          rw [htr2] at h2
          have hvu : A.mat v u = star (A.mat u v) := by
            have := congrFun (congrFun hH v) u
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hvu] at h1 h2
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub] at h1 h2
          constructor <;> nlinarith
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · obtain ⟨hre, him⟩ := hre_zero a b hlt
          exact Complex.ext hre him
        · obtain ⟨hre, him⟩ := hre_zero b a hgt
          have hba : A.mat b a = 0 := Complex.ext hre him
          rw [← hconj, hba, star_zero]
          rfl)

/-- The real vector space of `d × d` Hermitian matrices has dimension `d²`. -/
theorem finrank_hermitianMat (d : ℕ) :
    Module.finrank ℝ (HermitianMat (Fin d) ℂ) = d ^ 2 := by
  have h := (hermOrthonormalBasis d).toBasis.mk_eq_rank''
  rw [Module.finrank_eq_card_basis (hermOrthonormalBasis d).toBasis, Fintype.card_prod,
    Fintype.card_fin, pow_two]

/-! ## Section 2: General Rescaled Frames, Duals, MSE Matrix, and Loewner Optimality -/

/-- A dual frame `(D_i)` of a measurement frame `(e_i)` reconstructs every vector `x`
via `∑ i, ⟪e_i, x⟫ D_i = x` (Eq. (1)–(2)). -/
def IsDualFrame {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e D : I → V) : Prop :=
  ∀ x : V, (∑ i : I, ⟪e i, x⟫_ℝ • D i) = x

/-- Dual-frame symmetry: `∑ i, ⟪e_i, x⟫ D_i = x` for all `x` iff `∑ i, ⟪D_i, y⟫ e_i = y` for all `y`
(Eq. (1)). -/
theorem isDualFrame_iff_adjoint {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e D : I → V) :
    IsDualFrame e D ↔ ∀ y : V, (∑ i : I, ⟪D i, y⟫_ℝ • e i) = y := by
  constructor
  · intro h y
    apply ext_inner_right ℝ
    intro x
    rw [sum_inner]
    have h1 : (∑ i : I, ⟪⟪D i, y⟫_ℝ • e i, x⟫_ℝ) = ⟪∑ i : I, ⟪e i, x⟫_ℝ • D i, y⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, real_inner_smul_left, mul_comm]
    rw [h1, h x, real_inner_comm]
  · intro h x
    apply ext_inner_right ℝ
    intro y
    rw [sum_inner]
    have h1 : (∑ i : I, ⟪⟪e i, x⟫_ℝ • D i, y⟫_ℝ) = ⟪∑ i : I, ⟪D i, y⟫_ℝ • e i, x⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, real_inner_smul_left, mul_comm]
    rw [h1, h y, real_inner_comm]

/-- Appendix G Eqs. (G2)–(G4): for ANY strictly positive rescaling `α_i > 0` of a complete frame,
`weightedDual α e hα hic` is a valid dual frame of `e`. -/
theorem rescaledDual_isDualFrame {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (α : I → ℝ) (e : I → V) (hα : ∀ i, 0 < α i)
    (hic : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) :
    IsDualFrame e (weightedDual α e hα hic) :=
  weighted_dual_reconstruct α e hα hic

/-- Appendix A Eq. (A3): the superoperator trace of the weighted frame `F_α = ∑ P(e_i) / α_i`
equals `∑ ‖e_i‖² / α_i`. -/
theorem frame_superTrace {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (α : I → ℝ) (e : I → V) :
    LinearMap.trace ℝ V (frame α e) = ∑ i : I, ‖e i‖ ^ 2 / α i := by
  have heq : frame α e = ∑ i : I, (α i)⁻¹ • outerMap (e i) := by
    ext x
    simp only [frame, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
      outerMap_apply, smul_smul, div_eq_mul_inv, mul_comm]
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, superTrace_outerMap, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Appendix A Eq. (A7) & Appendix G Eq. (G7): the superoperator trace of the inverse weighted
frame `F_α⁻¹` equals `∑ α_i ‖μ̃_i^(α)‖²`. -/
theorem weightedFrameInverse_superTrace {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (α : I → ℝ) (e : I → V) (hα : ∀ i, 0 < α i)
    (hic : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) :
    LinearMap.trace ℝ V (weightedFrameInverse α e hα hic).toLinearMap =
      ∑ i : I, α i * ‖weightedDual α e hα hic i‖ ^ 2 := by
  have heq : (weightedFrameInverse α e hα hic).toLinearMap =
      ∑ i : I, α i • outerMap (weightedDual α e hα hic i) := by
    ext x
    simp only [LinearEquiv.coe_coe, LinearMap.sum_apply, LinearMap.smul_apply, outerMap_apply]
    exact (weighted_dual_second_moment α e hα hic x).symm
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, superTrace_outerMap, smul_eq_mul]

/-- State estimation Hilbert–Schmidt MSE `E_ρ = ∑ p_i ‖D_i - ρ‖²` (Eq. (4)). -/
def stateMSE {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : I → ℝ) (D : I → V) (ρ : V) : ℝ :=
  ∑ i : I, p i * ‖D i - ρ‖ ^ 2

/-- MSE superoperator `C_ρ = ∑ p_i P(D_i) - P(ρ)` (Eq. (10), Eq. (A12)). -/
def mseMap {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : I → ℝ) (D : I → V) (ρ : V) : V →ₗ[ℝ] V :=
  (∑ i : I, p i • outerMap (D i)) - outerMap ρ

/-- Eq. (B1) & Eq. (G5)–(G6): for ANY unbiased estimator (`∑ p_i D_i = ρ` and `∑ p_i = 1`),
`E[‖D - ρ‖²] = ∑ p_i ‖D_i‖² - ‖ρ‖²`. -/
theorem stateMSE_eq_second_sub_sq {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p : I → ℝ) (D : I → V) (ρ : V)
    (hp1 : ∑ i : I, p i = 1) (hunb : ∑ i : I, p i • D i = ρ) :
    stateMSE p D ρ = (∑ i : I, p i * ‖D i‖ ^ 2) - ‖ρ‖ ^ 2 := by
  unfold stateMSE
  have hexp (i : I) :
      p i * ‖D i - ρ‖ ^ 2 = p i * ‖D i‖ ^ 2 - 2 * ⟪p i • D i, ρ⟫_ℝ + p i * ‖ρ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← sum_inner, hunb, hp1, one_mul, real_inner_self_eq_norm_sq]
  ring

/-- Eq. (11): the superoperator trace of `mseMap p D ρ` equals `stateMSE p D ρ`. -/
theorem mseMap_trace_eq_stateMSE {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (p : I → ℝ) (D : I → V) (ρ : V)
    (hp1 : ∑ i : I, p i = 1) (hunb : ∑ i : I, p i • D i = ρ) :
    LinearMap.trace ℝ V (mseMap p D ρ) = stateMSE p D ρ := by
  rw [stateMSE_eq_second_sub_sq p D ρ hp1 hunb, mseMap, map_sub, map_sum, superTrace_outerMap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, superTrace_outerMap, smul_eq_mul]

/-- Eqs. (20)–(21) & Eq. (C11): the quadratic form `⟪O, C_ρ(O)⟫` equals the single-shot observable
variance `∑ p_i ⟪O, D_i⟫² - ⟪O, ρ⟫²`. -/
theorem mseMap_quadratic_eq_variance {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p : I → ℝ) (D : I → V) (ρ O : V) :
    ⟪O, mseMap p D ρ O⟫_ℝ = (∑ i : I, p i * ⟪O, D i⟫_ℝ ^ 2) - ⟪O, ρ⟫_ℝ ^ 2 := by
  simp only [mseMap, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    outerMap_apply, inner_sub_right, inner_sum, real_inner_smul_right, pow_two]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm O (D i)]
  · rw [real_inner_comm O ρ]

/-- Appendix A Eq. (A13), Eq. (12), and Appendix B Loewner optimality:
for a faithful reference `p_i > 0` (`p_i = ⟪e_i, ρ⟫`), the optimal dual `D_opt = weightedDual p e`
satisfies:
1. `C_ρ^opt = F_ρ⁻¹ - P(ρ)` (Eq. (A13));
2. Loewner dominance `⟪O, C_ρ^opt(O)⟫ ≤ ⟪O, C_ρ(O)⟫` for EVERY dual frame `D` and EVERY `O`;
3. Optimal Hilbert–Schmidt state error `E_ρ^opt = Tr(F_ρ⁻¹) - ‖ρ‖² ≤ E_ρ` (Eq. (12)). -/
theorem mseMap_optimal_loewner {V I : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (hic : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) (ρ : V) :
    let Dopt := weightedDual p e hp hic
    mseMap p Dopt ρ = (weightedFrameInverse p e hp hic).toLinearMap - outerMap ρ ∧
    (∀ D : I → V, IsDualFrame e D → ∀ O : V,
      ⟪O, mseMap p Dopt ρ O⟫_ℝ ≤ ⟪O, mseMap p D ρ O⟫_ℝ) ∧
    (∑ i : I, p i = 1 → (∀ i, ⟪e i, ρ⟫_ℝ = p i) →
      stateMSE p Dopt ρ =
        LinearMap.trace ℝ V (weightedFrameInverse p e hp hic).toLinearMap - ‖ρ‖ ^ 2 ∧
      ∀ D : I → V, IsDualFrame e D → stateMSE p Dopt ρ ≤ stateMSE p D ρ) := by
  dsimp only
  let Dopt := weightedDual p e hp hic
  have hCopt : mseMap p Dopt ρ = (weightedFrameInverse p e hp hic).toLinearMap - outerMap ρ := by
    unfold mseMap
    congr 1
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, outerMap_apply, LinearEquiv.coe_coe]
    exact weighted_dual_second_moment p e hp hic x
  have hloewner : ∀ D : I → V, IsDualFrame e D → ∀ O : V,
      ⟪O, mseMap p Dopt ρ O⟫_ℝ ≤ ⟪O, mseMap p D ρ O⟫_ℝ := by
    intro D hD O
    rw [mseMap_quadratic_eq_variance, mseMap_quadratic_eq_variance]
    refine sub_le_sub_right ?_ _
    let x := weightedFrameInverse p e hp hic O
    have hfx : frame p e x = O :=
      LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (frame p e) (frame_bijective p e hp hic)) O
    have hw_rec : (∑ i : I, ⟪O, D i⟫_ℝ • e i) = frame p e x := by
      rw [hfx]
      have hadj := (isDualFrame_iff_adjoint e D).mp hD O
      simpa only [real_inner_comm O] using hadj
    have hopt_coeff (i : I) : ⟪O, Dopt i⟫_ℝ = ⟪e i, x⟫_ℝ / p i := by
      rw [real_inner_comm]
      exact weighted_dual_coefficient p e hp hic i O
    simp_rw [hopt_coeff]
    exact coefficients_minimize p e hp x (fun i => ⟪O, D i⟫_ℝ) hw_rec
  refine ⟨hCopt, hloewner, fun hp1 hpe => ?_⟩
  have hunb_opt : ∑ i : I, p i • Dopt i = ρ := by
    have h := weighted_dual_reconstruct p e hp hic ρ
    simpa only [hpe] using h
  have hEopt : stateMSE p Dopt ρ =
      LinearMap.trace ℝ V (weightedFrameInverse p e hp hic).toLinearMap - ‖ρ‖ ^ 2 := by
    rw [← mseMap_trace_eq_stateMSE p Dopt ρ hp1 hunb_opt, hCopt, map_sub, superTrace_outerMap]
  refine ⟨hEopt, fun D hD => ?_⟩
  have hunb_D : ∑ i : I, p i • D i = ρ := by
    have h := hD ρ
    simpa only [hpe] using h
  rw [← mseMap_trace_eq_stateMSE p Dopt ρ hp1 hunb_opt,
      ← mseMap_trace_eq_stateMSE p D ρ hp1 hunb_D]
  let b := stdOrthonormalBasis ℝ V
  rw [superTrace_eq_sum_orthonormal b, superTrace_eq_sum_orthonormal b]
  exact Finset.sum_le_sum fun k _ => hloewner D hD (b k)

/-! ### Physical POVM Frame Properties & Canonical Maximally-Mixed Decomposition (§III, App. A) -/

/-- The identity matrix as a `HermitianMat (Fin d) ℂ`. -/
def idHerm (d : ℕ) : HermitianMat (Fin d) ℂ :=
  ⟨1, Matrix.isHermitian_one⟩

theorem idHerm_inner {d : ℕ} (X : HermitianMat (Fin d) ℂ) :
    ⟪idHerm d, X⟫_ℝ = X.trace := by
  rw [HermitianMat.inner_eq_re_trace]
  simp [idHerm, HermitianMat.trace]

theorem idHerm_norm_sq (d : ℕ) : ‖idHerm d‖ ^ 2 = (d : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, idHerm_inner]
  simp [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin]

/-- Appendix A Eq. (A4): for ANY physical POVM `E` and faithful density `ρ`,
`F_ρ(ρ) = I` and `F_ρ⁻¹(I) = ρ`. -/
theorem povm_frame_rho_eq_id {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (hp : ∀ i, 0 < (povmRecordLaw E ρ hρ).prob i)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0) :
    let p := (povmRecordLaw E ρ hρ).prob
    let ρH : HermitianMat (Fin d) ℂ := ⟨ρ, hρ.1.isHermitian⟩
    frame p (effectVector E) ρH = idHerm d ∧
    weightedFrameInverse p (effectVector E) hp hic (idHerm d) = ρH := by
  dsimp only
  let p := (povmRecordLaw E ρ hρ).prob
  let ρH : HermitianMat (Fin d) ℂ := ⟨ρ, hρ.1.isHermitian⟩
  have hFρ : frame p (effectVector E) ρH = idHerm d := by
    have he (i : J) : ⟪effectVector E i, ρH⟫_ℝ = p i := by
      rw [HermitianMat.inner_eq_re_trace]; rfl
    apply HermitianMat.ext
    change (∑ i : J, (⟪effectVector E i, ρH⟫_ℝ / p i) • effectVector E i).mat = (1 : Operator d)
    simp_rw [he]
    have hdiv (i : J) : p i / p i = 1 := div_self (hp i).ne'
    simp_rw [hdiv, one_smul]
    rw [HermitianMat.mat_finset_sum]
    change (∑ i : J, E.effect i) = 1
    exact E.effect_sum
  refine ⟨hFρ, ?_⟩
  have hinv := LinearEquiv.symm_apply_apply
    (LinearEquiv.ofBijective (frame p (effectVector E)) (frame_bijective p (effectVector E) hp hic)) ρH
  rw [← hFρ]
  exact hinv

/-- Canonical superoperator `F_{I/d} = d ∑_b P(μ_b) / Tr(μ_b)` (Eq. (15), Eq. (B17)). -/
def canonFrame {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  frame (fun i => (effectVector E i).trace / (d : ℝ)) (effectVector E)

/-- Orthogonal projector `Π_I(X) = (Tr(X) / d) • I` onto `span{I}` (Eq. (A9)). -/
def projId (d : ℕ) : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  ((d : ℝ)⁻¹) • outerMap (idHerm d)

/-- Orthogonal projector `Π_{H₀} = Id - Π_I` onto traceless Hermitian matrices (Eq. (19), Eq. (A10)). -/
def projTraceless (d : ℕ) : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  LinearMap.id - projId d

/-- Traceless sector of the canonical frame superoperator `F̃_{I/d} = Π_{H₀} F_{I/d} Π_{H₀}` (Eq. (23), Eq. (A10)). -/
def tracelessCanonFrame {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  (projTraceless d).comp ((canonFrame E).comp (projTraceless d))

theorem projId_apply {d : ℕ} (X : HermitianMat (Fin d) ℂ) :
    projId d X = (X.trace / (d : ℝ)) • idHerm d := by
  simp only [projId, LinearMap.smul_apply, outerMap_apply, idHerm_inner, smul_smul, div_eq_mul_inv,
    mul_comm]

theorem projTraceless_apply {d : ℕ} (X : HermitianMat (Fin d) ℂ) :
    projTraceless d X = X - (X.trace / (d : ℝ)) • idHerm d := by
  simp only [projTraceless, LinearMap.sub_apply, LinearMap.id_apply, projId_apply]

theorem projTraceless_trace {d : ℕ} (hd : 1 ≤ d) (X : HermitianMat (Fin d) ℂ) :
    (projTraceless d X).trace = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [projTraceless_apply, HermitianMat.trace_sub, HermitianMat.trace_smul]
  have htr1 : (idHerm d).trace = (d : ℝ) := by
    simp [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin]
  rw [htr1, div_mul_cancel₀ _ hd0, sub_self]

theorem projId_symm {d : ℕ} (X Y : HermitianMat (Fin d) ℂ) :
    ⟪projId d X, Y⟫_ℝ = ⟪X, projId d Y⟫_ℝ := by
  simp only [projId, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    outerMap_symm]

theorem projTraceless_symm {d : ℕ} (X Y : HermitianMat (Fin d) ℂ) :
    ⟪projTraceless d X, Y⟫_ℝ = ⟪X, projTraceless d Y⟫_ℝ := by
  simp only [projTraceless, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, projId_symm]

theorem projTraceless_idempotent {d : ℕ} (hd : 1 ≤ d) (X : HermitianMat (Fin d) ℂ) :
    projTraceless d (projTraceless d X) = projTraceless d X := by
  rw [projTraceless_apply, projTraceless_trace hd X, zero_div, zero_smul, sub_zero]

theorem projTraceless_norm_sq {d : ℕ} (hd : 1 ≤ d) (O : HermitianMat (Fin d) ℂ) :
    ‖projTraceless d O‖ ^ 2 = ‖O‖ ^ 2 - O.trace ^ 2 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [projTraceless_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    idHerm_norm_sq, real_inner_smul_right]
  rw [real_inner_comm (idHerm d) O, idHerm_inner]
  field_simp [hd0]
  ring

/-- Eqs. (14)–(15), (23)–(24), and Appendix A Eqs. (A8)–(A11):
For ANY physical POVM `E` (`1 ≤ d`, strictly positive effect traces `0 < Tr(μ_i)`):
1. `F_{I/d}(I) = d • I`;
2. `F_{I/d} = d • Π_I + F̃_{I/d}` (orthogonal identity/traceless block splitting);
3. When `E` is IC, `F_{I/d}⁻¹(I) = (1/d) • I`, `F_{I/d}⁻¹` preserves the traceless subspace,
   `⟪O, F_{I/d}⁻¹(O)⟫ = Tr(O)² / d² + ⟪Π_{H₀} O, F_{I/d}⁻¹(Π_{H₀} O)⟫`, and
   `Tr(F_{I/d}⁻¹) = 1/d + Tr(Π_{H₀} F_{I/d}⁻¹ Π_{H₀})`. -/
theorem canonFrame_orthogonal_decomposition {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    canonFrame E (idHerm d) = (d : ℝ) • idHerm d ∧
    canonFrame E = (d : ℝ) • projId d + tracelessCanonFrame E ∧
    (∀ hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0,
      let hp : ∀ i, 0 < (effectVector E i).trace / (d : ℝ) := fun i =>
        div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
      let Finv := (weightedFrameInverse (fun i => (effectVector E i).trace / (d : ℝ))
        (effectVector E) hp hic).toLinearMap
      Finv (idHerm d) = ((d : ℝ)⁻¹) • idHerm d ∧
      (∀ O : HermitianMat (Fin d) ℂ,
        ⟪O, Finv O⟫_ℝ = O.trace ^ 2 / (d : ℝ) ^ 2 +
          ⟪projTraceless d O, Finv (projTraceless d O)⟫_ℝ) ∧
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv =
        1 / (d : ℝ) +
          LinearMap.trace ℝ (HermitianMat (Fin d) ℂ)
            ((projTraceless d).comp (Finv.comp (projTraceless d)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hFid : canonFrame E (idHerm d) = (d : ℝ) • idHerm d := by
    apply HermitianMat.ext
    change (∑ i : J, (⟪effectVector E i, idHerm d⟫_ℝ /
      ((effectVector E i).trace / (d : ℝ))) • effectVector E i).mat =
      ((d : ℝ) • idHerm d).mat
    have hcoeff (i : J) :
        ⟪effectVector E i, idHerm d⟫_ℝ / ((effectVector E i).trace / (d : ℝ)) = (d : ℝ) := by
      rw [real_inner_comm, idHerm_inner]
      have hi : (effectVector E i).trace ≠ 0 := (htr i).ne'
      field_simp [hi, hd0]
    simp_rw [hcoeff, ← Finset.smul_sum]
    rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
    change (d : ℝ) • (∑ i : J, E.effect i) = (d : ℝ) • (1 : Operator d)
    rw [E.effect_sum]
  have hF_preserves_traceless (X : HermitianMat (Fin d) ℂ) (hX : X.trace = 0) :
      (canonFrame E X).trace = 0 := by
    rw [← idHerm_inner, real_inner_comm]
    have hsym : ⟪canonFrame E X, idHerm d⟫_ℝ = ⟪X, canonFrame E (idHerm d)⟫_ℝ :=
      frame_symm _ _ X (idHerm d)
    rw [hsym, hFid, real_inner_smul_right, real_inner_comm (idHerm d) X, idHerm_inner, hX, mul_zero]
  have hsplit : canonFrame E = (d : ℝ) • projId d + tracelessCanonFrame E := by
    ext1 X
    simp only [LinearMap.add_apply, LinearMap.smul_apply, tracelessCanonFrame, LinearMap.comp_apply]
    have hX_dec : X = projId d X + projTraceless d X := by
      simp [projTraceless]
    have h1 : canonFrame E (projId d X) = (d : ℝ) • projId d X := by
      rw [projId_apply, map_smul, hFid, smul_comm]
    have h2 : projTraceless d (canonFrame E (projTraceless d X)) =
        canonFrame E (projTraceless d X) := by
      rw [projTraceless_apply, hF_preserves_traceless _ (projTraceless_trace hd X), zero_div,
        zero_smul, sub_zero]
    conv_lhs => rw [hX_dec, map_add, h1]
    rw [h2]
  refine ⟨hFid, hsplit, fun hic => ?_⟩
  dsimp only
  set p := fun i => (effectVector E i).trace / (d : ℝ)
  have hp : ∀ i, 0 < p i := fun i => div_pos (htr i) hd_pos
  set Feq := LinearEquiv.ofBijective (frame p (effectVector E))
    (frame_bijective p (effectVector E) hp hic)
  set Finv := (weightedFrameInverse p (effectVector E) hp hic).toLinearMap
  have hFinv_id : Finv (idHerm d) = ((d : ℝ)⁻¹) • idHerm d := by
    have h := congrArg Feq.symm hFid
    change Feq.symm (Feq (idHerm d)) = Feq.symm ((d : ℝ) • idHerm d) at h
    rw [LinearEquiv.symm_apply_apply, map_smul] at h
    have h' := congrArg (fun Y => (d : ℝ)⁻¹ • Y) h.symm
    simpa [smul_smul, inv_mul_cancel₀ hd0, Finv, weightedFrameInverse, Feq] using h'
  have hFinv_symm (X Y : HermitianMat (Fin d) ℂ) : ⟪Finv X, Y⟫_ℝ = ⟪X, Finv Y⟫_ℝ := by
    have h := frame_symm p (effectVector E) (Feq.symm X) (Feq.symm Y)
    change ⟪Feq (Feq.symm X), Feq.symm Y⟫_ℝ = ⟪Feq.symm X, Feq (Feq.symm Y)⟫_ℝ at h
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hFinv_traceless (X : HermitianMat (Fin d) ℂ) (hX : X.trace = 0) :
      (Finv X).trace = 0 := by
    rw [← idHerm_inner, real_inner_comm, hFinv_symm, hFinv_id, real_inner_smul_right]
    rw [real_inner_comm (idHerm d) X, idHerm_inner, hX, mul_zero]
  have hFinv_split : Finv = ((d : ℝ)⁻¹) • projId d + (projTraceless d).comp (Finv.comp (projTraceless d)) := by
    ext1 X
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    have hX_dec : X = projId d X + projTraceless d X := by simp [projTraceless]
    have h1 : Finv (projId d X) = ((d : ℝ)⁻¹) • projId d X := by
      rw [projId_apply, map_smul, hFinv_id, smul_comm]
    have h2 : projTraceless d (Finv (projTraceless d X)) = Finv (projTraceless d X) := by
      rw [projTraceless_apply, hFinv_traceless _ (projTraceless_trace hd X), zero_div, zero_smul,
        sub_zero]
    conv_lhs => rw [hX_dec, map_add, h1]
    rw [h2]
  refine ⟨hFinv_id, fun O => ?_, ?_⟩
  · conv_lhs => rw [hFinv_split]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_add_right,
      real_inner_smul_right, projId_apply]
    rw [real_inner_comm (idHerm d) O, idHerm_inner, ← projTraceless_symm]
    congr 1
    field_simp [hd0]
  · conv_lhs => rw [hFinv_split]
    rw [map_add, map_smul, smul_eq_mul]
    congr 1
    have htr_pI : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (projId d) = 1 := by
      rw [projId, map_smul, superTrace_outerMap, idHerm_norm_sq, smul_eq_mul, inv_mul_cancel₀ hd0]
    rw [htr_pI, mul_one, one_div]

/-! ## Section 3: Appendix C — Scalar Observable Duality, Erratum `e001`, and Optimality -/

/-- Wrap a physical density operator as a `HermitianMat`. -/
def densityHerm {d : ℕ} (ρ : Operator d) (hρ : IsDensityOperator ρ) : HermitianMat (Fin d) ℂ :=
  ⟨ρ, hρ.1.isHermitian⟩

/-- Helper: every Hermitian matrix is uniquely determined by its trace pairings with all physical
density operators (spectral decomposition into rank-one projectors `|v_k⟩⟨v_k|`). -/
theorem hermitian_eq_of_density_inner {d : ℕ} (A B : HermitianMat (Fin d) ℂ)
    (h : ∀ (ρ : Operator d) (hρ : IsDensityOperator ρ),
      ⟪A, densityHerm ρ hρ⟫_ℝ = ⟪B, densityHerm ρ hρ⟫_ℝ) : A = B := by
  let D : HermitianMat (Fin d) ℂ := A - B
  have hD_zero : ∀ (ρ : Operator d) (hρ : IsDensityOperator ρ),
      ⟪D, densityHerm ρ hρ⟫_ℝ = 0 := fun ρ hρ => by
    change ⟪A - B, densityHerm ρ hρ⟫_ℝ = 0
    rw [inner_sub_left, h ρ hρ, sub_self]
  -- Every unit vector v gives a pure density matrix |v⟩⟨v| with ⟪D, |v⟩⟨v|⟫ = Re(v† D v) = 0.
  have hquad (v : Fin d → ℂ) (hv : ∑ i : Fin d, ‖v i‖ ^ 2 = 1) :
      (star v ⬝ᵥ D.mat.mulVec v).re = 0 := by
    let P : Operator d := Matrix.vecMulVec v (star v)
    have hP_psd : P.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
      · ext i j; simp [P, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      · have hval : star w ⬝ᵥ P.mulVec w =
            (∑ i : Fin d, star (w i) * v i) * star (∑ i : Fin d, star (w i) * v i) := by
          simp only [dotProduct, Matrix.mulVec, P, Matrix.vecMulVec_apply, Pi.star_apply,
            Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hval, Complex.star_def, Complex.mul_conj']
        exact_mod_cast (sq_nonneg ‖∑ i : Fin d, star (w i) * v i‖)
    have hP_tr : P.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, P, Matrix.vecMulVec_apply, Pi.star_apply]
      have hterm (i : Fin d) : v i * star (v i) = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hterm, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
    have hP_dens : IsDensityOperator P := ⟨hP_psd, hP_tr⟩
    have h0 := hD_zero P hP_dens
    rw [HermitianMat.inner_eq_re_trace] at h0
    have htr_eq : (D.mat * P).trace = star v ⬝ᵥ D.mat.mulVec v := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change (D.mat * P).trace.re = 0 at h0
    rwa [htr_eq] at h0
  -- All eigenvalues of D are 0 because each eigenvector is a unit vector.
  have heig_zero (k : Fin d) : D.H.eigenvalues k = 0 := by
    let v : Fin d → ℂ := fun i => D.H.eigenvectorBasis k i
    have hv_norm : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      have hn : ‖D.H.eigenvectorBasis k‖ = 1 := D.H.eigenvectorBasis.orthonormal.1 k
      have hsq : ‖D.H.eigenvectorBasis k‖ ^ 2 = ∑ i : Fin d, ‖v i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [← hsq, hn, one_pow]
    have hmul : D.mat.mulVec v = ((D.H.eigenvalues k : ℝ) : ℂ) • v :=
      D.H.mulVec_eigenvectorBasis k
    have h0 := hquad v hv_norm
    rw [hmul, dotProduct_smul, smul_eq_mul] at h0
    have hvv : star v ⬝ᵥ v = 1 := by
      simp only [dotProduct, Pi.star_apply]
      have hterm (i : Fin d) : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hterm, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
    rw [hvv, mul_one, Complex.ofReal_re] at h0
    exact h0
  have hD_eq : D = 0 := by
    apply HermitianMat.ext
    change D.mat = 0
    rw [D.H.spectral_theorem]
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ D.H.eigenvalues) = (0 : Operator d) := by
      ext i j; by_cases hij : i = j <;> simp [hij, heig_zero]
    rw [hdiag]
    simp
  exact sub_eq_zero.mp hD_eq

/-- Appendix C Eq. (C1): a scalar estimator `ô : J → ℝ` is unbiased for `O` on ALL physical
density matrices iff `∑ i, ô i • μ_i = O`. -/
theorem scalar_unbiased_iff_reconstruct {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (O : HermitianMat (Fin d) ℂ) (ohat : J → ℝ) :
    (∀ (ρ : Operator d) (hρ : IsDensityOperator ρ),
      (povmRecordLaw E ρ hρ).expect ohat = (O.mat * ρ).trace.re) ↔
    (∑ i : J, ohat i • effectVector E i) = O := by
  constructor
  · intro hunb
    apply hermitian_eq_of_density_inner
    intro ρ hρ
    have he (i : J) : ⟪effectVector E i, densityHerm ρ hρ⟫_ℝ = (povmRecordLaw E ρ hρ).prob i := by
      rw [HermitianMat.inner_eq_re_trace]; rfl
    rw [sum_inner]
    simp_rw [real_inner_smul_left, he, mul_comm (ohat _)]
    change (povmRecordLaw E ρ hρ).expect ohat = ⟪O, densityHerm ρ hρ⟫_ℝ
    rw [hunb ρ hρ, HermitianMat.inner_eq_re_trace]
    rfl
  · intro hrec ρ hρ
    exact reconstruction_mean E ρ hρ O ohat hrec

/-- Repaired Appendix C Eq. (C1): for EVERY IC-POVM `E`, EVERY **nonzero** Hermitian observable
`O ≠ 0`, and EVERY unbiased scalar estimator `ohat`, there exists a valid dual frame `D` of `E`
such that `ohat i = ⟪O, D i⟫_ℝ` for all outcomes `i`. -/
theorem scalar_unbiased_exists_dual_of_ne_zero {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (O : HermitianMat (Fin d) ℂ) (hO : O ≠ 0) (ohat : J → ℝ)
    (hunb : ∀ (ρ : Operator d) (hρ : IsDensityOperator ρ),
      (povmRecordLaw E ρ hρ).expect ohat = (O.mat * ρ).trace.re) :
    ∃ D : J → HermitianMat (Fin d) ℂ,
      IsDualFrame (effectVector E) D ∧ ∀ i : J, ohat i = ⟪O, D i⟫_ℝ := by
  have hrec : (∑ i : J, ohat i • effectVector E i) = O :=
    (scalar_unbiased_iff_reconstruct E O ohat).mp hunb
  let D0 := weightedDual (fun i => (effectVector E i).trace) (effectVector E) htr hic
  have hD0 : IsDualFrame (effectVector E) D0 :=
    weighted_dual_reconstruct _ (effectVector E) htr hic
  have hnorm_pos : 0 < ‖O‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hO)
  let D : J → HermitianMat (Fin d) ℂ := fun i =>
    D0 i + ((ohat i - ⟪O, D0 i⟫_ℝ) / ‖O‖ ^ 2) • O
  refine ⟨D, ?_, fun i => ?_⟩
  · intro X
    simp only [D, smul_add, Finset.sum_add_distrib, hD0 X]
    have hcoeff_zero : (∑ i : J, ⟪effectVector E i, X⟫_ℝ •
        (((ohat i - ⟪O, D0 i⟫_ℝ) / ‖O‖ ^ 2) • O)) = 0 := by
      simp_rw [smul_smul, ← Finset.sum_smul]
      have hsum0 : (∑ i : J, ⟪effectVector E i, X⟫_ℝ * ((ohat i - ⟪O, D0 i⟫_ℝ) / ‖O‖ ^ 2)) = 0 := by
        have h1 : (∑ i : J, ⟪effectVector E i, X⟫_ℝ * (ohat i - ⟪O, D0 i⟫_ℝ)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hL : (∑ i : J, ⟪effectVector E i, X⟫_ℝ * ohat i) = ⟪O, X⟫_ℝ := by
            rw [← hrec, sum_inner]
            refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_comm]
          have hR : (∑ i : J, ⟪effectVector E i, X⟫_ℝ * ⟪O, D0 i⟫_ℝ) = ⟪O, X⟫_ℝ := by
            conv_rhs => rw [← hD0 X, inner_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
          rw [hL, hR, sub_self]
        have hpull : (∑ i : J, ⟪effectVector E i, X⟫_ℝ * ((ohat i - ⟪O, D0 i⟫_ℝ) / ‖O‖ ^ 2)) =
            (∑ i : J, ⟪effectVector E i, X⟫_ℝ * (ohat i - ⟪O, D0 i⟫_ℝ)) / ‖O‖ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, h1, zero_div]
      rw [hsum0, zero_smul]
    rw [hcoeff_zero, add_zero]
  · simp only [D, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ hnorm_pos.ne']
    ring

/-- Erratum `e001` (Appendix C zero-observable boundary): for `O = 0`, `splitScalarPOVM` is an
informationally complete 1D POVM with a nonzero unbiased scalar estimator `zeroObservableScore`
that cannot be written as `⟪0, G b⟫_ℝ` for any outcome frame `G` (directly invoking locked Qatlib
`GenFrameShad23.MainResults.zero_observable_score_boundary`). -/
theorem scalar_zero_observable_erratum_e001 :
    (∀ A : HermitianMat (Fin 1) ℂ, (∀ i, ⟪effectVector splitScalarPOVM i, A⟫_ℝ = 0) → A = 0) ∧
    IsDensityOperator (1 : Operator 1) ∧
    (∀ (ρ : Operator 1) (hρ : IsDensityOperator ρ),
      (povmRecordLaw splitScalarPOVM ρ hρ).expect zeroObservableScore =
        (Matrix.trace ((0 : Operator 1) * ρ)).re) ∧
    ¬ (∃ G : Bool → HermitianMat (Fin 1) ℂ,
      ∀ b, zeroObservableScore b = ⟪G b, (0 : HermitianMat (Fin 1) ℂ)⟫_ℝ) :=
  ⟨split_scalar_informationally_complete, split_scalar_identity_is_density,
    zero_observable_score_boundary.1, zero_observable_score_boundary.2⟩

/-- Appendix C Eqs. (C9)–(C10): on any faithful reference `ρ`, EVERY unbiased scalar estimator
`ohat` for `O` satisfies `Var[ohat | ρ] ≥ ⟪O, C_ρ^opt(O)⟫_ℝ`, with equality iff
`∀ i, ohat i = ⟪O, μ̃_i^(ρ)⟫_ℝ`. -/
theorem scalar_optimal_variance_iff {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (hp : ∀ i, 0 < (povmRecordLaw E ρ hρ).prob i)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (O : HermitianMat (Fin d) ℂ) (ohat : J → ℝ)
    (hunb : ∀ (σ : Operator d) (hσ : IsDensityOperator σ),
      (povmRecordLaw E σ hσ).expect ohat = (O.mat * σ).trace.re) :
    let p := (povmRecordLaw E ρ hρ).prob
    let Dopt := weightedDual p (effectVector E) hp hic
    let ρH : HermitianMat (Fin d) ℂ := ⟨ρ, hρ.1.isHermitian⟩
    ⟪O, mseMap p Dopt ρH O⟫_ℝ ≤ (povmRecordLaw E ρ hρ).variance ohat ∧
    ((povmRecordLaw E ρ hρ).variance ohat = ⟪O, mseMap p Dopt ρH O⟫_ℝ ↔
      ∀ i : J, ohat i = ⟪O, Dopt i⟫_ℝ) := by
  dsimp only
  let p := (povmRecordLaw E ρ hρ).prob
  let e := effectVector E
  let Dopt := weightedDual p e hp hic
  let ρH : HermitianMat (Fin d) ℂ := ⟨ρ, hρ.1.isHermitian⟩
  have hrec : (∑ i : J, ohat i • e i) = O := (scalar_unbiased_iff_reconstruct E O ohat).mp hunb
  let x := weightedFrameInverse p e hp hic O
  have hfx : frame p e x = O :=
    LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (frame p e) (frame_bijective p e hp hic)) O
  have hopt_c (i : J) : ⟪O, Dopt i⟫_ℝ = ⟪e i, x⟫_ℝ / p i := by
    rw [real_inner_comm]
    exact weighted_dual_coefficient p e hp hic i O
  have hgap := second_moment_gap p e hp x ohat (hrec.trans hfx.symm)
  have hmean : (povmRecordLaw E ρ hρ).expect ohat = ⟪O, ρH⟫_ℝ := by
    rw [hunb ρ hρ, HermitianMat.inner_eq_re_trace]; rfl
  have hvar_diff :
      (povmRecordLaw E ρ hρ).variance ohat - ⟪O, mseMap p Dopt ρH O⟫_ℝ =
      ∑ i : J, p i * (ohat i - ⟪O, Dopt i⟫_ℝ) ^ 2 := by
    rw [FinDist.variance_eq_expect_sq_sub, hmean, mseMap_quadratic_eq_variance]
    simp_rw [hopt_c]
    have h1 : (povmRecordLaw E ρ hρ).expect (fun i => ohat i ^ 2) = ∑ i : J, p i * ohat i ^ 2 := rfl
    rw [h1]
    linarith [hgap]
  have hnn : 0 ≤ ∑ i : J, p i * (ohat i - ⟪O, Dopt i⟫_ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hz : (∑ i : J, p i * (ohat i - ⟪O, Dopt i⟫_ℝ) ^ 2) = 0 := by linarith
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))).mp
      hz i (Finset.mem_univ i)
    have hsq := (mul_eq_zero.mp hi).resolve_left (hp i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hall
    have hz : (∑ i : J, p i * (ohat i - ⟪O, Dopt i⟫_ℝ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i, sub_self, zero_pow (by norm_num), mul_zero]
    linarith

/-! ## Section 4: Appendix H.3 Concrete Single-Qubit Minimal IC-POVM Example (Eqs. (H5)–(H12)) -/

/-- The 4 effects of Appendix H.3 Eq. (H5):
`μ₀ = P₀ / 3`, `μ₁ = P₊ / 3`, `μ₂ = P_R / 3`, `μ₃ = I - μ₀ - μ₁ - μ₂`. -/
def toyEffect (i : Fin 4) : Operator 2 :=
  match i with
  | 0 => (1 / 6 : ℂ) • (pauli1 (false, false) + pauli1 (true, false))
  | 1 => (1 / 6 : ℂ) • (pauli1 (false, false) + pauli1 (false, true))
  | 2 => (1 / 6 : ℂ) • (pauli1 (false, false) + pauli1 (true, true))
  | 3 => (1 / 6 : ℂ) • ((3 : ℂ) • pauli1 (false, false) -
      pauli1 (true, false) - pauli1 (false, true) - pauli1 (true, true))

/-- The 4 canonical dual operators of Appendix H.3 Eq. (H8):
`μ̃₀ = (I - X - Y + 5Z)/2`, `μ̃₁ = (I + 5X - Y - Z)/2`,
`μ̃₂ = (I - X + 5Y - Z)/2`, `μ̃₃ = (I - X - Y - Z)/2`. -/
def toyDual (i : Fin 4) : Operator 2 :=
  match i with
  | 0 => (1 / 2 : ℂ) • (pauli1 (false, false) - pauli1 (false, true) -
      pauli1 (true, true) + (5 : ℂ) • pauli1 (true, false))
  | 1 => (1 / 2 : ℂ) • (pauli1 (false, false) + (5 : ℂ) • pauli1 (false, true) -
      pauli1 (true, true) - pauli1 (true, false))
  | 2 => (1 / 2 : ℂ) • (pauli1 (false, false) - pauli1 (false, true) +
      (5 : ℂ) • pauli1 (true, true) - pauli1 (true, false))
  | 3 => (1 / 2 : ℂ) • (pauli1 (false, false) - pauli1 (false, true) -
      pauli1 (true, true) - pauli1 (true, false))

/-- Machine-checked verification of Appendix H.3 Eqs. (H5), (H8)–(H12):
- `∑_i μ_i = I`, `Tr(μ_i) = 1/3` for `i < 3` and `Tr(μ_3) = 1`;
- Exact biorthogonality `Tr(μ_i μ̃_j) = δ_{ij}` (unique dual frame of a minimal IC-POVM);
- `Z`-estimator values `ô(0) = 5`, `ô(1) = ô(2) = ô(3) = -1` (Eq. (H9));
- Exact variances `Var[Z | P₀] = 8` (Eq. (H10)), `Var[Z | P₁] = 0`, `Var[X | P₁] = Var[Y | P₁] = 5` (Eq. (H11));
- Exact `A`-operator for `O = X`: `A_X = ∑_i Tr(X μ̃_i)² μ_i = [[5, 4], [4, 5]]` (Eq. (H12)). -/
theorem appendixH_toy_icpovm_verification :
    (∑ i : Fin 4, toyEffect i) = 1 ∧
    (∀ i j : Fin 4, (toyEffect i * toyDual j).trace = if i = j then 1 else 0) ∧
    ((pauli1 (true, false) * toyDual 0).trace = 5 ∧
     (pauli1 (true, false) * toyDual 1).trace = -1 ∧
     (pauli1 (true, false) * toyDual 2).trace = -1 ∧
     (pauli1 (true, false) * toyDual 3).trace = -1) ∧
    (let P0 : Operator 2 := (1 / 2 : ℂ) • (pauli1 (false, false) + pauli1 (true, false))
     let P1 : Operator 2 := (1 / 2 : ℂ) • (pauli1 (false, false) - pauli1 (true, false))
     let varOf := fun (ρ O : Operator 2) =>
       (∑ i : Fin 4, (toyEffect i * ρ).trace * (O * toyDual i).trace ^ 2) - (O * ρ).trace ^ 2
     varOf P0 (pauli1 (true, false)) = 8 ∧
     varOf P1 (pauli1 (true, false)) = 0 ∧
     varOf P1 (pauli1 (false, true)) = 5 ∧
     varOf P1 (pauli1 (true, true)) = 5) ∧
    (∑ i : Fin 4, ((pauli1 (false, true) * toyDual i).trace ^ 2) • toyEffect i) =
      Matrix.of ![![(5 : ℂ), 4], ![4, 5]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp [toyEffect, pauli1] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp [toyEffect, toyDual, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        pauli1]; try ring_nf; try norm_num [Complex.I_sq])
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [toyDual, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauli1]; ring)
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [Fin.sum_univ_four, toyEffect, toyDual, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, pauli1]; try ring_nf; try norm_num [Complex.I_sq])
  · ext a b
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      (simp [toyEffect, toyDual, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        pauli1]; ring_nf)

end QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
