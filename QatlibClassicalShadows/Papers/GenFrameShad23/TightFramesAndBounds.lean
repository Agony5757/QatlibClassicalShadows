/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
public import QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
public import QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Measurement Frames: Tight Frames, Spectral Bounds, and 3-Design Variance

Formalization of Innocenti, Lorenzo, Palmisano, Albarelli, Ferraro, Paternostro, and Palma,
*Shadow tomography on general measurement frames*, PRX Quantum **4**, 040328 (2023)
(`arXiv:2301.13229v3`), Sections III–V and Appendices D–F:

1. **Appendix D (Eqs. (17)–(19), (D1)–(D14))**: Choi isomorphism and partial transpose linking
   tight rank-1 IC-POVMs `F_{I/d} = (d/(d+1)) (P(I) + Id)` with weighted complex projective
   2-designs `∑_b w_b P(ψ_b)^{⊗2} = (1/(d+1)) (I + W)`, together with closed-form canonical
   inverse, canonical dual `μ̃^can_b = (d+1) P(ψ_b) - I`, and MSE matrix `C_{I/d} = ((d+1)/d) Π_{H₀}`.
2. **Appendix D (Eqs. (16), (D15)–(D22))**: Spectral decomposition of `F̃_{I/d}` on the
   `(d² - 1)`-dimensional traceless Hermitian subspace, effect-purity inequality `Tr(F_{I/d}) ≤ d²`
   and `℘ ∈ [1/d, 1]`, Cauchy–Schwarz lower bound `Tr(F̃_{I/d}⁻¹) ≥ (d² - 1)² / Tr(F̃_{I/d})`,
   general average-purity bound (Eq. (D21)), and universal isospectral MSE lower bound
   `E_ρ ≥ d² + d - 1 - Tr(ρ²)` across all state-independent dual frames.
3. **Section IV & Appendices E–F (Eqs. (22)–(27), (E1)–(E20), (F1)–(F10))**: Exact isospectral
   variance `Var[ô | P, O]`, Rayleigh eigenvalue bounds, exact moment upper bound `λ₁ ≤ λ₁*`
   (Eqs. (26), (E15)–(E16)), tight rank-1 exact scaling for projectors / unit traceless / Pauli
   observables, and doubly-averaged observable variance bounds (Eqs. (F1)–(F10)).
4. **Section V (Eqs. (28)–(37))**: State-dependent variance operator `A = ∑_b ⟪O, μ̃_b⟫² μ_b`,
   spectral worst/best-case bounds, weighted complex projective 3-design exact non-averaged
   variance (Eq. (36)), and dimension-independent worst-case bound
   `Var[ô | ρ] ≤ Tr(O²) + 2 λ_max(O²) ≤ 3 Tr(O²)` (Eq. (37)).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls

namespace QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds

private theorem hermitianMat_trace_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → HermitianMat (Fin d) ℂ) :
    (∑ i ∈ s, f i).trace = ∑ i ∈ s, (f i).trace := by
  change ((∑ i ∈ s, f i).mat).trace.re = ∑ i ∈ s, ((f i).mat).trace.re
  rw [HermitianMat.mat_finset_sum, Matrix.trace_sum, Complex.re_sum]

private theorem posSemidef_real_smul {d : ℕ} {M : Operator d} (hM : M.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : (((r : ℝ) : ℂ) • M).PosSemidef := by
  let S : Operator d := ((Real.sqrt r : ℝ) : ℂ) • (1 : Operator d)
  have hS : S * M * Sᴴ = ((r : ℝ) : ℂ) • M := by
    simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  rw [← hS]
  exact hM.mul_mul_conjTranspose_same S

private theorem finitePOVM_effect_posSemidef {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (i : J) : (E.effect i).PosSemidef := by
  rw [E.effect_eq_factor i]
  exact posSemidef_real_smul (Matrix.posSemidef_conjTranspose_mul_self (E.factor i))
    (E.weight_nonneg i)

private theorem povm_inner_sum_eq_trace {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (X : HermitianMat (Fin d) ℂ) :
    (∑ i : J, ⟪effectVector E i, X⟫_ℝ) = X.trace := by
  have hsum : (∑ i : J, effectVector E i) = idHerm d := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    change ∑ i : J, E.effect i = 1
    exact E.effect_sum
  rw [← sum_inner, hsum, idHerm_inner]

/-! ## Section 1: Choi Isomorphism, Partial Transpose, and Weighted 2-Designs (App. D) -/

/-- Choi operator `J(Φ) = ∑_{i,j} Φ(|i⟩⟨j|) ⊗ |i⟩⟨j|` of a complex-linear superoperator
`Φ : Operator d →ₗ[ℂ] Operator d` (Appendix D, Eq. (D3)). -/
def choiOp {d : ℕ} (Φ : Operator d →ₗ[ℂ] Operator d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun r c => Φ (Matrix.single r.2 c.2 (1 : ℂ)) r.1 c.1

/-- Partial transpose on the second tensor factor `(M^{T_B})_{(r₁,r₂),(c₁,c₂)} = M_{(r₁,c₂),(c₁,r₂)}`
(Appendix D, Eq. (D5)). -/
def partialTransposeRight {d : ℕ} (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun r c => M (r.1, c.2) (c.1, r.2)

theorem partialTransposeRight_involutive {d : ℕ} (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    partialTransposeRight (partialTransposeRight M) = M := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  rfl

theorem choiOp_injective {d : ℕ} {Φ Ψ : Operator d →ₗ[ℂ] Operator d}
    (h : choiOp Φ = choiOp Ψ) : Φ = Ψ := by
  ext X r₁ c₁
  have hX : X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij := congr_fun (congr_fun h (r₁, i)) (c₁, j)
  simp only [choiOp, Matrix.of_apply] at hij
  rw [hij]

/-- Complex-linear outer superoperator `X ↦ Tr(A X) • B` on `Operator d`. -/
def complexOuter {d : ℕ} (A B : Operator d) : Operator d →ₗ[ℂ] Operator d where
  toFun X := (A * X).trace • B
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul]; rfl

theorem choiOp_partialTranspose_complexOuter {d : ℕ} (A B : Operator d) :
    partialTransposeRight (choiOp (complexOuter A B)) = B ⊗ₖ A := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [partialTransposeRight, choiOp, complexOuter, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  have htr : (A * Matrix.single c₂ r₂ (1 : ℂ)).trace = A r₂ c₂ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single c₂]
      · simp
      · intro k _ hk; simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff]; intro h; exact absurd h.1.symm hk
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff]; intro h; exact absurd h.2.symm hi
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [htr, mul_comm]

theorem choiOp_partialTranspose_id {d : ℕ} :
    partialTransposeRight (choiOp (LinearMap.id : Operator d →ₗ[ℂ] Operator d)) =
      swapOp (Fin d) := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [partialTransposeRight, choiOp, LinearMap.id_apply, Matrix.of_apply,
    Matrix.single_apply, swapOp, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : c₂ = r₁ ∧ r₂ = c₁
  · rcases h with ⟨h1, h2⟩
    subst h1; subst h2; simp
  · have h' : ¬(r₂ = c₁ ∧ r₁ = c₂) := fun ⟨a, b⟩ => h ⟨b.symm, a⟩
    simp [h, h']

theorem choiOp_partialTranspose_traceId {d : ℕ} :
    partialTransposeRight (choiOp (complexOuter (1 : Operator d) (1 : Operator d))) =
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  rw [choiOp_partialTranspose_complexOuter]
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  by_cases h1 : r₁ = c₁ <;> by_cases h2 : r₂ = c₂ <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, h1, h2]

/-- Complexification of `canonFrame E` for a POVM `E`:
`X ↦ ∑_i ((d / Tr(μ_i)) : ℂ) • Tr(μ_i X) • μ_i`. -/
def canonFrameComplex {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    Operator d →ₗ[ℂ] Operator d :=
  ∑ i : J, (((d : ℝ) / (effectVector E i).trace : ℝ) : ℂ) •
    complexOuter (E.effect i) (E.effect i)

private theorem herm_inner_complex_eq_trace {d : ℕ} (A X : HermitianMat (Fin d) ℂ) :
    ((⟪A, X⟫_ℝ : ℝ) : ℂ) = (A.mat * X.mat).trace := by
  rw [HermitianMat.inner_eq_re_trace]
  have htr_conj : star ((A.mat * X.mat).trace) = (A.mat * X.mat).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.H.eq, X.H.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp htr_conj

theorem canonFrameComplex_on_hermitian {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X : HermitianMat (Fin d) ℂ) :
    canonFrameComplex E X.mat = (canonFrame E X).mat := by
  simp only [canonFrameComplex, LinearMap.sum_apply, LinearMap.smul_apply, complexOuter,
    LinearMap.coe_mk, AddHom.coe_mk]
  change ∑ i : J, (((d : ℝ) / (effectVector E i).trace : ℝ) : ℂ) •
      ((E.effect i * X.mat).trace • E.effect i) =
    (∑ i : J, (⟪effectVector E i, X⟫_ℝ / ((effectVector E i).trace / (d : ℝ))) •
      effectVector E i).mat
  rw [HermitianMat.mat_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HermitianMat.mat_smul]
  have htr : (E.effect i * X.mat).trace = ((⟪effectVector E i, X⟫_ℝ : ℝ) : ℂ) :=
    (herm_inner_complex_eq_trace (effectVector E i) X).symm
  rw [htr, smul_smul]
  have hcoef : (((d : ℝ) / (effectVector E i).trace : ℝ) : ℂ) * ((⟪effectVector E i, X⟫_ℝ : ℝ) : ℂ) =
      (((⟪effectVector E i, X⟫_ℝ / ((effectVector E i).trace / (d : ℝ)) : ℝ) : ℂ)) := by
    push_cast
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [hcoef]
  ext a b
  change (((⟪effectVector E i, X⟫_ℝ / ((effectVector E i).trace / (d : ℝ)) : ℝ) : ℂ) *
      E.effect i a b) =
    (((⟪effectVector E i, X⟫_ℝ / ((effectVector E i).trace / (d : ℝ)) : ℝ) : ℂ) *
      (effectVector E i).mat a b)
  rfl

private theorem complexLinear_eq_of_eq_on_hermitian {d : ℕ}
    {Φ Ψ : Operator d →ₗ[ℂ] Operator d}
    (h : ∀ H : HermitianMat (Fin d) ℂ, Φ H.mat = Ψ H.mat) : Φ = Ψ := by
  ext X r c
  let H1mat : Operator d := ((1 / 2 : ℂ)) • (X + Xᴴ)
  let H2mat : Operator d := (-(Complex.I / 2)) • (X - Xᴴ)
  have hH1 : H1mat.IsHermitian := by
    show ((1 / 2 : ℂ) • (X + Xᴴ))ᴴ = (1 / 2 : ℂ) • (X + Xᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
  have hH2 : H2mat.IsHermitian := by
    show ((-(Complex.I / 2)) • (X - Xᴴ))ᴴ = (-(Complex.I / 2)) • (X - Xᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hc : star (-(Complex.I / 2)) = Complex.I / 2 := by
      simp [star_div₀]
      ring
    rw [hc]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hdec : X = H1mat + Complex.I • H2mat := by
    ext a b
    simp only [H1mat, H2mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      X a b = (1 / 2 : ℂ) * (X a b + Xᴴ a b) + (1 / 2 : ℂ) * (X a b - Xᴴ a b) := by ring
      _ = (1 / 2 : ℂ) * (X a b + Xᴴ a b) +
            Complex.I * (-(Complex.I / 2) * (X a b - Xᴴ a b)) := by
          have : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
            calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
              _ = 1 / 2 := by rw [hI2]; norm_num
          rw [← mul_assoc, this]
  have h1 : Φ H1mat = Ψ H1mat := h ⟨H1mat, hH1⟩
  have h2 : Φ H2mat = Ψ H2mat := h ⟨H2mat, hH2⟩
  have heq : Φ X = Ψ X := by
    calc
      Φ X = Φ (H1mat + Complex.I • H2mat) := by rw [hdec]
      _ = Φ H1mat + Complex.I • Φ H2mat := by rw [map_add Φ H1mat, map_smul Φ Complex.I H2mat]
      _ = Ψ H1mat + Complex.I • Ψ H2mat := by rw [h1, h2]
      _ = Ψ (H1mat + Complex.I • H2mat) := by rw [map_add Ψ H1mat, map_smul Ψ Complex.I H2mat]
      _ = Ψ X := by rw [← hdec]
  exact congr_fun (congr_fun heq r) c

/-- A rank-1 POVM decomposition `μ_b = w_b • P_b` with positive weights `0 < w_b` and
rank-1 orthogonal projectors `P_b` (`P_bᴴ = P_b`, `P_b² = P_b`, `Tr(P_b) = 1`). -/
structure RankOneDecomp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) where
  weight : J → ℝ
  proj : J → HermitianMat (Fin d) ℂ
  weight_pos : ∀ i, 0 < weight i
  proj_idemp : ∀ i, (proj i).mat * (proj i).mat = (proj i).mat
  proj_trace : ∀ i, (proj i).trace = 1
  effect_eq : ∀ i, effectVector E i = weight i • proj i

theorem RankOneDecomp.effect_trace {J : Type} [Fintype J] {d : ℕ} {E : FinitePOVM J d}
    (R : RankOneDecomp E) (i : J) :
    (effectVector E i).trace = R.weight i := by
  rw [R.effect_eq i, HermitianMat.trace_smul, R.proj_trace i, mul_one]

theorem RankOneDecomp.weight_sum {J : Type} [Fintype J] {d : ℕ} {E : FinitePOVM J d}
    (R : RankOneDecomp E) :
    ∑ i : J, R.weight i = (d : ℝ) := by
  have hsum : (∑ i : J, effectVector E i) = idHerm d := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    change ∑ i : J, E.effect i = 1
    exact E.effect_sum
  have htr := congr_arg HermitianMat.trace hsum
  rw [hermitianMat_trace_sum] at htr
  simp_rw [R.effect_trace] at htr
  simpa [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin] using htr

theorem RankOneDecomp.effect_trace_pos {J : Type} [Fintype J] {d : ℕ} {E : FinitePOVM J d}
    (R : RankOneDecomp E) (i : J) :
    0 < (effectVector E i).trace := by
  rw [R.effect_trace]
  exact R.weight_pos i

/-- Weighted complex projective 2-design condition (Appendix D, Eq. (D6)):
`∑_b w_b P(ψ_b)^{⊗2} = (1 / (d + 1)) • (I ⊗ I + W)`. -/
def IsWeighted2Design {J : Type} [Fintype J] {d : ℕ} {E : FinitePOVM J d}
    (R : RankOneDecomp E) : Prop :=
  (∑ i : J, (R.weight i : ℂ) • ((R.proj i).mat ⊗ₖ (R.proj i).mat)) =
    ((1 : ℂ) / ((d : ℂ) + 1)) • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapOp (Fin d))

/-- Tight canonical frame condition (Eq. (17), Appendix D Eq. (D8)):
`F_{I/d} = (d / (d + 1)) • (P(I) + Id)`. -/
def IsTightCanonFrame {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) : Prop :=
  canonFrame E = ((d : ℝ) / ((d : ℝ) + 1)) • (outerMap (idHerm d) + LinearMap.id)

/-- Appendix D Eqs. (17), (D5)–(D8): A rank-1 POVM `μ_b = w_b P(ψ_b)` (`1 ≤ d`) has a tight
canonical frame superoperator `F_{I/d} = (d / (d + 1)) • (P(I) + Id)` IF AND ONLY IF its
projectors and weights form a weighted complex projective 2-design. -/
theorem tightRankOne_iff_weighted2Design {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) :
    IsTightCanonFrame E ↔ IsWeighted2Design R := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0C : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let targetC : Operator d →ₗ[ℂ] Operator d :=
    (((d : ℝ) / ((d : ℝ) + 1) : ℝ) : ℂ) •
      (complexOuter (1 : Operator d) (1 : Operator d) + LinearMap.id)
  let targetH : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
    ((d : ℝ) / ((d : ℝ) + 1)) • (outerMap (idHerm d) + LinearMap.id)
  have htarget_herm (X : HermitianMat (Fin d) ℂ) :
      targetC X.mat = (targetH X).mat := by
    simp only [targetC, targetH, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      complexOuter, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul, outerMap_apply]
    rw [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_smul]
    have htr : X.mat.trace = ((⟪idHerm d, X⟫_ℝ : ℝ) : ℂ) := by
      rw [herm_inner_complex_eq_trace]
      simp [idHerm]
    rw [htr]
    ext a b
    simp [idHerm, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul]
    ring
  have hchoi_lhs :
      partialTransposeRight (choiOp (canonFrameComplex E)) =
        (d : ℂ) • ∑ i : J, (R.weight i : ℂ) • ((R.proj i).mat ⊗ₖ (R.proj i).mat) := by
    have hlin : ∀ (f : J → Operator d →ₗ[ℂ] Operator d),
        partialTransposeRight (choiOp (∑ i : J, f i)) =
          ∑ i : J, partialTransposeRight (choiOp (f i)) := by
      intro f
      ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp [partialTransposeRight, choiOp, Matrix.sum_apply]
    have hsmul : ∀ (c : ℂ) (Φ : Operator d →ₗ[ℂ] Operator d),
        partialTransposeRight (choiOp (c • Φ)) = c • partialTransposeRight (choiOp Φ) := by
      intro c Φ
      ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp [partialTransposeRight, choiOp]
    rw [canonFrameComplex, hlin, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmul, choiOp_partialTranspose_complexOuter]
    have heff : E.effect i = (R.weight i : ℂ) • (R.proj i).mat := by
      have h := congr_arg HermitianMat.mat (R.effect_eq i)
      rw [HermitianMat.mat_smul] at h
      ext a b
      have hab := congr_fun (congr_fun h a) b
      change (effectVector E i).mat a b = ((R.weight i : ℂ) • (R.proj i).mat) a b
      simpa [Matrix.smul_apply, Complex.real_smul] using hab
    rw [R.effect_trace i, heff]
    have hw0 : (R.weight i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (R.weight_pos i).ne'
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    push_cast
    field_simp [hw0]
  have hchoi_rhs :
      partialTransposeRight (choiOp targetC) =
        (d : ℂ) • (((1 : ℂ) / ((d : ℂ) + 1)) •
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapOp (Fin d))) := by
    have h1 : partialTransposeRight (choiOp targetC) =
        (((d : ℝ) / ((d : ℝ) + 1) : ℝ) : ℂ) •
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapOp (Fin d)) := by
      have hsmul : ∀ (c : ℂ) (Φ : Operator d →ₗ[ℂ] Operator d),
          partialTransposeRight (choiOp (c • Φ)) = c • partialTransposeRight (choiOp Φ) := by
        intro c Φ; ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩; simp [partialTransposeRight, choiOp]
      have hadd : ∀ (Φ Ψ : Operator d →ₗ[ℂ] Operator d),
          partialTransposeRight (choiOp (Φ + Ψ)) =
            partialTransposeRight (choiOp Φ) + partialTransposeRight (choiOp Ψ) := by
        intro Φ Ψ; ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩; simp [partialTransposeRight, choiOp]
      rw [hsmul, hadd, choiOp_partialTranspose_traceId, choiOp_partialTranspose_id]
    rw [h1, smul_smul]
    congr 1
    push_cast
    ring
  constructor
  · intro htight
    have heqC : canonFrameComplex E = targetC := by
      refine complexLinear_eq_of_eq_on_hermitian fun X => ?_
      rw [canonFrameComplex_on_hermitian, htarget_herm, htight]
    have hpt := congr_arg (fun Φ => partialTransposeRight (choiOp Φ)) heqC
    rw [hchoi_lhs, hchoi_rhs] at hpt
    exact smul_right_injective _ hd0C hpt
  · intro h2d
    have hpt : partialTransposeRight (choiOp (canonFrameComplex E)) =
        partialTransposeRight (choiOp targetC) := by
      rw [hchoi_lhs, hchoi_rhs, h2d]
    have hchoi : choiOp (canonFrameComplex E) = choiOp targetC := by
      have h := congr_arg partialTransposeRight hpt
      rwa [partialTransposeRight_involutive, partialTransposeRight_involutive] at h
    have heqC : canonFrameComplex E = targetC := choiOp_injective hchoi
    ext1 X
    apply HermitianMat.ext
    rw [← canonFrameComplex_on_hermitian, heqC, htarget_herm]

/-- Appendix D Eqs. (18)–(19), (D9)–(D14): Closed-form structure of any tight rank-1 IC-POVM
(`1 ≤ d`):
1. `E` is automatically informationally complete;
2. `F_{I/d}⁻¹ = ((d + 1) • Id - P(I)) / d` (Eq. (D10));
3. `Tr(F̃_{I/d}) = d (d - 1)` (Eq. (D11)) and `Tr(F_{I/d}⁻¹) = d² + d - 1` (Eq. (D14));
4. Canonical estimator `μ̃^can_b = (d + 1) • P_b - I` (Eq. (18), Eq. (D12));
5. Canonical MSE map at `I/d` is `C_{I/d} = ((d + 1) / d) • Π_{H₀}` (Eq. (19)). -/
theorem tightRankOne_canonical_closed_form {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (htight : IsTightCanonFrame E) :
    (∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0) ∧
    (∀ hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0,
      let p : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
      let hp : ∀ i, 0 < p i := fun i =>
        div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
      let Finv := (weightedFrameInverse p (effectVector E) hp hic).toLinearMap
      Finv = ((d : ℝ)⁻¹) • (((d : ℝ) + 1) • LinearMap.id - outerMap (idHerm d)) ∧
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) =
        (d : ℝ) * ((d : ℝ) - 1) ∧
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv = (d : ℝ) ^ 2 + (d : ℝ) - 1 ∧
      (∀ i : J, weightedDual p (effectVector E) hp hic i =
        ((d : ℝ) + 1) • R.proj i - idHerm d) ∧
      mseMap p (weightedDual p (effectVector E) hp hic) (((d : ℝ)⁻¹) • idHerm d) =
        (((d : ℝ) + 1) / (d : ℝ)) • projTraceless d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd1_pos
  have hic_proof : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0 := by
    intro x hx
    have hFx : canonFrame E x = 0 := by
      change (∑ i : J, (⟪effectVector E i, x⟫_ℝ / ((effectVector E i).trace / (d : ℝ))) •
        effectVector E i) = 0
      simp [hx]
    have h2 : ((d : ℝ) / ((d : ℝ) + 1)) • (outerMap (idHerm d) x + x) = 0 := by
      rw [htight] at hFx
      exact hFx
    have h3 : outerMap (idHerm d) x + x = 0 := by
      rcases smul_eq_zero.mp h2 with hzero | hzero
      · exact absurd hzero (div_ne_zero hd0 hd1_ne)
      · exact hzero
    have htr0 : x.trace = 0 := by
      have ht := congr_arg HermitianMat.trace h3
      rw [HermitianMat.trace_add, outerMap_apply, idHerm_inner, HermitianMat.trace_smul,
        show (idHerm d).trace = (d : ℝ) by
          simp [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin],
        HermitianMat.trace_zero] at ht
      have hfactor : ((d : ℝ) + 1) * x.trace = 0 := by linarith
      exact (mul_eq_zero.mp hfactor).resolve_left hd1_ne
    rw [outerMap_apply, idHerm_inner, htr0, zero_smul, zero_add] at h3
    exact h3
  refine ⟨hic_proof, fun hic => ?_⟩
  dsimp only
  let p : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p i := fun i => div_pos (R.effect_trace_pos i) hd_pos
  let Finv := (weightedFrameInverse p (effectVector E) hp hic).toLinearMap
  let G : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
    ((d : ℝ)⁻¹) • (((d : ℝ) + 1) • LinearMap.id - outerMap (idHerm d))
  have hGF : ∀ X : HermitianMat (Fin d) ℂ, G (canonFrame E X) = X := by
    intro X
    rw [htight]
    simp only [G, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, outerMap_apply, idHerm_inner, HermitianMat.trace_smul,
      HermitianMat.trace_add]
    have htr1 : (idHerm d).trace = (d : ℝ) := by
      simp [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin]
    rw [htr1]
    have hsimp : ((d : ℝ) + 1) • (((d : ℝ) / ((d : ℝ) + 1)) • (X.trace • idHerm d + X)) -
        (((d : ℝ) / ((d : ℝ) + 1)) * (X.trace * (d : ℝ) + X.trace)) • idHerm d = (d : ℝ) • X := by
      rw [smul_smul, mul_div_cancel₀ _ hd1_ne, smul_add, smul_smul]
      have hcoeff : (d : ℝ) / ((d : ℝ) + 1) * (X.trace * (d : ℝ) + X.trace) = (d : ℝ) * X.trace := by
        field_simp [hd1_ne]
      rw [hcoeff, add_sub_cancel_left]
    rw [hsimp, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have hFinv_eq : Finv = G := by
    ext1 Y
    have hF_apply : canonFrame E (Finv Y) = Y :=
      (weightedFrameInverse p (effectVector E) hp hic).symm_apply_apply Y
    calc
      Finv Y = G (canonFrame E (Finv Y)) := (hGF (Finv Y)).symm
      _ = G Y := by rw [hF_apply]
  have htr_id : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) LinearMap.id = (d : ℝ) ^ 2 := by
    rw [LinearMap.trace_id, finrank_hermitianMat]; norm_cast
  have htr_outer : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (outerMap (idHerm d)) = (d : ℝ) := by
    rw [superTrace_outerMap, idHerm_norm_sq]
  have htr_Ftilde : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) =
      (d : ℝ) * ((d : ℝ) - 1) := by
    have hsplit := (canonFrame_orthogonal_decomposition hd E R.effect_trace_pos).2.1
    have htr_pI : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (projId d) = 1 := by
      rw [projId, map_smul, superTrace_outerMap, idHerm_norm_sq, smul_eq_mul, inv_mul_cancel₀ hd0]
    have htr_F : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (canonFrame E) = (d : ℝ) ^ 2 := by
      rw [htight, map_smul, map_add, htr_outer, htr_id, smul_eq_mul]
      field_simp [hd1_ne]
      ring
    have htr_split := congr_arg (LinearMap.trace ℝ (HermitianMat (Fin d) ℂ)) hsplit
    rw [map_add, map_smul, smul_eq_mul, htr_pI, mul_one, htr_F] at htr_split
    linarith
  have htr_Finv : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv =
      (d : ℝ) ^ 2 + (d : ℝ) - 1 := by
    rw [hFinv_eq]
    simp only [G, map_smul, map_sub, htr_id, htr_outer, smul_eq_mul]
    field_simp [hd0]
  have hdual : ∀ i : J, weightedDual p (effectVector E) hp hic i =
      ((d : ℝ) + 1) • R.proj i - idHerm d := by
    intro i
    change ((p i)⁻¹) • Finv (effectVector E i) = ((d : ℝ) + 1) • R.proj i - idHerm d
    rw [hFinv_eq]
    have hpi : p i = R.weight i / (d : ℝ) := by simp [p, R.effect_trace]
    rw [hpi, R.effect_eq i]
    simp only [G, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, outerMap_apply,
      idHerm_inner, HermitianMat.trace_smul, R.proj_trace i, mul_one]
    have hw0 : R.weight i ≠ 0 := (R.weight_pos i).ne'
    rw [smul_smul, smul_sub, smul_smul, smul_smul, smul_smul]
    have hc1 : (R.weight i / (d : ℝ))⁻¹ * (d : ℝ)⁻¹ * ((d : ℝ) + 1) * R.weight i =
        (d : ℝ) + 1 := by field_simp [hd0, hw0]
    have hc2 : (R.weight i / (d : ℝ))⁻¹ * (d : ℝ)⁻¹ * R.weight i = 1 := by
      field_simp [hd0, hw0]
    rw [hc1, hc2, one_smul]
  have hmse : mseMap p (weightedDual p (effectVector E) hp hic) (((d : ℝ)⁻¹) • idHerm d) =
      (((d : ℝ) + 1) / (d : ℝ)) • projTraceless d := by
    have hopt := (mseMap_optimal_loewner p (effectVector E) hp hic (((d : ℝ)⁻¹) • idHerm d)).1
    rw [hopt]
    change Finv - outerMap (((d : ℝ)⁻¹) • idHerm d) = (((d : ℝ) + 1) / (d : ℝ)) • projTraceless d
    rw [hFinv_eq]
    ext1 X
    simp only [G, projTraceless, projId, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, outerMap_apply, real_inner_smul_left, idHerm_inner, smul_sub, smul_smul]
    have hc1 : (d : ℝ)⁻¹ * ((d : ℝ) + 1) = ((d : ℝ) + 1) / (d : ℝ) := by ring
    have hc2 : (d : ℝ)⁻¹ * X.trace + (d : ℝ)⁻¹ * X.trace * (d : ℝ)⁻¹ =
        ((d : ℝ) + 1) / (d : ℝ) * (d : ℝ)⁻¹ * X.trace := by
      field_simp [hd0]
    rw [sub_sub, ← add_smul, hc1, hc2]
  exact ⟨hFinv_eq, htr_Ftilde, htr_Finv, hdual, hmse⟩

/-! ## Section 2: Traceless Subspace Spectrum & General POVM Lower Bounds (App. D) -/

/-- Real-linear trace functional `Tr : HermitianMat (Fin d) ℂ →ₗ[ℝ] ℝ`. -/
def traceLinearMap (d : ℕ) : HermitianMat (Fin d) ℂ →ₗ[ℝ] ℝ where
  toFun X := X.trace
  map_add' := HermitianMat.trace_add
  map_smul' c X := by simp [HermitianMat.trace_smul]

/-- The `(d² - 1)`-dimensional real inner product subspace `H₀` of traceless Hermitian matrices. -/
def tracelessSubspace (d : ℕ) : Submodule ℝ (HermitianMat (Fin d) ℂ) :=
  LinearMap.ker (traceLinearMap d)

theorem mem_tracelessSubspace {d : ℕ} {X : HermitianMat (Fin d) ℂ} :
    X ∈ tracelessSubspace d ↔ X.trace = 0 := Iff.rfl

theorem finrank_tracelessSubspace {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (tracelessSubspace d) = d ^ 2 - 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsurj : LinearMap.range (traceLinearMap d) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / (d : ℝ)) • idHerm d, ?_⟩
    show ((r / (d : ℝ)) • idHerm d).trace = r
    rw [HermitianMat.trace_smul, show (idHerm d).trace = (d : ℝ) by
      simp [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin]]
    exact div_mul_cancel₀ r hd0
  have hrk := LinearMap.finrank_range_add_finrank_ker (traceLinearMap d)
  rw [hsurj, finrank_top, Module.finrank_self ℝ, finrank_hermitianMat] at hrk
  have hsq : 1 ≤ d ^ 2 := by nlinarith
  change Module.finrank ℝ (LinearMap.ker (traceLinearMap d)) = d ^ 2 - 1
  omega

/-- Restriction of the canonical frame superoperator `F_{I/d}` to the traceless invariant
subspace `H₀` (`1 ≤ d`, `0 < Tr(μ_i)`). -/
def canonFrameOnTraceless {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    tracelessSubspace d →ₗ[ℝ] tracelessSubspace d where
  toFun X := ⟨canonFrame E X.1, by
    rw [mem_tracelessSubspace, ← idHerm_inner, real_inner_comm]
    have hsym : ⟪canonFrame E X.1, idHerm d⟫_ℝ = ⟪X.1, canonFrame E (idHerm d)⟫_ℝ :=
      frame_symm (fun i => (effectVector E i).trace / (d : ℝ)) (effectVector E) X.1 (idHerm d)
    have hFid := (canonFrame_orthogonal_decomposition hd E htr).1
    rw [hsym, hFid, real_inner_smul_right, real_inner_comm (idHerm d) X.1, idHerm_inner,
      mem_tracelessSubspace.mp X.2, mul_zero]⟩
  map_add' X Y := by
    apply Subtype.ext
    exact map_add (canonFrame E) X.1 Y.1
  map_smul' c X := by
    apply Subtype.ext
    exact map_smul (canonFrame E) c X.1

theorem canonFrameOnTraceless_pos {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (X : tracelessSubspace d) (hX : X ≠ 0) :
    0 < ⟪X, canonFrameOnTraceless hd E htr X⟫_ℝ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp : ∀ i, 0 < (effectVector E i).trace / (d : ℝ) := fun i => div_pos (htr i) hd_pos
  have hquad := frame_form (fun i => (effectVector E i).trace / (d : ℝ)) (effectVector E) X.1
  have hinner : ⟪X, canonFrameOnTraceless hd E htr X⟫_ℝ =
      ⟪frame (fun i => (effectVector E i).trace / (d : ℝ)) (effectVector E) X.1, X.1⟫_ℝ := by
    rw [real_inner_comm]; rfl
  rw [hinner, hquad]
  have hX1 : X.1 ≠ 0 := fun h => hX (Subtype.ext h)
  have hex : ∃ i, ⟪effectVector E i, X.1⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX1 (hic X.1 hall)
  rcases hex with ⟨i0, hi0⟩
  exact Finset.sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hp i)))
    ⟨i0, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hi0) (hp i0)⟩

private theorem traceless_inner_smul_right {d : ℕ} (X Y : tracelessSubspace d) (r : ℝ) :
    ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ :=
  real_inner_smul_right X.1 Y.1 r

private theorem traceless_inner_smul_left {d : ℕ} (X Y : tracelessSubspace d) (r : ℝ) :
    ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ :=
  real_inner_smul_left X.1 Y.1 r

/-- Canonical orthonormal basis of `tracelessSubspace d` of cardinality `d² - 1`. -/
def tracelessStdBasis {d : ℕ} (hd : 1 ≤ d) :
    OrthonormalBasis (Fin (d ^ 2 - 1)) ℝ (tracelessSubspace d) :=
  (stdOrthonormalBasis ℝ (tracelessSubspace d)).reindex
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin]; exact finrank_tracelessSubspace hd))

/-- Representation of `F̃_{I/d}` on `EuclideanSpace ℝ (Fin (d² - 1))`. -/
def tracelessFrameEucl {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    EuclideanSpace ℝ (Fin (d ^ 2 - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d ^ 2 - 1)) :=
  let b0 := tracelessStdBasis hd
  b0.repr.toLinearMap.comp ((canonFrameOnTraceless hd E htr).comp b0.repr.symm.toLinearMap)

theorem tracelessFrameEucl_isSymmetric {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    (tracelessFrameEucl hd E htr).IsSymmetric := by
  intro x y
  let b0 := tracelessStdBasis hd
  change ⟪b0.repr (canonFrameOnTraceless hd E htr (b0.repr.symm x)), y⟫_ℝ =
    ⟪x, b0.repr (canonFrameOnTraceless hd E htr (b0.repr.symm y))⟫_ℝ
  have h1 : ⟪b0.repr (canonFrameOnTraceless hd E htr (b0.repr.symm x)), y⟫_ℝ =
      ⟪canonFrameOnTraceless hd E htr (b0.repr.symm x), b0.repr.symm y⟫_ℝ := by
    have := b0.repr.inner_map_map (canonFrameOnTraceless hd E htr (b0.repr.symm x)) (b0.repr.symm y)
    simpa using this
  have h2 : ⟪x, b0.repr (canonFrameOnTraceless hd E htr (b0.repr.symm y))⟫_ℝ =
      ⟪b0.repr.symm x, canonFrameOnTraceless hd E htr (b0.repr.symm y)⟫_ℝ := by
    have := b0.repr.inner_map_map (b0.repr.symm x) (canonFrameOnTraceless hd E htr (b0.repr.symm y))
    simpa using this
  rw [h1, h2]
  exact frame_symm (fun i => (effectVector E i).trace / (d : ℝ)) (effectVector E)
    (b0.repr.symm x).1 (b0.repr.symm y).1

/-- Eigenvalues `λ : Fin (d² - 1) → ℝ` of `F̃_{I/d}` on the traceless subspace `H₀`. -/
def tracelessFrameEigenvalues {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    Fin (d ^ 2 - 1) → ℝ :=
  (tracelessFrameEucl_isSymmetric hd E htr).eigenvalues finrank_euclideanSpace_fin

/-- Orthonormal eigenbasis of `tracelessSubspace d` diagonalizing `F̃_{I/d}`. -/
def tracelessFrameEigenbasis {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    OrthonormalBasis (Fin (d ^ 2 - 1)) ℝ (tracelessSubspace d) :=
  ((tracelessFrameEucl_isSymmetric hd E htr).eigenvectorBasis finrank_euclideanSpace_fin).map
    (tracelessStdBasis hd).repr.symm

theorem canonFrameOnTraceless_apply_eigenbasis {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) (k : Fin (d ^ 2 - 1)) :
    canonFrameOnTraceless hd E htr (tracelessFrameEigenbasis hd E htr k) =
      tracelessFrameEigenvalues hd E htr k • tracelessFrameEigenbasis hd E htr k := by
  let b0 := tracelessStdBasis hd
  let hsym := tracelessFrameEucl_isSymmetric hd E htr
  let ek := hsym.eigenvectorBasis finrank_euclideanSpace_fin k
  have heig : tracelessFrameEucl hd E htr ek = tracelessFrameEigenvalues hd E htr k • ek :=
    hsym.apply_eigenvectorBasis finrank_euclideanSpace_fin k
  have hmap : b0.repr.symm (tracelessFrameEucl hd E htr ek) =
      tracelessFrameEigenvalues hd E htr k • b0.repr.symm ek := by
    rw [heig, map_smul]
  have hcancel : b0.repr.symm (tracelessFrameEucl hd E htr ek) =
      canonFrameOnTraceless hd E htr (b0.repr.symm ek) := by
    change b0.repr.symm (b0.repr (canonFrameOnTraceless hd E htr (b0.repr.symm ek))) = _
    exact b0.repr.symm_apply_apply _
  rw [hcancel] at hmap
  exact hmap

/-- Helper: trace of an invariant orthogonal block matches the trace on the invariant subspace. -/
private theorem trace_traceless_block_eq {d : ℕ} (hd : 1 ≤ d)
    (T : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ)
    (T0 : tracelessSubspace d →ₗ[ℝ] tracelessSubspace d)
    (hT0 : ∀ X : tracelessSubspace d, (T0 X).1 = T X.1) :
    LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) ((projTraceless d).comp (T.comp (projTraceless d))) =
      LinearMap.trace ℝ (tracelessSubspace d) T0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  let b0 : OrthonormalBasis (Fin (d ^ 2 - 1)) ℝ (tracelessSubspace d) :=
    stdOrthonormalBasis ℝ (tracelessSubspace d) |>.reindex
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin]; exact finrank_tracelessSubspace hd))
  let e0 : HermitianMat (Fin d) ℂ := ((Real.sqrt (d : ℝ))⁻¹) • idHerm d
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      show ‖idHerm d‖ = Real.sqrt (d : ℝ) by
        rw [← Real.sqrt_sq (norm_nonneg _), idHerm_norm_sq]]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hd_pos)
  let v : Option (Fin (d ^ 2 - 1)) → HermitianMat (Fin d) ℂ := fun o =>
    match o with
    | none => e0
    | some k => (b0 k).1
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a with
    | none =>
      cases b with
      | none =>
        simp only [v, ↓reduceIte, real_inner_self_eq_norm_sq, he0_norm, one_pow]
      | some k =>
        simp only [v, reduceCtorEq, ↓reduceIte, e0, real_inner_smul_left, idHerm_inner,
          mem_tracelessSubspace.mp (b0 k).2, mul_zero]
    | some j =>
      cases b with
      | none =>
        simp only [v, reduceCtorEq, ↓reduceIte, e0, real_inner_smul_right, real_inner_comm (idHerm d),
          idHerm_inner, mem_tracelessSubspace.mp (b0 j).2, mul_zero]
      | some k =>
        simp only [v, Option.some.injEq]
        exact orthonormal_iff_ite.mp b0.orthonormal j k
  have hcard : Fintype.card (Option (Fin (d ^ 2 - 1))) =
      Module.finrank ℝ (HermitianMat (Fin d) ℂ) := by
    rw [Fintype.card_option, Fintype.card_fin, finrank_hermitianMat]
    have hsq : 1 ≤ d ^ 2 := by nlinarith
    omega
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hli := horth.linearIndependent
    have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, hcard])
    rw [htop]
  let bFull : OrthonormalBasis (Option (Fin (d ^ 2 - 1))) ℝ (HermitianMat (Fin d) ℂ) :=
    OrthonormalBasis.mk horth hspan
  rw [superTrace_eq_sum_orthonormal bFull _, superTrace_eq_sum_orthonormal b0 T0]
  rw [Fintype.sum_option]
  have hnone : ⟪bFull none, ((projTraceless d).comp (T.comp (projTraceless d))) (bFull none)⟫_ℝ = 0 := by
    have hb : bFull none = e0 := by
      simp [bFull, v]
    rw [hb]
    have hpe0 : projTraceless d e0 = 0 := by
      rw [projTraceless_apply]
      simp only [e0, HermitianMat.trace_smul, show (idHerm d).trace = (d : ℝ) by
        simp [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin]]
      have hc : (Real.sqrt (d : ℝ))⁻¹ * (d : ℝ) / (d : ℝ) = (Real.sqrt (d : ℝ))⁻¹ :=
        mul_div_cancel_right₀ _ hd0
      rw [hc, sub_self]
    simp [hpe0]
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hb : bFull (some k) = (b0 k).1 := by
    simp [bFull, v]
  rw [hb]
  have hp1 : projTraceless d (b0 k).1 = (b0 k).1 := by
    rw [projTraceless_apply, mem_tracelessSubspace.mp (b0 k).2, zero_div, zero_smul, sub_zero]
  have hp2 : projTraceless d (T (b0 k).1) = (T0 (b0 k)).1 := by
    rw [← hT0 (b0 k), projTraceless_apply, mem_tracelessSubspace.mp (T0 (b0 k)).2,
      zero_div, zero_smul, sub_zero]
  simp only [LinearMap.comp_apply, hp1, hp2]
  rfl

/-- Spectral trace inequality for any PSD operator `A` (`1 ≤ d`):
`Tr(A).re ^ 2 / d ≤ Tr(A²).re ≤ Tr(A).re ^ 2` (Appendix D, Eqs. (D16), (D22)). -/
theorem posSemidef_trace_sq_bounds {d : ℕ} (hd : 1 ≤ d) {A : Operator d}
    (hA : A.PosSemidef) :
    (A.trace.re) ^ 2 / (d : ℝ) ≤ ((A * A).trace).re ∧
      ((A * A).trace).re ≤ (A.trace.re) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let hH := hA.isHermitian
  let lam : Fin d → ℝ := hH.eigenvalues
  have hlam_nonneg : ∀ i, 0 ≤ lam i :=
    hH.posSemidef_iff_eigenvalues_nonneg.mp hA
  let U : Operator d := (hH.eigenvectorUnitary : Operator d)
  let D : Operator d := Matrix.diagonal (RCLike.ofReal ∘ lam)
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hU_mul : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have htrA : A.trace.re = ∑ i : Fin d, lam i := by
    have htrC : A.trace = ∑ i : Fin d, (lam i : ℂ) := by
      calc
        A.trace = (U * D * Uᴴ).trace := by rw [hspec]
        _ = (Uᴴ * (U * D)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Uᴴ * U) * D).trace := by rw [Matrix.mul_assoc]
        _ = D.trace := by rw [hU_mul, Matrix.one_mul]
        _ = ∑ i : Fin d, (lam i : ℂ) := by simp [D, Matrix.trace_diagonal]
    rw [htrC, Complex.re_sum]
    simp
  have htrA2 : ((A * A).trace).re = ∑ i : Fin d, (lam i) ^ 2 := by
    have hA2 : A * A = U * (D * D) * Uᴴ := by
      rw [hspec]
      calc
        U * D * Uᴴ * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by
          simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htrC : (A * A).trace = ∑ i : Fin d, ((lam i : ℂ) ^ 2) := by
      calc
        (A * A).trace = (U * (D * D) * Uᴴ).trace := by rw [hA2]
        _ = (Uᴴ * (U * (D * D))).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Uᴴ * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
        _ = (D * D).trace := by rw [hU_mul, Matrix.one_mul]
        _ = ∑ i : Fin d, ((lam i : ℂ) ^ 2) := by
          simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
    rw [htrC, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htrA, htrA2]
  constructor
  · rw [div_le_iff₀ hd_pos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) lam
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    linarith
  · have hdiff : (∑ i : Fin d, lam i) ^ 2 - ∑ i : Fin d, (lam i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else lam i * lam j := by
      rw [pow_two, Finset.sum_mul_sum]
      have hdiag : (∑ i : Fin d, (lam i) ^ 2) =
          ∑ i : Fin d, ∑ j : Fin d, if i = j then lam i * lam j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), pow_two]
      rw [hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        if i = j then (0 : ℝ) else lam i * lam j := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hlam_nonneg i) (hlam_nonneg j)
    linarith

/-- Average purity `℘ = (1 / d) ∑_b Tr(μ_b²) / Tr(μ_b)` of a POVM's effects (App. D, Eq. (D22)). -/
def avgEffectPurity {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) : ℝ :=
  (1 / (d : ℝ)) * ∑ i : J, ‖effectVector E i‖ ^ 2 / (effectVector E i).trace

/-- Appendix D Eqs. (D16) & (D22): For any physical POVM `E` (`1 ≤ d`, `0 < Tr(μ_i)`):
1. `Tr(F_{I/d}) = d² · ℘`;
2. `1 / d ≤ ℘ ≤ 1`;
3. `Tr(F_{I/d}) ≤ d²` and `Tr(F̃_{I/d}) = d² ℘ - d ≤ d (d - 1)`. -/
theorem canonFrame_trace_and_avgEffectPurity {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (canonFrame E) = (d : ℝ) ^ 2 * avgEffectPurity E ∧
    1 / (d : ℝ) ≤ avgEffectPurity E ∧ avgEffectPurity E ≤ 1 ∧
    LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (canonFrame E) ≤ (d : ℝ) ^ 2 ∧
    LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) =
      (d : ℝ) ^ 2 * avgEffectPurity E - (d : ℝ) ∧
    LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) ≤
      (d : ℝ) * ((d : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have htr_F : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (canonFrame E) =
      (d : ℝ) ^ 2 * avgEffectPurity E := by
    rw [canonFrame, frame_superTrace, avgEffectPurity]
    have hsum : (∑ i : J, ‖effectVector E i‖ ^ 2 / ((effectVector E i).trace / (d : ℝ))) =
        (d : ℝ) * ∑ i : J, ‖effectVector E i‖ ^ 2 / (effectVector E i).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    rw [hsum]
    field_simp [hd0]
  have hsum_tr : (∑ i : J, (effectVector E i).trace) = (d : ℝ) := by
    have hsum : (∑ i : J, effectVector E i) = idHerm d := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      change ∑ i : J, E.effect i = 1
      exact E.effect_sum
    have h := congr_arg HermitianMat.trace hsum
    rw [hermitianMat_trace_sum] at h
    simpa [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin] using h
  have hterm_bounds (i : J) :
      (effectVector E i).trace / (d : ℝ) ≤ ‖effectVector E i‖ ^ 2 / (effectVector E i).trace ∧
      ‖effectVector E i‖ ^ 2 / (effectVector E i).trace ≤ (effectVector E i).trace := by
    have hpsd := finitePOVM_effect_posSemidef E i
    have hb := posSemidef_trace_sq_bounds hd hpsd
    have hnorm : ‖effectVector E i‖ ^ 2 = ((E.effect i * E.effect i).trace).re := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]; rfl
    have htr_i : (effectVector E i).trace = (E.effect i).trace.re := rfl
    have hti_pos : 0 < (effectVector E i).trace := htr i
    rw [hnorm]
    constructor
    · rw [le_div_iff₀ hti_pos]
      have h1 : (effectVector E i).trace / (d : ℝ) * (effectVector E i).trace =
          ((E.effect i).trace.re) ^ 2 / (d : ℝ) := by rw [htr_i]; ring
      rw [h1]
      exact hb.1
    · rw [div_le_iff₀ hti_pos]
      simpa [htr_i, pow_two] using hb.2
  have hlow : 1 / (d : ℝ) ≤ avgEffectPurity E := by
    rw [avgEffectPurity]
    have hs : (∑ i : J, (effectVector E i).trace / (d : ℝ)) ≤
        ∑ i : J, ‖effectVector E i‖ ^ 2 / (effectVector E i).trace :=
      Finset.sum_le_sum fun i _ => (hterm_bounds i).1
    have h1 : (∑ i : J, (effectVector E i).trace / (d : ℝ)) = 1 := by
      rw [← Finset.sum_div, hsum_tr, div_self hd0]
    rw [h1] at hs
    nlinarith [div_pos one_pos hd_pos]
  have hhigh : avgEffectPurity E ≤ 1 := by
    rw [avgEffectPurity]
    have hs : (∑ i : J, ‖effectVector E i‖ ^ 2 / (effectVector E i).trace) ≤
        ∑ i : J, (effectVector E i).trace :=
      Finset.sum_le_sum fun i _ => (hterm_bounds i).2
    rw [hsum_tr] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (le_of_lt (div_pos one_pos hd_pos))
    calc
      1 / (d : ℝ) * ∑ i : J, ‖effectVector E i‖ ^ 2 / (effectVector E i).trace
          ≤ 1 / (d : ℝ) * (d : ℝ) := hmul
      _ = 1 := div_mul_cancel₀ 1 hd0
  have hF_le : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (canonFrame E) ≤ (d : ℝ) ^ 2 := by
    rw [htr_F]
    nlinarith [sq_nonneg (d : ℝ)]
  have hsplit := (canonFrame_orthogonal_decomposition hd E htr).2.1
  have htr_pI : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (projId d) = 1 := by
    rw [projId, map_smul, superTrace_outerMap, idHerm_norm_sq, smul_eq_mul, inv_mul_cancel₀ hd0]
  have htr_split := congr_arg (LinearMap.trace ℝ (HermitianMat (Fin d) ℂ)) hsplit
  rw [map_add, map_smul, smul_eq_mul, htr_pI, mul_one, htr_F] at htr_split
  have hFt_eq : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) =
      (d : ℝ) ^ 2 * avgEffectPurity E - (d : ℝ) := by linarith
  have hFt_le : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) ≤
      (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  exact ⟨htr_F, hlow, hhigh, hF_le, hFt_eq, hFt_le⟩

/-- Appendix D Eqs. (D17)–(D19) & (D21): For ANY IC-POVM `E` (`2 ≤ d`, `0 < Tr(μ_i)`):
1. `0 < Tr(F̃_{I/d})`;
2. `Tr(F̃_{I/d}⁻¹) ≥ (d² - 1)² / Tr(F̃_{I/d}) ≥ (d² - 1)(d + 1) / d`;
3. `Tr(F_{I/d}⁻¹) ≥ 1 / d + (d² - 1)² / (d² ℘ - d) ≥ d² + d - 1` (Eqs. (D19), (D21)). -/
theorem canonFrame_inv_trace_lower_bound {J : Type} [Fintype J] {d : ℕ} (hd : 2 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0) :
    let p : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
    let Finv := (weightedFrameInverse p (effectVector E) hp hic).toLinearMap
    let FtildeInv := (projTraceless d).comp (Finv.comp (projTraceless d))
    0 < LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) ∧
    ((d : ℝ) ^ 2 - 1) ^ 2 / LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) ≤
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) FtildeInv ∧
    ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 1) / (d : ℝ) ≤
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) FtildeInv ∧
    1 / (d : ℝ) + ((d : ℝ) ^ 2 - 1) ^ 2 / ((d : ℝ) ^ 2 * avgEffectPurity E - (d : ℝ)) ≤
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv ∧
    (d : ℝ) ^ 2 + (d : ℝ) - 1 ≤ LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let p : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p i := fun i => div_pos (htr i) hd_pos
  let Finv := (weightedFrameInverse p (effectVector E) hp hic).toLinearMap
  let FtildeInv := (projTraceless d).comp (Finv.comp (projTraceless d))
  let F0 := canonFrameOnTraceless hd1 E htr
  let b := tracelessFrameEigenbasis hd1 E htr
  let lam : Fin (d ^ 2 - 1) → ℝ := tracelessFrameEigenvalues hd1 E htr
  have hlam_pos : ∀ k, 0 < lam k := by
    intro k
    have hne : b k ≠ 0 := b.orthonormal.ne_zero k
    have hpos := canonFrameOnTraceless_pos hd1 E htr hic (b k) hne
    have heig := canonFrameOnTraceless_apply_eigenbasis hd1 E htr k
    rw [heig, traceless_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
      mul_one] at hpos
    exact hpos
  have hFinv_traceless (X : tracelessSubspace d) : Finv X.1 ∈ tracelessSubspace d := by
    rw [mem_tracelessSubspace, ← idHerm_inner, real_inner_comm]
    have hFinv_sym : ∀ u v, ⟪Finv u, v⟫_ℝ = ⟪u, Finv v⟫_ℝ := by
      intro u v
      have hu : canonFrame E (Finv u) = u :=
        (weightedFrameInverse p (effectVector E) hp hic).symm_apply_apply u
      have hv : canonFrame E (Finv v) = v :=
        (weightedFrameInverse p (effectVector E) hp hic).symm_apply_apply v
      calc
        ⟪Finv u, v⟫_ℝ = ⟪Finv u, canonFrame E (Finv v)⟫_ℝ := by rw [hv]
        _ = ⟪canonFrame E (Finv u), Finv v⟫_ℝ := (frame_symm _ _ _ _).symm
        _ = ⟪u, Finv v⟫_ℝ := by rw [hu]
    have hFid_inv := ((canonFrame_orthogonal_decomposition hd1 E htr).2.2 hic).1
    rw [hFinv_sym, hFid_inv, real_inner_smul_right, real_inner_comm (idHerm d), idHerm_inner,
      mem_tracelessSubspace.mp X.2, mul_zero]
  let Finv0 : tracelessSubspace d →ₗ[ℝ] tracelessSubspace d :=
    { toFun := fun X => ⟨Finv X.1, hFinv_traceless X⟩
      map_add' := fun X Y => by apply Subtype.ext; exact map_add Finv X.1 Y.1
      map_smul' := fun c X => by apply Subtype.ext; exact map_smul Finv c X.1 }
  have hFinv0_eig (k : Fin (d ^ 2 - 1)) : Finv0 (b k) = (lam k)⁻¹ • b k := by
    have heig : canonFrame E (b k).1 = lam k • (b k).1 :=
      congr_arg Subtype.val (canonFrameOnTraceless_apply_eigenbasis hd1 E htr k)
    have hinv_eq : Finv (canonFrame E (b k).1) = (b k).1 :=
      (weightedFrameInverse p (effectVector E) hp hic).apply_symm_apply (b k).1
    rw [heig, map_smul] at hinv_eq
    apply Subtype.ext
    change Finv (b k).1 = (lam k)⁻¹ • (b k).1
    have hlk : lam k ≠ 0 := (hlam_pos k).ne'
    calc
      Finv (b k).1 = (lam k)⁻¹ • (lam k • Finv (b k).1) := by
        rw [smul_smul, inv_mul_cancel₀ hlk, one_smul]
      _ = (lam k)⁻¹ • (b k).1 := by rw [hinv_eq]
  have htr_Ft : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) =
      ∑ k : Fin (d ^ 2 - 1), lam k := by
    rw [tracelessCanonFrame, trace_traceless_block_eq hd1 (canonFrame E) F0 (fun _ => rfl),
      superTrace_eq_sum_orthonormal b F0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [canonFrameOnTraceless_apply_eigenbasis hd1 E htr k, traceless_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
  have htr_FtInv : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) FtildeInv =
      ∑ k : Fin (d ^ 2 - 1), (lam k)⁻¹ := by
    rw [trace_traceless_block_eq hd1 Finv Finv0 (fun _ => rfl),
      superTrace_eq_sum_orthonormal b Finv0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hFinv0_eig k, traceless_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k,
      one_pow, mul_one]
  have hsq4 : 4 ≤ d ^ 2 := by nlinarith
  have hm_pos : 0 < d ^ 2 - 1 := by omega
  have hm_cast : ((d ^ 2 - 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
    have : 1 ≤ d ^ 2 := by nlinarith
    rw [Nat.cast_sub this]; push_cast; rfl
  have hFt_pos : 0 < LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) := by
    rw [htr_Ft]
    let k0 : Fin (d ^ 2 - 1) := ⟨0, hm_pos⟩
    exact Finset.sum_pos' (fun k _ => le_of_lt (hlam_pos k)) ⟨k0, Finset.mem_univ _, hlam_pos k0⟩
  -- Cauchy-Schwarz: (∑ 1)² ≤ (∑ λ_k) * (∑ λ_k⁻¹)
  have hcs : ((d : ℝ) ^ 2 - 1) ^ 2 ≤
      (∑ k : Fin (d ^ 2 - 1), lam k) * (∑ k : Fin (d ^ 2 - 1), (lam k)⁻¹) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d ^ 2 - 1)))
      (fun k => Real.sqrt (lam k)) (fun k => (Real.sqrt (lam k))⁻¹)
    have hlhs : (∑ k : Fin (d ^ 2 - 1), Real.sqrt (lam k) * (Real.sqrt (lam k))⁻¹) =
        (d : ℝ) ^ 2 - 1 := by
      have hterm (k : Fin (d ^ 2 - 1)) :
          Real.sqrt (lam k) * (Real.sqrt (lam k))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hlam_pos k))
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hm_cast]
    have hrhs1 : (∑ k : Fin (d ^ 2 - 1), (Real.sqrt (lam k)) ^ 2) =
        ∑ k : Fin (d ^ 2 - 1), lam k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (le_of_lt (hlam_pos k))
    have hrhs2 : (∑ k : Fin (d ^ 2 - 1), ((Real.sqrt (lam k))⁻¹) ^ 2) =
        ∑ k : Fin (d ^ 2 - 1), (lam k)⁻¹ :=
      Finset.sum_congr rfl fun k _ => by
        rw [inv_pow, Real.sq_sqrt (le_of_lt (hlam_pos k))]
    rwa [hlhs, hrhs1, hrhs2] at h1
  have hb1 : ((d : ℝ) ^ 2 - 1) ^ 2 / LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) ≤
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) FtildeInv := by
    rw [div_le_iff₀ hFt_pos, mul_comm, htr_Ft, htr_FtInv]
    exact hcs
  have hbounds := canonFrame_trace_and_avgEffectPurity hd1 E htr
  have hb2 : ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 1) / (d : ℝ) ≤
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) FtildeInv := by
    have hdd : 0 < (d : ℝ) * ((d : ℝ) - 1) := mul_pos hd_pos hdm1_pos
    have hstep : ((d : ℝ) ^ 2 - 1) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)) ≤
        ((d : ℝ) ^ 2 - 1) ^ 2 / LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hFt_pos hbounds.2.2.2.2.2
    have heq : ((d : ℝ) ^ 2 - 1) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)) =
        ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 1) / (d : ℝ) := by
      have hdm1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt hdm1_pos
      field_simp [hd0, hdm1]
      ring
    linarith
  have htr_decomp := ((canonFrame_orthogonal_decomposition hd1 E htr).2.2 hic).2.2
  have hb3 : 1 / (d : ℝ) + ((d : ℝ) ^ 2 - 1) ^ 2 / ((d : ℝ) ^ 2 * avgEffectPurity E - (d : ℝ)) ≤
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv := by
    rw [htr_decomp, ← hbounds.2.2.2.2.1]
    linarith
  have hb4 : (d : ℝ) ^ 2 + (d : ℝ) - 1 ≤ LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv := by
    rw [htr_decomp]
    have halg : 1 / (d : ℝ) + ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 1) / (d : ℝ) =
        (d : ℝ) ^ 2 + (d : ℝ) - 1 := by
      field_simp [hd0]; ring
    linarith
  exact ⟨hFt_pos, hb1, hb2, hb3, hb4⟩

/-! ## Section 3: Unitary 2-Design Conjugation, Isospectral & Doubly-Averaged Variance (§IV, App. E–F) -/

/-- Unitary conjugation `X ↦ U X U†` on `HermitianMat (Fin d) ℂ`. -/
def conjHerm {d : ℕ} (U : Operator d) (X : HermitianMat (Fin d) ℂ) : HermitianMat (Fin d) ℂ :=
  ⟨U * X.mat * Uᴴ, by
    show (U * X.mat * Uᴴ)ᴴ = U * X.mat * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      X.H.eq, Matrix.mul_assoc]⟩

theorem conjHerm_trace {d : ℕ} {U : Operator d} (hU : Uᴴ * U = 1) (X : HermitianMat (Fin d) ℂ) :
    (conjHerm U X).trace = X.trace := by
  show (U * X.mat * Uᴴ).trace.re = X.mat.trace.re
  rw [Matrix.trace_mul_comm (U * X.mat) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem conjHerm_norm_sq {d : ℕ} {U : Operator d} (hU : Uᴴ * U = 1) (X : HermitianMat (Fin d) ℂ) :
    ‖conjHerm U X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  show ((U * X.mat * Uᴴ) * (U * X.mat * Uᴴ)).trace.re = (X.mat * X.mat).trace.re
  have h1 : (U * X.mat * Uᴴ) * (U * X.mat * Uᴴ) = U * (X.mat * X.mat) * Uᴴ := by
    calc
      U * X.mat * Uᴴ * (U * X.mat * Uᴴ) = U * X.mat * (Uᴴ * U) * X.mat * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * (X.mat * X.mat) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (U * (X.mat * X.mat)) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem conjHerm_idHerm {d : ℕ} {U : Operator d} (hU : Uᴴ * U = 1) :
    conjHerm U (idHerm d) = idHerm d := by
  apply HermitianMat.ext
  show U * 1 * Uᴴ = 1
  rw [Matrix.mul_one, mul_eq_one_comm.mp hU]

theorem conjHerm_projTraceless {d : ℕ} {U : Operator d} (hU : Uᴴ * U = 1)
    (X : HermitianMat (Fin d) ℂ) :
    projTraceless d (conjHerm U X) = conjHerm U (projTraceless d X) := by
  rw [projTraceless_apply, projTraceless_apply, conjHerm_trace hU X]
  apply HermitianMat.ext
  show (U * X.mat * Uᴴ) - ((X.trace / (d : ℝ)) • idHerm d).mat =
    U * (X.mat - ((X.trace / (d : ℝ)) • idHerm d).mat) * Uᴴ
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  rw [HermitianMat.mat_smul]
  have hI : U * ((X.trace / (d : ℝ)) • (1 : Operator d)) * Uᴴ =
      (X.trace / (d : ℝ)) • (1 : Operator d) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_comm.mp hU]
  simpa [idHerm] using hI.symm

/-- First-order forward twirl for any finite unitary 2-design (`2 ≤ d`):
`∑_g μ_g • conjHerm (U_g) X = (Tr(X) / d) • I`. -/
theorem unitary2Design_forwardTwirl1 {G : Type} [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (X : HermitianMat (Fin d) ℂ) :
    (∑ g : G, μ.prob g • conjHerm (U g) X) = (X.trace / (d : ℝ)) • idHerm d := by
  have h2_conj : IsUnitary2Design μ (fun g => (U g)ᴴ) := by
    refine ⟨fun g => ?_, fun A => ?_⟩
    · rw [Matrix.conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp (h2.1 g)
    · rw [← backTwirl2_eq_twirl2_conjTranspose]
      exact unitary2Design_backTwirl2 μ U h2 A
  have h1 := (unitary2Design_is_1Design (by simpa using hd) μ (fun g => (U g)ᴴ) h2_conj).2 X.mat
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
  have htrC : X.mat.trace = ((X.trace : ℝ) : ℂ) := by
    have hconj : star X.mat.trace = X.mat.trace := by
      rw [← Matrix.trace_conjTranspose, X.H.eq]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hLHS : (∑ g : G, (μ.prob g • conjHerm (U g) X).mat) =
      twirl1 μ (fun g => (U g)ᴴ) X.mat := by
    unfold twirl1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [HermitianMat.mat_smul]
    ext a b
    simp [conjHerm, Matrix.smul_apply, Complex.real_smul]
  rw [hLHS, h1, htrC]
  ext a b
  simp [idHerm, Fintype.card_fin, Matrix.smul_apply, Complex.real_smul]

/-- Observable spectral-spread invariant `V_d(O) = ‖Π_{H₀} O‖² = Tr(O²) - Tr(O)² / d` (Eq. (24)). -/
def obsSpread {d : ℕ} (O : HermitianMat (Fin d) ℂ) : ℝ :=
  ‖projTraceless d O‖ ^ 2

theorem obsSpread_eq {d : ℕ} (hd : 1 ≤ d) (O : HermitianMat (Fin d) ℂ) :
    obsSpread O = ‖O‖ ^ 2 - O.trace ^ 2 / (d : ℝ) :=
  projTraceless_norm_sq hd O

theorem obsSpread_nonneg {d : ℕ} (O : HermitianMat (Fin d) ℂ) : 0 ≤ obsSpread O :=
  sq_nonneg _

/-- Exact second-moment inner-product average over any finite unitary 2-design (`2 ≤ d`)
(Appendix E Eq. (E4) & Appendix F Eq. (F3) unified master identity):
`E_U[⟪O, U X U†⟫²] = ((d Tr(X)² - ‖X‖²) Tr(O)² + (d ‖X‖² - Tr(X)²) ‖O‖²) / (d (d² - 1))`. -/
theorem unitary2Design_inner_sq_avg {G : Type} [Fintype G] {d : ℕ} (_hd : 2 ≤ d)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (O X : HermitianMat (Fin d) ℂ) :
    (∑ g : G, μ.prob g * ⟪O, conjHerm (U g) X⟫_ℝ ^ 2) =
      (((d : ℝ) * X.trace ^ 2 - ‖X‖ ^ 2) * O.trace ^ 2 +
        ((d : ℝ) * ‖X‖ ^ 2 - X.trace ^ 2) * ‖O‖ ^ 2) /
      ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  have htr_re (H : HermitianMat (Fin d) ℂ) : H.mat.trace = ((H.trace : ℝ) : ℂ) := by
    have hc : star H.mat.trace = H.mat.trace := by rw [← Matrix.trace_conjTranspose, H.H.eq]
    exact (Complex.conj_eq_iff_re.mp hc).symm
  have hnorm_re (H : HermitianMat (Fin d) ℂ) : (H.mat * H.mat).trace = ((‖H‖ ^ 2 : ℝ) : ℂ) := by
    rw [← real_inner_self_eq_norm_sq, herm_inner_complex_eq_trace]
  have htermC (g : G) :
      ((⟪O, conjHerm (U g) X⟫_ℝ ^ 2 : ℝ) : ℂ) =
        ((O.mat ⊗ₖ O.mat) * ((U g ⊗ₖ U g) * (X.mat ⊗ₖ X.mat) * (U g ⊗ₖ U g)ᴴ)).trace := by
    have hk_conj : (U g ⊗ₖ U g)ᴴ = (U g)ᴴ ⊗ₖ (U g)ᴴ := by
      ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hk_conj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    have h1 : (O.mat * (U g * X.mat * (U g)ᴴ)).trace = ((⟪O, conjHerm (U g) X⟫_ℝ : ℝ) : ℂ) := by
      simpa [conjHerm] using (herm_inner_complex_eq_trace O (conjHerm (U g) X)).symm
    rw [h1]
    push_cast
    ring
  have hsumC : ((∑ g : G, μ.prob g * ⟪O, conjHerm (U g) X⟫_ℝ ^ 2 : ℝ) : ℂ) =
      ((O.mat ⊗ₖ O.mat) * twirl2 μ U (X.mat ⊗ₖ X.mat)).trace := by
    unfold twirl2
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul, htermC g]
  rw [h2.2 (X.mat ⊗ₖ X.mat)] at hsumC
  unfold haarTwirl2 at hsumC
  have htrXX : (X.mat ⊗ₖ X.mat).trace = ((X.trace ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_kronecker, htr_re X]; push_cast; ring
  have hswXX : swapTrace (X.mat ⊗ₖ X.mat) = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
    unfold swapTrace
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Prod.swap_prod_mk]
    have : (∑ a : Fin d, ∑ b : Fin d, X.mat a b * X.mat b a) = (X.mat * X.mat).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [this, hnorm_re X]
  have htrOO : ((O.mat ⊗ₖ O.mat) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).trace =
      ((O.trace ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_one, Matrix.trace_kronecker, htr_re O]; push_cast; ring
  have hswOO : ((O.mat ⊗ₖ O.mat) * swapOp (Fin d)).trace = ((‖O‖ ^ 2 : ℝ) : ℂ) := by
    have : ((O.mat ⊗ₖ O.mat) * swapOp (Fin d)).trace = swapTrace (O.mat ⊗ₖ O.mat) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply, swapTrace]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x.swap]
      · simp [Prod.swap_swap]
      · intro y _ hy; simp [show y.swap ≠ x by intro h; exact hy (by rw [← h, Prod.swap_swap])]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [this]
    unfold swapTrace
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Prod.swap_prod_mk]
    have hmul : (∑ a : Fin d, ∑ b : Fin d, O.mat a b * O.mat b a) = (O.mat * O.mat).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hmul, hnorm_re O]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    htrXX, hswXX, htrOO, hswOO, Fintype.card_fin] at hsumC
  have hre := congr_arg Complex.re hsumC
  simp only [Complex.ofReal_re] at hre
  have hrhs_cast :
      (((d : ℂ) * ((X.trace ^ 2 : ℝ) : ℂ) - ((‖X‖ ^ 2 : ℝ) : ℂ)) /
          ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) * ((O.trace ^ 2 : ℝ) : ℂ) +
        ((d : ℂ) * ((‖X‖ ^ 2 : ℝ) : ℂ) - ((X.trace ^ 2 : ℝ) : ℂ)) /
          ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) * ((‖O‖ ^ 2 : ℝ) : ℂ)) =
      ((((((d : ℝ) * X.trace ^ 2 - ‖X‖ ^ 2) * O.trace ^ 2 +
        ((d : ℝ) * ‖X‖ ^ 2 - X.trace ^ 2) * ‖O‖ ^ 2) /
        ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrhs_cast, Complex.ofReal_re] at hre
  exact hre

/-- Appendix E Eq. (E4): Specialization of `unitary2Design_inner_sq_avg` to a unit-trace state
`ρ` with purity `P = ‖ρ‖²`:
`β = E_U[⟪O, U ρ U†⟫²] = Tr(O)² / d² + ((P - 1 / d) / (d² - 1)) * V_d(O)`. -/
theorem unitary2Design_state_inner_sq_avg {G : Type} [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (O ρ : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    (∑ g : G, μ.prob g * ⟪O, conjHerm (U g) ρ⟫_ℝ ^ 2) =
      O.trace ^ 2 / (d : ℝ) ^ 2 +
        ((‖ρ‖ ^ 2 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1)) * obsSpread O := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  rw [unitary2Design_inner_sq_avg hd μ U h2 O ρ, hρ_tr, obsSpread_eq hd1 O]
  field_simp [hd0, hd2]
  ring

/-- Appendix D Eqs. (16), (D13)–(D20): For ANY IC-POVM `E` (`2 ≤ d`, `0 < Tr(μ_i)`), ANY
state-independent dual frame `D`, ANY density state `ρ` with purity `P = ‖ρ‖²`, and ANY unitary
2-design `(μ, U)`:
1. `E_U[stateMSE (p_{U ρ U†}) D (U ρ U†)] = (∑_i (Tr(μ_i) / d) ‖D_i‖²) - P`;
2. `E_U[stateMSE] ≥ Tr(F_{I/d}⁻¹) - P ≥ d² + d - 1 - P`, with equality in the first bound for
   `D = μ̃^can` and equality in both bounds when `E` is tight rank-1! -/
theorem isospectral_stateMSE_lower_bound {J G : Type} [Fintype J] [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (ρ : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
    let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
    (∑ g : G, μ.prob g *
        stateMSE (fun i => ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ) D (conjHerm (U g) ρ)) =
      (∑ i : J, p_can i * ‖D i‖ ^ 2) - ‖ρ‖ ^ 2 ∧
    LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv - ‖ρ‖ ^ 2 ≤
      (∑ g : G, μ.prob g *
        stateMSE (fun i => ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ) D (conjHerm (U g) ρ)) ∧
    (d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2 ≤
      (∑ g : G, μ.prob g *
        stateMSE (fun i => ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ) D (conjHerm (U g) ρ)) := by
  dsimp only
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
  let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
  have hp_can_sum : (∑ i : J, p_can i) = 1 := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_tr : (∑ i : J, (effectVector E i).trace) = (d : ℝ) := by
      have h := povm_inner_sum_eq_trace E (idHerm d)
      have hterm (i : J) : ⟪effectVector E i, idHerm d⟫_ℝ = (effectVector E i).trace := by
        rw [real_inner_comm (idHerm d) (effectVector E i), idHerm_inner]
      simp_rw [hterm] at h
      simpa [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin] using h
    simp only [p_can, ← Finset.sum_div, hsum_tr, div_self hd0]
  have hprob_can (i : J) : ⟪effectVector E i, ((d : ℝ)⁻¹) • idHerm d⟫_ℝ = p_can i := by
    rw [real_inner_smul_right, real_inner_comm (idHerm d) (effectVector E i), idHerm_inner]
    simp [p_can, div_eq_mul_inv, mul_comm]
  have havg :
      (∑ g : G, μ.prob g *
          stateMSE (fun i => ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ) D (conjHerm (U g) ρ)) =
        (∑ i : J, p_can i * ‖D i‖ ^ 2) - ‖ρ‖ ^ 2 := by
    have hterm (g : G) :
        stateMSE (fun i => ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ) D (conjHerm (U g) ρ) =
          (∑ i : J, ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ * ‖D i‖ ^ 2) - ‖ρ‖ ^ 2 := by
      have hsum1 : (∑ i : J, ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ) = 1 := by
        rw [povm_inner_sum_eq_trace, conjHerm_trace (h2.1 g), hρ_tr]
      rw [stateMSE_eq_second_sub_sq _ _ _ hsum1 (hD (conjHerm (U g) ρ)),
        conjHerm_norm_sq (h2.1 g) ρ]
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (∑ g : G, μ.prob g * (⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ * ‖D i‖ ^ 2)) =
        ⟪effectVector E i, ∑ g : G, μ.prob g • conjHerm (U g) ρ⟫_ℝ * ‖D i‖ ^ 2 := by
      rw [inner_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [real_inner_smul_right]; ring
    rw [h1, unitary2Design_forwardTwirl1 hd μ U h2 ρ, hρ_tr, real_inner_smul_right,
      real_inner_comm (idHerm d) (effectVector E i), idHerm_inner]
    simp [p_can, div_eq_mul_inv, mul_comm]
  have hopt := (mseMap_optimal_loewner p_can (effectVector E) hp hic (((d : ℝ)⁻¹) • idHerm d)).2.2
    hp_can_sum hprob_can
  have htr_opt : stateMSE p_can D (((d : ℝ)⁻¹) • idHerm d) =
      (∑ i : J, p_can i * ‖D i‖ ^ 2) - ‖((d : ℝ)⁻¹) • idHerm d‖ ^ 2 := by
    apply stateMSE_eq_second_sub_sq p_can D (((d : ℝ)⁻¹) • idHerm d) hp_can_sum
    simp_rw [← hprob_can]
    exact hD (((d : ℝ)⁻¹) • idHerm d)
  have h1_le : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv - ‖ρ‖ ^ 2 ≤
      (∑ i : J, p_can i * ‖D i‖ ^ 2) - ‖ρ‖ ^ 2 := by
    have hle := hopt.2 D hD
    linarith [hopt.1, htr_opt]
  have h2_le := (canonFrame_inv_trace_lower_bound hd E htr hic).2.2.2.2
  exact ⟨havg, by rw [havg]; exact h1_le, by rw [havg]; linarith⟩

/-- Single-shot observable estimation variance for POVM `E`, dual `D`, state `ρ`, observable `O`:
`Var[ô | ρ, O] = ∑_i ⟪μ_i, ρ⟫ ⟪O, D_i⟫² - ⟪O, ρ⟫²` (Eq. (21), Appendix E Eq. (E1)). -/
def obsVariance {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (D : J → HermitianMat (Fin d) ℂ) (ρ O : HermitianMat (Fin d) ℂ) : ℝ :=
  (∑ i : J, ⟪effectVector E i, ρ⟫_ℝ * ⟪O, D i⟫_ℝ ^ 2) - ⟪O, ρ⟫_ℝ ^ 2

theorem obsVariance_eq_mseMap {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (D : J → HermitianMat (Fin d) ℂ) (ρ O : HermitianMat (Fin d) ℂ) :
    obsVariance E D ρ O =
      ⟪O, mseMap (fun i => ⟪effectVector E i, ρ⟫_ℝ) D ρ O⟫_ℝ :=
  (mseMap_quadratic_eq_variance _ D ρ O).symm

/-- Section IV Eqs. (22), (24) & Appendix E Eqs. (E3)–(E6): Isospectral state-averaged variance
for the canonical estimator `μ̃^can` over any finite unitary 2-design `(μ, U)` (`2 ≤ d`):
`Var[ô | P, O] = ⟪O₀, F_{I/d}⁻¹ O₀⟫ - ((P - 1 / d) / (d² - 1)) * V_d(O)`. -/
theorem isospectral_obs_variance_eq {J G : Type} [Fintype J] [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (ρ O : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
    (∑ g : G, μ.prob g * obsVariance E D_can (conjHerm (U g) ρ) O) =
      ⟪projTraceless d O, Finv (projTraceless d O)⟫_ℝ -
        ((‖ρ‖ ^ 2 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1)) * obsSpread O := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
  let D_can := weightedDual p_can (effectVector E) hp hic
  let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
  unfold obsVariance
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hfirst :
      (∑ g : G, μ.prob g * ∑ i : J, ⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ * ⟪O, D_can i⟫_ℝ ^ 2) =
        ⟪O, Finv O⟫_ℝ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (i : J) :
        (∑ g : G, μ.prob g * (⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ * ⟪O, D_can i⟫_ℝ ^ 2)) =
          p_can i * ⟪D_can i, O⟫_ℝ ^ 2 := by
      have h1 : (∑ g : G, μ.prob g * (⟪effectVector E i, conjHerm (U g) ρ⟫_ℝ * ⟪O, D_can i⟫_ℝ ^ 2)) =
          ⟪effectVector E i, ∑ g : G, μ.prob g • conjHerm (U g) ρ⟫_ℝ * ⟪O, D_can i⟫_ℝ ^ 2 := by
        rw [inner_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [real_inner_smul_right]; ring
      rw [h1, unitary2Design_forwardTwirl1 hd μ U h2 ρ, hρ_tr, real_inner_smul_right,
        real_inner_comm (idHerm d) (effectVector E i), idHerm_inner, real_inner_comm (D_can i) O]
      simp [p_can, div_eq_mul_inv, mul_comm]
    simp_rw [hinner]
    have hmom := congr_arg (fun v => ⟪O, v⟫_ℝ)
      (weighted_dual_second_moment p_can (effectVector E) hp hic O)
    rw [inner_sum] at hmom
    change (∑ i : J, ⟪O, p_can i • ⟪D_can i, O⟫_ℝ • D_can i⟫_ℝ) = ⟪O, Finv O⟫_ℝ at hmom
    have hterm2 (i : J) :
        ⟪O, p_can i • ⟪D_can i, O⟫_ℝ • D_can i⟫_ℝ = p_can i * ⟪D_can i, O⟫_ℝ ^ 2 := by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (D_can i) O, pow_two]
    simp_rw [hterm2] at hmom
    exact hmom
  rw [hfirst, unitary2Design_state_inner_sq_avg hd μ U h2 O ρ hρ_tr]
  have hdec := ((canonFrame_orthogonal_decomposition hd1 E htr).2.2 hic).2.1 O
  linarith

/-- Section IV Eq. (25) & Appendix E Eqs. (E7)–(E9): Rayleigh eigenvalue bounds on the
isospectral observable variance in terms of the positive spectrum `{λ_k}` of `F̃_{I/d}` on `H₀`. -/
theorem isospectral_obs_variance_rayleigh_bounds {J G : Type} [Fintype J] [Fintype G]
    {d : ℕ} (hd : 2 ≤ d) (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (ρ O : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    let hd1 : 1 ≤ d := by omega
    let lam := tracelessFrameEigenvalues hd1 E htr
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let varP := ∑ g : G, μ.prob g * obsVariance E D_can (conjHerm (U g) ρ) O
    (∀ lamMin lamMax : ℝ, 0 < lamMin → (∀ k, lamMin ≤ lam k) → (∀ k, lam k ≤ lamMax) →
      obsSpread O / lamMax - ((‖ρ‖ ^ 2 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1)) * obsSpread O ≤ varP ∧
      varP ≤ obsSpread O / lamMin - ((‖ρ‖ ^ 2 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1)) * obsSpread O) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let b := tracelessFrameEigenbasis hd1 E htr
  let lam := tracelessFrameEigenvalues hd1 E htr
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) hd_pos
  let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
  intro lamMin lamMax hminPos hmin hmax
  rw [isospectral_obs_variance_eq hd E htr hic μ U h2 ρ O hρ_tr]
  have hlam_pos (k : Fin (d ^ 2 - 1)) : 0 < lam k := lt_of_lt_of_le hminPos (hmin k)
  let O0 : tracelessSubspace d := ⟨projTraceless d O, projTraceless_trace hd1 O⟩
  have hO0_exp : O0 = ∑ k : Fin (d ^ 2 - 1), ⟪b k, O0⟫_ℝ • b k :=
    (b.sum_repr' O0).symm
  have hFinv_bk (k : Fin (d ^ 2 - 1)) : Finv (b k).1 = (lam k)⁻¹ • (b k).1 := by
    have heig : canonFrame E (b k).1 = lam k • (b k).1 :=
      congr_arg Subtype.val (canonFrameOnTraceless_apply_eigenbasis hd1 E htr k)
    have hinv_eq : Finv (canonFrame E (b k).1) = (b k).1 :=
      (weightedFrameInverse p_can (effectVector E) hp hic).apply_symm_apply (b k).1
    rw [heig, map_smul] at hinv_eq
    have hlk : lam k ≠ 0 := (hlam_pos k).ne'
    calc
      Finv (b k).1 = (lam k)⁻¹ • (lam k • Finv (b k).1) := by
        rw [smul_smul, inv_mul_cancel₀ hlk, one_smul]
      _ = (lam k)⁻¹ • (b k).1 := by rw [hinv_eq]
  have hO0_val : projTraceless d O = ∑ k : Fin (d ^ 2 - 1), ⟪b k, O0⟫_ℝ • (b k).1 := by
    have h := congr_arg Subtype.val hO0_exp
    simpa [O0, Submodule.coe_sum] using h
  have hquad : ⟪projTraceless d O, Finv (projTraceless d O)⟫_ℝ =
      ∑ k : Fin (d ^ 2 - 1), ⟪b k, O0⟫_ℝ ^ 2 / lam k := by
    conv_lhs => rw [hO0_val]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hFinv_bk k, smul_smul, real_inner_smul_right, sum_inner]
    have hsum_k : (∑ j : Fin (d ^ 2 - 1), ⟪⟪b j, O0⟫_ℝ • (b j).1, (b k).1⟫_ℝ) = ⟪b k, O0⟫_ℝ := by
      rw [Finset.sum_eq_single k]
      · rw [real_inner_smul_left]
        have h1 : ⟪(b k).1, (b k).1⟫_ℝ = 1 := by
          change ⟪b k, b k⟫_ℝ = 1
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
        rw [h1, mul_one]
      · intro j _ hjk
        rw [real_inner_smul_left]
        have h0 : ⟪(b j).1, (b k).1⟫_ℝ = 0 := by
          change ⟪b j, b k⟫_ℝ = 0
          exact b.orthonormal.2 hjk
        rw [h0, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_k]
    ring
  have hnorm : obsSpread O = ∑ k : Fin (d ^ 2 - 1), ⟪b k, O0⟫_ℝ ^ 2 := by
    change ‖O0‖ ^ 2 = ∑ k : Fin (d ^ 2 - 1), ⟪b k, O0⟫_ℝ ^ 2
    rw [← real_inner_self_eq_norm_sq]
    calc
      ⟪O0, O0⟫_ℝ = ⟪∑ k : Fin (d ^ 2 - 1), ⟪b k, O0⟫_ℝ • b k, O0⟫_ℝ := by
        rw [← hO0_exp]
      _ = ∑ k : Fin (d ^ 2 - 1), ⟪⟪b k, O0⟫_ℝ • b k, O0⟫_ℝ := sum_inner _ _ _
      _ = ∑ k : Fin (d ^ 2 - 1), ⟪b k, O0⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [traceless_inner_smul_left]
        ring
  have hsq4 : 4 ≤ d ^ 2 := by nlinarith
  have hm_pos : 0 < d ^ 2 - 1 := by omega
  have hmaxPos : 0 < lamMax := lt_of_lt_of_le (hlam_pos ⟨0, hm_pos⟩) (hmax ⟨0, hm_pos⟩)
  have hlo : obsSpread O / lamMax ≤ ⟪projTraceless d O, Finv (projTraceless d O)⟫_ℝ := by
    rw [hnorm, hquad, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ =>
      div_le_div_of_nonneg_left (sq_nonneg _) (hlam_pos k) (hmax k)
  have hhi : ⟪projTraceless d O, Finv (projTraceless d O)⟫_ℝ ≤ obsSpread O / lamMin := by
    rw [hnorm, hquad, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ =>
      div_le_div_of_nonneg_left (sq_nonneg _) hminPos (hmin k)
  constructor <;> linarith

/-- Section IV Eq. (26) & Appendix E Eq. (E15) (pure algebraic 5-line proof without calculus):
For ANY `m ≥ 2` real eigenvalues `λ : Fin m → ℝ` with `a = ∑ λ_k` and `b = ∑ λ_k²`:
1. `a² ≤ m b` (Cauchy–Schwarz);
2. Every lower bound `λ₁ ≤ λ_k` attained at some index `k₀` satisfies
   `λ₁ ≤ a / m - √((m - 1) (m b - a²)) / (m (m - 1)) = λ₁*` (Eq. (E15)),
   with equality achieved when `m - 1` eigenvalues equal `λ₁*` and one equals `a - (m - 1) λ₁*`! -/
theorem min_eigenvalue_upper_bound_moments {m : ℕ} (hm : 2 ≤ m) (lam : Fin m → ℝ)
    (k0 : Fin m) (hmin : ∀ k : Fin m, lam k0 ≤ lam k) :
    let a : ℝ := ∑ k : Fin m, lam k
    let b : ℝ := ∑ k : Fin m, lam k ^ 2
    a ^ 2 ≤ (m : ℝ) * b ∧
    lam k0 ≤ a / (m : ℝ) -
      Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * b - a ^ 2)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  dsimp only
  set a : ℝ := ∑ k : Fin m, lam k
  set b : ℝ := ∑ k : Fin m, lam k ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcs : a ^ 2 ≤ (m : ℝ) * b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) lam
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  refine ⟨hcs, ?_⟩
  -- Let x_k = λ_k - λ_{k0} ≥ 0. Then ∑ x_k² ≤ (∑ x_k)² because all cross terms x_j x_k ≥ 0!
  let x : Fin m → ℝ := fun k => lam k - lam k0
  have hx_nonneg (k : Fin m) : 0 ≤ x k := sub_nonneg.mpr (hmin k)
  have hsum_x : (∑ k : Fin m, x k) = a - (m : ℝ) * lam k0 := by
    simp [x, a, Finset.sum_sub_distrib, Finset.sum_const, Fintype.card_fin]
  have hsum_x2 : (∑ k : Fin m, x k ^ 2) = b - 2 * a * lam k0 + (m : ℝ) * lam k0 ^ 2 := by
    have hterm (k : Fin m) : x k ^ 2 = lam k ^ 2 - 2 * lam k * lam k0 + lam k0 ^ 2 := by
      dsimp [x]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [a, b]
  have hsq_le : (∑ k : Fin m, x k ^ 2) ≤ (∑ k : Fin m, x k) ^ 2 := by
    have hdiff : (∑ k : Fin m, x k) ^ 2 - ∑ k : Fin m, x k ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else x i * x j := by
      rw [pow_two, Finset.sum_mul_sum]
      have hdiag : (∑ k : Fin m, x k ^ 2) =
          ∑ i : Fin m, ∑ j : Fin m, if i = j then x i * x j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), pow_two]
      rw [hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        if i = j then (0 : ℝ) else x i * x j := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx_nonneg i) (hx_nonneg j)
    linarith
  rw [hsum_x, hsum_x2] at hsq_le
  -- Multiply by m > 0: (m - 1)(a - m λ_{k0})² ≥ m b - a²
  have hquad_ineq : ((m : ℝ) - 1) * ((m : ℝ) * b - a ^ 2) ≤
      (((m : ℝ) - 1) * (a - (m : ℝ) * lam k0)) ^ 2 := by
    have h1 : (m : ℝ) * b - a ^ 2 ≤ ((m : ℝ) - 1) * (a - (m : ℝ) * lam k0) ^ 2 := by
      nlinarith
    nlinarith
  have hgap_nonneg : 0 ≤ ((m : ℝ) - 1) * (a - (m : ℝ) * lam k0) := by
    have hax : 0 ≤ a - (m : ℝ) * lam k0 := by
      rw [← hsum_x]
      exact Finset.sum_nonneg fun k _ => hx_nonneg k
    exact mul_nonneg (le_of_lt hm1_pos) hax
  have hsqrt_le : Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * b - a ^ 2)) ≤
      ((m : ℝ) - 1) * (a - (m : ℝ) * lam k0) := by
    calc
      Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * b - a ^ 2))
          ≤ Real.sqrt ((((m : ℝ) - 1) * (a - (m : ℝ) * lam k0)) ^ 2) :=
        Real.sqrt_le_sqrt hquad_ineq
      _ = ((m : ℝ) - 1) * (a - (m : ℝ) * lam k0) := Real.sqrt_sq hgap_nonneg
  have hden : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hm_pos hm1_pos
  have hdiv := div_le_div_of_nonneg_right hsqrt_le (le_of_lt hden)
  have hsimp : ((m : ℝ) - 1) * (a - (m : ℝ) * lam k0) / ((m : ℝ) * ((m : ℝ) - 1)) =
      a / (m : ℝ) - lam k0 := by
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hm10 : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
    field_simp [hm0, hm10]
  linarith

/-- Section IV Eq. (26) & Appendix E Eq. (E16) applied to the traceless canonical frame `F̃_{I/d}`:
for ANY IC-POVM (`2 ≤ d`), there exists a nonzero traceless observable `O_worst` (the eigenvector
of the smallest eigenvalue `λ_min` of `F̃_{I/d}`) whose normalized isospectral variance satisfies
`Var[ô | P, O_worst] / V_d(O_worst) ≥ 1 / λ₁* - (P - 1 / d) / (d² - 1)` where
`λ₁* = a / m - √((m - 1)(m b - a²)) / (m (m - 1))` with `a = Tr(F̃_{I/d})`, `b = Tr(F̃_{I/d}²)`. -/
theorem worst_case_isospectral_variance_moment_bound {J G : Type} [Fintype J] [Fintype G]
    {d : ℕ} (hd : 2 ≤ d) (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (ρ : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    let m : ℕ := d ^ 2 - 1
    let a : ℝ := LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E)
    let b : ℝ := LinearMap.trace ℝ (HermitianMat (Fin d) ℂ)
      ((tracelessCanonFrame E).comp (tracelessCanonFrame E))
    let lam1Star : ℝ :=
      a / (m : ℝ) - Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * b - a ^ 2)) / ((m : ℝ) * ((m : ℝ) - 1))
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    ∃ O : HermitianMat (Fin d) ℂ, obsSpread O = 1 ∧
      (0 < lam1Star →
        1 / lam1Star - (‖ρ‖ ^ 2 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1) ≤
          ∑ g : G, μ.prob g * obsVariance E D_can (conjHerm (U g) ρ) O) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hsq4 : 4 ≤ d ^ 2 := by nlinarith
  have hm2 : 2 ≤ d ^ 2 - 1 := by omega
  have hm_pos : 0 < d ^ 2 - 1 := by omega
  let F0 := canonFrameOnTraceless hd1 E htr
  let basis := tracelessFrameEigenbasis hd1 E htr
  let lam := tracelessFrameEigenvalues hd1 E htr
  have hnonempty : (Finset.univ : Finset (Fin (d ^ 2 - 1))).Nonempty :=
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ lam hnonempty with ⟨k0, _, hk0_min⟩
  have hk0_all : ∀ k, lam k0 ≤ lam k := fun k => hk0_min k (Finset.mem_univ k)
  have hlam0_pos : 0 < lam k0 := by
    have hpos := canonFrameOnTraceless_pos hd1 E htr hic (basis k0) (basis.orthonormal.ne_zero k0)
    rw [canonFrameOnTraceless_apply_eigenbasis hd1 E htr k0, traceless_inner_smul_right,
      real_inner_self_eq_norm_sq, basis.orthonormal.1 k0, one_pow, mul_one] at hpos
    exact hpos
  have ha_eq : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) =
      ∑ k : Fin (d ^ 2 - 1), lam k := by
    rw [tracelessCanonFrame, trace_traceless_block_eq hd1 (canonFrame E) F0 (fun _ => rfl),
      superTrace_eq_sum_orthonormal basis F0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [canonFrameOnTraceless_apply_eigenbasis hd1 E htr k, traceless_inner_smul_right,
      real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one]
  have hb_eq : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ)
      ((tracelessCanonFrame E).comp (tracelessCanonFrame E)) =
      ∑ k : Fin (d ^ 2 - 1), lam k ^ 2 := by
    have hcomp_eq : (tracelessCanonFrame E).comp (tracelessCanonFrame E) =
        (projTraceless d).comp (((canonFrame E).comp ((projTraceless d).comp (canonFrame E))).comp
          (projTraceless d)) := by
      ext1 X
      simp [tracelessCanonFrame, projTraceless_idempotent hd1]
    rw [hcomp_eq]
    have hblock : ∀ X : tracelessSubspace d,
        ((F0.comp F0) X).1 = ((canonFrame E).comp ((projTraceless d).comp (canonFrame E))) X.1 := by
      intro X
      simp only [LinearMap.comp_apply]
      have htrF0 : (canonFrame E X.1).trace = 0 := mem_tracelessSubspace.mp (F0 X).2
      have h1 : projTraceless d (canonFrame E X.1) = (F0 X).1 := by
        rw [projTraceless_apply, htrF0, zero_div, zero_smul, sub_zero]
        rfl
      rw [h1]; rfl
    rw [trace_traceless_block_eq hd1 _ (F0.comp F0) hblock,
      superTrace_eq_sum_orthonormal basis (F0.comp F0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [LinearMap.comp_apply]
    rw [canonFrameOnTraceless_apply_eigenbasis hd1 E htr k, map_smul,
      canonFrameOnTraceless_apply_eigenbasis hd1 E htr k,
      smul_smul, traceless_inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 k,
      one_pow, mul_one, pow_two]
  have hmom := (min_eigenvalue_upper_bound_moments hm2 lam k0 hk0_all).2
  have hspread : obsSpread (basis k0).1 = 1 := by
    unfold obsSpread
    rw [projTraceless_apply, mem_tracelessSubspace.mp (basis k0).2, zero_div, zero_smul, sub_zero]
    have h1 : ‖(basis k0).1‖ = 1 := basis.orthonormal.1 k0
    rw [h1, one_pow]
  refine ⟨(basis k0).1, hspread, fun _ => ?_⟩
  rw [isospectral_obs_variance_eq hd E htr hic μ U h2 ρ (basis k0).1 hρ_tr, hspread, mul_one]
  have hp0 : projTraceless d (basis k0).1 = (basis k0).1 := by
    rw [projTraceless_apply, mem_tracelessSubspace.mp (basis k0).2, zero_div, zero_smul, sub_zero]
  rw [hp0]
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
  let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
  have hFinv_k0 : Finv (basis k0).1 = (lam k0)⁻¹ • (basis k0).1 := by
    have heig : canonFrame E (basis k0).1 = lam k0 • (basis k0).1 :=
      congr_arg Subtype.val (canonFrameOnTraceless_apply_eigenbasis hd1 E htr k0)
    have hinv_eq : Finv (canonFrame E (basis k0).1) = (basis k0).1 :=
      (weightedFrameInverse p_can (effectVector E) hp hic).apply_symm_apply (basis k0).1
    rw [heig, map_smul] at hinv_eq
    have hlk : lam k0 ≠ 0 := hlam0_pos.ne'
    calc
      Finv (basis k0).1 = (lam k0)⁻¹ • (lam k0 • Finv (basis k0).1) := by
        rw [smul_smul, inv_mul_cancel₀ hlk, one_smul]
      _ = (lam k0)⁻¹ • (basis k0).1 := by rw [hinv_eq]
  have hval : ⟪(basis k0).1, Finv (basis k0).1⟫_ℝ = 1 / lam k0 := by
    rw [hFinv_k0, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : ‖basis k0‖ = 1 := basis.orthonormal.1 k0
    change (lam k0)⁻¹ * ‖basis k0‖ ^ 2 = 1 / lam k0
    rw [h1, one_pow, mul_one, one_div]
  change 1 / _ - _ ≤ ⟪(basis k0).1, Finv (basis k0).1⟫_ℝ - _
  rw [hval]
  have hinv_le : 1 / (LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) /
        ((d ^ 2 - 1 : ℕ) : ℝ) -
      Real.sqrt ((((d ^ 2 - 1 : ℕ) : ℝ) - 1) *
        (((d ^ 2 - 1 : ℕ) : ℝ) *
          LinearMap.trace ℝ (HermitianMat (Fin d) ℂ)
            ((tracelessCanonFrame E).comp (tracelessCanonFrame E)) -
          LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (tracelessCanonFrame E) ^ 2)) /
        (((d ^ 2 - 1 : ℕ) : ℝ) * (((d ^ 2 - 1 : ℕ) : ℝ) - 1))) ≤ 1 / lam k0 := by
    apply one_div_le_one_div_of_le hlam0_pos
    rw [ha_eq, hb_eq]
    exact hmom
  linarith

/-- Section IV Eq. (27) & Appendix E Eqs. (E17)–(E20): Exact isospectral observable variance for
any tight rank-1 IC-POVM (`2 ≤ d`), plus specialization to:
- rank-1 projectors `P_ψ` (`Tr(P_ψ) = 1, ‖P_ψ‖² = 1`): `Var = (d² + d - 1 - P) / (d(d + 1)) ≤ 1`;
- normalized traceless observables (`Tr(O) = 0, ‖O‖² = 1`): `Var = (d² + d - 1 - P) / (d² - 1)`;
- Pauli-type observables (`Tr(O) = 0, ‖O‖² = d`): `Var = d (d² + d - 1 - P) / (d² - 1)`. -/
theorem tightRankOne_isospectral_obs_variance {J G : Type} [Fintype J] [Fintype G]
    {d : ℕ} (hd : 2 ≤ d) {E : FinitePOVM J d} (R : RankOneDecomp E)
    (htight : IsTightCanonFrame E)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    (ρ O : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    let hic := (tightRankOne_canonical_closed_form (by omega) R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let varP := ∑ g : G, μ.prob g * obsVariance E D_can (conjHerm (U g) ρ) O
    varP = obsSpread O * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1) ∧
    (O.trace = 1 → ‖O‖ ^ 2 = 1 →
      varP = ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) ∧
      (1 / (d : ℝ) ≤ ‖ρ‖ ^ 2 → ‖ρ‖ ^ 2 ≤ 1 → 2 / 3 ≤ varP ∧ varP ≤ 1)) ∧
    (O.trace = 0 → ‖O‖ ^ 2 = 1 →
      varP = ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1)) ∧
    (O.trace = 0 → ‖O‖ ^ 2 = (d : ℝ) →
      varP = (d : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1)) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hd_sub1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd_add1 : (d : ℝ) + 1 ≠ 0 := by linarith
  let hic := (tightRankOne_canonical_closed_form hd1 R htight).1
  have hclosed := (tightRankOne_canonical_closed_form hd1 R htight).2 hic
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i =>
    div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
  let D_can := weightedDual p_can (effectVector E) hp hic
  let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
  have hmain : (∑ g : G, μ.prob g * obsVariance E D_can (conjHerm (U g) ρ) O) =
      obsSpread O * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1) := by
    rw [isospectral_obs_variance_eq hd E R.effect_trace_pos hic μ U h2 ρ O hρ_tr]
    have hFinv_O0 : Finv (projTraceless d O) = (((d : ℝ) + 1) / (d : ℝ)) • projTraceless d O := by
      change (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap (projTraceless d O) = _
      rw [hclosed.1]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, outerMap_apply,
        idHerm_inner, projTraceless_trace hd1 O, zero_smul, sub_zero, smul_smul]
      congr 1; ring
    have hquad : ⟪projTraceless d O, Finv (projTraceless d O)⟫_ℝ =
        (((d : ℝ) + 1) / (d : ℝ)) * obsSpread O := by
      rw [hFinv_O0, real_inner_smul_right, real_inner_self_eq_norm_sq, obsSpread]
    rw [hquad]
    field_simp [hd0, hd2_ne]
    ring
  refine ⟨hmain, ?_, ?_, ?_⟩
  · intro htr1 hnorm1
    have hsp : obsSpread O = ((d : ℝ) - 1) / (d : ℝ) := by
      rw [obsSpread_eq hd1 O, htr1, hnorm1]; field_simp [hd0]
    have hproj : (∑ g : G, μ.prob g * obsVariance E D_can (conjHerm (U g) ρ) O) =
        ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
      rw [hmain, hsp]
      field_simp [hd0, hd_sub1, hd_add1, hd2_ne]
      ring
    refine ⟨hproj, fun hPlo hPhi => ?_⟩
    rw [hproj]
    have hden_pos : 0 < (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hden_pos]
      nlinarith
    · rw [div_le_one hden_pos]
      have hP_pos : 0 < ‖ρ‖ ^ 2 := by
        have : 0 < 1 / (d : ℝ) := div_pos one_pos (by linarith)
        linarith
      linarith
  · intro htr0 hnorm1
    rw [hmain, obsSpread_eq hd1 O, htr0, hnorm1]
    ring
  · intro htr0 hnormd
    rw [hmain, obsSpread_eq hd1 O, htr0, hnormd]
    ring

/-- Appendix F Eqs. (F1)–(F10): Doubly-averaged observable variance over any pair of unitary
2-designs `(μ, U)` (isospectral states) and `(ν, V)` (isospectral observables) for ANY IC-POVM `E`
(`2 ≤ d`, `0 < Tr(μ_i)`):
1. `E_V[E_U[Var[ô | U ρ U†, V O V†]]] = (V_d(O) / (d² - 1)) * (Tr(F_{I/d}⁻¹) - P)` (Eq. (F3));
2. `Var[ô | O] ≥ V_d(O) * (d² + d - 1 - P) / (d² - 1)` (Eq. (F4));
3. Projector bound `Var[ô | P_ψ] ≥ 1 - (1 + P) / (d (d + 1)) ≥ 2 / 3` (Eqs. (F5)–(F6));
4. Pauli bound `Var[ô | O_n] ≥ d + 1 - (d P - 1) / (d² - 1)` (Eq. (F7));
5. Exact Pauli-to-projector ratio `Var[ô | O_n] = (d² / (d - 1)) * Var[ô | P_ψ]` (Eq. (F10)). -/
theorem doubly_averaged_obs_variance {J G H : Type} [Fintype J] [Fintype G] [Fintype H]
    {d : ℕ} (hd : 2 ≤ d) (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (μ : FinDist G) (U : G → Operator d) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Operator d) (h2V : IsUnitary2Design ν V)
    (ρ O : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
    let doubleVar (A : HermitianMat (Fin d) ℂ) : ℝ :=
      ∑ h : H, ν.prob h * ∑ g : G, μ.prob g *
        obsVariance E D_can (conjHerm (U g) ρ) (conjHerm (V h) A)
    doubleVar O =
      obsSpread O / ((d : ℝ) ^ 2 - 1) *
        (LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv - ‖ρ‖ ^ 2) ∧
    obsSpread O * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1) ≤ doubleVar O ∧
    (O.trace = 1 → ‖O‖ ^ 2 = 1 →
      1 - (1 + ‖ρ‖ ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) ≤ doubleVar O ∧
      (‖ρ‖ ^ 2 ≤ 1 → 2 / 3 ≤ doubleVar O)) ∧
    (O.trace = 0 → ‖O‖ ^ 2 = (d : ℝ) →
      (d : ℝ) + 1 - ((d : ℝ) * ‖ρ‖ ^ 2 - 1) / ((d : ℝ) ^ 2 - 1) ≤ doubleVar O) ∧
    (∀ O_proj O_pauli : HermitianMat (Fin d) ℂ,
      O_proj.trace = 1 → ‖O_proj‖ ^ 2 = 1 → O_pauli.trace = 0 → ‖O_pauli‖ ^ 2 = (d : ℝ) →
      doubleVar O_pauli = ((d : ℝ) ^ 2 / ((d : ℝ) - 1)) * doubleVar O_proj) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hd2_pos
  have hd_sub1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd_add1 : (d : ℝ) + 1 ≠ 0 := by linarith
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))
  let D_can := weightedDual p_can (effectVector E) hp hic
  let Finv := (weightedFrameInverse p_can (effectVector E) hp hic).toLinearMap
  let b := tracelessFrameEigenbasis hd1 E htr
  let lam := tracelessFrameEigenvalues hd1 E htr
  have hlam_pos (k : Fin (d ^ 2 - 1)) : 0 < lam k := by
    have hpos := canonFrameOnTraceless_pos hd1 E htr hic (b k) (b.orthonormal.ne_zero k)
    rw [canonFrameOnTraceless_apply_eigenbasis hd1 E htr k, traceless_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one] at hpos
    exact hpos
  have hFinv_bk (k : Fin (d ^ 2 - 1)) : Finv (b k).1 = (lam k)⁻¹ • (b k).1 := by
    have heig : canonFrame E (b k).1 = lam k • (b k).1 :=
      congr_arg Subtype.val (canonFrameOnTraceless_apply_eigenbasis hd1 E htr k)
    have hinv_eq : Finv (canonFrame E (b k).1) = (b k).1 :=
      (weightedFrameInverse p_can (effectVector E) hp hic).apply_symm_apply (b k).1
    rw [heig, map_smul] at hinv_eq
    have hlk : lam k ≠ 0 := (hlam_pos k).ne'
    calc
      Finv (b k).1 = (lam k)⁻¹ • (lam k • Finv (b k).1) := by
        rw [smul_smul, inv_mul_cancel₀ hlk, one_smul]
      _ = (lam k)⁻¹ • (b k).1 := by rw [hinv_eq]
  -- Helper proving Eq. (F3) for ANY observable A!
  have hF3_any : ∀ A : HermitianMat (Fin d) ℂ,
      (∑ h : H, ν.prob h * ∑ g : G, μ.prob g *
        obsVariance E D_can (conjHerm (U g) ρ) (conjHerm (V h) A)) =
      obsSpread A / ((d : ℝ) ^ 2 - 1) *
        (LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv - ‖ρ‖ ^ 2) := by
    intro A
    have hinner (h : H) :
        (∑ g : G, μ.prob g * obsVariance E D_can (conjHerm (U g) ρ) (conjHerm (V h) A)) =
          ⟪projTraceless d (conjHerm (V h) A), Finv (projTraceless d (conjHerm (V h) A))⟫_ℝ -
            ((‖ρ‖ ^ 2 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1)) * obsSpread A := by
      rw [isospectral_obs_variance_eq hd E htr hic μ U h2U ρ (conjHerm (V h) A) hρ_tr]
      congr 2
      unfold obsSpread
      rw [conjHerm_projTraceless (h2V.1 h) A, conjHerm_norm_sq (h2V.1 h)]
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ν.sum_one, one_mul]
    -- Expand ⟪A₀(h), Finv A₀(h)⟫ in the eigenbasis b of F0
    have hquad_h (h : H) :
        ⟪projTraceless d (conjHerm (V h) A), Finv (projTraceless d (conjHerm (V h) A))⟫_ℝ =
          ∑ k : Fin (d ^ 2 - 1), (lam k)⁻¹ * ⟪(b k).1, conjHerm (V h) (projTraceless d A)⟫_ℝ ^ 2 := by
      let A0h : tracelessSubspace d :=
        ⟨conjHerm (V h) (projTraceless d A), by
          rw [mem_tracelessSubspace, conjHerm_trace (h2V.1 h), projTraceless_trace hd1 A]⟩
      have hA0_eq : projTraceless d (conjHerm (V h) A) = A0h.1 :=
        conjHerm_projTraceless (h2V.1 h) A
      have hA0_val : A0h.1 = ∑ k : Fin (d ^ 2 - 1), ⟪b k, A0h⟫_ℝ • (b k).1 := by
        have := congr_arg Subtype.val (b.sum_repr' A0h).symm
        simpa [Submodule.coe_sum] using this
      rw [hA0_eq]
      conv_lhs => rw [hA0_val]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hFinv_bk k, smul_smul, real_inner_smul_right, sum_inner]
      have hsum_k : (∑ j : Fin (d ^ 2 - 1), ⟪⟪b j, A0h⟫_ℝ • (b j).1, (b k).1⟫_ℝ) = ⟪b k, A0h⟫_ℝ := by
        rw [Finset.sum_eq_single k]
        · rw [real_inner_smul_left]
          have h1 : ⟪(b k).1, (b k).1⟫_ℝ = 1 := by
            change ⟪b k, b k⟫_ℝ = 1
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
          rw [h1, mul_one]
        · intro j _ hjk
          rw [real_inner_smul_left]
          have h0 : ⟪(b j).1, (b k).1⟫_ℝ = 0 := by
            change ⟪b j, b k⟫_ℝ = 0
            exact b.orthonormal.2 hjk
          rw [h0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_k]
      change ⟪b k, A0h⟫_ℝ * (lam k)⁻¹ * ⟪b k, A0h⟫_ℝ = (lam k)⁻¹ * ⟪b k, A0h⟫_ℝ ^ 2
      ring
    simp_rw [hquad_h, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hk_avg (k : Fin (d ^ 2 - 1)) :
        (∑ h : H, ν.prob h * ((lam k)⁻¹ * ⟪(b k).1, conjHerm (V h) (projTraceless d A)⟫_ℝ ^ 2)) =
          (lam k)⁻¹ * (obsSpread A / ((d : ℝ) ^ 2 - 1)) := by
      have h1 : (∑ h : H, ν.prob h *
            ((lam k)⁻¹ * ⟪(b k).1, conjHerm (V h) (projTraceless d A)⟫_ℝ ^ 2)) =
          (lam k)⁻¹ * ∑ h : H, ν.prob h * ⟪(b k).1, conjHerm (V h) (projTraceless d A)⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [h1, unitary2Design_inner_sq_avg hd ν V h2V (b k).1 (projTraceless d A)]
      rw [projTraceless_trace hd1 A, mem_tracelessSubspace.mp (b k).2]
      have hbk_norm : ‖(b k).1‖ ^ 2 = 1 := by
        change ‖b k‖ ^ 2 = 1
        rw [b.orthonormal.1 k, one_pow]
      rw [hbk_norm]
      change (lam k)⁻¹ * _ = (lam k)⁻¹ * (‖projTraceless d A‖ ^ 2 / ((d : ℝ) ^ 2 - 1))
      congr 1
      field_simp [hd0, hd2_ne]
      ring
    simp_rw [hk_avg, ← Finset.sum_mul]
    -- Identify ∑ (lam k)⁻¹ = Tr(Finv) - 1 / d
    have htr_inv_sum : (∑ k : Fin (d ^ 2 - 1), (lam k)⁻¹) =
        LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) Finv - 1 / (d : ℝ) := by
      have hFinv_traceless (X : tracelessSubspace d) : Finv X.1 ∈ tracelessSubspace d := by
        rw [mem_tracelessSubspace, ← idHerm_inner, real_inner_comm]
        have hFinv_sym : ∀ u v, ⟪Finv u, v⟫_ℝ = ⟪u, Finv v⟫_ℝ := by
          intro u v
          have hu : canonFrame E (Finv u) = u :=
            (weightedFrameInverse p_can (effectVector E) hp hic).symm_apply_apply u
          have hv : canonFrame E (Finv v) = v :=
            (weightedFrameInverse p_can (effectVector E) hp hic).symm_apply_apply v
          calc
            ⟪Finv u, v⟫_ℝ = ⟪Finv u, canonFrame E (Finv v)⟫_ℝ := by rw [hv]
            _ = ⟪canonFrame E (Finv u), Finv v⟫_ℝ := (frame_symm _ _ _ _).symm
            _ = ⟪u, Finv v⟫_ℝ := by rw [hu]
        have hFid_inv := ((canonFrame_orthogonal_decomposition hd1 E htr).2.2 hic).1
        rw [hFinv_sym, hFid_inv, real_inner_smul_right, real_inner_comm (idHerm d), idHerm_inner,
          mem_tracelessSubspace.mp X.2, mul_zero]
      let Finv0 : tracelessSubspace d →ₗ[ℝ] tracelessSubspace d :=
        { toFun := fun X => ⟨Finv X.1, hFinv_traceless X⟩
          map_add' := fun X Y => by apply Subtype.ext; exact map_add Finv X.1 Y.1
          map_smul' := fun c X => by apply Subtype.ext; exact map_smul Finv c X.1 }
      have hdecomp := ((canonFrame_orthogonal_decomposition hd1 E htr).2.2 hic).2.2
      rw [trace_traceless_block_eq hd1 Finv Finv0 (fun _ => rfl),
        superTrace_eq_sum_orthonormal b Finv0] at hdecomp
      have heq : (∑ k : Fin (d ^ 2 - 1), ⟪b k, Finv0 (b k)⟫_ℝ) =
          ∑ k : Fin (d ^ 2 - 1), (lam k)⁻¹ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        change ⟪(b k).1, Finv (b k).1⟫_ℝ = (lam k)⁻¹
        rw [hFinv_bk k, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
        change (lam k)⁻¹ * ‖b k‖ ^ 2 = (lam k)⁻¹
        rw [h1, one_pow, mul_one]
      rw [heq] at hdecomp
      linarith
    rw [htr_inv_sum]
    ring
  have hF3_O := hF3_any O
  have htr_lb := (canonFrame_inv_trace_lower_bound hd E htr hic).2.2.2.2
  have hF4 : obsSpread O * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1) ≤
      (∑ h : H, ν.prob h * ∑ g : G, μ.prob g *
        obsVariance E D_can (conjHerm (U g) ρ) (conjHerm (V h) O)) := by
    rw [hF3_O, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (obsSpread_nonneg O) (le_of_lt hd2_pos))
  refine ⟨hF3_O, hF4, ?_, ?_, ?_⟩
  · intro htr1 hnorm1
    have hsp : obsSpread O = ((d : ℝ) - 1) / (d : ℝ) := by
      rw [obsSpread_eq hd1 O, htr1, hnorm1]; field_simp [hd0]
    have hlb : 1 - (1 + ‖ρ‖ ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) =
        obsSpread O * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1) := by
      rw [hsp]; field_simp [hd0, hd_sub1, hd_add1, hd2_ne]; ring
    refine ⟨by linarith, fun hPhi => ?_⟩
    have hden_pos : 0 < (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
    have h23 : (2 : ℝ) / 3 ≤ 1 - (1 + ‖ρ‖ ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
      have : (1 + ‖ρ‖ ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        nlinarith
      linarith
    linarith
  · intro htr0 hnormd
    have hsp : obsSpread O = (d : ℝ) := by rw [obsSpread_eq hd1 O, htr0, hnormd]; ring
    have hlb : (d : ℝ) + 1 - ((d : ℝ) * ‖ρ‖ ^ 2 - 1) / ((d : ℝ) ^ 2 - 1) =
        obsSpread O * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - ‖ρ‖ ^ 2) / ((d : ℝ) ^ 2 - 1) := by
      rw [hsp]; field_simp [hd2_ne]; ring
    linarith
  · intro O_proj O_pauli hp_tr hp_n hpa_tr hpa_n
    rw [hF3_any O_pauli, hF3_any O_proj]
    have hsp1 : obsSpread O_proj = ((d : ℝ) - 1) / (d : ℝ) := by
      rw [obsSpread_eq hd1 O_proj, hp_tr, hp_n]; field_simp [hd0]
    have hsp2 : obsSpread O_pauli = (d : ℝ) := by
      rw [obsSpread_eq hd1 O_pauli, hpa_tr, hpa_n]; ring
    rw [hsp1, hsp2]
    field_simp [hd0, hd_sub1, hd2_ne]

/-! ## Section 4: State-Dependent `A` Operator & Weighted 3-Design Variance (§V, Eqs. (28)–(37)) -/

/-- State-dependent variance operator `A = ∑_b ⟪O, D_b⟫² • μ_b` (Section V, Eq. (29)). -/
def varOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (D : J → HermitianMat (Fin d) ℂ) (O : HermitianMat (Fin d) ℂ) : HermitianMat (Fin d) ℂ :=
  ∑ i : J, ⟪O, D i⟫_ℝ ^ 2 • effectVector E i

theorem varOp_posSemidef {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (D : J → HermitianMat (Fin d) ℂ) (O : HermitianMat (Fin d) ℂ) :
    (varOp E D O).mat.PosSemidef := by
  unfold varOp
  rw [HermitianMat.mat_finset_sum]
  have hsum : ∀ s : Finset J, (∑ i ∈ s, (⟪O, D i⟫_ℝ ^ 2 • effectVector E i).mat).PosSemidef := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Operator d).PosSemidef)
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have hterm : (⟪O, D a⟫_ℝ ^ 2 • effectVector E a).mat.PosSemidef := by
        have hsmul : ((⟪O, D a⟫_ℝ ^ 2 : ℝ) : ℂ) • E.effect a =
            (⟪O, D a⟫_ℝ ^ 2 • effectVector E a).mat := by
          rw [HermitianMat.mat_smul]
          ext r c
          change ((⟪O, D a⟫_ℝ ^ 2 : ℝ) : ℂ) * E.effect a r c =
            ((⟪O, D a⟫_ℝ ^ 2 : ℝ) : ℂ) * (effectVector E a).mat r c
          rfl
        rw [← hsmul]
        exact posSemidef_real_smul (finitePOVM_effect_posSemidef E a) (sq_nonneg _)
      exact hterm.add ih
  exact hsum Finset.univ

/-- Helper: Rayleigh spectral bounds for `⟪H, ρ⟫_ℝ` with Hermitian `H` and density `ρ`. -/
theorem hermitian_density_rayleigh_bounds {d : ℕ} (hd : 1 ≤ d)
    (H : HermitianMat (Fin d) ℂ) {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (lo hi : ℝ) (hlo : ∀ k : Fin d, lo ≤ H.H.eigenvalues k)
    (hhi : ∀ k : Fin d, H.H.eigenvalues k ≤ hi) :
    lo ≤ ⟪H, densityHerm ρ hρ⟫_ℝ ∧ ⟪H, densityHerm ρ hρ⟫_ℝ ≤ hi := by
  have _ := hd
  let U : Operator d := (H.H.eigenvectorUnitary : Operator d)
  let D : Operator d := Matrix.diagonal (RCLike.ofReal ∘ H.H.eigenvalues)
  have hspec : H.mat = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using H.H.spectral_theorem
  have hU_mul : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self H.H.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  let σ : Operator d := Uᴴ * ρ * U
  have hσ_psd : σ.PosSemidef := by
    have := hρ.1.mul_mul_conjTranspose_same Uᴴ
    simpa [σ, Matrix.conjTranspose_conjTranspose] using this
  have hσ_diag_nonneg (k : Fin d) : 0 ≤ (σ k k).re :=
    (Complex.le_def.mp hσ_psd.diag_nonneg).1
  have hσ_tr : (∑ k : Fin d, (σ k k).re) = 1 := by
    have htrC : σ.trace = 1 := by
      calc
        σ.trace = (Uᴴ * ρ * U).trace := rfl
        _ = (U * (Uᴴ * ρ)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((U * Uᴴ) * ρ).trace := by rw [Matrix.mul_assoc]
        _ = ρ.trace := by rw [mul_eq_one_comm.mp hU_mul, Matrix.one_mul]
        _ = 1 := hρ.2
    have hre := congr_arg Complex.re htrC
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hre
  have hinner : ⟪H, densityHerm ρ hρ⟫_ℝ = ∑ k : Fin d, H.H.eigenvalues k * (σ k k).re := by
    rw [HermitianMat.inner_eq_re_trace]
    have htrC : (H.mat * ρ).trace = (D * σ).trace := by
      calc
        (H.mat * ρ).trace = (U * D * Uᴴ * ρ).trace := by rw [hspec]
        _ = (D * (Uᴴ * ρ * U)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
          simp only [Matrix.mul_assoc]
        _ = (D * σ).trace := rfl
    change (H.mat * ρ).trace.re = _
    rw [htrC]
    simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hinner]
  constructor
  · calc
      lo = ∑ k : Fin d, lo * (σ k k).re := by rw [← Finset.mul_sum, hσ_tr, mul_one]
      _ ≤ ∑ k : Fin d, H.H.eigenvalues k * (σ k k).re :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hlo k) (hσ_diag_nonneg k)
  · calc
      ∑ k : Fin d, H.H.eigenvalues k * (σ k k).re
          ≤ ∑ k : Fin d, hi * (σ k k).re :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hhi k) (hσ_diag_nonneg k)
      _ = hi := by rw [← Finset.mul_sum, hσ_tr, mul_one]

/-- Section V Eqs. (28)–(31): State-dependent variance identity `Var[ô | ρ] + ⟪O, ρ⟫² = ⟪A, ρ⟫`
and spectral best/worst-case bounds `λ_min(A) ≤ ⟪A, ρ⟫ ≤ λ_max(A)` and `Var[ô | ρ] ≤ λ_max(A)`. -/
theorem state_dependent_variance_bounds {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ)
    (O : HermitianMat (Fin d) ℂ) {ρ : Operator d} (hρ : IsDensityOperator ρ) :
    obsVariance E D (densityHerm ρ hρ) O + ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 =
      ⟪varOp E D O, densityHerm ρ hρ⟫_ℝ ∧
    (∀ lo hi : ℝ,
      (∀ k : Fin d, lo ≤ (varOp E D O).H.eigenvalues k) →
      (∀ k : Fin d, (varOp E D O).H.eigenvalues k ≤ hi) →
      lo ≤ ⟪varOp E D O, densityHerm ρ hρ⟫_ℝ ∧
      ⟪varOp E D O, densityHerm ρ hρ⟫_ℝ ≤ hi ∧
      obsVariance E D (densityHerm ρ hρ) O ≤ hi) := by
  have hid : obsVariance E D (densityHerm ρ hρ) O + ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 =
      ⟪varOp E D O, densityHerm ρ hρ⟫_ℝ := by
    unfold obsVariance varOp
    rw [sub_add_cancel, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, mul_comm]
  refine ⟨hid, fun lo hi hlo hhi => ?_⟩
  have hb := hermitian_density_rayleigh_bounds hd (varOp E D O) hρ lo hi hlo hhi
  exact ⟨hb.1, hb.2, by nlinarith [sq_nonneg ⟪O, densityHerm ρ hρ⟫_ℝ]⟩

/-- Weighted complex projective 3-design condition for a rank-1 POVM (Section V, Eqs. (33)–(35)):
`S_3 = ∑_b w_b P_b^{⊗3} = (6 / ((d + 1)(d + 2))) • Π_{sym,3}`. -/
def IsWeighted3Design {J : Type} [Fintype J] {d : ℕ} {E : FinitePOVM J d}
    (R : RankOneDecomp E) : Prop :=
  (∑ i : J, (R.weight i : ℂ) • kron3 (R.proj i).mat (R.proj i).mat (R.proj i).mat) =
    ((6 : ℂ) / (((d : ℂ) + 1) * ((d : ℂ) + 2))) • sym3Proj (Fin d)

/-- Every weighted complex projective 3-design is automatically a weighted 2-design (hence a tight
rank-1 IC-POVM), obtained by taking the partial trace `partialTrace3` via `partialTrace3_sym3Proj`. -/
theorem weighted3Design_isWeighted2Design {J : Type} [Fintype J] {d : ℕ}
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R) :
    IsWeighted2Design R := by
  have hpt := congr_arg partialTrace3 h3
  have hLHS : partialTrace3 (∑ i : J, (R.weight i : ℂ) •
        kron3 (R.proj i).mat (R.proj i).mat (R.proj i).mat) =
      ∑ i : J, (R.weight i : ℂ) • ((R.proj i).mat ⊗ₖ (R.proj i).mat) := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [partialTrace3, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      kron3, Matrix.kroneckerMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htrC : (R.proj i).mat.trace = 1 := by
      have hc : star (R.proj i).mat.trace = (R.proj i).mat.trace := by
        rw [← Matrix.trace_conjTranspose, (R.proj i).H.eq]
      have hre := Complex.conj_eq_iff_re.mp hc
      have h1 : (R.proj i).mat.trace.re = 1 := R.proj_trace i
      rw [h1] at hre
      simpa using hre.symm
    calc
      ∑ x : Fin d, (R.weight i : ℂ) * ((R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂ * (R.proj i).mat x x)
          = (R.weight i : ℂ) * ((R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂) *
              ∑ x : Fin d, (R.proj i).mat x x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = (R.weight i : ℂ) * ((R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂) := by
            change _ * (R.proj i).mat.trace = _
            rw [htrC, mul_one]
  have hRHS : partialTrace3 (((6 : ℂ) / (((d : ℂ) + 1) * ((d : ℂ) + 2))) • sym3Proj (Fin d)) =
      ((1 : ℂ) / ((d : ℂ) + 1)) •
        ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapOp (Fin d)) := by
    have hsm : ∀ (c : ℂ) (M : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ),
        partialTrace3 (c • M) = c • partialTrace3 M := by
      intro c M; ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp [partialTrace3, Matrix.smul_apply, Finset.mul_sum]
    rw [hsm, partialTrace3_sym3Proj (Fin d), smul_smul, Fintype.card_fin]
    congr 1
    have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
    field_simp [hd1, hd2]
  rw [hLHS, hRHS] at hpt
  exact hpt

/-- Helper: trace of `(ρ ⊗ O ⊗ O) * sym3Proj` =
`(1/6) (Tr(ρ) Tr(O)² + 2 Tr(ρ O) Tr(O) + Tr(ρ) Tr(O²) + 2 Tr(ρ O²))`. -/
private theorem trace_kron3_sym3Proj {d : ℕ} (ρ O : Operator d) :
    (kron3 ρ O O * sym3Proj (Fin d)).trace =
      (1 / 6 : ℂ) *
        (ρ.trace * O.trace ^ 2 + 2 * (ρ * O).trace * O.trace +
          ρ.trace * (O * O).trace + 2 * (ρ * O * O).trace) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron3, sym3Proj, Matrix.of_apply]
  have hrow (r : Fin d × Fin d × Fin d) :
      (∑ c : Fin d × Fin d × Fin d,
        ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 *
          ((1 / 6 : ℂ) *
            ((if (c.1, c.2.1, c.2.2) = r then (1 : ℂ) else 0) +
             (if (c.2.1, c.1, c.2.2) = r then (1 : ℂ) else 0) +
             (if (c.2.2, c.2.1, c.1) = r then (1 : ℂ) else 0) +
             (if (c.1, c.2.2, c.2.1) = r then (1 : ℂ) else 0) +
             (if (c.2.1, c.2.2, c.1) = r then (1 : ℂ) else 0) +
             (if (c.2.2, c.1, c.2.1) = r then (1 : ℂ) else 0)))) =
      (1 / 6 : ℂ) *
        (ρ r.1 r.1 * O r.2.1 r.2.1 * O r.2.2 r.2.2 +
         ρ r.1 r.2.1 * O r.2.1 r.1 * O r.2.2 r.2.2 +
         ρ r.1 r.2.2 * O r.2.1 r.2.1 * O r.2.2 r.1 +
         ρ r.1 r.1 * O r.2.1 r.2.2 * O r.2.2 r.2.1 +
         ρ r.1 r.2.2 * O r.2.1 r.1 * O r.2.2 r.2.1 +
         ρ r.1 r.2.1 * O r.2.1 r.2.2 * O r.2.2 r.1) := by
    have hsplit : ∀ (c : Fin d × Fin d × Fin d),
        ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 *
          ((1 / 6 : ℂ) *
            ((if (c.1, c.2.1, c.2.2) = r then (1 : ℂ) else 0) +
             (if (c.2.1, c.1, c.2.2) = r then (1 : ℂ) else 0) +
             (if (c.2.2, c.2.1, c.1) = r then (1 : ℂ) else 0) +
             (if (c.1, c.2.2, c.2.1) = r then (1 : ℂ) else 0) +
             (if (c.2.1, c.2.2, c.1) = r then (1 : ℂ) else 0) +
             (if (c.2.2, c.1, c.2.1) = r then (1 : ℂ) else 0))) =
        (1 / 6 : ℂ) *
          ((if c = (r.1, r.2.1, r.2.2) then ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 else 0) +
           (if c = (r.2.1, r.1, r.2.2) then ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 else 0) +
           (if c = (r.2.2, r.2.1, r.1) then ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 else 0) +
           (if c = (r.1, r.2.2, r.2.1) then ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 else 0) +
           (if c = (r.2.2, r.1, r.2.1) then ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 else 0) +
           (if c = (r.2.1, r.2.2, r.1) then ρ r.1 c.1 * O r.2.1 c.2.1 * O r.2.2 c.2.2 else 0)) := by
      intro ⟨c1, c2, c3⟩
      rcases r with ⟨a, b, e⟩
      have e1 : ((c1, c2, c3) = (a, b, e)) ↔ ((c1, c2, c3) = (a, b, e)) := Iff.rfl
      have e2 : ((c2, c1, c3) = (a, b, e)) ↔ ((c1, c2, c3) = (b, a, e)) := by
        simp [Prod.mk.injEq]; tauto
      have e3 : ((c3, c2, c1) = (a, b, e)) ↔ ((c1, c2, c3) = (e, b, a)) := by
        simp [Prod.mk.injEq]; tauto
      have e4 : ((c1, c3, c2) = (a, b, e)) ↔ ((c1, c2, c3) = (a, e, b)) := by
        simp [Prod.mk.injEq]; tauto
      have e5 : ((c2, c3, c1) = (a, b, e)) ↔ ((c1, c2, c3) = (e, a, b)) := by
        simp [Prod.mk.injEq]; tauto
      have e6 : ((c3, c1, c2) = (a, b, e)) ↔ ((c1, c2, c3) = (b, e, a)) := by
        simp [Prod.mk.injEq]; tauto
      simp only [e2, e3, e4, e5, e6]
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  simp only [Fintype.sum_prod_type]
  have t1 : (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a a * O b b * O e e) =
      (∑ a : Fin d, ρ a a) * (∑ b : Fin d, O b b) ^ 2 := by
    calc
      (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a a * O b b * O e e)
          = ∑ a : Fin d, ∑ b : Fin d, (ρ a a * O b b) * ∑ e : Fin d, O e e := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              (Finset.mul_sum _ _ _).symm
      _ = ∑ a : Fin d, (∑ b : Fin d, ρ a a * O b b) * ∑ e : Fin d, O e e := by
            refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ a : Fin d, (ρ a a * ∑ b : Fin d, O b b) * ∑ e : Fin d, O e e := by
            refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      _ = (∑ a : Fin d, ρ a a) * (∑ b : Fin d, O b b) ^ 2 := by
            simp_rw [mul_assoc, ← Finset.sum_mul, pow_two]
  have t2 : (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a b * O b a * O e e) =
      (∑ a : Fin d, ∑ b : Fin d, ρ a b * O b a) * (∑ e : Fin d, O e e) := by
    calc
      (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a b * O b a * O e e)
          = ∑ a : Fin d, ∑ b : Fin d, (ρ a b * O b a) * ∑ e : Fin d, O e e := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              (Finset.mul_sum _ _ _).symm
      _ = (∑ a : Fin d, ∑ b : Fin d, ρ a b * O b a) * ∑ e : Fin d, O e e := by
            simp_rw [← Finset.sum_mul]
  have t3 : (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a e * O b b * O e a) =
      (∑ a : Fin d, ∑ e : Fin d, ρ a e * O e a) * (∑ b : Fin d, O b b) := by
    calc
      (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a e * O b b * O e a)
          = ∑ a : Fin d, ∑ e : Fin d, ∑ b : Fin d, (ρ a e * O e a) * O b b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin d, ∑ e : Fin d, (ρ a e * O e a) * ∑ b : Fin d, O b b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
              (Finset.mul_sum _ _ _).symm
      _ = (∑ a : Fin d, ∑ e : Fin d, ρ a e * O e a) * ∑ b : Fin d, O b b := by
            simp_rw [← Finset.sum_mul]
  have t4 : (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a a * O b e * O e b) =
      (∑ a : Fin d, ρ a a) * (∑ b : Fin d, ∑ e : Fin d, O b e * O e b) := by
    calc
      (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a a * O b e * O e b)
          = ∑ a : Fin d, ρ a a * ∑ b : Fin d, ∑ e : Fin d, O b e * O e b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
      _ = (∑ a : Fin d, ρ a a) * ∑ b : Fin d, ∑ e : Fin d, O b e * O e b :=
            (Finset.sum_mul _ _ _).symm
  have t5 : (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a e * O b a * O e b) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (ρ a e * O e b) * O b a := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun e _ => by ring
  have t5' : (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (ρ a e * O e b) * O b a) =
      (∑ a : Fin d, ∑ b : Fin d, (∑ e : Fin d, ρ a e * O e b) * O b a) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (Finset.sum_mul _ _ _).symm
  have t6 : (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, ρ a b * O b e * O e a) =
      ∑ a : Fin d, ∑ e : Fin d, (∑ b : Fin d, ρ a b * O b e) * O e a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
  rw [t1, t2, t3, t4, t5, t5', t6]
  ring

/-- Section V Eqs. (32)–(36): Exact non-averaged state- and observable-dependent variance for ANY
rank-1 POVM forming a weighted complex projective 3-design (`1 ≤ d`):
`Var[ô | ρ] = -(Tr(O)² + 2 Tr(O) Tr(ρ O)) / (d + 2) + ((d + 1) / (d + 2)) (Tr(O²) + 2 Tr(O² ρ)) - Tr(O ρ)²`. -/
theorem weighted3Design_exact_variance {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    (ρ O : HermitianMat (Fin d) ℂ) (hρ_tr : ρ.trace = 1) :
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    obsVariance E D_can ρ O =
      -(O.trace ^ 2 + 2 * O.trace * ⟪O, ρ⟫_ℝ) / ((d : ℝ) + 2) +
        (((d : ℝ) + 1) / ((d : ℝ) + 2)) *
          (‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ.mat).trace).re) -
        ⟪O, ρ⟫_ℝ ^ 2 := by
  dsimp only
  have h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
  let hic := (tightRankOne_canonical_closed_form hd R htight).1
  have hclosed := (tightRankOne_canonical_closed_form hd R htight).2 hic
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i =>
    div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
  let D_can := weightedDual p_can (effectVector E) hp hic
  unfold obsVariance
  congr 1
  change (∑ i : J, ⟪effectVector E i, ρ⟫_ℝ * ⟪O, D_can i⟫_ℝ ^ 2) = _
  -- Expand ∑_i ⟪μ_i, ρ⟫ ⟪O, μ̃_i⟫² using μ_i = w_i P_i and μ̃_i = (d + 1) P_i - I
  have hterm (i : J) :
      ⟪effectVector E i, ρ⟫_ℝ * ⟪O, D_can i⟫_ℝ ^ 2 =
        ((d : ℝ) + 1) ^ 2 * (R.weight i * ⟪R.proj i, ρ⟫_ℝ * ⟪O, R.proj i⟫_ℝ ^ 2) -
        2 * ((d : ℝ) + 1) * O.trace * (R.weight i * ⟪R.proj i, ρ⟫_ℝ * ⟪O, R.proj i⟫_ℝ) +
        O.trace ^ 2 * (R.weight i * ⟪R.proj i, ρ⟫_ℝ) := by
    have hD : D_can i = ((d : ℝ) + 1) • R.proj i - idHerm d := hclosed.2.2.2.1 i
    rw [R.effect_eq i, hD, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_comm (idHerm d) O, idHerm_inner]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Evaluate the three sums via 1-design (∑ w_i P_i = I), 2-design (h2d), and 3-design (h3)
  have htr_re (H : HermitianMat (Fin d) ℂ) : H.mat.trace = ((H.trace : ℝ) : ℂ) := by
    have hc : star H.mat.trace = H.mat.trace := by rw [← Matrix.trace_conjTranspose, H.H.eq]
    exact (Complex.conj_eq_iff_re.mp hc).symm
  have hsum1 : (∑ i : J, R.weight i * ⟪R.proj i, ρ⟫_ℝ) = 1 := by
    have hsumE : (∑ i : J, effectVector E i) = idHerm d := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      change ∑ i : J, E.effect i = 1
      exact E.effect_sum
    have h1 : (∑ i : J, R.weight i * ⟪R.proj i, ρ⟫_ℝ) = ⟪∑ i : J, effectVector E i, ρ⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [R.effect_eq i, real_inner_smul_left]
    rw [h1, hsumE, idHerm_inner, hρ_tr]
  have hsum2 : (∑ i : J, R.weight i * ⟪R.proj i, ρ⟫_ℝ * ⟪O, R.proj i⟫_ℝ) =
      (O.trace + ⟪O, ρ⟫_ℝ) / ((d : ℝ) + 1) := by
    have hC : ((∑ i : J, R.weight i * ⟪R.proj i, ρ⟫_ℝ * ⟪O, R.proj i⟫_ℝ : ℝ) : ℂ) =
        ((ρ.mat ⊗ₖ O.mat) *
          (∑ i : J, (R.weight i : ℂ) • ((R.proj i).mat ⊗ₖ (R.proj i).mat))).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
        Matrix.trace_kronecker]
      have h1 : (ρ.mat * (R.proj i).mat).trace = ((⟪R.proj i, ρ⟫_ℝ : ℝ) : ℂ) := by
        rw [Matrix.trace_mul_comm, herm_inner_complex_eq_trace]
      have h2 : (O.mat * (R.proj i).mat).trace = ((⟪O, R.proj i⟫_ℝ : ℝ) : ℂ) :=
        (herm_inner_complex_eq_trace O (R.proj i)).symm
      rw [h1, h2]
      push_cast; ring
    rw [h2d, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_one, Matrix.trace_kronecker] at hC
    have hsw : ((ρ.mat ⊗ₖ O.mat) * swapOp (Fin d)).trace = ((⟪O, ρ⟫_ℝ : ℝ) : ℂ) := by
      have h1 : ((ρ.mat ⊗ₖ O.mat) * swapOp (Fin d)).trace = swapTrace (ρ.mat ⊗ₖ O.mat) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply, swapTrace]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x.swap]
        · simp [Prod.swap_swap]
        · intro y _ hy; simp [show y.swap ≠ x by intro h; exact hy (by rw [← h, Prod.swap_swap])]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h1]
      unfold swapTrace
      rw [Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Prod.swap_prod_mk]
      have hmul : (∑ a : Fin d, ∑ b : Fin d, ρ.mat a b * O.mat b a) = (O.mat * ρ.mat).trace := by
        rw [Matrix.trace_mul_comm]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hmul, herm_inner_complex_eq_trace]
    rw [hsw, htr_re ρ, hρ_tr, htr_re O] at hC
    have hre := congr_arg Complex.re hC
    have hrhs : (((1 : ℂ) / ((d : ℂ) + 1)) * (((1 : ℝ) : ℂ) * ((O.trace : ℝ) : ℂ) +
        ((⟪O, ρ⟫_ℝ : ℝ) : ℂ))) =
        ((((O.trace + ⟪O, ρ⟫_ℝ) / ((d : ℝ) + 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrhs, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  have hsum3 : (∑ i : J, R.weight i * ⟪R.proj i, ρ⟫_ℝ * ⟪O, R.proj i⟫_ℝ ^ 2) =
      (O.trace ^ 2 + 2 * O.trace * ⟪O, ρ⟫_ℝ + ‖O‖ ^ 2 +
        2 * ((O.mat * O.mat * ρ.mat).trace).re) / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
    have hC : ((∑ i : J, R.weight i * ⟪R.proj i, ρ⟫_ℝ * ⟪O, R.proj i⟫_ℝ ^ 2 : ℝ) : ℂ) =
        (kron3 ρ.mat O.mat O.mat *
          (∑ i : J, (R.weight i : ℂ) • kron3 (R.proj i).mat (R.proj i).mat (R.proj i).mat)).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hmul3 : (kron3 ρ.mat O.mat O.mat * kron3 (R.proj i).mat (R.proj i).mat (R.proj i).mat).trace =
          (ρ.mat * (R.proj i).mat).trace * (O.mat * (R.proj i).mat).trace *
            (O.mat * (R.proj i).mat).trace := by
        have hprod : kron3 ρ.mat O.mat O.mat * kron3 (R.proj i).mat (R.proj i).mat (R.proj i).mat =
            kron3 (ρ.mat * (R.proj i).mat) (O.mat * (R.proj i).mat) (O.mat * (R.proj i).mat) := by
          ext ⟨a, b, e⟩ ⟨a', b', e'⟩
          simp only [Matrix.mul_apply, kron3, Matrix.of_apply, Fintype.sum_prod_type]
          calc
            (∑ x : Fin d, ∑ y : Fin d, ∑ z : Fin d,
                ρ.mat a x * O.mat b y * O.mat e z *
                  ((R.proj i).mat x a' * (R.proj i).mat y b' * (R.proj i).mat z e'))
                = ∑ x : Fin d, ∑ y : Fin d,
                    (ρ.mat a x * (R.proj i).mat x a' * (O.mat b y * (R.proj i).mat y b')) *
                      ∑ z : Fin d, O.mat e z * (R.proj i).mat z e' := by
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun z _ => by ring
            _ = ∑ x : Fin d, (ρ.mat a x * (R.proj i).mat x a') *
                  (∑ y : Fin d, O.mat b y * (R.proj i).mat y b') *
                    (∑ z : Fin d, O.mat e z * (R.proj i).mat z e') := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = (∑ x : Fin d, ρ.mat a x * (R.proj i).mat x a') *
                  (∑ y : Fin d, O.mat b y * (R.proj i).mat y b') *
                    (∑ z : Fin d, O.mat e z * (R.proj i).mat z e') := by
                  simp_rw [← Finset.sum_mul]
        rw [hprod]
        simp only [Matrix.trace, Matrix.diag, kron3, Matrix.of_apply, Fintype.sum_prod_type]
        calc
          (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
              (ρ.mat * (R.proj i).mat) a a * (O.mat * (R.proj i).mat) b b *
                (O.mat * (R.proj i).mat) e e)
              = ∑ a : Fin d, ∑ b : Fin d,
                  ((ρ.mat * (R.proj i).mat) a a * (O.mat * (R.proj i).mat) b b) *
                    ∑ e : Fin d, (O.mat * (R.proj i).mat) e e := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  (Finset.mul_sum _ _ _).symm
          _ = (∑ a : Fin d, (ρ.mat * (R.proj i).mat) a a) *
                (∑ b : Fin d, (O.mat * (R.proj i).mat) b b) *
                  (∑ e : Fin d, (O.mat * (R.proj i).mat) e e) := by
                have h2 : ∀ a : Fin d,
                    (∑ b : Fin d, ((ρ.mat * (R.proj i).mat) a a * (O.mat * (R.proj i).mat) b b) *
                      ∑ e : Fin d, (O.mat * (R.proj i).mat) e e) =
                    (ρ.mat * (R.proj i).mat) a a *
                      (∑ b : Fin d, (O.mat * (R.proj i).mat) b b) *
                        (∑ e : Fin d, (O.mat * (R.proj i).mat) e e) := fun a => by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
                simp_rw [h2, ← Finset.sum_mul]
      rw [hmul3]
      have h1 : (ρ.mat * (R.proj i).mat).trace = ((⟪R.proj i, ρ⟫_ℝ : ℝ) : ℂ) := by
        rw [Matrix.trace_mul_comm, herm_inner_complex_eq_trace]
      have h2 : (O.mat * (R.proj i).mat).trace = ((⟪O, R.proj i⟫_ℝ : ℝ) : ℂ) :=
        (herm_inner_complex_eq_trace O (R.proj i)).symm
      rw [h1, h2]; push_cast; ring
    rw [h3, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_kron3_sym3Proj] at hC
    have hO2_re : (O.mat * O.mat).trace = ((‖O‖ ^ 2 : ℝ) : ℂ) := by
      rw [← real_inner_self_eq_norm_sq, herm_inner_complex_eq_trace]
    have hρO_re : (ρ.mat * O.mat).trace = ((⟪O, ρ⟫_ℝ : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm, herm_inner_complex_eq_trace]
    have hρO2_re : (ρ.mat * O.mat * O.mat).trace = (((O.mat * O.mat * ρ.mat).trace.re : ℝ) : ℂ) := by
      have hcyc : (ρ.mat * O.mat * O.mat).trace = (O.mat * O.mat * ρ.mat).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [hcyc]
      have hconj : star (O.mat * O.mat * ρ.mat).trace = (O.mat * O.mat * ρ.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          O.H.eq, ρ.H.eq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      exact (Complex.conj_eq_iff_re.mp hconj).symm
    rw [htr_re ρ, hρ_tr, htr_re O, hρO_re, hO2_re, hρO2_re] at hC
    have hre := congr_arg Complex.re hC
    have hrhs :
        (6 : ℂ) / (((d : ℂ) + 1) * ((d : ℂ) + 2)) *
          ((1 / 6 : ℂ) *
            (((1 : ℝ) : ℂ) * ((O.trace : ℝ) : ℂ) ^ 2 +
              2 * ((⟪O, ρ⟫_ℝ : ℝ) : ℂ) * ((O.trace : ℝ) : ℂ) +
              ((1 : ℝ) : ℂ) * ((‖O‖ ^ 2 : ℝ) : ℂ) +
              2 * (((O.mat * O.mat * ρ.mat).trace.re : ℝ) : ℂ))) =
        ((((O.trace ^ 2 + 2 * O.trace * ⟪O, ρ⟫_ℝ + ‖O‖ ^ 2 +
          2 * ((O.mat * O.mat * ρ.mat).trace).re) / (((d : ℝ) + 1) * ((d : ℝ) + 2))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrhs, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  rw [hsum1, hsum2, hsum3]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

/-- Section V Eq. (37): Worst-case dimension-independent variance upper bound for ANY weighted
complex projective 3-design (`1 ≤ d`), ANY density state `ρ`, and ANY traceless Hermitian
observable `O` (`Tr(O) = 0`):
`Var[ô | ρ] ≤ Tr(O²) + 2 λ_max(O²) ≤ 3 Tr(O²)`. -/
theorem weighted3Design_worst_case_variance_bound {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (O : HermitianMat (Fin d) ℂ) (hO_tr : O.trace = 0) :
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let O2 : HermitianMat (Fin d) ℂ := ⟨O.mat * O.mat, by
      show (O.mat * O.mat)ᴴ = O.mat * O.mat
      rw [Matrix.conjTranspose_mul, O.H.eq]⟩
    (∀ lamMaxO2 : ℝ, (∀ k : Fin d, O2.H.eigenvalues k ≤ lamMaxO2) →
      obsVariance E D_can (densityHerm ρ hρ) O ≤ ‖O‖ ^ 2 + 2 * lamMaxO2) ∧
    obsVariance E D_can (densityHerm ρ hρ) O ≤ 3 * ‖O‖ ^ 2 := by
  dsimp only
  have hρ_tr : (densityHerm ρ hρ).trace = 1 := by
    change ρ.trace.re = 1; rw [hρ.2]; rfl
  let O2 : HermitianMat (Fin d) ℂ := ⟨O.mat * O.mat, by
    show (O.mat * O.mat)ᴴ = O.mat * O.mat
    rw [Matrix.conjTranspose_mul, O.H.eq]⟩
  have hO2_psd : O2.mat.PosSemidef := by
    have h1 := Matrix.posSemidef_conjTranspose_mul_self O.mat
    simpa [O2, O.H.eq] using h1
  have hO2_eig_nonneg (k : Fin d) : 0 ≤ O2.H.eigenvalues k :=
    O2.H.posSemidef_iff_eigenvalues_nonneg.mp hO2_psd k
  have hO2_inner_nonneg : 0 ≤ ((O.mat * O.mat * ρ).trace).re := by
    have hb := hermitian_density_rayleigh_bounds hd O2 hρ 0
      (∑ k : Fin d, O2.H.eigenvalues k) hO2_eig_nonneg
      (fun k => Finset.single_le_sum (fun j _ => hO2_eig_nonneg j) (Finset.mem_univ k))
    have heq : ⟪O2, densityHerm ρ hρ⟫_ℝ = ((O.mat * O.mat * ρ).trace).re := by
      rw [HermitianMat.inner_eq_re_trace]; rfl
    rw [← heq]; exact hb.1
  have hO2_trace_eq : (∑ k : Fin d, O2.H.eigenvalues k) = ‖O‖ ^ 2 := by
    let U : Operator d := (O2.H.eigenvectorUnitary : Operator d)
    let D : Operator d := Matrix.diagonal (RCLike.ofReal ∘ O2.H.eigenvalues)
    have hspec : O2.mat = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using O2.H.spectral_theorem
    have hU_mul : Uᴴ * U = 1 := by
      have := Unitary.coe_star_mul_self O2.H.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using this
    have htrC : O2.mat.trace = ∑ k : Fin d, (O2.H.eigenvalues k : ℂ) := by
      calc
        O2.mat.trace = (U * D * Uᴴ).trace := by rw [hspec]
        _ = (Uᴴ * (U * D)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Uᴴ * U) * D).trace := by rw [Matrix.mul_assoc]
        _ = D.trace := by rw [hU_mul, Matrix.one_mul]
        _ = ∑ k : Fin d, (O2.H.eigenvalues k : ℂ) := by simp [D, Matrix.trace_diagonal]
    have hre := congr_arg Complex.re htrC
    rw [Complex.re_sum] at hre
    have hnorm : ‖O‖ ^ 2 = (O.mat * O.mat).trace.re := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]; rfl
    simpa [O2, hnorm] using hre.symm
  have hratio : ((d : ℝ) + 1) / ((d : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
  let hic := (tightRankOne_canonical_closed_form hd R htight).1
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i =>
    div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
  let D_can := weightedDual p_can (effectVector E) hp hic
  have hexact := weighted3Design_exact_variance hd R h3 (densityHerm ρ hρ) O hρ_tr
  rw [hO_tr] at hexact
  have hvar_le :
      obsVariance E D_can (densityHerm ρ hρ) O ≤
        ‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ).trace).re := by
    have h1 : obsVariance E D_can (densityHerm ρ hρ) O =
        (((d : ℝ) + 1) / ((d : ℝ) + 2)) *
          (‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ).trace).re) - ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 := by
      have hex' : obsVariance E D_can (densityHerm ρ hρ) O =
          -(0 ^ 2 + 2 * 0 * ⟪O, densityHerm ρ hρ⟫_ℝ) / ((d : ℝ) + 2) +
            (((d : ℝ) + 1) / ((d : ℝ) + 2)) *
              (‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ).trace).re) -
            ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 := hexact
      rw [hex']
      ring
    rw [h1]
    have hnonneg : 0 ≤ ‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ).trace).re := by
      nlinarith [sq_nonneg ‖O‖]
    have hmul : (((d : ℝ) + 1) / ((d : ℝ) + 2)) *
        (‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ).trace).re) ≤
        ‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ).trace).re := by
      nlinarith
    nlinarith [sq_nonneg ⟪O, densityHerm ρ hρ⟫_ℝ]
  constructor
  · intro lamMaxO2 hlamMax
    have hb := hermitian_density_rayleigh_bounds hd O2 hρ 0 lamMaxO2 hO2_eig_nonneg hlamMax
    have heq : ⟪O2, densityHerm ρ hρ⟫_ℝ = ((O.mat * O.mat * ρ).trace).re := by
      rw [HermitianMat.inner_eq_re_trace]; rfl
    rw [heq] at hb
    linarith [hb.2]
  · have hb := hermitian_density_rayleigh_bounds hd O2 hρ 0 (‖O‖ ^ 2) hO2_eig_nonneg
      (fun k => by
        rw [← hO2_trace_eq]
        exact Finset.single_le_sum (fun j _ => hO2_eig_nonneg j) (Finset.mem_univ k))
    have heq : ⟪O2, densityHerm ρ hρ⟫_ℝ = ((O.mat * O.mat * ρ).trace).re := by
      rw [HermitianMat.inner_eq_re_trace]; rfl
    rw [heq] at hb
    linarith [hb.2]

end QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
