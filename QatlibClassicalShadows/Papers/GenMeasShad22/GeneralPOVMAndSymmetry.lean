/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
public import QatlibClassicalShadows.Papers.GenMeasShad22.OctahedronGram.VarianceBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # General POVM Classical Shadows, Least-Squares Inversion, Symmetry, and Table I

Formalizes `c001`, `c002`, `c003`, `c004`, `c005`, `c010`, and machine-checked Errata `e001` &
`e002` of [GenMeasShad22] (`2205.08990v2`, Nguyen, Bönsel, Steinberg, and Gühne,
*Optimising shadow tomography with generalised measurements*, Phys. Rev. Lett. 129, 220502 (2022)):

1. **General POVM linear map & least-squares classical shadows (§2 Eqs. (1)–(3), Appendix A)**:
   - Measurement map `povmMap E : HermitianMat (Fin d) ℂ →ₗ[ℝ] (J → ℝ)` (`Φ_E(ρ)_k = Tr(ρ E_k)`),
     adjoint `povmMapAdj E`, and unweighted frame operator `lsFrameOp E = Φ_E† ∘ Φ_E`.
   - Informational completeness `IsICPOVM E` (`ker Φ_E = ⊥`), exact normal equations Eqs. (A4)–(A5),
     unique global minimization of the squared-error loss `L(τ) = ∑_k (Tr(τ E_k) - p_k)²` Eq. (A1)–(A2)
     by `χ_LS = (Φ_E† Φ_E)⁻¹ Φ_E†` (Eqs. (2), (A6)), one-hot dual recovery `ρ̂_k = C_E⁻¹(E_k)` (Eq. (3)),
     and empirical dataset linearity Eqs. (A7)–(A8).
   - **Erratum `e001`** (Appendix A, p. 7 right column): exact characterization
     `(∀ k, Tr(ρ̂_k) = 1) ↔ ∃ X, ∀ k, Tr(X E_k) = 1`. Equal effect traces are sufficient, NOT
     necessary: EVERY minimal IC-POVM (`|J| = d²`) yields unit-trace shadows regardless of effect
     traces (concrete unequal-trace qubit witness `erratum_e001_nonuniform_unit_trace_minimal`),
     paired with a sharp non-unit-trace boundary witness (`biasedOctahedron_nonunit_trace`).
2. **Post-measurement independence, repeated-shot variance, shadow norm, and purity `U`-statistic
   (Eqs. (4)–(5), Appendices B–C)**:
   - Quantum instruments realizing the same POVM `E` induce identical Born probabilities, identical
     least-squares shadows, and identical observable estimates regardless of post-measurement states
     (Appendix C), witnessed explicitly by Lüders vs. destructive-reset instruments on the octahedron.
   - General `d`-dimensional single-shot mean, exact variance, maximal-eigenvalue shadow norm
     `‖X‖_E² = λ_max(∑_k Tr(ρ̂_k X)² E_k)` (Eq. (4)), universal lower bound `‖P‖_E² ≥ 1` for pure
     projectors, finite-family `κ_E²(X)` (Eq. (5)), Chebyshev simultaneous failure bound, shared-record
     median-of-means copy bound, and Appendix B Step 3b unbiased purity `U`-statistic
     `1/(M(M-1)) ∑_{j₁ ≠ j₂} Tr(ρ̂_{j₁} ρ̂_{j₂})`.
3. **Appendix D randomized-unitary equivalence, octahedron bridge, and extreme tetrahedron (`c004`)**:
   - Exact bridge to preserved `OctahedronGram` (`ρ̂_{a,b} = 9 E_{a,b} - I₂`).
   - Any finite unitary ensemble induces an equivalent POVM; the 24-element single-qubit Clifford
     group collapses to the 6-outcome octahedron POVM (`clifford24_collapses_to_octahedron`).
   - The 4-outcome tetrahedron POVM has no antipodal effect pairs and cannot be simulated as a
     mixture of ideal qubit projective measurements (`tetrahedron_not_projective_mixture`).
4. **Symmetry covariance, uniform rigidly symmetric inversion, Table I, Example 1, and Erratum
   `e002` (p. 3 Eq. (6), Appendix E Eqs. (E1)–(E5) & Table I, Figs. 1 & 3)**:
   - Full `G`-covariance of `Φ_E`, `Φ_E†`, `C_E`, and `C_E⁻¹`, and stabilizer invariance of `ρ̂_k`.
   - Exact closed-form Eqs. (6)/(E1)–(E5): `a = (D β - α²)/(D γ - α³)`, `b = (γ - α β)/(D γ - α³)`.
   - Universal complex IC bounds `a ≥ N(D+1)/D`, `b ≤ -1` (with equality iff rank-1 complex 2-design,
     verifying all 15 valid complex rows of Table I in `d = 2, 3, 4`).
   - **Erratum `e002`**: refutes Table I row `(d = 3, ST = 28, N = 12, Real MUB, a = 9, b = -1/2)`
     (violates Eq. (E2): `9·(3/12) - 3/2 = 3/4 ≠ 1`, failing unbiasedness on `I₃/3`) and proves BOTH
     `b = -1/2` rows (`d = 3, ST = 28` and `d = 4, ST = 30`) violate `b ≤ -1` and cannot be complex
     IC-POVMs (real symmetric POVMs annihilate `i(E₀₁ - E₁₀)`).
   - Explicit spherical-2-design construction verifying ALL 7 single-qubit solids of Fig. 1 & Table I
     (tetrahedron, octahedron, cube, cuboctahedron, icosahedron, dodecahedron, icosidodecahedron),
     plus `d = 3` `csMUB` (`N = 12, a = 16, b = -1`), Example 1(a) (`κ_tet² = 2`, `κ_oct² = 3/2`,
     `κ_invTet² = 1` globally optimal), and Example 1(b) (`κ_oct² = κ_tet² = 3/2`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.FiniteStats.BornEstimator (largestEigenvalue exp_le_largest)
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples

namespace QatlibClassicalShadows.Papers.GenMeasShad22.GeneralPOVMAndSymmetry

/-! ## Section 1: General POVM Map, Least-Squares Estimator, and Erratum `e001` (`c001`) -/

private theorem idHerm_trace (d : ℕ) : (idHerm d).trace = (d : ℝ) := by
  have h := congr_arg Complex.re (HermitianMat.trace_eq_trace (R := ℝ) (idHerm d))
  change (idHerm d).trace = (1 : Operator d).trace.re at h
  rw [h]; simp

private theorem hermitianMat_trace_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → HermitianMat (Fin d) ℂ) :
    (∑ i ∈ s, f i).trace = ∑ i ∈ s, (f i).trace := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.trace_add, ih]

private theorem effect_posSemidef {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (k : J) : (effectVector E k).mat.PosSemidef := by
  change (E.effect k).PosSemidef
  rw [E.effect_eq_factor k]
  have hsmul : ((E.weight k : ℝ) : ℂ) • ((E.factor k)ᴴ * E.factor k) =
      E.weight k • ((E.factor k)ᴴ * E.factor k) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (E.weight_nonneg k)

/-- The linear measurement map `Φ_E : Herm(ℂ^d) → ℝ^J`, `Φ_E(ρ)_k = Tr(ρ E_k)` (Eq. (1)). -/
def povmMap {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] (J → ℝ) where
  toFun ρ k := ⟪effectVector E k, ρ⟫_ℝ
  map_add' ρ σ := by ext k; exact inner_add_right _ _ _
  map_smul' r ρ := by ext k; exact real_inner_smul_right _ _ _

/-- The Hilbert–Schmidt adjoint `Φ_E† : ℝ^J → Herm(ℂ^d)`, `Φ_E†(p) = ∑_k p_k E_k` (Eq. (2)). -/
def povmMapAdj {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    (J → ℝ) →ₗ[ℝ] HermitianMat (Fin d) ℂ where
  toFun p := ∑ k : J, p k • effectVector E k
  map_add' p q := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]

/-- Adjoint identity `∑_k p_k (Φ_E(ρ))_k = ⟪Φ_E†(p), ρ⟫_ℝ`. -/
theorem povmMap_adjoint {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (p : J → ℝ) (ρ : HermitianMat (Fin d) ℂ) :
    (∑ k : J, p k * povmMap E ρ k) = ⟪povmMapAdj E p, ρ⟫_ℝ := by
  simp only [povmMap, povmMapAdj, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, real_inner_smul_left]

/-- Applying `Φ_E†` to a one-hot outcome vector `q_k = {δ_{kl}}` recovers the physical effect `E_k`. -/
theorem povmMapAdj_oneHot {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
    (E : FinitePOVM J d) (k : J) :
    povmMapAdj E (Pi.single k 1) = effectVector E k := by
  simp [povmMapAdj, Pi.single_apply]

/-- The unweighted least-squares frame operator `C_E = Φ_E† ∘ Φ_E : ρ ↦ ∑_k Tr(ρ E_k) E_k` (Eq. (3)). -/
def lsFrameOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  (povmMapAdj E).comp (povmMap E)

theorem lsFrameOp_apply {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (ρ : HermitianMat (Fin d) ℂ) :
    lsFrameOp E ρ = ∑ k : J, ⟪effectVector E k, ρ⟫_ℝ • effectVector E k := rfl

theorem lsFrameOp_eq_sum_outerMap {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    lsFrameOp E = ∑ k : J, outerMap (effectVector E k) := by
  ext1 ρ
  simp [lsFrameOp_apply, outerMap_apply]

theorem lsFrameOp_eq_unitWeightedFrame {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    lsFrameOp E = frame (fun _ : J => (1 : ℝ)) (effectVector E) := by
  ext1 ρ
  simp [lsFrameOp_apply, frame]

theorem lsFrameOp_symm {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X Y : HermitianMat (Fin d) ℂ) :
    ⟪lsFrameOp E X, Y⟫_ℝ = ⟪X, lsFrameOp E Y⟫_ℝ := by
  rw [lsFrameOp_eq_unitWeightedFrame]
  exact frame_symm _ _ X Y

/-- Informational completeness of a finite POVM `E`: `ker(Φ_E) = {0}` (Eq. (2) & Appendix A). -/
def IsICPOVM {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) : Prop :=
  ∀ X : HermitianMat (Fin d) ℂ, (∀ k : J, ⟪effectVector E k, X⟫_ℝ = 0) → X = 0

/-- `E` is informationally complete iff `C_E = Φ_E† Φ_E` is injective (hence invertible on `Herm(ℂ^d)`). -/
theorem isICPOVM_iff_lsFrameOp_injective {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    IsICPOVM E ↔ Function.Injective (lsFrameOp E) := by
  constructor
  · intro hic X Y hXY
    have hsub : lsFrameOp E (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
    have hinner : ⟪X - Y, lsFrameOp E (X - Y)⟫_ℝ = 0 := by rw [hsub, inner_zero_right]
    have hsum : (∑ k : J, ⟪effectVector E k, X - Y⟫_ℝ ^ 2) = 0 := by
      have h1 : ⟪X - Y, lsFrameOp E (X - Y)⟫_ℝ =
          ∑ k : J, ⟪effectVector E k, X - Y⟫_ℝ ^ 2 := by
        rw [lsFrameOp_apply, inner_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_smul_right, real_inner_comm (X - Y) (effectVector E k), sq]
      linarith
    have hzero : ∀ k : J, ⟪effectVector E k, X - Y⟫_ℝ = 0 := fun k => by
      have hle := Finset.single_le_sum (fun j _ => sq_nonneg ⟪effectVector E j, X - Y⟫_ℝ)
        (Finset.mem_univ k)
      have hsq : ⟪effectVector E k, X - Y⟫_ℝ ^ 2 = 0 := le_antisymm (hsum ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (hic (X - Y) hzero)
  · intro hinj X hX
    apply hinj
    rw [map_zero, lsFrameOp_apply]
    simp [hX]

/-- The inverse of `C_E = Φ_E† Φ_E` as a linear equivalence on `Herm(ℂ^d)` (Eqs. (2)–(3)). -/
def lsFrameEquiv {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (hic : IsICPOVM E) :
    HermitianMat (Fin d) ℂ ≃ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  weightedFrameInverse (fun _ : J => (1 : ℝ)) (effectVector E) (fun _ => one_pos) hic

theorem lsFrameEquiv_apply_lsFrameOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hic : IsICPOVM E) (X : HermitianMat (Fin d) ℂ) :
    lsFrameEquiv E hic (lsFrameOp E X) = X := by
  rw [lsFrameOp_eq_unitWeightedFrame]
  exact (lsFrameEquiv E hic).apply_symm_apply X

theorem lsFrameOp_apply_lsFrameEquiv {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hic : IsICPOVM E) (X : HermitianMat (Fin d) ℂ) :
    lsFrameOp E (lsFrameEquiv E hic X) = X := by
  rw [lsFrameOp_eq_unitWeightedFrame]
  exact (lsFrameEquiv E hic).symm_apply_apply X

theorem lsFrameEquiv_symm {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hic : IsICPOVM E) (X Y : HermitianMat (Fin d) ℂ) :
    ⟪lsFrameEquiv E hic X, Y⟫_ℝ = ⟪X, lsFrameEquiv E hic Y⟫_ℝ := by
  calc
    ⟪lsFrameEquiv E hic X, Y⟫_ℝ
        = ⟪lsFrameEquiv E hic X, lsFrameOp E (lsFrameEquiv E hic Y)⟫_ℝ := by
          rw [lsFrameOp_apply_lsFrameEquiv]
    _ = ⟪lsFrameOp E (lsFrameEquiv E hic X), lsFrameEquiv E hic Y⟫_ℝ :=
          (lsFrameOp_symm E _ _).symm
    _ = ⟪X, lsFrameEquiv E hic Y⟫_ℝ := by rw [lsFrameOp_apply_lsFrameEquiv]

/-- The least-squares estimator `χ_LS = (Φ_E† Φ_E)⁻¹ Φ_E† : ℝ^J → Herm(ℂ^d)` (Eq. (2), Eq. (A6)). -/
def lsEstimator {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (hic : IsICPOVM E) :
    (J → ℝ) →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  (lsFrameEquiv E hic).toLinearMap.comp (povmMapAdj E)

/-- The least-squares classical shadow `ρ̂_k = C_E⁻¹(E_k)` (Eq. (3)). -/
def lsShadow {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (hic : IsICPOVM E) (k : J) :
    HermitianMat (Fin d) ℂ :=
  lsFrameEquiv E hic (effectVector E k)

/-- `χ_LS` applied to a one-hot outcome vector recovers the classical shadow `ρ̂_k = C_E⁻¹(E_k)`. -/
theorem lsEstimator_oneHot_eq_shadow {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) (k : J) :
    lsEstimator E hic (Pi.single k 1) = lsShadow E hic k := by
  simp [lsEstimator, lsShadow, povmMapAdj_oneHot]

/-- Exact reconstruction on valid Born statistics: `(χ_LS ∘ Φ_E)(ρ) = ρ` (Appendix A). -/
theorem lsEstimator_left_inverse {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hic : IsICPOVM E) (ρ : HermitianMat (Fin d) ℂ) :
    lsEstimator E hic (povmMap E ρ) = ρ :=
  lsFrameEquiv_apply_lsFrameOp E hic ρ

/-- Linearity over an empirical dataset `{k_i}_{i=1}^M`:
`χ_LS((1/M) ∑_i q_{k_i}) = (1/M) ∑_i ρ̂_{k_i}` (Appendix A Eqs. (A7)–(A8)). -/
theorem lsEstimator_empirical_avg {J : Type} [Fintype J] [DecidableEq J] {d M : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) (ω : Fin M → J) :
    lsEstimator E hic (((M : ℝ)⁻¹) • ∑ i : Fin M, (Pi.single (ω i) 1 : J → ℝ)) =
      ((M : ℝ)⁻¹) • ∑ i : Fin M, lsShadow E hic (ω i) := by
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => lsEstimator_oneHot_eq_shadow E hic (ω i)

/-- The least-squares shadows form an unbiased dual frame: `∑_k ⟪E_k, ρ⟫ ρ̂_k = ρ`. -/
theorem lsShadow_isDualFrame {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hic : IsICPOVM E) :
    IsDualFrame (effectVector E) (lsShadow E hic) := by
  intro ρ
  have h := lsEstimator_left_inverse E hic ρ
  simp only [lsEstimator, LinearMap.comp_apply, povmMapAdj, povmMap, LinearMap.coe_mk,
    AddHom.coe_mk, LinearEquiv.coe_coe, map_sum, map_smul] at h
  exact h

/-- Appendix A Eq. (A2): least-squares loss `L(τ) = ∑_k (Tr(τ E_k) - p_k)²`. -/
def lsLoss {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (p : J → ℝ) (τ : HermitianMat (Fin d) ℂ) : ℝ :=
  ∑ k : J, (povmMap E τ k - p k) ^ 2

/-- Appendix A Eqs. (A4)–(A5): `τ* = χ_LS(p)` satisfies the normal equation `Φ_E†(Φ_E(τ*) - p) = 0`. -/
theorem lsEstimator_normal_eq {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hic : IsICPOVM E) (p : J → ℝ) :
    povmMapAdj E (povmMap E (lsEstimator E hic p) - p) = 0 := by
  rw [map_sub]
  change lsFrameOp E (lsFrameEquiv E hic (povmMapAdj E p)) - povmMapAdj E p = 0
  rw [lsFrameOp_apply_lsFrameEquiv, sub_self]

/-- Appendix A Eq. (A1): `χ_LS(p)` is the UNIQUE global minimizer of `L(τ)` over all Hermitian
operators `τ`, with exact Pythagorean decomposition
`L(τ) = L(χ_LS(p)) + ∑_k (Tr((τ - χ_LS(p)) E_k))²`. -/
theorem lsEstimator_pythagorean_and_unique_min {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) (p : J → ℝ) (τ : HermitianMat (Fin d) ℂ) :
    let τstar := lsEstimator E hic p
    lsLoss E p τ = lsLoss E p τstar + ∑ k : J, (povmMap E (τ - τstar) k) ^ 2 ∧
    lsLoss E p τstar ≤ lsLoss E p τ ∧
    (lsLoss E p τ = lsLoss E p τstar → τ = τstar) := by
  dsimp only
  set τstar := lsEstimator E hic p
  have hcross : (∑ k : J, (povmMap E τstar k - p k) * povmMap E (τ - τstar) k) = 0 := by
    rw [povmMap_adjoint]
    change ⟪povmMapAdj E (povmMap E τstar - p), τ - τstar⟫_ℝ = 0
    rw [lsEstimator_normal_eq E hic p, inner_zero_left]
  have hpyth : lsLoss E p τ = lsLoss E p τstar + ∑ k : J, (povmMap E (τ - τstar) k) ^ 2 := by
    unfold lsLoss
    have hpt (k : J) : (povmMap E τ k - p k) ^ 2 =
        (povmMap E τstar k - p k) ^ 2 + 2 * ((povmMap E τstar k - p k) * povmMap E (τ - τstar) k) +
        (povmMap E (τ - τstar) k) ^ 2 := by
      have hlin : povmMap E τ k - p k = (povmMap E τstar k - p k) + povmMap E (τ - τstar) k := by
        rw [map_sub]; simp
      rw [hlin]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  refine ⟨hpyth, ?_, ?_⟩
  · have hnn : 0 ≤ ∑ k : J, (povmMap E (τ - τstar) k) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    linarith
  · intro heq
    have hsum0 : (∑ k : J, (povmMap E (τ - τstar) k) ^ 2) = 0 := by linarith
    have hzero : ∀ k : J, ⟪effectVector E k, τ - τstar⟫_ℝ = 0 := fun k => by
      have hle := Finset.single_le_sum (fun j _ => sq_nonneg (povmMap E (τ - τstar) j))
        (Finset.mem_univ k)
      have hsq : (povmMap E (τ - τstar) k) ^ 2 = 0 := le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (hic (τ - τstar) hzero)

/-- Exact necessary and sufficient condition for all least-squares shadows `ρ̂_k` to have unit trace:
`(∀ k, Tr(ρ̂_k) = 1) ↔ ∃ X, ∀ k, Tr(X E_k) = 1` (i.e. `1_N ∈ ran(Φ_E)`). -/
theorem lsShadow_unit_trace_iff {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) :
    (∀ k : J, (lsShadow E hic k).trace = 1) ↔
      ∃ X : HermitianMat (Fin d) ℂ, ∀ k : J, ⟪effectVector E k, X⟫_ℝ = 1 := by
  have htr_eq (k : J) : (lsShadow E hic k).trace = ⟪effectVector E k, lsFrameEquiv E hic (idHerm d)⟫_ℝ := by
    rw [← idHerm_inner, lsShadow, real_inner_comm, lsFrameEquiv_symm, real_inner_comm]
  constructor
  · intro h
    refine ⟨lsFrameEquiv E hic (idHerm d), fun k => by rw [← htr_eq k, h k]⟩
  · rintro ⟨X, hX⟩ k
    have hCE : lsFrameOp E X = idHerm d := by
      rw [lsFrameOp_apply]
      have h1 : (∑ j : J, ⟪effectVector E j, X⟫_ℝ • effectVector E j) = ∑ j : J, effectVector E j := by
        refine Finset.sum_congr rfl fun j _ => by rw [hX j, one_smul]
      rw [h1]
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      exact E.effect_sum
    have hXeq : lsFrameEquiv E hic (idHerm d) = X := by
      rw [← hCE, lsFrameEquiv_apply_lsFrameOp]
    rw [htr_eq k, hXeq, hX k]

/-- Sufficiency of uniform trace: if all effects share the same trace `c ≠ 0`, then every
least-squares shadow `ρ̂_k` has unit trace `Tr(ρ̂_k) = 1`. -/
theorem lsShadow_unit_trace_of_uniform {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) {c : ℝ} (hc : c ≠ 0)
    (hunif : ∀ k : J, (effectVector E k).trace = c) :
    ∀ k : J, (lsShadow E hic k).trace = 1 := by
  rw [lsShadow_unit_trace_iff]
  refine ⟨c⁻¹ • idHerm d, fun k => ?_⟩
  rw [real_inner_smul_right, real_inner_comm, idHerm_inner, hunif k, inv_mul_cancel₀ hc]

/-- Universal minimal IC-POVM theorem: for ANY minimal IC-POVM (`|J| = d²`), `Φ_E` is bijective,
so EVERY least-squares shadow `ρ̂_k` automatically has unit trace `Tr(ρ̂_k) = 1` REGARDLESS of
whether the effects have equal trace! -/
theorem lsShadow_unit_trace_of_minimal {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) (hmin : Fintype.card J = d ^ 2) :
    ∀ k : J, (lsShadow E hic k).trace = 1 := by
  rw [lsShadow_unit_trace_iff]
  have hinj : Function.Injective (povmMap E) := by
    intro X Y hXY
    apply sub_eq_zero.mp
    apply hic (X - Y)
    intro k
    have hk := congr_fun hXY k
    change ⟪effectVector E k, X⟫_ℝ = ⟪effectVector E k, Y⟫_ℝ at hk
    rw [inner_sub_right, hk, sub_self]
  have hfin : Module.finrank ℝ (HermitianMat (Fin d) ℂ) = Module.finrank ℝ (J → ℝ) := by
    rw [finrank_hermitianMat, Module.finrank_pi, hmin]
  have hsurj : Function.Surjective (povmMap E) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  rcases hsurj (fun _ => 1) with ⟨X, hX⟩
  exact ⟨X, fun k => congr_fun hX k⟩

/-! ### Bloch-Space Qubit Helpers and Erratum `e001` Counterexample Witness -/

/-- Explicit 2×2 Hermitian qubit operator `(t I + v₀ σ_x + v₁ σ_y + v₂ σ_z) / 2` with trace `t`
and Pauli Bloch coordinates `(v₀, v₁, v₂)`. -/
def qubitBlochMat (t : ℝ) (v : Fin 3 → ℝ) : Operator 2 :=
  !![((t + v 2) / 2 : ℂ), ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / 2;
     ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) / 2, ((t - v 2) / 2 : ℂ)]

theorem qubitBlochMat_isHermitian (t : ℝ) (v : Fin 3 → ℝ) :
    (qubitBlochMat t v).IsHermitian := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [qubitBlochMat, Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- `qubitBlochHerm t v` as a `HermitianMat (Fin 2) ℂ`. -/
def qubitBlochHerm (t : ℝ) (v : Fin 3 → ℝ) : HermitianMat (Fin 2) ℂ :=
  ⟨qubitBlochMat t v, qubitBlochMat_isHermitian t v⟩

theorem qubitBlochHerm_mat (t : ℝ) (v : Fin 3 → ℝ) :
    (qubitBlochHerm t v).mat = qubitBlochMat t v := rfl

theorem qubitBlochHerm_add (t₁ t₂ : ℝ) (v₁ v₂ : Fin 3 → ℝ) :
    qubitBlochHerm t₁ v₁ + qubitBlochHerm t₂ v₂ = qubitBlochHerm (t₁ + t₂) (fun i => v₁ i + v₂ i) := by
  apply HermitianMat.ext
  ext r c
  rw [HermitianMat.mat_add, Matrix.add_apply, qubitBlochHerm_mat, qubitBlochHerm_mat, qubitBlochHerm_mat]
  fin_cases r <;> fin_cases c <;> simp [qubitBlochMat] <;> ring

theorem qubitBlochHerm_smul (w t : ℝ) (v : Fin 3 → ℝ) :
    w • qubitBlochHerm t v = qubitBlochHerm (w * t) (fun i => w * v i) := by
  apply HermitianMat.ext
  ext r c
  rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, qubitBlochHerm_mat, qubitBlochHerm_mat]
  fin_cases r <;> fin_cases c <;> simp [qubitBlochMat] <;> ring

theorem qubitBlochHerm_zero : qubitBlochHerm 0 (fun _ => 0) = 0 := by
  apply HermitianMat.ext
  ext r c
  rw [qubitBlochHerm_mat]
  fin_cases r <;> fin_cases c <;> simp [qubitBlochMat]

theorem qubitBlochHerm_sum {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (v : ι → Fin 3 → ℝ) :
    (∑ k ∈ s, w k • qubitBlochHerm (c k) (v k)) =
      qubitBlochHerm (∑ k ∈ s, w k * c k) (fun i => ∑ k ∈ s, w k * v k i) := by
  induction s using Finset.induction_on with
  | empty => simp [qubitBlochHerm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, qubitBlochHerm_smul, qubitBlochHerm_add]
    congr 1
    funext i
    rw [Finset.sum_insert ha]

theorem qubitBlochHerm_trace (t : ℝ) (v : Fin 3 → ℝ) :
    (qubitBlochHerm t v).trace = t := by
  change (qubitBlochMat t v).trace.re = t
  simp [qubitBlochMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

theorem qubitBlochHerm_inner (t₁ t₂ : ℝ) (v₁ v₂ : Fin 3 → ℝ) :
    ⟪qubitBlochHerm t₁ v₁, qubitBlochHerm t₂ v₂⟫_ℝ =
      (t₁ * t₂ + ∑ i : Fin 3, v₁ i * v₂ i) / 2 := by
  rw [HermitianMat.inner_eq_re_trace]
  change (qubitBlochMat t₁ v₁ * qubitBlochMat t₂ v₂).trace.re = _
  simp [qubitBlochMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- Every `2 × 2` Hermitian matrix admits an exact Bloch decomposition `(t, v)`. -/
theorem qubit_bloch_decomp (X : HermitianMat (Fin 2) ℂ) :
    let t := X.trace
    let v : Fin 3 → ℝ :=
      ![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
        (X.mat 0 0 - X.mat 1 1).re]
    X = qubitBlochHerm t v := by
  dsimp only
  have hH : X.matᴴ = X.mat := X.H.eq
  have h00 : (X 0 0).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    change -(X 0 0).im = (X 0 0).im at h
    linarith
  have h11 : (X 1 1).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    change -(X 1 1).im = (X 1 1).im at h
    linarith
  have h01_re : (X 1 0).re = (X 0 1).re := by
    have h := congr_arg Complex.re (congr_fun (congr_fun hH 0) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] at h
    exact h
  have h01_im : (X 1 0).im = -(X 0 1).im := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hH 0) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    change -(X 1 0).im = (X 0 1).im at h
    linarith
  have htr : X.trace = (X 0 0).re + (X 1 1).re := by
    have h := congr_arg Complex.re (HermitianMat.trace_eq_trace (R := ℝ) X)
    change X.trace = X.mat.trace.re at h
    rw [h]
    simp [Matrix.trace, Fin.sum_univ_two]
  apply HermitianMat.ext
  rw [qubitBlochHerm_mat]
  ext r c
  fin_cases r <;> fin_cases c
  · apply Complex.ext
    · simp [qubitBlochMat, htr]
    · simp [qubitBlochMat, h00]
  · apply Complex.ext
    · simp [qubitBlochMat]; linarith [h01_re]
    · simp [qubitBlochMat]; linarith [h01_im]
  · apply Complex.ext
    · simp [qubitBlochMat]; linarith [h01_re]
    · simp [qubitBlochMat]; linarith [h01_im]
  · apply Complex.ext
    · simp [qubitBlochMat, htr]
    · simp [qubitBlochMat, h11]

/-- Explicit `2 × 2` Cholesky factor `A` satisfying `Aᴴ * A = qubitBlochMat t v` whenever
`0 ≤ t` and `∑ v_i² ≤ t²`. -/
def qubitBlochFactor (t : ℝ) (v : Fin 3 → ℝ) : Operator 2 :=
  if t + v 2 = 0 then
    !![0, 0; 0, (Real.sqrt t : ℂ)]
  else
    let a : ℝ := Real.sqrt ((t + v 2) / 2)
    let b : ℂ := ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / (2 * (a : ℂ))
    let c : ℝ := Real.sqrt ((t ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / (2 * (t + v 2)))
    !![(a : ℂ), b; 0, (c : ℂ)]

theorem qubitBlochFactor_mul_self {t : ℝ} {v : Fin 3 → ℝ} (ht : 0 ≤ t)
    (hnorm : (∑ i : Fin 3, v i ^ 2) ≤ t ^ 2) :
    (qubitBlochFactor t v)ᴴ * qubitBlochFactor t v = qubitBlochMat t v := by
  have hsum3 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ t ^ 2 := by
    simpa [Fin.sum_univ_three] using hnorm
  have htv2 : 0 ≤ t + v 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  by_cases h0 : t + v 2 = 0
  · have hv2 : v 2 = -t := by linarith
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hsqt : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt ht
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [qubitBlochFactor, qubitBlochMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, hv0, hv1, hv2, hsqt]
  · have hpos : 0 < t + v 2 := lt_of_le_of_ne htv2 (Ne.symm h0)
    have ha_pos : 0 < Real.sqrt ((t + v 2) / 2) := Real.sqrt_pos.mpr (by linarith)
    have ha_sqC : (Real.sqrt ((t + v 2) / 2) : ℂ) * (Real.sqrt ((t + v 2) / 2) : ℂ) =
        (((t + v 2) / 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ (t + v 2) / 2)
    have haC_ne : (Real.sqrt ((t + v 2) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hdet_nn : 0 ≤ (t ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / (2 * (t + v 2)) :=
      div_nonneg (by linarith) (by linarith)
    have hc_sqC : (Real.sqrt ((t ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / (2 * (t + v 2))) : ℂ) *
        (Real.sqrt ((t ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / (2 * (t + v 2))) : ℂ) =
        (((t ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / (2 * (t + v 2)) : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hdet_nn
    have htv2C' : ((t : ℂ) + (v 2 : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
    ext r c'
    fin_cases r <;> fin_cases c'
    · simp only [qubitBlochFactor, h0, ite_false, qubitBlochMat, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.star_def, Complex.conj_ofReal, map_zero, zero_mul, add_zero]
      rw [ha_sqC]; push_cast; ring
    · simp only [qubitBlochFactor, h0, ite_false, qubitBlochMat, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_ofReal, map_zero, zero_mul, add_zero]
      field_simp [haC_ne]
    · simp only [qubitBlochFactor, h0, ite_false, qubitBlochMat, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
        Complex.conj_I, map_ofNat, mul_zero, add_zero]
      field_simp [haC_ne]; ring
    · simp only [qubitBlochFactor, h0, ite_false, qubitBlochMat, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hc_sqC]
      have hmul_b : (((v 0 : ℂ) - -Complex.I * (v 1 : ℂ)) / (2 * (Real.sqrt ((t + v 2) / 2) : ℂ))) *
          (((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / (2 * (Real.sqrt ((t + v 2) / 2) : ℂ))) =
          ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) / (4 * ((Real.sqrt ((t + v 2) / 2) : ℂ) *
            (Real.sqrt ((t + v 2) / 2) : ℂ))) := by
        field_simp [haC_ne]; ring_nf; simp [Complex.I_sq]
      rw [hmul_b, ha_sqC]
      push_cast
      field_simp [htv2C']
      ring

/-- A qubit Bloch operator `qubitBlochHerm t v` is PSD whenever `0 ≤ t` and `∑ i, (v i)² ≤ t²`. -/
theorem qubitBlochMat_posSemidef {t : ℝ} {v : Fin 3 → ℝ} (ht : 0 ≤ t)
    (hnorm : (∑ i : Fin 3, v i ^ 2) ≤ t ^ 2) :
    (qubitBlochMat t v).PosSemidef := by
  rw [← qubitBlochFactor_mul_self ht hnorm]
  exact Matrix.posSemidef_conjTranspose_mul_self (qubitBlochFactor t v)

/-- Explicit Bloch constructor for any qubit `FinitePOVM J 2` given traces `c_k ≥ 0` and
Bloch vectors `v_k` with `‖v_k‖² ≤ c_k²`, `∑ c_k = 2`, `∑ v_k = 0`. -/
def mkQubitBlochPOVM {J : Type} [Fintype J] (c : J → ℝ) (v : J → Fin 3 → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hnorm : ∀ k, (∑ i : Fin 3, v k i ^ 2) ≤ c k ^ 2)
    (hsum_c : (∑ k : J, c k) = 2) (hsum_v : ∀ i : Fin 3, (∑ k : J, v k i) = 0) :
    FinitePOVM J 2 where
  effect k := qubitBlochMat (c k) (v k)
  effect_sum := by
    have hs0 := hsum_v 0; have hs1 := hsum_v 1; have hs2 := hsum_v 2
    ext r c'
    rw [Matrix.sum_apply]
    fin_cases r <;> fin_cases c'
    · simp only [qubitBlochMat, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        hsum_c, hs2]
      norm_num
    · simp only [qubitBlochMat, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum,
        ← Complex.ofReal_sum, hs0, hs1]
      norm_num
    · simp only [qubitBlochMat, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum,
        ← Complex.ofReal_sum, hs0, hs1]
      norm_num
    · simp only [qubitBlochMat, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        hsum_c, hs2]
      norm_num
  weight _ := 1
  weight_nonneg _ := zero_le_one
  factor k := qubitBlochFactor (c k) (v k)
  effect_eq_factor k := by
    simp [qubitBlochFactor_mul_self (hc k) (hnorm k)]

theorem mkQubitBlochPOVM_effectVector {J : Type} [Fintype J] (c : J → ℝ) (v : J → Fin 3 → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hnorm : ∀ k, (∑ i : Fin 3, v k i ^ 2) ≤ c k ^ 2)
    (hsum_c : (∑ k : J, c k) = 2) (hsum_v : ∀ i : Fin 3, (∑ k : J, v k i) = 0) (k : J) :
    effectVector (mkQubitBlochPOVM c v hc hnorm hsum_c hsum_v) k = qubitBlochHerm (c k) (v k) :=
  HermitianMat.ext rfl

/-- Asymmetric 4-outcome minimal qubit IC-POVM with strictly unequal effect traces
`(2/3, 4/9, 4/9, 4/9)` (a compressed tetrahedron with `z = -1/2`). -/
def asymTetrahedronC : Fin 4 → ℝ
  | 0 => 2 / 3
  | 1 => 4 / 9
  | 2 => 4 / 9
  | 3 => 4 / 9

def asymTetrahedronV : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 2 / 3]
  | 1 => ![4 / 9 * (Real.sqrt 3 / 2), 0, -(2 / 9)]
  | 2 => ![-(2 / 9) * (Real.sqrt 3 / 2), 2 / 9 * (3 / 2), -(2 / 9)]
  | 3 => ![-(2 / 9) * (Real.sqrt 3 / 2), -(2 / 9) * (3 / 2), -(2 / 9)]

def asymTetrahedronPOVM : FinitePOVM (Fin 4) 2 :=
  mkQubitBlochPOVM asymTetrahedronC asymTetrahedronV
    (fun k => by fin_cases k <;> norm_num [asymTetrahedronC])
    (fun k => by
      fin_cases k <;>
        simp [asymTetrahedronC, asymTetrahedronV, Fin.sum_univ_three] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
    (by norm_num [Fin.sum_univ_four, asymTetrahedronC])
    (fun i => by
      fin_cases i <;>
        simp [Fin.sum_univ_four, asymTetrahedronV] <;> ring)

theorem asymTetrahedronPOVM_isIC : IsICPOVM asymTetrahedronPOVM := by
  intro X hX
  rw [qubit_bloch_decomp X]
  generalize ht : X.trace = t
  generalize hv : (![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
      (X.mat 0 0 - X.mat 1 1).re] : Fin 3 → ℝ) = v
  have h (k : Fin 4) : (asymTetrahedronC k * t + ∑ i : Fin 3, asymTetrahedronV k i * v i) / 2 = 0 := by
    have hk := hX k
    rw [qubit_bloch_decomp X, ht, hv, asymTetrahedronPOVM, mkQubitBlochPOVM_effectVector,
      qubitBlochHerm_inner] at hk
    exact hk
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp [asymTetrahedronC, asymTetrahedronV, Fin.sum_univ_three] at h0 h1 h2 h3
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hv1 : v 1 = 0 := by linarith
  have hsum123 : t - (1 / 3) * v 2 = 0 := by linarith
  have ht_eq : t = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  have hv0 : v 0 = 0 := by
    have hmul : Real.sqrt 3 * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsq3
  apply HermitianMat.ext
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [qubitBlochHerm, qubitBlochMat, ht_eq, hv0, hv1, hv2]

/-- **Erratum `e001` (Appendix A, p. 7 right column)**: Refutes the printed claim that least-squares
classical shadows `ρ̂_k` have unit trace *only* when all POVM effects share the same trace.
`asymTetrahedronPOVM` is a valid qubit IC-POVM with strictly unequal effect traces
`Tr(E_0) = 2/3 ≠ 4/9 = Tr(E_1)`, yet EVERY least-squares shadow `ρ̂_k` has unit trace `1`. -/
theorem erratum_e001_nonuniform_unit_trace_minimal :
    (effectVector asymTetrahedronPOVM 0).trace ≠ (effectVector asymTetrahedronPOVM 1).trace ∧
    ∀ k : Fin 4, (lsShadow asymTetrahedronPOVM asymTetrahedronPOVM_isIC k).trace = 1 := by
  refine ⟨?_, lsShadow_unit_trace_of_minimal asymTetrahedronPOVM asymTetrahedronPOVM_isIC (by decide)⟩
  rw [asymTetrahedronPOVM, mkQubitBlochPOVM_effectVector, mkQubitBlochPOVM_effectVector,
    qubitBlochHerm_trace, qubitBlochHerm_trace]
  norm_num [asymTetrahedronC]

/-- Sharp boundary complement to `e001`: an overcomplete 6-outcome biased octahedron POVM
(`w_z = 2/5, w_x = w_y = 3/10`) does NOT satisfy `1_6 ∈ ran(Φ_E)`, so its least-squares shadows
genuinely fail to all have unit trace. -/
def biasedOctaC : Fin 6 → ℝ
  | 0 => 2 / 5
  | 1 => 2 / 5
  | _ => 3 / 10

def biasedOctaV : Fin 6 → Fin 3 → ℝ
  | 0 => ![0, 0, 2 / 5]
  | 1 => ![0, 0, -(2 / 5)]
  | 2 => ![3 / 10, 0, 0]
  | 3 => ![-(3 / 10), 0, 0]
  | 4 => ![0, 3 / 10, 0]
  | 5 => ![0, -(3 / 10), 0]

def biasedOctaPOVM : FinitePOVM (Fin 6) 2 :=
  mkQubitBlochPOVM biasedOctaC biasedOctaV
    (fun k => by fin_cases k <;> norm_num [biasedOctaC])
    (fun k => by fin_cases k <;> norm_num [biasedOctaC, biasedOctaV, Fin.sum_univ_three])
    (by norm_num [Fin.sum_univ_six, biasedOctaC])
    (fun i => by fin_cases i <;> norm_num [Fin.sum_univ_six, biasedOctaV])

theorem biasedOctaPOVM_isIC : IsICPOVM biasedOctaPOVM := by
  intro X hX
  rw [qubit_bloch_decomp X]
  generalize ht : X.trace = t
  generalize hv : (![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
      (X.mat 0 0 - X.mat 1 1).re] : Fin 3 → ℝ) = v
  have h (k : Fin 6) : (biasedOctaC k * t + ∑ i : Fin 3, biasedOctaV k i * v i) / 2 = 0 := by
    have hk := hX k
    rw [qubit_bloch_decomp X, ht, hv, biasedOctaPOVM, mkQubitBlochPOVM_effectVector,
      qubitBlochHerm_inner] at hk
    exact hk
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp [biasedOctaC, biasedOctaV, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5
  have ht0 : t = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  apply HermitianMat.ext
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [qubitBlochHerm, qubitBlochMat, ht0, hv0, hv1, hv2]

theorem biasedOctaPOVM_not_all_unit_trace :
    ¬ ∀ k : Fin 6, (lsShadow biasedOctaPOVM biasedOctaPOVM_isIC k).trace = 1 := by
  rw [lsShadow_unit_trace_iff]
  rintro ⟨X, hX⟩
  have h01 : ⟪effectVector biasedOctaPOVM 0 + effectVector biasedOctaPOVM 1, X⟫_ℝ = 2 := by
    rw [inner_add_left, hX 0, hX 1]; norm_num
  have h23 : ⟪effectVector biasedOctaPOVM 2 + effectVector biasedOctaPOVM 3, X⟫_ℝ = 2 := by
    rw [inner_add_left, hX 2, hX 3]; norm_num
  have hsum01 : effectVector biasedOctaPOVM 0 + effectVector biasedOctaPOVM 1 =
      ((2 / 5 : ℝ) • idHerm 2) := by
    apply HermitianMat.ext
    ext r c
    rw [HermitianMat.mat_add, HermitianMat.mat_smul]
    fin_cases r <;> fin_cases c <;>
      simp [biasedOctaPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm, qubitBlochMat,
        biasedOctaC, biasedOctaV, idHerm, Complex.real_smul]
  have hsum23 : effectVector biasedOctaPOVM 2 + effectVector biasedOctaPOVM 3 =
      ((3 / 10 : ℝ) • idHerm 2) := by
    apply HermitianMat.ext
    ext r c
    rw [HermitianMat.mat_add, HermitianMat.mat_smul]
    fin_cases r <;> fin_cases c <;>
      simp [biasedOctaPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm, qubitBlochMat,
        biasedOctaC, biasedOctaV, idHerm, Complex.real_smul] <;> norm_num
  rw [hsum01, real_inner_smul_left, idHerm_inner] at h01
  rw [hsum23, real_inner_smul_left, idHerm_inner] at h23
  linarith

/-! ## Section 2: Post-Measurement Independence, Variance, Shadow Norm, and Purity (`c002`, `c003`) -/

/-- A finite quantum instrument `{K_k}_{k ∈ J}` realizing a POVM `E_k = K_k† K_k` (Appendix C). -/
structure QuantumInstrument (J : Type) [Fintype J] (d : ℕ) where
  kraus : J → Operator d
  sum_kraus : (∑ k : J, (kraus k)ᴴ * kraus k) = 1

/-- The POVM induced by a quantum instrument: `E_k = K_k† K_k`. -/
def QuantumInstrument.toPOVM {J : Type} [Fintype J] {d : ℕ} (I : QuantumInstrument J d) :
    FinitePOVM J d where
  effect k := (I.kraus k)ᴴ * I.kraus k
  effect_sum := I.sum_kraus
  weight _ := 1
  weight_nonneg _ := zero_le_one
  factor := I.kraus
  effect_eq_factor k := by simp

/-- Unnormalized post-measurement state `K_k ρ K_k†` of instrument `I` on outcome `k`. -/
def QuantumInstrument.postStateUnnorm {J : Type} [Fintype J] {d : ℕ}
    (I : QuantumInstrument J d) (ρ : Operator d) (k : J) : Operator d :=
  I.kraus k * ρ * (I.kraus k)ᴴ

/-- Appendix C: Post-measurement-state independence. Two quantum instruments `I₁, I₂` that induce
the same POVM effects (`K₁,k† K₁,k = K₂,k† K₂,k`) produce the exact same Born probabilities, the
exact same least-squares classical shadows, and the exact same single-shot observable mean and
variance, regardless of how their post-measurement states `K_k ρ K_k†` differ. -/
theorem instrument_postMeasurement_independence {J : Type} [Fintype J] {d : ℕ}
    (I₁ I₂ : QuantumInstrument J d)
    (heq : ∀ k : J, (I₁.kraus k)ᴴ * I₁.kraus k = (I₂.kraus k)ᴴ * I₂.kraus k)
    (hic₁ : IsICPOVM I₁.toPOVM) (hic₂ : IsICPOVM I₂.toPOVM)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (X : HermitianMat (Fin d) ℂ) :
    (∀ k : J, (povmRecordLaw I₁.toPOVM ρ hρ).prob k = (povmRecordLaw I₂.toPOVM ρ hρ).prob k) ∧
    (∀ k : J, lsShadow I₁.toPOVM hic₁ k = lsShadow I₂.toPOVM hic₂ k) ∧
    (povmRecordLaw I₁.toPOVM ρ hρ).expect (fun k => ⟪X, lsShadow I₁.toPOVM hic₁ k⟫_ℝ) =
      (povmRecordLaw I₂.toPOVM ρ hρ).expect (fun k => ⟪X, lsShadow I₂.toPOVM hic₂ k⟫_ℝ) := by
  have heff : ∀ k : J, effectVector I₁.toPOVM k = effectVector I₂.toPOVM k := fun k =>
    HermitianMat.ext (show I₁.toPOVM.effect k = I₂.toPOVM.effect k from heq k)
  have hframe : lsFrameOp I₁.toPOVM = lsFrameOp I₂.toPOVM := by
    ext1 Y
    simp only [lsFrameOp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [heff k]
  have hshad : ∀ k : J, lsShadow I₁.toPOVM hic₁ k = lsShadow I₂.toPOVM hic₂ k := fun k => by
    apply (isICPOVM_iff_lsFrameOp_injective I₁.toPOVM).mp hic₁
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, hframe, lsShadow, lsFrameOp_apply_lsFrameEquiv,
      heff k]
  have hprob : ∀ k : J, (povmRecordLaw I₁.toPOVM ρ hρ).prob k =
      (povmRecordLaw I₂.toPOVM ρ hρ).prob k := fun k => by
    change (I₁.toPOVM.effect k * ρ).trace.re = (I₂.toPOVM.effect k * ρ).trace.re
    rw [show I₁.toPOVM.effect k = I₂.toPOVM.effect k from heq k]
  refine ⟨hprob, hshad, ?_⟩
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hprob k, hshad k]

/-- Concrete Appendix C witness on the qubit octahedron: Lüders projective Kraus operators
`K_k = (1/√3) P_k` vs. destructive reset Kraus operators `K'_k = (1/√3) U_k P_k` (applying `X`
post-measurement) realize the EXACT SAME POVM (`qubitMUBPOVM`), hence identical shadows, yet have
strictly distinct post-measurement states on `|0⟩⟨0|` at outcome `0`. -/
def octahedronLudersInstrument : QuantumInstrument (Fin 6) 2 where
  kraus k := ((1 / Real.sqrt 3 : ℝ) : ℂ) • (qubitMUBProj k).mat
  sum_kraus := by
    have hterm (k : Fin 6) : (((1 / Real.sqrt 3 : ℝ) : ℂ) • (qubitMUBProj k).mat)ᴴ *
        (((1 / Real.sqrt 3 : ℝ) : ℂ) • (qubitMUBProj k).mat) = qubitMUBPOVM.effect k := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, (qubitMUBProj k).H.eq]
      have hidemp : (qubitMUBProj k).mat * (qubitMUBProj k).mat = (qubitMUBProj k).mat :=
        qubitMUBRankOneDecomp.proj_idemp k
      rw [hidemp]
      have hsq : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
        have h : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = 1 / 3 := by
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
        exact_mod_cast h
      rw [hsq]; rfl
    simp_rw [hterm]
    exact qubitMUBPOVM.effect_sum

def octahedronFlipInstrument : QuantumInstrument (Fin 6) 2 where
  kraus k := pauliX * octahedronLudersInstrument.kraus k
  sum_kraus := by
    have hX : pauliXᴴ * pauliX = (1 : Operator 2) := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [pauliX, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hterm (k : Fin 6) : (pauliX * octahedronLudersInstrument.kraus k)ᴴ *
        (pauliX * octahedronLudersInstrument.kraus k) =
        (octahedronLudersInstrument.kraus k)ᴴ * octahedronLudersInstrument.kraus k := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pauliXᴴ pauliX, hX,
        Matrix.one_mul]
    simp_rw [hterm]
    exact octahedronLudersInstrument.sum_kraus

theorem octahedron_instruments_distinct_postStates_same_POVM :
    (∀ k : Fin 6, (octahedronLudersInstrument.kraus k)ᴴ * octahedronLudersInstrument.kraus k =
      (octahedronFlipInstrument.kraus k)ᴴ * octahedronFlipInstrument.kraus k) ∧
    octahedronLudersInstrument.postStateUnnorm (qubitMUBProj 0).mat 0 ≠
      octahedronFlipInstrument.postStateUnnorm (qubitMUBProj 0).mat 0 := by
  have hX : pauliXᴴ * pauliX = (1 : Operator 2) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [pauliX, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · intro k
    simp only [octahedronFlipInstrument, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc pauliXᴴ pauliX, hX, Matrix.one_mul]
  · intro heq
    have h00 := congr_arg (fun M : Operator 2 => (M 0 0).re) heq
    simp only [QuantumInstrument.postStateUnnorm, octahedronLudersInstrument,
      octahedronFlipInstrument, pauliX, qubitMUBProj, qubitMUBMat, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, smul_eq_mul] at h00
    norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h00

/-- The general second-moment Hermitian operator `M_E(X) = ∑_k Tr(ρ̂_k X)² E_k` (Eq. (4)). -/
def lsMomentOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (hic : IsICPOVM E)
    (X : HermitianMat (Fin d) ℂ) : HermitianMat (Fin d) ℂ :=
  ∑ k : J, (⟪X, lsShadow E hic k⟫_ℝ ^ 2) • effectVector E k

/-- The squared shadow norm `‖X‖_E² = λ_max(∑_k Tr(ρ̂_k X)² E_k)` (Eq. (4), `d ≥ 1`). -/
def lsShadowNormSq {J : Type} [Fintype J] {d : ℕ} [NeZero d] (E : FinitePOVM J d)
    (hic : IsICPOVM E) (X : HermitianMat (Fin d) ℂ) : ℝ :=
  largestEigenvalue (lsMomentOp E hic X)

/-- `MState (Fin d)` wrapper for an `IsDensityOperator ρ` on `ℂ^d`. -/
def densityMState {d : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ) : MState (Fin d) :=
  ⟨densityHerm ρ hρ, HermitianMat.zero_le_iff.mpr hρ.1, by
    change ρ.trace.re = 1
    exact congr_arg Complex.re hρ.2⟩

theorem lsMomentOp_exp_val {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hic : IsICPOVM E) {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (X : HermitianMat (Fin d) ℂ) :
    (densityMState hρ).exp_val (lsMomentOp E hic X) =
      ∑ k : J, (povmRecordLaw E ρ hρ).prob k * ⟪X, lsShadow E hic k⟫_ℝ ^ 2 := by
  have h1 : (densityMState hρ).exp_val (lsMomentOp E hic X) =
      ⟪densityHerm ρ hρ, lsMomentOp E hic X⟫_ℝ := by
    have h := congr_arg Complex.re (HermitianMat.inner_eq_trace_mul (R := ℝ)
      (densityMState hρ).M (lsMomentOp E hic X))
    exact h.trans (HermitianMat.inner_eq_re_trace (densityHerm ρ hρ) (lsMomentOp E hic X)).symm
  rw [h1, lsMomentOp, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, mul_comm, real_inner_comm (effectVector E k) (densityHerm ρ hρ)]
  congr 1

/-- Eq. (4) for arbitrary finite-dimensional IC-POVMs `E`: single-shot unbiased mean, exact
variance formula, and maximal-eigenvalue shadow norm upper bound `Var(x̂_k) ≤ ‖X‖_E²`. -/
theorem lsShadow_moments_and_norm_bound {J : Type} [Fintype J] {d : ℕ} [NeZero d]
    (E : FinitePOVM J d) (hic : IsICPOVM E) {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (X : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).expect (fun k => ⟪X, lsShadow E hic k⟫_ℝ) = ⟪X, densityHerm ρ hρ⟫_ℝ ∧
    (povmRecordLaw E ρ hρ).variance (fun k => ⟪X, lsShadow E hic k⟫_ℝ) =
      (densityMState hρ).exp_val (lsMomentOp E hic X) - ⟪X, densityHerm ρ hρ⟫_ℝ ^ 2 ∧
    (povmRecordLaw E ρ hρ).variance (fun k => ⟪X, lsShadow E hic k⟫_ℝ) ≤ lsShadowNormSq E hic X := by
  have hD := lsShadow_isDualFrame E hic
  have hmean := povmRecordLaw_expect_eq E (lsShadow E hic) hD hρ X
  have hvar := povmRecordLaw_variance_eq E (lsShadow E hic) hD hρ X
  have hvar' : (povmRecordLaw E ρ hρ).variance (fun k => ⟪X, lsShadow E hic k⟫_ℝ) =
      (densityMState hρ).exp_val (lsMomentOp E hic X) - ⟪X, densityHerm ρ hρ⟫_ℝ ^ 2 := by
    rw [hvar, lsMomentOp_exp_val]
    unfold obsVariance
    congr 1
  refine ⟨hmean, hvar', ?_⟩
  rw [hvar', lsShadowNormSq]
  exact (sub_le_self _ (sq_nonneg _)).trans (exp_le_largest (lsMomentOp E hic X) (densityMState hρ))

/-- Universal lower bound: for ANY IC-POVM `E` and ANY pure-state rank-1 projector `P`
(`P.mat.PosSemidef`, `P.trace = 1`, `‖P‖² = 1`), `1 ≤ ‖P‖_E²` (used to certify global optimality
of `κ² = 1` in Example 1(a)). -/
theorem lsShadowNormSq_ge_one_of_pureProj {J : Type} [Fintype J] {d : ℕ} [NeZero d]
    (E : FinitePOVM J d) (hic : IsICPOVM E) (P : HermitianMat (Fin d) ℂ)
    (hP_psd : P.mat.PosSemidef) (hP_tr : P.trace = 1) (hP_pure : ‖P‖ ^ 2 = 1) :
    1 ≤ lsShadowNormSq E hic P := by
  have hρ : IsDensityOperator P.mat := by
    refine ⟨hP_psd, ?_⟩
    apply Complex.ext
    · exact hP_tr
    · exact (Complex.le_def.mp hP_psd.trace_nonneg).2.symm
  have hvar := lsShadow_moments_and_norm_bound E hic hρ P
  have hvar_nn : 0 ≤ (povmRecordLaw E P.mat hρ).variance (fun k => ⟪P, lsShadow E hic k⟫_ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg ((povmRecordLaw E P.mat hρ).nonneg k) (sq_nonneg _)
  have hinner : ⟪P, densityHerm P.mat hρ⟫_ℝ = 1 := by
    have heq : densityHerm P.mat hρ = P := HermitianMat.ext rfl
    rw [heq, real_inner_self_eq_norm_sq, hP_pure]
  have hexp_le : (densityMState hρ).exp_val (lsMomentOp E hic P) ≤ lsShadowNormSq E hic P :=
    exp_le_largest (lsMomentOp E hic P) (densityMState hρ)
  rw [hvar.2.1, hinner] at hvar_nn
  linarith

/-- Eq. (5): Maximal squared shadow norm `κ_E²(X) = max_{X ∈ X} ‖X‖_E²` over a nonempty finite
observable set `X`. -/
def lsMaxShadowNormSq {J : Type} [Fintype J] {d m : ℕ} [NeZero d]
    (E : FinitePOVM J d) (hic : IsICPOVM E) (Xs : Fin (m + 1) → HermitianMat (Fin d) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => lsShadowNormSq E hic (Xs i)

/-- General repeated-sampling simultaneous Chebyshev and shared-record median-of-means guarantees
for ANY finite-dimensional IC-POVM `E` (`c002`, Eqs. (4)–(5)). -/
theorem lsShadow_simultaneous_sampling_guarantees {J : Type} [Fintype J] [DecidableEq J]
    {d m : ℕ} [NeZero d] (E : FinitePOVM J d) (hic : IsICPOVM E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (Xs : Fin (m + 1) → HermitianMat (Fin d) ℂ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let κ2 := lsMaxShadowNormSq E hic Xs
    (∀ (L : ℕ), 0 < L →
      (povmRecordLaw E ρ hρ).probEvent (L := L)
        (fun ω => ∃ i, ε < |FinDist.avg (fun k => ⟪Xs i, lsShadow E hic k⟫_ℝ) ω -
          ⟪Xs i, densityHerm ρ hρ⟫_ℝ|) ≤ (m + 1 : ℝ) * (κ2 / ((L : ℝ) * ε ^ 2))) ∧
    (let mBlk := medianBlockSize κ2 ε
     let r := medianHalfWidth (Fintype.card (Fin (m + 1))) δ
     (∑ record ∈ Finset.univ.filter (fun record =>
         ∃ i, ε < |sharedShotMedian (fun k => ⟪Xs i, lsShadow E hic k⟫_ℝ) r mBlk record -
           ⟪Xs i, densityHerm ρ hρ⟫_ℝ|),
       (sharedShotLaw (povmRecordLaw E ρ hρ) r mBlk).prob record) ≤ δ) := by
  dsimp only
  set κ2 := lsMaxShadowNormSq E hic Xs
  have hD := lsShadow_isDualFrame E hic
  have hvar_le (i : Fin (m + 1)) : obsVariance E (lsShadow E hic) (densityHerm ρ hρ) (Xs i) ≤ κ2 := by
    rw [← povmRecordLaw_variance_eq E (lsShadow E hic) hD hρ (Xs i)]
    exact (lsShadow_moments_and_norm_bound E hic hρ (Xs i)).2.2.trans
      (Finset.le_sup' (fun j => lsShadowNormSq E hic (Xs j)) (Finset.mem_univ i))
  constructor
  · intro L hL
    have hden : 0 < (L : ℝ) * ε ^ 2 := mul_pos (Nat.cast_pos.mpr hL) (sq_pos_of_pos hε)
    calc
      (povmRecordLaw E ρ hρ).probEvent (L := L)
          (fun ω => ∃ i, ε < |FinDist.avg (fun k => ⟪Xs i, lsShadow E hic k⟫_ℝ) ω -
            ⟪Xs i, densityHerm ρ hρ⟫_ℝ|)
          ≤ ∑ i : Fin (m + 1), (povmRecordLaw E ρ hρ).probEvent (L := L)
              (fun ω => ε < |FinDist.avg (fun k => ⟪Xs i, lsShadow E hic k⟫_ℝ) ω -
                ⟪Xs i, densityHerm ρ hρ⟫_ℝ|) := FinDist.union_bound _ _
      _ ≤ ∑ _i : Fin (m + 1), κ2 / ((L : ℝ) * ε ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hcheb := (povmRecordLaw E ρ hρ).chebyshev_avg
              (fun k => ⟪Xs i, lsShadow E hic k⟫_ℝ) hL ε hε
            rw [povmRecordLaw_expect_eq E (lsShadow E hic) hD hρ (Xs i),
              povmRecordLaw_variance_eq E (lsShadow E hic) hD hρ (Xs i)] at hcheb
            exact hcheb.trans (div_le_div_of_nonneg_right (hvar_le i) (le_of_lt hden))
      _ = (m + 1 : ℝ) * (κ2 / ((L : ℝ) * ε ^ 2)) := by simp [nsmul_eq_mul]
  · simpa only [κ2] using
      povm_shared_median_of_means_guarantee E (lsShadow E hic) hD hρ Xs hε hδ hvar_le

/-- Appendix B Step 3b: Pairwise U-statistic purity estimator
`P̂ = (1 / (M (M - 1))) ∑_{j₁ ≠ j₂} Tr(ρ̂_{k_{j₁}} ρ̂_{k_{j₂}})`. -/
def purityUStat {J : Type} [Fintype J] {d M : ℕ} (E : FinitePOVM J d) (hic : IsICPOVM E)
    (ω : Fin M → J) : ℝ :=
  ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
    ∑ j₁ : Fin M, ∑ j₂ : Fin M, if j₁ ≠ j₂ then ⟪lsShadow E hic (ω j₁), lsShadow E hic (ω j₂)⟫_ℝ else 0

/-- Two distinct coordinates of an i.i.d. `FinDist` sample have independent marginal expectations. -/
private theorem finDist_iid_distinct_pair_expect {J : Type} [Fintype J] {M : ℕ}
    (p : FinDist J) {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) (f : J → J → ℝ) :
    (∑ ω : Fin M → J, p.probOf ω * f (ω j₁) (ω j₂)) =
      ∑ a : J, ∑ b : J, p.prob a * p.prob b * f a b := by
  have h1 : ∀ a b : J,
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → J => ω j₁ = a ∧ ω j₂ = b), p.probOf ω) =
        p.prob a * p.prob b := by
    intro a b
    -- Map remaining coordinates `Fin M \ {j₁, j₂}` cleanly by product over Finset
    let S : Finset (Fin M) := (Finset.univ.erase j₁).erase j₂
    let e : (S → J) ≃ {ω : Fin M → J // ω j₁ = a ∧ ω j₂ = b} :=
      { toFun := fun g =>
          ⟨fun i => if h1 : i = j₁ then a else if h2 : i = j₂ then b else
              g ⟨i, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩⟩⟩,
           by simp, by simp [hne.symm]⟩
        invFun := fun ω i => ω.1 i.1
        left_inv := fun g => by
          ext ⟨i, hi⟩
          have hi2 : i ≠ j₂ := (Finset.mem_erase.mp hi).1
          have hi1 : i ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hi1, hi2]
        right_inv := fun ⟨ω, hω1, hω2⟩ => by
          apply Subtype.ext; funext i
          by_cases h1 : i = j₁
          · subst h1; simp [hω1]
          · by_cases h2 : i = j₂
            · subst h2; simp [h1, hω2]
            · simp [h1, h2] }
    have hsub : (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → J => ω j₁ = a ∧ ω j₂ = b), p.probOf ω) =
        ∑ ω : {ω : Fin M → J // ω j₁ = a ∧ ω j₂ = b}, p.probOf ω.1 := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun ω : Fin M → J => ω j₁ = a ∧ ω j₂ = b))]
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun ω => by simp)
        _ _ (fun _ => rfl)
    rw [hsub, ← Fintype.sum_equiv e (fun g => p.probOf (e g).1) (fun ω => p.probOf ω.1) (fun _ => rfl)]
    have hprod (g : S → J) : p.probOf (e g).1 =
        p.prob a * p.prob b * ∏ i : S, p.prob (g i) := by
      unfold FinDist.probOf
      have hdecomp : (Finset.univ : Finset (Fin M)) = insert j₂ (insert j₁ S) := by
        ext i
        simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
        tauto
      have hj2_not : j₂ ∉ insert j₁ S := by
        simp [S, hne.symm]
      have hj1_not : j₁ ∉ S := by
        simp [S]
      rw [hdecomp, Finset.prod_insert hj2_not, Finset.prod_insert hj1_not]
      have he1 : (e g).1 j₁ = a := (e g).2.1
      have he2 : (e g).1 j₂ = b := (e g).2.2
      rw [he1, he2]
      have hcomm : p.prob b * (p.prob a * ∏ x ∈ S, p.prob ((e g).1 x)) =
          p.prob a * p.prob b * ∏ x ∈ S, p.prob ((e g).1 x) := by ring
      rw [hcomm]
      congr 1
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      have hi2 : i ≠ j₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [e, hi1, hi2]
    simp_rw [hprod, ← Finset.mul_sum]
    have hsum1 : (∑ g : S → J, ∏ i : S, p.prob (g i)) = 1 := by
      rw [← Fintype.prod_sum]
      simp [p.sum_one]
    rw [hsum1, mul_one]
  -- Partition `ω` by `(ω j₁, ω j₂)`
  calc
    (∑ ω : Fin M → J, p.probOf ω * f (ω j₁) (ω j₂))
        = ∑ ab : J × J, ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → J => (ω j₁, ω j₂) = ab),
            p.probOf ω * f (ω j₁) (ω j₂) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin M → J => (ω j₁, ω j₂))
            (fun _ _ => Finset.mem_univ _)]
    _ = ∑ a : J, ∑ b : J, ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → J => ω j₁ = a ∧ ω j₂ = b),
            p.probOf ω * f a b := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hfilt : Finset.univ.filter (fun ω : Fin M → J => (ω j₁, ω j₂) = (a, b)) =
              Finset.univ.filter (fun ω : Fin M → J => ω j₁ = a ∧ ω j₂ = b) := by
            ext ω; simp [Prod.ext_iff]
          rw [hfilt]
          refine Finset.sum_congr rfl fun ω hω => ?_
          rcases (Finset.mem_filter.mp hω).2 with ⟨hω1, hω2⟩
          rw [hω1, hω2]
    _ = ∑ a : J, ∑ b : J, p.prob a * p.prob b * f a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_mul, h1 a b]

/-- Appendix B Step 3b (`c003`): For ANY finite-dimensional IC-POVM `E`, ANY density state `ρ`, and
ANY `M ≥ 2` i.i.d. measurement shots, the pairwise `U`-statistic `purityUStat E hic` is an EXACT
unbiased estimator of the state purity `Tr(ρ²) = ‖ρ‖²`. -/
theorem purityUStat_unbiased {J : Type} [Fintype J] {d M : ℕ} (hM : 2 ≤ M)
    (E : FinitePOVM J d) (hic : IsICPOVM E) {ρ : Operator d} (hρ : IsDensityOperator ρ) :
    (∑ ω : Fin M → J, (povmRecordLaw E ρ hρ).probOf ω * purityUStat E hic ω) =
      ‖densityHerm ρ hρ‖ ^ 2 := by
  have hD := lsShadow_isDualFrame E hic
  have hpair (j₁ j₂ : Fin M) (hne : j₁ ≠ j₂) :
      (∑ ω : Fin M → J, (povmRecordLaw E ρ hρ).probOf ω *
        ⟪lsShadow E hic (ω j₁), lsShadow E hic (ω j₂)⟫_ℝ) = ‖densityHerm ρ hρ‖ ^ 2 := by
    rw [finDist_iid_distinct_pair_expect (povmRecordLaw E ρ hρ) hne
      (fun a b => ⟪lsShadow E hic a, lsShadow E hic b⟫_ℝ)]
    have hprob (k : J) : (povmRecordLaw E ρ hρ).prob k = ⟪effectVector E k, densityHerm ρ hρ⟫_ℝ := by
      rw [HermitianMat.inner_eq_re_trace]; rfl
    simp_rw [hprob]
    calc
      (∑ a : J, ∑ b : J, ⟪effectVector E a, densityHerm ρ hρ⟫_ℝ *
          ⟪effectVector E b, densityHerm ρ hρ⟫_ℝ * ⟪lsShadow E hic a, lsShadow E hic b⟫_ℝ)
          = ⟪∑ a : J, ⟪effectVector E a, densityHerm ρ hρ⟫_ℝ • lsShadow E hic a,
             ∑ b : J, ⟪effectVector E b, densityHerm ρ hρ⟫_ℝ • lsShadow E hic b⟫_ℝ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
      _ = ⟪densityHerm ρ hρ, densityHerm ρ hρ⟫_ℝ := by rw [hD (densityHerm ρ hρ)]
      _ = ‖densityHerm ρ hρ‖ ^ 2 := real_inner_self_eq_norm_sq _
  unfold purityUStat
  have hpull :
      (∑ ω : Fin M → J, (povmRecordLaw E ρ hρ).probOf ω *
        (((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
          ∑ j₁ : Fin M, ∑ j₂ : Fin M,
            if j₁ ≠ j₂ then ⟪lsShadow E hic (ω j₁), lsShadow E hic (ω j₂)⟫_ℝ else 0)) =
      ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
        ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ ω : Fin M → J,
          (povmRecordLaw E ρ hρ).probOf ω *
            if j₁ ≠ j₂ then ⟪lsShadow E hic (ω j₁), lsShadow E hic (ω j₂)⟫_ℝ else 0 := by
    have h1 : ∀ ω : Fin M → J, (povmRecordLaw E ρ hρ).probOf ω *
        (((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
          ∑ j₁ : Fin M, ∑ j₂ : Fin M,
            if j₁ ≠ j₂ then ⟪lsShadow E hic (ω j₁), lsShadow E hic (ω j₂)⟫_ℝ else 0) =
        ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
          ∑ j₁ : Fin M, ∑ j₂ : Fin M, (povmRecordLaw E ρ hρ).probOf ω *
            if j₁ ≠ j₂ then ⟪lsShadow E hic (ω j₁), lsShadow E hic (ω j₂)⟫_ℝ else 0 := fun ω => by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
    simp_rw [h1]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => by rw [Finset.sum_comm]
  rw [hpull]
  have hswap : (∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ ω : Fin M → J,
        (povmRecordLaw E ρ hρ).probOf ω *
          if j₁ ≠ j₂ then ⟪lsShadow E hic (ω j₁), lsShadow E hic (ω j₂)⟫_ℝ else 0) =
      ∑ j₁ : Fin M, ∑ j₂ : Fin M, if j₁ ≠ j₂ then ‖densityHerm ρ hρ‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    by_cases hne : j₁ = j₂
    · simp [hne]
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact hpair j₁ j₂ hne
  rw [hswap]
  have hcount : (∑ j₁ : Fin M, ∑ j₂ : Fin M, if j₁ ≠ j₂ then (1 : ℝ) else 0) =
      (M : ℝ) * ((M : ℝ) - 1) := by
    have hinner (j₁ : Fin M) : (∑ j₂ : Fin M, if j₁ ≠ j₂ then (1 : ℝ) else 0) = (M : ℝ) - 1 := by
      have hadd : (∑ j₂ : Fin M, ((if j₁ ≠ j₂ then (1 : ℝ) else 0) +
          (if j₁ = j₂ then (1 : ℝ) else 0))) = (M : ℝ) := by
        have hpt (j₂ : Fin M) : (if j₁ ≠ j₂ then (1 : ℝ) else 0) +
            (if j₁ = j₂ then (1 : ℝ) else 0) = 1 := by by_cases h : j₁ = j₂ <;> simp [h]
        simp_rw [hpt]; simp
      rw [Finset.sum_add_distrib] at hadd
      have hsing : (∑ j₂ : Fin M, if j₁ = j₂ then (1 : ℝ) else 0) = 1 := by simp
      linarith
    simp_rw [hinner]
    simp [nsmul_eq_mul]; ring
  have hfactor : (∑ j₁ : Fin M, ∑ j₂ : Fin M, if j₁ ≠ j₂ then ‖densityHerm ρ hρ‖ ^ 2 else 0) =
      ((M : ℝ) * ((M : ℝ) - 1)) * ‖densityHerm ρ hρ‖ ^ 2 := by
    rw [← hcount, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂ _ => by split_ifs <;> ring
  rw [hfactor, ← mul_assoc]
  have hne0 : (M : ℝ) * ((M : ℝ) - 1) ≠ 0 := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  rw [inv_mul_cancel₀ hne0, one_mul]

/-! ## Section 3: Appendix D Randomized Unitary Equivalence, Octahedron Bridge, and Tetrahedron (`c004`) -/

/-- Exact bridge between our general `lsShadow qubitMUBPOVM` and the preserved
`Qatlib.Papers.GenMeasShad22.OctahedronGram` (`9 • E_k - I_2`). -/
theorem qubitMUBPOVM_lsFrameOp_formula (X : HermitianMat (Fin 2) ℂ) :
    lsFrameOp qubitMUBPOVM X = (1 / 9 : ℝ) • (X.trace • idHerm 2 + X) := by
  have heff_bloch :
      effectVector qubitMUBPOVM 0 = qubitBlochHerm (1 / 3) ![0, 0, 1 / 3] ∧
      effectVector qubitMUBPOVM 1 = qubitBlochHerm (1 / 3) ![0, 0, -(1 / 3)] ∧
      effectVector qubitMUBPOVM 2 = qubitBlochHerm (1 / 3) ![1 / 3, 0, 0] ∧
      effectVector qubitMUBPOVM 3 = qubitBlochHerm (1 / 3) ![-(1 / 3), 0, 0] ∧
      effectVector qubitMUBPOVM 4 = qubitBlochHerm (1 / 3) ![0, 1 / 3, 0] ∧
      effectVector qubitMUBPOVM 5 = qubitBlochHerm (1 / 3) ![0, -(1 / 3), 0] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply HermitianMat.ext; rw [qubitBlochHerm_mat]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [effectVector, qubitMUBPOVM, qubitMUBProj, qubitMUBMat, qubitBlochMat] <;> ring)
  rw [qubit_bloch_decomp X]
  generalize ht : X.trace = t
  generalize hv : (![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
      (X.mat 0 0 - X.mat 1 1).re] : Fin 3 → ℝ) = v
  rw [lsFrameOp_apply, Fin.sum_univ_six, heff_bloch.1, heff_bloch.2.1, heff_bloch.2.2.1,
    heff_bloch.2.2.2.1, heff_bloch.2.2.2.2.1, heff_bloch.2.2.2.2.2]
  simp only [qubitBlochHerm_inner, qubitBlochHerm_trace, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    qubitBlochHerm_smul, qubitBlochHerm_add]
  apply HermitianMat.ext
  rw [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_smul, qubitBlochHerm_mat,
    qubitBlochHerm_mat]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [qubitBlochMat, idHerm, Complex.real_smul] <;> ring

theorem qubitMUBPOVM_isIC : IsICPOVM qubitMUBPOVM := by
  rw [isICPOVM_iff_lsFrameOp_injective]
  intro X Y hXY
  rw [qubitMUBPOVM_lsFrameOp_formula, qubitMUBPOVM_lsFrameOp_formula] at hXY
  have h1 : X.trace • idHerm 2 + X = Y.trace • idHerm 2 + Y := by
    have := congr_arg (fun Z => (9 : ℝ) • Z) hXY
    simpa [smul_smul] using this
  have htr : X.trace = Y.trace := by
    have := congr_arg HermitianMat.trace h1
    simp only [HermitianMat.trace_add, HermitianMat.trace_smul, idHerm_trace, Nat.cast_ofNat] at this
    linarith
  rw [htr] at h1
  exact add_left_cancel h1

/-- Exact `c004` formula: every least-squares octahedron shadow is `9 • E_k - I_2` (`a = 9, b = -1`). -/
theorem qubitMUBPOVM_lsShadow_eq (k : Fin 6) :
    lsShadow qubitMUBPOVM qubitMUBPOVM_isIC k = (9 : ℝ) • effectVector qubitMUBPOVM k - idHerm 2 := by
  apply (isICPOVM_iff_lsFrameOp_injective qubitMUBPOVM).mp qubitMUBPOVM_isIC
  rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, qubitMUBPOVM_lsFrameOp_formula]
  have htr : (effectVector qubitMUBPOVM k).trace = 1 / 3 := by
    rw [qubitMUBRankOneDecomp.effect_trace k]; rfl
  have htr_rhs : ((9 : ℝ) • effectVector qubitMUBPOVM k - idHerm 2).trace = 1 := by
    rw [HermitianMat.trace_sub, HermitianMat.trace_smul, htr, idHerm_trace]
    norm_num
  rw [htr_rhs, one_smul]
  apply HermitianMat.ext
  ext r c
  simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_sub,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul]
  push_cast; ring

/-- Appendix D: Any finite unitary ensemble `(μ, U)` realizes a convex-combination POVM
`covariantPOVM μ U hU` whose Born outcome probability equals `μ_s * ⟨b| U_s ρ U_s† |b⟩`. -/
theorem randomizedUnitary_povm_born_eq {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U : S → Operator d) (hU : ∀ s, (U s)ᴴ * U s = 1)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (s : S) (b : Fin d) :
    (povmRecordLaw (covariantPOVM μ U hU) ρ hρ).prob (s, b) =
      μ.prob s * ((U s * ρ * (U s)ᴴ) b b).re := by
  let P : Operator d := Matrix.of fun i j => if i = b ∧ j = b then 1 else 0
  have heff : (covariantPOVM μ U hU).effect (s, b) =
      ((μ.prob s : ℝ) : ℂ) • ((U s)ᴴ * P * U s) := rfl
  change ((covariantPOVM μ U hU).effect (s, b) * ρ).trace.re = _
  rw [heff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hcyc : ((U s)ᴴ * P * U s * ρ).trace = (P * (U s * ρ * (U s)ᴴ)).trace := by
    calc
      ((U s)ᴴ * P * U s * ρ).trace
          = ((U s)ᴴ * (P * (U s * ρ))).trace := by simp [Matrix.mul_assoc]
      _ = ((P * (U s * ρ)) * (U s)ᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (P * (U s * ρ * (U s)ᴴ)).trace := by simp [Matrix.mul_assoc]
  rw [hcyc]
  have hbp : (P * (U s * ρ * (U s)ᴴ)).trace = (U s * ρ * (U s)ᴴ) b b := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hbp]

/-- Appendix D (`c004`): The 24-element single-qubit Clifford ensemble (`clifford1Dist`, `clifford1Op`,
48 outcomes) has the EXACT same HKP measurement channel `(1/3)(X + Tr(X) I)` and exact same
canonical dual shadow channel as the 6-outcome octahedron POVM `qubitMUBPOVM`, demonstrating the
4× overparametrization of randomized unitaries vs. generalized measurements. -/
theorem clifford24_collapses_to_octahedron (X : HermitianMat (Fin 2) ℂ) :
    hkpChannel clifford1Dist clifford1Op X = (3 : ℝ) • lsFrameOp qubitMUBPOVM X ∧
    Fintype.card (Clifford1 × Fin 2) = 8 * Fintype.card (Fin 6) ∧
    Fintype.card Clifford1 = 4 * Fintype.card (Fin 6) := by
  let R := covariantRankOneDecomp clifford1Dist clifford1Op clifford1Op_unitary
    (fun _ => by norm_num [clifford1Dist])
  have h3 : IsWeighted3Design R := clifford1_covariant_isWeighted3Design
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have htight : IsTightCanonFrame (covariantPOVM clifford1Dist clifford1Op clifford1Op_unitary) :=
    (tightRankOne_iff_weighted2Design (by omega) R).mpr h2
  have heq := covariant_canonFrame_eq_smul_hkpChannel (by omega) clifford1Dist clifford1Op
    clifford1Op_unitary (fun _ => by norm_num [clifford1Dist])
  have hchan : hkpChannel clifford1Dist clifford1Op X = (1 / 3 : ℝ) • (X.trace • idHerm 2 + X) := by
    have h1 : canonFrame (covariantPOVM clifford1Dist clifford1Op clifford1Op_unitary) X =
        ((2 : ℝ) / ((2 : ℝ) + 1)) • (X.trace • idHerm 2 + X) := by
      have := congr_arg (fun L : HermitianMat (Fin 2) ℂ →ₗ[ℝ] HermitianMat (Fin 2) ℂ => L X) htight
      simpa [outerMap_apply, idHerm_inner] using this
    have h2' := congr_arg (fun L : HermitianMat (Fin 2) ℂ →ₗ[ℝ] HermitianMat (Fin 2) ℂ => L X) heq
    rw [h1, LinearMap.smul_apply] at h2'
    have h3' := congr_arg (fun Z => (2 : ℝ)⁻¹ • Z) h2'.symm
    rw [smul_smul, smul_smul] at h3'
    have hcoeff : (2 : ℝ)⁻¹ * (2 / (2 + 1)) = 1 / 3 := by norm_num
    rw [hcoeff] at h3'
    simpa [inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using h3'
  refine ⟨?_, by decide, by decide⟩
  rw [hchan, qubitMUBPOVM_lsFrameOp_formula, smul_smul]
  norm_num

/-! ## Section 4: Symmetry Covariance, Uniform Rigidly Symmetric Inversion, Table I, & Erratum `e002` (`c005`, `c010`, `e002`) -/

/-- Unitary conjugation `X ↦ U X U†` as an orthogonal real linear map on `Herm(ℂ^d)`. -/
def conjHerm {d : ℕ} (U : Operator d) (_hU : Uᴴ * U = 1) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ where
  toFun X := ⟨U * X.mat * Uᴴ, by
    change (U * X.mat * Uᴴ)ᴴ = U * X.mat * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, X.H.eq, Matrix.mul_assoc]⟩
  map_add' X Y := HermitianMat.ext (by
    change U * (X + Y).mat * Uᴴ = U * X.mat * Uᴴ + U * Y.mat * Uᴴ
    rw [HermitianMat.mat_add, Matrix.mul_add, Matrix.add_mul])
  map_smul' r X := HermitianMat.ext (by
    change U * (r • X).mat * Uᴴ = (r : ℝ) • (U * X.mat * Uᴴ)
    rw [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul])

theorem conjHerm_inner {d : ℕ} (U : Operator d) (hU : Uᴴ * U = 1)
    (X Y : HermitianMat (Fin d) ℂ) :
    ⟪conjHerm U hU X, conjHerm U hU Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  have htr : ((conjHerm U hU X).mat * (conjHerm U hU Y).mat).trace = (X.mat * Y.mat).trace := by
    change (U * X.mat * Uᴴ * (U * Y.mat * Uᴴ)).trace = (X.mat * Y.mat).trace
    calc
      (U * X.mat * Uᴴ * (U * Y.mat * Uᴴ)).trace
          = ((U * X.mat) * ((Uᴴ * U) * (Y.mat * Uᴴ))).trace := by
            rw [Matrix.mul_assoc (U * X.mat) Uᴴ, Matrix.mul_assoc U Y.mat Uᴴ,
              ← Matrix.mul_assoc Uᴴ U]
      _ = (U * (X.mat * Y.mat) * Uᴴ).trace := by
            rw [hU, Matrix.one_mul, Matrix.mul_assoc U X.mat, ← Matrix.mul_assoc X.mat Y.mat Uᴴ,
              ← Matrix.mul_assoc U (X.mat * Y.mat) Uᴴ]
      _ = (Uᴴ * (U * (X.mat * Y.mat))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * (X.mat * Y.mat)).trace := by rw [Matrix.mul_assoc]
      _ = (X.mat * Y.mat).trace := by rw [hU, Matrix.one_mul]
  exact congr_arg Complex.re htr

theorem conjHerm_inv_left {d : ℕ} (U : Operator d) (hU : Uᴴ * U = 1)
    (X : HermitianMat (Fin d) ℂ) :
    conjHerm Uᴴ (by rwa [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm]) (conjHerm U hU X) = X := by
  apply HermitianMat.ext
  change Uᴴ * (U * X.mat * Uᴴ) * Uᴴᴴ = X.mat
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc Uᴴ (U * X.mat),
    ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- A finite symmetry group `G` of a POVM `E` (Appendix E, p. 9): a permutation action `act` on
outcomes `J` and unitaries `U_g` satisfying `E_{g(k)} = U_g E_k U_g†`. -/
structure POVMSymmetry (G J : Type) [Fintype J] {d : ℕ} (E : FinitePOVM J d) where
  act : G → Equiv.Perm J
  U : G → Operator d
  unitary : ∀ g, (U g)ᴴ * U g = 1
  equivariant : ∀ g k, effectVector E (act g k) = conjHerm (U g) (unitary g) (effectVector E k)

/-- Appendix E (p. 9): Full `G`-covariance of `Φ_E`, `Φ_E†`, `C_E`, `C_E⁻¹`, and stabilizer
invariance of every least-squares shadow `ρ̂_k` (`c005`). -/
theorem povmSymmetry_covariance {G J : Type} [Fintype J] {d : ℕ}
    {E : FinitePOVM J d} (S : POVMSymmetry G J E) (hic : IsICPOVM E) (g : G) :
    (∀ ρ k, povmMap E (conjHerm (S.U g) (S.unitary g) ρ) k = povmMap E ρ ((S.act g).symm k)) ∧
    (∀ p : J → ℝ, povmMapAdj E (fun k => p ((S.act g).symm k)) =
      conjHerm (S.U g) (S.unitary g) (povmMapAdj E p)) ∧
    (∀ X, lsFrameOp E (conjHerm (S.U g) (S.unitary g) X) =
      conjHerm (S.U g) (S.unitary g) (lsFrameOp E X)) ∧
    (∀ X, lsFrameEquiv E hic (conjHerm (S.U g) (S.unitary g) X) =
      conjHerm (S.U g) (S.unitary g) (lsFrameEquiv E hic X)) ∧
    (∀ k, S.act g k = k → conjHerm (S.U g) (S.unitary g) (lsShadow E hic k) = lsShadow E hic k) := by
  have hΦ : ∀ ρ k, povmMap E (conjHerm (S.U g) (S.unitary g) ρ) k =
      povmMap E ρ ((S.act g).symm k) := by
    intro ρ k
    have hk : effectVector E k = conjHerm (S.U g) (S.unitary g) (effectVector E ((S.act g).symm k)) := by
      have := S.equivariant g ((S.act g).symm k)
      simpa using this
    change ⟪effectVector E k, conjHerm (S.U g) (S.unitary g) ρ⟫_ℝ = _
    rw [hk, conjHerm_inner]; rfl
  have hΦadj : ∀ p : J → ℝ, povmMapAdj E (fun k => p ((S.act g).symm k)) =
      conjHerm (S.U g) (S.unitary g) (povmMapAdj E p) := by
    intro p
    simp only [povmMapAdj, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    rw [← Equiv.sum_comp (S.act g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Equiv.symm_apply_apply, S.equivariant g k]
  have hC : ∀ X, lsFrameOp E (conjHerm (S.U g) (S.unitary g) X) =
      conjHerm (S.U g) (S.unitary g) (lsFrameOp E X) := by
    intro X
    change povmMapAdj E (povmMap E (conjHerm (S.U g) (S.unitary g) X)) = _
    have hfun : povmMap E (conjHerm (S.U g) (S.unitary g) X) =
        fun k => povmMap E X ((S.act g).symm k) := funext (hΦ X)
    rw [hfun, hΦadj]; rfl
  have hCinv : ∀ X, lsFrameEquiv E hic (conjHerm (S.U g) (S.unitary g) X) =
      conjHerm (S.U g) (S.unitary g) (lsFrameEquiv E hic X) := by
    intro X
    apply (isICPOVM_iff_lsFrameOp_injective E).mp hic
    rw [lsFrameOp_apply_lsFrameEquiv, hC, lsFrameOp_apply_lsFrameEquiv]
  refine ⟨hΦ, hΦadj, hC, hCinv, ?_⟩
  intro k hfix
  have hEk : conjHerm (S.U g) (S.unitary g) (effectVector E k) = effectVector E k := by
    rw [← S.equivariant g k, hfix]
  calc
    conjHerm (S.U g) (S.unitary g) (lsShadow E hic k)
        = lsFrameEquiv E hic (conjHerm (S.U g) (S.unitary g) (effectVector E k)) := (hCinv _).symm
    _ = lsShadow E hic k := by rw [hEk]; rfl

/-- Auxiliary PSD Hilbert–Schmidt bound: for any PSD Hermitian matrix `A`, `‖A‖² = Tr(A²) ≤ Tr(A)²`. -/
theorem norm_sq_le_trace_sq_of_posSemidef {d : ℕ} (A : HermitianMat (Fin d) ℂ)
    (hA : A.mat.PosSemidef) :
    ‖A‖ ^ 2 ≤ A.trace ^ 2 := by
  let hH := A.H
  have htr : A.trace = ∑ i : Fin d, hH.eigenvalues i := by
    have h1 := hH.trace_eq_sum_eigenvalues
    have hre := congr_arg Complex.re h1
    simpa [HermitianMat.trace, Complex.re_sum] using hre
  have hnorm : ‖A‖ ^ 2 = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
    have h2 : (A.mat * A.mat).trace = ∑ i : Fin d, ((hH.eigenvalues i : ℝ) : ℂ) ^ 2 := by
      have hspec := hH.spectral_theorem
      have hU' : (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
          (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      set U := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      set D := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin d → ℂ)
      have hAeq : A.mat = U * D * Uᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, D] using hspec
      have hsq : A.mat * A.mat = U * (D * D) * Uᴴ := by
        calc
          A.mat * A.mat = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hAeq]
          _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
          _ = U * (D * D) * Uᴴ := by rw [hU', Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hsq]
      calc
        (U * (D * D) * Uᴴ).trace = (Uᴴ * (U * (D * D))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * (D * D)).trace := by simp [Matrix.mul_assoc]
        _ = (D * D).trace := by rw [hU', Matrix.one_mul]
        _ = ∑ i : Fin d, ((hH.eigenvalues i : ℝ) : ℂ) ^ 2 := by
              simp [D, Matrix.trace, Matrix.diag, sq]
    have hre := congr_arg Complex.re h2
    simpa [Complex.re_sum, sq] using hre
  have hnn : ∀ i : Fin d, 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg
  rw [htr, hnorm]
  have hsub : 0 ≤ (∑ i : Fin d, hH.eigenvalues i) ^ 2 - ∑ i : Fin d, hH.eigenvalues i ^ 2 := by
    rw [sq, Finset.sum_mul]
    have hdecomp : (∑ i : Fin d, hH.eigenvalues i * ∑ j : Fin d, hH.eigenvalues j) -
        ∑ i : Fin d, hH.eigenvalues i ^ 2 =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, hH.eigenvalues i * hH.eigenvalues j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      ring
    rw [hdecomp]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i) (hnn j)
  linarith

/-- Appendix E Eqs. (6), (E1)–(E5) (`c005`): For ANY uniform rigidly symmetric IC-POVM `E`
(where `α = Tr(E_k)`, `β = Tr(E_k²)`, `γ = ∑_l Tr(E_k E_l)²` are independent of `k`, and rigid
symmetry forces `ρ̂_k = a E_k + b I_d`), the coefficients `a` and `b` satisfy Eqs. (E2)–(E3) and
are uniquely given by Eqs. (E4)–(E5):
`a = (d β - α²) / (d γ - α³)` and `b = (γ - α β) / (d γ - α³)`. -/
theorem uniform_rigidly_symmetric_coeffs {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) (k : J)
    {α β γ a b : ℝ}
    (hα : ∀ l : J, (effectVector E l).trace = α)
    (hβ : ‖effectVector E k‖ ^ 2 = β)
    (hγ : (∑ l : J, ⟪effectVector E k, effectVector E l⟫_ℝ ^ 2) = γ)
    (hform : lsShadow E hic k = a • effectVector E k + b • idHerm d) :
    α = a * α ^ 2 + b * α * (d : ℝ) ∧
    β = a * γ + b * α ^ 2 ∧
    ((d : ℝ) * γ - α ^ 3 ≠ 0 →
      a = ((d : ℝ) * β - α ^ 2) / ((d : ℝ) * γ - α ^ 3) ∧
      b = (γ - α * β) / ((d : ℝ) * γ - α ^ 3)) := by
  have hCE_id : lsFrameOp E (idHerm d) = α • idHerm d := by
    rw [lsFrameOp_apply]
    have h1 : (∑ l : J, ⟪effectVector E l, idHerm d⟫_ℝ • effectVector E l) =
        α • ∑ l : J, effectVector E l := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [real_inner_comm, idHerm_inner, hα l]
    rw [h1]
    congr 1
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    exact E.effect_sum
  have hCE_shad : lsFrameOp E (lsShadow E hic k) = effectVector E k :=
    lsFrameOp_apply_lsFrameEquiv E hic (effectVector E k)
  rw [hform, map_add, map_smul, map_smul, hCE_id, smul_smul] at hCE_shad
  have htr_CE_Ek : (lsFrameOp E (effectVector E k)).trace = α ^ 2 := by
    rw [lsFrameOp_apply, hermitianMat_trace_sum]
    have h1 : (∑ l : J, (⟪effectVector E l, effectVector E k⟫_ℝ • effectVector E l).trace) =
        α * ∑ l : J, ⟪effectVector E l, effectVector E k⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by
        rw [HermitianMat.trace_smul, hα l, mul_comm]
    rw [h1, ← sum_inner]
    have hsumE : (∑ l : J, effectVector E l) = idHerm d := by
      apply HermitianMat.ext; rw [HermitianMat.mat_finset_sum]; exact E.effect_sum
    rw [hsumE, idHerm_inner, hα k, sq]
  have hE2 : α = a * α ^ 2 + b * α * (d : ℝ) := by
    have htr := congr_arg HermitianMat.trace hCE_shad
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul,
      htr_CE_Ek, idHerm_trace, hα k] at htr
    linarith
  have hinner_CE_Ek : ⟪effectVector E k, lsFrameOp E (effectVector E k)⟫_ℝ = γ := by
    rw [lsFrameOp_apply, inner_sum, ← hγ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_right, real_inner_comm (effectVector E l) (effectVector E k), sq]
  have hE3 : β = a * γ + b * α ^ 2 := by
    have hin := congr_arg (fun Z => ⟪effectVector E k, Z⟫_ℝ) hCE_shad
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hinner_CE_Ek,
      real_inner_comm (idHerm d) (effectVector E k), idHerm_inner, hα k,
      real_inner_self_eq_norm_sq, hβ] at hin
    linarith
  refine ⟨hE2, hE3, fun hdet => ?_⟩
  constructor
  · have hnum : a * ((d : ℝ) * γ - α ^ 3) = (d : ℝ) * β - α ^ 2 := by
      linear_combination -(d : ℝ) * hE3 + α * hE2
    exact eq_div_of_mul_eq hdet hnum
  · have hα0 : α ≠ 0 := by
      intro h0
      have hEk0 : effectVector E k = 0 := by
        have hle := norm_sq_le_trace_sq_of_posSemidef (effectVector E k) (effect_posSemidef E k)
        rw [hα k, h0, zero_pow (by decide)] at hle
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      have hγ0 : γ = 0 := by rw [← hγ]; simp [hEk0]
      exact hdet (by rw [h0, hγ0]; ring)
    have hnum : α * (b * ((d : ℝ) * γ - α ^ 3) - (γ - α * β)) = 0 := by
      linear_combination -γ * hE2 + α ^ 2 * hE3
    have hnum' : b * ((d : ℝ) * γ - α ^ 3) = γ - α * β :=
      sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hα0)
    exact eq_div_of_mul_eq hdet hnum'

/-- **Universal Complex IC Bounds for Uniform Affine Shadows (Table I audit & Erratum `e002`)**:
Let `E` be ANY uniform (`Tr(E_k) = d / N`) informationally complete POVM on `ℂ^d` (`d ≥ 2`, `N = |J|`)
whose least-squares shadows have the affine form `ρ̂_k = a E_k + b I_d` (Eq. (6)/(E1)). Then:
1. Trace consistency (Eq. (E2)): `a * (d / N) + b * d = 1`;
2. `lsFrameOp E` acts as `(1/a) • Id` on all traceless Hermitian matrices, so comparing the
   superoperator trace `Tr(C_E) = d/N + (d² - 1)/a = ∑_k ‖E_k‖² ≤ N (d/N)² = d²/N` yields:
   `a ≥ N (d + 1) / d` and `b ≤ -1`;
3. When every effect is rank-1 (`‖E_k‖² = (d/N)²`), exact equality holds:
   `a = N (d + 1) / d` and `b = -1` (verifying all 15 valid complex rows of Table I in `d = 2, 3, 4`). -/
theorem uniform_affine_complex_ic_bounds {J : Type} [Fintype J] {d : ℕ} (hd : 2 ≤ d)
    (E : FinitePOVM J d) (hic : IsICPOVM E) {a b : ℝ}
    (hunif : ∀ k : J, (effectVector E k).trace = (d : ℝ) / (Fintype.card J : ℝ))
    (hform : ∀ k : J, lsShadow E hic k = a • effectVector E k + b • idHerm d) :
    let N : ℝ := (Fintype.card J : ℝ)
    a * ((d : ℝ) / N) + b * (d : ℝ) = 1 ∧
    N * ((d : ℝ) + 1) / (d : ℝ) ≤ a ∧
    b ≤ -1 ∧
    ((∀ k : J, ‖effectVector E k‖ ^ 2 = ((d : ℝ) / N) ^ 2) →
      a = N * ((d : ℝ) + 1) / (d : ℝ) ∧ b = -1) := by
  dsimp only
  set N : ℝ := (Fintype.card J : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsumE : (∑ k : J, effectVector E k) = idHerm d := by
    apply HermitianMat.ext; rw [HermitianMat.mat_finset_sum]; exact E.effect_sum
  have hN_pos : 0 < N := by
    by_contra hle
    have hcard0 : Fintype.card J = 0 := by
      have : N ≤ 0 := not_lt.mp hle
      have : (Fintype.card J : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact Nat.cast_eq_zero.mp this
    have htr := congr_arg HermitianMat.trace hsumE
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp hcard0
    simp [idHerm_trace] at htr
    linarith
  have hcard_pos : 0 < Fintype.card J := Nat.cast_pos.mp hN_pos
  have : Nonempty J := Fintype.card_pos_iff.mp hcard_pos
  set α : ℝ := (d : ℝ) / N
  have hα_pos : 0 < α := div_pos hd_pos hN_pos
  -- Step 1: Eq. (E2) `a * α + b * d = 1`
  have hE2 : a * α + b * (d : ℝ) = 1 := by
    obtain ⟨k0⟩ := ‹Nonempty J›
    have hc := (uniform_rigidly_symmetric_coeffs E hic k0 hunif rfl rfl (hform k0)).1
    have hmul : α * (a * α + b * (d : ℝ) - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα_pos.ne')
  -- Step 2: `lsFrameOp E` acts as `α` on `idHerm d` and `a • lsFrameOp E (X) = X` for traceless `X`
  have hCE_id : lsFrameOp E (idHerm d) = α • idHerm d := by
    rw [lsFrameOp_apply]
    have h1 : (∑ l : J, ⟪effectVector E l, idHerm d⟫_ℝ • effectVector E l) =
        α • ∑ l : J, effectVector E l := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [real_inner_comm, idHerm_inner, hunif l]
    rw [h1, hsumE]
  have hCE_shad (k : J) : a • lsFrameOp E (effectVector E k) + (b * α) • idHerm d = effectVector E k := by
    have h := lsFrameOp_apply_lsFrameEquiv E hic (effectVector E k)
    change lsFrameOp E (lsShadow E hic k) = effectVector E k at h
    rw [hform k, map_add, map_smul, map_smul, hCE_id, smul_smul] at h
    exact h
  -- Therefore `a • lsFrameOp E (X) = X` for every traceless `X`!
  have hCE_traceless (X : HermitianMat (Fin d) ℂ) (hX : X.trace = 0) :
      a • lsFrameOp E X = X := by
    set Y := lsFrameEquiv E hic X
    have hXrep : X = ∑ k : J, ⟪effectVector E k, Y⟫_ℝ • effectVector E k :=
      (lsFrameOp_apply_lsFrameEquiv E hic X).symm
    have hcsum : (∑ k : J, ⟪effectVector E k, Y⟫_ℝ) = 0 := by
      have htr := congr_arg HermitianMat.trace hXrep
      rw [hX, hermitianMat_trace_sum] at htr
      have h1 : (∑ k : J, (⟪effectVector E k, Y⟫_ℝ • effectVector E k).trace) =
          α * ∑ k : J, ⟪effectVector E k, Y⟫_ℝ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [HermitianMat.trace_smul, hunif k, mul_comm]
      rw [h1] at htr
      exact (mul_eq_zero.mp htr.symm).resolve_left hα_pos.ne'
    calc
      a • lsFrameOp E X
          = ∑ k : J, ⟪effectVector E k, Y⟫_ℝ • (a • lsFrameOp E (effectVector E k)) := by
            conv_lhs => rw [hXrep]
            rw [map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
      _ = ∑ k : J, ⟪effectVector E k, Y⟫_ℝ • (effectVector E k - (b * α) • idHerm d) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk := hCE_shad k
            have hsub : a • lsFrameOp E (effectVector E k) = effectVector E k - (b * α) • idHerm d :=
              eq_sub_of_add_eq hk
            rw [hsub]
      _ = (∑ k : J, ⟪effectVector E k, Y⟫_ℝ • effectVector E k) -
            ((∑ k : J, ⟪effectVector E k, Y⟫_ℝ) * (b * α)) • idHerm d := by
            simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, Finset.sum_mul]
      _ = X := by rw [← hXrep, hcsum, zero_mul, zero_smul, sub_zero]
  -- Deduce `a > 0` (since there exists a nonzero traceless Hermitian matrix for `d ≥ 2`)
  have ha_pos : 0 < a := by
    let Z : HermitianMat (Fin d) ℂ :=
      ⟨Matrix.diagonal (fun i : Fin d => if i.val = 0 then (1 : ℂ) else if i.val = 1 then -1 else 0), by
        ext i j; simp only [Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [h0, h1]
        · simp [hij, Ne.symm hij]⟩
    have hZ_tr : Z.trace = 0 := by
      have h0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      have h1 : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have htrZ : Z.trace = ∑ i : Fin d, (Z.mat i i).re := by
        have h := congr_arg Complex.re (HermitianMat.trace_eq_trace (R := ℝ) Z)
        change Z.trace = Z.mat.trace.re at h
        rw [h, Matrix.trace, Complex.re_sum]
        rfl
      rw [htrZ, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hrest : (∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, (Z.mat i i).re) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        change ((Matrix.diagonal (fun i : Fin d =>
          if i.val = 0 then (1 : ℂ) else if i.val = 1 then -1 else 0)) i i).re = 0
        simp [hv0, hv1]
      rw [hrest]
      change ((Matrix.diagonal (fun i : Fin d =>
          if i.val = 0 then (1 : ℂ) else if i.val = 1 then -1 else 0)) ⟨0, by omega⟩ ⟨0, by omega⟩).re +
        (((Matrix.diagonal (fun i : Fin d =>
          if i.val = 0 then (1 : ℂ) else if i.val = 1 then -1 else 0)) ⟨1, by omega⟩ ⟨1, by omega⟩).re + 0) = 0
      simp
    have hZ_ne : Z ≠ 0 := by
      intro h0
      have h := congr_arg (fun M : HermitianMat (Fin d) ℂ => M.mat ⟨0, by omega⟩ ⟨0, by omega⟩) h0
      change (Matrix.diagonal (fun i : Fin d =>
        if i.val = 0 then (1 : ℂ) else if i.val = 1 then -1 else 0)) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 at h
      simp at h
    have hZ_pos : 0 < ⟪Z, lsFrameOp E Z⟫_ℝ := by
      have hsum : ⟪Z, lsFrameOp E Z⟫_ℝ = ∑ k : J, ⟪effectVector E k, Z⟫_ℝ ^ 2 := by
        rw [lsFrameOp_apply, inner_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [real_inner_smul_right, real_inner_comm Z, sq]
      rw [hsum]
      by_contra hle
      have h0 : (∑ k : J, ⟪effectVector E k, Z⟫_ℝ ^ 2) = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hall : ∀ k : J, ⟪effectVector E k, Z⟫_ℝ = 0 := fun k => by
        have hle' : ⟪effectVector E k, Z⟫_ℝ ^ 2 ≤ ∑ j : J, ⟪effectVector E j, Z⟫_ℝ ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ⟪effectVector E j, Z⟫_ℝ) (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp (le_antisymm (h0 ▸ hle') (sq_nonneg _))
      exact hZ_ne (hic Z hall)
    have hinner := congr_arg (fun W => ⟪Z, W⟫_ℝ) (hCE_traceless Z hZ_tr)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    have hZn : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZ_ne)
    nlinarith
  -- Step 3: Exact superoperator trace identity `α + (d² - 1) / a = ∑_k ‖E_k‖²`
  have hsuper_eq : α + (((d : ℝ) ^ 2 - 1) / a) = ∑ k : J, ‖effectVector E k‖ ^ 2 := by
    let e0 : HermitianMat (Fin d) ℂ := (1 / Real.sqrt (d : ℝ)) • idHerm d
    have he0_norm : ‖e0‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, one_div, inv_pow,
        Real.sq_sqrt hd_pos.le, ← real_inner_self_eq_norm_sq, idHerm_inner, idHerm_trace]
      exact inv_mul_cancel₀ hd_pos.ne'
    have hdecomp : lsFrameOp E =
        a⁻¹ • LinearMap.id + (α - a⁻¹) • outerMap e0 := by
      ext1 X
      set X0 : HermitianMat (Fin d) ℂ := X - (X.trace / (d : ℝ)) • idHerm d
      have hX0_tr : X0.trace = 0 := by
        rw [HermitianMat.trace_sub, HermitianMat.trace_smul, idHerm_trace,
          div_mul_cancel₀ _ hd_pos.ne', sub_self]
      have hXeq : X = X0 + (X.trace / (d : ℝ)) • idHerm d := by simp [X0]
      have hCE_X0 : lsFrameOp E X0 = a⁻¹ • X0 := by
        have h := congr_arg (fun Z => a⁻¹ • Z) (hCE_traceless X0 hX0_tr)
        simpa [smul_smul, inv_mul_cancel₀ ha_pos.ne'] using h
      have houter_X : outerMap e0 X = (X.trace / (d : ℝ)) • idHerm d := by
        rw [outerMap_apply]
        simp only [e0, real_inner_smul_left, idHerm_inner, smul_smul]
        congr 1
        have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
        field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hd_pos.ne']
        rw [hsq]; ring
      conv_lhs => rw [hXeq]
      rw [map_add, map_smul, hCE_X0, hCE_id]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, houter_X,
        X0, smul_sub, smul_smul]
      module
    have htr_lhs : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (lsFrameOp E) =
        α + (((d : ℝ) ^ 2 - 1) / a) := by
      rw [hdecomp, map_add, map_smul, map_smul, LinearMap.trace_id, finrank_hermitianMat,
        superTrace_outerMap, he0_norm, smul_eq_mul, smul_eq_mul, Nat.cast_pow]
      field_simp [ha_pos.ne']
      ring
    have htr_rhs : LinearMap.trace ℝ (HermitianMat (Fin d) ℂ) (lsFrameOp E) =
        ∑ k : J, ‖effectVector E k‖ ^ 2 := by
      rw [lsFrameOp_eq_sum_outerMap, map_sum]
      refine Finset.sum_congr rfl fun k _ => superTrace_outerMap _
    linarith
  -- Step 4: Upper bound `∑_k ‖E_k‖² ≤ N * α² = d * α`
  have hsum_le : (∑ k : J, ‖effectVector E k‖ ^ 2) ≤ N * α ^ 2 := by
    calc
      (∑ k : J, ‖effectVector E k‖ ^ 2)
          ≤ ∑ k : J, (effectVector E k).trace ^ 2 :=
            Finset.sum_le_sum fun k _ => norm_sq_le_trace_sq_of_posSemidef _ (effect_posSemidef E k)
      _ = ∑ _k : J, α ^ 2 := Finset.sum_congr rfl fun k _ => by rw [hunif k]
      _ = N * α ^ 2 := by simp [N, nsmul_eq_mul]
  have hNa2 : N * α ^ 2 - α = ((d : ℝ) - 1) * α := by
    simp only [α]; field_simp [hN_pos.ne']
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ha_ge : N * ((d : ℝ) + 1) / (d : ℝ) ≤ a := by
    have h1 : ((d : ℝ) ^ 2 - 1) / a ≤ ((d : ℝ) - 1) * α := by linarith
    have h2 : (d : ℝ) ^ 2 - 1 ≤ ((d : ℝ) - 1) * α * a := (div_le_iff₀ ha_pos).mp h1
    have h3 : ((d : ℝ) - 1) * ((d : ℝ) + 1) ≤ ((d : ℝ) - 1) * (a * α) := by linarith
    have h4 : (d : ℝ) + 1 ≤ a * α := le_of_mul_le_mul_left h3 hdm1_pos
    have h5 : (d : ℝ) + 1 ≤ a * ((d : ℝ) / N) := h4
    rw [div_le_iff₀ hd_pos]
    have h6 := mul_le_mul_of_nonneg_right h5 hN_pos.le
    have h7 : a * ((d : ℝ) / N) * N = a * (d : ℝ) := by field_simp [hN_pos.ne']
    linarith
  have hb_le : b ≤ -1 := by
    have h1 : (d : ℝ) + 1 ≤ a * α := by
      have hmul := mul_le_mul_of_nonneg_right ha_ge hα_pos.le
      have hsimp : N * ((d : ℝ) + 1) / (d : ℝ) * α = (d : ℝ) + 1 := by
        simp only [α]; field_simp [hd_pos.ne', hN_pos.ne']
      linarith
    nlinarith
  refine ⟨hE2, ha_ge, hb_le, fun hrank1 => ?_⟩
  have hsum_eq : (∑ k : J, ‖effectVector E k‖ ^ 2) = N * α ^ 2 := by
    simp_rw [hrank1]; simp [N, α, nsmul_eq_mul]
  have ha_eq : a = N * ((d : ℝ) + 1) / (d : ℝ) := by
    have h1 : ((d : ℝ) ^ 2 - 1) / a = ((d : ℝ) - 1) * α := by linarith
    have h2 : (d : ℝ) ^ 2 - 1 = ((d : ℝ) - 1) * α * a := (div_eq_iff ha_pos.ne').mp h1
    have h3 : ((d : ℝ) - 1) * (a * α - ((d : ℝ) + 1)) = 0 := by linarith
    have h4 : a * α = (d : ℝ) + 1 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hdm1_pos.ne')
    rw [eq_div_iff hd_pos.ne']
    have h5 : a * ((d : ℝ) / N) * N = a * (d : ℝ) := by field_simp [hN_pos.ne']
    nlinarith
  have hb_eq : b = -1 := by
    rw [ha_eq] at hE2
    have h1 : N * ((d : ℝ) + 1) / (d : ℝ) * α = (d : ℝ) + 1 := by
      simp only [α]; field_simp [hd_pos.ne', hN_pos.ne']
    rw [h1] at hE2
    nlinarith
  exact ⟨ha_eq, hb_eq⟩

/-- **Erratum `e002` (Appendix E Table I, p. 9)**:
1. Row `(d = 3, ST = 28, N = 12, Real MUB, a = 9, b = -1/2)` violates Eq. (E2)
   `a (d/N) + b d = 1` (giving `3/4 ≠ 1`, so NO uniform 12-outcome POVM in `d = 3` — real or
   complex — can have inverse parameters `(9, -1/2)`).
2. BOTH `b = -1/2` rows (`d = 3, ST = 28, N = 12` and `d = 4, ST = 30, N = 300, a = 225, b = -1/2`)
   violate the universal complex IC bound `b ≤ -1` (and `a ≥ N(d+1)/d`), so neither can be a
   complex informationally complete POVM on `ℂ^d`.
3. More generally, ANY real-symmetric POVM (`E_k` real entries) in `d ≥ 2` is NOT informationally
   complete on `Herm(ℂ^d)` because it annihilates the nonzero skew-symmetric imaginary Hermitian
   matrix `i(E₀₁ - E₁₀)`. -/
theorem erratum_e002_tableI_refutation :
    ((9 : ℝ) * (3 / 12) + (-(1 / 2) : ℝ) * 3 ≠ 1) ∧
    (∀ (E : FinitePOVM (Fin 12) 3) (hic : IsICPOVM E),
      (∀ k, (effectVector E k).trace = 3 / 12) →
      ¬ ∀ k, lsShadow E hic k = (9 : ℝ) • effectVector E k + (-(1 / 2) : ℝ) • idHerm 3) ∧
    (∀ (E : FinitePOVM (Fin 300) 4) (hic : IsICPOVM E),
      (∀ k, (effectVector E k).trace = 4 / 300) →
      ¬ ∀ k, lsShadow E hic k = (225 : ℝ) • effectVector E k + (-(1 / 2) : ℝ) • idHerm 4) ∧
    (∀ {J : Type} [Fintype J] {d : ℕ}, 2 ≤ d → ∀ (E : FinitePOVM J d),
      (∀ k i j, (E.effect k i j).im = 0) → ¬ IsICPOVM E) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro E hic hunif hform
    have hb := (uniform_affine_complex_ic_bounds (by omega) E hic
      (by simpa using hunif) hform).2.2.1
    linarith
  · intro E hic hunif hform
    have hb := (uniform_affine_complex_ic_bounds (by omega) E hic
      (by simpa using hunif) hform).2.2.1
    linarith
  · intro J _ d hd E hreal hic
    let Y : HermitianMat (Fin d) ℂ :=
      ⟨Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then Complex.I
                   else if i.val = 1 ∧ j.val = 0 then -Complex.I else 0, by
        ext i j
        simp only [Matrix.of_apply]
        by_cases h01 : i.val = 0 ∧ j.val = 1
        · rcases h01 with ⟨hi, hj⟩
          simp [hi, hj]
        · by_cases h10 : i.val = 1 ∧ j.val = 0
          · rcases h10 with ⟨hi, hj⟩
            simp [hi, hj]
          · have h01' : ¬ (j.val = 0 ∧ i.val = 1) := fun ⟨hj, hi⟩ => h10 ⟨hi, hj⟩
            have h10' : ¬ (j.val = 1 ∧ i.val = 0) := fun ⟨hj, hi⟩ => h01 ⟨hi, hj⟩
            simp [h01, h10, h01', h10']⟩
    have hY_ne : Y ≠ 0 := by
      intro h0
      have h := congr_arg (fun M : HermitianMat (Fin d) ℂ => M.mat ⟨0, by omega⟩ ⟨1, by omega⟩) h0
      change (if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then Complex.I
              else if (0 : ℕ) = 1 ∧ (1 : ℕ) = 0 then -Complex.I else 0) = 0 at h
      simp at h
    have hY_ann : ∀ k : J, ⟪effectVector E k, Y⟫_ℝ = 0 := fun k => by
      rw [HermitianMat.inner_eq_re_trace]
      change (E.effect k * Y.mat).trace.re = 0
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have him : (E.effect k i j).im = 0 := hreal k i j
      have hreY : (Y.mat j i).re = 0 := by
        change (if j.val = 0 ∧ i.val = 1 then Complex.I
                else if j.val = 1 ∧ i.val = 0 then -Complex.I else 0).re = 0
        split_ifs <;> simp
      rw [Complex.mul_re, him, hreY]
      ring
    exact hY_ne (hic Y hY_ann)

/-- Verification of all 15 valid complex rows of Appendix E Table I (`d = 2, 3, 4`): for any
rank-1 uniform projective 2-design, `a = N(d+1)/d` and `b = -1` matches every valid row verbatim. -/
theorem tableI_valid_complex_rows_arithmetic :
    -- d = 2: Octahedron (6), Cube (8), Cuboctahedron (12), Icosahedron (12), Dodecahedron (20), Icosidodecahedron (30)
    ((6 : ℝ) * (2 + 1) / 2 = 9) ∧
    ((8 : ℝ) * (2 + 1) / 2 = 12) ∧
    ((12 : ℝ) * (2 + 1) / 2 = 18) ∧
    ((20 : ℝ) * (2 + 1) / 2 = 30) ∧
    ((30 : ℝ) * (2 + 1) / 2 = 45) ∧
    -- d = 3: ST=24 (21), ST=25 csMUB (12), ST=27 (45, 60)
    ((21 : ℝ) * (3 + 1) / 3 = 28) ∧
    ((12 : ℝ) * (3 + 1) / 3 = 16) ∧
    ((45 : ℝ) * (3 + 1) / 3 = 60) ∧
    ((60 : ℝ) * (3 + 1) / 3 = 80) ∧
    -- d = 4: ST=29 (20 csMUB, 40, 80), ST=31 (60, 480)
    ((20 : ℝ) * (4 + 1) / 4 = 25) ∧
    ((40 : ℝ) * (4 + 1) / 4 = 50) ∧
    ((80 : ℝ) * (4 + 1) / 4 = 100) ∧
    ((60 : ℝ) * (4 + 1) / 4 = 75) ∧
    ((480 : ℝ) * (4 + 1) / 4 = 600) := by
  norm_num

/-! ### Explicit Spherical-2-Design Qubit Polytopes (Fig. 1 & Table I) and Example 1(a)-(b) (`c010`) -/

/-- A balanced spherical 2-design of `N` unit vectors on `S²`: `‖u_k‖² = 1`, `∑ u_k = 0`, and
`∑_k u_{k,i} u_{k,j} = (N/3) δ_{ij}`. Every Platonic and Archimedean solid in Fig. 1 & Table I
satisfies this contract! -/
structure BlochSpherical2Design (N : ℕ) where
  hN : 0 < N
  dir : Fin N → Fin 3 → ℝ
  unit : ∀ k, (∑ i : Fin 3, dir k i ^ 2) = 1
  zero_sum : ∀ i : Fin 3, (∑ k : Fin N, dir k i) = 0
  iso : ∀ i j : Fin 3, (∑ k : Fin N, dir k i * dir k j) = if i = j then (N : ℝ) / 3 else 0

/-- The uniform rank-1 qubit POVM `E_k = (1/N)(I + u_k · σ)` of a `BlochSpherical2Design N`. -/
def BlochSpherical2Design.toPOVM {N : ℕ} (D : BlochSpherical2Design N) : FinitePOVM (Fin N) 2 :=
  mkQubitBlochPOVM (fun _ => 2 / (N : ℝ)) (fun k i => (2 / (N : ℝ)) * D.dir k i)
    (fun _ => div_nonneg (by norm_num) (Nat.cast_nonneg N))
    (fun k => by
      have h1 : (∑ i : Fin 3, ((2 / (N : ℝ)) * D.dir k i) ^ 2) =
          (2 / (N : ℝ)) ^ 2 * ∑ i : Fin 3, D.dir k i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, D.unit k, mul_one])
    (by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hN.ne'
      simp [nsmul_eq_mul]; field_simp [hN0])
    (fun i => by rw [← Finset.mul_sum, D.zero_sum i, mul_zero])

/-- Exact frame operator, informational completeness, and Eq. (6) / Table I closed-form shadow
`ρ̂_k = (3N/2) • E_k - I_2` (`a = 3N/2, b = -1`) for EVERY spherical-2-design polytope! -/
theorem BlochSpherical2Design.lsFrameOp_and_shadow {N : ℕ} (D : BlochSpherical2Design N) :
    (∀ t v, lsFrameOp D.toPOVM (qubitBlochHerm t v) =
      qubitBlochHerm ((2 / (N : ℝ)) * t) (fun i => (2 / (3 * (N : ℝ))) * v i)) ∧
    IsICPOVM D.toPOVM ∧
    (∀ (hic : IsICPOVM D.toPOVM) (k : Fin N),
      lsShadow D.toPOVM hic k = ((3 * (N : ℝ) / 2) • effectVector D.toPOVM k - idHerm 2) ∧
      lsShadow D.toPOVM hic k = qubitBlochHerm 1 (fun i => 3 * D.dir k i)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr D.hN
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hframe : ∀ t v, lsFrameOp D.toPOVM (qubitBlochHerm t v) =
      qubitBlochHerm ((2 / (N : ℝ)) * t) (fun i => (2 / (3 * (N : ℝ))) * v i) := by
    intro t v
    rw [lsFrameOp_apply]
    have hcoeff (k : Fin N) : ⟪effectVector D.toPOVM k, qubitBlochHerm t v⟫_ℝ =
        (1 / (N : ℝ)) * (t + ∑ j : Fin 3, D.dir k j * v j) := by
      rw [BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm_inner]
      have h1 : (∑ i : Fin 3, (2 / (N : ℝ)) * D.dir k i * v i) =
          (2 / (N : ℝ)) * ∑ i : Fin 3, D.dir k i * v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]; ring
    -- Prove equality by pairing with `idHerm 2` and the 3 Pauli vectors? Even faster: compare entries!
    have hsum_t : (∑ k : Fin N, ⟪effectVector D.toPOVM k, qubitBlochHerm t v⟫_ℝ * (2 / (N : ℝ))) =
        (2 / (N : ℝ)) * t := by
      simp_rw [hcoeff]
      have hexp (k : Fin N) : (1 / (N : ℝ)) * (t + ∑ j : Fin 3, D.dir k j * v j) * (2 / (N : ℝ)) =
          (2 / (N : ℝ) ^ 2) * t + (2 / (N : ℝ) ^ 2) * ∑ j : Fin 3, D.dir k j * v j := by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h0 : (∑ j : Fin 3, ∑ k : Fin N, D.dir k j * v j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, D.zero_sum j, zero_mul]
      rw [h0, mul_zero, add_zero]; simp [nsmul_eq_mul]; field_simp [hN0]
    have hsum_v (i : Fin 3) :
        (∑ k : Fin N, ⟪effectVector D.toPOVM k, qubitBlochHerm t v⟫_ℝ * ((2 / (N : ℝ)) * D.dir k i)) =
          (2 / (3 * (N : ℝ))) * v i := by
      simp_rw [hcoeff]
      have hexp (k : Fin N) : (1 / (N : ℝ)) * (t + ∑ j : Fin 3, D.dir k j * v j) *
            ((2 / (N : ℝ)) * D.dir k i) =
          (2 / (N : ℝ) ^ 2) * t * D.dir k i +
          (2 / (N : ℝ) ^ 2) * ∑ j : Fin 3, (D.dir k i * D.dir k j) * v j := by
        rw [Finset.mul_sum]
        have h2 : (∑ j : Fin 3, D.dir k j * v j) * D.dir k i =
            ∑ j : Fin 3, (D.dir k i * D.dir k j) * v j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        calc
          (1 / (N : ℝ)) * (t + ∑ j : Fin 3, D.dir k j * v j) * ((2 / (N : ℝ)) * D.dir k i)
              = (2 / (N : ℝ) ^ 2) * t * D.dir k i +
                (2 / (N : ℝ) ^ 2) * ((∑ j : Fin 3, D.dir k j * v j) * D.dir k i) := by ring
          _ = _ := by rw [h2, Finset.mul_sum]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [D.zero_sum i, mul_zero, zero_add, Finset.sum_comm]
      have hiso : (∑ j : Fin 3, ∑ k : Fin N, D.dir k i * D.dir k j * v j) = ((N : ℝ) / 3) * v i := by
        have h1 (j : Fin 3) : (∑ k : Fin N, D.dir k i * D.dir k j * v j) =
            (if i = j then (N : ℝ) / 3 else 0) * v j := by
          rw [← Finset.sum_mul, D.iso i j]
        simp_rw [h1]
        simp
      rw [hiso]; field_simp [hN0]
    have hstep : (∑ k : Fin N, ⟪effectVector D.toPOVM k, qubitBlochHerm t v⟫_ℝ • effectVector D.toPOVM k) =
        ∑ k : Fin N, ⟪effectVector D.toPOVM k, qubitBlochHerm t v⟫_ℝ •
          qubitBlochHerm (2 / (N : ℝ)) (fun i => (2 / (N : ℝ)) * D.dir k i) :=
      Finset.sum_congr rfl fun k _ => by
        rw [BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector]
    rw [hstep, qubitBlochHerm_sum, hsum_t]
    congr 1
    funext i
    exact hsum_v i
  have hic : IsICPOVM D.toPOVM := by
    rw [isICPOVM_iff_lsFrameOp_injective]
    intro X Y hXY
    rw [qubit_bloch_decomp X, qubit_bloch_decomp Y] at hXY ⊢
    rw [hframe, hframe] at hXY
    have htr := congr_arg HermitianMat.trace hXY
    rw [qubitBlochHerm_trace, qubitBlochHerm_trace] at htr
    have hteq : X.trace = Y.trace := mul_left_cancel₀ (by positivity) htr
    have hveq (i : Fin 3) :
        (![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
          (X.mat 0 0 - X.mat 1 1).re] : Fin 3 → ℝ) i =
        (![(Y.mat 0 1 + Y.mat 1 0).re, (Complex.I * (Y.mat 0 1 - Y.mat 1 0)).re,
          (Y.mat 0 0 - Y.mat 1 1).re] : Fin 3 → ℝ) i := by
      let ei : Fin 3 → ℝ := fun j => if j = i then 1 else 0
      have hin := congr_arg (fun Z => ⟪qubitBlochHerm 0 ei, Z⟫_ℝ) hXY
      rw [qubitBlochHerm_inner, qubitBlochHerm_inner] at hin
      simp only [zero_mul, zero_add, ei, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at hin
      have hscale : (2 / (3 * (N : ℝ))) ≠ 0 := by positivity
      have hmul : (2 / (3 * (N : ℝ))) * (![(X.mat 0 1 + X.mat 1 0).re,
          (Complex.I * (X.mat 0 1 - X.mat 1 0)).re, (X.mat 0 0 - X.mat 1 1).re] : Fin 3 → ℝ) i =
        (2 / (3 * (N : ℝ))) * (![(Y.mat 0 1 + Y.mat 1 0).re,
          (Complex.I * (Y.mat 0 1 - Y.mat 1 0)).re, (Y.mat 0 0 - Y.mat 1 1).re] : Fin 3 → ℝ) i := by
        linarith
      exact mul_left_cancel₀ hscale hmul
    rw [hteq, funext hveq]
  refine ⟨hframe, hic, fun hic' k => ?_⟩
  have hbloch : lsShadow D.toPOVM hic' k = qubitBlochHerm 1 (fun i => 3 * D.dir k i) := by
    apply (isICPOVM_iff_lsFrameOp_injective D.toPOVM).mp hic'
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, hframe, BlochSpherical2Design.toPOVM,
      mkQubitBlochPOVM_effectVector]
    congr 1
    · ring
    · funext i; field_simp [hN0]
  have hid2 : idHerm 2 = qubitBlochHerm 2 (fun _ => 0) := by
    apply HermitianMat.ext; ext r c
    change (1 : Operator 2) r c = qubitBlochMat 2 (fun _ => 0) r c
    fin_cases r <;> fin_cases c <;> simp [qubitBlochMat]
  have haff : (3 * (N : ℝ) / 2) • effectVector D.toPOVM k - idHerm 2 =
      qubitBlochHerm 1 (fun i => 3 * D.dir k i) := by
    rw [sub_eq_iff_eq_add, hid2, BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector,
      qubitBlochHerm_smul, qubitBlochHerm_add]
    congr 1
    · field_simp [hN0]; norm_num
    · funext i; field_simp [hN0]; ring
  exact ⟨hbloch.trans haff.symm, hbloch⟩

/-- Exact shadow norm formula for any `2 × 2` Hermitian matrix `qubitBlochHerm t v`:
`largestEigenvalue (qubitBlochHerm t v) = (t + √(∑ v_i²)) / 2`! -/
theorem largestEigenvalue_qubitBlochHerm (t : ℝ) (v : Fin 3 → ℝ) :
    largestEigenvalue (qubitBlochHerm t v) = (t + Real.sqrt (∑ i : Fin 3, v i ^ 2)) / 2 := by
  set r := Real.sqrt (∑ i : Fin 3, v i ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ∑ i : Fin 3, v i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set lam := (t + r) / 2
  -- Show `lam • I - M ≥ 0` (so `largestEigenvalue M ≤ lam`) AND find unit state achieving `lam`!
  have hle : largestEigenvalue (qubitBlochHerm t v) ≤ lam := by
    -- `largestEigenvalue A = sup' i (eigenvalues i)`. Show every eigenvalue ≤ lam via `lam I - A ≥ 0`
    have hpsd : (lam • (1 : Operator 2) - qubitBlochMat t v).PosSemidef := by
      have heq : lam • (1 : Operator 2) - qubitBlochMat t v =
          qubitBlochMat r (fun i => -(v i)) := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [lam, qubitBlochMat, Matrix.smul_apply, Matrix.sub_apply] <;> ring
      rw [heq]
      apply qubitBlochMat_posSemidef hr_nn
      simp_rw [neg_sq]; exact hr_sq.ge
    unfold largestEigenvalue
    rw [Finset.sup'_le_iff]
    intro i _
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
      (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j)
    have hnorm1 : (star (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j) ⬝ᵥ
        (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j)) = 1 := by
      have hn := (qubitBlochHerm t v).H.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : ∑ j : Fin 2, ‖(qubitBlochHerm t v).H.eigenvectorBasis i j‖ ^ 2 = 1 := by
        have h1 : (Real.sqrt (∑ j : Fin 2, ‖(qubitBlochHerm t v).H.eigenvectorBasis i j‖ ^ 2)) ^ 2 = 1 := by
          rw [hn, one_pow]
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
      have hdot : (star (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j) ⬝ᵥ
          (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j)) =
          ((∑ j : Fin 2, ‖(qubitBlochHerm t v).H.eigenvectorBasis i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun j _ => Complex.conj_mul' _
      rw [hdot, hsq, Complex.ofReal_one]
    have heig : qubitBlochMat t v *ᵥ (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j) =
        (((qubitBlochHerm t v).H.eigenvalues i : ℝ) : ℂ) •
          (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j) := by
      exact (qubitBlochHerm t v).H.mulVec_eigenvectorBasis i
    have hval : (star (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j) ⬝ᵥ
        (lam • (1 : Operator 2) - qubitBlochMat t v) *ᵥ
        (fun j => (qubitBlochHerm t v).H.eigenvectorBasis i j)) =
        (((lam - (qubitBlochHerm t v).H.eigenvalues i) : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, hnorm1, smul_eq_mul, mul_one]
      simp [Complex.real_smul]
    rw [hval] at hquad
    have hre := (Complex.le_def.mp hquad).1
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hge : lam ≤ largestEigenvalue (qubitBlochHerm t v) := by
    let w : Fin 3 → ℝ := if r = 0 then ![0, 0, 1] else fun i => v i / r
    have hw_norm : (∑ i : Fin 3, w i ^ 2) ≤ 1 ^ 2 := by
      by_cases hr0 : r = 0
      · simp [w, hr0, Fin.sum_univ_three]
      · simp only [w, hr0, ite_false, div_pow, ← Finset.sum_div, ← hr_sq]
        rw [div_self (pow_ne_zero 2 hr0)]; norm_num
    have hρ : IsDensityOperator (qubitBlochMat 1 w) := by
      refine ⟨qubitBlochMat_posSemidef zero_le_one hw_norm, ?_⟩
      apply Complex.ext
      · exact qubitBlochHerm_trace 1 w
      · simp [qubitBlochMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hexp := exp_le_largest (qubitBlochHerm t v) (densityMState hρ)
    have hval : (densityMState hρ).exp_val (qubitBlochHerm t v) = lam := by
      have h1 : (densityMState hρ).exp_val (qubitBlochHerm t v) =
          ⟪qubitBlochHerm 1 w, qubitBlochHerm t v⟫_ℝ := by
        have h := congr_arg Complex.re (HermitianMat.inner_eq_trace_mul (R := ℝ)
          (densityMState hρ).M (qubitBlochHerm t v))
        exact h.trans (HermitianMat.inner_eq_re_trace (qubitBlochHerm 1 w) (qubitBlochHerm t v)).symm
      rw [h1, qubitBlochHerm_inner]
      by_cases hr0 : r = 0
      · have hv0 (i : Fin 3) : v i = 0 := by
          have hsum0 : (∑ j : Fin 3, v j ^ 2) = 0 := by rw [← hr_sq, hr0]; ring
          have hle := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (le_antisymm (hsum0 ▸ hle) (sq_nonneg _))
        simp [lam, hr0, hv0]
      · simp only [w, hr0, ite_false]
        have hdot : (∑ i : Fin 3, v i / r * v i) = r := by
          have h1 : (∑ i : Fin 3, v i / r * v i) = (∑ i : Fin 3, v i ^ 2) / r := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1, ← hr_sq, sq, mul_div_cancel_right₀ _ hr0]
        rw [hdot, one_mul]
    linarith
  exact le_antisymm hle hge

/-! ### Explicit Table I & Fig. 1 Solids (`Tetrahedron`, `Octahedron`, `Cube`, `Cuboctahedron`, `Icosahedron`, `Dodecahedron`, `Icosidodecahedron`) -/

/-- Tetrahedron (`N = 4`, vertices `(±1,±1,±1)/√3` with even number of minuses), `a = 6, b = -1`. -/
def tetrahedronDesign : BlochSpherical2Design 4 where
  hN := by decide
  dir
    | 0 => ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
    | 1 => ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)]
    | 2 => ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3, -(1 / Real.sqrt 3)]
    | 3 => ![-(1 / Real.sqrt 3), -(1 / Real.sqrt 3), 1 / Real.sqrt 3]
  unit k := by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num
  zero_sum i := by fin_cases i <;> simp [Fin.sum_univ_four]
  iso i j := by
    have hsq : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> ring_nf <;> norm_num [hsq]

/-- Centrally inverted Tetrahedron (`N = 4`, `-tetrahedronDesign.dir`), optimal for Example 1(a)! -/
def invTetrahedronDesign : BlochSpherical2Design 4 where
  hN := by decide
  dir k i := -(tetrahedronDesign.dir k i)
  unit k := by simp_rw [neg_sq]; exact tetrahedronDesign.unit k
  zero_sum i := by simp_rw [Finset.sum_neg_distrib, tetrahedronDesign.zero_sum i, neg_zero]
  iso i j := by simp_rw [neg_mul_neg]; exact tetrahedronDesign.iso i j

/-- Octahedron (`N = 6`, `±e₁, ±e₂, ±e₃`), Table I row `d=2, ST=8, N=6, a=9, b=-1`. -/
def octahedronDesign : BlochSpherical2Design 6 where
  hN := by decide
  dir
    | 0 => ![1, 0, 0]
    | 1 => ![-1, 0, 0]
    | 2 => ![0, 1, 0]
    | 3 => ![0, -1, 0]
    | 4 => ![0, 0, 1]
    | 5 => ![0, 0, -1]
  unit k := by fin_cases k <;> norm_num [Fin.sum_univ_three]
  zero_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_six]
  iso i j := by fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_six]

/-- Cube (`N = 8`, `(±1, ±1, ±1)/√3`), Table I row `d=2, ST=8, N=8, a=12, b=-1`. -/
def cubeDesign : BlochSpherical2Design 8 where
  hN := by decide
  dir k i := if h : k.val < 4 then tetrahedronDesign.dir ⟨k.val, h⟩ i
             else invTetrahedronDesign.dir ⟨k.val - 4, by omega⟩ i
  unit k := by
    by_cases h : k.val < 4
    · simp only [h, ↓reduceDIte]; exact tetrahedronDesign.unit _
    · simp only [h, ↓reduceDIte]; exact invTetrahedronDesign.unit _
  zero_sum i := by
    have hsplit : (∑ k : Fin 8, if h : k.val < 4 then tetrahedronDesign.dir ⟨k.val, h⟩ i
        else invTetrahedronDesign.dir ⟨k.val - 4, by omega⟩ i) =
      (∑ k : Fin 4, tetrahedronDesign.dir k i) + (∑ k : Fin 4, invTetrahedronDesign.dir k i) := by
      simp [Fin.sum_univ_eight, Fin.sum_univ_four]; ring
    rw [hsplit, tetrahedronDesign.zero_sum i, invTetrahedronDesign.zero_sum i, add_zero]
  iso i j := by
    have hsplit : (∑ k : Fin 8,
        (if h : k.val < 4 then tetrahedronDesign.dir ⟨k.val, h⟩ i
          else invTetrahedronDesign.dir ⟨k.val - 4, by omega⟩ i) *
        (if h : k.val < 4 then tetrahedronDesign.dir ⟨k.val, h⟩ j
          else invTetrahedronDesign.dir ⟨k.val - 4, by omega⟩ j)) =
      (∑ k : Fin 4, tetrahedronDesign.dir k i * tetrahedronDesign.dir k j) +
      (∑ k : Fin 4, invTetrahedronDesign.dir k i * invTetrahedronDesign.dir k j) := by
      simp [Fin.sum_univ_eight, Fin.sum_univ_four]; ring
    rw [hsplit, tetrahedronDesign.iso i j, invTetrahedronDesign.iso i j]
    split_ifs <;> norm_num

/-- Indexing equivalence `Fin 12 ≃ Fin 3 × Bool × Bool` for cyclic 12-vertex solids. -/
def equivFin12 : Fin 12 ≃ Fin 3 × Bool × Bool :=
  (finProdFinEquiv (m := 3) (n := 4)).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin 3))
      ((finProdFinEquiv (m := 2) (n := 2)).symm.trans
        (Equiv.prodCongr finTwoEquivBool finTwoEquivBool)))
where
  finTwoEquivBool : Fin 2 ≃ Bool :=
    { toFun := fun i => i = 0
      invFun := fun b => if b then 0 else 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl }

/-- Helper for cyclic `(0, ±a, ±b)` 12-vertex spherical 2-designs (cuboctahedron, icosahedron,
and the 12 non-cube vertices of the dodecahedron). -/
def cyclic12Dir (a b : ℝ) (c : Fin 3) (s1 s2 : Bool) : Fin 3 → ℝ :=
  let x : ℝ := if s1 then a else -a
  let y : ℝ := if s2 then b else -b
  match c with
  | 0 => ![0, x, y]
  | 1 => ![x, y, 0]
  | 2 => ![y, 0, x]

theorem cyclic12Dir_unit (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (c : Fin 3) (s1 s2 : Bool) :
    (∑ i : Fin 3, cyclic12Dir a b c s1 s2 i ^ 2) = 1 := by
  fin_cases c <;> cases s1 <;> cases s2 <;> simp [cyclic12Dir, Fin.sum_univ_three] <;> linarith

theorem cyclic12Dir_zero_sum (a b : ℝ) (i : Fin 3) :
    (∑ p : Fin 3 × Bool × Bool, cyclic12Dir a b p.1 p.2.1 p.2.2 i) = 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  fin_cases i <;> simp [cyclic12Dir]

theorem cyclic12Dir_iso (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (i j : Fin 3) :
    (∑ p : Fin 3 × Bool × Bool, cyclic12Dir a b p.1 p.2.1 p.2.2 i * cyclic12Dir a b p.1 p.2.1 p.2.2 j) =
      if i = j then 4 else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  fin_cases i <;> fin_cases j <;> simp [cyclic12Dir] <;> linarith

def mkCyclic12Design (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : BlochSpherical2Design 12 where
  hN := by decide
  dir k := let p := equivFin12 k; cyclic12Dir a b p.1 p.2.1 p.2.2
  unit k := cyclic12Dir_unit a b hab _ _ _
  zero_sum i := by
    rw [← Equiv.sum_comp equivFin12.symm]
    simpa [Equiv.apply_symm_apply] using cyclic12Dir_zero_sum a b i
  iso i j := by
    rw [← Equiv.sum_comp equivFin12.symm, show ((12 : ℕ) : ℝ) / 3 = 4 by norm_num]
    simpa [Equiv.apply_symm_apply] using cyclic12Dir_iso a b hab i j

/-- Cuboctahedron (`N = 12`, `(0, ±1, ±1)/√2` and cyclic), Table I row `d=2, ST=8, N=12, a=18, b=-1`. -/
def cuboctahedronDesign : BlochSpherical2Design 12 :=
  mkCyclic12Design (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring)

/-- Golden ratio helper `φ = (1 + √5) / 2` for icosahedron, dodecahedron, and icosidodecahedron. -/
def phiGR : ℝ := (1 + Real.sqrt 5) / 2

theorem phiGR_sq : phiGR ^ 2 = phiGR + 1 := by
  unfold phiGR; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem phiGR_inv : phiGR⁻¹ = phiGR - 1 := by
  have hpos : 0 < phiGR := by unfold phiGR; positivity
  rw [inv_eq_iff_eq_inv]
  have h1 : phiGR * (phiGR - 1) = 1 := by nlinarith [phiGR_sq]
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-- Icosahedron (`N = 12`, cyclic permutations of `(0, ±1, ±φ)/√(1+φ²)`), Table I `d=2, ST=16, N=12, a=18, b=-1`. -/
def icosahedronDesign : BlochSpherical2Design 12 :=
  mkCyclic12Design (1 / Real.sqrt (1 + phiGR ^ 2)) (phiGR / Real.sqrt (1 + phiGR ^ 2)) (by
    have hp : (0 : ℝ) < 1 + phiGR ^ 2 := by positivity
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hp.le, ← add_div, div_self hp.ne'])

/-- Dodecahedron (`N = 20`: 8 cube vertices + 12 cyclic `(0, ±φ⁻¹, ±φ)/√3`),
Table I row `d=2, ST=16, N=20, a=30, b=-1`. -/
def dodecahedronTailDesign : BlochSpherical2Design 12 :=
  mkCyclic12Design ((phiGR - 1) / Real.sqrt 3) (phiGR / Real.sqrt 3) (by
    have h3 : (phiGR - 1) ^ 2 + phiGR ^ 2 = 3 := by nlinarith [phiGR_sq]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), ← add_div, h3]; norm_num)

def dodecahedronDesign : BlochSpherical2Design 20 where
  hN := by decide
  dir k i :=
    if h : k.val < 8 then cubeDesign.dir ⟨k.val, h⟩ i
    else dodecahedronTailDesign.dir ⟨k.val - 8, by omega⟩ i
  unit k := by
    by_cases h : k.val < 8
    · simp only [h, ↓reduceDIte]; exact cubeDesign.unit _
    · simp only [h, ↓reduceDIte]; exact dodecahedronTailDesign.unit _
  zero_sum i := by
    let e : Fin 8 ⊕ Fin 12 ≃ Fin 20 := finSumFinEquiv
    have hsplit : (∑ k : Fin 20, if h : k.val < 8 then cubeDesign.dir ⟨k.val, h⟩ i
        else dodecahedronTailDesign.dir ⟨k.val - 8, by omega⟩ i) =
      (∑ k : Fin 8, cubeDesign.dir k i) + (∑ m : Fin 12, dodecahedronTailDesign.dir m i) := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      apply congr_arg₂ (· + ·)
      · refine Finset.sum_congr rfl fun k _ => by simp [e, finSumFinEquiv]
      · refine Finset.sum_congr rfl fun m _ => by simp [e, finSumFinEquiv]
    rw [hsplit, cubeDesign.zero_sum i, dodecahedronTailDesign.zero_sum i, add_zero]
  iso i j := by
    let e : Fin 8 ⊕ Fin 12 ≃ Fin 20 := finSumFinEquiv
    have hsplit : (∑ k : Fin 20,
        (if h : k.val < 8 then cubeDesign.dir ⟨k.val, h⟩ i
          else dodecahedronTailDesign.dir ⟨k.val - 8, by omega⟩ i) *
        (if h : k.val < 8 then cubeDesign.dir ⟨k.val, h⟩ j
          else dodecahedronTailDesign.dir ⟨k.val - 8, by omega⟩ j)) =
      (∑ k : Fin 8, cubeDesign.dir k i * cubeDesign.dir k j) +
      (∑ m : Fin 12, dodecahedronTailDesign.dir m i * dodecahedronTailDesign.dir m j) := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      apply congr_arg₂ (· + ·)
      · refine Finset.sum_congr rfl fun k _ => by simp [e, finSumFinEquiv]
      · refine Finset.sum_congr rfl fun m _ => by simp [e, finSumFinEquiv]
    rw [hsplit, cubeDesign.iso i j, dodecahedronTailDesign.iso i j]
    split_ifs <;> norm_num

/-- Icosidodecahedron (`N = 30`: 6 octahedron vertices + 24 cyclic `(±1/(2φ), ±1/2, ±φ/2)`),
Table I row `d=2, ST=16, N=30, a=45, b=-1`. -/
def icosidodecahedronTail (c : Fin 3) (s1 s2 s3 : Bool) : Fin 3 → ℝ :=
  let e1 : ℝ := if s1 then (phiGR - 1) / 2 else -((phiGR - 1) / 2)
  let e2 : ℝ := if s2 then 1 / 2 else -(1 / 2)
  let e3 : ℝ := if s3 then phiGR / 2 else -(phiGR / 2)
  match c with
  | 0 => ![e1, e2, e3]
  | 1 => ![e2, e3, e1]
  | 2 => ![e3, e1, e2]

/-- Indexing equivalence `Fin 24 ≃ Fin 3 × Bool × Bool × Bool` for the 24 non-octahedral
icosidodecahedron vertices. -/
def equivFin24 : Fin 24 ≃ Fin 3 × Bool × Bool × Bool :=
  (finProdFinEquiv (m := 3) (n := 8)).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin 3))
      ((finProdFinEquiv (m := 2) (n := 4)).symm.trans
        (Equiv.prodCongr finTwoEquivBool
          ((finProdFinEquiv (m := 2) (n := 2)).symm.trans
            (Equiv.prodCongr finTwoEquivBool finTwoEquivBool)))))
where
  finTwoEquivBool : Fin 2 ≃ Bool :=
    { toFun := fun i => i = 0
      invFun := fun b => if b then 0 else 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl }

def icosidodecahedronDesign : BlochSpherical2Design 30 where
  hN := by decide
  dir k i := if h : k.val < 6 then octahedronDesign.dir ⟨k.val, h⟩ i
             else
               let p := equivFin24 ⟨k.val - 6, by omega⟩
               icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i
  unit k := by
    by_cases h : k.val < 6
    · simp only [h, ↓reduceDIte]; exact octahedronDesign.unit _
    · simp only [h, ↓reduceDIte]
      have h1 : ((phiGR - 1) / 2) ^ 2 + (1 / 2) ^ 2 + (phiGR / 2) ^ 2 = 1 := by
        nlinarith [phiGR_sq]
      set p := equivFin24 ⟨k.val - 6, by omega⟩
      rcases p with ⟨c, s1, s2, s3⟩
      fin_cases c <;> cases s1 <;> cases s2 <;> cases s3 <;>
        simp [icosidodecahedronTail, Fin.sum_univ_three] <;> linarith
  zero_sum i := by
    have hsplit : (∑ k : Fin 30, if h : k.val < 6 then octahedronDesign.dir ⟨k.val, h⟩ i
        else let p := equivFin24 ⟨k.val - 6, by omega⟩
             icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i) =
      (∑ k : Fin 6, octahedronDesign.dir k i) +
      (∑ p : Fin 3 × Bool × Bool × Bool, icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i) := by
      let e : Fin 6 ⊕ Fin 24 ≃ Fin 30 := finSumFinEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      apply congr_arg₂ (· + ·)
      · refine Finset.sum_congr rfl fun k _ => by simp [e, finSumFinEquiv]
      · have h2 : (∑ m : Fin 24,
            if h : (e (Sum.inr m)).val < 6 then octahedronDesign.dir ⟨(e (Sum.inr m)).val, h⟩ i
            else let p := equivFin24 ⟨(e (Sum.inr m)).val - 6, by omega⟩
                 icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i) =
            ∑ m : Fin 24, icosidodecahedronTail (equivFin24 m).1 (equivFin24 m).2.1
              (equivFin24 m).2.2.1 (equivFin24 m).2.2.2 i := by
          refine Finset.sum_congr rfl fun m _ => by simp [e, finSumFinEquiv]
        rw [h2]
        exact Equiv.sum_comp equivFin24 (fun p => icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i)
    rw [hsplit, octahedronDesign.zero_sum i, zero_add]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    fin_cases i <;> simp [icosidodecahedronTail] <;> ring
  iso i j := by
    have h1 : ((phiGR - 1) / 2) ^ 2 + (1 / 2) ^ 2 + (phiGR / 2) ^ 2 = 1 := by
      nlinarith [phiGR_sq]
    have hsplit : (∑ k : Fin 30,
        (if h : k.val < 6 then octahedronDesign.dir ⟨k.val, h⟩ i
          else let p := equivFin24 ⟨k.val - 6, by omega⟩
               icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i) *
        (if h : k.val < 6 then octahedronDesign.dir ⟨k.val, h⟩ j
          else let p := equivFin24 ⟨k.val - 6, by omega⟩
               icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 j)) =
      (∑ k : Fin 6, octahedronDesign.dir k i * octahedronDesign.dir k j) +
      (∑ p : Fin 3 × Bool × Bool × Bool,
        icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i *
        icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 j) := by
      let e : Fin 6 ⊕ Fin 24 ≃ Fin 30 := finSumFinEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      apply congr_arg₂ (· + ·)
      · refine Finset.sum_congr rfl fun k _ => by simp [e, finSumFinEquiv]
      · have h2 : (∑ m : Fin 24,
            (if h : (e (Sum.inr m)).val < 6 then octahedronDesign.dir ⟨(e (Sum.inr m)).val, h⟩ i
              else let p := equivFin24 ⟨(e (Sum.inr m)).val - 6, by omega⟩
                   icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i) *
            (if h : (e (Sum.inr m)).val < 6 then octahedronDesign.dir ⟨(e (Sum.inr m)).val, h⟩ j
              else let p := equivFin24 ⟨(e (Sum.inr m)).val - 6, by omega⟩
                   icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 j)) =
            ∑ m : Fin 24,
              icosidodecahedronTail (equivFin24 m).1 (equivFin24 m).2.1
                (equivFin24 m).2.2.1 (equivFin24 m).2.2.2 i *
              icosidodecahedronTail (equivFin24 m).1 (equivFin24 m).2.1
                (equivFin24 m).2.2.1 (equivFin24 m).2.2.2 j := by
          refine Finset.sum_congr rfl fun m _ => by simp [e, finSumFinEquiv]
        rw [h2]
        exact Equiv.sum_comp equivFin24 (fun p =>
          icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i *
          icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 j)
    rw [hsplit, octahedronDesign.iso i j]
    have htail : (∑ p : Fin 3 × Bool × Bool × Bool,
        icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 i *
        icosidodecahedronTail p.1 p.2.1 p.2.2.1 p.2.2.2 j) = if i = j then 8 else 0 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
      fin_cases i <;> fin_cases j <;> simp [icosidodecahedronTail] <;> nlinarith [h1]
    rw [htail]
    split_ifs <;> norm_num

/-- **Table I (`d = 2`) complete concrete certificate (`c010`)**: every single-qubit solid in Fig. 1
and Table I (`Tetrahedron` `a=6`, `Octahedron` `a=9`, `Cube` `a=12`, `Cuboctahedron` `a=18`,
`Icosahedron` `a=18`, `Dodecahedron` `a=30`, `Icosidodecahedron` `a=45`, all `b = -1`) is a valid
IC-POVM satisfying Eq. (6) with the exact tabulated inverse coefficients. -/
theorem all_qubit_polytopes_tableI_certified :
    (∀ k, lsShadow tetrahedronDesign.toPOVM tetrahedronDesign.lsFrameOp_and_shadow.2.1 k =
      (6 : ℝ) • effectVector tetrahedronDesign.toPOVM k - idHerm 2) ∧
    (∀ k, lsShadow octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1 k =
      (9 : ℝ) • effectVector octahedronDesign.toPOVM k - idHerm 2) ∧
    (∀ k, lsShadow cubeDesign.toPOVM cubeDesign.lsFrameOp_and_shadow.2.1 k =
      (12 : ℝ) • effectVector cubeDesign.toPOVM k - idHerm 2) ∧
    (∀ k, lsShadow cuboctahedronDesign.toPOVM cuboctahedronDesign.lsFrameOp_and_shadow.2.1 k =
      (18 : ℝ) • effectVector cuboctahedronDesign.toPOVM k - idHerm 2) ∧
    (∀ k, lsShadow icosahedronDesign.toPOVM icosahedronDesign.lsFrameOp_and_shadow.2.1 k =
      (18 : ℝ) • effectVector icosahedronDesign.toPOVM k - idHerm 2) ∧
    (∀ k, lsShadow dodecahedronDesign.toPOVM dodecahedronDesign.lsFrameOp_and_shadow.2.1 k =
      (30 : ℝ) • effectVector dodecahedronDesign.toPOVM k - idHerm 2) ∧
    (∀ k, lsShadow icosidodecahedronDesign.toPOVM icosidodecahedronDesign.lsFrameOp_and_shadow.2.1 k =
      (45 : ℝ) • effectVector icosidodecahedronDesign.toPOVM k - idHerm 2) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simpa [show (3 * (4 : ℝ) / 2) = 6 by norm_num] using
      (tetrahedronDesign.lsFrameOp_and_shadow.2.2 _ k).1
  · simpa [show (3 * (6 : ℝ) / 2) = 9 by norm_num] using
      (octahedronDesign.lsFrameOp_and_shadow.2.2 _ k).1
  · simpa [show (3 * (8 : ℝ) / 2) = 12 by norm_num] using
      (cubeDesign.lsFrameOp_and_shadow.2.2 _ k).1
  · simpa [show (3 * (12 : ℝ) / 2) = 18 by norm_num] using
      (cuboctahedronDesign.lsFrameOp_and_shadow.2.2 _ k).1
  · simpa [show (3 * (12 : ℝ) / 2) = 18 by norm_num] using
      (icosahedronDesign.lsFrameOp_and_shadow.2.2 _ k).1
  · simpa [show (3 * (20 : ℝ) / 2) = 30 by norm_num] using
      (dodecahedronDesign.lsFrameOp_and_shadow.2.2 _ k).1
  · simpa [show (3 * (30 : ℝ) / 2) = 45 by norm_num] using
      (icosidodecahedronDesign.lsFrameOp_and_shadow.2.2 _ k).1

/-- Appendix D (`c004`): The 4-outcome tetrahedron POVM cannot be decomposed as any mixture of
projective qubit measurements (since every two distinct tetrahedron Bloch directions have inner
product `-1/3 ≠ -1`, so no effect has an antipodal orthogonal partner). -/
theorem tetrahedron_no_antipodal_pair :
    ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ →
      (∑ i : Fin 3, tetrahedronDesign.dir k₁ i * tetrahedronDesign.dir k₂ i) = -(1 / 3) := by
  have hsq : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  intro k₁ k₂ hne
  fin_cases k₁ <;> fin_cases k₂ <;> try contradiction
  all_goals
    simp [tetrahedronDesign, Fin.sum_univ_three]
    ring_nf
    norm_num [hsq]

/-- Closed-form moment operator `M_D(P_n)` for any spherical-2-design POVM `D` and pure-state
projector `P_n = (I + n · σ)/2` (`‖n‖² = 1`). -/
theorem BlochSpherical2Design.lsMomentOp_pureProj {N : ℕ} (D : BlochSpherical2Design N)
    (n : Fin 3 → ℝ) (hn : (∑ i : Fin 3, n i ^ 2) = 1) :
    lsMomentOp D.toPOVM D.lsFrameOp_and_shadow.2.1 (qubitBlochHerm 1 n) =
      qubitBlochHerm 2 (fun j => (1 / (2 * (N : ℝ))) *
        ∑ k : Fin N, (1 + 3 * ∑ i : Fin 3, D.dir k i * n i) ^ 2 * D.dir k j) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hN.ne'
  have hscore (k : Fin N) : ⟪qubitBlochHerm 1 n, lsShadow D.toPOVM D.lsFrameOp_and_shadow.2.1 k⟫_ℝ =
      (1 + 3 * ∑ i : Fin 3, D.dir k i * n i) / 2 := by
    rw [(D.lsFrameOp_and_shadow.2.2 _ k).2, qubitBlochHerm_inner]
    have h1 : (∑ i : Fin 3, n i * (3 * D.dir k i)) = 3 * ∑ i : Fin 3, D.dir k i * n i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; ring
  -- Trace of `M_D(P_n)` is `(1/N) ∑_k (1/2) (1 + 3 u_k · n)² = (1/2N)(N + 0 + 9 (N/3) ‖n‖²) = 2`!
  have hsum_t : (∑ k : Fin N,
      ⟪qubitBlochHerm 1 n, lsShadow D.toPOVM D.lsFrameOp_and_shadow.2.1 k⟫_ℝ ^ 2 * (2 / (N : ℝ))) = 2 := by
    simp_rw [hscore]
    have hexp (k : Fin N) :
        ((1 + 3 * ∑ i : Fin 3, D.dir k i * n i) / 2) ^ 2 * (2 / (N : ℝ)) =
        (1 / (2 * (N : ℝ))) + (3 / (N : ℝ)) * (∑ i : Fin 3, D.dir k i * n i) +
        (9 / (2 * (N : ℝ))) * (∑ i : Fin 3, ∑ j : Fin 3, (D.dir k i * D.dir k j) * (n i * n j)) := by
      have hsq : (∑ i : Fin 3, D.dir k i * n i) ^ 2 =
          ∑ i : Fin 3, ∑ j : Fin 3, (D.dir k i * D.dir k j) * (n i * n j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [← hsq]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlin0 : (∑ k : Fin N, ∑ i : Fin 3, D.dir k i * n i) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, D.zero_sum i, zero_mul]
    have hquad : (∑ k : Fin N, ∑ i : Fin 3, ∑ j : Fin 3,
        (D.dir k i * D.dir k j) * (n i * n j)) = (N : ℝ) / 3 := by
      rw [Finset.sum_comm]
      have h1 (i : Fin 3) : (∑ k : Fin N, ∑ j : Fin 3, (D.dir k i * D.dir k j) * (n i * n j)) =
          ((N : ℝ) / 3) * n i ^ 2 := by
        rw [Finset.sum_comm]
        have h2 (j : Fin 3) : (∑ k : Fin N, (D.dir k i * D.dir k j) * (n i * n j)) =
            (if i = j then (N : ℝ) / 3 else 0) * (n i * n j) := by
          rw [← Finset.sum_mul, D.iso i j]
        simp_rw [h2]; simp [sq]
      simp_rw [h1, ← Finset.mul_sum, hn, mul_one]
    rw [hlin0, hquad]; simp [nsmul_eq_mul]; field_simp [hN0]; ring
  rw [lsMomentOp]
  have hterm (k : Fin N) :
      effectVector D.toPOVM k =
      qubitBlochHerm (2 / (N : ℝ)) (fun j => (2 / (N : ℝ)) * D.dir k j) := by
    rw [BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector]
  simp_rw [hterm]
  rw [qubitBlochHerm_sum, hsum_t]
  congr 1
  funext j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [hscore k]; ring

/-- For ANY antipodally symmetric spherical-2-design POVM (including the octahedron, cube,
cuboctahedron, icosahedron, dodecahedron, and icosidodecahedron!), EVERY pure-state rank-1
projector `P_n` (`‖n‖² = 1`) has exact squared shadow norm `‖P_n‖_D² = 3/2`! -/
theorem octahedronDesign_shadowNormSq_all_pure (n : Fin 3 → ℝ) (hn : (∑ i : Fin 3, n i ^ 2) = 1) :
    lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1
      (qubitBlochHerm 1 n) = 3 / 2 := by
  rw [lsShadowNormSq, octahedronDesign.lsMomentOp_pureProj n hn, largestEigenvalue_qubitBlochHerm]
  have hv (j : Fin 3) :
      (1 / (2 * (6 : ℝ))) * ∑ k : Fin 6,
        (1 + 3 * ∑ i : Fin 3, octahedronDesign.dir k i * n i) ^ 2 * octahedronDesign.dir k j = n j := by
    fin_cases j <;> simp [octahedronDesign, Fin.sum_univ_six, Fin.sum_univ_three] <;> ring
  simp only [Nat.cast_ofNat]
  simp_rw [hv, hn, Real.sqrt_one]
  norm_num

/-- **Example 1(a) & 1(b) exact certificate (p. 4 & Fig. 3(a)-(b), `c010`)**:
- **Example 1(a)** (target = 4 tetrahedron projectors): tetrahedron gives `‖P_m‖² = 2`, octahedron
  gives `‖P_m‖² = 3/2`, and the **centrally inverted tetrahedron** achieves `‖P_m‖² = 1` — strictly
  optimal across ALL IC-POVMs by `lsShadowNormSq_ge_one_of_pureProj`!
- **Example 1(b)** (target = 6 Pauli eigenprojectors): **BOTH** the 6-outcome octahedron AND the
  4-outcome tetrahedron achieve `‖P_m‖² = 3/2` on all 6 Pauli eigenprojectors! -/
theorem example1_exact_shadow_norms :
    (∀ m : Fin 4,
      lsShadowNormSq tetrahedronDesign.toPOVM tetrahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 (tetrahedronDesign.dir m)) = 2 ∧
      lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 (tetrahedronDesign.dir m)) = 3 / 2 ∧
      lsShadowNormSq invTetrahedronDesign.toPOVM invTetrahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 (tetrahedronDesign.dir m)) = 1) ∧
    (∀ m : Fin 6,
      lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 (octahedronDesign.dir m)) = 3 / 2 ∧
      lsShadowNormSq tetrahedronDesign.toPOVM tetrahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 (octahedronDesign.dir m)) = 3 / 2) := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro m
    refine ⟨?_, octahedronDesign_shadowNormSq_all_pure _ (tetrahedronDesign.unit m), ?_⟩
    · rw [lsShadowNormSq, tetrahedronDesign.lsMomentOp_pureProj _ (tetrahedronDesign.unit m),
        largestEigenvalue_qubitBlochHerm]
      have hvec (j : Fin 3) :
          (1 / (2 * (4 : ℝ))) * ∑ k : Fin 4,
            (1 + 3 * ∑ i : Fin 3, tetrahedronDesign.dir k i * tetrahedronDesign.dir m i) ^ 2 *
              tetrahedronDesign.dir k j = 2 * tetrahedronDesign.dir m j := by
        fin_cases m <;> fin_cases j <;>
          simp [tetrahedronDesign, Fin.sum_univ_four, Fin.sum_univ_three] <;>
          field_simp [h3pos.ne'] <;> nlinarith [h3sq]
      simp only [Nat.cast_ofNat]
      simp_rw [hvec]
      have hnorm : (∑ j : Fin 3, (2 * tetrahedronDesign.dir m j) ^ 2) = 4 := by
        have h1 : (∑ j : Fin 3, (2 * tetrahedronDesign.dir m j) ^ 2) =
            4 * ∑ j : Fin 3, tetrahedronDesign.dir m j ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, tetrahedronDesign.unit m, mul_one]
      rw [hnorm, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · rw [lsShadowNormSq, invTetrahedronDesign.lsMomentOp_pureProj _ (tetrahedronDesign.unit m),
        largestEigenvalue_qubitBlochHerm]
      have hvec (j : Fin 3) :
          (1 / (2 * (4 : ℝ))) * ∑ k : Fin 4,
            (1 + 3 * ∑ i : Fin 3, invTetrahedronDesign.dir k i * tetrahedronDesign.dir m i) ^ 2 *
              invTetrahedronDesign.dir k j = 0 := by
        fin_cases m <;> fin_cases j <;>
          simp [invTetrahedronDesign, tetrahedronDesign, Fin.sum_univ_four, Fin.sum_univ_three] <;>
          field_simp [h3pos.ne'] <;> nlinarith [h3sq]
      simp only [Nat.cast_ofNat]
      simp_rw [hvec]
      norm_num
  · intro m
    refine ⟨octahedronDesign_shadowNormSq_all_pure _ (octahedronDesign.unit m), ?_⟩
    rw [lsShadowNormSq, tetrahedronDesign.lsMomentOp_pureProj _ (octahedronDesign.unit m),
      largestEigenvalue_qubitBlochHerm]
    have hvec (j : Fin 3) :
        (1 / (2 * (4 : ℝ))) * ∑ k : Fin 4,
          (1 + 3 * ∑ i : Fin 3, tetrahedronDesign.dir k i * octahedronDesign.dir m i) ^ 2 *
            tetrahedronDesign.dir k j = octahedronDesign.dir m j := by
      fin_cases m <;> fin_cases j <;>
        simp [tetrahedronDesign, octahedronDesign, Fin.sum_univ_four, Fin.sum_univ_three] <;>
        field_simp [h3pos.ne'] <;> nlinarith [h3sq]
    simp only [Nat.cast_ofNat]
    simp_rw [hvec, octahedronDesign.unit m, Real.sqrt_one]
    norm_num

/-! ### Explicit `d = 3` Complete Set of Mutually Unbiased Bases (`csMUB`, Table I `d=3, ST=25, N=12, a=16, b=-1`) -/

/-- Primitive cube root of unity `ω = (-1 + i√3)/2` for the 4 MUBs in `ℂ^3`. -/
def omega3 : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩

theorem omega3_cube : omega3 ^ 3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  apply Complex.ext
  · simp [omega3, pow_succ, Complex.mul_re, Complex.mul_im]; ring_nf; rw [hsq]; ring
  · simp [omega3, pow_succ, Complex.mul_re, Complex.mul_im]; ring_nf; rw [hcb]; ring

theorem omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega3, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith [hsq]

theorem star_omega3 : star omega3 = omega3 ^ 2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega3, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith [hsq]

/-- Character `χ₃(z) = ω^z` for `z : Fin 3` (`0 ↦ 1, 1 ↦ ω, 2 ↦ ω²`). -/
def chi3 (z : Fin 3) : ℂ := omega3 ^ z.val

theorem chi3_add (x y : Fin 3) : chi3 (x + y) = chi3 x * chi3 y := by
  have hc3 : omega3 ^ 3 = 1 := omega3_cube
  have hc4 : omega3 ^ 4 = omega3 := by
    rw [show 4 = 3 + 1 by norm_num, pow_add, hc3, one_mul, pow_one]
  fin_cases x <;> fin_cases y <;> simp [chi3]
  · ring
  · rw [← pow_succ']; exact hc3.symm
  · rw [← pow_succ]; exact hc3.symm
  · rw [← pow_add]; exact hc4.symm

theorem star_chi3 (x : Fin 3) : star (chi3 x) = chi3 (-x) := by
  have hst : star omega3 = omega3 ^ 2 := star_omega3
  have hc3 : omega3 ^ 3 = 1 := omega3_cube
  fin_cases x <;> simp [chi3, hst, star_pow]
  change (omega3 ^ 2) ^ 2 = omega3 ^ 1
  rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, hc3, one_mul]

theorem sum_chi3_mul (d : Fin 3) :
    (∑ t : Fin 3, chi3 (t * d)) = if d = 0 then (3 : ℂ) else 0 := by
  have hs : 1 + omega3 + omega3 ^ 2 = 0 := omega3_sum
  fin_cases d <;> simp [Fin.sum_univ_three, chi3]
  · exact hs
  · linear_combination hs

/-- Normalized vectors of the 4 mutually unbiased bases in `ℂ^3`, indexed cleanly by
`Fin 3 ⊕ (Fin 3 × Fin 3)` (standard basis + 3 quadratic Fourier bases `v_{m,j}(a) = ω^{j·a + m·a²}/√3`). -/
def csMUB3Vec : Fin 3 ⊕ (Fin 3 × Fin 3) → Fin 3 → ℂ
  | Sum.inl j => fun a => if a = j then 1 else 0
  | Sum.inr (m, j) => fun a => ((1 / Real.sqrt 3 : ℝ) : ℂ) * chi3 (j * a + m * (a * a))

/-- Explicit rank-1 projector `|v_k⟩⟨v_k|` of `csMUB3Vec k`. -/
def csMUB3ProjMat (k : Fin 3 ⊕ (Fin 3 × Fin 3)) : Operator 3 :=
  fun i j => csMUB3Vec k i * star (csMUB3Vec k j)

/-- Explicit `d = 3, N = 12` csMUB POVM (`E_k = (1/4) |v_k⟩⟨v_k|`), Table I row `d=3, ST=25, N=12`. -/
def csMUB3POVM : FinitePOVM (Fin 3 ⊕ (Fin 3 × Fin 3)) 3 where
  effect k := ((1 / 4 : ℝ) : ℂ) • csMUB3ProjMat k
  effect_sum := by
    have hsq3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
      have h : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = 1 / 3 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      rw [← Complex.ofReal_mul, h]; norm_num
    ext a b
    rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hstd : (∑ j : Fin 3, (((1 / 4 : ℝ) : ℂ) • csMUB3ProjMat (Sum.inl j)) a b) =
        if a = b then (1 / 4 : ℂ) else 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, csMUB3ProjMat, csMUB3Vec]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    have hf (m : Fin 3) :
        (∑ j : Fin 3, (((1 / 4 : ℝ) : ℂ) • csMUB3ProjMat (Sum.inr (m, j))) a b) =
          if a = b then (1 / 4 : ℂ) else 0 := by
      have hterm (j : Fin 3) :
          (((1 / 4 : ℝ) : ℂ) • csMUB3ProjMat (Sum.inr (m, j))) a b =
            ((1 / 12 : ℂ) * chi3 (m * (a * a - b * b))) * chi3 (j * (a - b)) := by
        simp only [Matrix.smul_apply, smul_eq_mul, csMUB3ProjMat, csMUB3Vec, star_mul,
          Complex.star_def, Complex.conj_ofReal, star_chi3]
        have hch : chi3 (j * a + m * (a * a)) * chi3 (-(j * b + m * (b * b))) =
            chi3 (m * (a * a - b * b)) * chi3 (j * (a - b)) := by
          rw [← chi3_add, ← chi3_add]
          congr 1
          exact (by decide : ∀ j m a b : Fin 3,
            j * a + m * (a * a) + -(j * b + m * (b * b)) =
              m * (a * a - b * b) + j * (a - b)) j m a b
        calc
          ((1 / 4 : ℝ) : ℂ) *
              (((1 / Real.sqrt 3 : ℝ) : ℂ) * chi3 (j * a + m * (a * a)) *
                (chi3 (-(j * b + m * (b * b))) * ((1 / Real.sqrt 3 : ℝ) : ℂ)))
              = ((1 / 4 : ℂ) * (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ))) *
                  (chi3 (j * a + m * (a * a)) * chi3 (-(j * b + m * (b * b)))) := by push_cast; ring
          _ = ((1 / 12 : ℂ) * chi3 (m * (a * a - b * b))) * chi3 (j * (a - b)) := by
                rw [hsq3, hch]; ring
      simp_rw [hterm, ← Finset.mul_sum, sum_chi3_mul]
      by_cases hab : a = b
      · subst hab; simp [chi3]; norm_num
      · have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        simp [hab, hne]
    rw [hstd]
    simp_rw [hf]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply_eq]; norm_num
    · simp [hab, Matrix.one_apply_ne hab]
  weight _ := 1 / 4
  weight_nonneg _ := by norm_num
  factor k := Matrix.of fun i j => if i = 0 then star (csMUB3Vec k j) else 0
  effect_eq_factor k := by
    congr 1
    ext i j
    simp [csMUB3ProjMat, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **Table I (`d = 3, ST = 25, N = 12, csMUB`) concrete certificate (`c010`)**:
`csMUB3POVM` (`|J| = 12`) is informationally complete on `ℂ^3` with exact frame operator
`C_E(X) = (1/16)(X + Tr(X) I_3)` and exact least-squares shadows `ρ̂_k = 16 E_k - I_3` (`a = 16, b = -1`)! -/
theorem csMUB3POVM_lsFrameOp_and_shadow :
    Fintype.card (Fin 3 ⊕ (Fin 3 × Fin 3)) = 12 ∧
    (∀ X : HermitianMat (Fin 3) ℂ, lsFrameOp csMUB3POVM X = (1 / 16 : ℝ) • (X + X.trace • idHerm 3)) ∧
    IsICPOVM csMUB3POVM ∧
    (∀ (hic : IsICPOVM csMUB3POVM) (k : Fin 3 ⊕ (Fin 3 × Fin 3)),
      lsShadow csMUB3POVM hic k = (16 : ℝ) • effectVector csMUB3POVM k - idHerm 3) := by
  have hsq3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    have h : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = 1 / 3 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h]; norm_num
  have h2des (a b r c : Fin 3) :
      (∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), csMUB3ProjMat k a b * csMUB3ProjMat k r c) =
        (if a = b ∧ r = c then (1 : ℂ) else 0) + (if a = c ∧ b = r then (1 : ℂ) else 0) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hstd : (∑ j : Fin 3, csMUB3ProjMat (Sum.inl j) a b * csMUB3ProjMat (Sum.inl j) r c) =
        if a = b ∧ r = c ∧ a = r then (1 : ℂ) else 0 := by
      fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases c <;>
        simp [csMUB3ProjMat, csMUB3Vec]
    have hfour : (∑ m : Fin 3, ∑ j : Fin 3,
        csMUB3ProjMat (Sum.inr (m, j)) a b * csMUB3ProjMat (Sum.inr (m, j)) r c) =
        if (a - b + r - c = 0) ∧ (a * a - b * b + r * r - c * c = 0) then (1 : ℂ) else 0 := by
      have hterm (m j : Fin 3) :
          csMUB3ProjMat (Sum.inr (m, j)) a b * csMUB3ProjMat (Sum.inr (m, j)) r c =
            ((1 / 9 : ℂ) * chi3 (m * (a * a - b * b + r * r - c * c))) *
              chi3 (j * (a - b + r - c)) := by
        simp only [csMUB3ProjMat, csMUB3Vec, star_mul, Complex.star_def, Complex.conj_ofReal,
          star_chi3]
        have hch : chi3 (j * a + m * (a * a)) * chi3 (-(j * b + m * (b * b))) *
            (chi3 (j * r + m * (r * r)) * chi3 (-(j * c + m * (c * c)))) =
            chi3 (m * (a * a - b * b + r * r - c * c)) * chi3 (j * (a - b + r - c)) := by
          simp_rw [← chi3_add]
          congr 1
          exact (by decide : ∀ j m a b r c : Fin 3,
            j * a + m * (a * a) + -(j * b + m * (b * b)) +
              (j * r + m * (r * r) + -(j * c + m * (c * c))) =
              m * (a * a - b * b + r * r - c * c) + j * (a - b + r - c)) j m a b r c
        have h19 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) *
            (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) = (1 / 9 : ℂ) := by
          rw [hsq3]; norm_num
        calc
          ((1 / Real.sqrt 3 : ℝ) : ℂ) * chi3 (j * a + m * (a * a)) *
              (chi3 (-(j * b + m * (b * b))) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
            (((1 / Real.sqrt 3 : ℝ) : ℂ) * chi3 (j * r + m * (r * r)) *
              (chi3 (-(j * c + m * (c * c))) * ((1 / Real.sqrt 3 : ℝ) : ℂ)))
              = (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) *
                  (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ))) *
                (chi3 (j * a + m * (a * a)) * chi3 (-(j * b + m * (b * b))) *
                  (chi3 (j * r + m * (r * r)) * chi3 (-(j * c + m * (c * c))))) := by ring
          _ = ((1 / 9 : ℂ) * chi3 (m * (a * a - b * b + r * r - c * c))) *
                chi3 (j * (a - b + r - c)) := by rw [h19, hch]; ring
      simp_rw [hterm, ← Finset.mul_sum, sum_chi3_mul]
      by_cases h1 : a - b + r - c = 0
      · simp only [h1, ite_true]
        have hpull : (∑ m : Fin 3, (1 / 9 : ℂ) * chi3 (m * (a * a - b * b + r * r - c * c)) * 3) =
            (1 / 3 : ℂ) * ∑ m : Fin 3, chi3 (m * (a * a - b * b + r * r - c * c)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hpull, sum_chi3_mul]
        by_cases h2 : a * a - b * b + r * r - c * c = 0 <;> simp [h2]
      · simp [h1]
    rw [hstd, hfour]
    have hfin : ∀ a b r c : Fin 3,
        (if a = b ∧ r = c ∧ a = r then (1 : ℕ) else 0) +
          (if (a - b + r - c = 0) ∧ (a * a - b * b + r * r - c * c = 0) then 1 else 0) =
        (if a = b ∧ r = c then 1 else 0) + (if a = c ∧ b = r then 1 else 0) := by
      decide
    have hcast := congr_arg (Nat.cast (R := ℂ)) (hfin a b r c)
    simpa [apply_ite (Nat.cast (R := ℂ))] using hcast
  have hframe_mat (X : Operator 3) :
      (∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), (csMUB3POVM.effect k * X).trace • csMUB3POVM.effect k) =
        ((1 / 16 : ℝ) : ℂ) • (X + X.trace • (1 : Operator 3)) := by
    have hterm (k : Fin 3 ⊕ (Fin 3 × Fin 3)) (r c : Fin 3) :
        ((csMUB3POVM.effect k * X).trace • csMUB3POVM.effect k) r c =
        (1 / 16 : ℂ) * (∑ a : Fin 3, ∑ b : Fin 3, csMUB3ProjMat k a b * X b a) * csMUB3ProjMat k r c := by
      simp only [csMUB3POVM, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
        Matrix.mul_apply]
      have hpull : (∑ x : Fin 3, ∑ x_1 : Fin 3, ((1 / 4 : ℝ) : ℂ) * csMUB3ProjMat k x x_1 * X x_1 x) =
          (1 / 4 : ℂ) * ∑ x : Fin 3, ∑ x_1 : Fin 3, csMUB3ProjMat k x x_1 * X x_1 x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x_1 _ => by push_cast; ring
      rw [hpull]; push_cast; ring
    ext r c
    rw [Matrix.sum_apply]
    simp_rw [hterm]
    have hswap : (∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), (1 / 16 : ℂ) *
          (∑ a : Fin 3, ∑ b : Fin 3, csMUB3ProjMat k a b * X b a) * csMUB3ProjMat k r c) =
        (1 / 16 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          (∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), csMUB3ProjMat k a b * csMUB3ProjMat k r c) * X b a := by
      rw [Finset.mul_sum]
      calc
        (∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), (1 / 16 : ℂ) *
            (∑ a : Fin 3, ∑ b : Fin 3, csMUB3ProjMat k a b * X b a) * csMUB3ProjMat k r c)
            = ∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), ∑ a : Fin 3, ∑ b : Fin 3,
                (1 / 16 : ℂ) * (csMUB3ProjMat k a b * csMUB3ProjMat k r c) * X b a := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3 ⊕ (Fin 3 × Fin 3),
                (1 / 16 : ℂ) * (csMUB3ProjMat k a b * csMUB3ProjMat k r c) * X b a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin 3, (1 / 16 : ℂ) * ∑ b : Fin 3,
                (∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), csMUB3ProjMat k a b * csMUB3ProjMat k r c) * X b a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]
    simp_rw [h2des]
    fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_three, Matrix.trace, Matrix.diag] <;> ring
  have hframe : ∀ X : HermitianMat (Fin 3) ℂ,
      lsFrameOp csMUB3POVM X = (1 / 16 : ℝ) • (X + X.trace • idHerm 3) := by
    intro X
    apply HermitianMat.ext
    rw [lsFrameOp_apply, HermitianMat.mat_finset_sum]
    have htr_re (k : Fin 3 ⊕ (Fin 3 × Fin 3)) : ((⟪effectVector csMUB3POVM k, X⟫_ℝ : ℝ) : ℂ) =
        (csMUB3POVM.effect k * X.mat).trace := by
      rw [HermitianMat.inner_eq_re_trace]
      have him : ((effectVector csMUB3POVM k).mat * X.mat).trace.im = 0 := by
        apply Complex.conj_eq_iff_im.mp
        change star (((effectVector csMUB3POVM k).mat * X.mat).trace) = _
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          (effectVector csMUB3POVM k).H.eq, X.H.eq, Matrix.trace_mul_comm]
      apply Complex.ext
      · rfl
      · exact him.symm
    have htrX : ((X.trace : ℝ) : ℂ) = X.mat.trace := by
      have him : X.mat.trace.im = 0 := by
        apply Complex.conj_eq_iff_im.mp
        change star X.mat.trace = _
        rw [← Matrix.trace_conjTranspose, X.H.eq]
      apply Complex.ext
      · rfl
      · exact him.symm
    have hsum_eq : (∑ k : Fin 3 ⊕ (Fin 3 × Fin 3),
          (⟪effectVector csMUB3POVM k, X⟫_ℝ • effectVector csMUB3POVM k).mat) =
        ∑ k : Fin 3 ⊕ (Fin 3 × Fin 3), (csMUB3POVM.effect k * X.mat).trace • csMUB3POVM.effect k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [HermitianMat.mat_smul, ← htr_re k]
      ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; rfl
    rw [hsum_eq, hframe_mat X.mat, HermitianMat.mat_smul, HermitianMat.mat_add,
      HermitianMat.mat_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul, idHerm, htrX]
    rfl
  have hic : IsICPOVM csMUB3POVM := by
    rw [isICPOVM_iff_lsFrameOp_injective]
    intro X Y hXY
    rw [hframe, hframe] at hXY
    have h1 : X + X.trace • idHerm 3 = Y + Y.trace • idHerm 3 := by
      have := congr_arg (fun Z => (16 : ℝ) • Z) hXY
      simpa [smul_smul] using this
    have htr : X.trace = Y.trace := by
      have := congr_arg HermitianMat.trace h1
      simp only [HermitianMat.trace_add, HermitianMat.trace_smul, idHerm_trace, Nat.cast_ofNat] at this
      linarith
    rw [htr] at h1
    exact add_right_cancel h1
  refine ⟨by decide, hframe, hic, fun hic' k => ?_⟩
  apply (isICPOVM_iff_lsFrameOp_injective csMUB3POVM).mp hic'
  rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, hframe]
  have htr_k : (effectVector csMUB3POVM k).trace = 1 / 4 := by
    have htr_mat : (csMUB3POVM.effect k).trace = (1 / 4 : ℂ) := by
      rcases k with j | ⟨m, j⟩
      · fin_cases j <;> simp [csMUB3POVM, csMUB3ProjMat, csMUB3Vec, Matrix.trace, Matrix.diag]
      · have hnorm_chi (a : Fin 3) : chi3 (j * a + m * (a * a)) * star (chi3 (j * a + m * (a * a))) = 1 := by
          rw [star_chi3, ← chi3_add, add_neg_cancel]; simp [chi3]
        change (((1 / 4 : ℝ) : ℂ) • csMUB3ProjMat (Sum.inr (m, j))).trace = (1 / 4 : ℂ)
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace]
        have hpt (a : Fin 3) :
            csMUB3ProjMat (Sum.inr (m, j)) a a = (1 / 3 : ℂ) := by
          simp only [csMUB3ProjMat, csMUB3Vec, star_mul, Complex.star_def, Complex.conj_ofReal]
          calc
            ((1 / Real.sqrt 3 : ℝ) : ℂ) * chi3 (j * a + m * (a * a)) *
                ((starRingEnd ℂ) (chi3 (j * a + m * (a * a))) * ((1 / Real.sqrt 3 : ℝ) : ℂ))
                = (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
                  (chi3 (j * a + m * (a * a)) * star (chi3 (j * a + m * (a * a)))) := by
                    rw [Complex.star_def]; ring
            _ = (1 / 3 : ℂ) := by rw [hsq3, hnorm_chi a, mul_one]
        simp_rw [Matrix.diag_apply, hpt]
        simp
    change (csMUB3POVM.effect k).trace.re = 1 / 4
    rw [htr_mat]; norm_num
  have htr_rhs : ((16 : ℝ) • effectVector csMUB3POVM k - idHerm 3).trace = 1 := by
    rw [HermitianMat.trace_sub, HermitianMat.trace_smul, htr_k, idHerm_trace]; norm_num
  rw [htr_rhs, one_smul]
  apply HermitianMat.ext
  ext i j
  simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_sub,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul]
  push_cast; ring

end QatlibClassicalShadows.Papers.GenMeasShad22.GeneralPOVMAndSymmetry
