/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AnalogShadows23.SourceTargets
public import QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analog Shadows: Weighted Frame Inverse, Unitary Mixtures, and Abelian Symmetry Blocks

Formalizes `c001` and `c004` of [AnalogShadows23] (`2212.02543v2`, Max McGinley & Michele Fava,
*Shadow tomography from emergent state designs in analog quantum simulators*,
Phys. Rev. Lett. 131, 160601 (2023)):

1. **Ancilla-assisted POVM bridge & weighted frame superoperator (`c001`, Eqs. (1)–(4))**:
   - Bridges the preserved `AncillaReadout`/`TomographicEnsemble`/`FirstMoment` construction on
     `Fin dS × Fin dA` directly to a `FinitePOVM (Fin dS × Fin dA) dS` (`ancillaFinitePOVM`)
     whose effects coincide identically with `compressedReadout U seed m` and whose reference
     probabilities equal `tomographicWeight U seed m`.
   - Defines the normalized effects `F̃_m = F_m / Tr[F_m]` (`normEffect`, zero on null effects),
     the POVM channel `F : X ↦ (Tr[F_m X])_m` (`povmChannel`, Eq. (3)), and the weighted frame
     superoperator `M(X) = ∑_m Tr[F_m] Tr[F̃_m X] F̃_m = ∑_m Tr[F_m X] F̃_m` (`weightedFrameOp`,
     Eq. (4)), proving `M = F̃† F = F† F̃`, self-adjointness, PSDness, `M(I) = I`, and the exact
     informational-completeness equivalence `Injective M ↔ Injective F`.
2. **Optimal left inverse `G* = M⁻¹ F̃†` & average-input variance optimality (`c001`, SM Eqs. (S30)–(S34))**:
   - Under informational completeness, constructs `M⁻¹` (`weightedFrameInv`), the optimal dual
     estimator `w*_m = ⟪M⁻¹(O), F̃_m⟫` (`optimalDualVec`, Eq. (S31)), and single-shot shadow
     `ρ̂_m = M⁻¹(F̃_m)` (`optimalShadowOp`), proving unbiasedness for every input state `ρ` and
     `M`-shot sample averages.
   - Proves the exact Pythagorean identity `Δ[w* + b] = Δ[w*] + Δ[b]` (Eqs. (S32)–(S33)) for
     `Δ[w] = (1/d_S) ∑_m w_m² Tr[F_m]` (Eq. (S30)), global optimality `Δ[w*] ≤ Δ[w]` with exact
     zero-effect equality characterization (`∀ m, 0 < Tr[F_m] → w m = w* m`), and the closed-form
     minimum `Δ[w*] = (1/d_S) ⟪O, M⁻¹(O)⟫` (Eq. (S34)).
3. **Universal 2-design inverse Eq. (5) & moment-channel correspondence Eq. (S39) (`c001`, `c003`)**:
   - Proves that any rank-1 weighted 2-design satisfies `weightedFrameOp E = (Id + |I⟩⟨I|)/(d+1)`,
     is automatically informationally complete, and has exact inverse
     `M⁻¹(O) = (d + 1) O - Tr[O] I` (Eq. (5)), matching the second tomographic moment `E^{(2)}`
     via `⟪A, M(B)⟫ = d · Re Tr[(A ⊗ B) E^{(2)}]` (Eq. (S39)).
4. **Recorded mixtures of predetermined unitaries (`c004`, SM Eqs. (S25)–(S26), Fig. S3)**:
   - Constructs the mixture POVM `F_{m,c} = p_c F_{m | U_c}` (`mixedAncillaPOVM`, Eq. (S25)),
     proving exact convex combination of all `k`-th tomographic moments
     `E_full^{(k)} = ∑_c p_c E^{(k)}[F_{·|U_c}]` (Eq. (S26)), convex combination of frame
     superoperators, and Hilbert–Schmidt / trace-distance convexity `Δ_full ≤ ∑_c p_c Δ_c`.
5. **Abelian symmetry charge-sector decomposition (`c004`, SM Eqs. (S27)–(S28), Fig. S4)**:
   - Proves that for any charge-conserving joint unitary `U` and definite-charge ancilla seed,
     each compressed effect `F_m` lies strictly inside a single charge sector `q(m)`, the sector
     effects sum to the sector projector `P_q`, the frame superoperator decouples block-diagonally
     across sectors, and the block-diagonal 2-design superoperator `M_q(O_q) = (O_q + Tr[O_q] P_q)/(d_q+1)`
     is inverted exactly by `M_q⁻¹(O_q) = (d_q + 1) O_q - Tr[O_q] P_q` (Eq. (S28)) on all
     charge-diagonal observables and states.
   - Proves the `U(1)` ancilla charge-sector dimension separation between extremal (`|0^{⊗N_A}⟩`,
     1 compatible outcome) and staggered half-filled (`≥ 2^{N_A}/(N_A + 1)` outcomes) initial states.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.AnalogShadows23
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples

namespace QatlibClassicalShadows.Papers.AnalogShadows23.FrameInverseAndSymmetry

/-! ## Section 1: Ancilla-Assisted POVM Bridge and Weighted Frame Superoperator (Eqs. (1)–(4)) -/

/-- Exact factor matrix for a rank-≤1 compressed readout effect `compressedReadout U seed m`
on `Fin dS` (`1 ≤ dS`): row `0` stores `readoutEmbedding U seed m`, and all other rows are `0`. -/
def ancillaFactorMat {dS dA : ℕ} (hd : 1 ≤ dS)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) (m : Fin dS × Fin dA) :
    Operator dS :=
  Matrix.of fun r c => if r = ⟨0, hd⟩ then readoutEmbedding U seed m c else 0

theorem ancillaFactorMat_conjTranspose_mul {dS dA : ℕ} (hd : 1 ≤ dS)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) (m : Fin dS × Fin dA) :
    (ancillaFactorMat hd U seed m)ᴴ * ancillaFactorMat hd U seed m =
      compressedReadout U seed m := by
  rw [compressed_readout_outer]
  ext i j
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin dS)]
  · simp [ancillaFactorMat, outcomeVector]
  · intro r _ hr
    simp [ancillaFactorMat, hr]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Eq. (1) Bridge**: Package the preserved ancilla-assisted readout (`compressedReadout U seed`)
on `S = Fin dS`, `A = Fin dA` (`1 ≤ dS`) as a `FinitePOVM (Fin dS × Fin dA) dS`. -/
def ancillaFinitePOVM {dS dA : ℕ} (hd : 1 ≤ dS)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) :
    FinitePOVM (Fin dS × Fin dA) dS where
  effect m := compressedReadout U seed m
  effect_sum := compressed_readout_sum U seed
  weight _ := 1
  weight_nonneg _ := zero_le_one
  factor m := ancillaFactorMat hd U seed m
  effect_eq_factor m := by
    simp only [Complex.ofReal_one, one_smul]
    exact (ancillaFactorMat_conjTranspose_mul hd U seed m).symm

theorem ancillaFinitePOVM_effectVector_eq {dS dA : ℕ} (hd : 1 ≤ dS)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) (m : Fin dS × Fin dA) :
    effectVector (ancillaFinitePOVM hd U seed) m = compressedEffect U seed m := by
  apply HermitianMat.ext
  rfl

theorem ancillaFinitePOVM_tomographicWeight_eq {dS dA : ℕ} (hd : 1 ≤ dS)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) (m : Fin dS × Fin dA) :
    (effectVector (ancillaFinitePOVM hd U seed) m).trace / (dS : ℝ) =
      tomographicWeight U seed m := by
  simp only [tomographicWeight, Fintype.card_fin, ancillaFinitePOVM_effectVector_eq]

/-- Every effect of a `FinitePOVM` is positive semidefinite. -/
theorem finitePOVM_effect_posSemidef {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (m : J) : (effectVector E m).mat.PosSemidef := by
  change (E.effect m).PosSemidef
  rw [E.effect_eq_factor m]
  have hsmul : ((E.weight m : ℝ) : ℂ) • ((E.factor m)ᴴ * E.factor m) =
      E.weight m • ((E.factor m)ᴴ * E.factor m) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (E.weight_nonneg m)

/-- Every effect of a `FinitePOVM` has nonnegative trace. -/
theorem finitePOVM_effect_trace_nonneg {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (m : J) : 0 ≤ (effectVector E m).trace := by
  have hpsd := finitePOVM_effect_posSemidef E m
  rw [HermitianMat.trace_eq_re_trace]
  exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1

/-- A PSD Hermitian matrix with zero trace is identically zero. -/
theorem finitePOVM_effect_eq_zero_of_trace_eq_zero {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (m : J) (htr : (effectVector E m).trace = 0) :
    effectVector E m = 0 := by
  have hpsd := finitePOVM_effect_posSemidef E m
  have htrC : (effectVector E m).mat.trace = 0 := by
    apply Complex.ext
    · simpa using (HermitianMat.trace_eq_re_trace (effectVector E m)).symm.trans htr
    · exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).2
  have hm0 : (effectVector E m).mat = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hpsd).mp htrC
  exact HermitianMat.ext hm0

/-- Normalized POVM effect `F̃_m = F_m / Tr[F_m]` (defined as `0` when `Tr[F_m] = 0`). -/
def normEffect {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (m : J) :
    HermitianMat (Fin d) ℂ :=
  ((effectVector E m).trace)⁻¹ • effectVector E m

theorem normEffect_trace_eq_one {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (m : J) (htr : (effectVector E m).trace ≠ 0) :
    (normEffect E m).trace = 1 := by
  rw [normEffect, HermitianMat.trace_smul, inv_mul_cancel₀ htr]

theorem trace_smul_normEffect {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (m : J) :
    (effectVector E m).trace • normEffect E m = effectVector E m := by
  by_cases htr : (effectVector E m).trace = 0
  · rw [htr, zero_smul, finitePOVM_effect_eq_zero_of_trace_eq_zero E m htr]
  · rw [normEffect, smul_smul, mul_inv_cancel₀ htr, one_smul]

theorem inner_normEffect_zero_of_trace_zero {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (m : J) (htr : (effectVector E m).trace = 0)
    (X : HermitianMat (Fin d) ℂ) :
    ⟪effectVector E m, X⟫_ℝ = 0 ∧ ⟪normEffect E m, X⟫_ℝ = 0 := by
  have h0 := finitePOVM_effect_eq_zero_of_trace_eq_zero E m htr
  simp [h0, normEffect]

/-- **Eq. (3)**: The POVM channel `F : Herm(ℂ^d) →ₗ[ℝ] (J → ℝ)`, `(F(ρ))_m = Tr[F_m ρ]`. -/
def povmChannel {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] (J → ℝ) where
  toFun ρ m := ⟪effectVector E m, ρ⟫_ℝ
  map_add' _ _ := by ext m; exact inner_add_right _ _ _
  map_smul' _ _ := by ext m; exact real_inner_smul_right _ _ _

/-- Normalized POVM channel `F̃ : Herm(ℂ^d) →ₗ[ℝ] (J → ℝ)`, `(F̃(ρ))_m = Tr[F̃_m ρ]`. -/
def normPovmChannel {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] (J → ℝ) where
  toFun ρ m := ⟪normEffect E m, ρ⟫_ℝ
  map_add' _ _ := by ext m; exact inner_add_right _ _ _
  map_smul' _ _ := by ext m; exact real_inner_smul_right _ _ _

/-- **Eq. (4)**: The weighted frame superoperator
`M(X) = ∑_m Tr[F_m] ⟪F̃_m, X⟫ F̃_m = ∑_m ⟪F_m, X⟫ F̃_m = (F̃† F)(X) = (F† F̃)(X)`. -/
def weightedFrameOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  ∑ m : J, (effectVector E m).trace • outerMap (normEffect E m)

theorem weightedFrameOp_apply {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X : HermitianMat (Fin d) ℂ) :
    weightedFrameOp E X =
      ∑ m : J, (effectVector E m).trace • (⟪normEffect E m, X⟫_ℝ • normEffect E m) := by
  simp [weightedFrameOp, outerMap_apply]

theorem weightedFrameOp_eq_FtildeAdj_F {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X : HermitianMat (Fin d) ℂ) :
    weightedFrameOp E X = ∑ m : J, povmChannel E X m • normEffect E m := by
  rw [weightedFrameOp_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, ← real_inner_smul_left, trace_smul_normEffect]
  rfl

theorem weightedFrameOp_eq_FAdj_Ftilde {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X : HermitianMat (Fin d) ℂ) :
    weightedFrameOp E X = ∑ m : J, normPovmChannel E X m • effectVector E m := by
  rw [weightedFrameOp_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_comm, trace_smul_normEffect]
  rfl

/-- Exact bridge to `GenFrameShad23`'s canonical frame: `canonFrame E = d • weightedFrameOp E`. -/
theorem canonFrame_eq_dim_smul_weightedFrameOp {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) :
    canonFrame E = (d : ℝ) • weightedFrameOp E := by
  apply LinearMap.ext; intro X
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp only [canonFrame, frame, LinearMap.smul_apply, weightedFrameOp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases htr : (effectVector E m).trace = 0
  · have h0 := finitePOVM_effect_eq_zero_of_trace_eq_zero E m htr
    simp [h0, normEffect]
  · simp only [normEffect, real_inner_smul_left, smul_smul]
    congr 1
    field_simp [hd0, htr]

theorem weightedFrameOp_selfAdjoint {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X Y : HermitianMat (Fin d) ℂ) :
    ⟪weightedFrameOp E X, Y⟫_ℝ = ⟪X, weightedFrameOp E Y⟫_ℝ := by
  simp only [weightedFrameOp_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [real_inner_comm X (normEffect E m)]
  ring

theorem weightedFrameOp_inner_self {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X : HermitianMat (Fin d) ℂ) :
    ⟪X, weightedFrameOp E X⟫_ℝ = ∑ m : J, (effectVector E m).trace * (⟪normEffect E m, X⟫_ℝ) ^ 2 := by
  simp only [weightedFrameOp_apply, inner_sum, real_inner_smul_right,
    real_inner_comm X (normEffect E _)]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem weightedFrameOp_psd {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (X : HermitianMat (Fin d) ℂ) :
    0 ≤ ⟪X, weightedFrameOp E X⟫_ℝ := by
  rw [weightedFrameOp_inner_self]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (finitePOVM_effect_trace_nonneg E m) (sq_nonneg _)

theorem weightedFrameOp_id {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    weightedFrameOp E (idHerm d) = idHerm d := by
  rw [weightedFrameOp_eq_FAdj_Ftilde]
  have hterm : ∀ m : J, normPovmChannel E (idHerm d) m • effectVector E m = effectVector E m := by
    intro m
    by_cases htr : (effectVector E m).trace = 0
    · have h0 := finitePOVM_effect_eq_zero_of_trace_eq_zero E m htr
      simp [h0]
    · have h1 : normPovmChannel E (idHerm d) m = 1 := by
        change ⟪normEffect E m, idHerm d⟫_ℝ = 1
        rw [real_inner_comm, idHerm_inner, normEffect_trace_eq_one E m htr]
      rw [h1, one_smul]
  simp_rw [hterm]
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  exact E.effect_sum

/-- Informational completeness predicate for `E`: `povmChannel E` is injective (`ker F = {0}`). -/
def IsInfoComplete {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) : Prop :=
  Function.Injective (povmChannel E)

/-- **Eq. (4) Informational Completeness Equivalence**: `M` is injective (hence invertible on the
finite-dimensional space of Hermitian operators) if and only if `F` is informationally complete. -/
theorem weightedFrameOp_injective_iff_ic {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    Function.Injective (weightedFrameOp E) ↔ IsInfoComplete E := by
  rw [IsInfoComplete, ← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot]
  constructor
  · intro hM
    rw [Submodule.eq_bot_iff] at hM ⊢
    intro X hX
    apply hM
    rw [LinearMap.mem_ker, weightedFrameOp_eq_FtildeAdj_F]
    have hFX : ∀ m, povmChannel E X m = 0 := fun m => congr_fun (LinearMap.mem_ker.mp hX) m
    simp [hFX]
  · intro hF
    rw [Submodule.eq_bot_iff] at hF ⊢
    intro X hMX
    apply hF
    rw [LinearMap.mem_ker]
    have h0 : ⟪X, weightedFrameOp E X⟫_ℝ = 0 := by rw [LinearMap.mem_ker.mp hMX, inner_zero_right]
    rw [weightedFrameOp_inner_self] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
      mul_nonneg (finitePOVM_effect_trace_nonneg E m) (sq_nonneg _)).mp h0
    ext m
    change ⟪effectVector E m, X⟫_ℝ = 0
    by_cases htr : (effectVector E m).trace = 0
    · exact (inner_normEffect_zero_of_trace_zero E m htr X).1
    · have hm := hall m (Finset.mem_univ m)
      have hsq : ⟪normEffect E m, X⟫_ℝ ^ 2 = 0 := (mul_eq_zero.mp hm).resolve_left htr
      have hn0 : ⟪normEffect E m, X⟫_ℝ = 0 := sq_eq_zero_iff.mp hsq
      rw [← trace_smul_normEffect E m, real_inner_smul_left, hn0, mul_zero]

/-! ## Section 2: Optimal Weighted Left Inverse `G* = M⁻¹ F̃†` & Variance Optimality (SM Eqs. (S30)–(S34)) -/

/-- Under informational completeness, `weightedFrameOp E` is a linear automorphism of `Herm(ℂ^d)`. -/
def weightedFrameEquiv {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) :
    HermitianMat (Fin d) ℂ ≃ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  LinearEquiv.ofBijective (weightedFrameOp E)
    (LinearMap.injective_iff_surjective.mp ((weightedFrameOp_injective_iff_ic E).mpr hIC) |>
      fun hsurj => ⟨(weightedFrameOp_injective_iff_ic E).mpr hIC, hsurj⟩)

/-- The unique inverse `M⁻¹` of the weighted frame superoperator. -/
def weightedFrameInv {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  (weightedFrameEquiv E hIC).symm.toLinearMap

theorem weightedFrameOp_inv_right {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (X : HermitianMat (Fin d) ℂ) :
    weightedFrameOp E (weightedFrameInv E hIC X) = X :=
  (weightedFrameEquiv E hIC).apply_symm_apply X

theorem weightedFrameOp_inv_left {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (X : HermitianMat (Fin d) ℂ) :
    weightedFrameInv E hIC (weightedFrameOp E X) = X :=
  (weightedFrameEquiv E hIC).symm_apply_apply X

theorem weightedFrameInv_selfAdjoint {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (X Y : HermitianMat (Fin d) ℂ) :
    ⟪weightedFrameInv E hIC X, Y⟫_ℝ = ⟪X, weightedFrameInv E hIC Y⟫_ℝ := by
  calc
    ⟪weightedFrameInv E hIC X, Y⟫_ℝ
        = ⟪weightedFrameInv E hIC X, weightedFrameOp E (weightedFrameInv E hIC Y)⟫_ℝ := by
          rw [weightedFrameOp_inv_right]
    _ = ⟪weightedFrameOp E (weightedFrameInv E hIC X), weightedFrameInv E hIC Y⟫_ℝ :=
          (weightedFrameOp_selfAdjoint E _ _).symm
    _ = ⟪X, weightedFrameInv E hIC Y⟫_ℝ := by rw [weightedFrameOp_inv_right]

theorem weightedFrameInv_id {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) :
    weightedFrameInv E hIC (idHerm d) = idHerm d := by
  calc
    weightedFrameInv E hIC (idHerm d)
        = weightedFrameInv E hIC (weightedFrameOp E (idHerm d)) := by rw [weightedFrameOp_id]
    _ = idHerm d := weightedFrameOp_inv_left E hIC (idHerm d)

/-- **Eq. (4) & Eq. (S50)**: Single-shot optimal shadow operator `ρ̂_m = G*|m) = M⁻¹[F̃_m]`. -/
def optimalShadowOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (m : J) : HermitianMat (Fin d) ℂ :=
  weightedFrameInv E hIC (normEffect E m)

/-- **Eq. (4) & Eq. (S31)**: Optimal dual score vector `(w*| = ⟪O|G*`,
`w*_m = ⟪M⁻¹[O], F̃_m⟫ = ⟪O, ρ̂_m⟫`. -/
def optimalDualVec {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (O : HermitianMat (Fin d) ℂ) (m : J) : ℝ :=
  ⟪weightedFrameInv E hIC O, normEffect E m⟫_ℝ

theorem optimalDualVec_eq_shadow_inner {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (O : HermitianMat (Fin d) ℂ) (m : J) :
    optimalDualVec E hIC O m = ⟪O, optimalShadowOp E hIC m⟫_ℝ :=
  weightedFrameInv_selfAdjoint E hIC O (normEffect E m)

/-- **Eq. (S31) Dual Frame & Unbiasedness**: `(w*| F = ⟪O|`, i.e., `∑_m w*_m F_m = O`, and for
EVERY density operator `ρ`, the Born expectation of `w*_m` equals `Tr[O ρ]` and `𝔼[ρ̂_m] = ρ`. -/
theorem optimalDualVec_reconstruct_and_unbiased {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (O : HermitianMat (Fin d) ℂ) :
    (∑ m : J, optimalDualVec E hIC O m • effectVector E m) = O ∧
    ∀ (ρ : Operator d) (hρ : IsDensityOperator ρ),
      (povmRecordLaw E ρ hρ).expect (optimalDualVec E hIC O) = ⟪O, densityHerm ρ hρ⟫_ℝ ∧
      (∑ m : J, (povmRecordLaw E ρ hρ).prob m • optimalShadowOp E hIC m) = densityHerm ρ hρ := by
  have hrec : (∑ m : J, optimalDualVec E hIC O m • effectVector E m) = O := by
    have h1 := weightedFrameOp_eq_FAdj_Ftilde E (weightedFrameInv E hIC O)
    rw [weightedFrameOp_inv_right] at h1
    trans (∑ m : J, normPovmChannel E (weightedFrameInv E hIC O) m • effectVector E m)
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp [optimalDualVec, normPovmChannel, real_inner_comm]
    · exact h1.symm
  refine ⟨hrec, fun ρ hρ => ?_⟩
  have hprob : ∀ m : J, (povmRecordLaw E ρ hρ).prob m = ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ := by
    intro m
    rw [HermitianMat.inner_eq_re_trace]
    rfl
  have hexp : (povmRecordLaw E ρ hρ).expect (optimalDualVec E hIC O) = ⟪O, densityHerm ρ hρ⟫_ℝ := by
    simp only [FinDist.expect]
    calc
      ∑ m : J, (povmRecordLaw E ρ hρ).prob m * optimalDualVec E hIC O m
          = ∑ m : J, optimalDualVec E hIC O m * ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ :=
            Finset.sum_congr rfl fun m _ => by rw [hprob m, mul_comm]
      _ = ⟪∑ m : J, optimalDualVec E hIC O m • effectVector E m, densityHerm ρ hρ⟫_ℝ := by
            simp [sum_inner]
      _ = ⟪O, densityHerm ρ hρ⟫_ℝ := by rw [hrec]
  have hshad : (∑ m : J, (povmRecordLaw E ρ hρ).prob m • optimalShadowOp E hIC m) = densityHerm ρ hρ := by
    have h1 : (∑ m : J, (povmRecordLaw E ρ hρ).prob m • normEffect E m) =
        weightedFrameOp E (densityHerm ρ hρ) := by
      rw [weightedFrameOp_eq_FtildeAdj_F]
      refine Finset.sum_congr rfl fun m _ => by rw [hprob m]; rfl
    calc
      ∑ m : J, (povmRecordLaw E ρ hρ).prob m • optimalShadowOp E hIC m
          = weightedFrameInv E hIC (∑ m : J, (povmRecordLaw E ρ hρ).prob m • normEffect E m) := by
            simp [optimalShadowOp, map_sum, map_smul]
      _ = weightedFrameInv E hIC (weightedFrameOp E (densityHerm ρ hρ)) := by rw [h1]
      _ = densityHerm ρ hρ := weightedFrameOp_inv_left E hIC (densityHerm ρ hρ)
  exact ⟨hexp, hshad⟩

/-- **Eq. (S30)**: Average-input second-moment functional
`Δ[w] = (1 / d_S) ∑_m w_m² Tr[F_m] = ∑_m P(m | I/d_S) w_m²`. -/
def avgInputSecondMoment {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (w : J → ℝ) : ℝ :=
  (1 / (d : ℝ)) * ∑ m : J, (w m) ^ 2 * (effectVector E m).trace

theorem avgInputSecondMoment_nonneg {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (w : J → ℝ) :
    0 ≤ avgInputSecondMoment E w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
    mul_nonneg (sq_nonneg _) (finitePOVM_effect_trace_nonneg E m))

theorem avgInputSecondMoment_eq_zero_iff {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (w : J → ℝ) :
    avgInputSecondMoment E w = 0 ↔ ∀ m : J, 0 < (effectVector E m).trace → w m = 0 := by
  have hd_pos : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  rw [avgInputSecondMoment, mul_eq_zero, or_iff_right hd_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ =>
      mul_nonneg (sq_nonneg _) (finitePOVM_effect_trace_nonneg E m))]
  constructor
  · intro h m hpos
    have hm := h m (Finset.mem_univ m)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_right hpos.ne')
  · intro h m _
    by_cases htr : (effectVector E m).trace = 0
    · simp [htr]
    · have hpos : 0 < (effectVector E m).trace :=
        lt_of_le_of_ne (finitePOVM_effect_trace_nonneg E m) (Ne.symm htr)
      simp [h m hpos]

/-- **Eqs. (S32)–(S34) Optimality of the Weighted Inverse Map `G* = M⁻¹ F̃†`**:
For EVERY informationally complete POVM `E`, EVERY observable `O`, and EVERY unbiased linear
estimator `w` (`∑_m w_m F_m = O`):
1. Exact Pythagorean identity `Δ[w] = Δ[w*] + Δ[w - w*]` (Eqs. (S32)–(S33));
2. Global optimality `Δ[w*] ≤ Δ[w]`, with equality iff `w` agrees with `w*` on every nonzero effect;
3. Closed-form global minimum `Δ[w*] = (1 / d_S) ⟪O, M⁻¹(O)⟫` (Eq. (S34)). -/
theorem optimalDualVec_minimizes_avg_second_moment {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (hIC : IsInfoComplete E) (O : HermitianMat (Fin d) ℂ) :
    avgInputSecondMoment E (optimalDualVec E hIC O) =
      (1 / (d : ℝ)) * ⟪O, weightedFrameInv E hIC O⟫_ℝ ∧
    ∀ w : J → ℝ, (∑ m : J, w m • effectVector E m) = O →
      avgInputSecondMoment E w =
        avgInputSecondMoment E (optimalDualVec E hIC O) +
          avgInputSecondMoment E (fun m => w m - optimalDualVec E hIC O m) ∧
      avgInputSecondMoment E (optimalDualVec E hIC O) ≤ avgInputSecondMoment E w ∧
      (avgInputSecondMoment E w = avgInputSecondMoment E (optimalDualVec E hIC O) ↔
        ∀ m : J, 0 < (effectVector E m).trace → w m = optimalDualVec E hIC O m) := by
  let wstar := optimalDualVec E hIC O
  have hval : avgInputSecondMoment E wstar = (1 / (d : ℝ)) * ⟪O, weightedFrameInv E hIC O⟫_ℝ := by
    rw [avgInputSecondMoment]
    congr 1
    have hinner := weightedFrameOp_inner_self E (weightedFrameInv E hIC O)
    rw [weightedFrameOp_inv_right, real_inner_comm] at hinner
    rw [hinner]
    refine Finset.sum_congr rfl fun m _ => by
      simp only [wstar, optimalDualVec, real_inner_comm (normEffect E m)]
      ring
  refine ⟨hval, fun w hw => ?_⟩
  let b : J → ℝ := fun m => w m - wstar m
  have hb0 : (∑ m : J, b m • effectVector E m) = 0 := by
    have hrec := (optimalDualVec_reconstruct_and_unbiased E hIC O).1
    simp only [b, wstar, sub_smul, Finset.sum_sub_distrib, hw, hrec, sub_self]
  have hcross : (∑ m : J, (effectVector E m).trace * wstar m * b m) = 0 := by
    have hterm : ∀ m : J,
        (effectVector E m).trace * wstar m * b m =
          ⟪weightedFrameInv E hIC O, b m • effectVector E m⟫_ℝ := by
      intro m
      conv_rhs => rw [real_inner_smul_right, ← trace_smul_normEffect E m, real_inner_smul_right]
      simp only [wstar, optimalDualVec]; ring
    simp_rw [hterm, ← inner_sum, hb0, inner_zero_right]
  have hpyth : avgInputSecondMoment E w =
      avgInputSecondMoment E wstar + avgInputSecondMoment E b := by
    simp only [avgInputSecondMoment, ← mul_add]
    congr 1
    have hexp : ∀ m : J,
        (w m) ^ 2 * (effectVector E m).trace =
          (wstar m) ^ 2 * (effectVector E m).trace +
            (b m) ^ 2 * (effectVector E m).trace +
            2 * ((effectVector E m).trace * wstar m * b m) := by
      intro m
      have hwb : w m = wstar m + b m := by simp [b]
      rw [hwb]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hle : avgInputSecondMoment E wstar ≤ avgInputSecondMoment E w := by
    rw [hpyth]; linarith [avgInputSecondMoment_nonneg E b]
  have heq_iff : avgInputSecondMoment E w = avgInputSecondMoment E wstar ↔
      ∀ m : J, 0 < (effectVector E m).trace → w m = wstar m := by
    rw [hpyth, add_eq_left, avgInputSecondMoment_eq_zero_iff hd E b]
    exact forall₂_congr fun m _ => sub_eq_zero
  exact ⟨hpyth, hle, heq_iff⟩

/-! ## Section 3: Universal 2-Design Formula Eq. (5) & Moment-Channel Correspondence Eq. (S39) -/

/-- Universal 2-design frame superoperator `M_Haar(X) = (X + Tr[X] I) / (d + 1)`. -/
def twoDesignFrameOp (d : ℕ) : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  ((1 : ℝ) / ((d : ℝ) + 1)) • (LinearMap.id + outerMap (idHerm d))

/-- **Eq. (5)**: Universal 2-design inverse superoperator `M_Haar⁻¹(O) = (d + 1) O - Tr[O] I`. -/
def twoDesignFrameInv (d : ℕ) : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  (((d : ℝ) + 1) • LinearMap.id) - outerMap (idHerm d)

theorem twoDesignFrameOp_apply (d : ℕ) (X : HermitianMat (Fin d) ℂ) :
    twoDesignFrameOp d X = ((1 : ℝ) / ((d : ℝ) + 1)) • (X + X.trace • idHerm d) := by
  simp [twoDesignFrameOp, outerMap_apply, idHerm_inner]

theorem twoDesignFrameInv_apply (d : ℕ) (O : HermitianMat (Fin d) ℂ) :
    twoDesignFrameInv d O = ((d : ℝ) + 1) • O - O.trace • idHerm d := by
  simp [twoDesignFrameInv, outerMap_apply, idHerm_inner]

theorem twoDesignFrame_inv_left {d : ℕ} (O : HermitianMat (Fin d) ℂ) :
    twoDesignFrameInv d (twoDesignFrameOp d O) = O := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [twoDesignFrameOp_apply, twoDesignFrameInv_apply]
  have htr : (((1 : ℝ) / ((d : ℝ) + 1)) • (O + O.trace • idHerm d)).trace = O.trace := by
    rw [HermitianMat.trace_smul, HermitianMat.trace_add, HermitianMat.trace_smul]
    have hid : (idHerm d).trace = (d : ℝ) := by
      rw [HermitianMat.trace_eq_re_trace]; simp [idHerm]
    rw [hid]; field_simp [hd1]; ring
  rw [htr, smul_smul, mul_one_div_cancel hd1, one_smul, add_sub_cancel_right]

theorem twoDesignFrame_inv_right {d : ℕ} (O : HermitianMat (Fin d) ℂ) :
    twoDesignFrameOp d (twoDesignFrameInv d O) = O := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [twoDesignFrameInv_apply, twoDesignFrameOp_apply]
  have htr : (((d : ℝ) + 1) • O - O.trace • idHerm d).trace = O.trace := by
    rw [HermitianMat.trace_sub, HermitianMat.trace_smul, HermitianMat.trace_smul]
    have hid : (idHerm d).trace = (d : ℝ) := by
      rw [HermitianMat.trace_eq_re_trace]; simp [idHerm]
    rw [hid]; ring
  rw [htr, sub_add_cancel, smul_smul, one_div_mul_cancel hd1, one_smul]

theorem twoDesignFrameInv_selfAdjoint {d : ℕ} (A B : HermitianMat (Fin d) ℂ) :
    ⟪twoDesignFrameInv d A, B⟫_ℝ = ⟪A, twoDesignFrameInv d B⟫_ℝ := by
  simp only [twoDesignFrameInv_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, idHerm_inner, real_inner_comm (idHerm d)]
  ring

theorem twoDesignFrameInv_id (d : ℕ) : twoDesignFrameInv d (idHerm d) = idHerm d := by
  rw [twoDesignFrameInv_apply]
  have hid : (idHerm d).trace = (d : ℝ) := by
    rw [HermitianMat.trace_eq_re_trace]; simp [idHerm]
  rw [hid, ← sub_smul]; simp

/-- **Eq. (5) Universal 2-Design Inversion**: Whenever a rank-1 POVM `(E, R)` forms a weighted
complex projective 2-design (`1 ≤ d`), its weighted frame superoperator equals `twoDesignFrameOp d`,
`E` is automatically informationally complete, and `M⁻¹(O) = (d + 1) O - Tr[O] I`. -/
theorem weighted2Design_frameOp_and_inv {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h2 : IsWeighted2Design R) :
    weightedFrameOp E = twoDesignFrameOp d ∧
    ∃ hIC : IsInfoComplete E, weightedFrameInv E hIC = twoDesignFrameInv d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have htight := (tightRankOne_iff_weighted2Design hd R).mpr h2
  have hcf := canonFrame_eq_dim_smul_weightedFrameOp hd E
  have hM : weightedFrameOp E = twoDesignFrameOp d := by
    apply LinearMap.ext; intro X
    have h1 : (d : ℝ) • weightedFrameOp E X = (d : ℝ) • twoDesignFrameOp d X := by
      calc
        (d : ℝ) • weightedFrameOp E X = canonFrame E X := by rw [hcf]; rfl
        _ = ((d : ℝ) / ((d : ℝ) + 1)) • (outerMap (idHerm d) X + X) := by
              rw [htight]; simp [LinearMap.smul_apply]
        _ = (d : ℝ) • twoDesignFrameOp d X := by
              simp only [twoDesignFrameOp, LinearMap.smul_apply, LinearMap.add_apply,
                LinearMap.id_apply, smul_smul, add_comm]
              congr 1; ring
    exact smul_right_injective (HermitianMat (Fin d) ℂ) hd0 h1
  have hIC : IsInfoComplete E := by
    rw [← weightedFrameOp_injective_iff_ic, hM]
    intro X Y hXY
    have := congrArg (twoDesignFrameInv d) hXY
    simpa [twoDesignFrame_inv_left] using this
  refine ⟨hM, hIC, ?_⟩
  apply LinearMap.ext; intro X
  apply (weightedFrameOp_injective_iff_ic E).mpr hIC
  rw [weightedFrameOp_inv_right, hM, twoDesignFrame_inv_right]

/-- **Eq. (2)**: The `k`-th tomographic moment operator on `(Fin k → Fin d)` (the `k`-fold tensor
space `(\mathbb{C}^d)^{\otimes k}`):
`E^{(k)} = (1 / d) ∑_m Tr[F_m] F̃_m^{\otimes k}`. -/
def tomographicMomentOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (k : ℕ) :
    Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  (((1 / (d : ℝ) : ℝ) : ℂ)) •
    ∑ m : J, ((effectVector E m).trace : ℂ) •
      Matrix.of fun r c => ∏ l : Fin k, (normEffect E m).mat (r l) (c l)

/-- Exact second tomographic moment `E^{(2)} = (1/d) ∑_m Tr[F_m] (F̃_m ⊗ F̃_m)` on `Fin d × Fin d`. -/
def secondTomographicMoment {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((1 / (d : ℝ) : ℝ) : ℂ)) •
    ∑ m : J, ((effectVector E m).trace : ℂ) • ((normEffect E m).mat ⊗ₖ (normEffect E m).mat)

/-- **Eq. (S39) Moment–Channel Correspondence**: For ANY `FinitePOVM E` (`1 ≤ d`) and any
Hermitian `A, B`, `⟪A, M(B)⟫ = d · Re Tr[(A ⊗ B) E^{(2)}]`. -/
theorem secondTomographicMoment_eq_weightedFrameOp {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (A B : HermitianMat (Fin d) ℂ) :
    ⟪A, weightedFrameOp E B⟫_ℝ =
      (d : ℝ) * (((A.mat ⊗ₖ B.mat) * secondTomographicMoment E).trace).re := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have htr : ((A.mat ⊗ₖ B.mat) * secondTomographicMoment E).trace =
      ((1 / (d : ℝ) : ℝ) : ℂ) *
        ∑ m : J, ((effectVector E m).trace : ℂ) *
          ((A.mat * (normEffect E m).mat).trace * (B.mat * (normEffect E m).mat).trace) := by
    simp only [secondTomographicMoment, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  rw [htr, Complex.re_ofReal_mul, ← mul_assoc, mul_one_div_cancel hd0, one_mul, Complex.re_sum]
  simp only [weightedFrameOp_apply, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_ofReal_mul]
  have hA : (A.mat * (normEffect E m).mat).trace = (⟪A, normEffect E m⟫_ℝ : ℂ) := by
    have hre := HermitianMat.inner_eq_re_trace A (normEffect E m)
    have hH : (A.mat * (normEffect E m).mat).trace.im = 0 := by
      have hconj : star (A.mat * (normEffect E m).mat).trace = (A.mat * (normEffect E m).mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.H.eq, (normEffect E m).H.eq,
          Matrix.trace_mul_comm]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    apply Complex.ext
    · simpa [Complex.ofReal_re] using hre.symm
    · simpa [Complex.ofReal_im] using hH
  have hB : (B.mat * (normEffect E m).mat).trace = (⟪normEffect E m, B⟫_ℝ : ℂ) := by
    have hre := HermitianMat.inner_eq_re_trace (normEffect E m) B
    rw [Matrix.trace_mul_comm] at hre
    have hH : (B.mat * (normEffect E m).mat).trace.im = 0 := by
      have hconj : star (B.mat * (normEffect E m).mat).trace = (B.mat * (normEffect E m).mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, B.H.eq, (normEffect E m).H.eq,
          Matrix.trace_mul_comm]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    apply Complex.ext
    · simpa [Complex.ofReal_re] using hre.symm
    · simpa [Complex.ofReal_im] using hH
  rw [hA, hB, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! ## Section 4: Recorded Mixtures of Predetermined Unitaries (`c004`, SM Eqs. (S25)–(S26)) -/

/-- **Eq. (S25)**: Joint POVM `F_{m,c} = p_c F_{m | U_c}` for a recorded random choice of
predetermined joint unitary `U_c` sampled with probability `p_c` (`c : C`). -/
def mixedAncillaPOVM {C : Type} [Fintype C] {dS dA : ℕ} (hd : 1 ≤ dS)
    (p : FinDist C) (U : C → Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) :
    FinitePOVM (C × (Fin dS × Fin dA)) dS where
  effect cm := ((p.prob cm.1 : ℝ) : ℂ) • compressedReadout (U cm.1) seed cm.2
  effect_sum := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c : C,
        (∑ m : Fin dS × Fin dA, ((p.prob c : ℝ) : ℂ) • compressedReadout (U c) seed m) =
          ((p.prob c : ℝ) : ℂ) • (1 : Operator dS) := by
      intro c
      rw [← Finset.smul_sum, compressed_readout_sum]
    simp_rw [hinner, ← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_one, Complex.ofReal_one, one_smul]
  weight cm := p.prob cm.1
  weight_nonneg cm := p.nonneg cm.1
  factor cm := ancillaFactorMat hd (U cm.1) seed cm.2
  effect_eq_factor cm := by
    rw [ancillaFactorMat_conjTranspose_mul]

/-- Exact Born probability law for the recorded-mixture protocol:
`P(c, m | ρ) = p_c · P(m | ρ, U_c)`. -/
theorem mixedAncillaPOVM_born_prob {C : Type} [Fintype C] {dS dA : ℕ} (hd : 1 ≤ dS)
    (p : FinDist C) (U : C → Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA)
    (ρ : Operator dS) (hρ : IsDensityOperator ρ) (c : C) (m : Fin dS × Fin dA) :
    (povmRecordLaw (mixedAncillaPOVM hd p U seed) ρ hρ).prob (c, m) =
      p.prob c * (povmRecordLaw (ancillaFinitePOVM hd (U c) seed) ρ hρ).prob m := by
  change ((((p.prob c : ℝ) : ℂ) • compressedReadout (U c) seed m) * ρ).trace.re =
    p.prob c * (compressedReadout (U c) seed m * ρ).trace.re
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Normalized effect of `mixedAncillaPOVM` is independent of `p_c > 0`, equaling the conditional
normalized effect for `U_c`. -/
theorem mixedAncillaPOVM_normEffect {C : Type} [Fintype C] {dS dA : ℕ} (hd : 1 ≤ dS)
    (p : FinDist C) (U : C → Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA)
    (c : C) (hp : p.prob c ≠ 0) (m : Fin dS × Fin dA) :
    normEffect (mixedAncillaPOVM hd p U seed) (c, m) =
      normEffect (ancillaFinitePOVM hd (U c) seed) m := by
  have hvec : effectVector (mixedAncillaPOVM hd p U seed) (c, m) =
      p.prob c • effectVector (ancillaFinitePOVM hd (U c) seed) m := by
    apply HermitianMat.ext
    change (((p.prob c : ℝ) : ℂ) • compressedReadout (U c) seed m) =
      p.prob c • compressedReadout (U c) seed m
    ext i j
    simp [Complex.real_smul]
  rw [normEffect, normEffect, hvec, HermitianMat.trace_smul, smul_smul, mul_inv]
  congr 1
  rw [mul_comm (p.prob c)⁻¹, mul_assoc, inv_mul_cancel₀ hp, mul_one]

/-- **Eq. (S26) Convexity of All `k`-th Tomographic Moments**:
For EVERY `k ≥ 1`, the `k`-th tomographic moment of the recorded unitary mixture equals the
`p`-weighted convex combination `E_full^{(k)} = ∑_c p_c E^{(k)}[F_{·|U_c}]`. -/
theorem mixedAncillaPOVM_moment_eq_convex {C : Type} [Fintype C] {dS dA : ℕ} (hd : 1 ≤ dS)
    (p : FinDist C) (U : C → Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) (k : ℕ) :
    tomographicMomentOp (mixedAncillaPOVM hd p U seed) k =
      ∑ c : C, ((p.prob c : ℝ) : ℂ) • tomographicMomentOp (ancillaFinitePOVM hd (U c) seed) k := by
  simp only [tomographicMomentOp]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hp : p.prob c = 0
  · have htr0 : ∀ m : Fin dS × Fin dA,
        (effectVector (mixedAncillaPOVM hd p U seed) (c, m)).trace = 0 := by
      intro m
      rw [HermitianMat.trace_eq_re_trace]
      change (((p.prob c : ℝ) : ℂ) • compressedReadout (U c) seed m).trace.re = 0
      simp [hp]
    simp [hp, htr0]
  · rw [smul_comm, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have htr : (effectVector (mixedAncillaPOVM hd p U seed) (c, m)).trace =
        p.prob c * (effectVector (ancillaFinitePOVM hd (U c) seed) m).trace := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
      change (((p.prob c : ℝ) : ℂ) • compressedReadout (U c) seed m).trace.re =
        p.prob c * (compressedReadout (U c) seed m).trace.re
      rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [htr, mixedAncillaPOVM_normEffect hd p U seed c hp m, Complex.ofReal_mul]
    simp only [smul_smul]

/-- The weighted frame superoperator of a recorded unitary mixture is the exact convex combination
of the individual unitary frame superoperators. -/
theorem mixedAncillaPOVM_frameOp_eq_convex {C : Type} [Fintype C] {dS dA : ℕ} (hd : 1 ≤ dS)
    (p : FinDist C) (U : C → Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA) :
    weightedFrameOp (mixedAncillaPOVM hd p U seed) =
      ∑ c : C, p.prob c • weightedFrameOp (ancillaFinitePOVM hd (U c) seed) := by
  apply LinearMap.ext; intro X
  simp only [weightedFrameOp_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hp : p.prob c = 0
  · have htr0 : ∀ m : Fin dS × Fin dA,
        (effectVector (mixedAncillaPOVM hd p U seed) (c, m)).trace = 0 := by
      intro m
      rw [HermitianMat.trace_eq_re_trace]
      change (((p.prob c : ℝ) : ℂ) • compressedReadout (U c) seed m).trace.re = 0
      simp [hp]
    simp [hp, htr0]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have htr : (effectVector (mixedAncillaPOVM hd p U seed) (c, m)).trace =
        p.prob c * (effectVector (ancillaFinitePOVM hd (U c) seed) m).trace := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
      change (((p.prob c : ℝ) : ℂ) • compressedReadout (U c) seed m).trace.re =
        p.prob c * (compressedReadout (U c) seed m).trace.re
      rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [htr, mixedAncillaPOVM_normEffect hd p U seed c hp m, mul_smul]

/-- **SM p. 7 Triangle-Inequality Contraction**: For ANY seminorm / distance function `dist`
(such as trace distance `Δ^{(k)} = (1/2)‖·‖_1` or Hilbert–Schmidt norm) obeying subadditivity and
nonnegative homogeneity, a convex mixture of moments deviates from a target `E_target` by at most
the `p`-weighted average of individual deviations. -/
theorem convex_mixture_distance_le {C : Type} [Fintype C] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : FinDist C) (E : C → V) (Etarget : V) (N : V → ℝ)
    (hN_zero : N 0 = 0)
    (hN_add : ∀ x y, N (x + y) ≤ N x + N y)
    (hN_smul : ∀ (r : ℝ) (x : V), 0 ≤ r → N (r • x) = r * N x) :
    N ((∑ c : C, p.prob c • E c) - Etarget) ≤ ∑ c : C, p.prob c * N (E c - Etarget) := by
  have hrew : (∑ c : C, p.prob c • E c) - Etarget =
      ∑ c : C, p.prob c • (E c - Etarget) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, p.sum_one, one_smul]
  rw [hrew]
  have hsub : ∀ (s : Finset C) (f : C → V), N (∑ c ∈ s, f c) ≤ ∑ c ∈ s, N (f c) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hN_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hN_add _ _).trans (add_le_add le_rfl ih)
  calc
    N (∑ c : C, p.prob c • (E c - Etarget))
        ≤ ∑ c : C, N (p.prob c • (E c - Etarget)) := hsub Finset.univ _
    _ = ∑ c : C, p.prob c * N (E c - Etarget) :=
        Finset.sum_congr rfl fun c _ => hN_smul (p.prob c) _ (p.nonneg c)

/-! ## Section 5: Abelian Symmetry Charge-Sector Decomposition (SM Eqs. (S27)–(S28), Fig. S4) -/

/-- Orthogonal projector `P_q` onto the system charge sector `q` of an Abelian charge assignment
`qS : Fin dS → Q`. -/
def sectorProj {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q) : Operator dS :=
  Matrix.diagonal fun s => if qS s = q then (1 : ℂ) else 0

/-- Dimension `d_q = Tr[P_q]` of system charge sector `q`. -/
def sectorDim {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q) : ℕ :=
  (Finset.univ.filter fun s : Fin dS => qS s = q).card

theorem sectorProj_isHermitian {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q) :
    (sectorProj qS q).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, sectorProj, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

/-- Packaged Hermitian charge-sector projector `P_q`. -/
def sectorProjHerm {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q) :
    HermitianMat (Fin dS) ℂ :=
  ⟨sectorProj qS q, sectorProj_isHermitian qS q⟩

theorem sectorProj_mul_self {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q) :
    sectorProj qS q * sectorProj qS q = sectorProj qS q := by
  simp only [sectorProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext s; split_ifs <;> simp

theorem sectorProj_mul_eq_zero {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q)
    {q q' : Q} (hne : q ≠ q') :
    sectorProj qS q * sectorProj qS q' = 0 := by
  simp only [sectorProj, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs with h1 h2 h3
  · exact absurd (h2.symm.trans h3) hne
  all_goals simp

theorem sectorProj_sum_eq_one {dS : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (qS : Fin dS → Q) :
    (∑ q : Q, sectorProj qS q) = (1 : Operator dS) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [sectorProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [Finset.sum_eq_single (qS i)]
    · simp
    · intro q _ hq; simp [Ne.symm hq]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [hij]

theorem sectorProj_trace {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q) :
    (sectorProj qS q).trace = (sectorDim qS q : ℂ) := by
  simp [sectorProj, Matrix.trace_diagonal, sectorDim, Finset.sum_boole]

theorem sectorProjHerm_trace {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q) :
    (sectorProjHerm qS q).trace = (sectorDim qS q : ℝ) := by
  rw [HermitianMat.trace_eq_re_trace]
  change (sectorProj qS q).trace.re = (sectorDim qS q : ℝ)
  rw [sectorProj_trace]; simp

/-- A joint unitary `U` on `Fin dS × Fin dA` preserves the additive Abelian charge `qS s + qA a`
if it has zero matrix elements between distinct total-charge sectors (`P_q U P_{q'} = 0`). -/
def IsChargePreserving {dS dA : ℕ} {Q : Type} [AddCommGroup Q]
    (qS : Fin dS → Q) (qA : Fin dA → Q)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) : Prop :=
  ∀ x y : Fin dS × Fin dA, qS x.1 + qA x.2 ≠ qS y.1 + qA y.2 →
    (U : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ) x y = 0

/-- Required system charge `q(m) = q_tot(m) - q_A(seed)` associated with outcome `m = (s', a')`
when the ancilla is initialized in computational basis state `seed` (SM p. 8). -/
def outcomeCharge {dS dA : ℕ} {Q : Type} [AddCommGroup Q]
    (qS : Fin dS → Q) (qA : Fin dA → Q) (seed : Fin dA) (m : Fin dS × Fin dA) : Q :=
  qS m.1 + qA m.2 - qA seed

/-- **SM p. 8 Sector Support of Compressed Effects**: For ANY charge-preserving unitary `U` and
definite-charge ancilla `seed`, each compressed effect `F_m` is supported exclusively inside
charge sector `q(m) = q_S(m.1) + q_A(m.2) - q_A(seed)`:
`P_{q(m)} F_m P_{q(m)} = F_m`, and `P_q F_m P_{q'} = 0` unless `q = q(m) ∧ q' = q(m)`. -/
theorem chargePreserving_compressedReadout_sector {dS dA : ℕ} {Q : Type} [AddCommGroup Q]
    [DecidableEq Q] (qS : Fin dS → Q) (qA : Fin dA → Q)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (hU : IsChargePreserving qS qA U)
    (seed : Fin dA) (m : Fin dS × Fin dA) :
    sectorProj qS (outcomeCharge qS qA seed m) * compressedReadout U seed m *
        sectorProj qS (outcomeCharge qS qA seed m) = compressedReadout U seed m ∧
    ∀ q q' : Q, (q ≠ outcomeCharge qS qA seed m ∨ q' ≠ outcomeCharge qS qA seed m) →
      sectorProj qS q * compressedReadout U seed m * sectorProj qS q' = 0 := by
  have hrow : ∀ s : Fin dS, qS s ≠ outcomeCharge qS qA seed m →
      readoutEmbedding U seed m s = 0 := by
    intro s hs
    let Umat : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ := U
    change (Umat * ancillaEmbedding (S := Fin dS) seed) m s = 0
    rw [Matrix.mul_apply]
    simp only [ancillaEmbedding, Matrix.of_apply]
    rw [Finset.sum_eq_single (s, seed)]
    · simp only [ite_true, mul_one]
      apply hU m (s, seed)
      intro heq
      apply hs
      simp only [outcomeCharge]
      exact eq_sub_of_add_eq heq.symm
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hF_zero : ∀ i j : Fin dS,
      (qS i ≠ outcomeCharge qS qA seed m ∨ qS j ≠ outcomeCharge qS qA seed m) →
      compressedReadout U seed m i j = 0 := by
    intro i j hij
    rw [compressed_readout_outer, Matrix.vecMulVec_apply, outcomeVector]
    rcases hij with hi | hj
    · rw [hrow i hi]; simp
    · rw [hrow j hj]; simp
  have hself : sectorProj qS (outcomeCharge qS qA seed m) * compressedReadout U seed m *
      sectorProj qS (outcomeCharge qS qA seed m) = compressedReadout U seed m := by
    ext i j
    simp only [sectorProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : qS i = outcomeCharge qS qA seed m
    · by_cases hj : qS j = outcomeCharge qS qA seed m
      · simp [hi, hj]
      · simp [hi, hj, hF_zero i j (Or.inr hj)]
    · simp [hi, hF_zero i j (Or.inl hi)]
  refine ⟨hself, fun q q' hqq' => ?_⟩
  rcases hqq' with hq | hq'
  · calc
      sectorProj qS q * compressedReadout U seed m * sectorProj qS q'
          = (sectorProj qS q * sectorProj qS (outcomeCharge qS qA seed m)) *
              compressedReadout U seed m *
              (sectorProj qS (outcomeCharge qS qA seed m) * sectorProj qS q') := by
            conv_lhs => rw [← hself]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [sectorProj_mul_eq_zero qS hq]; simp
  · calc
      sectorProj qS q * compressedReadout U seed m * sectorProj qS q'
          = (sectorProj qS q * sectorProj qS (outcomeCharge qS qA seed m)) *
              compressedReadout U seed m *
              (sectorProj qS (outcomeCharge qS qA seed m) * sectorProj qS q') := by
            conv_lhs => rw [← hself]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [sectorProj_mul_eq_zero qS (Ne.symm hq')]; simp

/-- **SM p. 8 Sector Completeness**: Summing `F_m` over all outcomes with `q(m) = q` yields the
exact charge-sector projector `P_q`, and their tomographic weights sum to `d_q / d_S`. -/
theorem chargePreserving_sector_completeness {dS dA : ℕ} {Q : Type} [AddCommGroup Q]
    [DecidableEq Q] (qS : Fin dS → Q) (qA : Fin dA → Q)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (hU : IsChargePreserving qS qA U)
    (seed : Fin dA) (q : Q) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin dS × Fin dA => outcomeCharge qS qA seed m = q),
        compressedReadout U seed m) = sectorProj qS q ∧
    (∑ m ∈ Finset.univ.filter (fun m : Fin dS × Fin dA => outcomeCharge qS qA seed m = q),
        tomographicWeight U seed m) = (sectorDim qS q : ℝ) / (dS : ℝ) := by
  have hsum : (∑ m ∈ Finset.univ.filter (fun m => outcomeCharge qS qA seed m = q),
      compressedReadout U seed m) = sectorProj qS q := by
    have h1 : sectorProj qS q =
        ∑ m : Fin dS × Fin dA, sectorProj qS q * compressedReadout U seed m * sectorProj qS q := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, compressed_readout_sum, Matrix.mul_one,
        sectorProj_mul_self]
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsec := chargePreserving_compressedReadout_sector qS qA U hU seed m
    by_cases hmq : outcomeCharge qS qA seed m = q
    · subst hmq; simp [hsec.1]
    · simp [hmq, hsec.2 q q (Or.inl (Ne.symm hmq))]
  refine ⟨hsum, ?_⟩
  have htr : (∑ m ∈ Finset.univ.filter (fun m => outcomeCharge qS qA seed m = q),
      (compressedEffect U seed m).trace) = (sectorDim qS q : ℝ) := by
    have hC : (∑ m ∈ Finset.univ.filter (fun m => outcomeCharge qS qA seed m = q),
        (compressedReadout U seed m).trace) = (sectorDim qS q : ℂ) := by
      rw [← Matrix.trace_sum, hsum, sectorProj_trace]
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    have hterm : ∀ i : Fin dS × Fin dA,
        (compressedEffect U seed i).trace = (compressedReadout U seed i).trace.re := fun i =>
      HermitianMat.trace_eq_re_trace (compressedEffect U seed i)
    simp_rw [hterm]
    simpa using hre
  simp only [tomographicWeight, Fintype.card_fin, ← Finset.sum_div, htr]

/-- Sector projection superoperator `Π_q(X) = P_q X P_q` on Hermitian matrices. -/
def sectorProjectOp {dS : ℕ} {Q : Type} [DecidableEq Q] (qS : Fin dS → Q) (q : Q)
    (X : HermitianMat (Fin dS) ℂ) : HermitianMat (Fin dS) ℂ :=
  ⟨sectorProj qS q * X.mat * sectorProj qS q, by
    change (sectorProj qS q * X.mat * sectorProj qS q)ᴴ = sectorProj qS q * X.mat * sectorProj qS q
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (sectorProj_isHermitian qS q).eq, X.H.eq, Matrix.mul_assoc]⟩

/-- Predicate for a charge-diagonal operator `X = ∑_q P_q X P_q` (Eq. (S27)). -/
def IsChargeDiagonal {dS : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (qS : Fin dS → Q) (X : HermitianMat (Fin dS) ℂ) : Prop :=
  (∑ q : Q, sectorProjectOp qS q X) = X

/-- **SM Eq. (S28)**: Charge-sector 2-design superoperator
`M_q(O_q) = (O_q + Tr[O_q] P_q) / (d_q + 1)` and its block inverse
`M_q⁻¹(O_q) = (d_q + 1) O_q - Tr[O_q] P_q`, summed over all charge sectors `q`. -/
def blockDiagTwoDesignOp {dS : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (qS : Fin dS → Q) (X : HermitianMat (Fin dS) ℂ) : HermitianMat (Fin dS) ℂ :=
  ∑ q : Q, ((1 : ℝ) / ((sectorDim qS q : ℝ) + 1)) •
    (sectorProjectOp qS q X + (sectorProjectOp qS q X).trace • sectorProjHerm qS q)

def blockDiagTwoDesignInv {dS : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (qS : Fin dS → Q) (X : HermitianMat (Fin dS) ℂ) : HermitianMat (Fin dS) ℂ :=
  ∑ q : Q, (((sectorDim qS q : ℝ) + 1) • sectorProjectOp qS q X -
    (sectorProjectOp qS q X).trace • sectorProjHerm qS q)

theorem sectorProjectOp_idem_and_orth {dS : ℕ} {Q : Type} [DecidableEq Q]
    (qS : Fin dS → Q) (q q' : Q) (X : HermitianMat (Fin dS) ℂ) :
    sectorProjectOp qS q (sectorProjectOp qS q' X) =
      if q = q' then sectorProjectOp qS q X else 0 := by
  by_cases h : q = q'
  · subst h
    simp only [ite_true]
    apply HermitianMat.ext
    change sectorProj qS q * (sectorProj qS q * X.mat * sectorProj qS q) * sectorProj qS q =
      sectorProj qS q * X.mat * sectorProj qS q
    calc
      sectorProj qS q * (sectorProj qS q * X.mat * sectorProj qS q) * sectorProj qS q
          = (sectorProj qS q * sectorProj qS q) * X.mat * (sectorProj qS q * sectorProj qS q) := by
            simp only [Matrix.mul_assoc]
      _ = sectorProj qS q * X.mat * sectorProj qS q := by rw [sectorProj_mul_self]
  · simp only [h, ite_false]
    apply HermitianMat.ext
    change sectorProj qS q * (sectorProj qS q' * X.mat * sectorProj qS q') * sectorProj qS q = 0
    calc
      sectorProj qS q * (sectorProj qS q' * X.mat * sectorProj qS q') * sectorProj qS q
          = (sectorProj qS q * sectorProj qS q') * X.mat * (sectorProj qS q' * sectorProj qS q) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [sectorProj_mul_eq_zero qS h]; simp

theorem sectorProjectOp_sectorProj {dS : ℕ} {Q : Type} [DecidableEq Q]
    (qS : Fin dS → Q) (q q' : Q) :
    sectorProjectOp qS q (sectorProjHerm qS q') =
      if q = q' then sectorProjHerm qS q else 0 := by
  by_cases h : q = q'
  · subst h
    simp only [ite_true]
    apply HermitianMat.ext
    change sectorProj qS q * sectorProj qS q * sectorProj qS q = sectorProj qS q
    rw [sectorProj_mul_self, sectorProj_mul_self]
  · simp only [h, ite_false]
    apply HermitianMat.ext
    change sectorProj qS q * sectorProj qS q' * sectorProj qS q = 0
    rw [sectorProj_mul_eq_zero qS h, Matrix.zero_mul]

/-- **SM Eqs. (S27)–(S28) Block-Diagonal Frame Decoupling and Exact Sector Inversion**:
1. For any charge-preserving unitary `U`, `weightedFrameOp` maps every charge-diagonal operator
   to a charge-diagonal operator and decouples completely across sectors (`M(P_q X P_q)` is
   supported strictly in sector `q`).
2. The block-diagonal 2-design inverse `M⁻¹ = ⨁_q M_q⁻¹` of Eq. (S28) is an exact two-sided
   inverse of `M = ⨁_q M_q` on EVERY charge-diagonal operator `O = ∑_q O_q` (including 1D sectors). -/
theorem chargePreserving_block_decoupling_and_eqS28_inv {dS dA : ℕ} {Q : Type}
    [Fintype Q] [AddCommGroup Q] [DecidableEq Q] (hd : 1 ≤ dS)
    (qS : Fin dS → Q) (qA : Fin dA → Q)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (hU : IsChargePreserving qS qA U)
    (seed : Fin dA) :
    (∀ (q : Q) (X : HermitianMat (Fin dS) ℂ),
      sectorProjectOp qS q (weightedFrameOp (ancillaFinitePOVM hd U seed) (sectorProjectOp qS q X)) =
        weightedFrameOp (ancillaFinitePOVM hd U seed) (sectorProjectOp qS q X)) ∧
    (∀ X : HermitianMat (Fin dS) ℂ, IsChargeDiagonal qS X →
      blockDiagTwoDesignInv qS (blockDiagTwoDesignOp qS X) = X ∧
      blockDiagTwoDesignOp qS (blockDiagTwoDesignInv qS X) = X) := by
  constructor
  · intro q X
    have hsupp : ∀ m : Fin dS × Fin dA,
        sectorProjectOp qS q (effectVector (ancillaFinitePOVM hd U seed) m) =
          if outcomeCharge qS qA seed m = q then effectVector (ancillaFinitePOVM hd U seed) m else 0 := by
      intro m
      have hsec := chargePreserving_compressedReadout_sector qS qA U hU seed m
      by_cases hmq : outcomeCharge qS qA seed m = q
      · simp only [hmq, ite_true]
        apply HermitianMat.ext
        change sectorProj qS q * compressedReadout U seed m * sectorProj qS q =
          compressedReadout U seed m
        rw [← hmq]; exact hsec.1
      · simp only [hmq, ite_false]
        apply HermitianMat.ext
        change sectorProj qS q * compressedReadout U seed m * sectorProj qS q = 0
        exact hsec.2 q q (Or.inl (Ne.symm hmq))
    have hinner_orth : ∀ m : Fin dS × Fin dA, outcomeCharge qS qA seed m ≠ q →
        ⟪effectVector (ancillaFinitePOVM hd U seed) m, sectorProjectOp qS q X⟫_ℝ = 0 := by
      intro m hmq
      rw [HermitianMat.inner_eq_re_trace]
      change (compressedReadout U seed m * (sectorProj qS q * X.mat * sectorProj qS q)).trace.re = 0
      have hsec := chargePreserving_compressedReadout_sector qS qA U hU seed m
      have hmul : compressedReadout U seed m * (sectorProj qS q * X.mat * sectorProj qS q) = 0 := by
        calc
          compressedReadout U seed m * (sectorProj qS q * X.mat * sectorProj qS q)
              = (sectorProj qS (outcomeCharge qS qA seed m) * compressedReadout U seed m *
                  sectorProj qS (outcomeCharge qS qA seed m)) *
                  (sectorProj qS q * X.mat * sectorProj qS q) := by rw [hsec.1]
          _ = sectorProj qS (outcomeCharge qS qA seed m) * compressedReadout U seed m *
                (sectorProj qS (outcomeCharge qS qA seed m) * sectorProj qS q) * X.mat *
                sectorProj qS q := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [sectorProj_mul_eq_zero qS hmq]; simp
      rw [hmul]; simp
    have hproj_add : ∀ A B : HermitianMat (Fin dS) ℂ,
        sectorProjectOp qS q (A + B) = sectorProjectOp qS q A + sectorProjectOp qS q B := fun A B => by
      apply HermitianMat.ext
      change sectorProj qS q * (A.mat + B.mat) * sectorProj qS q =
        sectorProj qS q * A.mat * sectorProj qS q + sectorProj qS q * B.mat * sectorProj qS q
      simp only [Matrix.mul_add, Matrix.add_mul]
    have hproj_smul : ∀ (r : ℝ) (A : HermitianMat (Fin dS) ℂ),
        sectorProjectOp qS q (r • A) = r • sectorProjectOp qS q A := fun r A => by
      apply HermitianMat.ext
      change sectorProj qS q * (r • A.mat) * sectorProj qS q = r • (sectorProj qS q * A.mat * sectorProj qS q)
      simp
    have hproj_sum : ∀ (s : Finset (Fin dS × Fin dA)) (f : Fin dS × Fin dA → HermitianMat (Fin dS) ℂ),
        sectorProjectOp qS q (∑ m ∈ s, f m) = ∑ m ∈ s, sectorProjectOp qS q (f m) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; apply HermitianMat.ext; simp [sectorProjectOp]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, ih]
    rw [weightedFrameOp_eq_FtildeAdj_F, hproj_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hproj_smul]
    by_cases hmq : outcomeCharge qS qA seed m = q
    · congr 1
      rw [normEffect, hproj_smul, hsupp m]
      simp [hmq]
    · have hz := hinner_orth m hmq
      change povmChannel (ancillaFinitePOVM hd U seed) (sectorProjectOp qS q X) m = 0 at hz
      simp [hz]
  · intro X hX
    have hproj_add : ∀ q (A B : HermitianMat (Fin dS) ℂ),
        sectorProjectOp qS q (A + B) = sectorProjectOp qS q A + sectorProjectOp qS q B := fun q A B => by
      apply HermitianMat.ext
      change sectorProj qS q * (A.mat + B.mat) * sectorProj qS q =
        sectorProj qS q * A.mat * sectorProj qS q + sectorProj qS q * B.mat * sectorProj qS q
      simp only [Matrix.mul_add, Matrix.add_mul]
    have hproj_sub : ∀ q (A B : HermitianMat (Fin dS) ℂ),
        sectorProjectOp qS q (A - B) = sectorProjectOp qS q A - sectorProjectOp qS q B := fun q A B => by
      apply HermitianMat.ext
      change sectorProj qS q * (A.mat - B.mat) * sectorProj qS q =
        sectorProj qS q * A.mat * sectorProj qS q - sectorProj qS q * B.mat * sectorProj qS q
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    have hproj_smul : ∀ q (r : ℝ) (A : HermitianMat (Fin dS) ℂ),
        sectorProjectOp qS q (r • A) = r • sectorProjectOp qS q A := fun q r A => by
      apply HermitianMat.ext
      change sectorProj qS q * (r • A.mat) * sectorProj qS q = r • (sectorProj qS q * A.mat * sectorProj qS q)
      simp
    have hproj_sum : ∀ q (s : Finset Q) (f : Q → HermitianMat (Fin dS) ℂ),
        sectorProjectOp qS q (∑ q' ∈ s, f q') = ∑ q' ∈ s, sectorProjectOp qS q (f q') := by
      intro q s f
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; apply HermitianMat.ext; simp [sectorProjectOp]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, ih]
    have hproj_op : ∀ q : Q,
        sectorProjectOp qS q (blockDiagTwoDesignOp qS X) =
          ((1 : ℝ) / ((sectorDim qS q : ℝ) + 1)) •
            (sectorProjectOp qS q X + (sectorProjectOp qS q X).trace • sectorProjHerm qS q) := by
      intro q
      rw [blockDiagTwoDesignOp, hproj_sum]
      rw [Finset.sum_eq_single q]
      · rw [hproj_smul, hproj_add, hproj_smul, sectorProjectOp_idem_and_orth,
          sectorProjectOp_sectorProj]
        simp
      · intro q' _ hq'
        rw [hproj_smul, hproj_add, hproj_smul, sectorProjectOp_idem_and_orth,
          sectorProjectOp_sectorProj]
        simp [Ne.symm hq']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hproj_inv : ∀ q : Q,
        sectorProjectOp qS q (blockDiagTwoDesignInv qS X) =
          ((sectorDim qS q : ℝ) + 1) • sectorProjectOp qS q X -
            (sectorProjectOp qS q X).trace • sectorProjHerm qS q := by
      intro q
      rw [blockDiagTwoDesignInv, hproj_sum]
      rw [Finset.sum_eq_single q]
      · rw [hproj_sub, hproj_smul, hproj_smul, sectorProjectOp_idem_and_orth,
          sectorProjectOp_sectorProj]
        simp
      · intro q' _ hq'
        rw [hproj_sub, hproj_smul, hproj_smul, sectorProjectOp_idem_and_orth,
          sectorProjectOp_sectorProj]
        simp [Ne.symm hq']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    constructor
    · rw [blockDiagTwoDesignInv]
      calc
        ∑ q : Q, (((sectorDim qS q : ℝ) + 1) • sectorProjectOp qS q (blockDiagTwoDesignOp qS X) -
              (sectorProjectOp qS q (blockDiagTwoDesignOp qS X)).trace • sectorProjHerm qS q)
            = ∑ q : Q, sectorProjectOp qS q X := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [hproj_op q]
              have hd1 : (sectorDim qS q : ℝ) + 1 ≠ 0 := by positivity
              have htr : (((1 : ℝ) / ((sectorDim qS q : ℝ) + 1)) •
                  (sectorProjectOp qS q X + (sectorProjectOp qS q X).trace • sectorProjHerm qS q)).trace =
                  (sectorProjectOp qS q X).trace := by
                rw [HermitianMat.trace_smul, HermitianMat.trace_add, HermitianMat.trace_smul,
                  sectorProjHerm_trace]
                field_simp [hd1]; ring
              rw [htr, smul_smul, mul_one_div_cancel hd1, one_smul, add_sub_cancel_right]
        _ = X := hX
    · rw [blockDiagTwoDesignOp]
      calc
        ∑ q : Q, ((1 : ℝ) / ((sectorDim qS q : ℝ) + 1)) •
              (sectorProjectOp qS q (blockDiagTwoDesignInv qS X) +
                (sectorProjectOp qS q (blockDiagTwoDesignInv qS X)).trace • sectorProjHerm qS q)
            = ∑ q : Q, sectorProjectOp qS q X := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [hproj_inv q]
              have hd1 : (sectorDim qS q : ℝ) + 1 ≠ 0 := by positivity
              have htr : (((sectorDim qS q : ℝ) + 1) • sectorProjectOp qS q X -
                  (sectorProjectOp qS q X).trace • sectorProjHerm qS q).trace =
                  (sectorProjectOp qS q X).trace := by
                rw [HermitianMat.trace_sub, HermitianMat.trace_smul, HermitianMat.trace_smul,
                  sectorProjHerm_trace]
                ring
              rw [htr, sub_add_cancel, smul_smul, one_div_mul_cancel hd1, one_smul]
        _ = X := hX

/-- **SM pp. 8–9 Extremal vs. Non-Extremal `U(1)` Ancilla Charge Sector Size**:
For `U(1)` magnetization/Hamming-weight conservation on `N_A` ancilla qubits:
1. An extremal ancilla (`|0^{⊗N_A}⟩`, charge `0`) has `C(N_A, 0) = 1` compatible ancilla basis
   state of charge `0`;
2. A staggered half-filled ancilla (`charge = N_A / 2`) has `C(N_A, N_A / 2) ≥ 2^{N_A} / (N_A + 1)`
   compatible ancilla states (growing exponentially in `N_A`!). -/
theorem u1_ancilla_charge_sector_separation (NA : ℕ) :
    Nat.choose NA 0 = 1 ∧
    (2 : ℝ) ^ NA / ((NA : ℝ) + 1) ≤ (Nat.choose NA (NA / 2) : ℝ) := by
  refine ⟨Nat.choose_zero_right NA, ?_⟩
  have hsum : ∑ k ∈ Finset.range (NA + 1), Nat.choose NA k = 2 ^ NA := Nat.sum_range_choose NA
  have hmax : ∀ k ∈ Finset.range (NA + 1), Nat.choose NA k ≤ Nat.choose NA (NA / 2) :=
    fun k _ => Nat.choose_le_middle k NA
  have hle : 2 ^ NA ≤ (NA + 1) * Nat.choose NA (NA / 2) := by
    calc
      2 ^ NA = ∑ k ∈ Finset.range (NA + 1), Nat.choose NA k := hsum.symm
      _ ≤ ∑ _k ∈ Finset.range (NA + 1), Nat.choose NA (NA / 2) := Finset.sum_le_sum hmax
      _ = (NA + 1) * Nat.choose NA (NA / 2) := by simp
  have hleR : ((2 : ℝ) ^ NA) ≤ ((NA : ℝ) + 1) * (Nat.choose NA (NA / 2) : ℝ) := by
    exact_mod_cast hle
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (NA : ℝ) + 1)).mpr (by linarith)

end QatlibClassicalShadows.Papers.AnalogShadows23.FrameInverseAndSymmetry
