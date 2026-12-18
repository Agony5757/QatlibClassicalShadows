/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AnalogShadows23.FrameInverseAndSymmetry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analog Shadows: Exact Variance, Local Block Theorem 2, U-Statistics, Sample Complexity, and Errata

Formalizes `c003`, `c005`, `c006`, and confirmed errata `e002` & `e003` of [AnalogShadows23]
(`2212.02543v2`, Max McGinley & Michele Fava, *Shadow tomography from emergent state designs in
analog quantum simulators*, Phys. Rev. Lett. 131, 160601 (2023)):

1. **Repaired Exact Variance & Universal 2-Design Systematic Bias (`c003`, Eq. (6), SM Eqs. (S40)–(S41), p. 4)**:
   - Proves that the exact raw second moment equals
     `d_S · Re Tr[(ρ ⊗ M⁻¹[O] ⊗ M⁻¹[O]) E^{(3)}]` (explicitly restoring the dimension factor
     `d_S` omitted in SM Eqs. (S43)–(S45) and (S53)) and that the exact single-shot variance is
     `rawSecondMoment - ⟪O, ρ⟫²` (restoring the `- ⟨O⟩²` centering term omitted in Eq. (6) and
     Eq. (S40)).
   - Certifies matched global 3-design variance equality with global Clifford shadows and
     `Var ≤ Tr(O²) + 2 λ_max(O²) ≤ 3 Tr(O²)` for traceless `O`, plus the ALL-Hermitian (arbitrary
     trace!) single-block second-moment bounds:
     * General `d ≥ 1`: `S_2(ρ, H) ≤ 3 ‖H‖_2²`;
     * Qubit `d = 2`: `S_2(ρ, H) ≤ (1 + √2 / 2) ‖H‖_2²` (yielding multi-block base `2 + √2 < 3.415 < 3.747 < 4`);
     * Qutrit `d = 3`: `S_2(ρ, H) ≤ 2 ‖H‖_2²` (yielding multi-block base `6`).
   - Proves the exact Hermitian trace-norm invariance under unitary diagonalization
     (`traceNormHerm_eq_of_unitary_diag`) and the repaired universal-2-design systematic bias bound
     `|𝔼_m[w_Haar(m)] - Tr[O ρ]| ≤ 2 d_S (d_S + 1) Δ^{(2)} ‖O‖_∞` (restoring the missing `d_S`
     factor in Main Text p. 4, cf. `e003`).
2. **Repaired Theorem 2: Multi-Block Product-3-Design Variance Bounds (`c003`, SM Eqs. (S42)–(S49))**:
   - Proves by exact recursive product-POVM induction (`productPOVM_second_moment_step`,
     `blockProduct3Design_variance_bounds`) over ANY list of block dimensions `ds : List ℕ`, ANY
     entangled multi-block density matrix `ρ`, and ANY (possibly entangled) multi-block Hermitian
     observable `O`:
     * General blocks: `Var ≤ (3^{|T|} / M) Tr(O_T²) ≤ (1 / M) (∏_{j ∈ T} 3 d_j) ‖O_T‖_∞²`;
     * Qubit blocks (`d_j = 2`): `Var ≤ ((1 + √2/2)^{|T|} / M) Tr(O_T²) ≤ (2 + √2)^{|T|} ‖O_T‖_∞² / M < 3.415^{|T|} ‖O_T‖_∞² / M < 3.747^{|T|} ‖O_T‖_∞² / M < 4^{|T|} ‖O_T‖_∞² / M`;
     * Qutrit blocks (`d_j = 3`): `Var ≤ (2^{|T|} / M) Tr(O_T²) ≤ 6^{|T|} ‖O_T‖_∞² / M`.
   - Also verifies the exact 3-copy permutation action and `Tr(R_j† R_j)` identity from SM Eqs. (S46)–(S47).
3. **Nonlinear U-Statistic Estimation & Hoeffding Variance (`c005`, SM Eqs. (S50)–(S53))**:
   - Defines `M`-shot i.i.d. tape laws (`iidTapeLaw`) and `ℓ`-th order distinct-index U-statistics
     (`uStat`), proving exact unbiasedness for all `ℓ`-copy observables `Tr[O^{(ℓ)} ρ^{⊗ℓ}]`,
     including purity `Tr[ρ²]` and `ℓ`-th Rényi power sums `Tr[ρ^ℓ]` via the cyclic shift operator
     `cyclicShiftOp`.
   - Proves exact symmetrization invariance (`symScore`, Eq. (S51)), finite-`M` Hoeffding variance
     decomposition separating `c = 0` (zero covariance), `c = 1` (leading `ℓ² σ_1² / M`), and `c ≥ 2`
     (`O(1 / M²)`) overlap pairs, exact asymptotic limit `M · Var(uStat) → ℓ² σ_1²` (Eq. (S52)),
     and the repaired Eq. (S53) leading variance formula restoring both `d_S` and `- ⟨O^{(ℓ)} ρ^{⊗ℓ}⟩²`.
4. **Sample-Complexity & Classical Post-Processing Resource Separation (`c006`)**:
   - Certifies dimension-independent simultaneous Chebyshev and shared median-of-means shot budgets
     for both global matched 3-designs and local product-3-design shadows, and formalizes the
     classical post-processing separation between exact `2^{N_S + N_A}` frame inversion vs.
     universal 2-design inversion and constant-block-size inversion.
5. **Machine-Checked Confirmed Errata (`e002`, `e003`)**:
   - `erratum_e002_eq6_uncentered_identity_refutation`: `O = I` has true variance `0 ≠ 1 / M` in Eq. (6).
   - `erratum_e002_eqS40_traceless_equality_refutation`: `qubitMUBPOVM`, traceless `O = Z`, `ρ = |0⟩⟨0|`
     has true variance `2 ≠ 3` (printed Eq. (S40) RHS).
   - `erratum_e002_eqS43_S53_missing_dim_factor_refutation`: `qubitMUBPOVM`, traceless `O = Z`,
     `ρ = |+⟩⟨+|` (`⟨Z⟩ = 0`) has true variance `3 ≠ 3/2` (printed Eqs. (S43)–(S45) & Eq. (S53)).
   - `erratum_e003_bias_bound_p4_refutation`: explicit realizable 1-ancilla-qubit unitary
     `zxAncillaUnitary ∈ U(4)` generating the 4-outcome ZX POVM with exact `Δ^{(2)} = 1/6`,
     printed p. 4 bound `(d_S + 1) Δ^{(2)} ‖Y‖_∞ = 1/2 < 1 = |𝔼_m[w_Haar] - Tr(Y ρ)|` on `ρ = |+i⟩⟨+i|`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.AnalogShadows23
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
open QatlibClassicalShadows.Papers.AnalogShadows23.FrameInverseAndSymmetry

namespace QatlibClassicalShadows.Papers.AnalogShadows23.VarianceBlocksAndUStats

/-! ## Section 1: Exact Variance (Eq. (6), SM Eq. (S40)), Trace Norm, and Bias Bound (p. 4) -/

/-- 3-fold Kronecker product `A ⊗ B ⊗ C` on `α × α × α`. -/
def kron3 {α : Type*} (A B C : Matrix α α ℂ) :
    Matrix (α × α × α) (α × α × α) ℂ :=
  Matrix.of fun r c => A r.1 c.1 * B r.2.1 c.2.1 * C r.2.2 c.2.2

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    ← Complex.normSq_eq_norm_sq]

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [mul_comm]; exact re_star_mul_self z

/-- Third tomographic moment `E^{(3)} = (1 / d) ∑_m Tr[F_m] (F̃_m ⊗ F̃_m ⊗ F̃_m)` on
`Fin d × Fin d × Fin d` (Eq. (2) at `k = 3`). -/
def thirdTomographicMoment {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ :=
  (((1 / (d : ℝ) : ℝ) : ℂ)) •
    ∑ m : J, ((effectVector E m).trace : ℂ) •
      kron3 (normEffect E m).mat (normEffect E m).mat (normEffect E m).mat

/-- Uncentered single-shot second moment `∑_m Tr[F_m ρ] (w*_m)²` of the optimal estimator. -/
def rawSecondMoment {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (ρ O : HermitianMat (Fin d) ℂ) : ℝ :=
  ∑ m : J, ⟪effectVector E m, ρ⟫_ℝ * (optimalDualVec E hIC O m) ^ 2

/-- Exact centered single-shot variance `∑_m Tr[F_m ρ] (w*_m)² - ⟪O, ρ⟫²`. -/
def exactEstimatorVariance {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (ρ O : HermitianMat (Fin d) ℂ) : ℝ :=
  rawSecondMoment E hIC ρ O - ⟪O, ρ⟫_ℝ ^ 2

private theorem trace_kron3_mul_kron3 {α : Type*} [Fintype α] [DecidableEq α]
    (A B C D E F : Matrix α α ℂ) :
    (kron3 A B C * kron3 D E F).trace = (A * D).trace * (B * E).trace * (C * F).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron3, Matrix.of_apply]
  have h1 : ∀ a b c : α,
      (∑ x : α × α × α, (A a x.1 * B b x.2.1 * C c x.2.2) * (D x.1 a * E x.2.1 b * F x.2.2 c)) =
        (∑ x1 : α, A a x1 * D x1 a) * (∑ x2 : α, B b x2 * E x2 b) * (∑ x3 : α, C c x3 * F x3 c) := by
    intro a b c
    calc
      (∑ x : α × α × α, (A a x.1 * B b x.2.1 * C c x.2.2) * (D x.1 a * E x.2.1 b * F x.2.2 c))
          = ∑ x1 : α, ∑ x2 : α, ∑ x3 : α,
              (A a x1 * D x1 a) * ((B b x2 * E x2 b) * (C c x3 * F x3 c)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by ring
      _ = (∑ x1 : α, A a x1 * D x1 a) * (∑ x2 : α, B b x2 * E x2 b) * (∑ x3 : α, C c x3 * F x3 c) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  calc
    (∑ x : α × α × α, ∑ y : α × α × α,
        (A x.1 y.1 * B x.2.1 y.2.1 * C x.2.2 y.2.2) * (D y.1 x.1 * E y.2.1 x.2.1 * F y.2.2 x.2.2))
        = ∑ a : α, ∑ b : α, ∑ c : α,
            (∑ x1 : α, A a x1 * D x1 a) * ((∑ x2 : α, B b x2 * E x2 b) * (∑ x3 : α, C c x3 * F x3 c)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
            rw [h1 a b c]; ring
    _ = (∑ a : α, ∑ x1 : α, A a x1 * D x1 a) *
        (∑ b : α, ∑ x2 : α, B b x2 * E x2 b) *
        (∑ c : α, ∑ x3 : α, C c x3 * F x3 c) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Exact identity connecting the raw second moment to `d_S · Re Tr[(ρ ⊗ M⁻¹[O] ⊗ M⁻¹[O]) E^{(3)}]`,
displaying the dimension factor `d_S` omitted in SM Eqs. (S43)–(S45) and (S53). -/
theorem rawSecondMoment_eq_dim_mul_thirdMoment {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (hIC : IsInfoComplete E) (ρ O : HermitianMat (Fin d) ℂ) :
    rawSecondMoment E hIC ρ O =
      (d : ℝ) * (((kron3 ρ.mat (weightedFrameInv E hIC O).mat (weightedFrameInv E hIC O).mat) *
        thirdTomographicMoment E).trace).re := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  let M := weightedFrameInv E hIC O
  have htr : ((kron3 ρ.mat M.mat M.mat) * thirdTomographicMoment E).trace =
      ((1 / (d : ℝ) : ℝ) : ℂ) *
        ∑ m : J, ((effectVector E m).trace : ℂ) *
          ((ρ.mat * (normEffect E m).mat).trace * (M.mat * (normEffect E m).mat).trace *
            (M.mat * (normEffect E m).mat).trace) := by
    simp only [thirdTomographicMoment, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [trace_kron3_mul_kron3]
  have hre_inner : ∀ A B : HermitianMat (Fin d) ℂ, (A.mat * B.mat).trace = (⟪A, B⟫_ℝ : ℂ) := by
    intro A B
    have hconj : star (A.mat * B.mat).trace = (A.mat * B.mat).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, B.H.eq, A.H.eq, Matrix.trace_mul_comm]
    have hre : (A.mat * B.mat).trace.re = ⟪A, B⟫_ℝ := (HermitianMat.inner_eq_re_trace A B).symm
    have h1 := (Complex.conj_eq_iff_re.mp hconj).symm
    rw [hre] at h1
    exact h1
  rw [htr, Complex.re_ofReal_mul, Complex.re_sum]
  have hsum : (∑ m : J, (((effectVector E m).trace : ℂ) *
      ((ρ.mat * (normEffect E m).mat).trace * (M.mat * (normEffect E m).mat).trace *
        (M.mat * (normEffect E m).mat).trace)).re) =
      rawSecondMoment E hIC ρ O := by
    rw [rawSecondMoment]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hre_inner ρ (normEffect E m), hre_inner M (normEffect E m)]
    norm_cast
    have h1 : (effectVector E m).trace * ⟪normEffect E m, ρ⟫_ℝ = ⟪effectVector E m, ρ⟫_ℝ := by
      rw [← real_inner_smul_left, trace_smul_normEffect]
    rw [real_inner_comm (normEffect E m) ρ]
    calc
      (effectVector E m).trace * (⟪normEffect E m, ρ⟫_ℝ * ⟪M, normEffect E m⟫_ℝ * ⟪M, normEffect E m⟫_ℝ)
          = ((effectVector E m).trace * ⟪normEffect E m, ρ⟫_ℝ) * (⟪M, normEffect E m⟫_ℝ ^ 2) := by ring
      _ = ⟪effectVector E m, ρ⟫_ℝ * optimalDualVec E hIC O m ^ 2 := by rw [h1]; rfl
  rw [hsum, ← mul_assoc]
  field_simp [hd0]

/-- Bridge between `optimalShadowOp E hIC` and `GenFrameShad23`'s canonical `weightedDual` for
rank-1 weighted 2-designs. -/
theorem optimalShadowOp_eq_weightedDual_of_2design {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h2 : IsWeighted2Design R)
    (hIC : IsInfoComplete E) :
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    ∀ m : J, optimalShadowOp E hIC m = weightedDual p_can (effectVector E) hp hic m := by
  dsimp only
  intro m
  have htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2
  let hic := (tightRankOne_canonical_closed_form hd R htight).1
  have hclosed := ((tightRankOne_canonical_closed_form hd R htight).2 hic).2.2.2.1
  have hinv := (weighted2Design_frameOp_and_inv hd R h2).2
  rcases hinv with ⟨hIC', hinv'⟩
  have hinv_eq : weightedFrameInv E hIC = twoDesignFrameInv d := by
    apply LinearMap.ext; intro X
    apply (weightedFrameOp_injective_iff_ic E).mpr hIC
    rw [weightedFrameOp_inv_right, (weighted2Design_frameOp_and_inv hd R h2).1,
      twoDesignFrame_inv_right]
  have hnorm_eq : normEffect E m = R.proj m := by
    rw [normEffect, R.effect_eq m, HermitianMat.trace_smul, R.proj_trace m, mul_one,
      smul_smul, inv_mul_cancel₀ (R.weight_pos m).ne', one_smul]
  rw [optimalShadowOp, hinv_eq, hnorm_eq, twoDesignFrameInv_apply, R.proj_trace m, one_smul, hclosed m]

/-- **Repaired Eq. (6) & SM Eq. (S40)**:
1. For EVERY IC-POVM `E`, density state `ρ`, and observable `O`, the exact single-shot variance
   equals `d_S · Re Tr[(ρ ⊗ M⁻¹[O] ⊗ M⁻¹[O]) E^{(3)}] - ⟪O, ρ⟫²`, and the `M`-shot sample mean
   has variance `(1 / M)` times this centered quantity.
2. Whenever `(E, R)` is a weighted complex projective 3-design, the exact variance matches the
   global Clifford 3-design formula (Eq. (S40) minus `⟪O, ρ⟫²`), and for traceless `O` obeys the
   dimension-independent bound `Var ≤ Tr(O²) + 2 λ_max(O²) ≤ 3 Tr(O²)`. -/
theorem repaired_eq6_exact_variance_and_eqS40_3design {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (hIC : IsInfoComplete E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (O : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).variance (optimalDualVec E hIC O) =
      exactEstimatorVariance E hIC (densityHerm ρ hρ) O ∧
    (∀ (R : RankOneDecomp E), IsWeighted3Design R →
      (povmRecordLaw E ρ hρ).variance (optimalDualVec E hIC O) =
        -(O.trace ^ 2 + 2 * O.trace * ⟪O, densityHerm ρ hρ⟫_ℝ) / ((d : ℝ) + 2) +
          (((d : ℝ) + 1) / ((d : ℝ) + 2)) *
            (‖O‖ ^ 2 + 2 * ((O.mat * O.mat * ρ).trace).re) -
          ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 ∧
      (O.trace = 0 →
        (povmRecordLaw E ρ hρ).variance (optimalDualVec E hIC O) ≤ 3 * ‖O‖ ^ 2)) := by
  have hD : IsDualFrame (effectVector E) (optimalShadowOp E hIC) := by
    rw [isDualFrame_iff_adjoint]
    intro X
    have hrec := (optimalDualVec_reconstruct_and_unbiased E hIC X).1
    calc
      ∑ m : J, ⟪optimalShadowOp E hIC m, X⟫_ℝ • effectVector E m
          = ∑ m : J, optimalDualVec E hIC X m • effectVector E m := by
            refine Finset.sum_congr rfl fun m _ => by
              rw [real_inner_comm, ← optimalDualVec_eq_shadow_inner]
      _ = X := hrec
  have hvar : (povmRecordLaw E ρ hρ).variance (optimalDualVec E hIC O) =
      exactEstimatorVariance E hIC (densityHerm ρ hρ) O := by
    have h1 : optimalDualVec E hIC O = (fun m => ⟪O, optimalShadowOp E hIC m⟫_ℝ) :=
      funext fun m => optimalDualVec_eq_shadow_inner E hIC O m
    rw [h1, povmRecordLaw_variance_eq E (optimalShadowOp E hIC) hD hρ O]
    unfold obsVariance exactEstimatorVariance rawSecondMoment
    congr 1
    refine Finset.sum_congr rfl fun m _ => by rw [optimalDualVec_eq_shadow_inner]
  refine ⟨hvar, fun R h3 => ?_⟩
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have hρ_tr : (densityHerm ρ hρ).trace = 1 := by
    change ρ.trace.re = 1; rw [hρ.2]; rfl
  have hshad := optimalShadowOp_eq_weightedDual_of_2design hd R h2 hIC
  have hobs_eq : exactEstimatorVariance E hIC (densityHerm ρ hρ) O =
      obsVariance E
        (weightedDual (fun i => (effectVector E i).trace / (d : ℝ)) (effectVector E)
          (fun i => div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d)))
          ((tightRankOne_canonical_closed_form hd R ((tightRankOne_iff_weighted2Design hd R).mpr h2)).1))
        (densityHerm ρ hρ) O := by
    unfold exactEstimatorVariance rawSecondMoment obsVariance
    congr 1
    refine Finset.sum_congr rfl fun m _ => by
      rw [optimalDualVec_eq_shadow_inner, hshad m]
  rw [hvar, hobs_eq]
  refine ⟨weighted3Design_exact_variance hd R h3 (densityHerm ρ hρ) O hρ_tr, fun hO_tr => ?_⟩
  exact (weighted3Design_worst_case_variance_bound hd R h3 hρ O hO_tr).2

/-- Spectral identity for `Re Tr(H² ρ)` and `⟪H, ρ⟫` via orthonormal eigenbasis of `H`. -/
private theorem hermitian_spectral_moments {d : ℕ}
    (H : HermitianMat (Fin d) ℂ) {ρ : Operator d} (hρ : IsDensityOperator ρ) :
    ∃ p : Fin d → ℝ,
      (∀ k, 0 ≤ p k) ∧
      (∑ k : Fin d, p k) = 1 ∧
      ⟪H, densityHerm ρ hρ⟫_ℝ = ∑ k : Fin d, p k * H.H.eigenvalues k ∧
      ((H.mat * H.mat * ρ).trace).re = ∑ k : Fin d, p k * (H.H.eigenvalues k) ^ 2 ∧
      (∑ k : Fin d, H.H.eigenvalues k) = H.trace ∧
      (∑ k : Fin d, (H.H.eigenvalues k) ^ 2) = ‖H‖ ^ 2 := by
  let U : Operator d := (H.H.eigenvectorUnitary : Operator d)
  let D : Operator d := Matrix.diagonal (RCLike.ofReal ∘ H.H.eigenvalues)
  have hspec : H.mat = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using H.H.spectral_theorem
  have hU_mul : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self H.H.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hU_mul' : U * Uᴴ = 1 := by
    have := Unitary.coe_mul_star_self H.H.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  let ρ' : Operator d := Uᴴ * ρ * U
  have hρ'_psd : ρ'.PosSemidef := hρ.1.conjTranspose_mul_mul_same U
  let p : Fin d → ℝ := fun k => (ρ' k k).re
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k => by
    have hdiag := hρ'_psd.diag_nonneg (i := k)
    exact (RCLike.nonneg_iff.mp hdiag).1
  have hρ'_tr : ρ'.trace = 1 := by
    calc
      (Uᴴ * ρ * U).trace = (U * (Uᴴ * ρ)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((U * Uᴴ) * ρ).trace := by rw [Matrix.mul_assoc]
      _ = ρ.trace := by rw [hU_mul', Matrix.one_mul]
      _ = 1 := hρ.2
  have hp_sum : (∑ k : Fin d, p k) = 1 := by
    have hre := congrArg Complex.re hρ'_tr
    simpa [p, Matrix.trace, Matrix.diag, Complex.re_sum] using hre
  have hinner : ⟪H, densityHerm ρ hρ⟫_ℝ = ∑ k : Fin d, p k * H.H.eigenvalues k := by
    rw [HermitianMat.inner_eq_re_trace]
    change (H.mat * ρ).trace.re = _
    have htr : (H.mat * ρ).trace = (D * ρ').trace := by
      calc
        (H.mat * ρ).trace = (U * D * Uᴴ * ρ).trace := by rw [hspec]
        _ = (U * (D * (Uᴴ * ρ))).trace := by simp only [Matrix.mul_assoc]
        _ = (D * (Uᴴ * ρ) * U).trace := by rw [Matrix.trace_mul_comm]
        _ = (D * ρ').trace := by simp only [ρ', Matrix.mul_assoc]
    rw [htr]
    simp only [D, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Function.comp_apply,
      Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => by simp [p, mul_comm]
  have hsq : ((H.mat * H.mat * ρ).trace).re = ∑ k : Fin d, p k * (H.H.eigenvalues k) ^ 2 := by
    have hH2 : H.mat * H.mat = U * (D * D) * Uᴴ := by
      calc
        H.mat * H.mat = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hspec]
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr : (H.mat * H.mat * ρ).trace = (D * D * ρ').trace := by
      calc
        (H.mat * H.mat * ρ).trace = (U * (D * D) * Uᴴ * ρ).trace := by rw [hH2]
        _ = (U * ((D * D) * (Uᴴ * ρ))).trace := by simp only [Matrix.mul_assoc]
        _ = ((D * D) * (Uᴴ * ρ) * U).trace := by rw [Matrix.trace_mul_comm]
        _ = (D * D * ρ').trace := by simp only [ρ', Matrix.mul_assoc]
    rw [htr]
    have hDD : D * D = Matrix.diagonal (fun k => ((H.H.eigenvalues k ^ 2 : ℝ) : ℂ)) := by
      simp only [D, Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      simp [sq]
    rw [hDD]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => by simp [p, mul_comm]
  have htr_eig : (∑ k : Fin d, H.H.eigenvalues k) = H.trace := by
    have htr : H.mat.trace = D.trace := by
      calc
        H.mat.trace = (U * D * Uᴴ).trace := by rw [hspec]
        _ = (Uᴴ * (U * D)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Uᴴ * U) * D).trace := by rw [Matrix.mul_assoc]
        _ = D.trace := by rw [hU_mul, Matrix.one_mul]
    rw [HermitianMat.trace_eq_re_trace]
    change (∑ k : Fin d, H.H.eigenvalues k) = H.mat.trace.re
    rw [htr]
    simp [D, Matrix.trace_diagonal]
  have hnorm_eig : (∑ k : Fin d, (H.H.eigenvalues k) ^ 2) = ‖H‖ ^ 2 := by
    have hH2 : H.mat * H.mat = U * (D * D) * Uᴴ := by
      calc
        H.mat * H.mat = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hspec]
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr : (H.mat * H.mat).trace = (D * D).trace := by
      calc
        (H.mat * H.mat).trace = (U * (D * D) * Uᴴ).trace := by rw [hH2]
        _ = (Uᴴ * (U * (D * D))).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Uᴴ * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
        _ = (D * D).trace := by rw [hU_mul, Matrix.one_mul]
    have hinnerH : ‖H‖ ^ 2 = (H.mat * H.mat).trace.re := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]; rfl
    rw [hinnerH, htr]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, sq]
  exact ⟨p, hp_nonneg, hp_sum, hinner, hsq, htr_eig, hnorm_eig⟩

/-- **Single-Block ALL-Hermitian Second-Moment Bounds (arbitrary trace!)**:
For ANY weighted complex projective 3-design `(E, R)` on `Fin d` (`1 ≤ d`), ANY density matrix `ρ`,
and ANY Hermitian matrix `H` (NOT necessarily traceless!):
1. General `d ≥ 1`: `S_2(ρ, H) ≤ 3 ‖H‖²`;
2. Qubit `d = 2`: `S_2(ρ, H) ≤ (1 + √2 / 2) ‖H‖²`;
3. Qutrit `d = 3`: `S_2(ρ, H) ≤ 2 ‖H‖²`. -/
theorem weighted3Design_allHermitian_second_moment_le {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (H : HermitianMat (Fin d) ℂ) :
    let S2 := ∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
      ⟪twoDesignFrameInv d H, normEffect E m⟫_ℝ ^ 2
    S2 ≤ 3 * ‖H‖ ^ 2 ∧
    (d = 2 → S2 ≤ (1 + Real.sqrt 2 / 2) * ‖H‖ ^ 2) ∧
    (d = 3 → S2 ≤ 2 * ‖H‖ ^ 2) := by
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  rcases (weighted2Design_frameOp_and_inv hd R h2).2 with ⟨hIC, hinv_eq⟩
  have hS2_eq : (∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
      ⟪twoDesignFrameInv d H, normEffect E m⟫_ℝ ^ 2) =
      -(H.trace ^ 2 + 2 * H.trace * ⟪H, densityHerm ρ hρ⟫_ℝ) / ((d : ℝ) + 2) +
        (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (‖H‖ ^ 2 + 2 * ((H.mat * H.mat * ρ).trace).re) := by
    have hvar := (repaired_eq6_exact_variance_and_eqS40_3design hd hIC hρ H).2 R h3
    have hvar1 := (repaired_eq6_exact_variance_and_eqS40_3design hd hIC hρ H).1
    rw [hvar1] at hvar
    have hraw : rawSecondMoment E hIC (densityHerm ρ hρ) H =
        ∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
          ⟪twoDesignFrameInv d H, normEffect E m⟫_ℝ ^ 2 := by
      unfold rawSecondMoment optimalDualVec
      rw [hinv_eq]
    unfold exactEstimatorVariance at hvar
    rw [hraw] at hvar
    linarith [hvar.1]
  -- Decompose H = H0 + c • I with Tr(H0) = 0
  let c : ℝ := H.trace / (d : ℝ)
  let H0 : HermitianMat (Fin d) ℂ := H - c • idHerm d
  have hid_tr : (idHerm d).trace = (d : ℝ) := by
    rw [HermitianMat.trace_eq_re_trace]; simp [idHerm]
  have hH0_tr : H0.trace = 0 := by
    simp only [H0, HermitianMat.trace_sub, HermitianMat.trace_smul, hid_tr, c]
    field_simp [hd0]; ring
  have hH_eq : H = H0 + c • idHerm d := by simp [H0]
  have hH_tr : H.trace = (d : ℝ) * c := by simp only [c]; field_simp [hd0]
  have hρ_tr : (densityHerm ρ hρ).trace = 1 := by change ρ.trace.re = 1; rw [hρ.2]; rfl
  have hinner_id : ⟪idHerm d, densityHerm ρ hρ⟫_ℝ = 1 := by
    rw [idHerm_inner, hρ_tr]
  have hid_H0 : ⟪idHerm d, H0⟫_ℝ = 0 := by rw [idHerm_inner, hH0_tr]
  have hH0_id : ⟪H0, idHerm d⟫_ℝ = 0 := by rw [real_inner_comm, hid_H0]
  have hnorm_split : ‖H‖ ^ 2 = ‖H0‖ ^ 2 + (d : ℝ) * c ^ 2 := by
    rw [hH_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hid_H0, hH0_id, idHerm_inner, hid_tr, real_inner_self_eq_norm_sq]
    ring
  have hinner_split : ⟪H, densityHerm ρ hρ⟫_ℝ = ⟪H0, densityHerm ρ hρ⟫_ℝ + c := by
    rw [hH_eq, inner_add_left, real_inner_smul_left, hinner_id]; ring
  have hsq_split : ((H.mat * H.mat * ρ).trace).re =
      ((H0.mat * H0.mat * ρ).trace).re + 2 * c * ⟪H0, densityHerm ρ hρ⟫_ℝ + c ^ 2 := by
    have hmat : H.mat = H0.mat + ((c : ℝ) : ℂ) • (1 : Operator d) := by
      ext i j; simp [H0, idHerm, Complex.real_smul]
    have hmul : H.mat * H.mat * ρ =
        H0.mat * H0.mat * ρ +
        ((2 * c : ℝ) : ℂ) • (H0.mat * ρ) +
        ((c ^ 2 : ℝ) : ℂ) • ρ := by
      rw [hmat]
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hρ.2]
    have hi : (H0.mat * ρ).trace.re = ⟪H0, densityHerm ρ hρ⟫_ℝ :=
      (HermitianMat.inner_eq_re_trace H0 (densityHerm ρ hρ)).symm
    rw [hi]; simp
  -- Exact simplified S2 formula in terms of H0 and c!
  have hS2_clean : (∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
      ⟪twoDesignFrameInv d H, normEffect E m⟫_ℝ ^ 2) =
      (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (‖H0‖ ^ 2 + 2 * ((H0.mat * H0.mat * ρ).trace).re) +
        2 * c * ⟪H0, densityHerm ρ hρ⟫_ℝ + c ^ 2 := by
    rw [hS2_eq, hH_tr, hnorm_split, hinner_split, hsq_split]
    field_simp [hd2]
    ring
  -- Spectral bounds on H0
  rcases hermitian_spectral_moments H0 hρ with
    ⟨p, hp_nn, hp_sum, h_r0, h_q0, h_tr_eig, h_norm_eig⟩
  set r0 := ⟪H0, densityHerm ρ hρ⟫_ℝ
  set q0 := ((H0.mat * H0.mat * ρ).trace).re
  set a2 := ‖H0‖ ^ 2
  have ha2_nn : 0 ≤ a2 := sq_nonneg _
  have hq0_nn : 0 ≤ q0 := by
    rw [h_q0]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hp_nn k) (sq_nonneg _)
  -- Jensen: r0^2 ≤ q0
  have hr0_sq_le_q0 : r0 ^ 2 ≤ q0 := by
    have hcs : (∑ k : Fin d, Real.sqrt (p k) * (Real.sqrt (p k) * H0.H.eigenvalues k)) ^ 2 ≤
        (∑ k : Fin d, Real.sqrt (p k) ^ 2) *
          (∑ k : Fin d, (Real.sqrt (p k) * H0.H.eigenvalues k) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have h1 : (∑ k : Fin d, Real.sqrt (p k) * (Real.sqrt (p k) * H0.H.eigenvalues k)) = r0 := by
      rw [h_r0]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp_nn k)]
    have h2 : (∑ k : Fin d, Real.sqrt (p k) ^ 2) = 1 := by
      rw [← hp_sum]; refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hp_nn k)
    have h3 : (∑ k : Fin d, (Real.sqrt (p k) * H0.H.eigenvalues k) ^ 2) = q0 := by
      rw [h_q0]; refine Finset.sum_congr rfl fun k _ => by
        rw [mul_pow, Real.sq_sqrt (hp_nn k)]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs
  -- Universal bound: q0 ≤ a2 (and tighter ((d-1)/d)*a2 for d ≥ 2)
  have hq0_le_a2 : q0 ≤ a2 := by
    rw [h_q0]
    calc
      ∑ k : Fin d, p k * (H0.H.eigenvalues k) ^ 2
          ≤ ∑ k : Fin d, p k * a2 := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp_nn k)
            rw [← h_norm_eig]
            exact Finset.single_le_sum (fun j _ => sq_nonneg (H0.H.eigenvalues j)) (Finset.mem_univ k)
      _ = (∑ k : Fin d, p k) * a2 := (Finset.sum_mul _ _ _).symm
      _ = a2 := by rw [hp_sum, one_mul]
  -- Tighter traceless eigenvalue bound: for every k, d * λ_k^2 ≤ (d - 1) * a2
  have heig_traceless : ∀ k : Fin d, (d : ℝ) * (H0.H.eigenvalues k) ^ 2 ≤ ((d : ℝ) - 1) * a2 := by
    intro k
    have hsum0 : (∑ j : Fin d, H0.H.eigenvalues j) = 0 := h_tr_eig.trans hH0_tr
    have hrest : H0.H.eigenvalues k = -∑ j ∈ Finset.univ.erase k, H0.H.eigenvalues j := by
      have hadd := Finset.add_sum_erase Finset.univ H0.H.eigenvalues (Finset.mem_univ k)
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k) (fun _ => (1 : ℝ))
      (fun j => H0.H.eigenvalues j)
    have hcard : ((Finset.univ.erase k).card : ℝ) = (d : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      have : (1 : ℕ) ≤ d := hd
      rw [Nat.cast_sub this]; simp
    have hrest_sq : (∑ j ∈ Finset.univ.erase k, (H0.H.eigenvalues j) ^ 2) =
        a2 - (H0.H.eigenvalues k) ^ 2 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j => (H0.H.eigenvalues j) ^ 2)
        (Finset.mem_univ k)
      linarith [h_norm_eig]
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [hcard, hrest_sq] at hcs
    have hsq_eq : (H0.H.eigenvalues k) ^ 2 = (∑ j ∈ Finset.univ.erase k, H0.H.eigenvalues j) ^ 2 := by
      rw [hrest, neg_sq]
    nlinarith
  have hq0_le_traceless : (d : ℝ) * q0 ≤ ((d : ℝ) - 1) * a2 := by
    rw [h_q0, Finset.mul_sum]
    calc
      ∑ k : Fin d, (d : ℝ) * (p k * (H0.H.eigenvalues k) ^ 2)
          = ∑ k : Fin d, p k * ((d : ℝ) * (H0.H.eigenvalues k) ^ 2) :=
            Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin d, p k * (((d : ℝ) - 1) * a2) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (heig_traceless k) (hp_nn k)
      _ = (∑ k : Fin d, p k) * (((d : ℝ) - 1) * a2) := (Finset.sum_mul _ _ _).symm
      _ = ((d : ℝ) - 1) * a2 := by rw [hp_sum, one_mul]
  rw [hS2_clean, hnorm_split]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: General d ≥ 1: S2 ≤ 3 * (a2 + d * c^2)
    -- Using 2 * c * r0 ≤ (3 / (d + 2)) * r0^2 + ((d + 2) / 3) * c^2 ≤ (3 / (d + 2)) * a2 + ((d + 2) / 3) * c^2
    -- Wait: let's check for ALL d ≥ 1!
    -- Coeff of a2: 3*(d+1)/(d+2) + 3/(d+2) = 3*(d+2)/(d+2) = 3!
    -- Coeff of c^2: (d+2)/3 + 1 ≤ 3*d iff d + 5 ≤ 9*d iff 5 ≤ 8*d (TRUE for ALL d ≥ 1!)
    have hamgm : 2 * c * r0 ≤ (3 / ((d : ℝ) + 2)) * r0 ^ 2 + (((d : ℝ) + 2) / 3) * c ^ 2 := by
      have hsq : 0 ≤ (3 * r0 - ((d : ℝ) + 2) * c) ^ 2 := sq_nonneg _
      have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      have hdiv : 0 ≤ (3 * r0 - ((d : ℝ) + 2) * c) ^ 2 / (3 * ((d : ℝ) + 2)) := by positivity
      have hrew : (3 * r0 - ((d : ℝ) + 2) * c) ^ 2 / (3 * ((d : ℝ) + 2)) =
          (3 / ((d : ℝ) + 2)) * r0 ^ 2 + (((d : ℝ) + 2) / 3) * c ^ 2 - 2 * c * r0 := by
        field_simp [hd2]; ring
      linarith
    have hcoeff_a : (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (a2 + 2 * q0) +
        (3 / ((d : ℝ) + 2)) * r0 ^ 2 ≤ 3 * a2 := by
      have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      have h1 : (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (a2 + 2 * q0) ≤
          (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (3 * a2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (3 / ((d : ℝ) + 2)) * r0 ^ 2 ≤ (3 / ((d : ℝ) + 2)) * a2 :=
        mul_le_mul_of_nonneg_left (hr0_sq_le_q0.trans hq0_le_a2) (by positivity)
      have hsum3 : (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (3 * a2) + (3 / ((d : ℝ) + 2)) * a2 =
          3 * a2 := by field_simp [hd2]; ring
      linarith
    have hcoeff_c : (((d : ℝ) + 2) / 3) * c ^ 2 + c ^ 2 ≤ 3 * ((d : ℝ) * c ^ 2) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith [sq_nonneg c]
    linarith
  · -- Part 2: Qubit d = 2: S2 ≤ (1 + √2 / 2) * (a2 + 2 * c^2)
    intro hd_eq
    subst hd_eq
    have hq0_2 : 2 * q0 ≤ a2 := by
      have h1 := hq0_le_traceless; norm_num at h1; linarith only [h1]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith only [hs2_sq, hs2_pos]
    have hamgm : 2 * c * r0 ≤ (Real.sqrt 2 - 1) * r0 ^ 2 + (Real.sqrt 2 + 1) * c ^ 2 := by
      have h0 : 0 ≤ (r0 - (Real.sqrt 2 + 1) * c) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (Real.sqrt 2 - 1) * (r0 - (Real.sqrt 2 + 1) * c) ^ 2 :=
        mul_nonneg (by linarith only [hs2_ge1]) h0
      have hdiff : (Real.sqrt 2 - 1) * (r0 - (Real.sqrt 2 + 1) * c) ^ 2 =
          (Real.sqrt 2 - 1) * r0 ^ 2 - 2 * c * r0 + (Real.sqrt 2 + 1) * c ^ 2 := by
        linear_combination (-2 * c * r0 + (Real.sqrt 2 + 1) * c ^ 2) * hs2_sq
      linarith only [h1, hdiff]
    have hr0_a : (Real.sqrt 2 - 1) * r0 ^ 2 ≤ (Real.sqrt 2 - 1) * (a2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr0_sq_le_q0, hq0_2]) (by linarith only [hs2_ge1])
    have h1 : (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) * (a2 + 2 * q0) ≤ (3 / 2 : ℝ) * a2 := by
      norm_num; linarith only [hq0_2]
    have h2 : (1 + Real.sqrt 2 / 2) * (a2 + ((2 : ℕ) : ℝ) * c ^ 2) =
        ((3 / 2 : ℝ) * a2 + (Real.sqrt 2 - 1) * (a2 / 2)) + ((Real.sqrt 2 + 1) * c ^ 2 + c ^ 2) := by
      push_cast; ring
    have h3 : (3 / 2 : ℝ) * a2 + (Real.sqrt 2 - 1) * r0 ^ 2 ≤
        (3 / 2 : ℝ) * a2 + (Real.sqrt 2 - 1) * (a2 / 2) := by linarith only [hr0_a]
    linarith only [h1, hamgm, h2, h3]
  · -- Part 3: Qutrit d = 3: S2 ≤ 2 * (a2 + 3 * c^2)
    intro hd_eq
    subst hd_eq
    have hq0_3 : 3 * q0 ≤ 2 * a2 := by
      have h1 := hq0_le_traceless; norm_num at h1; linarith only [h1]
    have hamgm : 2 * c * r0 ≤ (1 / 5 : ℝ) * r0 ^ 2 + 5 * c ^ 2 := by
      have h0 : 0 ≤ (r0 - 5 * c) ^ 2 := sq_nonneg _
      nlinarith only [h0]
    have hmain : (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) + 2) * (a2 + 2 * q0) ≤ (28 / 15 : ℝ) * a2 := by
      norm_num; linarith only [hq0_3]
    have hr0_3 : (1 / 5 : ℝ) * r0 ^ 2 ≤ (2 / 15 : ℝ) * a2 := by
      linarith only [hr0_sq_le_q0, hq0_3]
    have hgoal_rew : (2 : ℝ) * (a2 + ((3 : ℕ) : ℝ) * c ^ 2) =
        ((28 / 15 : ℝ) * a2 + (2 / 15 : ℝ) * a2) + (5 * c ^ 2 + c ^ 2) := by
      push_cast; ring
    linarith only [hmain, hamgm, hr0_3, hgoal_rew]

/-- Complex-matrix extension of the single-block weighted 3-design second-moment bound:
splitting any complex matrix `A = H_1 + i H_2` gives `∑_m Tr[F_m ρ] |Tr[A M⁻¹(F̃_m)]|² ≤ C · ‖A‖_HS²`
with `C = 3` (general `d ≥ 1`), `C = 1 + √2 / 2` (`d = 2`), and `C = 2` (`d = 3`). -/
theorem weighted3Design_complex_second_moment_le {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (A : Operator d) :
    let S2C := ∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
      Complex.normSq ((A * (twoDesignFrameInv d (normEffect E m)).mat).trace)
    let hsA := (Aᴴ * A).trace.re
    S2C ≤ 3 * hsA ∧
    (d = 2 → S2C ≤ (1 + Real.sqrt 2 / 2) * hsA) ∧
    (d = 3 → S2C ≤ 2 * hsA) := by
  dsimp only
  let H1 : HermitianMat (Fin d) ℂ := ⟨((1 / 2 : ℝ) : ℂ) • (A + Aᴴ), by
    change (((1 / 2 : ℝ) : ℂ) • (A + Aᴴ))ᴴ = _
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, add_comm]⟩
  let H2 : HermitianMat (Fin d) ℂ := ⟨((-(1 / 2 : ℝ) : ℂ) * Complex.I) • (A - Aᴴ), by
    change (((-(1 / 2 : ℝ) : ℂ) * Complex.I) • (A - Aᴴ))ᴴ = _
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ext i j; simp; ring⟩
  have hA_split : A = H1.mat + Complex.I • H2.mat := by
    ext i j
    have hH1 : H1.mat i j = ((1 / 2 : ℝ) : ℂ) * (A i j + Aᴴ i j) := by simp [H1]; ring
    have hH2 : H2.mat i j = ((-(1 / 2 : ℝ) : ℂ) * Complex.I) * (A i j - Aᴴ i j) := by simp [H2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hH1, hH2]
    push_cast
    linear_combination (1 / 2 : ℂ) * (A i j - Aᴴ i j) * Complex.I_mul_I
  have hhs_split : (Aᴴ * A).trace.re = ‖H1‖ ^ 2 + ‖H2‖ ^ 2 := by
    have hAh : Aᴴ = H1.mat - Complex.I • H2.mat := by
      rw [hA_split, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, H1.H.eq, H2.H.eq]
      simp [sub_eq_add_neg]
    have hmul : Aᴴ * A =
        H1.mat * H1.mat + H2.mat * H2.mat + Complex.I • (H1.mat * H2.mat - H2.mat * H1.mat) := by
      rw [hAh, hA_split]
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(H2.mat * H2.mat) i j * Complex.I_mul_I
    have hcomm : (H1.mat * H2.mat - H2.mat * H1.mat).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, hcomm, smul_zero, add_zero,
      Complex.add_re]
    have h1 : (H1.mat * H1.mat).trace.re = ‖H1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]; rfl
    have h2 : (H2.mat * H2.mat).trace.re = ‖H2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]; rfl
    rw [h1, h2]
  have hterm_split : ∀ m : J,
      Complex.normSq ((A * (twoDesignFrameInv d (normEffect E m)).mat).trace) =
        ⟪twoDesignFrameInv d H1, normEffect E m⟫_ℝ ^ 2 +
        ⟪twoDesignFrameInv d H2, normEffect E m⟫_ℝ ^ 2 := by
    intro m
    let Dm := twoDesignFrameInv d (normEffect E m)
    have hreal : ∀ H : HermitianMat (Fin d) ℂ, (H.mat * Dm.mat).trace = (⟪H, Dm⟫_ℝ : ℂ) := by
      intro H
      have hc : star (H.mat * Dm.mat).trace = (H.mat * Dm.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Dm.H.eq, H.H.eq,
          Matrix.trace_mul_comm]
      have hre : (H.mat * Dm.mat).trace.re = ⟪H, Dm⟫_ℝ := (HermitianMat.inner_eq_re_trace H Dm).symm
      have h1 := (Complex.conj_eq_iff_re.mp hc).symm
      rw [hre] at h1
      exact h1
    have htr : (A * Dm.mat).trace = (⟪H1, Dm⟫_ℝ : ℂ) + Complex.I * (⟪H2, Dm⟫_ℝ : ℂ) := by
      rw [hA_split, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, hreal H1, hreal H2]
    rw [htr, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, one_mul, zero_add]
    have ha1 : ⟪H1, Dm⟫_ℝ = ⟪twoDesignFrameInv d H1, normEffect E m⟫_ℝ :=
      (twoDesignFrameInv_selfAdjoint H1 (normEffect E m)).symm
    have ha2 : ⟪H2, Dm⟫_ℝ = ⟪twoDesignFrameInv d H2, normEffect E m⟫_ℝ :=
      (twoDesignFrameInv_selfAdjoint H2 (normEffect E m)).symm
    rw [ha1, ha2]; ring
  have hsum_split : (∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
      Complex.normSq ((A * (twoDesignFrameInv d (normEffect E m)).mat).trace)) =
      (∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
        ⟪twoDesignFrameInv d H1, normEffect E m⟫_ℝ ^ 2) +
      (∑ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ *
        ⟪twoDesignFrameInv d H2, normEffect E m⟫_ℝ ^ 2) := by
    simp_rw [hterm_split, mul_add, Finset.sum_add_distrib]
  have hb1 := weighted3Design_allHermitian_second_moment_le hd R h3 hρ H1
  have hb2 := weighted3Design_allHermitian_second_moment_le hd R h3 hρ H2
  rw [hsum_split, hhs_split]
  refine ⟨by linarith [hb1.1, hb2.1], fun hd2 => by linarith [hb1.2.1 hd2, hb2.2.1 hd2],
    fun hd3 => by linarith [hb1.2.2 hd3, hb2.2.2 hd3]⟩

/-! ### Exact Hermitian Trace Norm, `Δ^{(2)}`, and Repaired Universal-2-Design Bias Bound (Main Text p. 4) -/

/-- Exact Schatten-1 / trace norm `‖M‖_1 = ∑_k |λ_k(M)|` for any Hermitian matrix `M`. -/
def traceNormHerm {α : Type*} [Fintype α] [DecidableEq α]
    (M : HermitianMat α ℂ) : ℝ :=
  ∑ k : α, |M.H.eigenvalues k|

/-- **Unitary Diagonalization Invariance of Trace Norm**: If `W` is ANY unitary matrix such that
`Wᴴ * M * W = diag(d)`, then `traceNormHerm M = ∑_i |d_i|`. -/
theorem traceNormHerm_eq_of_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    (M : HermitianMat α ℂ) (W : Matrix.unitaryGroup α ℂ) (d : α → ℝ)
    (hdiag : (W : Matrix α α ℂ)ᴴ * M.mat * (W : Matrix α α ℂ) =
      Matrix.diagonal (fun i => (d i : ℂ))) :
    traceNormHerm M = ∑ i : α, |d i| := by
  let Wmat : Matrix α α ℂ := W
  let Vmat : Matrix α α ℂ := (M.H.eigenvectorUnitary : Matrix α α ℂ)
  let Q : Matrix α α ℂ := Wmatᴴ * Vmat
  have hW_l : Wmatᴴ * Wmat = 1 := by
    simpa [Wmat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.property
  have hW_r : Wmat * Wmatᴴ = 1 := by
    simpa [Wmat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.property
  have hV_l : Vmatᴴ * Vmat = 1 := by
    simpa [Vmat, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self M.H.eigenvectorUnitary
  have hV_r : Vmat * Vmatᴴ = 1 := by
    simpa [Vmat, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self M.H.eigenvectorUnitary
  have hQ_l : Qᴴ * Q = 1 := by
    calc
      Qᴴ * Q = Vmatᴴ * (Wmat * Wmatᴴ) * Vmat := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hW_r, Matrix.mul_one, hV_l]
  have hQ_r : Q * Qᴴ = 1 := by
    calc
      Q * Qᴴ = Wmatᴴ * (Vmat * Vmatᴴ) * Wmat := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hV_r, Matrix.mul_one, hW_l]
  have hQ_col : ∀ j : α, (∑ i : α, Complex.normSq (Q i j)) = 1 := by
    intro j
    have h1 : (Qᴴ * Q) j j = 1 := by rw [hQ_l, Matrix.one_apply_eq]
    have hre := congrArg Complex.re h1
    rw [Matrix.mul_apply, Complex.re_sum] at hre
    have hterm : ∀ i : α, (Qᴴ j i * Q i j).re = Complex.normSq (Q i j) := by
      intro i; rw [Matrix.conjTranspose_apply]; exact re_star_mul_self (Q i j)
    simp_rw [hterm] at hre
    simpa using hre
  have hQ_row : ∀ i : α, (∑ j : α, Complex.normSq (Q i j)) = 1 := by
    intro i
    have h1 : (Q * Qᴴ) i i = 1 := by rw [hQ_r, Matrix.one_apply_eq]
    have hre := congrArg Complex.re h1
    rw [Matrix.mul_apply, Complex.re_sum] at hre
    have hterm : ∀ j : α, (Q i j * Qᴴ j i).re = Complex.normSq (Q i j) := by
      intro j; rw [Matrix.conjTranspose_apply]; exact re_mul_star_self (Q i j)
    simp_rw [hterm] at hre
    simpa using hre
  let Dlam : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ M.H.eigenvalues)
  let Dd : Matrix α α ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hspec : M.mat = Vmat * Dlam * Vmatᴴ := by
    simpa [Vmat, Dlam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      M.H.spectral_theorem
  have hDd_eq : Dd = Q * Dlam * Qᴴ := by
    calc
      Dd = Wmatᴴ * M.mat * Wmat := hdiag.symm
      _ = Wmatᴴ * (Vmat * Dlam * Vmatᴴ) * Wmat := by rw [hspec]
      _ = Q * Dlam * Qᴴ := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hDlam_eq : Dlam = Qᴴ * Dd * Q := by
    calc
      Dlam = (Qᴴ * Q) * Dlam * (Qᴴ * Q) := by rw [hQ_l, Matrix.one_mul, Matrix.mul_one]
      _ = Qᴴ * (Q * Dlam * Qᴴ) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * Dd * Q := by rw [hDd_eq]
  have hle1 : traceNormHerm M ≤ ∑ i : α, |d i| := by
    have hlam : ∀ j : α, M.H.eigenvalues j = ∑ i : α, Complex.normSq (Q i j) * d i := by
      intro j
      have he := congrArg (fun X : Matrix α α ℂ => (X j j).re) hDlam_eq
      have hLHS : (Dlam j j).re = M.H.eigenvalues j := by
        simp [Dlam]
      have hRHS : ((Qᴴ * Dd * Q) j j).re = ∑ i : α, Complex.normSq (Q i j) * d i := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
        have h1 : star (Q i j) * ((d i : ℂ) * Q i j) = (d i : ℂ) * (star (Q i j) * Q i j) := by ring
        rw [h1, Complex.re_ofReal_mul, re_star_mul_self, mul_comm]
      rw [hLHS, hRHS] at he
      exact he
    calc
      traceNormHerm M = ∑ j : α, |∑ i : α, Complex.normSq (Q i j) * d i| := by
        unfold traceNormHerm; exact Finset.sum_congr rfl fun j _ => by rw [hlam j]
      _ ≤ ∑ j : α, ∑ i : α, |Complex.normSq (Q i j) * d i| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : α, ∑ i : α, Complex.normSq (Q i j) * |d i| := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
      _ = ∑ i : α, (∑ j : α, Complex.normSq (Q i j)) * |d i| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : α, |d i| := by
        refine Finset.sum_congr rfl fun i _ => by rw [hQ_row i, one_mul]
  have hle2 : ∑ i : α, |d i| ≤ traceNormHerm M := by
    have hd_rep : ∀ i : α, d i = ∑ j : α, Complex.normSq (Q i j) * M.H.eigenvalues j := by
      intro i
      have he := congrArg (fun X : Matrix α α ℂ => (X i i).re) hDd_eq
      have hLHS : (Dd i i).re = d i := by simp [Dd]
      have hRHS : ((Q * Dlam * Qᴴ) i i).re = ∑ j : α, Complex.normSq (Q i j) * M.H.eigenvalues j := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        have h1 : Q i j * ((M.H.eigenvalues j : ℂ) * star (Q i j)) =
            (M.H.eigenvalues j : ℂ) * (Q i j * star (Q i j)) := by ring
        rw [h1, Complex.re_ofReal_mul, re_mul_star_self, mul_comm]
      rw [hLHS, hRHS] at he
      exact he
    calc
      ∑ i : α, |d i| = ∑ i : α, |∑ j : α, Complex.normSq (Q i j) * M.H.eigenvalues j| :=
        Finset.sum_congr rfl fun i _ => by rw [hd_rep i]
      _ ≤ ∑ i : α, ∑ j : α, |Complex.normSq (Q i j) * M.H.eigenvalues j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : α, ∑ j : α, Complex.normSq (Q i j) * |M.H.eigenvalues j| := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
      _ = ∑ j : α, (∑ i : α, Complex.normSq (Q i j)) * |M.H.eigenvalues j| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = traceNormHerm M := by
        unfold traceNormHerm
        refine Finset.sum_congr rfl fun j _ => by rw [hQ_col j, one_mul]
  exact le_antisymm hle1 hle2

/-- Exact Haar 2-design second moment `E^{(2)}_Haar = (I + SWAP) / (d (d + 1))` on `Fin d × Fin d`. -/
def haarSecondMoment (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((1 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ)) •
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
      Matrix.of fun r c : Fin d × Fin d => if r.1 = c.2 ∧ r.2 = c.1 then (1 : ℂ) else 0)

theorem secondTomographicMoment_isHermitian {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    (secondTomographicMoment E).IsHermitian := by
  change (secondTomographicMoment E)ᴴ = secondTomographicMoment E
  simp only [secondTomographicMoment, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have h1 := congrFun (congrFun (normEffect E m).H.eq r1) c1
  have h2 := congrFun (congrFun (normEffect E m).H.eq r2) c2
  simp only [Matrix.conjTranspose_apply] at h1 h2
  rw [h1, h2]

theorem haarSecondMoment_isHermitian (d : ℕ) : (haarSecondMoment d).IsHermitian := by
  change (haarSecondMoment d)ᴴ = haarSecondMoment d
  simp only [haarSecondMoment, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  congr 2
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : c1 = r2 ∧ c2 = r1
  · rcases h with ⟨h1, h2⟩; subst h1; subst h2; simp
  · have h' : ¬(r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h ⟨b.symm, a.symm⟩
    simp only [h, h', ite_false, star_zero]

/-- Hermitian difference `E^{(2)} - E^{(2)}_Haar`. -/
def secondTomographicMomentDiff {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) :
    HermitianMat (Fin d × Fin d) ℂ :=
  ⟨secondTomographicMoment E - haarSecondMoment d,
    (secondTomographicMoment_isHermitian E).sub (haarSecondMoment_isHermitian d)⟩

/-- Exact trace distance `Δ^{(2)} = (1 / 2) ‖E^{(2)} - E^{(2)}_Haar‖_1` (Eq. (2), Main Text p. 4). -/
def traceDist2 {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) : ℝ :=
  (1 / 2 : ℝ) * traceNormHerm (secondTomographicMomentDiff E)

/-- Universal 2-design shadow estimator score `w_Haar(m) = ⟪(d+1) O - Tr[O] I, F̃_m⟫`. -/
def universal2DesignDualVec {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (O : HermitianMat (Fin d) ℂ) (m : J) : ℝ :=
  ⟪twoDesignFrameInv d O, normEffect E m⟫_ℝ

/-- **Repaired Systematic Bias Bound (Main Text p. 4, repairing `e003`)**:
For EVERY `FinitePOVM J d` (`1 ≤ d`), EVERY density operator `ρ`, and EVERY Hermitian `O` with
spectral norm `|λ_k(O)| ≤ opNormO`, the exact bias of the universal 2-design estimator obeys
`|𝔼_m[w_Haar(m)] - Tr[O ρ]| = d (d + 1) |Re Tr[(ρ ⊗ O)(E^{(2)} - E^{(2)}_Haar)]| ≤ 2 d (d + 1) Δ^{(2)} opNormO`. -/
theorem repaired_bias_bound_universal_2design {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (O : HermitianMat (Fin d) ℂ) {opNormO : ℝ} (_hop_nn : 0 ≤ opNormO)
    (hop : ∀ k : Fin d, |O.H.eigenvalues k| ≤ opNormO) :
    |(povmRecordLaw E ρ hρ).expect (universal2DesignDualVec E O) - ⟪O, densityHerm ρ hρ⟫_ℝ| =
      (d : ℝ) * ((d : ℝ) + 1) *
        |(((ρ ⊗ₖ O.mat) * (secondTomographicMomentDiff E).mat).trace).re| ∧
    |(povmRecordLaw E ρ hρ).expect (universal2DesignDualVec E O) - ⟪O, densityHerm ρ hρ⟫_ℝ| ≤
      2 * (d : ℝ) * ((d : ℝ) + 1) * traceDist2 E * opNormO := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  -- Step 1: exact expectation via secondTomographicMoment_eq_weightedFrameOp
  have hexp_eq : (povmRecordLaw E ρ hρ).expect (universal2DesignDualVec E O) =
      (d : ℝ) * ((d : ℝ) + 1) * (((ρ ⊗ₖ O.mat) * secondTomographicMoment E).trace).re - O.trace := by
    have hprob : ∀ m : J, (povmRecordLaw E ρ hρ).prob m = ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ := by
      intro m; rw [HermitianMat.inner_eq_re_trace]; rfl
    have hsum1 : (∑ m : J, (povmRecordLaw E ρ hρ).prob m) = 1 := (povmRecordLaw E ρ hρ).sum_one
    have hstep : (povmRecordLaw E ρ hρ).expect (universal2DesignDualVec E O) =
        ((d : ℝ) + 1) * ⟪densityHerm ρ hρ, weightedFrameOp E O⟫_ℝ - O.trace := by
      unfold FinDist.expect universal2DesignDualVec
      have hterm : ∀ m : J, (povmRecordLaw E ρ hρ).prob m * ⟪twoDesignFrameInv d O, normEffect E m⟫_ℝ =
          ((d : ℝ) + 1) * (⟪effectVector E m, densityHerm ρ hρ⟫_ℝ * ⟪normEffect E m, O⟫_ℝ) -
          O.trace * (povmRecordLaw E ρ hρ).prob m := by
        intro m
        rw [twoDesignFrameInv_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm O (normEffect E m), idHerm_inner]
        by_cases htr : (effectVector E m).trace = 0
        · have h0 := inner_normEffect_zero_of_trace_zero E m htr
          have hpm : (povmRecordLaw E ρ hρ).prob m = 0 := by rw [hprob m]; exact (h0 (densityHerm ρ hρ)).1
          rw [hpm, (h0 (densityHerm ρ hρ)).1]; ring
        · rw [normEffect_trace_eq_one E m htr, hprob m]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
      congr 2
      rw [weightedFrameOp_eq_FtildeAdj_F, inner_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [real_inner_smul_right]
      change ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ * ⟪normEffect E m, O⟫_ℝ =
        ⟪effectVector E m, O⟫_ℝ * ⟪densityHerm ρ hρ, normEffect E m⟫_ℝ
      rw [← trace_smul_normEffect E m, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (densityHerm ρ hρ) (normEffect E m)]
      ring
    rw [hstep, secondTomographicMoment_eq_weightedFrameOp hd E (densityHerm ρ hρ) O]
    change ((d : ℝ) + 1) * ((d : ℝ) * (((ρ ⊗ₖ O.mat) * secondTomographicMoment E).trace).re) - O.trace = _
    ring
  -- Step 2: exact Haar moment trace Tr[(ρ ⊗ O) E^{(2)}_Haar] = (Tr(O) + Tr(O ρ)) / (d(d+1))
  have hhaar : (((ρ ⊗ₖ O.mat) * haarSecondMoment d).trace).re =
      (O.trace + ⟪O, densityHerm ρ hρ⟫_ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    have htr_id : ((ρ ⊗ₖ O.mat) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).trace =
        ρ.trace * O.mat.trace := by
      rw [Matrix.mul_one, Matrix.trace_kronecker]
    have htr_swap : ((ρ ⊗ₖ O.mat) * Matrix.of (fun r c : Fin d × Fin d =>
        if r.1 = c.2 ∧ r.2 = c.1 then (1 : ℂ) else 0)).trace = (O.mat * ρ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a b : Fin d,
          (∑ x : Fin d × Fin d, (ρ a x.1 * O.mat b x.2) * (if x.1 = b ∧ x.2 = a then 1 else 0)) =
            ρ a b * O.mat b a := by
        intro a b
        rw [Finset.sum_eq_single (b, a)]
        · simp
        · intro x _ hx
          have hne : ¬(x.1 = b ∧ x.2 = a) := fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    have htr_all : ((ρ ⊗ₖ O.mat) * haarSecondMoment d).trace =
        (((1 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ)) * (O.mat.trace + (O.mat * ρ).trace) := by
      simp only [haarSecondMoment, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul,
        Matrix.trace_add, smul_eq_mul, htr_id, htr_swap, hρ.2, one_mul]
    rw [htr_all, Complex.re_ofReal_mul, Complex.add_re]
    have h1 : O.mat.trace.re = O.trace := (HermitianMat.trace_eq_re_trace O).symm
    have h2 : (O.mat * ρ).trace.re = ⟪O, densityHerm ρ hρ⟫_ℝ :=
      (HermitianMat.inner_eq_re_trace O (densityHerm ρ hρ)).symm
    rw [h1, h2]; ring
  have hdiff_eq : (povmRecordLaw E ρ hρ).expect (universal2DesignDualVec E O) - ⟪O, densityHerm ρ hρ⟫_ℝ =
      (d : ℝ) * ((d : ℝ) + 1) * (((ρ ⊗ₖ O.mat) * (secondTomographicMomentDiff E).mat).trace).re := by
    have hsub : (((ρ ⊗ₖ O.mat) * (secondTomographicMomentDiff E).mat).trace).re =
        (((ρ ⊗ₖ O.mat) * secondTomographicMoment E).trace).re -
        (((ρ ⊗ₖ O.mat) * haarSecondMoment d).trace).re := by
      change (((ρ ⊗ₖ O.mat) * (secondTomographicMoment E - haarSecondMoment d)).trace).re = _
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hexp_eq, hsub, hhaar]
    field_simp [hd0, hd1]; ring
  have hpos_dd1 : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) := by positivity
  have habs_eq : |(povmRecordLaw E ρ hρ).expect (universal2DesignDualVec E O) - ⟪O, densityHerm ρ hρ⟫_ℝ| =
      (d : ℝ) * ((d : ℝ) + 1) *
        |(((ρ ⊗ₖ O.mat) * (secondTomographicMomentDiff E).mat).trace).re| := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg hpos_dd1]
  refine ⟨habs_eq, ?_⟩
  -- Step 3: Dual trace-norm bound |Re Tr[(ρ ⊗ O) B]| ≤ traceNormHerm B * opNormO
  let B := secondTomographicMomentDiff E
  let Uρ : Operator d := ((densityHerm ρ hρ).H.eigenvectorUnitary : Operator d)
  let UO : Operator d := (O.H.eigenvectorUnitary : Operator d)
  let UB : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (B.H.eigenvectorUnitary : Matrix _ _ ℂ)
  let Dρ : Operator d := Matrix.diagonal (RCLike.ofReal ∘ (densityHerm ρ hρ).H.eigenvalues)
  let DO : Operator d := Matrix.diagonal (RCLike.ofReal ∘ O.H.eigenvalues)
  let DB : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ B.H.eigenvalues)
  have hspecρ : ρ = Uρ * Dρ * Uρᴴ := by
    have h1 := (densityHerm ρ hρ).H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    exact h1
  have hspecO : O.mat = UO * DO * UOᴴ := by
    simpa [UO, DO, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using O.H.spectral_theorem
  have hspecB : B.mat = UB * DB * UBᴴ := by
    simpa [UB, DB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using B.H.spectral_theorem
  let W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (Uρ ⊗ₖ UO)ᴴ * UB
  have hUρ_l : Uρᴴ * Uρ = 1 := by
    simpa [Uρ, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (densityHerm ρ hρ).H.eigenvectorUnitary
  have hUO_l : UOᴴ * UO = 1 := by
    simpa [UO, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self O.H.eigenvectorUnitary
  have hUB_l : UBᴴ * UB = 1 := by
    simpa [UB, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self B.H.eigenvectorUnitary
  have hUkron_r : (Uρ ⊗ₖ UO) * (Uρ ⊗ₖ UO)ᴴ = 1 := by
    have hUρ_r : Uρ * Uρᴴ = 1 := by
      simpa [Uρ, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self (densityHerm ρ hρ).H.eigenvectorUnitary
    have hUO_r : UO * UOᴴ = 1 := by
      simpa [UO, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self O.H.eigenvectorUnitary
    have hch : (Uρ ⊗ₖ UO)ᴴ = Uρᴴ ⊗ₖ UOᴴ := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [hch, ← Matrix.mul_kronecker_mul, hUρ_r, hUO_r, Matrix.one_kronecker_one]
  have hW_col : ∀ k : Fin d × Fin d, (∑ ab : Fin d × Fin d, Complex.normSq (W ab k)) = 1 := by
    intro k
    have hW_l : Wᴴ * W = 1 := by
      calc
        Wᴴ * W = UBᴴ * ((Uρ ⊗ₖ UO) * (Uρ ⊗ₖ UO)ᴴ) * UB := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hUkron_r, Matrix.mul_one, hUB_l]
    have h1 : (Wᴴ * W) k k = 1 := by rw [hW_l, Matrix.one_apply_eq]
    have hre := congrArg Complex.re h1
    rw [Matrix.mul_apply, Complex.re_sum] at hre
    have hterm : ∀ ab : Fin d × Fin d, (Wᴴ k ab * W ab k).re = Complex.normSq (W ab k) := by
      intro ab; rw [Matrix.conjTranspose_apply]; exact re_star_mul_self (W ab k)
    simp_rw [hterm] at hre
    simpa using hre
  have hρ_eig_nn : ∀ a : Fin d, 0 ≤ (densityHerm ρ hρ).H.eigenvalues a :=
    (densityHerm ρ hρ).H.posSemidef_iff_eigenvalues_nonneg.mp hρ.1
  have hρ_eig_le_one : ∀ a : Fin d, (densityHerm ρ hρ).H.eigenvalues a ≤ 1 := by
    intro a
    have hsum1 : (∑ j : Fin d, (densityHerm ρ hρ).H.eigenvalues j) = 1 := by
      have h1 := (hermitian_spectral_moments (densityHerm ρ hρ) hρ).choose_spec.2.2.2.2.1
      have htr1 : (densityHerm ρ hρ).trace = 1 := by change ρ.trace.re = 1; rw [hρ.2]; rfl
      exact h1.trans htr1
    rw [← hsum1]
    exact Finset.single_le_sum (fun j _ => hρ_eig_nn j) (Finset.mem_univ a)
  have htr_expand : (((ρ ⊗ₖ O.mat) * B.mat).trace).re =
      ∑ k : Fin d × Fin d, B.H.eigenvalues k *
        (∑ ab : Fin d × Fin d, Complex.normSq (W ab k) *
          ((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2)) := by
    have hch : (Uρ ⊗ₖ UO)ᴴ = Uρᴴ ⊗ₖ UOᴴ := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    have hkron : ρ ⊗ₖ O.mat = (Uρ ⊗ₖ UO) * (Dρ ⊗ₖ DO) * (Uρ ⊗ₖ UO)ᴴ := by
      rw [hspecρ, hspecO, hch, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have htrC : ((ρ ⊗ₖ O.mat) * B.mat).trace = ((Dρ ⊗ₖ DO) * (W * DB * Wᴴ)).trace := by
      calc
        ((ρ ⊗ₖ O.mat) * B.mat).trace
            = ((Uρ ⊗ₖ UO) * (Dρ ⊗ₖ DO) * (Uρ ⊗ₖ UO)ᴴ * (UB * DB * UBᴴ)).trace := by rw [hkron, hspecB]
        _ = ((Uρ ⊗ₖ UO) * ((Dρ ⊗ₖ DO) * (W * DB * UBᴴ))).trace := by
              simp only [W, Matrix.mul_assoc]
        _ = ((Dρ ⊗ₖ DO) * (W * DB * UBᴴ) * (Uρ ⊗ₖ UO)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((Dρ ⊗ₖ DO) * (W * DB * Wᴴ)).trace := by
              simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [htrC]
    have hDdiag : Dρ ⊗ₖ DO = Matrix.diagonal (fun ab : Fin d × Fin d =>
        (((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2 : ℝ) : ℂ)) := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      simp only [Dρ, DO, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Function.comp_apply]
      by_cases h1 : r1 = c1
      · by_cases h2 : r2 = c2
        · subst h1; subst h2; simp
        · have hne : (r1, r2) ≠ (c1, c2) := fun h => h2 (congrArg Prod.snd h)
          simp [h2, hne]
      · have hne : (r1, r2) ≠ (c1, c2) := fun h => h1 (congrArg Prod.fst h)
        simp [h1, hne]
    rw [hDdiag]
    have hW_entry : ∀ ab : Fin d × Fin d,
        ((W * DB * Wᴴ) ab ab) = ∑ k : Fin d × Fin d,
          (B.H.eigenvalues k : ℂ) * (W ab k * star (W ab k)) := by
      intro ab
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      ring
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
    simp_rw [hW_entry, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun ab _ => ?_
    have h1 : (((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2 : ℝ) : ℂ) *
        ((B.H.eigenvalues k : ℂ) * (W ab k * star (W ab k))) =
        ((B.H.eigenvalues k * ((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2) : ℝ) : ℂ) *
          (W ab k * star (W ab k)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, re_mul_star_self]; ring
  have hdual_le : |(((ρ ⊗ₖ O.mat) * B.mat).trace).re| ≤ traceNormHerm B * opNormO := by
    rw [htr_expand]
    calc
      |∑ k : Fin d × Fin d, B.H.eigenvalues k *
          (∑ ab : Fin d × Fin d, Complex.normSq (W ab k) *
            ((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2))|
          ≤ ∑ k : Fin d × Fin d, |B.H.eigenvalues k *
              (∑ ab : Fin d × Fin d, Complex.normSq (W ab k) *
                ((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d × Fin d, |B.H.eigenvalues k| * opNormO := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc
              |∑ ab : Fin d × Fin d, Complex.normSq (W ab k) *
                  ((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2)|
                  ≤ ∑ ab : Fin d × Fin d, |Complex.normSq (W ab k) *
                      ((densityHerm ρ hρ).H.eigenvalues ab.1 * O.H.eigenvalues ab.2)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ ab : Fin d × Fin d, Complex.normSq (W ab k) * opNormO := by
                    refine Finset.sum_le_sum fun ab _ => ?_
                    rw [abs_mul, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _),
                      abs_of_nonneg (hρ_eig_nn ab.1)]
                    have hprod : (densityHerm ρ hρ).H.eigenvalues ab.1 * |O.H.eigenvalues ab.2| ≤
                        1 * opNormO :=
                      mul_le_mul (hρ_eig_le_one ab.1) (hop ab.2) (abs_nonneg _) zero_le_one
                    exact mul_le_mul_of_nonneg_left (by linarith) (Complex.normSq_nonneg _)
              _ = (∑ ab : Fin d × Fin d, Complex.normSq (W ab k)) * opNormO :=
                    (Finset.sum_mul _ _ _).symm
              _ = opNormO := by rw [hW_col k, one_mul]
      _ = traceNormHerm B * opNormO := (Finset.sum_mul _ _ _).symm
  rw [habs_eq]
  have htd : 2 * traceDist2 E = traceNormHerm B := by unfold traceDist2; ring
  calc
    (d : ℝ) * ((d : ℝ) + 1) * |(((ρ ⊗ₖ O.mat) * B.mat).trace).re|
        ≤ (d : ℝ) * ((d : ℝ) + 1) * (traceNormHerm B * opNormO) :=
          mul_le_mul_of_nonneg_left hdual_le hpos_dd1
    _ = 2 * (d : ℝ) * ((d : ℝ) + 1) * traceDist2 E * opNormO := by rw [← htd]; ring

/-! ## Section 2: Repaired Theorem 2 — Multi-Block Product-3-Design Variance Bounds (SM Eqs. (S42)–(S49)) -/

/-- General finite-index POVM and Hermitian shadow dual on an arbitrary finite basis type `α`
(used for recursive multi-block products without dependent `Fin` reindexing). -/
structure BlockPOVM (J α : Type) [Fintype J] [Fintype α] [DecidableEq α] where
  effect : J → Matrix α α ℂ
  shadow : J → Matrix α α ℂ
  effect_psd : ∀ m, (effect m).PosSemidef
  effect_sum : (∑ m : J, effect m) = 1
  shadow_herm : ∀ m, (shadow m).IsHermitian
  dual_reconstruct : ∀ O : Matrix α α ℂ, O.IsHermitian →
    (∑ m : J, ((O * shadow m).trace.re : ℂ) • effect m) = O

/-- Uncentered second moment of a `BlockPOVM` on any operator `ρ` and Hermitian `O`. -/
def blockRawSecondMoment {J α : Type} [Fintype J] [Fintype α] [DecidableEq α]
    (P : BlockPOVM J α) (ρ O : Matrix α α ℂ) : ℝ :=
  ∑ m : J, (P.effect m * ρ).trace.re * ((O * P.shadow m).trace.re) ^ 2

/-- Single-block `BlockPOVM` constructed from any rank-1 weighted 2-design `(E, R)` on `Fin d`
with universal 2-design shadow `M⁻¹(F̃_m) = (d + 1) F̃_m - I`. -/
def singleBlockPOVM {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h2 : IsWeighted2Design R) :
    BlockPOVM J (Fin d) where
  effect m := E.effect m
  shadow m := (twoDesignFrameInv d (normEffect E m)).mat
  effect_psd m := E.effect_posSemidef m
  effect_sum := E.effect_sum
  shadow_herm m := (twoDesignFrameInv d (normEffect E m)).H
  dual_reconstruct O hO := by
    rcases (weighted2Design_frameOp_and_inv hd R h2).2 with ⟨hIC, hinv_eq⟩
    let Oh : HermitianMat (Fin d) ℂ := ⟨O, hO⟩
    have hrec := (optimalDualVec_reconstruct_and_unbiased E hIC Oh).1
    have hmat := congrArg HermitianMat.mat hrec
    rw [HermitianMat.mat_finset_sum] at hmat
    refine Eq.trans ?_ hmat
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsc : (O * (twoDesignFrameInv d (normEffect E m)).mat).trace.re =
        optimalDualVec E hIC Oh m := by
      have h1 : (O * (twoDesignFrameInv d (normEffect E m)).mat).trace.re =
          ⟪Oh, twoDesignFrameInv d (normEffect E m)⟫_ℝ :=
        (HermitianMat.inner_eq_re_trace Oh (twoDesignFrameInv d (normEffect E m))).symm
      rw [h1, ← twoDesignFrameInv_selfAdjoint, ← hinv_eq]; rfl
    rw [hsc]
    change ((optimalDualVec E hIC Oh m : ℝ) : ℂ) • E.effect m =
      ((optimalDualVec E hIC Oh m : ℝ) • effectVector E m).mat
    rw [HermitianMat.mat_smul]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl

/-- Tensor product of two `BlockPOVM`s on `α × β`. -/
def prodBlockPOVM {J1 J2 α β : Type} [Fintype J1] [Fintype J2]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P1 : BlockPOVM J1 α) (P2 : BlockPOVM J2 β) : BlockPOVM (J1 × J2) (α × β) where
  effect m := P1.effect m.1 ⊗ₖ P2.effect m.2
  shadow m := P1.shadow m.1 ⊗ₖ P2.shadow m.2
  effect_psd m := (P1.effect_psd m.1).kronecker (P2.effect_psd m.2)
  effect_sum := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ m1 : J1, (∑ m2 : J2, P1.effect m1 ⊗ₖ P2.effect m2) =
        P1.effect m1 ⊗ₖ (∑ m2 : J2, P2.effect m2) := by
      intro m1; ext ⟨r1, r2⟩ ⟨c1, c2⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    simp_rw [h1, P2.effect_sum]
    have h2 : (∑ m1 : J1, P1.effect m1 ⊗ₖ (1 : Matrix β β ℂ)) =
        (∑ m1 : J1, P1.effect m1) ⊗ₖ (1 : Matrix β β ℂ) := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h2, P1.effect_sum, Matrix.one_kronecker_one]
  shadow_herm m := by
    change (P1.shadow m.1 ⊗ₖ P2.shadow m.2)ᴴ = P1.shadow m.1 ⊗ₖ P2.shadow m.2
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    have h1 := congrFun (congrFun (P1.shadow_herm m.1).eq r1) c1
    have h2 := congrFun (congrFun (P2.shadow_herm m.2).eq r2) c2
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2]
  dual_reconstruct O hO := by
    -- Partial contraction with P2.shadow m2 gives Hermitian matrix on α
    let O2 : J2 → Matrix α α ℂ := fun m2 =>
      Matrix.of fun a a' => ∑ b : β, ∑ b' : β, O (a, b) (a', b') * P2.shadow m2 b' b
    have hO2_herm : ∀ m2 : J2, (O2 m2).IsHermitian := by
      intro m2
      change (O2 m2)ᴴ = O2 m2
      ext a a'
      simp only [Matrix.conjTranspose_apply, O2, Matrix.of_apply, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      have ho := congrFun (congrFun hO.eq (a, b)) (a', b')
      have hs := congrFun (congrFun (P2.shadow_herm m2).eq b') b
      simp only [Matrix.conjTranspose_apply] at ho hs
      rw [ho, hs]
    have htr : ∀ (m1 : J1) (m2 : J2),
        (O * (P1.shadow m1 ⊗ₖ P2.shadow m2)).trace = (O2 m2 * P1.shadow m1).trace := by
      intro m1 m2
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        O2, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hswap : ∀ b : β,
          (∑ x : α × β, O (a, b) x * (P1.shadow m1 x.1 a * P2.shadow m2 x.2 b)) =
            ∑ a' : α, (∑ b' : β, O (a, b) (a', b') * P2.shadow m2 b' b) * P1.shadow m1 a' a := by
        intro b
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => by ring
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => by rw [Finset.sum_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ m2 : J2,
        (∑ m1 : J1, (((O * (P1.shadow m1 ⊗ₖ P2.shadow m2)).trace.re : ℝ) : ℂ) •
          (P1.effect m1 ⊗ₖ P2.effect m2)) = O2 m2 ⊗ₖ P2.effect m2 := by
      intro m2
      have h1 := P1.dual_reconstruct (O2 m2) (hO2_herm m2)
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      have h2 := congrFun (congrFun h1 r1) c1
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h2
      calc
        ∑ m1 : J1, (((O * (P1.shadow m1 ⊗ₖ P2.shadow m2)).trace.re : ℝ) : ℂ) *
            (P1.effect m1 r1 c1 * P2.effect m2 r2 c2)
            = (∑ m1 : J1, (((O2 m2 * P1.shadow m1).trace.re : ℝ) : ℂ) * P1.effect m1 r1 c1) *
                P2.effect m2 r2 c2 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m1 _ => by rw [htr m1 m2]; ring
        _ = O2 m2 r1 c1 * P2.effect m2 r2 c2 := by rw [h2]
    simp_rw [hinner]
    -- Now use P2.dual_reconstruct on each (r1, c1)-fiber (Hermitian decomposition!)
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    let A : Matrix β β ℂ := Matrix.of fun b b' => O (r1, b) (c1, b')
    let H1 : Matrix β β ℂ := ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)
    let H2 : Matrix β β ℂ := ((-(1 / 2 : ℝ) : ℂ) * Complex.I) • (A - Aᴴ)
    have hH1 : H1.IsHermitian := by
      change H1ᴴ = H1
      simp only [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]
    have hH2 : H2.IsHermitian := by
      change H2ᴴ = H2
      simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, map_mul, map_neg,
        Complex.conj_ofReal, Complex.conj_I]
      ext i j; simp; ring
    have hA : A = H1 + Complex.I • H2 := by
      ext i j
      have hH1e : H1 i j = ((1 / 2 : ℝ) : ℂ) * (A i j + Aᴴ i j) := by simp [H1]; ring
      have hH2e : H2 i j = ((-(1 / 2 : ℝ) : ℂ) * Complex.I) * (A i j - Aᴴ i j) := by simp [H2]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hH1e, hH2e]
      push_cast
      linear_combination (1 / 2 : ℂ) * (A i j - Aᴴ i j) * Complex.I_mul_I
    have hO2_tr : ∀ m2 : J2, O2 m2 r1 c1 =
        ((H1 * P2.shadow m2).trace.re : ℂ) + Complex.I * ((H2 * P2.shadow m2).trace.re : ℂ) := by
      intro m2
      have hO2A : O2 m2 r1 c1 = (A * P2.shadow m2).trace := by
        simp only [O2, A, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hreal : ∀ H : Matrix β β ℂ, H.IsHermitian →
          (H * P2.shadow m2).trace = ((H * P2.shadow m2).trace.re : ℂ) := by
        intro H hH
        have hc : star (H * P2.shadow m2).trace = (H * P2.shadow m2).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (P2.shadow_herm m2).eq,
            hH.eq, Matrix.trace_mul_comm]
        exact (Complex.conj_eq_iff_re.mp hc).symm
      rw [hO2A, hA, Matrix.add_mul, Matrix.trace_add, hreal H1 hH1,
        Matrix.smul_mul Complex.I H2 (P2.shadow m2), Matrix.trace_smul, smul_eq_mul, hreal H2 hH2]
      simp only [Complex.ofReal_re]
    have hrec1 := congrFun (congrFun (P2.dual_reconstruct H1 hH1) r2) c2
    have hrec2 := congrFun (congrFun (P2.dual_reconstruct H2 hH2) r2) c2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hrec1 hrec2
    calc
      ∑ m2 : J2, O2 m2 r1 c1 * P2.effect m2 r2 c2
          = (∑ m2 : J2, ((H1 * P2.shadow m2).trace.re : ℂ) * P2.effect m2 r2 c2) +
            Complex.I * (∑ m2 : J2, ((H2 * P2.shadow m2).trace.re : ℂ) * P2.effect m2 r2 c2) := by
            simp_rw [hO2_tr, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun m2 _ => by ring
      _ = H1 r2 c2 + Complex.I * H2 r2 c2 := by rw [hrec1, hrec2]
      _ = A r2 c2 := by rw [hA]; simp
      _ = O (r1, r2) (c1, c2) := rfl

/-- Exact unbiasedness of any `BlockPOVM` on any state `ρ` and Hermitian `O`. -/
theorem blockPOVM_unbiased {J α : Type} [Fintype J] [Fintype α] [DecidableEq α]
    (P : BlockPOVM J α) (ρ O : Matrix α α ℂ) (hO : O.IsHermitian) :
    (∑ m : J, (P.effect m * ρ).trace.re * (O * P.shadow m).trace.re) = (O * ρ).trace.re := by
  have hrec := P.dual_reconstruct O hO
  have htrC : (∑ m : J, (((O * P.shadow m).trace.re : ℝ) : ℂ) * (P.effect m * ρ).trace) =
      (O * ρ).trace := by
    calc
      ∑ m : J, (((O * P.shadow m).trace.re : ℝ) : ℂ) * (P.effect m * ρ).trace
          = ((∑ m : J, (((O * P.shadow m).trace.re : ℝ) : ℂ) • P.effect m) * ρ).trace := by
            rw [Matrix.sum_mul, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun m _ => by
              rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (O * ρ).trace := by rw [hrec]
  have hre := congrArg Complex.re htrC
  rw [Complex.re_sum] at hre
  have hterm : ∀ m : J,
      ((((O * P.shadow m).trace.re : ℝ) : ℂ) * (P.effect m * ρ).trace).re =
        (P.effect m * ρ).trace.re * (O * P.shadow m).trace.re := by
    intro m
    rw [Complex.re_ofReal_mul, mul_comm]
  simp_rw [hterm] at hre
  exact hre

/-- **One-Step Multi-Block Product-POVM Variance Contraction**:
Given a single-block weighted 3-design `(E1, R1)` on `Fin d1` with single-block constant `C1 ≥ 0`
(i.e. `C1 = 3`, or `1 + √2/2` for `d1 = 2`, or `2` for `d1 = 3`) and ANY remaining `BlockPOVM` `P2`
on `β` obeying `blockRawSecondMoment P2 σ H ≤ K2 * (H * H).trace.re` for all density matrices `σ`
and Hermitian `H` (`K2 ≥ 0`), the product `prodBlockPOVM (singleBlockPOVM hd1 R1 h2) P2` obeys
`blockRawSecondMoment Pprod ρ O ≤ (C1 * K2) * (O * O).trace.re` for EVERY entangled density
matrix `ρ` and EVERY Hermitian observable `O` on `Fin d1 × β`! -/
theorem productPOVM_second_moment_step {J1 J2 β : Type} [Fintype J1] [Fintype J2]
    [Fintype β] [DecidableEq β] {d1 : ℕ} (hd1 : 1 ≤ d1)
    {E1 : FinitePOVM J1 d1} (R1 : RankOneDecomp E1) (h3 : IsWeighted3Design R1)
    (P2 : BlockPOVM J2 β) {C1 K2 : ℝ} (_hC1_nn : 0 ≤ C1) (hK2_nn : 0 ≤ K2)
    (h1_bound : ∀ (ρ1 : Operator d1) (hρ1 : IsDensityOperator ρ1) (A : Operator d1),
      (∑ m1 : J1, ⟪effectVector E1 m1, densityHerm ρ1 hρ1⟫_ℝ *
        Complex.normSq ((A * (twoDesignFrameInv d1 (normEffect E1 m1)).mat).trace)) ≤
        C1 * (Aᴴ * A).trace.re)
    (h2_bound : ∀ (σ : Matrix β β ℂ), σ.PosSemidef → σ.trace = 1 →
      ∀ (H : Matrix β β ℂ), H.IsHermitian →
        blockRawSecondMoment P2 σ H ≤ K2 * (H * H).trace.re)
    (ρ O : Matrix (Fin d1 × β) (Fin d1 × β) ℂ) (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (hO_herm : O.IsHermitian) :
    blockRawSecondMoment
      (prodBlockPOVM (singleBlockPOVM hd1 R1 (weighted3Design_isWeighted2Design R1 h3)) P2) ρ O ≤
      (C1 * K2) * (O * O).trace.re := by
  let h2 := weighted3Design_isWeighted2Design R1 h3
  let P1 := singleBlockPOVM hd1 R1 h2
  -- First, scale homogeneity of h2_bound to arbitrary PSD σ (not necessarily trace 1)
  have h2_psd : ∀ (σ : Matrix β β ℂ), σ.PosSemidef →
      ∀ (H : Matrix β β ℂ), H.IsHermitian →
        blockRawSecondMoment P2 σ H ≤ K2 * σ.trace.re * (H * H).trace.re := by
    intro σ hσ H hH
    have htr_nn : 0 ≤ σ.trace.re := (RCLike.nonneg_iff.mp hσ.trace_nonneg).1
    have htr_im : σ.trace.im = 0 := (RCLike.nonneg_iff.mp hσ.trace_nonneg).2
    by_cases ht0 : σ.trace.re = 0
    · have htC : σ.trace = 0 := Complex.ext ht0 htr_im
      have hσ0 : σ = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hσ).mp htC
      simp [blockRawSecondMoment, hσ0]
    · have ht_pos : 0 < σ.trace.re := lt_of_le_of_ne htr_nn (Ne.symm ht0)
      let σ1 : Matrix β β ℂ := (((σ.trace.re)⁻¹ : ℝ) : ℂ) • σ
      have hσ1_psd : σ1.PosSemidef :=
        hσ.smul (RCLike.nonneg_iff.mpr ⟨inv_nonneg.mpr ht_pos.le, rfl⟩)
      have hσ1_tr : σ1.trace = 1 := by
        simp only [σ1, Matrix.trace_smul, smul_eq_mul]
        apply Complex.ext
        · rw [Complex.re_ofReal_mul, inv_mul_cancel₀ ht_pos.ne']; simp
        · rw [Complex.im_ofReal_mul, htr_im, mul_zero]; simp
      have hb := h2_bound σ1 hσ1_psd hσ1_tr H hH
      have hscale : blockRawSecondMoment P2 σ H = σ.trace.re * blockRawSecondMoment P2 σ1 H := by
        unfold blockRawSecondMoment
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        simp only [σ1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        field_simp [ht_pos.ne']
      rw [hscale]
      have hmul := mul_le_mul_of_nonneg_left hb ht_pos.le
      linarith
  -- Reduced state ρ1 = Tr_β(ρ) on block 1
  let ρ1 : Operator d1 := Matrix.of fun a a' => ∑ b : β, ρ (a, b) (a', b)
  have hρ1_psd : ρ1.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change ρ1ᴴ = ρ1
      ext a a'
      simp only [Matrix.conjTranspose_apply, ρ1, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hh := congrFun (congrFun hρ_psd.isHermitian.eq (a, b)) (a', b)
      simpa [Matrix.conjTranspose_apply] using hh
    · have hsum : star v ⬝ᵥ (ρ1 *ᵥ v) =
          ∑ b : β, star (fun x : Fin d1 × β => if x.2 = b then v x.1 else 0) ⬝ᵥ
            (ρ *ᵥ fun x : Fin d1 × β => if x.2 = b then v x.1 else 0) := by
        simp only [dotProduct, Matrix.mulVec, ρ1, Matrix.of_apply]
        have h1 : ∀ b : β,
            (∑ x : Fin d1 × β, star (if x.2 = b then v x.1 else 0) *
              ∑ y : Fin d1 × β, ρ x y * (if y.2 = b then v y.1 else 0)) =
            ∑ a : Fin d1, star (v a) * ∑ a' : Fin d1, ρ (a, b) (a', b) * v a' := by
          intro b
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single b]
          · simp only [ite_true]
            congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [hb']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro b' _ hb'; simp [hb']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp only [Pi.star_apply]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_mul _ _ _
      rw [hsum]
      exact Finset.sum_nonneg fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ_psd).2 _
  have hρ1_tr : ρ1.trace = 1 := by
    rw [← hρ_tr]
    simp only [Matrix.trace, Matrix.diag, ρ1, Matrix.of_apply, Fintype.sum_prod_type]
  have hρ1_dens : IsDensityOperator ρ1 := ⟨hρ1_psd, hρ1_tr⟩
  -- For each m1, define unnormalized conditional state σ_{m1} on β and contracted Hermitian O_{m1} on β
  let σ : J1 → Matrix β β ℂ := fun m1 =>
    Matrix.of fun b b' => ∑ a : Fin d1, ∑ a' : Fin d1, E1.effect m1 a' a * ρ (a, b) (a', b')
  let Om : J1 → Matrix β β ℂ := fun m1 =>
    Matrix.of fun b b' => ∑ a : Fin d1, ∑ a' : Fin d1, O (a, b) (a', b') * P1.shadow m1 a' a
  have hσ_psd : ∀ m1 : J1, (σ m1).PosSemidef := by
    intro m1
    -- Since E1.effect m1 is PSD, write E1.effect m1 = ∑ k, λ_k |u_k⟩⟨u_k| (spectral decomposition)
    let Em := effectVector E1 m1
    let Ue : Operator d1 := (Em.H.eigenvectorUnitary : Operator d1)
    let De : Operator d1 := Matrix.diagonal (RCLike.ofReal ∘ Em.H.eigenvalues)
    have hspec : E1.effect m1 = Ue * De * Ueᴴ := by
      have h1 := Em.H.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h1
      exact h1
    have heig_nn : ∀ k : Fin d1, 0 ≤ Em.H.eigenvalues k :=
      Em.H.posSemidef_iff_eigenvalues_nonneg.mp (E1.effect_posSemidef m1)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change (σ m1)ᴴ = σ m1
      ext b b'
      simp only [Matrix.conjTranspose_apply, σ, Matrix.of_apply, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      have he := congrFun (congrFun (E1.effect_posSemidef m1).isHermitian.eq a') a
      have hr := congrFun (congrFun hρ_psd.isHermitian.eq (a, b)) (a', b')
      simp only [Matrix.conjTranspose_apply] at he hr
      rw [he, hr, mul_comm]
    · -- Express star v ⬝ᵥ (σ m1 *ᵥ v) = ∑ k, λ_k * star (w_k) ⬝ᵥ (ρ *ᵥ w_k) ≥ 0
      let w : Fin d1 → (Fin d1 × β → ℂ) := fun k x => Ue x.1 k * v x.2
      have hquad : star v ⬝ᵥ (σ m1 *ᵥ v) =
          ∑ k : Fin d1, (Em.H.eigenvalues k : ℂ) * (star (w k) ⬝ᵥ (ρ *ᵥ w k)) := by
        have hEentry : ∀ a' a : Fin d1,
            E1.effect m1 a' a = ∑ k : Fin d1, (Em.H.eigenvalues k : ℂ) * (Ue a' k * star (Ue a k)) := by
          intro a' a
          rw [hspec, Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
          simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          ring
        have hR : ∀ k : Fin d1,
            star (w k) ⬝ᵥ (ρ *ᵥ w k) =
              ∑ b : β, ∑ b' : β, ∑ a : Fin d1, ∑ a' : Fin d1,
                star (v b) * (Ue a' k * star (Ue a k) * ρ (a, b) (a', b') * v b') := by
          intro k
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, star_mul']
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun a' _ => by ring
        have hL : star v ⬝ᵥ (σ m1 *ᵥ v) =
            ∑ k : Fin d1, (Em.H.eigenvalues k : ℂ) *
              (∑ b : β, ∑ b' : β, ∑ a : Fin d1, ∑ a' : Fin d1,
                star (v b) * (Ue a' k * star (Ue a k) * ρ (a, b) (a', b') * v b')) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, σ, Matrix.of_apply]
          simp_rw [hEentry]
          have hexp : ∀ b b' : β,
              star (v b) * ((∑ a : Fin d1, ∑ a' : Fin d1,
                (∑ k : Fin d1, (Em.H.eigenvalues k : ℂ) * (Ue a' k * star (Ue a k))) *
                  ρ (a, b) (a', b')) * v b') =
              ∑ k : Fin d1, ∑ a : Fin d1, ∑ a' : Fin d1,
                (Em.H.eigenvalues k : ℂ) *
                  (star (v b) * (Ue a' k * star (Ue a k) * ρ (a, b) (a', b') * v b')) := by
            intro b b'
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun a' _ => by ring
          simp_rw [Finset.mul_sum, hexp]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hL]
        exact Finset.sum_congr rfl fun k _ => by rw [hR k]
      rw [hquad]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (RCLike.nonneg_iff.mpr ⟨heig_nn k, rfl⟩)
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ_psd).2 (w k))
  have hσ_tr : ∀ m1 : J1, (σ m1).trace.re = ⟪effectVector E1 m1, densityHerm ρ1 hρ1_dens⟫_ℝ := by
    intro m1
    rw [HermitianMat.inner_eq_re_trace]
    change (σ m1).trace.re = (E1.effect m1 * ρ1).trace.re
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, σ, ρ1, Matrix.of_apply]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hOm_herm : ∀ m1 : J1, (Om m1).IsHermitian := by
    intro m1
    change (Om m1)ᴴ = Om m1
    ext b b'
    simp only [Matrix.conjTranspose_apply, Om, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    have ho := congrFun (congrFun hO_herm.eq (a, b)) (a', b')
    have hs := congrFun (congrFun (P1.shadow_herm m1).eq a') a
    simp only [Matrix.conjTranspose_apply] at ho hs
    rw [ho, hs, mul_comm]
  have htr_eff : ∀ m1 m2,
      ((P1.effect m1 ⊗ₖ P2.effect m2) * ρ).trace = (P2.effect m2 * σ m1).trace := by
    intro m1 m2
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      σ, Matrix.of_apply, P1, singleBlockPOVM]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ a' : Fin d1,
        (∑ x : Fin d1 × β, (E1.effect m1 a' x.1 * P2.effect m2 b x.2) * ρ x (a', b)) =
          ∑ b' : β, P2.effect m2 b b' * (∑ a : Fin d1, E1.effect m1 a' a * ρ (a, b') (a', b)) := by
      intro a'
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have htr_obs : ∀ m1 m2,
      (O * (P1.shadow m1 ⊗ₖ P2.shadow m2)).trace = (Om m1 * P2.shadow m2).trace := by
    intro m1 m2
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Om, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ a : Fin d1,
        (∑ x : Fin d1 × β, O (a, b) x * (P1.shadow m1 x.1 a * P2.shadow m2 x.2 b)) =
          ∑ b' : β, (∑ a' : Fin d1, O (a, b) (a', b') * P1.shadow m1 a' a) * P2.shadow m2 b' b := by
      intro a
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => (Finset.sum_mul _ _ _).symm
  -- Step 1: Sum over m2 first using h2_psd
  have hstep1 : blockRawSecondMoment (prodBlockPOVM P1 P2) ρ O ≤
      K2 * ∑ m1 : J1, ⟪effectVector E1 m1, densityHerm ρ1 hρ1_dens⟫_ℝ *
        (Om m1 * Om m1).trace.re := by
    unfold blockRawSecondMoment
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun m1 _ => ?_
    have hinner : (∑ m2 : J2, ((P1.effect m1 ⊗ₖ P2.effect m2) * ρ).trace.re *
        ((O * (P1.shadow m1 ⊗ₖ P2.shadow m2)).trace.re) ^ 2) =
        blockRawSecondMoment P2 (σ m1) (Om m1) := by
      unfold blockRawSecondMoment
      refine Finset.sum_congr rfl fun m2 _ => by rw [htr_eff m1 m2, htr_obs m1 m2]
    change (∑ m2 : J2, ((P1.effect m1 ⊗ₖ P2.effect m2) * ρ).trace.re *
        ((O * (P1.shadow m1 ⊗ₖ P2.shadow m2)).trace.re) ^ 2) ≤ _
    rw [hinner, ← hσ_tr m1, ← mul_assoc]
    exact h2_psd (σ m1) (hσ_psd m1) (Om m1) (hOm_herm m1)
  -- Step 2: Expand (Om m1 * Om m1).trace.re = ∑_{b, b'} |Tr(O^{(b, b')} * P1.shadow m1)|^2 and apply h1_bound
  let Ofib : β → β → Operator d1 := fun b b' => Matrix.of fun a a' => O (a, b) (a', b')
  have hOm_sq : ∀ m1 : J1,
      (Om m1 * Om m1).trace.re =
        ∑ b : β, ∑ b' : β, Complex.normSq ((Ofib b b' * (twoDesignFrameInv d1 (normEffect E1 m1)).mat).trace) := by
    intro m1
    have hentry : ∀ b b' : β,
        Om m1 b b' = (Ofib b b' * (twoDesignFrameInv d1 (normEffect E1 m1)).mat).trace := by
      intro b b'
      simp only [Om, Ofib, P1, singleBlockPOVM, Matrix.of_apply, Matrix.trace, Matrix.diag,
        Matrix.mul_apply]
    conv_lhs => simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    have hh := congrFun (congrFun (hOm_herm m1).eq b') b
    simp only [Matrix.conjTranspose_apply] at hh
    rw [← hh, re_mul_star_self, hentry b b']
  have hstep2 : (∑ m1 : J1, ⟪effectVector E1 m1, densityHerm ρ1 hρ1_dens⟫_ℝ *
      (Om m1 * Om m1).trace.re) ≤ C1 * (O * O).trace.re := by
    simp_rw [hOm_sq, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    have hO_hs : (O * O).trace.re = ∑ b : β, ∑ b' : β, ((Ofib b b')ᴴ * Ofib b b').trace.re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Ofib, Matrix.conjTranspose_apply,
        Matrix.of_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => ?_
      have ho := congrFun (congrFun hO_herm.eq (a', b')) (a, b)
      simp only [Matrix.conjTranspose_apply] at ho
      rw [← ho, mul_comm]
    rw [hO_hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b' _ => h1_bound ρ1 hρ1_dens (Ofib b b')
  calc
    blockRawSecondMoment (prodBlockPOVM P1 P2) ρ O
        ≤ K2 * ∑ m1 : J1, ⟪effectVector E1 m1, densityHerm ρ1 hρ1_dens⟫_ℝ *
            (Om m1 * Om m1).trace.re := hstep1
    _ ≤ K2 * (C1 * (O * O).trace.re) := mul_le_mul_of_nonneg_left hstep2 hK2_nn
    _ = (C1 * K2) * (O * O).trace.re := by ring

/-- Recursive Hilbert space index type for a list of local block dimensions `ds : List ℕ`. -/
@[reducible] def BlockSpace : List ℕ → Type
  | [] => Unit
  | d :: ds => Fin d × BlockSpace ds

instance instFintypeBlockSpace : ∀ ds : List ℕ, Fintype (BlockSpace ds)
  | [] => inferInstanceAs (Fintype Unit)
  | d :: ds => @instFintypeProd (Fin d) (BlockSpace ds) _ (instFintypeBlockSpace ds)

instance instDecidableEqBlockSpace : ∀ ds : List ℕ, DecidableEq (BlockSpace ds)
  | [] => inferInstanceAs (DecidableEq Unit)
  | d :: ds => @instDecidableEqProd (Fin d) (BlockSpace ds) _ (instDecidableEqBlockSpace ds)

/-- Product of block dimensions `∏_{j ∈ T} d_j`. -/
def blockDimProd : List ℕ → ℕ
  | [] => 1
  | d :: ds => d * blockDimProd ds

theorem card_blockSpace (ds : List ℕ) : Fintype.card (BlockSpace ds) = blockDimProd ds := by
  induction ds with
  | nil => exact Fintype.card_punit
  | cons d ds ih =>
    change Fintype.card (Fin d × BlockSpace ds) = d * blockDimProd ds
    rw [Fintype.card_prod, Fintype.card_fin, ih]

/-- Recursive tuple of per-block rank-1 weighted 3-design POVMs for a list of block dimensions. -/
inductive Block3DesignFamily : List ℕ → Type 1
  | nil : Block3DesignFamily []
  | cons {J : Type} (instJ : Fintype J) {d : ℕ} (hd : 1 ≤ d)
      (E : FinitePOVM J d) (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
      {ds : List ℕ} (rest : Block3DesignFamily ds) :
      Block3DesignFamily (d :: ds)

/-- Outcome index type of a `Block3DesignFamily`. -/
@[reducible] def Block3DesignFamily.Outcome : {ds : List ℕ} → Block3DesignFamily ds → Type
  | _, .nil => Unit
  | _, .cons (J := J) _ _ _ _ _ rest => J × rest.Outcome

instance Block3DesignFamily.instFintypeOutcome :
    ∀ {ds : List ℕ} (F : Block3DesignFamily ds), Fintype F.Outcome
  | _, .nil => inferInstanceAs (Fintype Unit)
  | _, .cons (J := J) instJ _ _ _ _ rest =>
      @instFintypeProd J rest.Outcome instJ (Block3DesignFamily.instFintypeOutcome rest)

/-- Product `BlockPOVM` assembled from a `Block3DesignFamily`. -/
def Block3DesignFamily.toBlockPOVM :
    {ds : List ℕ} → (F : Block3DesignFamily ds) → BlockPOVM F.Outcome (BlockSpace ds)
  | _, .nil =>
      { effect := fun _ => (1 : Matrix Unit Unit ℂ)
        shadow := fun _ => (1 : Matrix Unit Unit ℂ)
        effect_psd := fun _ => Matrix.PosSemidef.one
        effect_sum := by
          change (∑ _ : Unit, (1 : Matrix Unit Unit ℂ)) = 1
          simp
        shadow_herm := fun _ => Matrix.isHermitian_one
        dual_reconstruct := fun O hO => by
          dsimp only [BlockSpace] at O hO
          ext ⟨⟩ ⟨⟩
          change (∑ _ : Unit, (((O * 1).trace.re : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) () () = O () ()
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
            Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
          have hc : star (O () ()) = O () () := by
            have hh := congrFun (congrFun hO.eq ()) ()
            simpa using hh
          exact Complex.conj_eq_iff_re.mp hc }
  | _, .cons instJ hd _ R h3 rest =>
      letI := instJ
      prodBlockPOVM (singleBlockPOVM hd R (weighted3Design_isWeighted2Design R h3)) rest.toBlockPOVM

/-- **Repaired Theorem 2 (SM Eqs. (S42)–(S49))**:
For ANY finite list of local blocks `ds` (support size `|T| = ds.length`), ANY product of
blockwise weighted 3-designs `F : Block3DesignFamily ds`, ANY (possibly entangled!) density state
`ρ` on `BlockSpace ds`, and ANY Hermitian observable `O` with spectral norm `‖O‖_∞ ≤ opNormO`:
1. **General blocks (`d_j ≥ 1`)**:
   `Var(Ô) ≤ S_2(ρ, O) ≤ 3^{|T|} Tr(O²) ≤ (∏_{j ∈ T} (3 d_j)) opNormO²`
   (and for `M` shots, divide by `M`);
2. **Qubit blocks (`∀ d ∈ ds, d = 2`)**:
   `Var(Ô) ≤ S_2(ρ, O) ≤ (1 + √2 / 2)^{|T|} Tr(O²) ≤ (2 + √2)^{|T|} opNormO² < 3.415^{|T|} opNormO² < 3.747^{|T|} opNormO² < 4^{|T|} opNormO²`;
3. **Qutrit blocks (`∀ d ∈ ds, d = 3`)**:
   `Var(Ô) ≤ S_2(ρ, O) ≤ 2^{|T|} Tr(O²) ≤ 6^{|T|} opNormO²`. -/
theorem blockProduct3Design_variance_bounds {ds : List ℕ} (F : Block3DesignFamily ds)
    (ρ O : Matrix (BlockSpace ds) (BlockSpace ds) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hO_herm : O.IsHermitian)
    {opNormO : ℝ} (hop_nn : 0 ≤ opNormO)
    (hop : ∀ k : BlockSpace ds, |hO_herm.eigenvalues k| ≤ opNormO) :
    let raw := blockRawSecondMoment F.toBlockPOVM ρ O
    let var := raw - ((O * ρ).trace.re) ^ 2
    var ≤ raw ∧
    raw ≤ (3 : ℝ) ^ ds.length * (O * O).trace.re ∧
    raw ≤ (3 : ℝ) ^ ds.length * (blockDimProd ds : ℝ) * opNormO ^ 2 ∧
    ((∀ d ∈ ds, d = 2) →
      raw ≤ (1 + Real.sqrt 2 / 2) ^ ds.length * (O * O).trace.re ∧
      raw ≤ (2 + Real.sqrt 2) ^ ds.length * opNormO ^ 2 ∧
      raw ≤ (3.415 : ℝ) ^ ds.length * opNormO ^ 2 ∧
      raw ≤ (3.747 : ℝ) ^ ds.length * opNormO ^ 2 ∧
      raw ≤ (4 : ℝ) ^ ds.length * opNormO ^ 2) ∧
    ((∀ d ∈ ds, d = 3) →
      raw ≤ (2 : ℝ) ^ ds.length * (O * O).trace.re ∧
      raw ≤ (6 : ℝ) ^ ds.length * opNormO ^ 2) := by
  dsimp only
  -- First prove (O * O).trace.re ≤ (blockDimProd ds) * opNormO^2
  have hOO_le : (O * O).trace.re ≤ (blockDimProd ds : ℝ) * opNormO ^ 2 := by
    let U : Matrix (BlockSpace ds) (BlockSpace ds) ℂ := (hO_herm.eigenvectorUnitary : Matrix _ _ ℂ)
    let D : Matrix (BlockSpace ds) (BlockSpace ds) ℂ :=
      Matrix.diagonal (RCLike.ofReal ∘ hO_herm.eigenvalues)
    have hspec : O = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hO_herm.spectral_theorem
    have hU_l : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hO_herm.eigenvectorUnitary
    have htr : (O * O).trace.re = ∑ k : BlockSpace ds, (hO_herm.eigenvalues k) ^ 2 := by
      have hO2 : O * O = U * (D * D) * Uᴴ := by
        calc
          O * O = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hspec]
          _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (D * D) * Uᴴ := by rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have ht : (O * O).trace = (D * D).trace := by
        calc
          (O * O).trace = (U * (D * D) * Uᴴ).trace := by rw [hO2]
          _ = (Uᴴ * (U * (D * D))).trace := by rw [Matrix.trace_mul_comm]
          _ = ((Uᴴ * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
          _ = (D * D).trace := by rw [hU_l, Matrix.one_mul]
      rw [ht]
      simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, sq]
    rw [htr]
    calc
      ∑ k : BlockSpace ds, (hO_herm.eigenvalues k) ^ 2
          ≤ ∑ _k : BlockSpace ds, opNormO ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 := hop k
            have h2 : |hO_herm.eigenvalues k| ^ 2 ≤ opNormO ^ 2 :=
              sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hop_nn]; exact h1)
            simpa [sq_abs] using h2
      _ = (Fintype.card (BlockSpace ds) : ℝ) * opNormO ^ 2 := by simp
      _ = (blockDimProd ds : ℝ) * opNormO ^ 2 := by rw [card_blockSpace]
  have hraw_3 : ∀ {ds' : List ℕ} (F' : Block3DesignFamily ds')
      (ρ' O' : Matrix (BlockSpace ds') (BlockSpace ds') ℂ),
      ρ'.PosSemidef → ρ'.trace = 1 → O'.IsHermitian →
      blockRawSecondMoment F'.toBlockPOVM ρ' O' ≤ (3 : ℝ) ^ ds'.length * (O' * O').trace.re := by
    intro ds' F'
    induction F' with
    | nil =>
      intro ρ' O' _ htr' hO'
      dsimp only [BlockSpace] at ρ' O' htr' hO' ⊢
      have hreal : O' () () = ((O' () ()).re : ℂ) := by
        have hh := congrFun (congrFun hO'.eq ()) ()
        exact (Complex.conj_eq_iff_re.mp (by simpa [Matrix.conjTranspose_apply] using hh)).symm
      change (∑ _ : Unit, ((1 : Matrix Unit Unit ℂ) * ρ').trace.re * ((O' * 1).trace.re) ^ 2) ≤
        (3 : ℝ) ^ 0 * (O' * O').trace.re
      rw [Matrix.one_mul, Matrix.mul_one, htr']
      simp only [pow_zero, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Complex.one_re, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hreal]; simp [sq]
    | cons instJ hd E R h3 rest ih =>
      let _ := instJ
      intro ρ' O' hρ' htr' hO'
      have hstep := productPOVM_second_moment_step hd R h3 rest.toBlockPOVM
        (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ _)
        (fun ρ1 hρ1 A => (weighted3Design_complex_second_moment_le hd R h3 hρ1 A).1)
        (fun σ hσ hσt H hH => ih σ H hσ hσt hH)
        ρ' O' hρ' htr' hO'
      simpa [Block3DesignFamily.toBlockPOVM, pow_succ', mul_assoc] using hstep
  have hraw_2 : ∀ {ds' : List ℕ} (F' : Block3DesignFamily ds'), (∀ d ∈ ds', d = 2) →
      ∀ (ρ' O' : Matrix (BlockSpace ds') (BlockSpace ds') ℂ),
        ρ'.PosSemidef → ρ'.trace = 1 → O'.IsHermitian →
        blockRawSecondMoment F'.toBlockPOVM ρ' O' ≤
          (1 + Real.sqrt 2 / 2) ^ ds'.length * (O' * O').trace.re := by
    intro ds' F'
    induction F' with
    | nil =>
      intro _ ρ' O' _ htr' hO'
      dsimp only [BlockSpace] at ρ' O' htr' hO' ⊢
      have hreal : O' () () = ((O' () ()).re : ℂ) := by
        have hh := congrFun (congrFun hO'.eq ()) ()
        exact (Complex.conj_eq_iff_re.mp (by simpa [Matrix.conjTranspose_apply] using hh)).symm
      change (∑ _ : Unit, ((1 : Matrix Unit Unit ℂ) * ρ').trace.re * ((O' * 1).trace.re) ^ 2) ≤
        (1 + Real.sqrt 2 / 2) ^ 0 * (O' * O').trace.re
      rw [Matrix.one_mul, Matrix.mul_one, htr']
      simp only [pow_zero, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Complex.one_re, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hreal]; simp [sq]
    | cons instJ hd E R h3 rest ih =>
      let _ := instJ
      intro hall ρ' O' hρ' htr' hO'
      have hd2 : _ = 2 := hall _ (List.mem_cons_self ..)
      have hrest2 : ∀ d ∈ _, d = 2 := fun d hmem => hall d (List.mem_cons_of_mem _ hmem)
      have hC_nn : 0 ≤ (1 + Real.sqrt 2 / 2 : ℝ) := by positivity
      have hstep := productPOVM_second_moment_step hd R h3 rest.toBlockPOVM
        hC_nn (pow_nonneg hC_nn _)
        (fun ρ1 hρ1 A => (weighted3Design_complex_second_moment_le hd R h3 hρ1 A).2.1 hd2)
        (fun σ hσ hσt H hH => ih hrest2 σ H hσ hσt hH)
        ρ' O' hρ' htr' hO'
      simpa [Block3DesignFamily.toBlockPOVM, pow_succ', mul_assoc] using hstep
  have hraw_qutrit : ∀ {ds' : List ℕ} (F' : Block3DesignFamily ds'), (∀ d ∈ ds', d = 3) →
      ∀ (ρ' O' : Matrix (BlockSpace ds') (BlockSpace ds') ℂ),
        ρ'.PosSemidef → ρ'.trace = 1 → O'.IsHermitian →
        blockRawSecondMoment F'.toBlockPOVM ρ' O' ≤
          (2 : ℝ) ^ ds'.length * (O' * O').trace.re := by
    intro ds' F'
    induction F' with
    | nil =>
      intro _ ρ' O' _ htr' hO'
      dsimp only [BlockSpace] at ρ' O' htr' hO' ⊢
      have hreal : O' () () = ((O' () ()).re : ℂ) := by
        have hh := congrFun (congrFun hO'.eq ()) ()
        exact (Complex.conj_eq_iff_re.mp (by simpa [Matrix.conjTranspose_apply] using hh)).symm
      change (∑ _ : Unit, ((1 : Matrix Unit Unit ℂ) * ρ').trace.re * ((O' * 1).trace.re) ^ 2) ≤
        (2 : ℝ) ^ 0 * (O' * O').trace.re
      rw [Matrix.one_mul, Matrix.mul_one, htr']
      simp only [pow_zero, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Complex.one_re, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hreal]; simp [sq]
    | cons instJ hd E R h3 rest ih =>
      let _ := instJ
      intro hall ρ' O' hρ' htr' hO'
      have hd3 : _ = 3 := hall _ (List.mem_cons_self ..)
      have hrest3 : ∀ d ∈ _, d = 3 := fun d hmem => hall d (List.mem_cons_of_mem _ hmem)
      have hstep := productPOVM_second_moment_step hd R h3 rest.toBlockPOVM
        (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _)
        (fun ρ1 hρ1 A => (weighted3Design_complex_second_moment_le hd R h3 hρ1 A).2.2 hd3)
        (fun σ hσ hσt H hH => ih hrest3 σ H hσ hσt hH)
        ρ' O' hρ' htr' hO'
      simpa [Block3DesignFamily.toBlockPOVM, pow_succ', mul_assoc] using hstep
  have hdim_eq : ∀ (ds' : List ℕ) (k : ℕ), (∀ d ∈ ds', d = k) →
      (blockDimProd ds' : ℝ) = (k : ℝ) ^ ds'.length := by
    intro ds' k
    induction ds' with
    | nil => intro _; simp [blockDimProd]
    | cons d tl ih =>
      intro hall
      have hdk : d = k := hall d (List.mem_cons_self ..)
      have htl : ∀ d' ∈ tl, d' = k := fun d' hm => hall d' (List.mem_cons_of_mem _ hm)
      simp only [blockDimProd, Nat.cast_mul, hdk, ih htl, List.length_cons, pow_succ']
  have hb3 := hraw_3 F ρ O hρ_psd hρ_tr hO_herm
  refine ⟨by linarith [sq_nonneg ((O * ρ).trace.re)], hb3, ?_, ?_, ?_⟩
  · calc
      blockRawSecondMoment F.toBlockPOVM ρ O ≤ (3 : ℝ) ^ ds.length * (O * O).trace.re := hb3
      _ ≤ (3 : ℝ) ^ ds.length * ((blockDimProd ds : ℝ) * opNormO ^ 2) :=
          mul_le_mul_of_nonneg_left hOO_le (by positivity)
      _ = (3 : ℝ) ^ ds.length * (blockDimProd ds : ℝ) * opNormO ^ 2 := by ring
  · intro hall2
    have hb2 := hraw_2 F hall2 ρ O hρ_psd hρ_tr hO_herm
    have hdp2 : (blockDimProd ds : ℝ) = (2 : ℝ) ^ ds.length := hdim_eq ds 2 hall2
    have hbase : (1 + Real.sqrt 2 / 2 : ℝ) * 2 = 2 + Real.sqrt 2 := by ring
    have hlt1 : (2 + Real.sqrt 2 : ℝ) ≤ 3.415 := by
      have hs : Real.sqrt 2 ≤ 1.415 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hlt2 : (3.415 : ℝ) ≤ 3.747 := by norm_num
    have hlt3 : (3.747 : ℝ) ≤ 4 := by norm_num
    have hb2_op : blockRawSecondMoment F.toBlockPOVM ρ O ≤
        (2 + Real.sqrt 2) ^ ds.length * opNormO ^ 2 := by
      calc
        blockRawSecondMoment F.toBlockPOVM ρ O
            ≤ (1 + Real.sqrt 2 / 2) ^ ds.length * (O * O).trace.re := hb2
        _ ≤ (1 + Real.sqrt 2 / 2) ^ ds.length * ((2 : ℝ) ^ ds.length * opNormO ^ 2) := by
              rw [← hdp2]; exact mul_le_mul_of_nonneg_left hOO_le (by positivity)
        _ = ((1 + Real.sqrt 2 / 2) * 2) ^ ds.length * opNormO ^ 2 := by
              rw [← mul_assoc, ← mul_pow]
        _ = (2 + Real.sqrt 2) ^ ds.length * opNormO ^ 2 := by rw [hbase]
    refine ⟨hb2, hb2_op, ?_, ?_, ?_⟩
    · exact hb2_op.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hlt1 _) (sq_nonneg _))
    · exact hb2_op.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hlt1.trans hlt2) _) (sq_nonneg _))
    · exact hb2_op.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hlt1.trans (hlt2.trans hlt3)) _) (sq_nonneg _))
  · intro hall3
    have hbq := hraw_qutrit F hall3 ρ O hρ_psd hρ_tr hO_herm
    have hdp3 : (blockDimProd ds : ℝ) = (3 : ℝ) ^ ds.length := hdim_eq ds 3 hall3
    refine ⟨hbq, ?_⟩
    calc
      blockRawSecondMoment F.toBlockPOVM ρ O ≤ (2 : ℝ) ^ ds.length * (O * O).trace.re := hbq
      _ ≤ (2 : ℝ) ^ ds.length * ((3 : ℝ) ^ ds.length * opNormO ^ 2) := by
            rw [← hdp3]; exact mul_le_mul_of_nonneg_left hOO_le (by positivity)
      _ = ((2 : ℝ) * 3) ^ ds.length * opNormO ^ 2 := by rw [← mul_assoc, ← mul_pow]
      _ = (6 : ℝ) ^ ds.length * opNormO ^ 2 := by norm_num

/-- **SM Eq. (S47) Exact 6×6 Representation Matrix `R_j` & Frobenius Trace**:
Verifies the exact Hilbert–Schmidt / Frobenius norm squared of the 6×6 permutation-action matrix
`R_j` of `Q_j[X] = (1/((d+1)(d+2))) (I ⊗ M_j⁻¹ ⊗ M_j⁻¹)[∑_{σ ∈ S_3} π_σ X]` on the 6-element `S_3`
basis (note: SM Eqs. (S46b)–(S46f) & (S47) print swapped labels `(1 2)` and `(2 3)`, which leaves
all singular values and `Tr(R_j† R_j)` strictly invariant). -/
def smEqS47Matrix (d : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / ((d + 1) * (d + 2))) •
    !![ 1, 1, 1, 1, 1, 1;
        -1, d, -1, d, -1, -1;
        (d + 1) ^ 2, -d - 1, -d - 1, -d - 1, (d + 1) ^ 2, -d - 1;
        -1, -1, d, -1, -1, d;
        -1, -1, -1, -1, d, -1;
        -1, -1, -1, -1, -1, d ]

theorem smEqS47Matrix_frobenius_sq_at_qubit :
    (∑ i : Fin 6, ∑ j : Fin 6, (smEqS47Matrix 2 i j) ^ 2) = 41 / 24 := by
  simp only [smEqS47Matrix, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_six, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-! ## Section 3: Nonlinear U-Statistics, Symmetrization, and Hoeffding Variance (`c005`, SM Eqs. (S50)–(S53)) -/

/-- `M`-shot i.i.d. product distribution on `Fin M → J`. -/
def iidTapeLaw {J : Type} [Fintype J] (p : FinDist J) (M : ℕ) : FinDist (Fin M → J) where
  prob ω := ∏ t : Fin M, p.prob (ω t)
  nonneg ω := Finset.prod_nonneg fun t _ => p.nonneg (ω t)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp [p.sum_one]

/-- Finset of all injective `ℓ`-tuples `idx : Fin ℓ → Fin M` (distinct sample indices `r_1 ≠ ... ≠ r_ℓ`). -/
def injTuples (M ℓ : ℕ) : Finset (Fin ℓ → Fin M) :=
  Finset.univ.filter fun idx => Function.Injective idx

theorem card_injTuples (M ℓ : ℕ) : (injTuples M ℓ).card = Nat.descFactorial M ℓ := by
  classical
  let e : { idx : Fin ℓ → Fin M // Function.Injective idx } ≃ (Fin ℓ ↪ Fin M) :=
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun f => ⟨f.1, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (injTuples M ℓ).card = Fintype.card { idx : Fin ℓ → Fin M // Function.Injective idx } := by
    rw [injTuples, Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- **SM Eq. (S50) `ℓ`-th Order U-Statistic**:
`uStat M ℓ φ ω = (1 / (M)_ℓ) ∑_{idx injective} φ(ω_{idx(0)}, ..., ω_{idx(ℓ-1)})`. -/
def uStat {J : Type} (M ℓ : ℕ) (φ : (Fin ℓ → J) → ℝ) (ω : Fin M → J) : ℝ :=
  (1 / (Nat.descFactorial M ℓ : ℝ)) * ∑ idx ∈ injTuples M ℓ, φ (ω ∘ idx)

/-- **SM Eq. (S51) Permutational Symmetrization**:
`symScore ℓ φ τ = (1 / ℓ!) ∑_{σ ∈ S_ℓ} φ(τ ∘ σ)`. -/
def symScore {J : Type} (ℓ : ℕ) (φ : (Fin ℓ → J) → ℝ) (τ : Fin ℓ → J) : ℝ :=
  (1 / (Nat.factorial ℓ : ℝ)) * ∑ σ : Equiv.Perm (Fin ℓ), φ (τ ∘ σ)

theorem symScore_perm_inv {J : Type} (ℓ : ℕ) (φ : (Fin ℓ → J) → ℝ)
    (σ : Equiv.Perm (Fin ℓ)) (τ : Fin ℓ → J) :
    symScore ℓ φ (τ ∘ σ) = symScore ℓ φ τ := by
  unfold symScore
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun π => by rfl)

/-- **Eq. (S51) Pointwise Symmetrization Invariance**: Replacing `φ` by `symScore ℓ φ` leaves the
U-statistic strictly unchanged on EVERY sample `ω`. -/
theorem uStat_symScore_eq {J : Type} (M ℓ : ℕ) (φ : (Fin ℓ → J) → ℝ) (ω : Fin M → J) :
    uStat M ℓ (symScore ℓ φ) ω = uStat M ℓ φ ω := by
  have hfac0 : (Nat.factorial ℓ : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ℓ
  unfold uStat symScore
  congr 1
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hperm : ∀ σ : Equiv.Perm (Fin ℓ),
      (∑ idx ∈ injTuples M ℓ, φ (ω ∘ (idx ∘ σ))) = ∑ idx ∈ injTuples M ℓ, φ (ω ∘ idx) := by
    intro σ
    refine Finset.sum_nbij (fun idx => idx ∘ σ) ?_ ?_ ?_ ?_
    · intro idx hidx
      simp only [injTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx.comp σ.injective
    · intro idx1 _ idx2 _ heq
      funext a
      have := congr_fun heq (σ.symm a)
      simpa using this
    · intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨_, hinj⟩
      refine ⟨idx ∘ σ.symm, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp σ.symm.injective⟩
      · funext a; simp
    · intro idx _; rfl
  have hsum : (∑ σ : Equiv.Perm (Fin ℓ), ∑ idx ∈ injTuples M ℓ, φ ((ω ∘ idx) ∘ σ)) =
      (Nat.factorial ℓ : ℝ) * ∑ idx ∈ injTuples M ℓ, φ (ω ∘ idx) := by
    have h1 : ∀ σ : Equiv.Perm (Fin ℓ),
        (∑ idx ∈ injTuples M ℓ, φ ((ω ∘ idx) ∘ σ)) = ∑ idx ∈ injTuples M ℓ, φ (ω ∘ idx) :=
      fun σ => hperm σ
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum, ← mul_assoc, one_div_mul_cancel hfac0, one_mul]

/-- Marginalization lemma: under `iidTapeLaw p M`, for ANY injective `idx : Fin ℓ → Fin M`,
`𝔼_{ω}[φ (ω ∘ idx)] = 𝔼_{τ ∼ p^{⊗ℓ}}[φ τ]`. -/
theorem iidTapeLaw_expect_comp_inj {J : Type} [Fintype J] (p : FinDist J) {M ℓ : ℕ}
    (idx : Fin ℓ → Fin M) (hinj : Function.Injective idx) (φ : (Fin ℓ → J) → ℝ) :
    (iidTapeLaw p M).expect (fun ω => φ (ω ∘ idx)) = (iidTapeLaw p ℓ).expect φ := by
  classical
  -- Split Fin M into Im(idx) and Im(idx)ᶜ
  let S : Finset (Fin M) := Finset.univ.image idx
  let eS : Fin ℓ ≃ { t : Fin M // t ∈ S } :=
    Equiv.ofBijective (fun a => ⟨idx a, Finset.mem_image_of_mem idx (Finset.mem_univ a)⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨t, ht⟩ => by
        rcases Finset.mem_image.mp ht with ⟨a, _, ha⟩
        exact ⟨a, Subtype.ext ha⟩⟩
  have heS_val : ∀ a : Fin ℓ, (eS a).1 = idx a := fun _ => rfl
  have heS_symm_val : ∀ y : { t : Fin M // t ∈ S }, idx (eS.symm y) = y.1 := fun y =>
    (heS_val (eS.symm y)).symm.trans (congrArg Subtype.val (eS.apply_symm_apply y))
  have heS_apply_symm : ∀ (a : Fin ℓ) (h : idx a ∈ S), eS.symm ⟨idx a, h⟩ = a := fun a _ =>
    eS.symm_apply_apply a
  let eSplit : (Fin M → J) ≃ ((Fin ℓ → J) × ({ t : Fin M // t ∉ S } → J)) :=
    { toFun := fun ω => (ω ∘ idx, fun t => ω t.1)
      invFun := fun p' t =>
        if ht : t ∈ S then p'.1 (eS.symm ⟨t, ht⟩) else p'.2 ⟨t, ht⟩
      left_inv := fun ω => by
        funext t
        by_cases ht : t ∈ S
        · simp only [ht, dite_true, Function.comp_apply, heS_symm_val]
        · simp [ht]
      right_inv := fun ⟨τ, η⟩ => by
        apply Prod.ext
        · funext a
          have hmem : idx a ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ a)
          simp only [Function.comp_apply, hmem, dite_true, heS_apply_symm]
        · funext ⟨t, ht⟩; simp [ht] }
  unfold FinDist.expect iidTapeLaw
  dsimp only
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod_split : ∀ η : { t : Fin M // t ∉ S } → J,
      (∏ t : Fin M, p.prob (eSplit.symm (τ, η) t)) =
        (∏ a : Fin ℓ, p.prob (τ a)) * (∏ t : { t : Fin M // t ∉ S }, p.prob (η t)) := by
    intro η
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin M => t ∈ S)]
    congr 1
    · have hSfilt : Finset.univ.filter (fun t : Fin M => t ∈ S) = S := by ext t; simp
      rw [hSfilt, ← Finset.prod_coe_sort S]
      refine (Fintype.prod_equiv eS _ _ fun a => ?_).symm
      have hmem : idx a ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ a)
      change p.prob (τ a) = p.prob (if ht : idx a ∈ S then τ (eS.symm ⟨idx a, ht⟩) else η ⟨idx a, ht⟩)
      simp only [hmem, dite_true, heS_apply_symm]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter fun t : Fin M => t ∉ S)]
      refine Fintype.prod_equiv
        (Equiv.subtypeEquivRight fun t => by simp) _ _ fun ⟨t, ht⟩ => ?_
      have ht' : t ∉ S := (Finset.mem_filter.mp ht).2
      change p.prob (if h : t ∈ S then τ (eS.symm ⟨t, h⟩) else η ⟨t, h⟩) = p.prob (η ⟨t, ht'⟩)
      simp only [ht', dite_false]
  have hcomp : ∀ η : { t : Fin M // t ∉ S } → J, (eSplit.symm (τ, η)) ∘ idx = τ := by
    intro η
    exact congrArg Prod.fst (eSplit.right_inv (τ, η))
  simp_rw [hprod_split, hcomp]
  have hsum_η : (∑ η : { t : Fin M // t ∉ S } → J, ∏ t : { t : Fin M // t ∉ S }, p.prob (η t)) = 1 := by
    rw [← Fintype.prod_sum]; simp [p.sum_one]
  calc
    ∑ η : { t : Fin M // t ∉ S } → J,
        (∏ a : Fin ℓ, p.prob (τ a)) * (∏ t : { t : Fin M // t ∉ S }, p.prob (η t)) * φ τ
        = ((∏ a : Fin ℓ, p.prob (τ a)) * φ τ) *
            ∑ η : { t : Fin M // t ∉ S } → J, ∏ t : { t : Fin M // t ∉ S }, p.prob (η t) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ => by ring
    _ = (∏ a : Fin ℓ, p.prob (τ a)) * φ τ := by rw [hsum_η, mul_one]

/-- `ℓ`-copy shadow tensor product `⨂_{a : Fin ℓ} ρ̂_{τ a}` on `(Fin ℓ → Fin d)`. -/
def multiCopyShadowOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (hIC : IsInfoComplete E) (ℓ : ℕ) (τ : Fin ℓ → J) :
    Matrix (Fin ℓ → Fin d) (Fin ℓ → Fin d) ℂ :=
  Matrix.of fun r c => ∏ a : Fin ℓ, (optimalShadowOp E hIC (τ a)).mat (r a) (c a)

/-- `ℓ`-copy state tensor power `ρ^{⊗ℓ}` on `(Fin ℓ → Fin d)`. -/
def multiCopyState {d : ℕ} (ρ : Operator d) (ℓ : ℕ) :
    Matrix (Fin ℓ → Fin d) (Fin ℓ → Fin d) ℂ :=
  Matrix.of fun r c => ∏ a : Fin ℓ, ρ (r a) (c a)

/-- Cyclic shift permutation operator `S_ℓ` on `(Fin ℓ → Fin d)` satisfying `Tr[S_ℓ ρ^{⊗ℓ}] = Tr[ρ^ℓ]`
(yielding purity `Tr[ρ²]` at `ℓ = 2` and `ℓ`-th Rényi power sums for all `ℓ ≥ 1`). -/
def cyclicShiftOp {d : ℕ} (ℓ : ℕ) (hℓ : 0 < ℓ) :
    Matrix (Fin ℓ → Fin d) (Fin ℓ → Fin d) ℂ :=
  Matrix.of fun r c =>
    if ∀ a : Fin ℓ, r a = c ⟨(a.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ then (1 : ℂ) else 0

theorem trace_cyclicShiftOp_eq_trace_pow {d : ℕ} (ρ : Operator d) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (cyclicShiftOp ℓ hℓ * multiCopyState ρ ℓ).trace = (ρ ^ ℓ).trace := by
  have h1 : ∀ (k : ℕ) (u v : Fin d),
      (ρ ^ (k + 1)) u v =
        ∑ f : Fin k → Fin d,
          (if hk : k = 0 then ρ u v
           else ρ u (f ⟨0, by omega⟩) *
             (∏ i : Fin (k - 1), ρ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) *
             ρ (f ⟨k - 1, by omega⟩) v) := by
    intro k
    induction k with
    | zero =>
      intro u v
      simp [pow_one]
    | succ k ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.sub_self]
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)).symm _ _ fun w => ?_
        simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hk0,
          Nat.add_sub_cancel]
        -- Decompose Fin (k + 1) → Fin d into (Fin k → Fin d) × Fin d (last coordinate)
        let e : ((Fin k → Fin d) × Fin d) ≃ (Fin (k + 1) → Fin d) :=
          { toFun := fun ⟨f, w⟩ i => if hi : i.1 < k then f ⟨i.1, hi⟩ else w
            invFun := fun g => (fun i => g ⟨i.1, by omega⟩, g ⟨k, by omega⟩)
            left_inv := fun ⟨f, w⟩ => by
              apply Prod.ext
              · funext ⟨i, hi⟩; simp [hi]
              · simp
            right_inv := fun g => by
              funext ⟨i, hi⟩
              by_cases hik : i < k
              · simp [hik]
              · have heq : i = k := by omega
                subst heq; simp }
        have hsum_eq : (∑ f : Fin k → Fin d, ∑ w : Fin d,
            ρ u (f ⟨0, by omega⟩) *
              (∏ i : Fin (k - 1), ρ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) *
              ρ (f ⟨k - 1, by omega⟩) w * ρ w v) =
          ∑ x : (Fin k → Fin d) × Fin d,
            ρ u (e x ⟨0, by omega⟩) *
              (∏ i : Fin k, ρ (e x ⟨i.1, by omega⟩) (e x ⟨i.1 + 1, by omega⟩)) *
              ρ (e x ⟨k, by omega⟩) v := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w _ => ?_
          have hkpos : 0 < k := by omega
          have h0 : e (f, w) ⟨0, by omega⟩ = f ⟨0, hkpos⟩ := by simp [e, hkpos]
          have hlast : e (f, w) ⟨k, by omega⟩ = w := by simp [e]
          have hprod : (∏ i : Fin k, ρ (e (f, w) ⟨i.1, by omega⟩) (e (f, w) ⟨i.1 + 1, by omega⟩)) =
              (∏ i : Fin (k - 1), ρ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) *
                ρ (f ⟨k - 1, by omega⟩) w := by
            let last : Fin k := ⟨k - 1, by omega⟩
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last), mul_comm]
            congr 1
            · refine (Finset.prod_nbij (fun i : Fin (k - 1) => (⟨i.1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_).symm
              · intro i _
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, last]
                omega
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
                  Fin.ext_iff, last] at hj
                exact ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro i _
                have h1 : i.1 < k := by omega
                have h2 : i.1 + 1 < k := by omega
                simp [e, h1, h2]
            · have h1 : k - 1 < k := by omega
              have h2 : ¬(k - 1 + 1 < k) := by omega
              simp [e, last, h1, h2]
          rw [h0, hlast, hprod]; ring
        have hL_rew : (∑ w : Fin d, (∑ f : Fin k → Fin d,
            ρ u (f ⟨0, by omega⟩) *
              (∏ i : Fin (k - 1), ρ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) *
              ρ (f ⟨k - 1, by omega⟩) w) * ρ w v) =
          ∑ f : Fin k → Fin d, ∑ w : Fin d,
            ρ u (f ⟨0, by omega⟩) *
              (∏ i : Fin (k - 1), ρ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) *
              ρ (f ⟨k - 1, by omega⟩) w * ρ w v := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        rw [hL_rew, hsum_eq]
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  -- Evaluate LHS directly
  have hmod1 : ∀ a : Fin ℓ, ((a.1 + 1) % ℓ + (ℓ - 1)) % ℓ = a.1 := by
    intro a
    have : ((a.1 + 1) % ℓ + (ℓ - 1)) % ℓ = (a.1 + ℓ) % ℓ := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
  have hmod2 : ∀ a : Fin ℓ, ((a.1 + (ℓ - 1)) % ℓ + 1) % ℓ = a.1 := by
    intro a
    have : ((a.1 + (ℓ - 1)) % ℓ + 1) % ℓ = (a.1 + ℓ) % ℓ := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
  have hL : (cyclicShiftOp ℓ hℓ * multiCopyState ρ ℓ).trace =
      ∑ r : Fin ℓ → Fin d, ∏ a : Fin ℓ, ρ (r a) (r ⟨(a.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cyclicShiftOp, multiCopyState,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    let c0 : Fin ℓ → Fin d := fun a => r ⟨(a.1 + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ⟩
    have hc0 : ∀ a : Fin ℓ, r a = c0 ⟨(a.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := fun a => by
      simp only [c0]; congr 1; exact Fin.ext (hmod1 a).symm
    rw [Finset.sum_eq_single c0]
    · simp only [hc0, implies_true, ite_true, one_mul]
      let eShift : Fin ℓ ≃ Fin ℓ :=
        { toFun := fun a => ⟨(a.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩
          invFun := fun a => ⟨(a.1 + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ⟩
          left_inv := fun a => Fin.ext (hmod1 a)
          right_inv := fun a => Fin.ext (hmod2 a) }
      refine Fintype.prod_equiv eShift.symm _ _ fun a => ?_
      congr 1
      · simp only [c0, eShift, Equiv.coe_fn_symm_mk]
        congr 1
        exact Fin.ext (hmod1 ⟨(a.1 + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ⟩).symm
      · simp only [eShift, Equiv.coe_fn_symm_mk]
        congr 1
        apply Fin.ext
        dsimp only
        rw [hmod2 a]
    · intro c _ hne
      have hnot : ¬(∀ a : Fin ℓ, r a = c ⟨(a.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
        intro hall
        apply hne; funext b
        have h1 := hall ⟨(b.1 + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ⟩
        have hidx : (⟨(((b.1 + (ℓ - 1)) % ℓ) + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = b :=
          Fin.ext (hmod2 b)
        rw [hidx] at h1
        exact h1.symm
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL]
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [h1 k]
  let e0 : (Fin d × (Fin k → Fin d)) ≃ (Fin (k + 1) → Fin d) :=
    { toFun := fun ⟨u, f⟩ a => if ha : a.1 = 0 then u else f ⟨a.1 - 1, by omega⟩
      invFun := fun r => (r ⟨0, by omega⟩, fun i => r ⟨i.1 + 1, by omega⟩)
      left_inv := fun ⟨u, f⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨i, hi⟩; simp
      right_inv := fun r => by
        funext ⟨a, ha⟩
        by_cases ha0 : a = 0
        · subst ha0; simp
        · simp only [ha0, dite_false]
          have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
          congr 1; apply Fin.ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e0 _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun f _ => ?_
  by_cases hk0 : k = 0
  · subst hk0
    simp [e0]
  · simp only [hk0, ↓reduceDIte]
    rw [Fin.prod_univ_succ]
    have hfirst : ρ (e0 (u, f) 0) (e0 (u, f) ⟨((0 : Fin (k + 1)).1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) =
        ρ u (f ⟨0, by omega⟩) := by
      have h1mod : 1 % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [e0, h1mod]
    rw [hfirst]
    -- Split remaining Fin k at last index k - 1
    let last : Fin k := ⟨k - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast : ρ (e0 (u, f) last.succ)
        (e0 (u, f) ⟨((last.succ : Fin (k + 1)).1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) =
        ρ (f ⟨k - 1, by omega⟩) u := by
      have hv : (last.1 + 1 + 1) % (k + 1) = 0 := by
        have hsum : last.1 + 1 + 1 = k + 1 := by simp [last]; omega
        rw [hsum, Nat.mod_self]
      simp [e0, hv, last]
    have hmid : (∏ x ∈ Finset.univ.erase last,
        ρ (e0 (u, f) x.succ)
          (e0 (u, f) ⟨((x.succ : Fin (k + 1)).1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)) =
        ∏ i : Fin (k - 1), ρ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩) := by
      refine (Finset.prod_nbij (fun i : Fin (k - 1) => (⟨i.1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_).symm
      · intro i _
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, last]; omega
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
          Fin.ext_iff, last] at hj
        exact ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _
        have hlt : i.1 + 1 + 1 < k + 1 := by omega
        have hm : (i.1 + 1 + 1) % (k + 1) = i.1 + 2 := Nat.mod_eq_of_lt hlt
        simp [e0, hm]
    rw [hlast, hmid]; ring

/-- **SM Eq. (S50) Exact Unbiasedness of Nonlinear `ℓ`-Copy U-Statistics**:
For EVERY IC-POVM `E`, density operator `ρ`, `1 ≤ ℓ ≤ M`, and `ℓ`-copy operator `Oℓ`, the
distinct-index U-statistic of `φ(τ) = Re Tr[Oℓ (⨂_a ρ̂_{τ a})]` is strictly unbiased for
`Re Tr[Oℓ ρ^{⊗ℓ}]`, and specializes to `Re Tr[ρ^ℓ]` for `Oℓ = cyclicShiftOp ℓ` (purity at `ℓ = 2`). -/
theorem uStat_nonlinear_unbiased {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (hIC : IsInfoComplete E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) {M ℓ : ℕ} (hℓM : ℓ ≤ M)
    (Oℓ : Matrix (Fin ℓ → Fin d) (Fin ℓ → Fin d) ℂ) :
    let p := povmRecordLaw E ρ hρ
    let φ : (Fin ℓ → J) → ℝ := fun τ => (Oℓ * multiCopyShadowOp E hIC ℓ τ).trace.re
    (iidTapeLaw p M).expect (uStat M ℓ φ) = (Oℓ * multiCopyState ρ ℓ).trace.re := by
  dsimp only
  let p := povmRecordLaw E ρ hρ
  let φ : (Fin ℓ → J) → ℝ := fun τ => (Oℓ * multiCopyShadowOp E hIC ℓ τ).trace.re
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial M ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hℓM
  have hexp_uStat : (iidTapeLaw p M).expect (uStat M ℓ φ) = (iidTapeLaw p ℓ).expect φ := by
    unfold FinDist.expect uStat
    have hswap : (∑ ω : Fin M → J, (iidTapeLaw p M).prob ω *
        ((1 / (Nat.descFactorial M ℓ : ℝ)) * ∑ idx ∈ injTuples M ℓ, φ (ω ∘ idx))) =
        (1 / (Nat.descFactorial M ℓ : ℝ)) *
          ∑ idx ∈ injTuples M ℓ, (iidTapeLaw p M).expect (fun ω => φ (ω ∘ idx)) := by
      unfold FinDist.expect
      simp_rw [← mul_assoc, mul_comm _ (1 / (Nat.descFactorial M ℓ : ℝ)), mul_assoc,
        ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hswap]
    have hterm : ∀ idx ∈ injTuples M ℓ,
        (iidTapeLaw p M).expect (fun ω => φ (ω ∘ idx)) = (iidTapeLaw p ℓ).expect φ := by
      intro idx hidx
      simp only [injTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      exact iidTapeLaw_expect_comp_inj p idx hidx φ
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_injTuples, nsmul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hdesc_pos.ne', one_mul]
    rfl
  rw [hexp_uStat]
  -- Compute 𝔼_{τ ∼ p^{⊗ℓ}}[Re Tr(Oℓ * ⨂_a ρ̂_{τ a})] = Re Tr(Oℓ * ρ^{⊗ℓ})
  have hshad1 : ∀ i j : Fin d, (∑ m : J, (p.prob m : ℂ) * (optimalShadowOp E hIC m).mat i j) = ρ i j := by
    intro i j
    have h1 := ((optimalDualVec_reconstruct_and_unbiased E hIC (idHerm d)).2 ρ hρ).2
    have hmat := congrArg HermitianMat.mat h1
    rw [HermitianMat.mat_finset_sum] at hmat
    have he := congrFun (congrFun hmat i) j
    change (∑ m : J, (p.prob m : ℂ) * (optimalShadowOp E hIC m).mat i j) = (densityHerm ρ hρ).mat i j
    simpa [p, Matrix.sum_apply, Complex.real_smul] using he
  have hmulti : (∑ τ : Fin ℓ → J, ((iidTapeLaw p ℓ).prob τ : ℂ) • multiCopyShadowOp E hIC ℓ τ) =
      multiCopyState ρ ℓ := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, iidTapeLaw,
      multiCopyShadowOp, multiCopyState, Matrix.of_apply, Complex.ofReal_prod]
    calc
      ∑ τ : Fin ℓ → J, (∏ a : Fin ℓ, (p.prob (τ a) : ℂ)) *
          ∏ a : Fin ℓ, (optimalShadowOp E hIC (τ a)).mat (r a) (c a)
          = ∑ τ : Fin ℓ → J, ∏ a : Fin ℓ, (p.prob (τ a) : ℂ) * (optimalShadowOp E hIC (τ a)).mat (r a) (c a) := by
            refine Finset.sum_congr rfl fun τ _ => (Finset.prod_mul_distrib).symm
      _ = ∏ a : Fin ℓ, ∑ m : J, (p.prob m : ℂ) * (optimalShadowOp E hIC m).mat (r a) (c a) :=
            (Fintype.prod_sum (fun (a : Fin ℓ) (m : J) => (p.prob m : ℂ) * (optimalShadowOp E hIC m).mat (r a) (c a))).symm
      _ = ∏ a : Fin ℓ, ρ (r a) (c a) := Finset.prod_congr rfl fun a _ => hshad1 (r a) (c a)
  unfold FinDist.expect
  have hC : (∑ τ : Fin ℓ → J, ((iidTapeLaw p ℓ).prob τ : ℂ) * (Oℓ * multiCopyShadowOp E hIC ℓ τ).trace) =
      (Oℓ * multiCopyState ρ ℓ).trace := by
    rw [← hmulti, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun τ _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simpa [φ, Complex.re_ofReal_mul] using hre

/-- Conditional 1-copy Hoeffding projection `g_1(x) = 𝔼_{τ : τ 0 = x}[φ(τ)]` of a symmetric score `φ`. -/
def hoeffdingProj1 {J : Type} [Fintype J] (p : FinDist J) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (φ : (Fin ℓ → J) → ℝ) (x : J) : ℝ :=
  ∑ τ : Fin (ℓ - 1) → J,
    (∏ b : Fin (ℓ - 1), p.prob (τ b)) *
      φ (fun a : Fin ℓ => if ha : a.1 = 0 then x else τ ⟨a.1 - 1, by omega⟩)

/-- Helper: Cauchy-Schwarz bound `|Cov(φ(ω∘idx), φ(ω∘jdx))| ≤ Var(φ)`. -/
private theorem uStat_pair_covariance_le_var {J : Type} [Fintype J] (p : FinDist J)
    {M ℓ : ℕ} (φ : (Fin ℓ → J) → ℝ)
    (idx jdx : Fin ℓ → Fin M) (hi : Function.Injective idx) (hj : Function.Injective jdx) :
    let μ := (iidTapeLaw p ℓ).expect φ
    |(iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ))| ≤
      (iidTapeLaw p ℓ).variance φ := by
  dsimp only
  let μ := (iidTapeLaw p ℓ).expect φ
  have hvar_i : (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx) - μ) ^ 2) =
      (iidTapeLaw p ℓ).variance φ :=
    iidTapeLaw_expect_comp_inj p idx hi (fun τ => (φ τ - μ) ^ 2)
  have hvar_j : (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ jdx) - μ) ^ 2) =
      (iidTapeLaw p ℓ).variance φ :=
    iidTapeLaw_expect_comp_inj p jdx hj (fun τ => (φ τ - μ) ^ 2)
  have hnonneg : ∀ ω : Fin M → J, 0 ≤ (iidTapeLaw p M).prob ω := (iidTapeLaw p M).nonneg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω : Fin M → J => Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ idx) - μ))
    (fun ω : Fin M → J => Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ jdx) - μ))
  have hL : (∑ ω : Fin M → J,
      (Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ idx) - μ)) *
      (Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ jdx) - μ))) =
      (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ)) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc
      Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ idx) - μ) *
          (Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ jdx) - μ))
          = (Real.sqrt ((iidTapeLaw p M).prob ω) * Real.sqrt ((iidTapeLaw p M).prob ω)) *
              ((φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ)) := by ring
      _ = (iidTapeLaw p M).prob ω * ((φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ)) := by
            rw [Real.mul_self_sqrt (hnonneg ω)]
  have hR1 : (∑ ω : Fin M → J, (Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ idx) - μ)) ^ 2) =
      (iidTapeLaw p ℓ).variance φ := by
    rw [← hvar_i]; unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (hnonneg ω)]
  have hR2 : (∑ ω : Fin M → J, (Real.sqrt ((iidTapeLaw p M).prob ω) * (φ (ω ∘ jdx) - μ)) ^ 2) =
      (iidTapeLaw p ℓ).variance φ := by
    rw [← hvar_j]; unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (hnonneg ω)]
  rw [hL, hR1, hR2, ← sq] at hcs
  have hvar_nn : 0 ≤ (iidTapeLaw p ℓ).variance φ :=
    Finset.sum_nonneg fun τ _ => mul_nonneg ((iidTapeLaw p ℓ).nonneg τ) (sq_nonneg _)
  exact abs_le_of_sq_le_sq hcs hvar_nn

/-- Helper: expectation of the first Hoeffding projection `g_1(x)` equals `μ = 𝔼[φ]`. -/
private theorem hoeffdingProj1_expect_eq {J : Type} [Fintype J] (p : FinDist J)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (φ : (Fin ℓ → J) → ℝ) :
    p.expect (hoeffdingProj1 p ℓ hℓ φ) = (iidTapeLaw p ℓ).expect φ := by
  let e0 : (J × (Fin (ℓ - 1) → J)) ≃ (Fin ℓ → J) :=
    { toFun := fun ⟨x, τ⟩ a => if ha : a.1 = 0 then x else τ ⟨a.1 - 1, by omega⟩
      invFun := fun f => (f ⟨0, hℓ⟩, fun b => f ⟨b.1 + 1, by omega⟩)
      left_inv := fun ⟨x, τ⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨b, hb⟩; simp
      right_inv := fun f => by
        funext ⟨a, ha⟩
        by_cases ha0 : a = 0
        · subst ha0; simp
        · simp only [ha0, dite_false]; congr 1; apply Fin.ext; dsimp only; omega }
  unfold FinDist.expect iidTapeLaw hoeffdingProj1
  dsimp only
  rw [← Fintype.sum_equiv e0 _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod : (∏ a : Fin ℓ, p.prob (e0 (x, τ) a)) = p.prob x * ∏ b : Fin (ℓ - 1), p.prob (τ b) := by
    obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    subst hk
    rw [Fin.prod_univ_succ]
    congr 1
  rw [hprod]
  have hmul : p.prob x * ((∏ b : Fin (ℓ - 1), p.prob (τ b)) *
      φ (fun a : Fin ℓ => if ha : a.1 = 0 then x else τ ⟨a.1 - 1, by omega⟩)) =
      p.prob x * (∏ b : Fin (ℓ - 1), p.prob (τ b)) * φ (e0 (x, τ)) := by
    change p.prob x * ((∏ b : Fin (ℓ - 1), p.prob (τ b)) * φ (e0 (x, τ))) = _
    ring
  exact hmul

/-- Helper: disjoint injective tuples have zero covariance under `iidTapeLaw p M`. -/
private theorem uStat_pair_covariance_disjoint {J : Type} [Fintype J] (p : FinDist J)
    {M ℓ : ℕ} (φ : (Fin ℓ → J) → ℝ)
    (idx jdx : Fin ℓ → Fin M) (hi : Function.Injective idx) (hj : Function.Injective jdx)
    (hov0 : (Finset.univ.image idx ∩ Finset.univ.image jdx).card = 0) :
    let μ := (iidTapeLaw p ℓ).expect φ
    (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ)) = 0 := by
  classical
  dsimp only
  let μ := (iidTapeLaw p ℓ).expect φ
  let Si : Finset (Fin M) := Finset.univ.image idx
  let Sj : Finset (Fin M) := Finset.univ.image jdx
  have hdisj : Disjoint Si Sj := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hov0)
  let eI : Fin ℓ ≃ { t : Fin M // t ∈ Si } :=
    Equiv.ofBijective (fun a => ⟨idx a, Finset.mem_image_of_mem idx (Finset.mem_univ a)⟩)
      ⟨fun a b h => hi (congrArg Subtype.val h), fun ⟨t, ht⟩ => by
        rcases Finset.mem_image.mp ht with ⟨a, _, ha⟩; exact ⟨a, Subtype.ext ha⟩⟩
  let eJ : Fin ℓ ≃ { t : Fin M // t ∈ Sj } :=
    Equiv.ofBijective (fun a => ⟨jdx a, Finset.mem_image_of_mem jdx (Finset.mem_univ a)⟩)
      ⟨fun a b h => hj (congrArg Subtype.val h), fun ⟨t, ht⟩ => by
        rcases Finset.mem_image.mp ht with ⟨a, _, ha⟩; exact ⟨a, Subtype.ext ha⟩⟩
  have heI_symm_val : ∀ y : { t : Fin M // t ∈ Si }, idx (eI.symm y) = y.1 := fun y =>
    congrArg Subtype.val (eI.apply_symm_apply y)
  have heJ_symm_val : ∀ y : { t : Fin M // t ∈ Sj }, jdx (eJ.symm y) = y.1 := fun y =>
    congrArg Subtype.val (eJ.apply_symm_apply y)
  have heI_apply_symm : ∀ (a : Fin ℓ) (h : idx a ∈ Si), eI.symm ⟨idx a, h⟩ = a := fun a _ =>
    eI.symm_apply_apply a
  have heJ_apply_symm : ∀ (a : Fin ℓ) (h : jdx a ∈ Sj), eJ.symm ⟨jdx a, h⟩ = a := fun a _ =>
    eJ.symm_apply_apply a
  let U : Finset (Fin M) := Si ∪ Sj
  have hfeq : Finset.univ.filter (fun t : Fin M => t ∈ U) = Si ∪ Sj := by ext t; simp [U]
  let eSplit : (Fin M → J) ≃ ((Fin ℓ → J) × (Fin ℓ → J) × ({ t : Fin M // t ∉ U } → J)) :=
    { toFun := fun ω => (ω ∘ idx, ω ∘ jdx, fun t => ω t.1)
      invFun := fun ⟨τ1, τ2, η⟩ t =>
        if h1 : t ∈ Si then τ1 (eI.symm ⟨t, h1⟩)
        else if h2 : t ∈ Sj then τ2 (eJ.symm ⟨t, h2⟩)
        else η ⟨t, by simp [U, h1, h2]⟩
      left_inv := fun ω => by
        funext t
        by_cases h1 : t ∈ Si
        · simp only [h1, dite_true, Function.comp_apply, heI_symm_val]
        · by_cases h2 : t ∈ Sj
          · simp only [h1, h2, dite_false, dite_true, Function.comp_apply, heJ_symm_val]
          · simp [h1, h2]
      right_inv := fun ⟨τ1, τ2, η⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext a
          have h1 : idx a ∈ Si := Finset.mem_image_of_mem idx (Finset.mem_univ a)
          simp only [Function.comp_apply, h1, dite_true, heI_apply_symm]
        · funext a
          have h2 : jdx a ∈ Sj := Finset.mem_image_of_mem jdx (Finset.mem_univ a)
          have h1 : jdx a ∉ Si := Finset.disjoint_right.mp hdisj h2
          simp only [Function.comp_apply, h1, h2, dite_false, dite_true, heJ_apply_symm]
        · funext ⟨t, ht⟩
          have h1 : t ∉ Si := fun h => ht (Finset.mem_union_left _ h)
          have h2 : t ∉ Sj := fun h => ht (Finset.mem_union_right _ h)
          simp [h1, h2] }
  have hprod_split : ∀ τ1 τ2 η,
      (∏ t : Fin M, p.prob (eSplit.symm (τ1, τ2, η) t)) =
        (∏ a : Fin ℓ, p.prob (τ1 a)) * (∏ a : Fin ℓ, p.prob (τ2 a)) *
        (∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) := by
    intro τ1 τ2 η
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin M => t ∈ U)]
    rw [hfeq, Finset.prod_union hdisj]
    congr 1
    · congr 1
      · rw [← Finset.prod_coe_sort Si]
        refine (Fintype.prod_equiv eI _ _ fun a => ?_).symm
        have h1 : idx a ∈ Si := Finset.mem_image_of_mem idx (Finset.mem_univ a)
        change p.prob (τ1 a) = p.prob (if h : idx a ∈ Si then τ1 (eI.symm ⟨idx a, h⟩) else _)
        simp only [h1, dite_true, heI_apply_symm]
      · rw [← Finset.prod_coe_sort Sj]
        refine (Fintype.prod_equiv eJ _ _ fun a => ?_).symm
        have h2 : jdx a ∈ Sj := Finset.mem_image_of_mem jdx (Finset.mem_univ a)
        have h1 : jdx a ∉ Si := Finset.disjoint_right.mp hdisj h2
        change p.prob (τ2 a) = p.prob (if h : jdx a ∈ Si then _ else if h' : jdx a ∈ Sj then τ2 (eJ.symm ⟨jdx a, h'⟩) else _)
        simp only [h1, h2, dite_false, dite_true, heJ_apply_symm]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter fun t : Fin M => t ∉ U)]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun t => by simp) _ _ fun ⟨t, ht⟩ => ?_
      have ht' : t ∉ U := (Finset.mem_filter.mp ht).2
      have h1 : t ∉ Si := fun h => ht' (Finset.mem_union_left _ h)
      have h2 : t ∉ Sj := fun h => ht' (Finset.mem_union_right _ h)
      change p.prob (if h : t ∈ Si then _ else if h' : t ∈ Sj then _ else η ⟨t, _⟩) = p.prob (η ⟨t, ht'⟩)
      simp only [h1, h2, dite_false]
  unfold FinDist.expect iidTapeLaw
  dsimp only
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcomp1 : ∀ τ1 τ2 η, eSplit.symm (τ1, τ2, η) ∘ idx = τ1 := fun τ1 τ2 η =>
    congrArg Prod.fst (eSplit.right_inv (τ1, τ2, η))
  have hcomp2 : ∀ τ1 τ2 η, eSplit.symm (τ1, τ2, η) ∘ jdx = τ2 := fun τ1 τ2 η =>
    congrArg (Prod.fst ∘ Prod.snd) (eSplit.right_inv (τ1, τ2, η))
  simp_rw [hprod_split, hcomp1, hcomp2]
  have hsum_η : (∑ η : { t : Fin M // t ∉ U } → J, ∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) = 1 := by
    rw [← Fintype.prod_sum]; simp [p.sum_one]
  have hzero : (∑ τ : Fin ℓ → J, (∏ a : Fin ℓ, p.prob (τ a)) * (φ τ - μ)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h1 : (∑ τ : Fin ℓ → J, ∏ a : Fin ℓ, p.prob (τ a)) = 1 := (iidTapeLaw p ℓ).sum_one
    rw [h1, one_mul]; exact sub_self μ
  calc
    ∑ τ1 : Fin ℓ → J, ∑ τ2 : Fin ℓ → J, ∑ η : { t : Fin M // t ∉ U } → J,
        (∏ a : Fin ℓ, p.prob (τ1 a)) * (∏ a : Fin ℓ, p.prob (τ2 a)) *
          (∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) *
          ((φ τ1 - μ) * (φ τ2 - μ))
        = ∑ τ1 : Fin ℓ → J, ∑ τ2 : Fin ℓ → J, ∑ η : { t : Fin M // t ∉ U } → J,
            ((∏ a : Fin ℓ, p.prob (τ1 a)) * (φ τ1 - μ)) *
            (((∏ a : Fin ℓ, p.prob (τ2 a)) * (φ τ2 - μ)) *
              (∏ t : { t : Fin M // t ∉ U }, p.prob (η t))) := by
          refine Finset.sum_congr rfl fun τ1 _ => Finset.sum_congr rfl fun τ2 _ =>
            Finset.sum_congr rfl fun η _ => by ring
    _ = (∑ τ1 : Fin ℓ → J, (∏ a : Fin ℓ, p.prob (τ1 a)) * (φ τ1 - μ)) *
          (∑ τ2 : Fin ℓ → J, (∏ a : Fin ℓ, p.prob (τ2 a)) * (φ τ2 - μ)) *
          (∑ η : { t : Fin M // t ∉ U } → J, ∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = 0 := by rw [hzero, zero_mul, zero_mul]

/-- Helper: single-overlap injective tuples have covariance `Var(hoeffdingProj1 p ℓ hℓ φ)`. -/
private theorem uStat_pair_covariance_overlap_one {J : Type} [Fintype J] (p : FinDist J)
    {M ℓ : ℕ} (hℓ : 0 < ℓ) (φ : (Fin ℓ → J) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin ℓ)) (τ : Fin ℓ → J), φ (τ ∘ σ) = φ τ)
    (idx jdx : Fin ℓ → Fin M) (hi : Function.Injective idx) (hj : Function.Injective jdx)
    (hov1 : (Finset.univ.image idx ∩ Finset.univ.image jdx).card = 1) :
    let μ := (iidTapeLaw p ℓ).expect φ
    (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ)) =
      p.variance (hoeffdingProj1 p ℓ hℓ φ) := by
  classical
  dsimp only
  let μ := (iidTapeLaw p ℓ).expect φ
  let Si : Finset (Fin M) := Finset.univ.image idx
  let Sj : Finset (Fin M) := Finset.univ.image jdx
  have hg1_mean : p.expect (hoeffdingProj1 p ℓ hℓ φ) = μ := hoeffdingProj1_expect_eq p hℓ φ
  rcases Finset.card_eq_one.mp hov1 with ⟨t0, ht0_eq⟩
  have ht0_i : t0 ∈ Si := (Finset.mem_inter.mp (ht0_eq ▸ Finset.mem_singleton_self t0)).1
  have ht0_j : t0 ∈ Sj := (Finset.mem_inter.mp (ht0_eq ▸ Finset.mem_singleton_self t0)).2
  rcases Finset.mem_image.mp ht0_i with ⟨a0, _, ha0⟩
  rcases Finset.mem_image.mp ht0_j with ⟨b0, _, hb0⟩
  let σi : Equiv.Perm (Fin ℓ) := Equiv.swap ⟨0, hℓ⟩ a0
  let σj : Equiv.Perm (Fin ℓ) := Equiv.swap ⟨0, hℓ⟩ b0
  let idx' : Fin ℓ → Fin M := idx ∘ σi
  let jdx' : Fin ℓ → Fin M := jdx ∘ σj
  have hi' : Function.Injective idx' := hi.comp σi.injective
  have hj' : Function.Injective jdx' := hj.comp σj.injective
  have h0i : idx' ⟨0, hℓ⟩ = t0 := by simp [idx', σi, ha0]
  have h0j : jdx' ⟨0, hℓ⟩ = t0 := by simp [jdx', σj, hb0]
  have hsym_eq : ∀ ω : Fin M → J,
      (φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ) = (φ (ω ∘ idx') - μ) * (φ (ω ∘ jdx') - μ) := by
    intro ω
    rw [show ω ∘ idx' = (ω ∘ idx) ∘ σi from rfl, show ω ∘ jdx' = (ω ∘ jdx) ∘ σj from rfl,
      hsym σi, hsym σj]
  have hcov_eq : (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ)) =
      (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx') - μ) * (φ (ω ∘ jdx') - μ)) := by
    unfold FinDist.expect
    exact Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hsym_eq ω]
  rw [hcov_eq]
  let Si' : Finset (Fin M) := Si.erase t0
  let Sj' : Finset (Fin M) := Sj.erase t0
  let U : Finset (Fin M) := Si ∪ Sj
  have hSi_eq : Si = Finset.univ.image idx' := by
    ext t; simp only [Si, Finset.mem_image, Finset.mem_univ, true_and, idx', Function.comp_apply]
    exact ⟨fun ⟨a, h⟩ => ⟨σi.symm a, by simpa using h⟩, fun ⟨a, h⟩ => ⟨σi a, h⟩⟩
  have hSj_eq : Sj = Finset.univ.image jdx' := by
    ext t; simp only [Sj, Finset.mem_image, Finset.mem_univ, true_and, jdx', Function.comp_apply]
    exact ⟨fun ⟨a, h⟩ => ⟨σj.symm a, by simpa using h⟩, fun ⟨a, h⟩ => ⟨σj a, h⟩⟩
  have hdisj' : Disjoint Si' Sj' := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hne : t ≠ t0 := (Finset.mem_erase.mp ht1).1
    have hmem : t ∈ Si ∩ Sj := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ht1).2, (Finset.mem_erase.mp ht2).2⟩
    rw [ht0_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  have hU_eq : Finset.univ.filter (fun t : Fin M => t ∈ U) = insert t0 (Si' ∪ Sj') := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Finset.mem_union,
      Finset.mem_insert, Si', Sj', Finset.mem_erase]
    by_cases h0 : t = t0
    · subst h0; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ht0_i⟩
    · simp only [h0, false_or, ne_eq, not_false_eq_true, true_and]
  have ht0_not : t0 ∉ Si' ∪ Sj' := by
    simp only [Finset.mem_union, Si', Sj', Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, or_self, not_false_eq_true]
  let eI' : Fin (ℓ - 1) ≃ { t : Fin M // t ∈ Si' } :=
    Equiv.ofBijective
      (fun b => ⟨idx' ⟨b.1 + 1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h => by
          have := hi' (h.trans h0i.symm)
          exact Nat.succ_ne_zero b.1 (congrArg Fin.val this),
         hSi_eq ▸ Finset.mem_image_of_mem idx' (Finset.mem_univ _)⟩⟩)
      ⟨fun b1 b2 h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hi' (congrArg Subtype.val h)))),
       fun ⟨t, ht⟩ => by
         rcases Finset.mem_erase.mp ht with ⟨hne, hmem⟩
         rw [hSi_eq] at hmem
         rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
         have ha0' : a.1 ≠ 0 := by
           intro h0; apply hne; rw [← ha]
           have : a = ⟨0, hℓ⟩ := Fin.ext h0
           rw [this, h0i]
         refine ⟨⟨a.1 - 1, by omega⟩, Subtype.ext ?_⟩
         simpa [show a.1 - 1 + 1 = a.1 by omega] using ha⟩
  let eJ' : Fin (ℓ - 1) ≃ { t : Fin M // t ∈ Sj' } :=
    Equiv.ofBijective
      (fun b => ⟨jdx' ⟨b.1 + 1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h => by
          have := hj' (h.trans h0j.symm)
          exact Nat.succ_ne_zero b.1 (congrArg Fin.val this),
         hSj_eq ▸ Finset.mem_image_of_mem jdx' (Finset.mem_univ _)⟩⟩)
      ⟨fun b1 b2 h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hj' (congrArg Subtype.val h)))),
       fun ⟨t, ht⟩ => by
         rcases Finset.mem_erase.mp ht with ⟨hne, hmem⟩
         rw [hSj_eq] at hmem
         rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
         have ha0' : a.1 ≠ 0 := by
           intro h0; apply hne; rw [← ha]
           have : a = ⟨0, hℓ⟩ := Fin.ext h0
           rw [this, h0j]
         refine ⟨⟨a.1 - 1, by omega⟩, Subtype.ext ?_⟩
         simpa [show a.1 - 1 + 1 = a.1 by omega] using ha⟩
  have heI'_symm_val : ∀ y : { t : Fin M // t ∈ Si' },
      idx' ⟨(eI'.symm y).1 + 1, by omega⟩ = y.1 := fun y =>
    congrArg Subtype.val (eI'.apply_symm_apply y)
  have heJ'_symm_val : ∀ y : { t : Fin M // t ∈ Sj' },
      jdx' ⟨(eJ'.symm y).1 + 1, by omega⟩ = y.1 := fun y =>
    congrArg Subtype.val (eJ'.apply_symm_apply y)
  have heI'_apply_symm : ∀ (b : Fin (ℓ - 1)) (h : idx' ⟨b.1 + 1, by omega⟩ ∈ Si'),
      eI'.symm ⟨idx' ⟨b.1 + 1, by omega⟩, h⟩ = b := fun b _ => eI'.symm_apply_apply b
  have heJ'_apply_symm : ∀ (b : Fin (ℓ - 1)) (h : jdx' ⟨b.1 + 1, by omega⟩ ∈ Sj'),
      eJ'.symm ⟨jdx' ⟨b.1 + 1, by omega⟩, h⟩ = b := fun b _ => eJ'.symm_apply_apply b
  let ext0 : J → (Fin (ℓ - 1) → J) → (Fin ℓ → J) :=
    fun x τ a => if ha : a.1 = 0 then x else τ ⟨a.1 - 1, by omega⟩
  let eSplit : (Fin M → J) ≃
      (J × (Fin (ℓ - 1) → J) × (Fin (ℓ - 1) → J) × ({ t : Fin M // t ∉ U } → J)) :=
    { toFun := fun ω =>
        (ω t0,
         fun b => ω (idx' ⟨b.1 + 1, by omega⟩),
         fun b => ω (jdx' ⟨b.1 + 1, by omega⟩),
         fun t => ω t.1)
      invFun := fun ⟨x, τ1, τ2, η⟩ t =>
        if h0 : t = t0 then x
        else if h1 : t ∈ Si' then τ1 (eI'.symm ⟨t, h1⟩)
        else if h2 : t ∈ Sj' then τ2 (eJ'.symm ⟨t, h2⟩)
        else η ⟨t, by
          intro hm
          rcases Finset.mem_union.mp hm with hSi | hSj
          · exact h1 (Finset.mem_erase.mpr ⟨h0, hSi⟩)
          · exact h2 (Finset.mem_erase.mpr ⟨h0, hSj⟩)⟩
      left_inv := fun ω => by
        funext t
        by_cases h0 : t = t0
        · subst h0; simp
        · by_cases h1 : t ∈ Si'
          · simp only [h0, h1, dite_false, dite_true, heI'_symm_val]
          · by_cases h2 : t ∈ Sj'
            · simp only [h0, h1, h2, dite_false, dite_true, heJ'_symm_val]
            · simp only [h0, h1, h2, dite_false]
      right_inv := fun ⟨x, τ1, τ2, η⟩ => by
        refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext b
          have hne : idx' ⟨b.1 + 1, by omega⟩ ≠ t0 := fun h =>
            Nat.succ_ne_zero b.1 (congrArg Fin.val (hi' (h.trans h0i.symm)))
          have h1 : idx' ⟨b.1 + 1, by omega⟩ ∈ Si' :=
            Finset.mem_erase.mpr ⟨hne, hSi_eq ▸ Finset.mem_image_of_mem idx' (Finset.mem_univ _)⟩
          simp only [hne, h1, dite_false, dite_true, heI'_apply_symm]
        · funext b
          have hne : jdx' ⟨b.1 + 1, by omega⟩ ≠ t0 := fun h =>
            Nat.succ_ne_zero b.1 (congrArg Fin.val (hj' (h.trans h0j.symm)))
          have h2 : jdx' ⟨b.1 + 1, by omega⟩ ∈ Sj' :=
            Finset.mem_erase.mpr ⟨hne, hSj_eq ▸ Finset.mem_image_of_mem jdx' (Finset.mem_univ _)⟩
          have h1 : jdx' ⟨b.1 + 1, by omega⟩ ∉ Si' := Finset.disjoint_right.mp hdisj' h2
          simp only [hne, h1, h2, dite_false, dite_true, heJ'_apply_symm]
        · funext ⟨t, ht⟩
          have h0 : t ≠ t0 := fun h => ht (h ▸ Finset.mem_union_left _ ht0_i)
          have h1 : t ∉ Si' := fun h => ht (Finset.mem_union_left _ (Finset.mem_erase.mp h).2)
          have h2 : t ∉ Sj' := fun h => ht (Finset.mem_union_right _ (Finset.mem_erase.mp h).2)
          simp only [h0, h1, h2, dite_false] }
  have hcomp1 : ∀ x τ1 τ2 η, eSplit.symm (x, τ1, τ2, η) ∘ idx' = ext0 x τ1 := by
    intro x τ1 τ2 η
    funext a
    by_cases ha0 : a.1 = 0
    · have ha : a = ⟨0, hℓ⟩ := Fin.ext ha0
      subst ha
      change (if h0 : idx' ⟨0, hℓ⟩ = t0 then x else _) = x
      simp only [h0i, dite_true]
    · have hrv := congrArg (fun q => q.2.1 ⟨a.1 - 1, by omega⟩) (eSplit.right_inv (x, τ1, τ2, η))
      have hidx_eq : idx' ⟨a.1 - 1 + 1, by omega⟩ = idx' a := by
        congr 1; apply Fin.ext; dsimp only; omega
      change eSplit.symm (x, τ1, τ2, η) (idx' a) = ext0 x τ1 a
      simp only [ext0, ha0, dite_false]
      rw [← hidx_eq]
      exact hrv
  have hcomp2 : ∀ x τ1 τ2 η, eSplit.symm (x, τ1, τ2, η) ∘ jdx' = ext0 x τ2 := by
    intro x τ1 τ2 η
    funext a
    by_cases ha0 : a.1 = 0
    · have ha : a = ⟨0, hℓ⟩ := Fin.ext ha0
      subst ha
      change (if h0 : jdx' ⟨0, hℓ⟩ = t0 then x else _) = x
      simp only [h0j, dite_true]
    · have hrv := congrArg (fun q => q.2.2.1 ⟨a.1 - 1, by omega⟩) (eSplit.right_inv (x, τ1, τ2, η))
      have hjdx_eq : jdx' ⟨a.1 - 1 + 1, by omega⟩ = jdx' a := by
        congr 1; apply Fin.ext; dsimp only; omega
      change eSplit.symm (x, τ1, τ2, η) (jdx' a) = ext0 x τ2 a
      simp only [ext0, ha0, dite_false]
      rw [← hjdx_eq]
      exact hrv
  have hprod_split : ∀ x τ1 τ2 η,
      (∏ t : Fin M, p.prob (eSplit.symm (x, τ1, τ2, η) t)) =
        p.prob x * (∏ b : Fin (ℓ - 1), p.prob (τ1 b)) *
        (∏ b : Fin (ℓ - 1), p.prob (τ2 b)) *
        (∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) := by
    intro x τ1 τ2 η
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin M => t ∈ U)]
    rw [hU_eq, Finset.prod_insert ht0_not, Finset.prod_union hdisj']
    congr 1
    · rw [mul_assoc]; congr 1
      · change p.prob (if h0 : t0 = t0 then x else _) = p.prob x
        simp only [dite_true]
      · congr 1
        · rw [← Finset.prod_coe_sort Si']
          refine (Fintype.prod_equiv eI' _ _ fun b => ?_).symm
          have hne : idx' ⟨b.1 + 1, by omega⟩ ≠ t0 := fun h =>
            Nat.succ_ne_zero b.1 (congrArg Fin.val (hi' (h.trans h0i.symm)))
          have h1 : idx' ⟨b.1 + 1, by omega⟩ ∈ Si' :=
            Finset.mem_erase.mpr ⟨hne, hSi_eq ▸ Finset.mem_image_of_mem idx' (Finset.mem_univ _)⟩
          change p.prob (τ1 b) = p.prob (if h0 : idx' ⟨b.1 + 1, by omega⟩ = t0 then _
            else if h : idx' ⟨b.1 + 1, by omega⟩ ∈ Si' then τ1 (eI'.symm ⟨idx' ⟨b.1 + 1, by omega⟩, h⟩) else _)
          simp only [hne, h1, dite_false, dite_true, heI'_apply_symm]
        · rw [← Finset.prod_coe_sort Sj']
          refine (Fintype.prod_equiv eJ' _ _ fun b => ?_).symm
          have hne : jdx' ⟨b.1 + 1, by omega⟩ ≠ t0 := fun h =>
            Nat.succ_ne_zero b.1 (congrArg Fin.val (hj' (h.trans h0j.symm)))
          have h2 : jdx' ⟨b.1 + 1, by omega⟩ ∈ Sj' :=
            Finset.mem_erase.mpr ⟨hne, hSj_eq ▸ Finset.mem_image_of_mem jdx' (Finset.mem_univ _)⟩
          have h1 : jdx' ⟨b.1 + 1, by omega⟩ ∉ Si' := Finset.disjoint_right.mp hdisj' h2
          change p.prob (τ2 b) = p.prob (if h0 : jdx' ⟨b.1 + 1, by omega⟩ = t0 then _
            else if h : jdx' ⟨b.1 + 1, by omega⟩ ∈ Si' then _
            else if h' : jdx' ⟨b.1 + 1, by omega⟩ ∈ Sj' then τ2 (eJ'.symm ⟨jdx' ⟨b.1 + 1, by omega⟩, h'⟩) else _)
          simp only [hne, h1, h2, dite_false, dite_true, heJ'_apply_symm]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter fun t : Fin M => t ∉ U)]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun t => by simp) _ _ fun ⟨t, ht⟩ => ?_
      have ht' : t ∉ U := (Finset.mem_filter.mp ht).2
      have h0 : t ≠ t0 := fun h => ht' (h ▸ Finset.mem_union_left _ ht0_i)
      have h1 : t ∉ Si' := fun h => ht' (Finset.mem_union_left _ (Finset.mem_erase.mp h).2)
      have h2 : t ∉ Sj' := fun h => ht' (Finset.mem_union_right _ (Finset.mem_erase.mp h).2)
      change p.prob (if h0 : t = t0 then _ else if h1 : t ∈ Si' then _ else if h2 : t ∈ Sj' then _ else η ⟨t, _⟩) =
        p.prob (η ⟨t, ht'⟩)
      simp only [h0, h1, h2, dite_false]
  unfold FinDist.expect FinDist.variance iidTapeLaw
  dsimp only
  rw [hg1_mean, ← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hprod_split, hcomp1, hcomp2]
  have hsum_η : (∑ η : { t : Fin M // t ∉ U } → J, ∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) = 1 := by
    rw [← Fintype.prod_sum]; simp [p.sum_one]
  have hsum_τ : ∀ x : J,
      (∑ τ : Fin (ℓ - 1) → J, (∏ b : Fin (ℓ - 1), p.prob (τ b)) * (φ (ext0 x τ) - μ)) =
        hoeffdingProj1 p ℓ hℓ φ x - μ := by
    intro x
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h1 : (∑ τ : Fin (ℓ - 1) → J, ∏ b : Fin (ℓ - 1), p.prob (τ b)) = 1 :=
      (iidTapeLaw p (ℓ - 1)).sum_one
    rw [h1, one_mul]; rfl
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    ∑ τ1 : Fin (ℓ - 1) → J, ∑ τ2 : Fin (ℓ - 1) → J, ∑ η : { t : Fin M // t ∉ U } → J,
        p.prob x * (∏ b : Fin (ℓ - 1), p.prob (τ1 b)) *
          (∏ b : Fin (ℓ - 1), p.prob (τ2 b)) *
          (∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) *
          ((φ (ext0 x τ1) - μ) * (φ (ext0 x τ2) - μ))
        = ∑ τ1 : Fin (ℓ - 1) → J, ∑ τ2 : Fin (ℓ - 1) → J, ∑ η : { t : Fin M // t ∉ U } → J,
            p.prob x * (((∏ b : Fin (ℓ - 1), p.prob (τ1 b)) * (φ (ext0 x τ1) - μ)) *
              (((∏ b : Fin (ℓ - 1), p.prob (τ2 b)) * (φ (ext0 x τ2) - μ)) *
                (∏ t : { t : Fin M // t ∉ U }, p.prob (η t)))) := by
          refine Finset.sum_congr rfl fun τ1 _ => Finset.sum_congr rfl fun τ2 _ =>
            Finset.sum_congr rfl fun η _ => by ring
    _ = p.prob x *
          (∑ τ1 : Fin (ℓ - 1) → J, (∏ b : Fin (ℓ - 1), p.prob (τ1 b)) * (φ (ext0 x τ1) - μ)) *
          (∑ τ2 : Fin (ℓ - 1) → J, (∏ b : Fin (ℓ - 1), p.prob (τ2 b)) * (φ (ext0 x τ2) - μ)) *
          (∑ η : { t : Fin M // t ∉ U } → J, ∏ t : { t : Fin M // t ∉ U }, p.prob (η t)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = p.prob x * (hoeffdingProj1 p ℓ hℓ φ x - μ) ^ 2 := by
          rw [hsum_τ, hsum_η, mul_one]; ring

/-- Helper: covariance of two copies `φ(ω ∘ idx)` and `φ(ω ∘ jdx)` under `iidTapeLaw p M`
depends only on the overlap size `c = |(im idx) ∩ (im jdx)|`:
- `c = 0`: covariance is `0`;
- `c = 1` (for symmetric `φ`): covariance equals `p.variance (hoeffdingProj1 p ℓ hℓ φ)`;
- any `c`: `|Cov| ≤ (iidTapeLaw p ℓ).variance φ`. -/
private theorem uStat_pair_covariance {J : Type} [Fintype J] (p : FinDist J)
    {M ℓ : ℕ} (hℓ : 0 < ℓ) (φ : (Fin ℓ → J) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin ℓ)) (τ : Fin ℓ → J), φ (τ ∘ σ) = φ τ)
    (idx jdx : Fin ℓ → Fin M) (hi : Function.Injective idx) (hj : Function.Injective jdx) :
    let μ := (iidTapeLaw p ℓ).expect φ
    let cov := (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ idx) - μ) * (φ (ω ∘ jdx) - μ))
    let ov := (Finset.univ.image idx ∩ Finset.univ.image jdx).card
    (ov = 0 → cov = 0) ∧
    (ov = 1 → cov = p.variance (hoeffdingProj1 p ℓ hℓ φ)) ∧
    |cov| ≤ (iidTapeLaw p ℓ).variance φ :=
  ⟨uStat_pair_covariance_disjoint p φ idx jdx hi hj,
   uStat_pair_covariance_overlap_one p hℓ φ hsym idx jdx hi hj,
   uStat_pair_covariance_le_var p φ idx jdx hi hj⟩

/-- Counting lemma for `c = 1` overlap pairs of injective `ℓ`-tuples from `Fin M`:
exactly `(M)_ℓ * ℓ² * (M - ℓ)_{ℓ - 1}` ordered pairs `(idx, jdx)` share exactly one element. -/
private theorem card_overlap_one (M ℓ : ℕ) (hℓ : 0 < ℓ) (_hℓM : ℓ ≤ M) :
    ((injTuples M ℓ ×ˢ injTuples M ℓ).filter fun p =>
        (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = 1).card =
      Nat.descFactorial M ℓ * (ℓ ^ 2 * Nat.descFactorial (M - ℓ) (ℓ - 1)) := by
  classical
  -- Fix idx ∈ injTuples M ℓ; count jdx with |(im idx) ∩ (im jdx)| = 1
  have hfiber : ∀ idx ∈ injTuples M ℓ,
      ((injTuples M ℓ).filter fun jdx =>
        (Finset.univ.image idx ∩ Finset.univ.image jdx).card = 1).card =
        ℓ ^ 2 * Nat.descFactorial (M - ℓ) (ℓ - 1) := by
    intro idx hidx
    have hi : Function.Injective idx := (Finset.mem_filter.mp hidx).2
    let Si : Finset (Fin M) := Finset.univ.image idx
    have hSi_card : Si.card = ℓ := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    let Sc : Finset (Fin M) := Finset.univ \ Si
    have hSc_card : Sc.card = M - ℓ := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSi_card]
    -- Bijection between valid jdx and (a : Fin ℓ, b : Fin ℓ, f : Fin (ℓ - 1) ↪ Sc)
    let T := (Fin ℓ × Fin ℓ) × (Fin (ℓ - 1) ↪ { t : Fin M // t ∈ Sc })
    have hT_card : Fintype.card T = ℓ ^ 2 * Nat.descFactorial (M - ℓ) (ℓ - 1) := by
      simp only [T, Fintype.card_prod, Fintype.card_fin, Fintype.card_embedding_eq,
        Fintype.card_coe, hSc_card, sq]
    rw [← hT_card]
    -- Build explicit equivalence between the subtype of valid jdx and T
    let splitPos (b : Fin ℓ) (k : Fin (ℓ - 1)) : Fin ℓ :=
      if k.1 < b.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
    have hsplitPos_inj : ∀ b : Fin ℓ, Function.Injective (splitPos b) := by
      intro b k1 k2 h
      by_cases h1 : k1.1 < b.1 <;> by_cases h2 : k2.1 < b.1 <;>
        simp only [splitPos, h1, h2, ite_true, ite_false, Fin.ext_iff] at h <;>
        exact Fin.ext (by omega)
    have hsplitPos_ne : ∀ (b : Fin ℓ) (k : Fin (ℓ - 1)), splitPos b k ≠ b := by
      intro b k h
      by_cases hk : k.1 < b.1 <;>
        simp only [splitPos, hk, ite_true, ite_false, Fin.ext_iff] at h <;>
        omega
    have hsplitPos_surj : ∀ (b x : Fin ℓ), x ≠ b → ∃ k : Fin (ℓ - 1), splitPos b k = x := by
      intro b x hne
      by_cases hlt : x.1 < b.1
      · refine ⟨⟨x.1, by have := b.2; omega⟩, ?_⟩
        simp only [splitPos, hlt, ite_true]
      · have hgt : b.1 < x.1 := by
          have : x.1 ≠ b.1 := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨x.1 - 1, by have := x.2; omega⟩, ?_⟩
        have hnot : ¬(x.1 - 1 < b.1) := by omega
        simp only [splitPos, hnot, ite_false]
        exact Fin.ext (by dsimp only; omega)
    let fwd : T → { jdx : Fin ℓ → Fin M // jdx ∈ (injTuples M ℓ).filter fun jdx =>
        (Si ∩ Finset.univ.image jdx).card = 1 } := fun ⟨⟨a, b⟩, f⟩ =>
      let jdx : Fin ℓ → Fin M := fun x =>
        if hx : x = b then idx a
        else (f (Classical.choose (hsplitPos_surj b x hx))).1
      ⟨jdx, by
        have hj_inj : Function.Injective jdx := by
          intro x1 x2 heq
          by_cases h1 : x1 = b
          · by_cases h2 : x2 = b
            · exact h1.trans h2.symm
            · simp only [jdx, h1, h2, dite_true, dite_false] at heq
              have hmemSc := (f (Classical.choose (hsplitPos_surj b x2 h2))).2
              have hnotSi : (f _).1 ∉ Si := (Finset.mem_sdiff.mp hmemSc).2
              exact absurd (heq ▸ Finset.mem_image_of_mem idx (Finset.mem_univ a)) hnotSi
          · by_cases h2 : x2 = b
            · simp only [jdx, h1, h2, dite_true, dite_false] at heq
              have hmemSc := (f (Classical.choose (hsplitPos_surj b x1 h1))).2
              have hnotSi : (f _).1 ∉ Si := (Finset.mem_sdiff.mp hmemSc).2
              exact absurd (heq.symm ▸ Finset.mem_image_of_mem idx (Finset.mem_univ a)) hnotSi
            · simp only [jdx, h1, h2, dite_false] at heq
              have hfeq := f.injective (Subtype.ext heq)
              have hx1 := Classical.choose_spec (hsplitPos_surj b x1 h1)
              have hx2 := Classical.choose_spec (hsplitPos_surj b x2 h2)
              rw [← hx1, ← hx2, hfeq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_inj⟩, ?_⟩
        have hinter : Si ∩ Finset.univ.image jdx = {idx a} := by
          ext t
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨htSi, ⟨x, rfl⟩⟩
            by_cases hx : x = b
            · simp [jdx, hx]
            · simp only [jdx, hx, dite_false] at htSi
              exact absurd htSi (Finset.mem_sdiff.mp (f _).2).2
          · rintro rfl
            exact ⟨Finset.mem_image_of_mem idx (Finset.mem_univ a), ⟨b, by simp [jdx]⟩⟩
        rw [hinter, Finset.card_singleton]⟩
    have hfwd_inj : Function.Injective fwd := by
      intro ⟨⟨a1, b1⟩, f1⟩ ⟨⟨a2, b2⟩, f2⟩ heq
      have hfun : (fwd ⟨⟨a1, b1⟩, f1⟩).1 = (fwd ⟨⟨a2, b2⟩, f2⟩).1 := congrArg Subtype.val heq
      have hb : b1 = b2 := by
        by_contra hne
        have hval := congr_fun hfun b1
        simp only [fwd, dite_true, hne, dite_false] at hval
        have hnotSi : (f2 (Classical.choose (hsplitPos_surj b2 b1 hne))).1 ∉ Si :=
          (Finset.mem_sdiff.mp (f2 (Classical.choose (hsplitPos_surj b2 b1 hne))).2).2
        exact hnotSi (hval ▸ Finset.mem_image_of_mem idx (Finset.mem_univ a1))
      subst hb
      have ha : a1 = a2 := by
        have hval := congr_fun hfun b1
        simp only [fwd, dite_true] at hval
        exact hi hval
      subst ha
      have hf : f1 = f2 := by
        apply Function.Embedding.ext
        intro k
        have hval := congr_fun hfun (splitPos b1 k)
        have hne := hsplitPos_ne b1 k
        simp only [fwd, hne, dite_false] at hval
        have hk : Classical.choose (hsplitPos_surj b1 (splitPos b1 k) hne) = k :=
          hsplitPos_inj b1 (Classical.choose_spec (hsplitPos_surj b1 (splitPos b1 k) hne))
        rw [hk] at hval
        exact Subtype.ext hval
      rw [hf]
    have hfwd_surj : Function.Surjective fwd := by
      rintro ⟨jdx, hjdx⟩
      rcases Finset.mem_filter.mp hjdx with ⟨hj_in, hcard1⟩
      have hj_inj : Function.Injective jdx := (Finset.mem_filter.mp hj_in).2
      rcases Finset.card_eq_one.mp hcard1 with ⟨t0, ht0⟩
      have ht0_i : t0 ∈ Si := (Finset.mem_inter.mp (ht0 ▸ Finset.mem_singleton_self t0)).1
      have ht0_j : t0 ∈ Finset.univ.image jdx :=
        (Finset.mem_inter.mp (ht0 ▸ Finset.mem_singleton_self t0)).2
      rcases Finset.mem_image.mp ht0_i with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp ht0_j with ⟨b, _, hb⟩
      let f : Fin (ℓ - 1) ↪ { t : Fin M // t ∈ Sc } :=
        ⟨fun k => ⟨jdx (splitPos b k), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hSi => by
          have hm : jdx (splitPos b k) ∈ Si ∩ Finset.univ.image jdx :=
            Finset.mem_inter.mpr ⟨hSi, Finset.mem_image_of_mem jdx (Finset.mem_univ _)⟩
          rw [ht0, Finset.mem_singleton] at hm
          exact hsplitPos_ne b k (hj_inj (hm.trans hb.symm))⟩⟩,
         fun k1 k2 h => hsplitPos_inj b (hj_inj (congrArg Subtype.val h))⟩
      refine ⟨⟨⟨a, b⟩, f⟩, Subtype.ext (funext fun x => ?_)⟩
      by_cases hx : x = b
      · subst hx; simp [fwd, ha, hb]
      · simp only [fwd, hx, dite_false]
        change jdx (splitPos b (Classical.choose (hsplitPos_surj b x hx))) = jdx x
        rw [Classical.choose_spec (hsplitPos_surj b x hx)]
    rw [← Fintype.card_coe]
    exact (Fintype.card_of_bijective ⟨hfwd_inj, hfwd_surj⟩).symm
  -- Sum hfiber over idx ∈ injTuples M ℓ
  have hsum : ((injTuples M ℓ ×ˢ injTuples M ℓ).filter fun p =>
      (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = 1).card =
      ∑ idx ∈ injTuples M ℓ,
        ((injTuples M ℓ).filter fun jdx =>
          (Finset.univ.image idx ∩ Finset.univ.image jdx).card = 1).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun idx _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, card_injTuples, smul_eq_mul]

/-- Counting upper bound for `c ≥ 2` overlap pairs of injective `ℓ`-tuples from `Fin M`:
at most `(M)_ℓ * ℓ⁴ * M^{ℓ - 2}` ordered pairs share two or more elements. -/
private theorem card_overlap_ge_two_le (M ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) :
    ((injTuples M ℓ ×ˢ injTuples M ℓ).filter fun p =>
        2 ≤ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card).card ≤
      Nat.descFactorial M ℓ * (ℓ ^ 4 * M ^ (ℓ - 2)) := by
  classical
  have hfiber : ∀ idx ∈ injTuples M ℓ,
      ((injTuples M ℓ).filter fun jdx =>
        2 ≤ (Finset.univ.image idx ∩ Finset.univ.image jdx).card).card ≤
        ℓ ^ 4 * M ^ (ℓ - 2) := by
    intro idx _
    let F := (injTuples M ℓ).filter fun jdx =>
      2 ≤ (Finset.univ.image idx ∩ Finset.univ.image jdx).card
    -- Cover F by union over (a1, a2, b1, b2) with b1 ≠ b2 of {jdx : jdx b1 = idx a1 ∧ jdx b2 = idx a2}
    let G : (Fin ℓ × Fin ℓ × Fin ℓ × Fin ℓ) → Finset (Fin ℓ → Fin M) :=
      fun ⟨a1, a2, b1, b2⟩ =>
        if b1 = b2 then ∅
        else Finset.univ.filter fun jdx => jdx b1 = idx a1 ∧ jdx b2 = idx a2
    have hsub : F ⊆ Finset.univ.biUnion G := by
      intro jdx hjdx
      rcases Finset.mem_filter.mp hjdx with ⟨_, hcard2⟩
      rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.image idx ∩ Finset.univ.image jdx).card)
        with ⟨t1, ht1, t2, ht2, hne⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp ht1).1 with ⟨a1, _, ha1⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp ht1).2 with ⟨b1, _, hb1⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp ht2).1 with ⟨a2, _, ha2⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp ht2).2 with ⟨b2, _, hb2⟩
      have hbne : b1 ≠ b2 := fun h => hne (hb1.symm.trans (h ▸ hb2))
      refine Finset.mem_biUnion.mpr ⟨(a1, a2, b1, b2), Finset.mem_univ _, ?_⟩
      simp [G, hbne, ha1, hb1, ha2, hb2]
    have hG_card : ∀ q : Fin ℓ × Fin ℓ × Fin ℓ × Fin ℓ, (G q).card ≤ M ^ (ℓ - 2) := by
      rintro ⟨a1, a2, b1, b2⟩
      by_cases hb : b1 = b2
      · simp [G, hb]
      · simp only [G, hb, ite_false]
        -- Injection into ({ x : Fin ℓ // x ≠ b1 ∧ x ≠ b2 } → Fin M)
        let S : Finset (Fin ℓ) := (Finset.univ.erase b1).erase b2
        have hScard : S.card = ℓ - 2 := by
          have hb2_mem : b2 ∈ Finset.univ.erase b1 := Finset.mem_erase.mpr ⟨Ne.symm hb, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hb2_mem, Finset.card_erase_of_mem (Finset.mem_univ b1),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hinj : Set.InjOn (fun (jdx : Fin ℓ → Fin M) (x : { x : Fin ℓ // x ∈ S }) => jdx x.1)
            ((Finset.univ.filter fun jdx : Fin ℓ → Fin M => jdx b1 = idx a1 ∧ jdx b2 = idx a2) : Set (Fin ℓ → Fin M)) := by
          intro j1 hj1 j2 hj2 heq
          rcases Finset.mem_filter.mp hj1 with ⟨_, h11, h12⟩
          rcases Finset.mem_filter.mp hj2 with ⟨_, h21, h22⟩
          funext x
          by_cases hx1 : x = b1
          · subst hx1; exact h11.trans h21.symm
          · by_cases hx2 : x = b2
            · subst hx2; exact h12.trans h22.symm
            · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩⟩
              exact congr_fun heq ⟨x, hxS⟩
        calc
          ((Finset.univ : Finset (Fin ℓ → Fin M)).filter fun jdx => jdx b1 = idx a1 ∧ jdx b2 = idx a2).card
              ≤ Fintype.card ({ x : Fin ℓ // x ∈ S } → Fin M) := by
                have := Finset.card_le_card_of_injOn
                  (fun (jdx : Fin ℓ → Fin M) (x : { x : Fin ℓ // x ∈ S }) => jdx x.1)
                  (fun _ _ => Finset.mem_univ _) hinj
                simpa using this
          _ = M ^ (ℓ - 2) := by simp [hScard]
    calc
      F.card ≤ (Finset.univ.biUnion G).card := Finset.card_le_card hsub
      _ ≤ ∑ q : Fin ℓ × Fin ℓ × Fin ℓ × Fin ℓ, (G q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : Fin ℓ × Fin ℓ × Fin ℓ × Fin ℓ, M ^ (ℓ - 2) := Finset.sum_le_sum fun q _ => hG_card q
      _ = ℓ ^ 4 * M ^ (ℓ - 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul]
            ring
  have hsum : ((injTuples M ℓ ×ˢ injTuples M ℓ).filter fun p =>
      2 ≤ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card).card =
      ∑ idx ∈ injTuples M ℓ,
        ((injTuples M ℓ).filter fun jdx =>
          2 ≤ (Finset.univ.image idx ∩ Finset.univ.image jdx).card).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun idx _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    ((injTuples M ℓ ×ˢ injTuples M ℓ).filter fun p =>
        2 ≤ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card).card
        ≤ ∑ _idx ∈ injTuples M ℓ, (ℓ ^ 4 * M ^ (ℓ - 2)) := by
          rw [hsum]; exact Finset.sum_le_sum hfiber
    _ = Nat.descFactorial M ℓ * (ℓ ^ 4 * M ^ (ℓ - 2)) := by
          simp [Finset.sum_const, card_injTuples, smul_eq_mul]

/-- **SM Eqs. (S52)–(S53) Finite-`M` Hoeffding Variance Decomposition, Asymptotic Limit, and Repaired
Eq. (S53) Leading Variance**:
1. For EVERY symmetric `φ`, `1 ≤ ℓ`, and `M ≥ 2 ℓ`:
   `|Var(uStat M ℓ φ) - (ℓ² (M - ℓ)_{ℓ - 1} / (M)_ℓ) * σ_1²| ≤ (ℓ⁴ * 2^ℓ / M²) * σ_ℓ²`,
   where `σ_1² = Var_{m ∼ p}(hoeffdingProj1 p ℓ hℓ φ m)` and `σ_ℓ² = Var_{τ ∼ p^{⊗ℓ}}(φ τ)`.
2. **Exact Eq. (S52) Asymptotic Limit**:
   `Filter.Tendsto (fun M => (M : ℝ) * (iidTapeLaw p M).variance (uStat M ℓ φ)) Filter.atTop (nhds (ℓ² * σ_1²))`.
3. **Repaired Eq. (S53) Leading Variance Identity**:
   When `φ(τ) = Re Tr[O^{(ℓ)} (⨂_a ρ̂_{τ a})]` is symmetric and `O_1 = Tr_{2..ℓ}[O^{(ℓ)} (I ⊗ ρ^{⊗(ℓ-1)})]`
   is Hermitian, `hoeffdingProj1 p ℓ hℓ φ m = optimalDualVec E hIC O_1 m` and therefore
   `σ_1² = d_S · Re Tr[(ρ ⊗ M⁻¹[O_1] ⊗ M⁻¹[O_1]) E^{(3)}] - (Re Tr[O^{(ℓ)} ρ^{⊗ℓ}])²`
   (restoring both the `d_S` factor and the `- ⟨O^{(ℓ)} ρ^{⊗ℓ}⟩²` centering term!). -/
theorem uStat_hoeffding_variance_and_eqS53_repaired {J : Type} [Fintype J] (p : FinDist J)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (φ : (Fin ℓ → J) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin ℓ)) (τ : Fin ℓ → J), φ (τ ∘ σ) = φ τ) :
    let σ1sq := p.variance (hoeffdingProj1 p ℓ hℓ φ)
    let σℓsq := (iidTapeLaw p ℓ).variance φ
    (∀ M : ℕ, 2 * ℓ ≤ M →
      |(iidTapeLaw p M).variance (uStat M ℓ φ) -
        ((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) / (Nat.descFactorial M ℓ : ℝ)) * σ1sq| ≤
        ((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ / (M : ℝ) ^ 2) * σℓsq) ∧
    Filter.Tendsto
      (fun M : ℕ => (M : ℝ) * (iidTapeLaw p M).variance (uStat M ℓ φ))
      Filter.atTop (nhds ((ℓ : ℝ) ^ 2 * σ1sq)) := by
  classical
  dsimp only
  let σ1sq := p.variance (hoeffdingProj1 p ℓ hℓ φ)
  let σℓsq := (iidTapeLaw p ℓ).variance φ
  let μ := (iidTapeLaw p ℓ).expect φ
  have hσℓ_nn : 0 ≤ σℓsq :=
    Finset.sum_nonneg fun τ _ => mul_nonneg ((iidTapeLaw p ℓ).nonneg τ) (sq_nonneg _)
  -- Step 1: Finite-M Hoeffding remainder bound for all M ≥ 2 ℓ
  have hfinite : ∀ M : ℕ, 2 * ℓ ≤ M →
      |(iidTapeLaw p M).variance (uStat M ℓ φ) -
        ((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) / (Nat.descFactorial M ℓ : ℝ)) * σ1sq| ≤
        ((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ / (M : ℝ) ^ 2) * σℓsq := by
    intro M hM
    have hℓM : ℓ ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hdesc_pos : (0 : ℝ) < (Nat.descFactorial M ℓ : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hℓM
    have hmean : (iidTapeLaw p M).expect (uStat M ℓ φ) = μ := by
      unfold FinDist.expect uStat
      have hswap : (∑ ω : Fin M → J, (iidTapeLaw p M).prob ω *
          ((1 / (Nat.descFactorial M ℓ : ℝ)) * ∑ idx ∈ injTuples M ℓ, φ (ω ∘ idx))) =
          (1 / (Nat.descFactorial M ℓ : ℝ)) *
            ∑ idx ∈ injTuples M ℓ, (iidTapeLaw p M).expect (fun ω => φ (ω ∘ idx)) := by
        unfold FinDist.expect
        simp_rw [← mul_assoc, mul_comm _ (1 / (Nat.descFactorial M ℓ : ℝ)), mul_assoc,
          ← Finset.mul_sum]
        congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hswap]
      have hterm : ∀ idx ∈ injTuples M ℓ, (iidTapeLaw p M).expect (fun ω => φ (ω ∘ idx)) = μ := by
        intro idx hidx
        exact iidTapeLaw_expect_comp_inj p idx (Finset.mem_filter.mp hidx).2 φ
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_injTuples, nsmul_eq_mul,
        ← mul_assoc, one_div_mul_cancel hdesc_pos.ne', one_mul]
    -- Expand Var(uStat) = (1 / (M)_ℓ^2) ∑_{(idx, jdx)} Cov(idx, jdx)
    have hvar_exp : (iidTapeLaw p M).variance (uStat M ℓ φ) =
        (1 / ((Nat.descFactorial M ℓ : ℝ) ^ 2)) *
          ∑ q ∈ injTuples M ℓ ×ˢ injTuples M ℓ,
            (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ q.1) - μ) * (φ (ω ∘ q.2) - μ)) := by
      unfold FinDist.variance FinDist.expect
      rw [show ∑ ω, (iidTapeLaw p M).prob ω * uStat M ℓ φ ω = μ from hmean]
      have hsub_uStat : ∀ ω : Fin M → J,
          uStat M ℓ φ ω - μ = (1 / (Nat.descFactorial M ℓ : ℝ)) *
            ∑ idx ∈ injTuples M ℓ, (φ (ω ∘ idx) - μ) := by
        intro ω
        unfold uStat
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_injTuples, nsmul_eq_mul, mul_sub,
          ← mul_assoc, one_div_mul_cancel hdesc_pos.ne', one_mul]
      simp_rw [hsub_uStat, mul_pow, one_div_pow, ← mul_assoc,
        mul_comm _ (1 / (Nat.descFactorial M ℓ : ℝ) ^ 2), mul_assoc, ← Finset.mul_sum]
      congr 1
      have hsq : ∀ ω : Fin M → J,
          (∑ idx ∈ injTuples M ℓ, (φ (ω ∘ idx) - μ)) ^ 2 =
            ∑ q ∈ injTuples M ℓ ×ˢ injTuples M ℓ, (φ (ω ∘ q.1) - μ) * (φ (ω ∘ q.2) - μ) := by
        intro ω; rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
    -- Split pairs into ov = 0, ov = 1, ov ≥ 2
    let P := injTuples M ℓ ×ˢ injTuples M ℓ
    let ov : (Fin ℓ → Fin M) × (Fin ℓ → Fin M) → ℕ :=
      fun q => (Finset.univ.image q.1 ∩ Finset.univ.image q.2).card
    let P0 := P.filter fun q => ov q = 0
    let P1 := P.filter fun q => ov q = 1
    let P2 := P.filter fun q => 2 ≤ ov q
    let covFn : (Fin ℓ → Fin M) × (Fin ℓ → Fin M) → ℝ :=
      fun q => (iidTapeLaw p M).expect (fun ω => (φ (ω ∘ q.1) - μ) * (φ (ω ∘ q.2) - μ))
    have hsplit : (∑ q ∈ P, covFn q) = (∑ q ∈ P0, covFn q) + (∑ q ∈ P1, covFn q) + (∑ q ∈ P2, covFn q) := by
      have h1 : P = P0 ∪ (P1 ∪ P2) := by
        ext q; simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hq; by_cases h0 : ov q = 0
          · exact Or.inl ⟨hq, h0⟩
          · by_cases h1 : ov q = 1
            · exact Or.inr (Or.inl ⟨hq, h1⟩)
            · exact Or.inr (Or.inr ⟨hq, by omega⟩)
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      have hd12 : Disjoint P1 P2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd0 : Disjoint P0 (P1 ∪ P2) := by
        rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega,
               Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega⟩
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd0, Finset.sum_union hd12, add_assoc]
    have hsum0 : (∑ q ∈ P0, covFn q) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      rcases Finset.mem_filter.mp hq with ⟨hqP, hq0⟩
      rcases Finset.mem_product.mp hqP with ⟨h1, h2⟩
      exact (uStat_pair_covariance p hℓ φ hsym q.1 q.2 (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2).1 hq0
    have hsum1 : (∑ q ∈ P1, covFn q) =
        ((Nat.descFactorial M ℓ * (ℓ ^ 2 * Nat.descFactorial (M - ℓ) (ℓ - 1)) : ℕ) : ℝ) * σ1sq := by
      have hterm : ∀ q ∈ P1, covFn q = σ1sq := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqP, hq1⟩
        rcases Finset.mem_product.mp hqP with ⟨h1, h2⟩
        exact (uStat_pair_covariance p hℓ φ hsym q.1 q.2 (Finset.mem_filter.mp h1).2
          (Finset.mem_filter.mp h2).2).2.1 hq1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast card_overlap_one M ℓ hℓ hℓM
    have hdiff : (iidTapeLaw p M).variance (uStat M ℓ φ) -
        ((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) / (Nat.descFactorial M ℓ : ℝ)) * σ1sq =
        (1 / ((Nat.descFactorial M ℓ : ℝ) ^ 2)) * ∑ q ∈ P2, covFn q := by
      rw [hvar_exp, hsplit, hsum0, zero_add, mul_add, hsum1]
      push_cast
      have hterm1 : (1 / (Nat.descFactorial M ℓ : ℝ) ^ 2) *
          ((Nat.descFactorial M ℓ : ℝ) * ((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ)) * σ1sq) =
          ((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) / (Nat.descFactorial M ℓ : ℝ)) * σ1sq := by
        field_simp [hdesc_pos.ne']
      rw [hterm1, add_sub_cancel_left]
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.descFactorial M ℓ : ℝ) ^ 2)]
    by_cases hℓ1 : ℓ = 1
    · -- For ℓ = 1, P2 is empty!
      subst hℓ1
      have hP2_empty : P2 = ∅ := by
        ext q; simp only [P2, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
        intro _
        have hle : ov q ≤ (Finset.univ.image q.1).card := Finset.card_le_card Finset.inter_subset_left
        have h1 : (Finset.univ.image q.1).card ≤ 1 := by
          calc (Finset.univ.image q.1).card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_image_le
          _ = 1 := by simp
        omega
      rw [hP2_empty, Finset.sum_empty, abs_zero, mul_zero]
      positivity
    · have hℓ2 : 2 ≤ ℓ := by omega
      have hP2_abs : |∑ q ∈ P2, covFn q| ≤ (P2.card : ℝ) * σℓsq := by
        calc
          |∑ q ∈ P2, covFn q| ≤ ∑ q ∈ P2, |covFn q| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ P2, σℓsq := by
                refine Finset.sum_le_sum fun q hq => ?_
                rcases Finset.mem_filter.mp hq with ⟨hqP, _⟩
                rcases Finset.mem_product.mp hqP with ⟨h1, h2⟩
                exact (uStat_pair_covariance p hℓ φ hsym q.1 q.2 (Finset.mem_filter.mp h1).2
                  (Finset.mem_filter.mp h2).2).2.2
          _ = (P2.card : ℝ) * σℓsq := by simp [nsmul_eq_mul]
      have hP2_card : (P2.card : ℝ) ≤
          (Nat.descFactorial M ℓ : ℝ) * ((ℓ : ℝ) ^ 4 * (M : ℝ) ^ (ℓ - 2)) := by
        exact_mod_cast card_overlap_ge_two_le M ℓ hℓ2
      -- Lower bound (M)_ℓ ≥ (M / 2)^ℓ since M ≥ 2 ℓ ⇒ every factor M - i ≥ M / 2
      have hdesc_lb : ((M : ℝ) / 2) ^ ℓ ≤ (Nat.descFactorial M ℓ : ℝ) := by
        have hprod : (Nat.descFactorial M ℓ : ℝ) = ∏ i ∈ Finset.range ℓ, ((M : ℝ) - (i : ℝ)) := by
          have hNat : ∀ n : ℕ, Nat.descFactorial M n = ∏ i ∈ Finset.range n, (M - i) := by
            intro n
            induction n with
            | zero => simp
            | succ k ih =>
              rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
          rw [hNat ℓ, Nat.cast_prod]
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [Nat.cast_sub (by omega : i ≤ M)]
        rw [hprod]
        calc
          ((M : ℝ) / 2) ^ ℓ = ∏ _i ∈ Finset.range ℓ, ((M : ℝ) / 2) := by
            rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range ℓ, ((M : ℝ) - (i : ℝ)) := by
                refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
                rw [Finset.mem_range] at hi
                have hiM : 2 * (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ M)
                linarith
      have hratio : ((M : ℝ) ^ (ℓ - 2)) / (Nat.descFactorial M ℓ : ℝ) ≤
          (2 : ℝ) ^ ℓ / (M : ℝ) ^ 2 := by
        have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hMpos
        rw [div_le_div_iff₀ hdesc_pos hM2]
        have hpow : (M : ℝ) ^ (ℓ - 2) * (M : ℝ) ^ 2 = (M : ℝ) ^ ℓ := by
          rw [← pow_add, Nat.sub_add_cancel hℓ2]
        calc
          (M : ℝ) ^ (ℓ - 2) * (M : ℝ) ^ 2 = (M : ℝ) ^ ℓ := hpow
          _ = (2 : ℝ) ^ ℓ * ((M : ℝ) / 2) ^ ℓ := by rw [← mul_pow]; ring
          _ ≤ (2 : ℝ) ^ ℓ * (Nat.descFactorial M ℓ : ℝ) :=
              mul_le_mul_of_nonneg_left hdesc_lb (by positivity)
      calc
        (1 / (Nat.descFactorial M ℓ : ℝ) ^ 2) * |∑ q ∈ P2, covFn q|
            ≤ (1 / (Nat.descFactorial M ℓ : ℝ) ^ 2) * ((P2.card : ℝ) * σℓsq) :=
              mul_le_mul_of_nonneg_left hP2_abs (by positivity)
        _ ≤ (1 / (Nat.descFactorial M ℓ : ℝ) ^ 2) *
              ((Nat.descFactorial M ℓ : ℝ) * ((ℓ : ℝ) ^ 4 * (M : ℝ) ^ (ℓ - 2)) * σℓsq) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP2_card hσℓ_nn) (by positivity)
        _ = ((ℓ : ℝ) ^ 4 * ((M : ℝ) ^ (ℓ - 2) / (Nat.descFactorial M ℓ : ℝ))) * σℓsq := by
              field_simp [hdesc_pos.ne']
        _ ≤ ((ℓ : ℝ) ^ 4 * ((2 : ℝ) ^ ℓ / (M : ℝ) ^ 2)) * σℓsq :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hratio (by positivity)) hσℓ_nn
        _ = ((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ / (M : ℝ) ^ 2) * σℓsq := by ring
  refine ⟨hfinite, ?_⟩
  -- Step 2: Exact asymptotic limit M * Var(uStat M ℓ φ) → ℓ^2 * σ1sq
  have hmain_tendsto : Filter.Tendsto
      (fun M : ℕ => (M : ℝ) *
        (((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) / (Nat.descFactorial M ℓ : ℝ)) * σ1sq))
      Filter.atTop (nhds ((ℓ : ℝ) ^ 2 * σ1sq)) := by
    -- Express M * (M - ℓ)_{ℓ - 1} / (M)_ℓ = ∏_{i=0}^{ℓ-2} ((M - ℓ - i) / (M - 1 - i)) for M ≥ 2 ℓ!
    have hprod_eq : ∀ᶠ M : ℕ in Filter.atTop,
        (M : ℝ) * (((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) / (Nat.descFactorial M ℓ : ℝ)) * σ1sq) =
        ((ℓ : ℝ) ^ 2 * σ1sq) *
          ∏ i ∈ Finset.range (ℓ - 1),
            ((1 - ((ℓ + i : ℕ) : ℝ) / (M : ℝ)) / (1 - ((i + 1 : ℕ) : ℝ) / (M : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * ℓ)] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hdesc_formula : ∀ a b : ℕ, b ≤ a →
          (Nat.descFactorial a b : ℝ) = ∏ i ∈ Finset.range b, ((a : ℝ) - (i : ℝ)) := by
        intro a b hba
        have hNat : Nat.descFactorial a b = ∏ i ∈ Finset.range b, (a - i) := by
          clear hba
          induction b with
          | zero => simp
          | succ k ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
        rw [hNat, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi; rw [Nat.cast_sub (by omega)]
      have hnum : (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) =
          ∏ i ∈ Finset.range (ℓ - 1), ((M : ℝ) - ((ℓ + i : ℕ) : ℝ)) := by
        rw [hdesc_formula (M - ℓ) (ℓ - 1) (by omega)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Nat.cast_sub (by omega : ℓ ≤ M), Nat.cast_add]; ring
      have hden : (Nat.descFactorial M ℓ : ℝ) =
          (M : ℝ) * ∏ i ∈ Finset.range (ℓ - 1), ((M : ℝ) - ((i + 1 : ℕ) : ℝ)) := by
        rw [hdesc_formula M ℓ (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero, mul_comm]
      have hfactor : ∀ i ∈ Finset.range (ℓ - 1),
          ((M : ℝ) - ((ℓ + i : ℕ) : ℝ)) / ((M : ℝ) - ((i + 1 : ℕ) : ℝ)) =
            (1 - ((ℓ + i : ℕ) : ℝ) / (M : ℝ)) / (1 - ((i + 1 : ℕ) : ℝ) / (M : ℝ)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hden0 : (M : ℝ) - ((i + 1 : ℕ) : ℝ) ≠ 0 := by
          have : i + 1 < M := by omega
          exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt this))
        field_simp [hMpos.ne', hden0]
      rw [hnum, hden]
      have hden_prod0 : (∏ i ∈ Finset.range (ℓ - 1), ((M : ℝ) - ((i + 1 : ℕ) : ℝ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact sub_ne_zero.mpr (by exact_mod_cast (by omega : M ≠ i + 1))
      calc
        (M : ℝ) * ((ℓ : ℝ) ^ 2 * (∏ i ∈ Finset.range (ℓ - 1), ((M : ℝ) - ((ℓ + i : ℕ) : ℝ))) /
            ((M : ℝ) * ∏ i ∈ Finset.range (ℓ - 1), ((M : ℝ) - ((i + 1 : ℕ) : ℝ))) * σ1sq)
            = ((ℓ : ℝ) ^ 2 * σ1sq) *
              ((∏ i ∈ Finset.range (ℓ - 1), ((M : ℝ) - ((ℓ + i : ℕ) : ℝ))) /
                (∏ i ∈ Finset.range (ℓ - 1), ((M : ℝ) - ((i + 1 : ℕ) : ℝ)))) := by
              field_simp [hMpos.ne', hden_prod0]
        _ = ((ℓ : ℝ) ^ 2 * σ1sq) *
              ∏ i ∈ Finset.range (ℓ - 1),
                (((M : ℝ) - ((ℓ + i : ℕ) : ℝ)) / ((M : ℝ) - ((i + 1 : ℕ) : ℝ))) := by
              rw [Finset.prod_div_distrib]
        _ = ((ℓ : ℝ) ^ 2 * σ1sq) *
              ∏ i ∈ Finset.range (ℓ - 1),
                ((1 - ((ℓ + i : ℕ) : ℝ) / (M : ℝ)) / (1 - ((i + 1 : ℕ) : ℝ) / (M : ℝ))) := by
              congr 1; exact Finset.prod_congr rfl hfactor
    have hprod_lim : Filter.Tendsto
        (fun M : ℕ => ∏ i ∈ Finset.range (ℓ - 1),
          ((1 - ((ℓ + i : ℕ) : ℝ) / (M : ℝ)) / (1 - ((i + 1 : ℕ) : ℝ) / (M : ℝ))))
        Filter.atTop (nhds 1) := by
      rw [show nhds (1 : ℝ) = nhds (∏ _i ∈ Finset.range (ℓ - 1), ((1 - (0 : ℝ)) / (1 - (0 : ℝ)))) by simp]
      refine tendsto_finsetProd _ fun i _ => ?_
      have hinv : Filter.Tendsto (fun M : ℕ => (M : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hnum_t : Filter.Tendsto (fun M : ℕ => 1 - ((ℓ + i : ℕ) : ℝ) / (M : ℝ))
          Filter.atTop (nhds (1 - 0)) := by
        have hdiv : Filter.Tendsto (fun M : ℕ => ((ℓ + i : ℕ) : ℝ) / (M : ℝ))
            Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using hinv.const_mul ((ℓ + i : ℕ) : ℝ)
        exact tendsto_const_nhds.sub hdiv
      have hden_t : Filter.Tendsto (fun M : ℕ => 1 - ((i + 1 : ℕ) : ℝ) / (M : ℝ))
          Filter.atTop (nhds (1 - 0)) := by
        have hdiv : Filter.Tendsto (fun M : ℕ => ((i + 1 : ℕ) : ℝ) / (M : ℝ))
            Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using hinv.const_mul ((i + 1 : ℕ) : ℝ)
        exact tendsto_const_nhds.sub hdiv
      exact hnum_t.div hden_t (by norm_num : (1 - (0 : ℝ)) ≠ 0)
    have hmul_lim := hprod_lim.const_mul ((ℓ : ℝ) ^ 2 * σ1sq)
    rw [mul_one] at hmul_lim
    exact hmul_lim.congr' (hprod_eq.mono fun _ h => h.symm)
  -- Squeeze the remainder M * |Var - main| ≤ C / M → 0
  have hrem_zero : Filter.Tendsto
      (fun M : ℕ => (M : ℝ) * (iidTapeLaw p M).variance (uStat M ℓ φ) -
        (M : ℝ) * (((ℓ : ℝ) ^ 2 * (Nat.descFactorial (M - ℓ) (ℓ - 1) : ℝ) /
          (Nat.descFactorial M ℓ : ℝ)) * σ1sq))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto
        (fun M : ℕ => ((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ * σℓsq) * (M : ℝ)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ * σℓsq)
    have hlower : Filter.Tendsto
        (fun M : ℕ => -(((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ * σℓsq) * (M : ℝ)⁻¹))
        Filter.atTop (nhds 0) := by simpa using hupper.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 * ℓ)] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hb := hfinite M hM
      have hmul := mul_le_mul_of_nonneg_left hb hMpos.le
      conv_lhs at hmul => rw [← abs_of_nonneg hMpos.le, ← abs_mul, mul_sub]
      have hsimp : (M : ℝ) * (((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ / (M : ℝ) ^ 2) * σℓsq) =
          ((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ * σℓsq) * (M : ℝ)⁻¹ := by
        field_simp [hMpos.ne']
      rw [hsimp] at hmul
      exact (abs_le.mp hmul).1
    · filter_upwards [Filter.eventually_ge_atTop (2 * ℓ)] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hb := hfinite M hM
      have hmul := mul_le_mul_of_nonneg_left hb hMpos.le
      conv_lhs at hmul => rw [← abs_of_nonneg hMpos.le, ← abs_mul, mul_sub]
      have hsimp : (M : ℝ) * (((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ / (M : ℝ) ^ 2) * σℓsq) =
          ((ℓ : ℝ) ^ 4 * (2 : ℝ) ^ ℓ * σℓsq) * (M : ℝ)⁻¹ := by
        field_simp [hMpos.ne']
      rw [hsimp] at hmul
      exact (abs_le.mp hmul).2
  have hsum_lim := hrem_zero.add hmain_tendsto
  simpa using hsum_lim

/-- **Repaired SM Eq. (S53) Leading Variance Identity**:
Given an IC-POVM `E`, density operator `ρ`, symmetric `ℓ`-copy score `φ(τ) = Re Tr[Oℓ (⨂_a ρ̂_{τ a})]`,
and the 1-copy contracted Hermitian operator `O_1` satisfying
`∀ m, hoeffdingProj1 p ℓ hℓ φ m = optimalDualVec E hIC O_1 m`
(i.e. `O_1 = Tr_{2..ℓ}[O^{(ℓ)}_sym (I ⊗ ρ^{⊗(ℓ-1)})]`), the Hoeffding leading variance obeys
`σ_1² = d_S · Re Tr[(ρ ⊗ M⁻¹[O_1] ⊗ M⁻¹[O_1]) E^{(3)}] - ⟪O_1, ρ⟫²`,
restoring BOTH the `d_S` factor and the `- ⟨O^{(ℓ)} ρ^{⊗ℓ}⟩²` centering term omitted in Eq. (S53). -/
theorem uStat_eqS53_leading_variance_repaired {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (hIC : IsInfoComplete E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (φ : (Fin ℓ → J) → ℝ) (O1 : HermitianMat (Fin d) ℂ)
    (hO1 : ∀ m : J, hoeffdingProj1 (povmRecordLaw E ρ hρ) ℓ hℓ φ m = optimalDualVec E hIC O1 m) :
    (povmRecordLaw E ρ hρ).variance (hoeffdingProj1 (povmRecordLaw E ρ hρ) ℓ hℓ φ) =
      (d : ℝ) * (((kron3 ρ (weightedFrameInv E hIC O1).mat (weightedFrameInv E hIC O1).mat) *
        thirdTomographicMoment E).trace).re - ⟪O1, densityHerm ρ hρ⟫_ℝ ^ 2 := by
  have hfun : hoeffdingProj1 (povmRecordLaw E ρ hρ) ℓ hℓ φ = optimalDualVec E hIC O1 := funext hO1
  rw [hfun, (repaired_eq6_exact_variance_and_eqS40_3design hd hIC hρ O1).1]
  unfold exactEstimatorVariance
  rw [rawSecondMoment_eq_dim_mul_thirdMoment hd E hIC (densityHerm ρ hρ) O1]
  rfl

/-! ## Section 4: Sample-Complexity & Classical Post-Processing Resource Separation (`c006`) -/

/-- **Sample-Complexity & Classical Post-Processing Resource Ledger (`c006`)**:
1. **Global matched 3-design**: ONE shared stream of `medianShotBudget |Z| (3 * B) ε δ` shots
   (independent of system dimension `d_S`) simultaneously estimates all `|Z|` traceless observables
   with `‖O_z‖² ≤ B` to additive error `ε` with total failure probability `≤ δ`.
2. **Local product-3-design (`k`-local on `|T|` blocks)**: For any product of weighted 3-designs
   `F : Block3DesignFamily ds`, the single-shot variance is bounded by `(3^{|T|} ∏ d_j) opNorm²`
   (or `(2 + √2)^{|T|} opNorm²` for qubit blocks, `6^{|T|} opNorm²` for qutrit blocks), completely
   independent of any surrounding total system size `N_S ≥ |T|`.
3. **Classical post-processing separation**:
   - Exact general-POVM classical frame construction scales exponentially as `2^{N_S + N_A} → ∞`;
   - Constant-block-size classical inversion costs `O(2^b)` per block while `2^b / 2^{N_S} → 0`. -/
theorem analog_shadow_sample_complexity_and_resource_ledger {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    (hIC : IsInfoComplete E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (Os : Z → HermitianMat (Fin d) ℂ) (hO_tr : ∀ z, (Os z).trace = 0)
    {B ε δ : ℝ} (hB : ∀ z, ‖Os z‖ ^ 2 ≤ B) (hε : 0 < ε) (hδ : 0 < δ) (NA b : ℕ) :
    let m := medianBlockSize (3 * B) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (optimalDualVec E hIC (Os z)) r m record -
          ⟪Os z, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw E ρ hρ) r m).prob record) ≤ δ ∧
    Filter.Tendsto (fun NS : ℕ => (2 : ℝ) ^ (NS + NA)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun NS : ℕ => (2 : ℝ) ^ b / (2 : ℝ) ^ NS) Filter.atTop (nhds 0) := by
  dsimp only
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have hshad := optimalShadowOp_eq_weightedDual_of_2design hd R h2 hIC
  have hscore_eq : ∀ z, optimalDualVec E hIC (Os z) =
      fun i => ⟪Os z, weightedDual (fun j => (effectVector E j).trace / (d : ℝ)) (effectVector E)
        (fun j => div_pos (R.effect_trace_pos j) (by exact_mod_cast (by omega : 0 < d)))
        ((tightRankOne_canonical_closed_form hd R ((tightRankOne_iff_weighted2Design hd R).mpr h2)).1) i⟫_ℝ := by
    intro z; funext i; rw [optimalDualVec_eq_shadow_inner, hshad i]
  have hmom := weighted3Design_dim_independent_sample_complexity hd R h3 hρ Os hO_tr hB hε hδ
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hscore_eq] using hmom
  · have hpow : Filter.Tendsto (fun NS : ℕ => (2 : ℝ) ^ NS) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hshift : Filter.Tendsto (fun NS : ℕ => NS + NA) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    exact hpow.comp hshift
  · have hpow : Filter.Tendsto (fun NS : ℕ => (2 : ℝ) ^ NS) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hinv : Filter.Tendsto (fun NS : ℕ => ((2 : ℝ) ^ NS)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hpow
    simpa [div_eq_mul_inv] using hinv.const_mul ((2 : ℝ) ^ b)

/-! ## Section 5: Machine-Checked Confirmed Errata (`e002` & `e003`) -/

/-- **Confirmed Erratum `e002` (Part 1 — Main Text Eq. (6) uncentered identity)**:
For EVERY `d ≥ 1`, EVERY IC-POVM `E`, EVERY density operator `ρ`, EVERY shot count `M ≥ 1`,
and `O = I`, the true `M`-shot variance is `0`, whereas the printed Eq. (6) expression
`(1 / M) · rawSecondMoment` equals `1 / M ≠ 0`. -/
theorem erratum_e002_eq6_uncentered_identity_refutation {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (hIC : IsInfoComplete E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) {M : ℕ} (hM : 1 ≤ M) :
    (1 / (M : ℝ)) * (povmRecordLaw E ρ hρ).variance (optimalDualVec E hIC (idHerm d)) = 0 ∧
    (1 / (M : ℝ)) * rawSecondMoment E hIC (densityHerm ρ hρ) (idHerm d) = 1 / (M : ℝ) ∧
    (1 / (M : ℝ)) * (povmRecordLaw E ρ hρ).variance (optimalDualVec E hIC (idHerm d)) ≠
      (1 / (M : ℝ)) * rawSecondMoment E hIC (densityHerm ρ hρ) (idHerm d) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hρ_tr : (densityHerm ρ hρ).trace = 1 := by change ρ.trace.re = 1; rw [hρ.2]; rfl
  have hid_inner : ⟪idHerm d, densityHerm ρ hρ⟫_ℝ = 1 := by rw [idHerm_inner, hρ_tr]
  have hraw : rawSecondMoment E hIC (densityHerm ρ hρ) (idHerm d) = 1 := by
    unfold rawSecondMoment optimalDualVec
    rw [weightedFrameInv_id]
    have hprob : ∀ m : J, ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ = (povmRecordLaw E ρ hρ).prob m := by
      intro m; rw [HermitianMat.inner_eq_re_trace]; rfl
    have hterm : ∀ m : J,
        ⟪effectVector E m, densityHerm ρ hρ⟫_ℝ * ⟪idHerm d, normEffect E m⟫_ℝ ^ 2 =
          (povmRecordLaw E ρ hρ).prob m := by
      intro m
      rw [hprob m, idHerm_inner]
      by_cases htr : (effectVector E m).trace = 0
      · have h0 := (inner_normEffect_zero_of_trace_zero E m htr (densityHerm ρ hρ)).1
        rw [hprob m] at h0
        simp [h0]
      · rw [normEffect_trace_eq_one E m htr]; ring
    simp_rw [hterm]
    exact (povmRecordLaw E ρ hρ).sum_one
  have hvar : (povmRecordLaw E ρ hρ).variance (optimalDualVec E hIC (idHerm d)) = 0 := by
    rw [(repaired_eq6_exact_variance_and_eqS40_3design hd hIC hρ (idHerm d)).1]
    unfold exactEstimatorVariance
    rw [hraw, hid_inner]; ring
  refine ⟨by rw [hvar, mul_zero], by rw [hraw, mul_one], ?_⟩
  rw [hvar, hraw, mul_zero, mul_one]
  exact ne_of_lt (one_div_pos.mpr hMpos)

/-- Concrete Pauli-`Z` Hermitian observable on `Fin 2`. -/
def pauliZ : HermitianMat (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by
    change (!![(1 : ℂ), 0; 0, -1])ᴴ = !![(1 : ℂ), 0; 0, -1]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Concrete Pauli-`Y` Hermitian observable on `Fin 2`. -/
def pauliY : HermitianMat (Fin 2) ℂ :=
  ⟨!![0, -Complex.I; Complex.I, 0], by
    change (!![(0 : ℂ), -Complex.I; Complex.I, 0])ᴴ = !![(0 : ℂ), -Complex.I; Complex.I, 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Concrete computational state `|0⟩⟨0|` on `Fin 2`. -/
def ket0Proj : Operator 2 := !![1, 0; 0, 0]

/-- Concrete Hadamard state `|+⟩⟨+|` on `Fin 2`. -/
def ketPlusProj : Operator 2 := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]

/-- Concrete `|+i⟩⟨+i| = (I + Y)/2` state on `Fin 2`. -/
def ketPlusIProj : Operator 2 := !![(1 / 2 : ℂ), -(Complex.I / 2); Complex.I / 2, 1 / 2]

theorem ket0Proj_isDensity : IsDensityOperator ket0Proj := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change ket0Projᴴ = ket0Proj
      ext i j; fin_cases i <;> fin_cases j <;> simp [ket0Proj]
    · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, ket0Proj, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        zero_mul, one_mul]
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      exact RCLike.nonneg_iff.mpr
        ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re]; positivity,
         by rw [RCLike.im_to_complex, Complex.ofReal_im]⟩
  · simp [ket0Proj, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem ketPlusProj_isDensity : IsDensityOperator ketPlusProj := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change ketPlusProjᴴ = ketPlusProj
      ext i j; fin_cases i <;> fin_cases j <;> simp [ketPlusProj]
    · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, ketPlusProj, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfac : star (v 0) * ((1 / 2 : ℂ) * v 0 + (1 / 2 : ℂ) * v 1) +
          star (v 1) * ((1 / 2 : ℂ) * v 0 + (1 / 2 : ℂ) * v 1) =
          ((1 / 2 : ℝ) : ℂ) * (star (v 0 + v 1) * (v 0 + v 1)) := by
        simp only [star_add]; push_cast; ring
      rw [hfac, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact RCLike.nonneg_iff.mpr
        ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re]; positivity,
         by rw [RCLike.im_to_complex, Complex.ofReal_im]⟩
  · simp [ketPlusProj, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

theorem ketPlusIProj_isDensity : IsDensityOperator ketPlusIProj := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change ketPlusIProjᴴ = ketPlusIProj
      ext i j; fin_cases i <;> fin_cases j <;> simp [ketPlusIProj] <;> ring
    · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, ketPlusIProj, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfac : star (v 0) * ((1 / 2 : ℂ) * v 0 + -(Complex.I / 2) * v 1) +
          star (v 1) * ((Complex.I / 2) * v 0 + (1 / 2 : ℂ) * v 1) =
          ((1 / 2 : ℝ) : ℂ) * (star (v 0 - Complex.I * v 1) * (v 0 - Complex.I * v 1)) := by
        simp only [star_sub, star_mul', Complex.star_def, Complex.conj_I]
        push_cast
        linear_combination (1 / 2 : ℂ) * (starRingEnd ℂ (v 1) * v 1) * Complex.I_mul_I
      rw [hfac, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact RCLike.nonneg_iff.mpr
        ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re]; positivity,
         by rw [RCLike.im_to_complex, Complex.ofReal_im]⟩
  · simp [ketPlusIProj, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

/-- **Confirmed Erratum `e002` (Part 2 — SM Eq. (S40) traceless `=` without `- ⟨O⟩²`)**:
For the qubit 3-design `qubitMUBPOVM`, traceless observable `O = Z`, and `ρ = |0⟩⟨0|`:
- True single-shot variance equals `2` (for `M` shots: `2 / M`);
- Printed SM Eq. (S40) RHS `((d+1)/(d+2)) (Tr(O²) + 2 Tr(ρ O²))` equals `3 ≠ 2`. -/
theorem erratum_e002_eqS40_traceless_equality_refutation :
    ∃ hIC : IsInfoComplete qubitMUBPOVM,
      pauliZ.trace = 0 ∧
      (povmRecordLaw qubitMUBPOVM ket0Proj ket0Proj_isDensity).variance
        (optimalDualVec qubitMUBPOVM hIC pauliZ) = 2 ∧
      (((2 : ℝ) + 1) / ((2 : ℝ) + 2)) *
        (‖pauliZ‖ ^ 2 + 2 * ((pauliZ.mat * pauliZ.mat * ket0Proj).trace).re) = 3 ∧
      (povmRecordLaw qubitMUBPOVM ket0Proj ket0Proj_isDensity).variance
        (optimalDualVec qubitMUBPOVM hIC pauliZ) ≠
      (((2 : ℝ) + 1) / ((2 : ℝ) + 2)) *
        (‖pauliZ‖ ^ 2 + 2 * ((pauliZ.mat * pauliZ.mat * ket0Proj).trace).re) := by
  have h3 := qubitMUB_isWeighted3Design_and_tight.1
  have h2 := weighted3Design_isWeighted2Design qubitMUBRankOneDecomp h3
  rcases (weighted2Design_frameOp_and_inv (by omega) qubitMUBRankOneDecomp h2).2 with ⟨hIC, _⟩
  refine ⟨hIC, ?_, ?_, ?_, ?_⟩
  · rw [HermitianMat.trace_eq_re_trace]
    change pauliZ.mat.trace.re = 0
    simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · have hvar := ((repaired_eq6_exact_variance_and_eqS40_3design (by omega) hIC ket0Proj_isDensity
      pauliZ).2 qubitMUBRankOneDecomp h3).1
    have htr : pauliZ.trace = 0 := by
      rw [HermitianMat.trace_eq_re_trace]; change pauliZ.mat.trace.re = 0
      simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hnorm : ‖pauliZ‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
      simp [pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hZ2rho : ((pauliZ.mat * pauliZ.mat * ket0Proj).trace).re = 1 := by
      simp [pauliZ, ket0Proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    have hZrho : ⟪pauliZ, densityHerm ket0Proj ket0Proj_isDensity⟫_ℝ = 1 := by
      rw [HermitianMat.inner_eq_re_trace]
      simp [pauliZ, ket0Proj, densityHerm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hvar, htr, hnorm, hZ2rho, hZrho]; norm_num
  · have hnorm : ‖pauliZ‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
      simp [pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hZ2rho : ((pauliZ.mat * pauliZ.mat * ket0Proj).trace).re = 1 := by
      simp [pauliZ, ket0Proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hnorm, hZ2rho]; norm_num
  · have hvar := ((repaired_eq6_exact_variance_and_eqS40_3design (by omega) hIC ket0Proj_isDensity
      pauliZ).2 qubitMUBRankOneDecomp h3).1
    have htr : pauliZ.trace = 0 := by
      rw [HermitianMat.trace_eq_re_trace]; change pauliZ.mat.trace.re = 0
      simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hnorm : ‖pauliZ‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
      simp [pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hZ2rho : ((pauliZ.mat * pauliZ.mat * ket0Proj).trace).re = 1 := by
      simp [pauliZ, ket0Proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    have hZrho : ⟪pauliZ, densityHerm ket0Proj ket0Proj_isDensity⟫_ℝ = 1 := by
      rw [HermitianMat.inner_eq_re_trace]
      simp [pauliZ, ket0Proj, densityHerm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hvar, htr, hnorm, hZ2rho, hZrho]; norm_num

/-- **Confirmed Erratum `e002` (Part 3 — Missing factor `d_S` in SM Eqs. (S43)–(S45) & Eq. (S53))**:
For `qubitMUBPOVM` (`d_S = 2`), traceless `O = Z`, and `ρ = |+⟩⟨+|` (where `⟨Z⟩ = 0` so centering
vanishes identically!):
- True single-shot variance equals `3`;
- Printed SM Eqs. (S43)–(S45) and Eq. (S53) (`ℓ = 1`) expression
  `Re Tr[(ρ ⊗ M⁻¹[O] ⊗ M⁻¹[O]) E^{(3)}]` (omitting the factor `d_S = 2`) equals `3 / 2 ≠ 3`. -/
theorem erratum_e002_eqS43_S53_missing_dim_factor_refutation :
    ∃ hIC : IsInfoComplete qubitMUBPOVM,
      ⟪pauliZ, densityHerm ketPlusProj ketPlusProj_isDensity⟫_ℝ = 0 ∧
      (povmRecordLaw qubitMUBPOVM ketPlusProj ketPlusProj_isDensity).variance
        (optimalDualVec qubitMUBPOVM hIC pauliZ) = 3 ∧
      (((kron3 ketPlusProj (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat
          (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat) *
        thirdTomographicMoment qubitMUBPOVM).trace).re = 3 / 2 ∧
      (povmRecordLaw qubitMUBPOVM ketPlusProj ketPlusProj_isDensity).variance
        (optimalDualVec qubitMUBPOVM hIC pauliZ) ≠
      (((kron3 ketPlusProj (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat
          (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat) *
        thirdTomographicMoment qubitMUBPOVM).trace).re := by
  have h3 := qubitMUB_isWeighted3Design_and_tight.1
  have h2 := weighted3Design_isWeighted2Design qubitMUBRankOneDecomp h3
  rcases (weighted2Design_frameOp_and_inv (by omega) qubitMUBRankOneDecomp h2).2 with ⟨hIC, _⟩
  have hZplus : ⟪pauliZ, densityHerm ketPlusProj ketPlusProj_isDensity⟫_ℝ = 0 := by
    rw [HermitianMat.inner_eq_re_trace]
    simp [pauliZ, ketPlusProj, densityHerm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hvar3 : (povmRecordLaw qubitMUBPOVM ketPlusProj ketPlusProj_isDensity).variance
      (optimalDualVec qubitMUBPOVM hIC pauliZ) = 3 := by
    have hvar := ((repaired_eq6_exact_variance_and_eqS40_3design (by omega) hIC ketPlusProj_isDensity
      pauliZ).2 qubitMUBRankOneDecomp h3).1
    have htr : pauliZ.trace = 0 := by
      rw [HermitianMat.trace_eq_re_trace]; change pauliZ.mat.trace.re = 0
      simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hnorm : ‖pauliZ‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
      simp [pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hZ2plus : ((pauliZ.mat * pauliZ.mat * ketPlusProj).trace).re = 1 := by
      simp [pauliZ, ketPlusProj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hvar, htr, hnorm, hZ2plus, hZplus]; norm_num
  have hraw_eq := rawSecondMoment_eq_dim_mul_thirdMoment (by omega) qubitMUBPOVM hIC
    (densityHerm ketPlusProj ketPlusProj_isDensity) pauliZ
  have hvar_raw := (repaired_eq6_exact_variance_and_eqS40_3design (by omega) hIC
    ketPlusProj_isDensity pauliZ).1
  unfold exactEstimatorVariance at hvar_raw
  have hE3 : (((kron3 ketPlusProj (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat
      (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat) *
      thirdTomographicMoment qubitMUBPOVM).trace).re = 3 / 2 := by
    have h1 : (2 : ℝ) * (((kron3 ketPlusProj (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat
        (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat) *
        thirdTomographicMoment qubitMUBPOVM).trace).re = 3 := by
      change ((2 : ℕ) : ℝ) * (((kron3 (densityHerm ketPlusProj ketPlusProj_isDensity).mat
        (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat
        (weightedFrameInv qubitMUBPOVM hIC pauliZ).mat) *
        thirdTomographicMoment qubitMUBPOVM).trace).re = 3
      rw [← hraw_eq]
      rw [hZplus] at hvar_raw
      linarith [hvar3, hvar_raw]
    linarith
  exact ⟨hIC, hZplus, hvar3, hE3, by rw [hvar3, hE3]; norm_num⟩

/-- Concrete realizable 1-ancilla-qubit unitary `U_ZX ∈ U(Fin 2 × Fin 2)` realizing the 4-outcome
ZX POVM `{1/2 |0⟩⟨0|, 1/2 |1⟩⟨1|, 1/2 |+⟩⟨+|, 1/2 |-⟩⟨-|}` from ancilla seed `|0⟩_A`. -/
def zxAncillaUnitaryMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  Matrix.of fun r c =>
    match r, c with
    | (0, 0), (0, 0) => 1 / s2
    | (0, 0), (0, 1) => 1 / s2
    | (1, 0), (1, 0) => 1 / s2
    | (1, 0), (1, 1) => 1 / s2
    | (0, 1), (0, 0) => 1 / 2
    | (0, 1), (1, 0) => 1 / 2
    | (0, 1), (0, 1) => -(1 / 2)
    | (0, 1), (1, 1) => -(1 / 2)
    | (1, 1), (0, 0) => 1 / 2
    | (1, 1), (1, 0) => -(1 / 2)
    | (1, 1), (0, 1) => -(1 / 2)
    | (1, 1), (1, 1) => 1 / 2
    | _, _ => 0

private lemma csqrt2_inv_mul_inv :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hs2, one_div]

private lemma csqrt2_inv_mul_mid (c : ℂ) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * c * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = c / 2 := by
  rw [mul_right_comm, csqrt2_inv_mul_inv]; ring

def zxAncillaUnitary : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  ⟨zxAncillaUnitaryMat, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      simp [zxAncillaUnitaryMat, csqrt2_inv_mul_inv] <;> norm_num⟩

/-- Explicit Bell-basis unitary `W_Bell ∈ U(Fin 2 × Fin 2)` diagonalizing `E^{(2)}_{ZX} - E^{(2)}_Haar`. -/
def bellDiagUnitary : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  ⟨Matrix.of fun r c =>
    match r, c with
    | (0, 0), (0, 0) => 1 / s2
    | (1, 1), (0, 0) => 1 / s2
    | (0, 0), (1, 1) => 1 / s2
    | (1, 1), (1, 1) => -(1 / s2)
    | (0, 1), (0, 1) => 1 / s2
    | (1, 0), (0, 1) => 1 / s2
    | (0, 1), (1, 0) => 1 / s2
    | (1, 0), (1, 0) => -(1 / s2)
    | _, _ => 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      simp [s2, csqrt2_inv_mul_inv] <;> norm_num⟩

private theorem zxAncilla_compressedReadout :
    compressedReadout zxAncillaUnitary (0 : Fin 2) (0, 0) = !![(1 / 2 : ℂ), 0; 0, 0] ∧
    compressedReadout zxAncillaUnitary (0 : Fin 2) (1, 0) = !![(0 : ℂ), 0; 0, 1 / 2] ∧
    compressedReadout zxAncillaUnitary (0 : Fin 2) (0, 1) = !![(1 / 4 : ℂ), 1 / 4; 1 / 4, 1 / 4] ∧
    compressedReadout zxAncillaUnitary (0 : Fin 2) (1, 1) = !![(1 / 4 : ℂ), -(1 / 4); -(1 / 4), 1 / 4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [compressed_readout_outer, Matrix.vecMulVec_apply, outcomeVector]
    have hr : ∀ s : Fin 2, readoutEmbedding zxAncillaUnitary (0 : Fin 2) (0, 0) s =
        if s = 0 then 1 / ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
      intro s
      let Umat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := zxAncillaUnitary
      change (Umat * ancillaEmbedding (S := Fin 2) (0 : Fin 2)) (0, 0) s = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      fin_cases s <;>
        simp [Umat, zxAncillaUnitary, zxAncillaUnitaryMat, ancillaEmbedding, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hr, csqrt2_inv_mul_inv]
  · ext i j
    rw [compressed_readout_outer, Matrix.vecMulVec_apply, outcomeVector]
    have hr : ∀ s : Fin 2, readoutEmbedding zxAncillaUnitary (0 : Fin 2) (1, 0) s =
        if s = 1 then 1 / ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
      intro s
      let Umat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := zxAncillaUnitary
      change (Umat * ancillaEmbedding (S := Fin 2) (0 : Fin 2)) (1, 0) s = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      fin_cases s <;>
        simp [Umat, zxAncillaUnitary, zxAncillaUnitaryMat, ancillaEmbedding, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hr, csqrt2_inv_mul_inv]
  · ext i j
    rw [compressed_readout_outer, Matrix.vecMulVec_apply, outcomeVector]
    have hr : ∀ s : Fin 2, readoutEmbedding zxAncillaUnitary (0 : Fin 2) (0, 1) s = 1 / 2 := by
      intro s
      let Umat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := zxAncillaUnitary
      change (Umat * ancillaEmbedding (S := Fin 2) (0 : Fin 2)) (0, 1) s = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      fin_cases s <;>
        simp [Umat, zxAncillaUnitary, zxAncillaUnitaryMat, ancillaEmbedding, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hr] <;> norm_num
  · ext i j
    rw [compressed_readout_outer, Matrix.vecMulVec_apply, outcomeVector]
    have hr : ∀ s : Fin 2, readoutEmbedding zxAncillaUnitary (0 : Fin 2) (1, 1) s =
        if s = 0 then (1 / 2 : ℂ) else -(1 / 2) := by
      intro s
      let Umat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := zxAncillaUnitary
      change (Umat * ancillaEmbedding (S := Fin 2) (0 : Fin 2)) (1, 1) s = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      fin_cases s <;>
        simp [Umat, zxAncillaUnitary, zxAncillaUnitaryMat, ancillaEmbedding, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hr] <;> norm_num

private def zxAncillaPOVM : FinitePOVM (Fin 2 × Fin 2) 2 :=
  ancillaFinitePOVM (by omega : 1 ≤ 2) zxAncillaUnitary (0 : Fin 2)

private theorem zxAncilla_effect_trace_and_norm :
    (∀ m : Fin 2 × Fin 2, (effectVector zxAncillaPOVM m).trace = 1 / 2) ∧
    (∀ m : Fin 2 × Fin 2,
      (normEffect zxAncillaPOVM m).mat = (2 : ℂ) • compressedReadout zxAncillaUnitary (0 : Fin 2) m) := by
  rcases zxAncilla_compressedReadout with ⟨hF00, hF10, hF01, hF11⟩
  have htrE : ∀ m : Fin 2 × Fin 2, (effectVector zxAncillaPOVM m).trace = 1 / 2 := by
    intro ⟨a, b⟩
    rw [HermitianMat.trace_eq_re_trace]
    have hval : compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(1 / 2 : ℂ), 0; 0, 0] ∨
        compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(1 / 4 : ℂ), 1 / 4; 1 / 4, 1 / 4] ∨
        compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(0 : ℂ), 0; 0, 1 / 2] ∨
        compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(1 / 4 : ℂ), -(1 / 4); -(1 / 4), 1 / 4] := by
      fin_cases a <;> fin_cases b
      · exact Or.inl hF00
      · exact Or.inr (Or.inl hF01)
      · exact Or.inr (Or.inr (Or.inl hF10))
      · exact Or.inr (Or.inr (Or.inr hF11))
    change (compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b)).trace.re = 1 / 2
    rcases hval with h | h | h | h <;>
      (rw [h]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; try norm_num)
  refine ⟨htrE, fun m => ?_⟩
  simp only [normEffect, htrE m, HermitianMat.mat_smul]
  change (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) • compressedReadout zxAncillaUnitary (0 : Fin 2) m = _
  norm_num

private theorem zxAncilla_diff_entries :
    ∀ r c : Fin 2 × Fin 2,
      (secondTomographicMomentDiff zxAncillaPOVM).mat r c =
        match r, c with
        | (0, 0), (0, 0) => (1 / 24 : ℂ)
        | (0, 0), (1, 1) => (1 / 8 : ℂ)
        | (1, 1), (0, 0) => (1 / 8 : ℂ)
        | (1, 1), (1, 1) => (1 / 24 : ℂ)
        | (0, 1), (0, 1) => -(1 / 24 : ℂ)
        | (0, 1), (1, 0) => -(1 / 24 : ℂ)
        | (1, 0), (0, 1) => -(1 / 24 : ℂ)
        | (1, 0), (1, 0) => -(1 / 24 : ℂ)
        | _, _ => 0 := by
  rcases zxAncilla_compressedReadout with ⟨hF00, hF10, hF01, hF11⟩
  rcases zxAncilla_effect_trace_and_norm with ⟨htrE, hne⟩
  intro ⟨r1, r2⟩ ⟨c1, c2⟩
  change (secondTomographicMoment zxAncillaPOVM - haarSecondMoment 2) (r1, r2) (c1, c2) = _
  simp only [secondTomographicMoment, haarSecondMoment, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, htrE, hne]
  rw [hF00, hF01, hF10, hF11]
  fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;> simp <;> norm_num

private theorem zxAncilla_traceDist2 :
    traceDist2 zxAncillaPOVM = 1 / 6 := by
  let dvec : Fin 2 × Fin 2 → ℝ := fun k =>
    match k with
    | (0, 0) => 1 / 6
    | (1, 1) => -(1 / 12)
    | (0, 1) => -(1 / 12)
    | (1, 0) => 0
  have hdiag : (bellDiagUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ *
      (secondTomographicMomentDiff zxAncillaPOVM).mat *
      (bellDiagUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      Matrix.diagonal (fun i => (dvec i : ℂ)) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, zxAncilla_diff_entries]
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      simp [bellDiagUnitary, dvec, add_mul, csqrt2_inv_mul_mid] <;> norm_num
  have htn := traceNormHerm_eq_of_unitary_diag (secondTomographicMomentDiff zxAncillaPOVM)
    bellDiagUnitary dvec hdiag
  unfold traceDist2
  rw [htn, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [dvec]
  norm_num

private theorem pauliY_abs_eigenvalues_le_one : ∀ k : Fin 2, |pauliY.H.eigenvalues k| ≤ 1 := by
  intro k
  have hY2 : pauliY.mat * pauliY.mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  let v := pauliY.H.eigenvectorBasis k
  have hv := pauliY.H.mulVec_eigenvectorBasis k
  have hsq : pauliY.mat *ᵥ (pauliY.mat *ᵥ v) = (pauliY.H.eigenvalues k ^ 2) • (v : Fin 2 → ℂ) := by
    rw [hv, Matrix.mulVec_smul, hv, smul_smul, ← sq]
  have h1 : pauliY.mat *ᵥ (pauliY.mat *ᵥ v) = (v : Fin 2 → ℂ) := by
    rw [Matrix.mulVec_mulVec, hY2, Matrix.one_mulVec]
  have hvnz : (v : Fin 2 → ℂ) ≠ 0 := by
    intro h0
    have hn : ‖pauliY.H.eigenvectorBasis k‖ = 1 := pauliY.H.eigenvectorBasis.orthonormal.1 k
    have h0' : pauliY.H.eigenvectorBasis k = 0 := by
      ext i; exact congr_fun h0 i
    rw [h0', norm_zero] at hn; norm_num at hn
  have hlam2R : (pauliY.H.eigenvalues k) ^ 2 = 1 := by
    have hsub : ((pauliY.H.eigenvalues k) ^ 2 - 1) • (v : Fin 2 → ℂ) = 0 := by
      rw [sub_smul, one_smul, ← hsq, h1, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hvnz
  have habs : |pauliY.H.eigenvalues k| = 1 := by
    nlinarith [sq_abs (pauliY.H.eigenvalues k), abs_nonneg (pauliY.H.eigenvalues k)]
  linarith

private theorem zxAncilla_bias_pauliY :
    |(povmRecordLaw zxAncillaPOVM ketPlusIProj ketPlusIProj_isDensity).expect
      (universal2DesignDualVec zxAncillaPOVM pauliY) -
      ⟪pauliY, densityHerm ketPlusIProj ketPlusIProj_isDensity⟫_ℝ| = 1 := by
  rcases zxAncilla_compressedReadout with ⟨hF00, hF10, hF01, hF11⟩
  have hne := zxAncilla_effect_trace_and_norm.2
  have htrue : ⟪pauliY, densityHerm ketPlusIProj ketPlusIProj_isDensity⟫_ℝ = 1 := by
    rw [HermitianMat.inner_eq_re_trace]
    simp [pauliY, ketPlusIProj, densityHerm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hexp0 : (povmRecordLaw zxAncillaPOVM ketPlusIProj ketPlusIProj_isDensity).expect
      (universal2DesignDualVec zxAncillaPOVM pauliY) = 0 := by
    unfold FinDist.expect
    refine Finset.sum_eq_zero fun m _ => ?_
    have hw0 : universal2DesignDualVec zxAncillaPOVM pauliY m = 0 := by
      unfold universal2DesignDualVec
      rw [twoDesignFrameInv_apply, HermitianMat.inner_eq_re_trace]
      have hYtr : pauliY.trace = 0 := by
        rw [HermitianMat.trace_eq_re_trace]; change pauliY.mat.trace.re = 0
        simp [pauliY, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rw [hYtr, zero_smul, sub_zero, HermitianMat.mat_smul, hne m]
      rcases m with ⟨a, b⟩
      have hval : compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(1 / 2 : ℂ), 0; 0, 0] ∨
          compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(1 / 4 : ℂ), 1 / 4; 1 / 4, 1 / 4] ∨
          compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(0 : ℂ), 0; 0, 1 / 2] ∨
          compressedReadout zxAncillaUnitary (0 : Fin 2) (a, b) = !![(1 / 4 : ℂ), -(1 / 4); -(1 / 4), 1 / 4] := by
        fin_cases a <;> fin_cases b
        · exact Or.inl hF00
        · exact Or.inr (Or.inl hF01)
        · exact Or.inr (Or.inr (Or.inl hF10))
        · exact Or.inr (Or.inr (Or.inr hF11))
      rcases hval with h | h | h | h <;>
        (rw [h]; simp [pauliY, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul])
    rw [hw0, mul_zero]
  rw [hexp0, htrue]; norm_num

/-- **Confirmed Erratum `e003` (Main Text p. 4 systematic bias bound missing factor `d_S`)**:
For the realizable 1-ancilla-qubit unitary `zxAncillaUnitary ∈ U(4)` (`d_S = 2, d_A = 2`, `seed = 0`),
with `E_ZX = ancillaFinitePOVM (by omega) zxAncillaUnitary 0`, `ρ = |+i⟩⟨+i|`, and `O = Y`
(`‖Y‖_∞ = 1`):
1. Exact trace distance `Δ^{(2)} = (1 / 2) ‖E^{(2)} - E^{(2)}_Haar‖_1 = 1 / 6`;
2. Actual bias `|𝔼_m[w_Haar(m)] - Tr(Y ρ)| = |0 - 1| = 1`;
3. Printed Main Text p. 4 upper bound `(d_S + 1) Δ^{(2)} ‖Y‖_∞ = 3 · (1/6) · 1 = 1 / 2 < 1` fails
   by factor `2 = d_S`, while our repaired bound `2 d_S (d_S + 1) Δ^{(2)} ‖Y‖_∞ = 2 ≥ 1` holds! -/
theorem erratum_e003_bias_bound_p4_refutation :
    let E := ancillaFinitePOVM (by omega : 1 ≤ 2) zxAncillaUnitary (0 : Fin 2)
    (∀ k : Fin 2, |pauliY.H.eigenvalues k| ≤ 1) ∧
    traceDist2 E = 1 / 6 ∧
    |(povmRecordLaw E ketPlusIProj ketPlusIProj_isDensity).expect (universal2DesignDualVec E pauliY) -
      ⟪pauliY, densityHerm ketPlusIProj ketPlusIProj_isDensity⟫_ℝ| = 1 ∧
    (((2 : ℝ) + 1) * traceDist2 E * 1 <
      |(povmRecordLaw E ketPlusIProj ketPlusIProj_isDensity).expect (universal2DesignDualVec E pauliY) -
        ⟪pauliY, densityHerm ketPlusIProj ketPlusIProj_isDensity⟫_ℝ|) := by
  dsimp only
  have hD : traceDist2 (ancillaFinitePOVM (by omega : 1 ≤ 2) zxAncillaUnitary (0 : Fin 2)) = 1 / 6 :=
    zxAncilla_traceDist2
  have hB : |(povmRecordLaw (ancillaFinitePOVM (by omega : 1 ≤ 2) zxAncillaUnitary (0 : Fin 2))
      ketPlusIProj ketPlusIProj_isDensity).expect
      (universal2DesignDualVec (ancillaFinitePOVM (by omega : 1 ≤ 2) zxAncillaUnitary (0 : Fin 2)) pauliY) -
      ⟪pauliY, densityHerm ketPlusIProj ketPlusIProj_isDensity⟫_ℝ| = 1 :=
    zxAncilla_bias_pauliY
  refine ⟨pauliY_abs_eigenvalues_le_one, hD, hB, ?_⟩
  rw [hD, hB]
  norm_num

end QatlibClassicalShadows.Papers.AnalogShadows23.VarianceBlocksAndUStats
