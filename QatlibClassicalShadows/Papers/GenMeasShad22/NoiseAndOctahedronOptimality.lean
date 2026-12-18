/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.GenMeasShad22.GeneralPOVMAndSymmetry
public import QatlibClassicalShadows.Papers.GenMeasShad22.OctahedronNoise
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Noise Analysis, Minimax Optimality of the Octahedron, and Errata `e001`/`e003`

Formalizes `c006`, `c007`, `c009`, the overcomplete `e001` witness, and machine-checked Erratum
`e003` of [GenMeasShad22] (`2205.08990v2`, Nguyen, Bönsel, Steinberg, and Gühne,
*Optimising shadow tomography with generalised measurements*, Phys. Rev. Lett. 129, 220502 (2022)):

1. **General uniform-output depolarization (`c006`, p. 3 Fig. 2 & Appendix F pp. 9–10)**:
   - `depolarizedPOVM`: `E_k^(p) = (1 - p) E_k + (p / N) I_d` for arbitrary finite-dimensional
     POVMs (`p ∈ [0, 1]`).
   - Exact trace / traceless sector decomposition for any uniform-trace POVM:
     `C_{E(p)}(I_d) = (d/N) I_d` (trace sector fixed) and `C_{E(p)}(X) = (1 - p)^2 C_E(X)` for
     traceless `X`, with invertibility iff `p < 1`, singularity at `p = 1`, and exact shadow
     scaling `ρ̂_k^(p) = (1/(1 - p)) (ρ̂_k - I_d/d) + I_d/d`.
   - Exact bridge to preserved `OctahedronNoise.depolarizedEffect`.
   - Exact Fig. 2 main-panel comparison for all `p ∈ [0, 1)` (`s = 1 - p`):
     - Octahedron: `‖P_n‖_{oct, dep(p)}² = (3/4)(1 + s⁻²)` for ALL pure states `‖n‖ = 1`.
     - Tetrahedron: `‖P_{u_m}‖_{tet, dep(p)}² = (3/4)(1 + s⁻²) + 1/(2 s) > ‖P_n‖_{oct, dep(p)}²`.
2. **Outcome-dependent readout bit-flip noise & overcomplete `e001` (`c007`, `e001`, Fig. 2 inset & Eq. (F1))**:
   - Single-ancilla readout matrix `A(q_+, q_-)` (Eq. (F1)) and `n`-ancilla tensor product.
   - `readoutOctaPOVM qp qm`: exact frame operator mixing trace and traceless sectors whenever
     `q_+ ≠ q_-`, coinciding with uniform depolarization (`p = 2 q̄`) iff `q_+ = q_-`.
   - Exact closed-form inverse shadows `ρ̂_{a,±} = (1/2)(I ± (3/s) σ_a + (δ/s)(σ_x + σ_y + σ_z))`,
     yielding the overcomplete (`N = 6 > 4`) unit-trace witness **`erratum_e001_overcomplete_readout_unit_trace`**
     (unequal effect traces `(1 ∓ δ)/3`, yet all 6 shadows have trace 1).
   - Exact Fig. 2 inset comparison: on `P_{sgn(δ)(1,1,1)/√3}`,
     `‖P_n‖_{readout}² = (3/4)(1 + s⁻²) + √3 |δ|/(2 s) - 3 δ²/(4 s²)`, strictly exceeding uniform
     depolarization `(3/4)(1 + s⁻²)` whenever `0 < √3 |δ| < 2 s`.
3. **Minimax optimality of the octahedron & Erratum `e003` (`c009`, `e003`, Appendix H & Footnote [16])**:
   - Exact 6-vertex Pauli 3-design identity (Eqs. (H8)–(H10)) and Appendix H equal-trace Bloch
     covariance lower bound `Tr(H) ≤ 1`, `(9 + ∑ λ_i⁻¹) / 12 ≥ 3/2` (Eqs. (H2)–(H13)).
   - **Unrestricted universal strengthening (`minimax_pure_shadowNorm_ge_three_halves_unrestricted`)**:
     proves `max_{m : Fin 6} ‖P_m‖² ≥ 3/2` for **EVERY** qubit POVM (no equal-trace assumption)
     and **EVERY** unbiased dual frame (no least-squares assumption) via an exact sum-of-squares
     identity, with exact octahedron attainment `3/2`.
   - **Erratum `e003` (Appendix H Footnote [16], p. 10 & p. 12 Ref. [16])**: refutes the claim that
     splitting an effect `E_k` into `N_k` identical copies `E_k / N_k` leaves the least-squares
     shadow and shadow norm invariant, via two concrete machine-checked witnesses:
     - `erratum_e003_split_octahedron_changes_norm`: splitting `E_0` of the octahedron into 2 halves
       changes `‖P_{+x}‖²` from `3/2` to `9/8` and raises `‖P_{-x}‖²` from `3/2` to `57/32 > 3/2`.
     - `erratum_e003_split_biased_octahedron_not_equivalent`: splitting `biasedOctaPOVM` into 20
       equal-trace (`1/10`) copies strictly alters both `‖P_{+z}‖²` (`3395/2312` vs `11/8`) and
       `‖P_{+x}‖²` (`5305/3468` vs `19/12`) as well as shadow traces.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.FiniteStats.BornEstimator (largestEigenvalue exp_le_largest)
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.GenMeasShad22.OctahedronGram
open Qatlib.Papers.GenMeasShad22.OctahedronNoise
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenMeasShad22.GeneralPOVMAndSymmetry

namespace QatlibClassicalShadows.Papers.GenMeasShad22.NoiseAndOctahedronOptimality

/-! ## Section 1: General Uniform-Output Depolarization (`c006`, Fig. 2 & Appendix F) -/

private theorem idHerm_trace_local (d : ℕ) : (idHerm d).trace = (d : ℝ) := by
  have h := congr_arg Complex.re (HermitianMat.trace_eq_trace (R := ℝ) (idHerm d))
  change (idHerm d).trace = (1 : Operator d).trace.re at h
  rw [h]; simp

private theorem effect_posSemidef_local {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (k : J) : (E.effect k).PosSemidef := by
  rw [E.effect_eq_factor k]
  have hsmul : ((E.weight k : ℝ) : ℂ) • ((E.factor k)ᴴ * E.factor k) =
      E.weight k • ((E.factor k)ᴴ * E.factor k) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (E.weight_nonneg k)

/-- Positive-semidefinite spectral square-root factor `F` satisfying `Fᴴ * F = M`. -/
def psdSqrtFactor {d : ℕ} {M : Operator d} (hM : M.PosSemidef) : Operator d :=
  (hM.isHermitian.eigenvectorUnitary : Operator d) *
    Matrix.diagonal (fun k => ((Real.sqrt (hM.isHermitian.eigenvalues k) : ℝ) : ℂ)) *
    (hM.isHermitian.eigenvectorUnitary : Operator d)ᴴ

theorem psdSqrtFactor_conjTranspose_mul_self {d : ℕ} {M : Operator d} (hM : M.PosSemidef) :
    (psdSqrtFactor hM)ᴴ * psdSqrtFactor hM = M := by
  let U : Operator d := (hM.isHermitian.eigenvectorUnitary : Operator d)
  let Dsqrt : Operator d :=
    Matrix.diagonal (fun k => ((Real.sqrt (hM.isHermitian.eigenvalues k) : ℝ) : ℂ))
  have hU_mul : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hDsqrt_herm : Dsqrtᴴ = Dsqrt := by
    ext i j
    simp only [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hDsq : Dsqrt * Dsqrt = Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) := by
    ext i j
    simp only [Dsqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, ← Complex.ofReal_mul]
      congr 1
      exact Real.mul_self_sqrt (hM.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hM i)
    · simp [h]
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  calc (psdSqrtFactor hM)ᴴ * psdSqrtFactor hM
      = (U * Dsqrtᴴ * Uᴴ) * (U * Dsqrt * Uᴴ) := by
          simp only [psdSqrtFactor, U, Dsqrt, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = U * Dsqrt * (Uᴴ * U) * Dsqrt * Uᴴ := by
          rw [hDsqrt_herm]; simp only [Matrix.mul_assoc]
    _ = U * (Dsqrt * Dsqrt) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = M := by rw [hDsq, ← hspec]

theorem depolarized_effect_posSemidef {J : Type} [Fintype J] {d : ℕ}
    (_hJ : 0 < Fintype.card J) (E : FinitePOVM J d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : J) :
    ((((1 - p : ℝ) : ℂ) • E.effect k) +
      (((p / (Fintype.card J : ℝ) : ℝ) : ℂ) • (1 : Operator d))).PosSemidef := by
  have h1 : (((1 - p : ℝ) : ℂ) • E.effect k).PosSemidef := by
    have hsm : (((1 - p : ℝ) : ℂ) • E.effect k) = (1 - p) • E.effect k := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact (effect_posSemidef_local E k).smul (sub_nonneg.mpr hp1)
  have h2 : ((((p / (Fintype.card J : ℝ) : ℝ) : ℂ) • (1 : Operator d))).PosSemidef := by
    have hsm : (((p / (Fintype.card J : ℝ) : ℝ) : ℂ) • (1 : Operator d)) =
        (p / (Fintype.card J : ℝ)) • (1 : Operator d) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact Matrix.PosSemidef.one.smul (div_nonneg hp0 (Nat.cast_nonneg _))
  exact h1.add h2

/-- Uniform-output depolarized POVM `E_k^(p) = (1 - p) E_k + (p / N) I_d` (p. 3 & Appendix F)
for any finite-dimensional POVM `E` and depolarization parameter `p ∈ [0, 1]`. -/
def depolarizedPOVM {J : Type} [Fintype J] {d : ℕ} (hJ : 0 < Fintype.card J)
    (E : FinitePOVM J d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinitePOVM J d where
  effect k := (((1 - p : ℝ) : ℂ) • E.effect k) +
    (((p / (Fintype.card J : ℝ) : ℝ) : ℂ) • (1 : Operator d))
  effect_sum := by
    have hN0 : ((Fintype.card J : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hJ.ne')
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, E.effect_sum, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; field_simp [hN0]; ring
  weight _ := 1
  weight_nonneg _ := zero_le_one
  factor k := psdSqrtFactor (depolarized_effect_posSemidef hJ E p hp0 hp1 k)
  effect_eq_factor k := by
    rw [Complex.ofReal_one, one_smul, psdSqrtFactor_conjTranspose_mul_self]

theorem depolarizedPOVM_effectVector {J : Type} [Fintype J] {d : ℕ} (hJ : 0 < Fintype.card J)
    (E : FinitePOVM J d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : J) :
    effectVector (depolarizedPOVM hJ E p hp0 hp1) k =
      (1 - p) • effectVector E k + (p / (Fintype.card J : ℝ)) • idHerm d := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul]
  ext i j
  simp only [effectVector, depolarizedPOVM, idHerm, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]
  rfl

/-- **General uniform-output depolarization sector decomposition & inversion (`c006`, Appendix F)**:
For ANY uniform-trace POVM `E` (`Tr(E_k) = d / N`) in ANY dimension `d ≥ 1` and any `p ∈ [0, 1]`:
1. `C_{E(p)}(I_d) = (d / N) • I_d` (the trace eigenvalue is invariant under `p`);
2. For every traceless Hermitian operator `X` (`Tr X = 0`), `C_{E(p)}(X) = (1 - p)² • C_E(X)`;
3. If `E` is IC and `p < 1`, then `E^(p)` is IC with exact shadows
   `ρ̂_k^(p) = (1 / (1 - p)) • (ρ̂_k - (1 / d) • I_d) + (1 / d) • I_d`;
4. At complete noise `p = 1` (for `d ≥ 2`), `E^(1)` is NOT informationally complete. -/
theorem depolarizedPOVM_sector_and_inversion {J : Type} [Fintype J] {d : ℕ}
    (hJ : 0 < Fintype.card J) (E : FinitePOVM J d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hunif : ∀ k : J, (effectVector E k).trace = (d : ℝ) / (Fintype.card J : ℝ)) :
    lsFrameOp (depolarizedPOVM hJ E p hp0 hp1) (idHerm d) =
      ((d : ℝ) / (Fintype.card J : ℝ)) • idHerm d ∧
    (∀ X : HermitianMat (Fin d) ℂ, X.trace = 0 →
      lsFrameOp (depolarizedPOVM hJ E p hp0 hp1) X = (1 - p) ^ 2 • lsFrameOp E X) ∧
    (1 ≤ d → ∀ (hic : IsICPOVM E), p < 1 →
      IsICPOVM (depolarizedPOVM hJ E p hp0 hp1) ∧
      ∀ (hicp : IsICPOVM (depolarizedPOVM hJ E p hp0 hp1)) (k : J),
        lsShadow (depolarizedPOVM hJ E p hp0 hp1) hicp k =
          (1 / (1 - p)) • (lsShadow E hic k - (1 / (d : ℝ)) • idHerm d) +
            (1 / (d : ℝ)) • idHerm d) ∧
    (2 ≤ d → p = 1 → ¬ IsICPOVM (depolarizedPOVM hJ E p hp0 hp1)) := by
  have hN_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr hJ
  have hN0 : (Fintype.card J : ℝ) ≠ 0 := hN_pos.ne'
  have hsumE : (∑ k : J, effectVector E k) = idHerm d :=
    HermitianMat.ext (by rw [HermitianMat.mat_finset_sum]; exact E.effect_sum)
  have hsumEp : (∑ k : J, effectVector (depolarizedPOVM hJ E p hp0 hp1) k) = idHerm d :=
    HermitianMat.ext (by rw [HermitianMat.mat_finset_sum]; exact (depolarizedPOVM hJ E p hp0 hp1).effect_sum)
  have hunif_p (k : J) : (effectVector (depolarizedPOVM hJ E p hp0 hp1) k).trace =
      (d : ℝ) / (Fintype.card J : ℝ) := by
    rw [depolarizedPOVM_effectVector, HermitianMat.trace_add, HermitianMat.trace_smul,
      HermitianMat.trace_smul, hunif k, idHerm_trace_local]
    field_simp [hN0]; ring
  -- (1) Trace sector fixed
  have htrace_sec : lsFrameOp (depolarizedPOVM hJ E p hp0 hp1) (idHerm d) =
      ((d : ℝ) / (Fintype.card J : ℝ)) • idHerm d := by
    rw [lsFrameOp_apply]
    have hpt (k : J) : ⟪effectVector (depolarizedPOVM hJ E p hp0 hp1) k, idHerm d⟫_ℝ =
        (d : ℝ) / (Fintype.card J : ℝ) := by
      rw [real_inner_comm, idHerm_inner, hunif_p k]
    simp_rw [hpt, ← Finset.smul_sum, hsumEp]
  -- (2) Traceless sector scales by (1 - p)²
  have htraceless : ∀ X : HermitianMat (Fin d) ℂ, X.trace = 0 →
      lsFrameOp (depolarizedPOVM hJ E p hp0 hp1) X = (1 - p) ^ 2 • lsFrameOp E X := by
    intro X hXtr
    rw [lsFrameOp_apply, lsFrameOp_apply]
    have hinner_p (k : J) : ⟪effectVector (depolarizedPOVM hJ E p hp0 hp1) k, X⟫_ℝ =
        (1 - p) * ⟪effectVector E k, X⟫_ℝ := by
      rw [depolarizedPOVM_effectVector, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        idHerm_inner, hXtr, mul_zero, add_zero]
    have hsum_inner : (∑ k : J, ⟪effectVector E k, X⟫_ℝ) = 0 := by
      rw [← sum_inner, hsumE, idHerm_inner, hXtr]
    have hterm (k : J) :
        ⟪effectVector (depolarizedPOVM hJ E p hp0 hp1) k, X⟫_ℝ •
          effectVector (depolarizedPOVM hJ E p hp0 hp1) k =
        (1 - p) ^ 2 • (⟪effectVector E k, X⟫_ℝ • effectVector E k) +
          ((1 - p) * (p / (Fintype.card J : ℝ)) * ⟪effectVector E k, X⟫_ℝ) • idHerm d := by
      rw [hinner_p k, depolarizedPOVM_effectVector, smul_add, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.mul_sum,
      hsum_inner, mul_zero, zero_smul, add_zero]
  -- (3) IC & closed-form shadow scaling for p < 1
  have hCE_id : lsFrameOp E (idHerm d) = ((d : ℝ) / (Fintype.card J : ℝ)) • idHerm d := by
    rw [lsFrameOp_apply]
    have hpt (k : J) : ⟪effectVector E k, idHerm d⟫_ℝ = (d : ℝ) / (Fintype.card J : ℝ) := by
      rw [real_inner_comm, idHerm_inner, hunif k]
    simp_rw [hpt, ← Finset.smul_sum, hsumE]
  refine ⟨htrace_sec, htraceless, ?_, ?_⟩
  · intro hd hic hp_lt
    have hs_pos : 0 < 1 - p := sub_pos.mpr hp_lt
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hicp : IsICPOVM (depolarizedPOVM hJ E p hp0 hp1) := by
      rw [isICPOVM_iff_lsFrameOp_injective]
      intro X Y hXY
      set Z : HermitianMat (Fin d) ℂ := X - Y
      have hZ : lsFrameOp (depolarizedPOVM hJ E p hp0 hp1) Z = 0 := by
        simp [Z, map_sub, hXY]
      set Z0 : HermitianMat (Fin d) ℂ := Z - (Z.trace / (d : ℝ)) • idHerm d
      have hZ0_tr : Z0.trace = 0 := by
        rw [HermitianMat.trace_sub, HermitianMat.trace_smul, idHerm_trace_local,
          div_mul_cancel₀ _ hd_pos.ne', sub_self]
      have hZ_decomp : Z = Z0 + (Z.trace / (d : ℝ)) • idHerm d := by simp [Z0]
      have hZ_apply : (1 - p) ^ 2 • lsFrameOp E Z0 +
          ((Z.trace / (d : ℝ)) * ((d : ℝ) / (Fintype.card J : ℝ))) • idHerm d = 0 := by
        have h1 : lsFrameOp (depolarizedPOVM hJ E p hp0 hp1) (Z0 + (Z.trace / (d : ℝ)) • idHerm d) = 0 := by
          rwa [← hZ_decomp]
        rw [map_add, map_smul, htraceless Z0 hZ0_tr, htrace_sec, smul_smul] at h1
        exact h1
      -- Take inner product with `idHerm d` to force `Z.trace = 0`
      have hCE_Z0_tr : (lsFrameOp E Z0).trace = 0 := by
        rw [← idHerm_inner, real_inner_comm, lsFrameOp_symm, hCE_id, real_inner_smul_right,
          real_inner_comm, idHerm_inner, hZ0_tr, mul_zero]
      have hZtr0 : Z.trace = 0 := by
        have htr := congr_arg HermitianMat.trace hZ_apply
        simp only [HermitianMat.trace_add, HermitianMat.trace_smul, hCE_Z0_tr, mul_zero, zero_add,
          idHerm_trace_local, HermitianMat.trace_zero] at htr
        have hcoeff : ((Z.trace / (d : ℝ)) * ((d : ℝ) / (Fintype.card J : ℝ))) * (d : ℝ) =
            Z.trace * ((d : ℝ) / (Fintype.card J : ℝ)) := by field_simp [hd_pos.ne', hN0]
        rw [hcoeff] at htr
        exact (mul_eq_zero.mp htr).resolve_right (div_pos hd_pos hN_pos).ne'
      have hZ_eq_Z0 : Z = Z0 := by simp [Z0, hZtr0]
      rw [hZtr0, zero_div, zero_mul, zero_smul, add_zero] at hZ_apply
      have hCE0 : lsFrameOp E Z0 = 0 :=
        (smul_eq_zero.mp hZ_apply).resolve_left (pow_ne_zero 2 hs_pos.ne')
      have hZ0_zero : Z0 = 0 := by
        apply (isICPOVM_iff_lsFrameOp_injective E).mp hic
        rwa [map_zero]
      have hZ_zero : Z = 0 := hZ_eq_Z0.trans hZ0_zero
      exact sub_eq_zero.mp hZ_zero
    refine ⟨hicp, fun hicp' k => ?_⟩
    apply (isICPOVM_iff_lsFrameOp_injective (depolarizedPOVM hJ E p hp0 hp1)).mp hicp'
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv]
    have hshad_tr : (lsShadow E hic k).trace = 1 :=
      lsShadow_unit_trace_of_uniform E hic (div_pos hd_pos hN_pos).ne' hunif k
    have hdiff_tr : (lsShadow E hic k - (1 / (d : ℝ)) • idHerm d).trace = 0 := by
      rw [HermitianMat.trace_sub, HermitianMat.trace_smul, hshad_tr, idHerm_trace_local,
        one_div, inv_mul_cancel₀ hd_pos.ne', sub_self]
    rw [map_add, map_smul, map_smul, htraceless _ hdiff_tr, htrace_sec, map_sub, map_smul,
      lsShadow, lsFrameOp_apply_lsFrameEquiv, hCE_id, smul_smul, smul_smul, smul_sub, smul_smul]
    have h1 : (1 / (1 - p)) * (1 - p) ^ 2 = 1 - p := by field_simp [hs_pos.ne']
    have h2 : (1 / (d : ℝ)) * ((d : ℝ) / (Fintype.card J : ℝ)) = 1 / (Fintype.card J : ℝ) := by
      field_simp [hd_pos.ne', hN0]
    rw [h1, h2, depolarizedPOVM_effectVector]
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    congr 1; congr 1; ring
  · intro hd2 hp1_eq hic1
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
        rw [h, Matrix.trace, Complex.re_sum]; rfl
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
    have hZ_ann : ∀ k : J, ⟪effectVector (depolarizedPOVM hJ E p hp0 hp1) k, Z⟫_ℝ = 0 := fun k => by
      rw [depolarizedPOVM_effectVector, hp1_eq, sub_self, zero_smul, zero_add,
        real_inner_smul_left, idHerm_inner, hZ_tr, mul_zero]
    exact hZ_ne (hic1 Z hZ_ann)

/-- Exact bridge from `depolarizedPOVM` on `octahedronDesign.toPOVM` to the preserved
`Qatlib.Papers.GenMeasShad22.OctahedronNoise.depolarizedEffect`. -/
theorem depolarized_octahedron_bridge (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (depolarizedPOVM (by decide : 0 < Fintype.card (Fin 6)) octahedronDesign.toPOVM p hp0 hp1).effect 0 =
      depolarizedEffect ((1 - p : ℝ) : ℂ) 0 true ∧
    (depolarizedPOVM (by decide : 0 < Fintype.card (Fin 6)) octahedronDesign.toPOVM p hp0 hp1).effect 1 =
      depolarizedEffect ((1 - p : ℝ) : ℂ) 0 false ∧
    (depolarizedPOVM (by decide : 0 < Fintype.card (Fin 6)) octahedronDesign.toPOVM p hp0 hp1).effect 2 =
      depolarizedEffect ((1 - p : ℝ) : ℂ) 1 true ∧
    (depolarizedPOVM (by decide : 0 < Fintype.card (Fin 6)) octahedronDesign.toPOVM p hp0 hp1).effect 3 =
      depolarizedEffect ((1 - p : ℝ) : ℂ) 1 false ∧
    (depolarizedPOVM (by decide : 0 < Fintype.card (Fin 6)) octahedronDesign.toPOVM p hp0 hp1).effect 4 =
      depolarizedEffect ((1 - p : ℝ) : ℂ) 2 true ∧
    (depolarizedPOVM (by decide : 0 < Fintype.card (Fin 6)) octahedronDesign.toPOVM p hp0 hp1).effect 5 =
      depolarizedEffect ((1 - p : ℝ) : ℂ) 2 false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [depolarizedPOVM, BlochSpherical2Design.toPOVM, mkQubitBlochPOVM, octahedronDesign,
        qubitBlochMat, depolarizedEffect, PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ] <;>
      ring)

/-- Closed-form moment operator `M_{D^(p)}(P_n)` for ANY depolarized spherical-2-design polytope
`D` at `p ∈ [0, 1)` (`s = 1 - p > 0`) and ANY pure-state projector `P_n` (`‖n‖² = 1`). -/
theorem depolarized_lsMomentOp_pureProj {N : ℕ}
    (D : BlochSpherical2Design N) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (n : Fin 3 → ℝ) (hn : (∑ i : Fin 3, n i ^ 2) = 1) :
    let hJ : 0 < Fintype.card (Fin N) := by simpa using D.hN
    let Ep := depolarizedPOVM hJ D.toPOVM p hp0 hp1.le
    let hunif : ∀ k : Fin N, (effectVector D.toPOVM k).trace = (2 : ℝ) / (Fintype.card (Fin N) : ℝ) := by
      intro k; rw [BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm_trace]; simp
    let hicp : IsICPOVM Ep :=
      ((depolarizedPOVM_sector_and_inversion hJ D.toPOVM p hp0 hp1.le hunif).2.2.1
        (by omega) D.lsFrameOp_and_shadow.2.1 hp1).1
    lsMomentOp Ep hicp (qubitBlochHerm 1 n) =
      qubitBlochHerm ((1 + 3 / (1 - p) ^ 2) / 2)
        (fun j => n j + (9 / (2 * (N : ℝ) * (1 - p))) *
          ∑ k : Fin N, (∑ i : Fin 3, D.dir k i * n i) ^ 2 * D.dir k j) := by
  intro hJ Ep hunif hicp
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hN.ne'
  have hs_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hs0 : 1 - p ≠ 0 := hs_pos.ne'
  have hid2 : idHerm 2 = qubitBlochHerm 2 (fun _ => 0) := by
    apply HermitianMat.ext; ext r c
    change (1 : Operator 2) r c = qubitBlochMat 2 (fun _ => 0) r c
    fin_cases r <;> fin_cases c <;> simp [qubitBlochMat]
  have heff_p (k : Fin N) :
      effectVector Ep k =
        qubitBlochHerm (2 / (N : ℝ)) (fun i => (2 * (1 - p) / (N : ℝ)) * D.dir k i) := by
    rw [depolarizedPOVM_effectVector, BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector,
      hid2, qubitBlochHerm_smul, qubitBlochHerm_smul, qubitBlochHerm_add]
    simp only [Fintype.card_fin]
    congr 1
    · field_simp [hN0]; ring
    · funext i; ring
  have hshad_p (k : Fin N) :
      lsShadow Ep hicp k = qubitBlochHerm 1 (fun i => (3 / (1 - p)) * D.dir k i) := by
    have hform := ((depolarizedPOVM_sector_and_inversion hJ D.toPOVM p hp0 hp1.le hunif).2.2.1
      (by omega) D.lsFrameOp_and_shadow.2.1 hp1).2 hicp k
    rw [hform, (D.lsFrameOp_and_shadow.2.2 _ k).2, hid2]
    have hsub : qubitBlochHerm 1 (fun i => 3 * D.dir k i) - (1 / (2 : ℝ)) • qubitBlochHerm 2 (fun _ => 0) =
        qubitBlochHerm 0 (fun i => 3 * D.dir k i) := by
      rw [sub_eq_iff_eq_add, qubitBlochHerm_smul, qubitBlochHerm_add]
      congr 1
      · norm_num
      · funext i; ring
    simp only [Nat.cast_ofNat]
    rw [hsub, qubitBlochHerm_smul, qubitBlochHerm_smul, qubitBlochHerm_add]
    congr 1
    · norm_num
    · funext i; ring
  have hscore (k : Fin N) :
      ⟪qubitBlochHerm 1 n, lsShadow Ep hicp k⟫_ℝ =
        (1 + (3 / (1 - p)) * ∑ i : Fin 3, D.dir k i * n i) / 2 := by
    rw [hshad_p k, qubitBlochHerm_inner]
    have h1 : (∑ i : Fin 3, n i * ((3 / (1 - p)) * D.dir k i)) =
        (3 / (1 - p)) * ∑ i : Fin 3, D.dir k i * n i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; ring
  have hlin0 : (∑ k : Fin N, ∑ i : Fin 3, D.dir k i * n i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, D.zero_sum i, zero_mul]
  have hquad : (∑ k : Fin N, (∑ i : Fin 3, D.dir k i * n i) ^ 2) = (N : ℝ) / 3 := by
    have hexp (k : Fin N) : (∑ i : Fin 3, D.dir k i * n i) ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3, (D.dir k i * D.dir k j) * (n i * n j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have h1 (i : Fin 3) : (∑ k : Fin N, ∑ j : Fin 3, (D.dir k i * D.dir k j) * (n i * n j)) =
        ((N : ℝ) / 3) * n i ^ 2 := by
      rw [Finset.sum_comm]
      have h2 (j : Fin 3) : (∑ k : Fin N, (D.dir k i * D.dir k j) * (n i * n j)) =
          (if i = j then (N : ℝ) / 3 else 0) * (n i * n j) := by
        rw [← Finset.sum_mul, D.iso i j]
      simp_rw [h2]; simp [sq]
    simp_rw [h1, ← Finset.mul_sum, hn, mul_one]
  rw [lsMomentOp]
  simp_rw [heff_p]
  rw [qubitBlochHerm_sum]
  congr 1
  · simp_rw [hscore]
    have hexp (k : Fin N) :
        ((1 + (3 / (1 - p)) * ∑ i : Fin 3, D.dir k i * n i) / 2) ^ 2 * (2 / (N : ℝ)) =
        (1 / (2 * (N : ℝ))) + (3 / ((N : ℝ) * (1 - p))) * (∑ i : Fin 3, D.dir k i * n i) +
        (9 / (2 * (N : ℝ) * (1 - p) ^ 2)) * (∑ i : Fin 3, D.dir k i * n i) ^ 2 := by
      field_simp [hN0, hs0]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin0, hquad]; simp [nsmul_eq_mul]; field_simp [hN0, hs0]; ring
  · funext j
    simp_rw [hscore]
    have hexp (k : Fin N) :
        ((1 + (3 / (1 - p)) * ∑ i : Fin 3, D.dir k i * n i) / 2) ^ 2 *
          ((2 * (1 - p) / (N : ℝ)) * D.dir k j) =
        ((1 - p) / (2 * (N : ℝ))) * D.dir k j +
        (3 / (N : ℝ)) * ((∑ i : Fin 3, D.dir k i * n i) * D.dir k j) +
        (9 / (2 * (N : ℝ) * (1 - p))) * ((∑ i : Fin 3, D.dir k i * n i) ^ 2 * D.dir k j) := by
      field_simp [hN0, hs0]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [D.zero_sum j, mul_zero, zero_add]
    have hmid : (∑ k : Fin N, (∑ i : Fin 3, D.dir k i * n i) * D.dir k j) = ((N : ℝ) / 3) * n j := by
      have h1 (k : Fin N) : (∑ i : Fin 3, D.dir k i * n i) * D.dir k j =
          ∑ i : Fin 3, (D.dir k i * D.dir k j) * n i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 (i : Fin 3) : (∑ k : Fin N, (D.dir k i * D.dir k j) * n i) =
          (if i = j then (N : ℝ) / 3 else 0) * n i := by
        rw [← Finset.sum_mul, D.iso i j]
      simp_rw [h2]; simp
    rw [hmid]
    field_simp [hN0, hs0]

/-- **Fig. 2 main-panel exact noise scaling (`c006`)**: Under uniform depolarization `p ∈ [0, 1)`
(`s = 1 - p`):
1. Every pure state `P_n` (`‖n‖ = 1`) has exact depolarized octahedron squared shadow norm
   `‖P_n‖_{oct, dep(p)}² = (3/4)(1 + (1 - p)⁻²)`.
2. Every tetrahedron vertex projector `P_{u_m}` has exact depolarized tetrahedron squared shadow
   norm `‖P_{u_m}‖_{tet, dep(p)}² = (3/4)(1 + (1 - p)⁻²) + 1 / (2 (1 - p))`, strictly larger than
   the depolarized octahedron shadow norm for EVERY `p ∈ [0, 1)`. -/
theorem fig2_depolarized_octahedron_vs_tetrahedron (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let h6 : 0 < Fintype.card (Fin 6) := by decide
    let h4 : 0 < Fintype.card (Fin 4) := by decide
    let hunif6 : ∀ k : Fin 6, (effectVector octahedronDesign.toPOVM k).trace =
        (2 : ℝ) / (Fintype.card (Fin 6) : ℝ) := by
      intro k; rw [BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm_trace]; simp
    let hunif4 : ∀ k : Fin 4, (effectVector tetrahedronDesign.toPOVM k).trace =
        (2 : ℝ) / (Fintype.card (Fin 4) : ℝ) := by
      intro k; rw [BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm_trace]; simp
    let hic6 : IsICPOVM (depolarizedPOVM h6 octahedronDesign.toPOVM p hp0 hp1.le) :=
      ((depolarizedPOVM_sector_and_inversion h6 octahedronDesign.toPOVM p hp0 hp1.le hunif6).2.2.1
        (by omega) octahedronDesign.lsFrameOp_and_shadow.2.1 hp1).1
    let hic4 : IsICPOVM (depolarizedPOVM h4 tetrahedronDesign.toPOVM p hp0 hp1.le) :=
      ((depolarizedPOVM_sector_and_inversion h4 tetrahedronDesign.toPOVM p hp0 hp1.le hunif4).2.2.1
        (by omega) tetrahedronDesign.lsFrameOp_and_shadow.2.1 hp1).1
    (∀ n : Fin 3 → ℝ, (∑ i : Fin 3, n i ^ 2) = 1 →
      lsShadowNormSq (depolarizedPOVM h6 octahedronDesign.toPOVM p hp0 hp1.le) hic6
        (qubitBlochHerm 1 n) = (3 / 4 : ℝ) * (1 + 1 / (1 - p) ^ 2)) ∧
    (∀ m : Fin 4,
      lsShadowNormSq (depolarizedPOVM h4 tetrahedronDesign.toPOVM p hp0 hp1.le) hic4
        (qubitBlochHerm 1 (tetrahedronDesign.dir m)) =
        (3 / 4 : ℝ) * (1 + 1 / (1 - p) ^ 2) + 1 / (2 * (1 - p)) ∧
      lsShadowNormSq (depolarizedPOVM h6 octahedronDesign.toPOVM p hp0 hp1.le) hic6
        (qubitBlochHerm 1 (tetrahedronDesign.dir m)) <
      lsShadowNormSq (depolarizedPOVM h4 tetrahedronDesign.toPOVM p hp0 hp1.le) hic4
        (qubitBlochHerm 1 (tetrahedronDesign.dir m))) := by
  intro h6 h4 hunif6 hunif4 hic6 hic4
  have hs_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hoct : ∀ n : Fin 3 → ℝ, (∑ i : Fin 3, n i ^ 2) = 1 →
      lsShadowNormSq (depolarizedPOVM h6 octahedronDesign.toPOVM p hp0 hp1.le) hic6
        (qubitBlochHerm 1 n) = (3 / 4 : ℝ) * (1 + 1 / (1 - p) ^ 2) := by
    intro n hn
    rw [lsShadowNormSq, depolarized_lsMomentOp_pureProj octahedronDesign p hp0 hp1 n hn,
      largestEigenvalue_qubitBlochHerm]
    have hcub (j : Fin 3) :
        (∑ k : Fin 6, (∑ i : Fin 3, octahedronDesign.dir k i * n i) ^ 2 *
          octahedronDesign.dir k j) = 0 := by
      fin_cases j <;> simp [octahedronDesign, Fin.sum_univ_six, Fin.sum_univ_three]
    simp_rw [hcub, mul_zero, add_zero, hn, Real.sqrt_one]
    ring
  refine ⟨hoct, fun m => ?_⟩
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have htet :
      lsShadowNormSq (depolarizedPOVM h4 tetrahedronDesign.toPOVM p hp0 hp1.le) hic4
        (qubitBlochHerm 1 (tetrahedronDesign.dir m)) =
        (3 / 4 : ℝ) * (1 + 1 / (1 - p) ^ 2) + 1 / (2 * (1 - p)) := by
    rw [lsShadowNormSq,
      depolarized_lsMomentOp_pureProj tetrahedronDesign p hp0 hp1 _ (tetrahedronDesign.unit m),
      largestEigenvalue_qubitBlochHerm]
    have hcub (j : Fin 3) :
        (∑ k : Fin 4, (∑ i : Fin 3, tetrahedronDesign.dir k i * tetrahedronDesign.dir m i) ^ 2 *
          tetrahedronDesign.dir k j) = (8 / 9 : ℝ) * tetrahedronDesign.dir m j := by
      fin_cases m <;> fin_cases j <;>
        simp [tetrahedronDesign, Fin.sum_univ_four, Fin.sum_univ_three] <;>
        field_simp [h3pos.ne'] <;> nlinarith [h3sq]
    simp_rw [hcub]
    have hvec (j : Fin 3) :
        tetrahedronDesign.dir m j +
          (9 / (2 * ((4 : ℕ) : ℝ) * (1 - p))) * ((8 / 9 : ℝ) * tetrahedronDesign.dir m j) =
        (1 + 1 / (1 - p)) * tetrahedronDesign.dir m j := by
      simp only [Nat.cast_ofNat]; field_simp [hs_pos.ne']; ring
    simp_rw [hvec]
    have hnorm : (∑ j : Fin 3, ((1 + 1 / (1 - p)) * tetrahedronDesign.dir m j) ^ 2) =
        (1 + 1 / (1 - p)) ^ 2 := by
      have h1 : (∑ j : Fin 3, ((1 + 1 / (1 - p)) * tetrahedronDesign.dir m j) ^ 2) =
          (1 + 1 / (1 - p)) ^ 2 * ∑ j : Fin 3, tetrahedronDesign.dir m j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, tetrahedronDesign.unit m, mul_one]
    rw [hnorm, Real.sqrt_sq (by positivity)]
    field_simp [hs_pos.ne']; ring
  refine ⟨htet, ?_⟩
  rw [hoct _ (tetrahedronDesign.unit m), htet]
  have hpos : 0 < 1 / (2 * (1 - p)) := by positivity
  linarith

/-! ## Section 2: Asymmetric Bit-Flip Readout Noise & Overcomplete `e001` (`c007`, `e001`, Fig. 2 inset & Eq. (F1)) -/

/-- Single-outcome classical readout bit-flip stochastic matrix `A(q_+, q_-)` (Appendix F Eq. (F1)):
outcome `0` (`+`) flips to `1` (`-`) with probability `q_+`, and outcome `1` (`-`) flips to `0` (`+`)
with probability `q_-`. -/
def readoutBitFlipMatrix (qp qm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - qp, qm; qp, 1 - qm]

theorem readoutBitFlipMatrix_col_sum (qp qm : ℝ) (j : Fin 2) :
    (∑ i : Fin 2, readoutBitFlipMatrix qp qm i j) = 1 := by
  fin_cases j <;> simp [readoutBitFlipMatrix, Fin.sum_univ_two]

/-- `n`-ancilla independent classical readout confusion matrix `∏_{l : Fin n} A_l(q_{+,l}, q_{-,l})`
(Appendix F p. 10). -/
def productReadoutMatrix {n : ℕ} (qp qm : Fin n → ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  fun x y => ∏ l : Fin n, readoutBitFlipMatrix (qp l) (qm l) (x l) (y l)

theorem productReadoutMatrix_col_sum {n : ℕ} (qp qm : Fin n → ℝ) (y : Fin n → Fin 2) :
    (∑ x : Fin n → Fin 2, productReadoutMatrix qp qm x y) = 1 := by
  unfold productReadoutMatrix
  rw [(Fintype.prod_sum fun l a => readoutBitFlipMatrix (qp l) (qm l) a (y l)).symm]
  have h1 (l : Fin n) : (∑ a : Fin 2, readoutBitFlipMatrix (qp l) (qm l) a (y l)) = 1 :=
    readoutBitFlipMatrix_col_sum (qp l) (qm l) (y l)
  simp_rw [h1]
  simp

/-- Bloch trace weights of the readout-corrupted octahedron POVM (`s = 1 - qp - qm`, `δ = qp - qm`). -/
def readoutOctaC (qp qm : ℝ) : Fin 6 → ℝ
  | 0 => (1 - (qp - qm)) / 3
  | 1 => (1 + (qp - qm)) / 3
  | 2 => (1 - (qp - qm)) / 3
  | 3 => (1 + (qp - qm)) / 3
  | 4 => (1 - (qp - qm)) / 3
  | 5 => (1 + (qp - qm)) / 3

/-- Bloch vectors of the readout-corrupted octahedron POVM (`±(1 - qp - qm)/3 · e_a`). -/
def readoutOctaV (qp qm : ℝ) (k : Fin 6) (i : Fin 3) : ℝ :=
  ((1 - qp - qm) / 3) * octahedronDesign.dir k i

/-- The 6-outcome octahedron POVM under asymmetric classical readout bit-flip noise `A(q_+, q_-)`
(p. 3 Fig. 2 inset & Appendix F Eq. (F1)):
`Ẽ_{a,+} = (1 - q_+) E_{a,+} + q_- E_{a,-}`, `Ẽ_{a,-} = q_+ E_{a,+} + (1 - q_-) E_{a,-}`. -/
def readoutOctaPOVM (qp qm : ℝ) (hqp0 : 0 ≤ qp) (hqp1 : qp ≤ 1)
    (hqm0 : 0 ≤ qm) (hqm1 : qm ≤ 1) : FinitePOVM (Fin 6) 2 :=
  mkQubitBlochPOVM (readoutOctaC qp qm) (readoutOctaV qp qm)
    (fun k => by fin_cases k <;> simp [readoutOctaC] <;> linarith)
    (fun k => by
      have h1 : (∑ i : Fin 3, readoutOctaV qp qm k i ^ 2) = ((1 - qp - qm) / 3) ^ 2 := by
        have hpull : (∑ i : Fin 3, (((1 - qp - qm) / 3) * octahedronDesign.dir k i) ^ 2) =
            ((1 - qp - qm) / 3) ^ 2 * ∑ i : Fin 3, octahedronDesign.dir k i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        simp only [readoutOctaV]
        rw [hpull, octahedronDesign.unit k, mul_one]
      rw [h1]
      fin_cases k <;> simp [readoutOctaC] <;> nlinarith)
    (by simp [readoutOctaC, Fin.sum_univ_six]; ring)
    (fun i => by
      simp only [readoutOctaV]
      rw [← Finset.mul_sum, octahedronDesign.zero_sum i, mul_zero])

/-- Exact verification that `readoutOctaPOVM` applies the classical stochastic matrix `A(q_+, q_-)`
to the ideal octahedron effects on each Pauli axis. -/
theorem readoutOctaPOVM_eq_bitFlip_mixture (qp qm : ℝ) (hqp0 : 0 ≤ qp) (hqp1 : qp ≤ 1)
    (hqm0 : 0 ≤ qm) (hqm1 : qm ≤ 1) :
    (effectVector (readoutOctaPOVM qp qm hqp0 hqp1 hqm0 hqm1) 0 =
      readoutBitFlipMatrix qp qm 0 0 • effectVector octahedronDesign.toPOVM 0 +
      readoutBitFlipMatrix qp qm 0 1 • effectVector octahedronDesign.toPOVM 1) ∧
    (effectVector (readoutOctaPOVM qp qm hqp0 hqp1 hqm0 hqm1) 1 =
      readoutBitFlipMatrix qp qm 1 0 • effectVector octahedronDesign.toPOVM 0 +
      readoutBitFlipMatrix qp qm 1 1 • effectVector octahedronDesign.toPOVM 1) := by
  constructor <;>
  · rw [readoutOctaPOVM, mkQubitBlochPOVM_effectVector, BlochSpherical2Design.toPOVM,
      mkQubitBlochPOVM_effectVector, mkQubitBlochPOVM_effectVector,
      qubitBlochHerm_smul, qubitBlochHerm_smul, qubitBlochHerm_add]
    congr 1
    · simp [readoutOctaC, readoutBitFlipMatrix]; ring
    · funext i
      fin_cases i
      · simp [readoutOctaV, octahedronDesign, readoutBitFlipMatrix]; ring
      · simp [readoutOctaV, octahedronDesign, readoutBitFlipMatrix]
      · simp [readoutOctaV, octahedronDesign, readoutBitFlipMatrix]

/-- Exact frame operator, informational completeness (whenever `s = 1 - q_+ - q_- ≠ 0`), and
closed-form inverse shadows of `readoutOctaPOVM` (`c007`):
- `C_{Ẽ}(t, v) = ( ((1 + δ²)/3) t - (s δ / 9) ∑ v_i,  -(s δ / 9) t + (s² / 9) v_a )`;
- `ρ̂_{a,±} = qubitBlochHerm 1 (fun i => (3 / s) u_{k, i} + δ / s)` (ALWAYS unit trace!);
- Coincides with uniform depolarization (`p = q_+ + q_-`) iff `q_+ = q_-` (`δ = 0`); strictly
  mixes trace and traceless sectors whenever `q_+ ≠ q_-` and `s ≠ 0`. -/
theorem readoutOctaPOVM_frame_and_shadow (qp qm : ℝ) (hqp0 : 0 ≤ qp) (hqp1 : qp ≤ 1)
    (hqm0 : 0 ≤ qm) (hqm1 : qm ≤ 1) :
    let E := readoutOctaPOVM qp qm hqp0 hqp1 hqm0 hqm1
    let s : ℝ := 1 - qp - qm
    let δ : ℝ := qp - qm
    (∀ t v, lsFrameOp E (qubitBlochHerm t v) =
      qubitBlochHerm (((1 + δ ^ 2) / 3) * t - (s * δ / 9) * (v 0 + v 1 + v 2))
        (fun a => -(s * δ / 9) * t + (s ^ 2 / 9) * v a)) ∧
    (s ≠ 0 →
      IsICPOVM E ∧
      ∀ (hic : IsICPOVM E) (k : Fin 6),
        lsShadow E hic k = qubitBlochHerm 1 (fun i => (3 / s) * octahedronDesign.dir k i + δ / s)) ∧
    (qp = qm → ∀ (hsum : qp + qm ≤ 1) (k : Fin 6),
      effectVector E k =
        effectVector (depolarizedPOVM (by decide : 0 < Fintype.card (Fin 6))
          octahedronDesign.toPOVM (qp + qm) (by linarith) hsum) k) ∧
    (s ≠ 0 → qp ≠ qm → lsFrameOp E (idHerm 2) ≠ ((2 : ℝ) / 6) • idHerm 2) := by
  intro E s δ
  have hframe : ∀ t v, lsFrameOp E (qubitBlochHerm t v) =
      qubitBlochHerm (((1 + δ ^ 2) / 3) * t - (s * δ / 9) * (v 0 + v 1 + v 2))
        (fun a => -(s * δ / 9) * t + (s ^ 2 / 9) * v a) := by
    intro t v
    rw [lsFrameOp_apply]
    have hterm (k : Fin 6) : effectVector E k = qubitBlochHerm (readoutOctaC qp qm k) (readoutOctaV qp qm k) :=
      mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
    simp_rw [hterm]
    rw [qubitBlochHerm_sum]
    congr 1
    · simp only [qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
        readoutOctaC, readoutOctaV, octahedronDesign, s, δ]
      simp; ring
    · funext a
      fin_cases a <;>
        (simp only [qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
          readoutOctaC, readoutOctaV, octahedronDesign, s, δ]; simp; ring)
  refine ⟨hframe, ?_, ?_, ?_⟩
  · intro hs0
    have hic : IsICPOVM E := by
      rw [isICPOVM_iff_lsFrameOp_injective]
      intro X Y hXY
      rw [qubit_bloch_decomp X, qubit_bloch_decomp Y] at hXY ⊢
      rw [hframe, hframe] at hXY
      set t1 := X.trace
      set t2 := Y.trace
      set v1 : Fin 3 → ℝ := ![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
        (X.mat 0 0 - X.mat 1 1).re]
      set v2 : Fin 3 → ℝ := ![(Y.mat 0 1 + Y.mat 1 0).re, (Complex.I * (Y.mat 0 1 - Y.mat 1 0)).re,
        (Y.mat 0 0 - Y.mat 1 1).re]
      have htr := congr_arg HermitianMat.trace hXY
      rw [qubitBlochHerm_trace, qubitBlochHerm_trace] at htr
      have hbi (a : Fin 3) : -(s * δ / 9) * t1 + (s ^ 2 / 9) * v1 a =
          -(s * δ / 9) * t2 + (s ^ 2 / 9) * v2 a := by
        let ea : Fin 3 → ℝ := fun j => if j = a then 1 else 0
        have hin := congr_arg (fun Z => ⟪qubitBlochHerm 0 ea, Z⟫_ℝ) hXY
        rw [qubitBlochHerm_inner, qubitBlochHerm_inner] at hin
        simp only [zero_mul, zero_add, ea, ite_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true] at hin
        linarith
      have hb0 := hbi 0; have hb1 := hbi 1; have hb2 := hbi 2
      -- From `s² (v1 a - v2 a) = s δ (t1 - t2)`, cancel `s ≠ 0` to get `s (v1 a - v2 a) = δ (t1 - t2)`
      have hdiff_v (a : Fin 3) : s * (v1 a - v2 a) = δ * (t1 - t2) := by
        have h1 : s * (s * (v1 a - v2 a) - δ * (t1 - t2)) = 0 := by linarith [hbi a]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hs0)
      have hsum_dv : s * ((v1 0 + v1 1 + v1 2) - (v2 0 + v2 1 + v2 2)) = 3 * δ * (t1 - t2) := by
        linarith [hdiff_v 0, hdiff_v 1, hdiff_v 2]
      have hteq : t1 = t2 := by
        -- `((1 + δ²)/3)(t1 - t2) - (δ/9)(3 δ (t1 - t2)) = (1/3)(t1 - t2) = 0`!
        have htr' : ((1 + δ ^ 2) / 3) * (t1 - t2) - (δ / 9) * (s * ((v1 0 + v1 1 + v1 2) - (v2 0 + v2 1 + v2 2))) = 0 := by
          linarith
        rw [hsum_dv] at htr'
        linarith
      have hveq : v1 = v2 := by
        funext a
        have h1 : s * (v1 a - v2 a) = 0 := by rw [hdiff_v a, hteq, sub_self, mul_zero]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hs0)
      rw [hteq, hveq]
    refine ⟨hic, fun hic' k => ?_⟩
    apply (isICPOVM_iff_lsFrameOp_injective E).mp hic'
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, hframe, show effectVector E k =
      qubitBlochHerm (readoutOctaC qp qm k) (readoutOctaV qp qm k) from
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k]
    have hs0' : 1 - qp - qm ≠ 0 := hs0
    congr 1
    · fin_cases k <;> simp [readoutOctaC, octahedronDesign, s, δ] <;> field_simp [hs0'] <;> ring
    · funext a
      fin_cases k <;> fin_cases a <;>
        simp [readoutOctaV, octahedronDesign, s, δ] <;> field_simp [hs0'] <;> ring
  · intro heq hsum1 k
    have hδ : δ = 0 := sub_eq_zero.mpr heq
    rw [depolarizedPOVM_effectVector, BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector,
      show effectVector E k = qubitBlochHerm (readoutOctaC qp qm k) (readoutOctaV qp qm k) from
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k]
    have hid2 : idHerm 2 = qubitBlochHerm 2 (fun _ => 0) := by
      apply HermitianMat.ext; ext r c
      change (1 : Operator 2) r c = qubitBlochMat 2 (fun _ => 0) r c
      fin_cases r <;> fin_cases c <;> simp [qubitBlochMat]
    rw [hid2, qubitBlochHerm_smul, qubitBlochHerm_smul, qubitBlochHerm_add]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    congr 1
    · fin_cases k <;> simp [readoutOctaC, heq] <;> ring
    · funext a; simp [readoutOctaV]; ring
  · intro hs0 hne heq
    have hid2 : idHerm 2 = qubitBlochHerm 2 (fun _ => 0) := by
      apply HermitianMat.ext; ext r c
      change (1 : Operator 2) r c = qubitBlochMat 2 (fun _ => 0) r c
      fin_cases r <;> fin_cases c <;> simp [qubitBlochMat]
    rw [hid2, hframe, qubitBlochHerm_smul] at heq
    have htr := congr_arg HermitianMat.trace heq
    rw [qubitBlochHerm_trace, qubitBlochHerm_trace] at htr
    have hδne : δ ≠ 0 := sub_ne_zero.mpr hne
    have hδsq : 0 < δ ^ 2 := sq_pos_of_ne_zero hδne
    linarith

/-- **Overcomplete (`N = 6 > 4 = d²`) Erratum `e001` witness**:
Even for the paper's OWN Appendix F asymmetric readout-noise octahedron POVM (`q_+ = 1/5, q_- = 0`),
the 6 effects have strictly unequal traces (`4/15 ≠ 2/5`), yet ALL 6 least-squares shadows have
unit trace `Tr(ρ̂_k) = 1`! This refutes Appendix A's equal-trace necessity claim even for overcomplete
POVMs. -/
theorem erratum_e001_overcomplete_readout_unit_trace :
    let E := readoutOctaPOVM (1 / 5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (effectVector E 0).trace ≠ (effectVector E 1).trace ∧
    ∃ hic : IsICPOVM E, ∀ k : Fin 6, (lsShadow E hic k).trace = 1 := by
  intro E
  have hne : (effectVector E 0).trace ≠ (effectVector E 1).trace := by
    rw [show effectVector E 0 = qubitBlochHerm (readoutOctaC (1 / 5) 0 0) (readoutOctaV (1 / 5) 0 0) from
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ 0,
      show effectVector E 1 = qubitBlochHerm (readoutOctaC (1 / 5) 0 1) (readoutOctaV (1 / 5) 0 1) from
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ 1,
      qubitBlochHerm_trace, qubitBlochHerm_trace]
    norm_num [readoutOctaC]
  have hmain := (readoutOctaPOVM_frame_and_shadow (1 / 5) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 (by norm_num)
  refine ⟨hne, hmain.1, fun k => ?_⟩
  rw [hmain.2 hmain.1 k, qubitBlochHerm_trace]

/-- **Fig. 2 inset exact shadow-norm comparison (`c007`)**:
For asymmetric readout bit-flip noise (`s = 1 - q_+ - q_- > 0`, `δ = q_+ - q_-`), on the diagonal
pure-state projector `P_n` with Bloch vector `n = sgn(δ) · (1, 1, 1) / √3`:
1. `‖P_n‖_{readout}² = (3/4)(1 + s⁻²) + √3 |δ| / (2 s) - 3 δ² / (4 s²)`.
2. Whenever `0 < √3 |δ| < 2 s` (covering all moderate asymmetric readout noise, e.g. `q_+, q_- < 1/4`
   with `q_+ ≠ q_-`), the asymmetric bit-flip shadow norm STRICTLY EXCEEDS uniform depolarization
   at the same average flip rate `p = q_+ + q_-` (`(3/4)(1 + s⁻²)`). -/
theorem fig2_inset_readout_vs_depolarization (qp qm : ℝ) (hqp0 : 0 ≤ qp) (hqp1 : qp ≤ 1)
    (hqm0 : 0 ≤ qm) (hqm1 : qm ≤ 1) (hs : 0 < 1 - qp - qm) :
    let E := readoutOctaPOVM qp qm hqp0 hqp1 hqm0 hqm1
    let s : ℝ := 1 - qp - qm
    let δ : ℝ := qp - qm
    let σ : ℝ := if 0 ≤ δ then 1 else -1
    let n : Fin 3 → ℝ := fun _ => σ / Real.sqrt 3
    let hic : IsICPOVM E :=
      ((readoutOctaPOVM_frame_and_shadow qp qm hqp0 hqp1 hqm0 hqm1).2.1 hs.ne').1
    lsShadowNormSq E hic (qubitBlochHerm 1 n) =
      (3 / 4 : ℝ) * (1 + 1 / s ^ 2) + (Real.sqrt 3 * |δ|) / (2 * s) - (3 * δ ^ 2) / (4 * s ^ 2) ∧
    (0 < |δ| → Real.sqrt 3 * |δ| < 2 * s →
      (3 / 4 : ℝ) * (1 + 1 / s ^ 2) < lsShadowNormSq E hic (qubitBlochHerm 1 n)) := by
  intro E s δ σ n hic
  have hs0 : s ≠ 0 := hs.ne'
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ_sq : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσδ : σ * δ = |δ| := by
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hshad := ((readoutOctaPOVM_frame_and_shadow qp qm hqp0 hqp1 hqm0 hqm1).2.1 hs0).2 hic
  have hscore_p (k : Fin 6) :
      ⟪qubitBlochHerm 1 n, lsShadow E hic k⟫_ℝ =
        (1 + (3 / s) * (∑ i : Fin 3, n i * octahedronDesign.dir k i) +
          (δ / s) * (n 0 + n 1 + n 2)) / 2 := by
    rw [hshad k, qubitBlochHerm_inner]
    simp only [Fin.sum_univ_three]; ring
  have hscore_val :
      ⟪qubitBlochHerm 1 n, lsShadow E hic 0⟫_ℝ = (1 + σ * Real.sqrt 3 * (δ + 1) / s) / 2 ∧
      ⟪qubitBlochHerm 1 n, lsShadow E hic 1⟫_ℝ = (1 + σ * Real.sqrt 3 * (δ - 1) / s) / 2 ∧
      ⟪qubitBlochHerm 1 n, lsShadow E hic 2⟫_ℝ = (1 + σ * Real.sqrt 3 * (δ + 1) / s) / 2 ∧
      ⟪qubitBlochHerm 1 n, lsShadow E hic 3⟫_ℝ = (1 + σ * Real.sqrt 3 * (δ - 1) / s) / 2 ∧
      ⟪qubitBlochHerm 1 n, lsShadow E hic 4⟫_ℝ = (1 + σ * Real.sqrt 3 * (δ + 1) / s) / 2 ∧
      ⟪qubitBlochHerm 1 n, lsShadow E hic 5⟫_ℝ = (1 + σ * Real.sqrt 3 * (δ - 1) / s) / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hscore_p]; simp [octahedronDesign, n, Fin.sum_univ_three]
      field_simp [hs0, h3pos.ne']; ring_nf; rw [h3sq]; ring
  have hmom : lsMomentOp E hic (qubitBlochHerm 1 n) =
      qubitBlochHerm ((1 + 3 * (1 - δ ^ 2) / s ^ 2) / 2)
        (fun _ => σ * (1 / Real.sqrt 3 + |δ| / s)) := by
    rw [lsMomentOp]
    have heff (k : Fin 6) : effectVector E k =
        qubitBlochHerm (readoutOctaC qp qm k) (readoutOctaV qp qm k) :=
      mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
    simp_rw [heff]
    rw [qubitBlochHerm_sum]
    have hc_val : readoutOctaC qp qm 0 = (1 - δ) / 3 ∧ readoutOctaC qp qm 1 = (1 + δ) / 3 ∧
        readoutOctaC qp qm 2 = (1 - δ) / 3 ∧ readoutOctaC qp qm 3 = (1 + δ) / 3 ∧
        readoutOctaC qp qm 4 = (1 - δ) / 3 ∧ readoutOctaC qp qm 5 = (1 + δ) / 3 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hv_val (k : Fin 6) (a : Fin 3) : readoutOctaV qp qm k a = (s / 3) * octahedronDesign.dir k a := rfl
    have h3cb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3sq]
    congr 1
    · rw [Fin.sum_univ_six, hscore_val.1, hscore_val.2.1, hscore_val.2.2.1,
        hscore_val.2.2.2.1, hscore_val.2.2.2.2.1, hscore_val.2.2.2.2.2,
        hc_val.1, hc_val.2.1, hc_val.2.2.1, hc_val.2.2.2.1, hc_val.2.2.2.2.1, hc_val.2.2.2.2.2]
      field_simp [hs0]; ring_nf; rw [h3sq, hσ_sq]; ring
    · funext a
      rw [Fin.sum_univ_six, hscore_val.1, hscore_val.2.1, hscore_val.2.2.1,
        hscore_val.2.2.2.1, hscore_val.2.2.2.2.1, hscore_val.2.2.2.2.2, ← hσδ]
      simp_rw [hv_val]
      fin_cases a <;>
      · simp [octahedronDesign]
        field_simp [hs0, h3pos.ne']
        ring_nf
        rw [h3cb, h3sq, hσ_sq]
        ring
  have hnorm_eq : lsShadowNormSq E hic (qubitBlochHerm 1 n) =
      (3 / 4 : ℝ) * (1 + 1 / s ^ 2) + (Real.sqrt 3 * |δ|) / (2 * s) - (3 * δ ^ 2) / (4 * s ^ 2) := by
    rw [lsShadowNormSq, hmom, largestEigenvalue_qubitBlochHerm]
    have hsum : (∑ _i : Fin 3, (σ * (1 / Real.sqrt 3 + |δ| / s)) ^ 2) =
        (1 + Real.sqrt 3 * |δ| / s) ^ 2 := by
      simp only [Fin.sum_univ_three]
      field_simp [hs0, h3pos.ne']
      nlinarith [h3sq, hσ_sq]
    rw [hsum, Real.sqrt_sq (by positivity)]
    field_simp [hs0]; ring
  refine ⟨hnorm_eq, fun hδpos hlt => ?_⟩
  rw [hnorm_eq]
  have hdiff : (Real.sqrt 3 * |δ|) / (2 * s) - (3 * δ ^ 2) / (4 * s ^ 2) =
      (Real.sqrt 3 * |δ| * (2 * s - Real.sqrt 3 * |δ|)) / (4 * s ^ 2) := by
    have habs_sq : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    field_simp [hs0]
    nlinarith [h3sq, habs_sq]
  have hpos : 0 < (Real.sqrt 3 * |δ|) / (2 * s) - (3 * δ ^ 2) / (4 * s ^ 2) := by
    rw [hdiff]
    have hnum : 0 < Real.sqrt 3 * |δ| * (2 * s - Real.sqrt 3 * |δ|) :=
      mul_pos (mul_pos h3pos hδpos) (sub_pos.mpr hlt)
    exact div_pos hnum (by positivity)
  linarith

/-! ## Section 3: Minimax Optimality of the Octahedron & Erratum `e003` (`c009`, `e003`, Appendix H) -/

/-- The 6 Pauli eigenprojectors `P_m = (I + u_m · σ)/2` (`u_m = ±e_x, ±e_y, ±e_z`). -/
def pauliEigenProj (m : Fin 6) : HermitianMat (Fin 2) ℂ :=
  qubitBlochHerm 1 (octahedronDesign.dir m)

/-- **Appendix H Eqs. (H8)–(H10) exact 6-vertex Pauli 3-design identity**:
For ALL `2 × 2` Hermitian matrices `A, E`, the uniform average of `Tr(P_m A)² Tr(P_m E)` over the
6 Pauli eigenprojectors equals the exact Haar-3-design integral
`(1/12) (‖A‖² Tr(E) + 2 Tr(A) Tr(A E))`. -/
theorem pauli_3design_cubic_identity (A E : HermitianMat (Fin 2) ℂ) :
    (1 / 6 : ℝ) * ∑ m : Fin 6, ⟪pauliEigenProj m, A⟫_ℝ ^ 2 * ⟪pauliEigenProj m, E⟫_ℝ =
      (1 / 12 : ℝ) * (‖A‖ ^ 2 * E.trace + 2 * A.trace * ⟪A, E⟫_ℝ) := by
  rw [qubit_bloch_decomp A, qubit_bloch_decomp E]
  generalize A.trace = t
  generalize (![(A.mat 0 1 + A.mat 1 0).re, (Complex.I * (A.mat 0 1 - A.mat 1 0)).re,
    (A.mat 0 0 - A.mat 1 1).re] : Fin 3 → ℝ) = s
  generalize E.trace = c
  generalize (![(E.mat 0 1 + E.mat 1 0).re, (Complex.I * (E.mat 0 1 - E.mat 1 0)).re,
    (E.mat 0 0 - E.mat 1 1).re] : Fin 3 → ℝ) = w
  have hnorm : ‖qubitBlochHerm t s‖ ^ 2 = (t ^ 2 + (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2)) / 2 := by
    rw [← real_inner_self_eq_norm_sq, qubitBlochHerm_inner, Fin.sum_univ_three]; ring
  rw [hnorm]
  simp [pauliEigenProj, qubitBlochHerm_inner, qubitBlochHerm_trace, Fin.sum_univ_six,
    Fin.sum_univ_three, octahedronDesign]
  ring

/-- Moment operator `M_{E,D}(X) = ∑_k ⟪X, D_k⟫² E_k` for an arbitrary dual frame `D`. -/
def dualMomentOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d)
    (D : J → HermitianMat (Fin d) ℂ) (X : HermitianMat (Fin d) ℂ) : HermitianMat (Fin d) ℂ :=
  ∑ k : J, (⟪X, D k⟫_ℝ ^ 2) • effectVector E k

/-- Squared shadow norm `‖X‖_{E,D}² = λ_max(M_{E,D}(X))` for an arbitrary dual frame `D`. -/
def dualShadowNormSq {J : Type} [Fintype J] {d : ℕ} [NeZero d] (E : FinitePOVM J d)
    (D : J → HermitianMat (Fin d) ℂ) (X : HermitianMat (Fin d) ℂ) : ℝ :=
  largestEigenvalue (dualMomentOp E D X)

/-- **Unrestricted Minimax Optimality of the Octahedron (`c009` strengthened beyond equal trace & LS)**:
For EVERY qubit POVM `E : FinitePOVM J 2` (NO equal-trace restriction!) and EVERY unbiased dual
frame `D` (`IsDualFrame (effectVector E) D`, NO least-squares restriction!):
1. The average of `‖P_m‖_{E,D}²` over the 6 Pauli eigenprojectors is at least `3/2`.
2. Hence `∃ m : Fin 6, 3 / 2 ≤ dualShadowNormSq E D (pauliEigenProj m)`.
3. In particular, for any IC-POVM `E` and any uniform bound `B` over all pure-state rank-1
   projectors (`∀ n, ‖n‖² = 1 → lsShadowNormSq E hic (qubitBlochHerm 1 n) ≤ B`), `3 / 2 ≤ B`;
   and `octahedronDesign.toPOVM` attains `3 / 2` identically on ALL pure states. -/
theorem minimax_pure_shadowNorm_ge_three_halves_unrestricted {J : Type} [Fintype J]
    (E : FinitePOVM J 2) (D : J → HermitianMat (Fin 2) ℂ)
    (hD : IsDualFrame (effectVector E) D) :
    (3 / 2 : ℝ) ≤ (1 / 6 : ℝ) * ∑ m : Fin 6, dualShadowNormSq E D (pauliEigenProj m) ∧
    (∃ m : Fin 6, (3 / 2 : ℝ) ≤ dualShadowNormSq E D (pauliEigenProj m)) := by
  -- Step 1: For each `m : Fin 6`, `Tr(P_m M_{E,D}(P_m)) ≤ λ_max(M_{E,D}(P_m))`
  have hexp_le (m : Fin 6) :
      (∑ k : J, ⟪pauliEigenProj m, D k⟫_ℝ ^ 2 * ⟪pauliEigenProj m, effectVector E k⟫_ℝ) ≤
        dualShadowNormSq E D (pauliEigenProj m) := by
    have hPm_dens : IsDensityOperator (pauliEigenProj m).mat := by
      refine ⟨qubitBlochMat_posSemidef zero_le_one (by rw [octahedronDesign.unit m]; norm_num), ?_⟩
      apply Complex.ext
      · exact qubitBlochHerm_trace 1 (octahedronDesign.dir m)
      · change (qubitBlochMat 1 (octahedronDesign.dir m)).trace.im = 0
        simp [qubitBlochMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hval : (densityMState hPm_dens).exp_val (dualMomentOp E D (pauliEigenProj m)) =
        ∑ k : J, ⟪pauliEigenProj m, D k⟫_ℝ ^ 2 * ⟪pauliEigenProj m, effectVector E k⟫_ℝ := by
      have h1 : (densityMState hPm_dens).exp_val (dualMomentOp E D (pauliEigenProj m)) =
          ⟪pauliEigenProj m, dualMomentOp E D (pauliEigenProj m)⟫_ℝ := by
        have h := congr_arg Complex.re (HermitianMat.inner_eq_trace_mul (R := ℝ)
          (densityMState hPm_dens).M (dualMomentOp E D (pauliEigenProj m)))
        exact h.trans (HermitianMat.inner_eq_re_trace (pauliEigenProj m) _).symm
      rw [h1, dualMomentOp, inner_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]
    rw [← hval, dualShadowNormSq]
    exact exp_le_largest (dualMomentOp E D (pauliEigenProj m)) (densityMState hPm_dens)
  -- Step 2: Average over `m : Fin 6` and apply the exact Pauli 3-design identity
  have havg_eq :
      (1 / 6 : ℝ) * ∑ m : Fin 6,
          (∑ k : J, ⟪pauliEigenProj m, D k⟫_ℝ ^ 2 * ⟪pauliEigenProj m, effectVector E k⟫_ℝ) =
      (1 / 12 : ℝ) * ∑ k : J,
          (‖D k‖ ^ 2 * (effectVector E k).trace + 2 * (D k).trace * ⟪D k, effectVector E k⟫_ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => pauli_3design_cubic_identity (D k) (effectVector E k)
  -- Step 3: Per-outcome Bloch sum-of-squares lower bound
  let c : J → ℝ := fun k => (effectVector E k).trace
  let w : J → Fin 3 → ℝ := fun k =>
    ![((effectVector E k).mat 0 1 + (effectVector E k).mat 1 0).re,
      (Complex.I * ((effectVector E k).mat 0 1 - (effectVector E k).mat 1 0)).re,
      ((effectVector E k).mat 0 0 - (effectVector E k).mat 1 1).re]
  let t : J → ℝ := fun k => (D k).trace
  let s : J → Fin 3 → ℝ := fun k =>
    ![((D k).mat 0 1 + (D k).mat 1 0).re,
      (Complex.I * ((D k).mat 0 1 - (D k).mat 1 0)).re,
      ((D k).mat 0 0 - (D k).mat 1 1).re]
  have hE_bloch (k : J) : effectVector E k = qubitBlochHerm (c k) (w k) :=
    qubit_bloch_decomp (effectVector E k)
  have hD_bloch (k : J) : D k = qubitBlochHerm (t k) (s k) :=
    qubit_bloch_decomp (D k)
  -- PSD of `E_k` implies `0 ≤ c k` and `∑ i, (w k i)² ≤ (c k)²`
  have hE_bloch_psd (k : J) : 0 ≤ c k ∧ (∑ i : Fin 3, w k i ^ 2) ≤ c k ^ 2 := by
    have hpsd : (qubitBlochMat (c k) (w k)).PosSemidef := by
      have h := effect_posSemidef_local E k
      have heq : E.effect k = qubitBlochMat (c k) (w k) := congr_arg HermitianMat.mat (hE_bloch k)
      rwa [heq] at h
    have hc_nn : 0 ≤ c k := by
      have htr := hpsd.trace_nonneg
      have hre := (Complex.nonneg_iff.mp htr).1
      have htr_eq : (qubitBlochMat (c k) (w k)).trace.re = c k := qubitBlochHerm_trace (c k) (w k)
      linarith
    refine ⟨hc_nn, ?_⟩
    -- Use `0 ≤ det(qubitBlochMat (c k) (w k))` via `2 × 2` quadratic form on `(-w_0 + i w_1, c + w_2)`
    have h00 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![1, 0]
    have h11 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![0, 1]
    have h00_re : 0 ≤ c k + w k 2 := by
      have hre := (Complex.nonneg_iff.mp h00).1
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, qubitBlochMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def] at hre
      norm_num [Complex.add_re, Complex.div_ofNat_re] at hre
      linarith
    have h11_re : 0 ≤ c k - w k 2 := by
      have hre := (Complex.nonneg_iff.mp h11).1
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, qubitBlochMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def] at hre
      norm_num [Complex.sub_re, Complex.div_ofNat_re] at hre
      linarith
    let u : Fin 2 → ℂ := ![-((w k 0 : ℂ) - Complex.I * (w k 1 : ℂ)), ((c k + w k 2 : ℝ) : ℂ)]
    have hu := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u
    have hu_re : 0 ≤ (c k + w k 2) * (c k ^ 2 - (w k 0 ^ 2 + w k 1 ^ 2 + w k 2 ^ 2)) / 2 := by
      have hre := (Complex.nonneg_iff.mp hu).1
      have hval : (star u ⬝ᵥ qubitBlochMat (c k) (w k) *ᵥ u).re =
          (c k + w k 2) * (c k ^ 2 - (w k 0 ^ 2 + w k 1 ^ 2 + w k 2 ^ 2)) / 2 := by
        simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, qubitBlochMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
          map_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
          Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im]
        ring
      linarith
    by_cases hcz : c k + w k 2 = 0
    · -- Then `w k 2 = -c k`; test on `![a, w k 0 + i w k 1]` to force `w k 0 = w k 1 = 0`
      have hw2 : w k 2 = -c k := by linarith
      have hv_q (a : ℝ) :
          0 ≤ (star ![(a : ℂ), ((w k 0 : ℂ) + Complex.I * (w k 1 : ℂ))] ⬝ᵥ
            qubitBlochMat (c k) (w k) *ᵥ ![(a : ℂ), ((w k 0 : ℂ) + Complex.I * (w k 1 : ℂ))]).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _)).1
      have hv_eval (a : ℝ) :
          (star ![(a : ℂ), ((w k 0 : ℂ) + Complex.I * (w k 1 : ℂ))] ⬝ᵥ
            qubitBlochMat (c k) (w k) *ᵥ ![(a : ℂ), ((w k 0 : ℂ) + Complex.I * (w k 1 : ℂ))]).re =
          a * (w k 0 ^ 2 + w k 1 ^ 2) + ((c k - w k 2) / 2) * (w k 0 ^ 2 + w k 1 ^ 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, qubitBlochMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
          map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
          Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im]
        rw [hw2]; ring
      have hneg := hv_q (-(c k - w k 2) / 2 - 1)
      rw [hv_eval] at hneg
      have h01 : w k 0 ^ 2 + w k 1 ^ 2 = 0 := by
        nlinarith [sq_nonneg (w k 0), sq_nonneg (w k 1)]
      simp only [Fin.sum_univ_three]
      nlinarith [hcz, h01]
    · have hpos : 0 < c k + w k 2 := lt_of_le_of_ne h00_re (Ne.symm hcz)
      simp only [Fin.sum_univ_three]
      nlinarith
  have hterm_ge (k : J) :
      6 * (c k * t k) + 4 * (∑ i : Fin 3, w k i * s k i) - 9 * c k ≤
        ‖D k‖ ^ 2 * (effectVector E k).trace + 2 * (D k).trace * ⟪D k, effectVector E k⟫_ℝ := by
    have hlhs : ‖D k‖ ^ 2 * (effectVector E k).trace + 2 * (D k).trace * ⟪D k, effectVector E k⟫_ℝ =
        (3 / 2 : ℝ) * c k * t k ^ 2 + (1 / 2 : ℝ) * c k * (∑ i : Fin 3, s k i ^ 2) +
          t k * (∑ i : Fin 3, w k i * s k i) := by
      rw [← real_inner_self_eq_norm_sq, hD_bloch k, hE_bloch k,
        qubitBlochHerm_inner, qubitBlochHerm_inner, qubitBlochHerm_trace, qubitBlochHerm_trace]
      simp only [Fin.sum_univ_three]; ring
    rw [hlhs]
    rcases hE_bloch_psd k with ⟨hc_nn, hw_le⟩
    by_cases hc0 : c k = 0
    · have hw0 (i : Fin 3) : w k i = 0 := by
        have hle := Finset.single_le_sum (fun j _ => sq_nonneg (w k j)) (Finset.mem_univ i)
        have hsq0 : w k i ^ 2 = 0 := le_antisymm (hle.trans (by simpa [hc0] using hw_le)) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      simp [hc0, hw0]
    · have hc_pos : 0 < c k := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      have hsos :
          2 * c k * ((3 / 2 : ℝ) * c k * t k ^ 2 + (1 / 2 : ℝ) * c k * (∑ i : Fin 3, s k i ^ 2) +
            t k * (∑ i : Fin 3, w k i * s k i) -
            (6 * (c k * t k) + 4 * (∑ i : Fin 3, w k i * s k i) - 9 * c k)) =
          (∑ i : Fin 3, (c k * s k i + (t k - 4) * w k i) ^ 2) +
            (t k - 4) ^ 2 * (c k ^ 2 - ∑ i : Fin 3, w k i ^ 2) +
            2 * c k ^ 2 * (t k - 1) ^ 2 := by
        simp only [Fin.sum_univ_three]; ring
      have hnn : 0 ≤ 2 * c k * ((3 / 2 : ℝ) * c k * t k ^ 2 +
          (1 / 2 : ℝ) * c k * (∑ i : Fin 3, s k i ^ 2) +
          t k * (∑ i : Fin 3, w k i * s k i) -
          (6 * (c k * t k) + 4 * (∑ i : Fin 3, w k i * s k i) - 9 * c k)) := by
        rw [hsos]
        have h1 : 0 ≤ ∑ i : Fin 3, (c k * s k i + (t k - 4) * w k i) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤ (t k - 4) ^ 2 * (c k ^ 2 - ∑ i : Fin 3, w k i ^ 2) :=
          mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw_le)
        have h3 : 0 ≤ 2 * c k ^ 2 * (t k - 1) ^ 2 := by positivity
        linarith
      nlinarith
  -- Step 4: Evaluate the 3 unbiasedness sums `∑ c_k = 2`, `∑ c_k t_k = 2`, `∑ w_k · s_k = 6`
  have hsum_c : (∑ k : J, c k) = 2 := by
    have hsumE : (∑ k : J, effectVector E k) = idHerm 2 :=
      HermitianMat.ext (by rw [HermitianMat.mat_finset_sum]; exact E.effect_sum)
    have htr : (∑ k : J, (effectVector E k).trace) = (idHerm 2).trace := by
      have h := congr_arg HermitianMat.trace hsumE
      rw [← h]
      clear h hsumE
      induction (Finset.univ : Finset J) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.trace_add, ih]
    simpa [c, idHerm_trace_local] using htr
  have hsum_ct : (∑ k : J, c k * t k) = 2 := by
    have hrec := congr_arg HermitianMat.trace (hD (idHerm 2))
    have htr_sum : (∑ k : J, ⟪effectVector E k, idHerm 2⟫_ℝ • D k).trace =
        ∑ k : J, ⟪effectVector E k, idHerm 2⟫_ℝ * (D k).trace := by
      induction (Finset.univ : Finset J) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.trace_add,
          HermitianMat.trace_smul, ih]
    rw [htr_sum, idHerm_trace_local] at hrec
    have hpt (k : J) : ⟪effectVector E k, idHerm 2⟫_ℝ * (D k).trace = c k * t k := by
      rw [real_inner_comm, idHerm_inner]
    simp_rw [hpt] at hrec
    simpa using hrec
  have hsum_ws : (∑ k : J, ∑ i : Fin 3, w k i * s k i) = 6 := by
    rw [Finset.sum_comm]
    have haxis (a : Fin 3) : (∑ k : J, w k a * s k a) = 2 := by
      let ea : Fin 3 → ℝ := fun j => if j = a then 1 else 0
      let Pa : HermitianMat (Fin 2) ℂ := qubitBlochHerm 0 ea
      have hrec := congr_arg (fun Z => ⟪Pa, Z⟫_ℝ) (hD Pa)
      rw [inner_sum] at hrec
      have hpa_norm : ⟪Pa, Pa⟫_ℝ = 1 / 2 := by
        simp only [Pa, qubitBlochHerm_inner, ea]
        fin_cases a <;> simp
      have hterm (k : J) : ⟪Pa, ⟪effectVector E k, Pa⟫_ℝ • D k⟫_ℝ = (1 / 4 : ℝ) * (w k a * s k a) := by
        rw [real_inner_smul_right, hE_bloch k, hD_bloch k]
        simp only [Pa, qubitBlochHerm_inner, ea, zero_mul, mul_zero, zero_add, ite_mul, mul_ite,
          one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      simp_rw [hterm, ← Finset.mul_sum] at hrec
      rw [hpa_norm] at hrec
      linarith
    simp [haxis]; norm_num
  have hsum_ge18 : (18 : ℝ) ≤ ∑ k : J,
      (‖D k‖ ^ 2 * (effectVector E k).trace + 2 * (D k).trace * ⟪D k, effectVector E k⟫_ℝ) := by
    have hlin : (∑ k : J, (6 * (c k * t k) + 4 * (∑ i : Fin 3, w k i * s k i) - 9 * c k)) = 18 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_ct, hsum_ws, hsum_c]
      ring
    have hle_sum :
        (∑ k : J, (6 * (c k * t k) + 4 * (∑ i : Fin 3, w k i * s k i) - 9 * c k)) ≤
        ∑ k : J, (‖D k‖ ^ 2 * (effectVector E k).trace + 2 * (D k).trace * ⟪D k, effectVector E k⟫_ℝ) :=
      Finset.sum_le_sum fun k _ => hterm_ge k
    linarith
  have havg_ge : (3 / 2 : ℝ) ≤ (1 / 6 : ℝ) * ∑ m : Fin 6, dualShadowNormSq E D (pauliEigenProj m) := by
    have h1 : (1 / 6 : ℝ) * ∑ m : Fin 6,
          (∑ k : J, ⟪pauliEigenProj m, D k⟫_ℝ ^ 2 * ⟪pauliEigenProj m, effectVector E k⟫_ℝ) ≤
        (1 / 6 : ℝ) * ∑ m : Fin 6, dualShadowNormSq E D (pauliEigenProj m) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hexp_le m) (by norm_num)
    linarith
  refine ⟨havg_ge, ?_⟩
  by_contra hall
  push Not at hall
  have hlt : (∑ m : Fin 6, dualShadowNormSq E D (pauliEigenProj m)) < ∑ _m : Fin 6, (3 / 2 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ => hall m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  linarith

/-- **Corollary (`c009` main theorem + attainment)**: For ANY qubit IC-POVM `E` (equal-trace or not!),
the minimax squared shadow norm over all pure-state rank-1 projectors is at least `3 / 2`, and the
octahedron POVM attains `3 / 2` identically on all pure states. -/
theorem octahedron_minimax_optimal_all_pure_projectors :
    (∀ {J : Type} [Fintype J] (E : FinitePOVM J 2) (hic : IsICPOVM E) (B : ℝ),
      (∀ n : Fin 3 → ℝ, (∑ i : Fin 3, n i ^ 2) = 1 →
        lsShadowNormSq E hic (qubitBlochHerm 1 n) ≤ B) → (3 / 2 : ℝ) ≤ B) ∧
    (∀ n : Fin 3 → ℝ, (∑ i : Fin 3, n i ^ 2) = 1 →
      lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 n) = 3 / 2) := by
  refine ⟨fun E hic B hB => ?_, octahedronDesign_shadowNormSq_all_pure⟩
  rcases (minimax_pure_shadowNorm_ge_three_halves_unrestricted E (lsShadow E hic)
    (lsShadow_isDualFrame E hic)).2 with ⟨m, hm⟩
  have hle := hB (octahedronDesign.dir m) (octahedronDesign.unit m)
  exact hm.trans (by simpa [dualShadowNormSq, dualMomentOp, lsShadowNormSq, lsMomentOp,
    pauliEigenProj] using hle)

/-- **Appendix H equal-trace Bloch covariance bound (Eqs. (H5) & (H11)–(H13))**:
For any uniform-trace qubit POVM `E_k = (1/N)(I + r_k · σ)` (`‖r_k‖² ≤ 1`), the `3 × 3` Bloch
covariance matrix `H_{ij} = (1/N) ∑_k r_{k,i} r_{k,j}` satisfies `Tr(H) ≤ 1`; and for any positive
eigenvalues `λ_1, λ_2, λ_3 > 0` with `∑ λ_i ≤ 1`, `(9 + ∑ λ_i⁻¹) / 12 ≥ 3 / 2` (with equality iff
`λ_1 = λ_2 = λ_3 = 1/3`, as attained by spherical 2-designs including the octahedron). -/
theorem appendixH_bloch_covariance_trace_and_harmonic_bound {N : ℕ} (hN : 0 < N)
    (r : Fin N → Fin 3 → ℝ) (hr : ∀ k, (∑ i : Fin 3, r k i ^ 2) ≤ 1) :
    let H : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (1 / (N : ℝ)) * ∑ k : Fin N, r k i * r k j
    H.trace ≤ 1 ∧
    ∀ lam : Fin 3 → ℝ, (∀ i, 0 < lam i) → (∑ i : Fin 3, lam i) ≤ 1 →
      (3 / 2 : ℝ) ≤ (9 + ∑ i : Fin 3, (lam i)⁻¹) / 12 := by
  intro H
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_⟩
  · have htr : H.trace = (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin 3, r k i ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, H]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [htr]
    have hsum : (∑ k : Fin N, ∑ i : Fin 3, r k i ^ 2) ≤ (N : ℝ) := by
      calc (∑ k : Fin N, ∑ i : Fin 3, r k i ^ 2)
          ≤ ∑ _k : Fin N, (1 : ℝ) := Finset.sum_le_sum fun k _ => hr k
        _ = (N : ℝ) := by simp
    calc (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin 3, r k i ^ 2
        ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hN_pos.ne']
  · intro lam hpos hsum
    -- Cauchy-Schwarz: `9 ≤ (∑ lam_i)(∑ lam_i⁻¹) ≤ 1 * (∑ lam_i⁻¹)`
    have hcs : (9 : ℝ) ≤ (∑ i : Fin 3, lam i) * (∑ i : Fin 3, (lam i)⁻¹) := by
      have hdiff : (∑ i : Fin 3, lam i) * (∑ i : Fin 3, (lam i)⁻¹) - 9 =
          (lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) +
          (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) +
          (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) := by
        simp only [Fin.sum_univ_three]
        field_simp [(hpos 0).ne', (hpos 1).ne', (hpos 2).ne']
        ring
      have hnn : 0 ≤ (lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) +
          (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) +
          (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) := by
        have h01 : 0 ≤ (lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) :=
          div_nonneg (sq_nonneg _) (mul_pos (hpos 0) (hpos 1)).le
        have h02 : 0 ≤ (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) :=
          div_nonneg (sq_nonneg _) (mul_pos (hpos 0) (hpos 2)).le
        have h12 : 0 ≤ (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) :=
          div_nonneg (sq_nonneg _) (mul_pos (hpos 1) (hpos 2)).le
        linarith
      linarith
    have hinv_nn : 0 ≤ ∑ i : Fin 3, (lam i)⁻¹ :=
      Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hpos i).le
    have hinv_ge9 : (9 : ℝ) ≤ ∑ i : Fin 3, (lam i)⁻¹ :=
      hcs.trans (by nlinarith)
    linarith

/-! ### Machine-Checked Erratum `e003`: Refutation of Appendix H Footnote [16] Virtual Effect-Splitting -/

/-- Traces of `splitOctaPOVM`: effect `0` (`E_{+x}`) of the octahedron split into two identical
halves `E_0 / 2` (`k = 0, 1`), leaving the other 5 effects unchanged. -/
def splitOctaC : Fin 7 → ℝ
  | 0 => 1 / 6
  | 1 => 1 / 6
  | 2 => 1 / 3
  | 3 => 1 / 3
  | 4 => 1 / 3
  | 5 => 1 / 3
  | 6 => 1 / 3

/-- Bloch vectors of `splitOctaPOVM`. -/
def splitOctaV : Fin 7 → Fin 3 → ℝ
  | 0 => ![1 / 6, 0, 0]
  | 1 => ![1 / 6, 0, 0]
  | 2 => ![-(1 / 3), 0, 0]
  | 3 => ![0, 1 / 3, 0]
  | 4 => ![0, -(1 / 3), 0]
  | 5 => ![0, 0, 1 / 3]
  | 6 => ![0, 0, -(1 / 3)]

/-- 7-outcome qubit POVM obtained by applying Footnote [16]'s virtual splitting `E_0 ↦ (E_0/2, E_0/2)`
to the 6-outcome octahedron POVM. -/
def splitOctaPOVM : FinitePOVM (Fin 7) 2 :=
  mkQubitBlochPOVM splitOctaC splitOctaV
    (fun k => by fin_cases k <;> norm_num [splitOctaC])
    (fun k => by fin_cases k <;> norm_num [splitOctaC, splitOctaV, Fin.sum_univ_three])
    (by norm_num [splitOctaC, Fin.sum_univ_seven])
    (fun i => by fin_cases i <;> norm_num [splitOctaV, Fin.sum_univ_seven])

/-- **Erratum `e003` Witness 1 (Appendix H Footnote [16], p. 10 & p. 12 Ref. [16])**:
Splitting effect `E_{+x}` of the octahedron POVM into two identical halves `(E_{+x}/2, E_{+x}/2)`
does NOT preserve the least-squares frame operator, shadow estimators, or shadow norms:
- `‖P_{+x}‖_{split}² = 9 / 8 ≠ 3 / 2 = ‖P_{+x}‖_{oct}²`;
- `‖P_{-x}‖_{split}² = 57 / 32 > 3 / 2 = ‖P_{-x}‖_{oct}²`! -/
theorem erratum_e003_split_octahedron_changes_norm :
    effectVector splitOctaPOVM 0 + effectVector splitOctaPOVM 1 =
      effectVector octahedronDesign.toPOVM 0 ∧
    ∃ hic : IsICPOVM splitOctaPOVM,
      lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 0) = 9 / 8 ∧
      lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 1) = 57 / 32 ∧
      lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 0) ≠
        lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1 (pauliEigenProj 0) ∧
      lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1 (pauliEigenProj 1) <
        lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 1) := by
  have hmerge : effectVector splitOctaPOVM 0 + effectVector splitOctaPOVM 1 =
      effectVector octahedronDesign.toPOVM 0 := by
    rw [splitOctaPOVM, mkQubitBlochPOVM_effectVector, mkQubitBlochPOVM_effectVector,
      BlochSpherical2Design.toPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm_add]
    congr 1
    · norm_num [splitOctaC]
    · funext i; fin_cases i <;> norm_num [splitOctaV, octahedronDesign]
  have hframe (t : ℝ) (v : Fin 3 → ℝ) :
      lsFrameOp splitOctaPOVM (qubitBlochHerm t v) =
        qubitBlochHerm ((11 / 36 : ℝ) * t - (1 / 36 : ℝ) * v 0)
          ![-(1 / 36 : ℝ) * t + (1 / 12 : ℝ) * v 0, (1 / 9 : ℝ) * v 1, (1 / 9 : ℝ) * v 2] := by
    rw [lsFrameOp_apply]
    have heff (k : Fin 7) : effectVector splitOctaPOVM k = qubitBlochHerm (splitOctaC k) (splitOctaV k) :=
      mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
    simp_rw [heff]
    rw [qubitBlochHerm_sum]
    congr 1
    · simp only [qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three, splitOctaC, splitOctaV]
      simp; ring
    · funext a
      fin_cases a <;>
        (simp only [qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three, splitOctaC, splitOctaV];
          simp; ring)
  have hic : IsICPOVM splitOctaPOVM := by
    rw [isICPOVM_iff_lsFrameOp_injective]
    intro X Y hXY
    rw [qubit_bloch_decomp X, qubit_bloch_decomp Y] at hXY ⊢
    rw [hframe, hframe] at hXY
    set t1 := X.trace; set t2 := Y.trace
    set v1 : Fin 3 → ℝ := ![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
      (X.mat 0 0 - X.mat 1 1).re]
    set v2 : Fin 3 → ℝ := ![(Y.mat 0 1 + Y.mat 1 0).re, (Complex.I * (Y.mat 0 1 - Y.mat 1 0)).re,
      (Y.mat 0 0 - Y.mat 1 1).re]
    have htr := congr_arg HermitianMat.trace hXY
    rw [qubitBlochHerm_trace, qubitBlochHerm_trace] at htr
    have hbi (a : Fin 3) :
        (![-(1 / 36 : ℝ) * t1 + (1 / 12 : ℝ) * v1 0, (1 / 9 : ℝ) * v1 1, (1 / 9 : ℝ) * v1 2] : Fin 3 → ℝ) a =
        (![-(1 / 36 : ℝ) * t2 + (1 / 12 : ℝ) * v2 0, (1 / 9 : ℝ) * v2 1, (1 / 9 : ℝ) * v2 2] : Fin 3 → ℝ) a := by
      let ea : Fin 3 → ℝ := fun j => if j = a then 1 else 0
      have hin := congr_arg (fun Z => ⟪qubitBlochHerm 0 ea, Z⟫_ℝ) hXY
      rw [qubitBlochHerm_inner, qubitBlochHerm_inner] at hin
      simp only [zero_mul, zero_add, ea, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at hin
      linarith
    have h0 := hbi 0; have h1 := hbi 1; have h2 := hbi 2
    simp at h0 h1 h2
    have hteq : t1 = t2 := by linarith
    have hv0 : v1 0 = v2 0 := by linarith
    have hv1 : v1 1 = v2 1 := by linarith
    have hv2 : v1 2 = v2 2 := by linarith
    have hveq : v1 = v2 := by funext a; fin_cases a <;> assumption
    rw [hteq, hveq]
  -- Explicit least-squares shadows of `splitOctaPOVM`
  let shC : Fin 7 → ℝ := ![3 / 4, 3 / 4, 3 / 4, 9 / 8, 9 / 8, 9 / 8, 9 / 8]
  let shV : Fin 7 → Fin 3 → ℝ
    | 0 => ![9 / 4, 0, 0]
    | 1 => ![9 / 4, 0, 0]
    | 2 => ![-(15 / 4), 0, 0]
    | 3 => ![3 / 8, 3, 0]
    | 4 => ![3 / 8, -3, 0]
    | 5 => ![3 / 8, 0, 3]
    | 6 => ![3 / 8, 0, -3]
  have hshad (k : Fin 7) : lsShadow splitOctaPOVM hic k = qubitBlochHerm (shC k) (shV k) := by
    apply (isICPOVM_iff_lsFrameOp_injective splitOctaPOVM).mp hic
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, hframe,
      show effectVector splitOctaPOVM k = qubitBlochHerm (splitOctaC k) (splitOctaV k) from
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k]
    congr 1
    · fin_cases k <;> norm_num [splitOctaC, shC, shV]
    · funext a; fin_cases k <;> fin_cases a <;> norm_num [splitOctaV, shC, shV]
  have hnorm_px : lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 0) = 9 / 8 := by
    have hmom : lsMomentOp splitOctaPOVM hic (pauliEigenProj 0) = qubitBlochHerm (9 / 4) ![0, 0, 0] := by
      rw [lsMomentOp]
      have heff (k : Fin 7) : effectVector splitOctaPOVM k = qubitBlochHerm (splitOctaC k) (splitOctaV k) :=
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
      simp_rw [heff]
      rw [qubitBlochHerm_sum]
      simp_rw [hshad]
      congr 1
      · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
          octahedronDesign, splitOctaC, shC, shV]; norm_num
      · funext a; fin_cases a
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
            octahedronDesign, splitOctaV, shC, shV]; norm_num
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
            octahedronDesign, splitOctaV, shC, shV]
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
            octahedronDesign, splitOctaV, shC, shV]
    rw [lsShadowNormSq, hmom, largestEigenvalue_qubitBlochHerm]
    norm_num [Fin.sum_univ_three]
  have hnorm_mx : lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 1) = 57 / 32 := by
    have hmom : lsMomentOp splitOctaPOVM hic (pauliEigenProj 1) =
        qubitBlochHerm (33 / 16) ![-(3 / 2), 0, 0] := by
      rw [lsMomentOp]
      have heff (k : Fin 7) : effectVector splitOctaPOVM k = qubitBlochHerm (splitOctaC k) (splitOctaV k) :=
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
      simp_rw [heff]
      rw [qubitBlochHerm_sum]
      simp_rw [hshad]
      congr 1
      · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
          octahedronDesign, splitOctaC, shC, shV]; norm_num
      · funext a; fin_cases a
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
            octahedronDesign, splitOctaV, shC, shV]; norm_num
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
            octahedronDesign, splitOctaV, shC, shV]
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_seven, Fin.sum_univ_three,
            octahedronDesign, splitOctaV, shC, shV]
    rw [lsShadowNormSq, hmom, largestEigenvalue_qubitBlochHerm]
    have hsq : (∑ i : Fin 3, (![-(3 / 2 : ℝ), 0, 0] : Fin 3 → ℝ) i ^ 2) = (3 / 2 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_three]
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hoct0 := octahedronDesign_shadowNormSq_all_pure (octahedronDesign.dir 0) (octahedronDesign.unit 0)
  have hoct1 := octahedronDesign_shadowNormSq_all_pure (octahedronDesign.dir 1) (octahedronDesign.unit 1)
  refine ⟨hmerge, hic, hnorm_px, hnorm_mx, ?_, ?_⟩
  · change lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 0) ≠
      lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 (octahedronDesign.dir 0))
    rw [hnorm_px, hoct0]; norm_num
  · change lsShadowNormSq octahedronDesign.toPOVM octahedronDesign.lsFrameOp_and_shadow.2.1
        (qubitBlochHerm 1 (octahedronDesign.dir 1)) <
      lsShadowNormSq splitOctaPOVM hic (pauliEigenProj 1)
    rw [hnorm_mx, hoct1]; norm_num

/-- Outcome index type for the 20-effect equal-trace (`1/10`) splitting of `biasedOctaPOVM`:
4 copies of `E_{±z}/4`, 3 copies of `E_{±x}/3`, 3 copies of `E_{±y}/3`. -/
abbrev SplitBiasedIdx := (Fin 4 × Bool) ⊕ ((Fin 3 × Bool) ⊕ (Fin 3 × Bool))

/-- Bloch vectors of the 20 equal-trace (`1/10`) split effects of `biasedOctaPOVM`. -/
def splitBiasedV : SplitBiasedIdx → Fin 3 → ℝ
  | Sum.inl (_, true) => ![0, 0, 1 / 10]
  | Sum.inl (_, false) => ![0, 0, -(1 / 10)]
  | Sum.inr (Sum.inl (_, true)) => ![1 / 10, 0, 0]
  | Sum.inr (Sum.inl (_, false)) => ![-(1 / 10), 0, 0]
  | Sum.inr (Sum.inr (_, true)) => ![0, 1 / 10, 0]
  | Sum.inr (Sum.inr (_, false)) => ![0, -(1 / 10), 0]

/-- 20-outcome equal-trace (`Tr = 1/10`) POVM obtained from `biasedOctaPOVM` (`w_z = 2/5`,
`w_x = w_y = 3/10`) by Footnote [16]'s virtual effect-splitting recipe (`N_z = 4`, `N_x = N_y = 3`). -/
def splitBiasedOctaPOVM : FinitePOVM SplitBiasedIdx 2 :=
  mkQubitBlochPOVM (fun _ => 1 / 10) splitBiasedV
    (fun _ => by norm_num)
    (fun k => by
      rcases k with ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ <;> cases b <;>
        norm_num [splitBiasedV, Fin.sum_univ_three])
    (by simp; norm_num)
    (fun i => by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
      fin_cases i <;> simp [splitBiasedV])

/-- **Erratum `e003` Witness 2 (Appendix H Footnote [16], rational unequal-trace splitting)**:
Splitting the rational unequal-trace POVM `biasedOctaPOVM` (`Tr = 2/5` on `±z`, `3/10` on `±x, ±y`)
into 20 equal-trace (`1/10`) copies strictly alters the least-squares shadow norms on BOTH `P_{+z}`
and `P_{+x}`:
- Original `biasedOctaPOVM`: `‖P_{+z}‖² = 3395 / 2312`, `‖P_{+x}‖² = 5305 / 3468`;
- Split `splitBiasedOctaPOVM`: `‖P_{+z}‖² = 11 / 8 ≠ 3395 / 2312`, `‖P_{+x}‖² = 19 / 12 > 5305 / 3468`! -/
theorem erratum_e003_split_biased_octahedron_not_equivalent :
    (Fintype.card SplitBiasedIdx = 20) ∧
    (∀ k : SplitBiasedIdx, (effectVector splitBiasedOctaPOVM k).trace = 1 / 10) ∧
    (∃ (hicB : IsICPOVM biasedOctaPOVM) (hicS : IsICPOVM splitBiasedOctaPOVM),
      lsShadowNormSq biasedOctaPOVM hicB (pauliEigenProj 4) = 3395 / 2312 ∧
      lsShadowNormSq biasedOctaPOVM hicB (pauliEigenProj 0) = 5305 / 3468 ∧
      lsShadowNormSq splitBiasedOctaPOVM hicS (pauliEigenProj 4) = 11 / 8 ∧
      lsShadowNormSq splitBiasedOctaPOVM hicS (pauliEigenProj 0) = 19 / 12 ∧
      lsShadowNormSq biasedOctaPOVM hicB (pauliEigenProj 4) ≠
        lsShadowNormSq splitBiasedOctaPOVM hicS (pauliEigenProj 4) ∧
      lsShadowNormSq biasedOctaPOVM hicB (pauliEigenProj 0) <
        lsShadowNormSq splitBiasedOctaPOVM hicS (pauliEigenProj 0)) := by
  have hunifS (k : SplitBiasedIdx) : (effectVector splitBiasedOctaPOVM k).trace = 1 / 10 := by
    rw [splitBiasedOctaPOVM, mkQubitBlochPOVM_effectVector, qubitBlochHerm_trace]
  -- Frame operator & IC of `biasedOctaPOVM`
  have hframeB (t : ℝ) (v : Fin 3 → ℝ) :
      lsFrameOp biasedOctaPOVM (qubitBlochHerm t v) =
        qubitBlochHerm ((17 / 50 : ℝ) * t) ![(9 / 100 : ℝ) * v 0, (9 / 100 : ℝ) * v 1, (4 / 25 : ℝ) * v 2] := by
    rw [lsFrameOp_apply]
    have heff (k : Fin 6) : effectVector biasedOctaPOVM k = qubitBlochHerm (biasedOctaC k) (biasedOctaV k) :=
      mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
    simp_rw [heff]
    rw [qubitBlochHerm_sum]
    congr 1
    · simp only [qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three, biasedOctaC, biasedOctaV]
      simp; ring
    · funext a; fin_cases a <;>
        (simp only [qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three, biasedOctaC, biasedOctaV];
          simp; ring)
  have hicB : IsICPOVM biasedOctaPOVM := by
    rw [isICPOVM_iff_lsFrameOp_injective]
    intro X Y hXY
    rw [qubit_bloch_decomp X, qubit_bloch_decomp Y] at hXY ⊢
    rw [hframeB, hframeB] at hXY
    have htr := congr_arg HermitianMat.trace hXY
    rw [qubitBlochHerm_trace, qubitBlochHerm_trace] at htr
    have hteq : X.trace = Y.trace := by linarith
    have hveq : (![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
        (X.mat 0 0 - X.mat 1 1).re] : Fin 3 → ℝ) =
      ![(Y.mat 0 1 + Y.mat 1 0).re, (Complex.I * (Y.mat 0 1 - Y.mat 1 0)).re,
        (Y.mat 0 0 - Y.mat 1 1).re] := by
      funext a
      let ea : Fin 3 → ℝ := fun j => if j = a then 1 else 0
      have hin := congr_arg (fun Z => ⟪qubitBlochHerm 0 ea, Z⟫_ℝ) hXY
      rw [qubitBlochHerm_inner, qubitBlochHerm_inner] at hin
      simp only [zero_mul, zero_add, ea, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at hin
      fin_cases a <;> simp at hin ⊢ <;> linarith
    rw [hteq, hveq]
  let shBC : Fin 6 → ℝ := ![20 / 17, 20 / 17, 15 / 17, 15 / 17, 15 / 17, 15 / 17]
  let shBV : Fin 6 → Fin 3 → ℝ
    | 0 => ![0, 0, 5 / 2]
    | 1 => ![0, 0, -(5 / 2)]
    | 2 => ![10 / 3, 0, 0]
    | 3 => ![-(10 / 3), 0, 0]
    | 4 => ![0, 10 / 3, 0]
    | 5 => ![0, -(10 / 3), 0]
  have hshadB (k : Fin 6) : lsShadow biasedOctaPOVM hicB k = qubitBlochHerm (shBC k) (shBV k) := by
    apply (isICPOVM_iff_lsFrameOp_injective biasedOctaPOVM).mp hicB
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, hframeB,
      show effectVector biasedOctaPOVM k = qubitBlochHerm (biasedOctaC k) (biasedOctaV k) from
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k]
    congr 1
    · fin_cases k <;> norm_num [biasedOctaC, shBC]
    · funext a; fin_cases k <;> fin_cases a <;> norm_num [biasedOctaV, shBV]
  have hBz : lsShadowNormSq biasedOctaPOVM hicB (pauliEigenProj 4) = 3395 / 2312 := by
    have hmom : lsMomentOp biasedOctaPOVM hicB (pauliEigenProj 4) =
        qubitBlochHerm (2035 / 1156) ![0, 0, 20 / 17] := by
      rw [lsMomentOp]
      have heff (k : Fin 6) : effectVector biasedOctaPOVM k = qubitBlochHerm (biasedOctaC k) (biasedOctaV k) :=
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
      simp_rw [heff]
      rw [qubitBlochHerm_sum]
      simp_rw [hshadB]
      congr 1
      · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
          octahedronDesign, biasedOctaC, shBC, shBV]; norm_num
      · funext a; fin_cases a
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
            octahedronDesign, biasedOctaV, shBC, shBV]
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
            octahedronDesign, biasedOctaV, shBC, shBV]
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
            octahedronDesign, biasedOctaV, shBC, shBV]; norm_num
    rw [lsShadowNormSq, hmom, largestEigenvalue_qubitBlochHerm]
    have hsq : (∑ i : Fin 3, (![0, 0, (20 / 17 : ℝ)] : Fin 3 → ℝ) i ^ 2) = (20 / 17 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_three]
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hBx : lsShadowNormSq biasedOctaPOVM hicB (pauliEigenProj 0) = 5305 / 3468 := by
    have hmom : lsMomentOp biasedOctaPOVM hicB (pauliEigenProj 0) =
        qubitBlochHerm (3775 / 1734) ![15 / 17, 0, 0] := by
      rw [lsMomentOp]
      have heff (k : Fin 6) : effectVector biasedOctaPOVM k = qubitBlochHerm (biasedOctaC k) (biasedOctaV k) :=
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
      simp_rw [heff]
      rw [qubitBlochHerm_sum]
      simp_rw [hshadB]
      congr 1
      · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
          octahedronDesign, biasedOctaC, shBC, shBV]; norm_num
      · funext a; fin_cases a
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
            octahedronDesign, biasedOctaV, shBC, shBV]; norm_num
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
            octahedronDesign, biasedOctaV, shBC, shBV]
        · simp [pauliEigenProj, qubitBlochHerm_inner, Fin.sum_univ_six, Fin.sum_univ_three,
            octahedronDesign, biasedOctaV, shBC, shBV]
    rw [lsShadowNormSq, hmom, largestEigenvalue_qubitBlochHerm]
    have hsq : (∑ i : Fin 3, (![(15 / 17 : ℝ), 0, 0] : Fin 3 → ℝ) i ^ 2) = (15 / 17 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_three]
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  -- Frame operator & IC of `splitBiasedOctaPOVM`
  have hframeS (t : ℝ) (v : Fin 3 → ℝ) :
      lsFrameOp splitBiasedOctaPOVM (qubitBlochHerm t v) =
        qubitBlochHerm ((1 / 10 : ℝ) * t) ![(3 / 100 : ℝ) * v 0, (3 / 100 : ℝ) * v 1, (1 / 25 : ℝ) * v 2] := by
    rw [lsFrameOp_apply]
    have heff (k : SplitBiasedIdx) :
        effectVector splitBiasedOctaPOVM k = qubitBlochHerm (1 / 10) (splitBiasedV k) :=
      mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
    simp_rw [heff]
    rw [qubitBlochHerm_sum]
    congr 1
    · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
        qubitBlochHerm_inner, Fin.sum_univ_three, splitBiasedV]
      simp; ring
    · funext a; fin_cases a <;>
        (simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
          qubitBlochHerm_inner, Fin.sum_univ_three, splitBiasedV]; simp; ring)
  have hicS : IsICPOVM splitBiasedOctaPOVM := by
    rw [isICPOVM_iff_lsFrameOp_injective]
    intro X Y hXY
    rw [qubit_bloch_decomp X, qubit_bloch_decomp Y] at hXY ⊢
    rw [hframeS, hframeS] at hXY
    have htr := congr_arg HermitianMat.trace hXY
    rw [qubitBlochHerm_trace, qubitBlochHerm_trace] at htr
    have hteq : X.trace = Y.trace := by linarith
    have hveq : (![(X.mat 0 1 + X.mat 1 0).re, (Complex.I * (X.mat 0 1 - X.mat 1 0)).re,
        (X.mat 0 0 - X.mat 1 1).re] : Fin 3 → ℝ) =
      ![(Y.mat 0 1 + Y.mat 1 0).re, (Complex.I * (Y.mat 0 1 - Y.mat 1 0)).re,
        (Y.mat 0 0 - Y.mat 1 1).re] := by
      funext a
      let ea : Fin 3 → ℝ := fun j => if j = a then 1 else 0
      have hin := congr_arg (fun Z => ⟪qubitBlochHerm 0 ea, Z⟫_ℝ) hXY
      rw [qubitBlochHerm_inner, qubitBlochHerm_inner] at hin
      simp only [zero_mul, zero_add, ea, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at hin
      fin_cases a <;> simp at hin ⊢ <;> linarith
    rw [hteq, hveq]
  let shSV : SplitBiasedIdx → Fin 3 → ℝ
    | Sum.inl (_, true) => ![0, 0, 5 / 2]
    | Sum.inl (_, false) => ![0, 0, -(5 / 2)]
    | Sum.inr (Sum.inl (_, true)) => ![10 / 3, 0, 0]
    | Sum.inr (Sum.inl (_, false)) => ![-(10 / 3), 0, 0]
    | Sum.inr (Sum.inr (_, true)) => ![0, 10 / 3, 0]
    | Sum.inr (Sum.inr (_, false)) => ![0, -(10 / 3), 0]
  have hshadS (k : SplitBiasedIdx) : lsShadow splitBiasedOctaPOVM hicS k = qubitBlochHerm 1 (shSV k) := by
    apply (isICPOVM_iff_lsFrameOp_injective splitBiasedOctaPOVM).mp hicS
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv, hframeS,
      show effectVector splitBiasedOctaPOVM k = qubitBlochHerm (1 / 10) (splitBiasedV k) from
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k]
    congr 1
    · norm_num
    · funext a
      rcases k with ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ <;> cases b <;> fin_cases a <;>
        norm_num [splitBiasedV, shSV]
  have hSz : lsShadowNormSq splitBiasedOctaPOVM hicS (pauliEigenProj 4) = 11 / 8 := by
    have hmom : lsMomentOp splitBiasedOctaPOVM hicS (pauliEigenProj 4) =
        qubitBlochHerm (7 / 4) ![0, 0, 1] := by
      rw [lsMomentOp]
      have heff (k : SplitBiasedIdx) :
          effectVector splitBiasedOctaPOVM k = qubitBlochHerm (1 / 10) (splitBiasedV k) :=
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
      simp_rw [heff]
      rw [qubitBlochHerm_sum]
      simp_rw [hshadS]
      congr 1
      · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
          qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, shSV]; norm_num
      · funext a; fin_cases a
        · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
            qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, splitBiasedV, shSV]
        · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
            qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, splitBiasedV, shSV]
        · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
            qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, splitBiasedV, shSV]; norm_num
    rw [lsShadowNormSq, hmom, largestEigenvalue_qubitBlochHerm]
    norm_num [Fin.sum_univ_three]
  have hSx : lsShadowNormSq splitBiasedOctaPOVM hicS (pauliEigenProj 0) = 19 / 12 := by
    have hmom : lsMomentOp splitBiasedOctaPOVM hicS (pauliEigenProj 0) =
        qubitBlochHerm (13 / 6) ![1, 0, 0] := by
      rw [lsMomentOp]
      have heff (k : SplitBiasedIdx) :
          effectVector splitBiasedOctaPOVM k = qubitBlochHerm (1 / 10) (splitBiasedV k) :=
        mkQubitBlochPOVM_effectVector _ _ _ _ _ _ k
      simp_rw [heff]
      rw [qubitBlochHerm_sum]
      simp_rw [hshadS]
      congr 1
      · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
          qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, shSV]; norm_num
      · funext a; fin_cases a
        · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
            qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, splitBiasedV, shSV]; norm_num
        · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
            qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, splitBiasedV, shSV]
        · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pauliEigenProj,
            qubitBlochHerm_inner, Fin.sum_univ_three, octahedronDesign, splitBiasedV, shSV]
    rw [lsShadowNormSq, hmom, largestEigenvalue_qubitBlochHerm]
    norm_num [Fin.sum_univ_three]
  refine ⟨by decide, hunifS, hicB, hicS, hBz, hBx, hSz, hSx, ?_, ?_⟩
  · rw [hBz, hSz]; norm_num
  · rw [hBx, hSx]; norm_num

end QatlibClassicalShadows.Papers.GenMeasShad22.NoiseAndOctahedronOptimality
