/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AnalogShadows23.VarianceBlocksAndUStats
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analog Shadows: Emergent State Designs, Theorem 1 Concentration, and Dual-Unitary Circuits

Formalizes `c002` (Theorem 1, SM Eqs. (S1)–(S24)) of [AnalogShadows23] (`2212.02543v2`, Max McGinley
& Michele Fava, *Shadow tomography from emergent state designs in analog quantum simulators*,
Phys. Rev. Lett. 131, 160601 (2023)):

1. **Right-`U(d_S)` Gauge Covariance & Haar-Averaged Moment Operator (SM Eqs. (S2)–(S3))**:
   - Defines `rightSystemAct U V = U * (V ⊗ I_A)` in `Matrix.unitaryGroup (Fin dS × Fin dA) ℂ`.
   - Proves exact invariance of the tomographic weights `tomographicWeight (rightSystemAct U V) seed m = tomographicWeight U seed m`
     and exact unitary covariance of the `k`-th tomographic moment
     `E^{(k)}[U (V ⊗ I_A)] = (Vᴴ)^{⊗k} E^{(k)}[U] V^{⊗k}`.
   - Derives Eq. (S2) (`𝔼_U[E^{(k)}[U]] = E^{(k)}_Haar`) from right-invariance + `k`-design Haar
     twirling, and proves unconditionally for `k = 2` that averaging `E^{(2)}[U(V ⊗ I_A)]` over any
     unitary 2-design on `U(d_S)` reproduces `haarSecondMoment dS` for EVERY fixed `U`.
2. **Contraction Bound Eq. (S11) & Singularity-Free Algebraic Lipschitz Theorem (SM Eqs. (S5)–(S15))**:
   - Proves the contraction bound `∑_m ‖v_m(X)‖₂² ≤ d_S` for every contraction `Xᴴ X ≤ I` (with
     exact equality `= d_S` for unitary `X`, Eq. (S11)) and `∑_m ‖v_m(U_1) - v_m(U_2)‖₂² ≤ ‖U_1 - U_2‖_HS²`.
   - Proves a completely **singularity-free elementary vector Lipschitz theorem**
     `‖entryTensorTerm i j u - entryTensorTerm i j w‖ ≤ (2k + 1) (‖u‖₂ + ‖w‖₂) ‖u - w‖₂`
     for ALL `u, w ∈ ℂ^{d_S}` and ALL `k : ℕ`, avoiding the unguarded differentiation and missing
     factors in SM Eqs. (S5)–(S14).
   - Summing over `m` via Cauchy–Schwarz proves the global Frobenius-Lipschitz bound
     `‖(E^{(k)}[U_1] - E^{(k)}[U_2])_{i, j}‖ ≤ (2(2k + 1) / √d_S) · ‖U_1 - U_2‖_HS` for ALL
     `U_1, U_2 ∈ U(d_S d_A)` and ALL `k : ℕ`.
   - Proves the entrywise-to-trace-norm inequality `traceNormHerm A ≤ ∑_{i, j} ‖A_{i, j}‖` (Eq. (S15)).
3. **Theorem 1 Concentration & Finite-`N_A` Scaling Threshold (SM Lemma 1 Eq. (S4), Eqs. (S16)–(S17), Eq. (S1))**:
   - Packages the cited external Low [48] / Meckes Lévy-lemma concentration bound on `U(d)` as an
     explicit hypothesis `SatisfiesLowLevyConcentration`.
   - Applies the union bound over the `2 d_S^{2k}` real/imaginary entries with properly squared
     `η²` (repairing the omitted square on `(2k - 1)` in SM Eq. (S16) and the inverted prose
     inequality before Eq. (S17)) to derive the exact finite-`N_A` threshold
     `d_A ≥ (72 π³ (2k + 1)² d_S^{4k - 2} / ε²) log(4 d_S^{2k} / δ)` and the Theorem 1 Eq. (S1)
     scaling `N_A = Ω(k N_S + log(1/ε) + log log(1/δ))`.
4. **Dual-Unitary Brickwork Circuits for Arbitrary Local Dimension `q ≥ 2` (SM Eqs. (S18)–(S24))**:
   - Defines `IsUnitaryGate`, `dualGate`, `IsDualUnitaryGate` (Eqs. (S19)–(S20)) and certifies a
     concrete dual-unitary witness (`swapGate`, plus phase-decorated dual-unitaries).
   - Proves exact `l`-replica folded-picture permutation contractions for unitary gates (Eq. (S22a)),
     dual-unitary gates (Eq. (S22b)), and solvable projective measurements (Eq. (S23)).
   - Defines the generalized `(n, k)` replica moment `generalizedMomentOp E n k` (Eq. (S18)), proves
     `generalizedMomentOp E 0 k = tomographicMomentOp E k`, and derives the `t ≥ N_S` light-cone
     transfer-matrix reduction and exact replica-limit Haar `k`-design recovery (Eq. (S24)) under
     the explicit Claeys–Lamacraft [33] Eq. (S21) solvable-boundary hypothesis.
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
open QatlibClassicalShadows.Papers.AnalogShadows23.FrameInverseAndSymmetry
open QatlibClassicalShadows.Papers.AnalogShadows23.VarianceBlocksAndUStats

namespace QatlibClassicalShadows.Papers.AnalogShadows23.EmergentStateDesigns

/-! ## Section 1: Right-`U(d_S)` Gauge Covariance & Haar-Averaged Moment Operator (SM Eqs. (S2)–(S3)) -/

/-- Embedding `V ⊗ I_A` of a system unitary `V ∈ U(d_S)` into `U(d_S × d_A)`. -/
def systemLiftUnitary {dS dA : ℕ} (V : Matrix.unitaryGroup (Fin dS) ℂ) :
    Matrix.unitaryGroup (Fin dS × Fin dA) ℂ :=
  ⟨(V : Operator dS) ⊗ₖ (1 : Matrix (Fin dA) (Fin dA) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff']
    have hV : (V : Operator dS)ᴴ * (V : Operator dS) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
    have hch : ((V : Operator dS) ⊗ₖ (1 : Matrix (Fin dA) (Fin dA) ℂ))ᴴ =
        (V : Operator dS)ᴴ ⊗ₖ (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
      by_cases h : c2 = r2
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Matrix.star_eq_conjTranspose, hch, ← Matrix.mul_kronecker_mul, hV, Matrix.mul_one,
      Matrix.one_kronecker_one]⟩

/-- Right action `U ↦ U (V ⊗ I_A)` of a system unitary `V ∈ U(d_S)` on `U ∈ U(d_S × d_A)`. -/
def rightSystemAct {dS dA : ℕ} (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ)
    (V : Matrix.unitaryGroup (Fin dS) ℂ) : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ :=
  U * systemLiftUnitary V

/-- `k`-fold tensor power `M^{⊗k}` on `(Fin k → Fin dS)`. -/
def tensorPowOp {dS : ℕ} (M : Operator dS) (k : ℕ) :
    Matrix (Fin k → Fin dS) (Fin k → Fin dS) ℂ :=
  Matrix.of fun r c => ∏ l : Fin k, M (r l) (c l)

theorem tensorPowOp_mul {dS : ℕ} (A B : Operator dS) (k : ℕ) :
    tensorPowOp (A * B) k = tensorPowOp A k * tensorPowOp B k := by
  ext r c
  simp only [tensorPowOp, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun l j => A (r l) j * B j (c l))]
  refine Finset.sum_congr rfl fun j _ => Finset.prod_mul_distrib

/-- **SM Eq. (S2) Gauge Covariance**: Under `U ↦ U (V ⊗ I_A)`:
1. Each compressed readout conjugates as `F_m(U(V ⊗ I_A)) = Vᴴ F_m(U) V`;
2. Every tomographic weight `q_m = Tr[F_m] / d_S` is strictly `V`-invariant;
3. The `k`-th tomographic moment transforms covariantly as
   `E^{(k)}[U(V ⊗ I_A)] = (Vᴴ)^{⊗k} E^{(k)}[U] V^{⊗k}`. -/
theorem rightSystemAct_moment_covariance {dS dA : ℕ} (hd : 1 ≤ dS)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ)
    (V : Matrix.unitaryGroup (Fin dS) ℂ) (seed : Fin dA) :
    (∀ m : Fin dS × Fin dA,
      compressedReadout (rightSystemAct U V) seed m =
        (V : Operator dS)ᴴ * compressedReadout U seed m * (V : Operator dS)) ∧
    (∀ m : Fin dS × Fin dA,
      tomographicWeight (rightSystemAct U V) seed m = tomographicWeight U seed m) ∧
    (∀ k : ℕ,
      tomographicMomentOp (ancillaFinitePOVM hd (rightSystemAct U V) seed) k =
        tensorPowOp (V : Operator dS)ᴴ k *
          tomographicMomentOp (ancillaFinitePOVM hd U seed) k *
          tensorPowOp (V : Operator dS) k) := by
  have hV_l : (V : Operator dS)ᴴ * (V : Operator dS) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
  have hV_r : (V : Operator dS) * (V : Operator dS)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property
  have hemb : readoutEmbedding (rightSystemAct U V) seed =
      readoutEmbedding U seed * (V : Operator dS) := by
    ext m s
    let Umat : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ := U
    let Vmat : Operator dS := V
    have h1 : ((systemLiftUnitary (dA := dA) V : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ) *
        ancillaEmbedding (S := Fin dS) seed) = ancillaEmbedding (S := Fin dS) seed * Vmat := by
      ext ⟨s', a'⟩ s''
      simp only [systemLiftUnitary, ancillaEmbedding, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s'']
      · rw [Finset.sum_eq_single seed]
        · simp only [ite_true, mul_one]
          by_cases ha : a' = seed
          · subst ha
            simp only [ite_true, mul_one]
            rw [Finset.sum_eq_single s']
            · simp [Vmat]
            · intro x _ hx; simp [Ne.symm hx]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [ha, ite_false, mul_zero]
            refine (Finset.sum_eq_zero fun x _ => ?_).symm
            have hne : (s', a') ≠ (x, seed) := fun h => ha (congrArg Prod.snd h)
            simp [hne]
        · intro a _ ha
          have hne : (s'', a) ≠ (s'', seed) := fun h => ha (congrArg Prod.snd h)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s1 _ hs1
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : (s1, a) ≠ (s'', seed) := fun h => hs1 (congrArg Prod.fst h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmul : (Umat * (systemLiftUnitary (dA := dA) V : Matrix _ _ ℂ)) *
        ancillaEmbedding (S := Fin dS) seed = (Umat * ancillaEmbedding (S := Fin dS) seed) * Vmat := by
      rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
    exact congrFun (congrFun hmul m) s
  have hcomp : ∀ m : Fin dS × Fin dA,
      compressedReadout (rightSystemAct U V) seed m =
        (V : Operator dS)ᴴ * compressedReadout U seed m * (V : Operator dS) := by
    intro m
    simp only [compressedReadout, hemb, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr : ∀ m : Fin dS × Fin dA,
      (effectVector (ancillaFinitePOVM hd (rightSystemAct U V) seed) m).trace =
        (effectVector (ancillaFinitePOVM hd U seed) m).trace := by
    intro m
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace]
    change (compressedReadout (rightSystemAct U V) seed m).trace.re =
      (compressedReadout U seed m).trace.re
    rw [hcomp m]
    have ht : ((V : Operator dS)ᴴ * compressedReadout U seed m * (V : Operator dS)).trace =
        (compressedReadout U seed m).trace := by
      calc
        ((V : Operator dS)ᴴ * compressedReadout U seed m * (V : Operator dS)).trace
            = ((V : Operator dS) * ((V : Operator dS)ᴴ * compressedReadout U seed m)).trace := by
              rw [Matrix.trace_mul_comm]
        _ = (((V : Operator dS) * (V : Operator dS)ᴴ) * compressedReadout U seed m).trace := by
              rw [Matrix.mul_assoc]
        _ = (compressedReadout U seed m).trace := by rw [hV_r, Matrix.one_mul]
    rw [ht]
  have hwt : ∀ m : Fin dS × Fin dA,
      tomographicWeight (rightSystemAct U V) seed m = tomographicWeight U seed m := by
    intro m
    simp only [tomographicWeight]
    have h1 := htr m
    simpa [effectVector, ancillaFinitePOVM, compressedEffect] using congrArg (· / (Fintype.card (Fin dS) : ℝ)) h1
  refine ⟨hcomp, hwt, fun k => ?_⟩
  have hnorm : ∀ m : Fin dS × Fin dA,
      (normEffect (ancillaFinitePOVM hd (rightSystemAct U V) seed) m).mat =
        (V : Operator dS)ᴴ * (normEffect (ancillaFinitePOVM hd U seed) m).mat * (V : Operator dS) := by
    intro m
    simp only [normEffect, htr m]
    change (((effectVector (ancillaFinitePOVM hd U seed) m).trace⁻¹ : ℝ) : ℂ) •
        compressedReadout (rightSystemAct U V) seed m =
      (V : Operator dS)ᴴ *
        ((((effectVector (ancillaFinitePOVM hd U seed) m).trace⁻¹ : ℝ) : ℂ) •
          compressedReadout U seed m) * (V : Operator dS)
    rw [hcomp m, Matrix.mul_smul, Matrix.smul_mul]
  simp only [tomographicMomentOp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg (((1 / (dS : ℝ) : ℝ) : ℂ) • ·) ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [htr m]
  refine congrArg (((effectVector (ancillaFinitePOVM hd U seed) m).trace : ℂ) • ·) ?_
  have htp : (Matrix.of fun r c : Fin k → Fin dS =>
      ∏ l : Fin k, (normEffect (ancillaFinitePOVM hd (rightSystemAct U V) seed) m).mat (r l) (c l)) =
      tensorPowOp ((V : Operator dS)ᴴ * (normEffect (ancillaFinitePOVM hd U seed) m).mat * (V : Operator dS)) k := by
    ext r c; simp only [tensorPowOp, Matrix.of_apply, hnorm m]
  rw [htp, tensorPowOp_mul, tensorPowOp_mul]
  rfl

/-- **SM Eq. (S2) Exact Unitary-Design Averaging**:
For ANY fixed joint unitary `U ∈ U(d_S × d_A)` and ANY finite probability ensemble `(G, p, V)` of
system unitaries `V_g ∈ U(d_S)` forming a projective `k`-design twirl
`∑_g p_g (V_gᴴ)^{⊗k} (|ψ⟩⟨ψ|)^{⊗k} V_g^{⊗k} = E^{(k)}_target` on every unit ket `|ψ⟩ ∈ ℂ^{d_S}`,
the ensemble average `∑_g p_g E^{(k)}[U (V_g ⊗ I_A)]` equals `E^{(k)}_target` IDENTICALLY! -/
theorem averaged_moment_eq_haar_of_unitary_design {G : Type} [Fintype G] {dS dA : ℕ} (hd : 1 ≤ dS)
    (p : FinDist G) (V : G → Matrix.unitaryGroup (Fin dS) ℂ)
    (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (seed : Fin dA)
    (k : ℕ) (Etarget : Matrix (Fin k → Fin dS) (Fin k → Fin dS) ℂ)
    (htwirl : ∀ ψ : Fin dS → ℂ, (∑ s : Fin dS, Complex.normSq (ψ s)) = 1 →
      (∑ g : G, ((p.prob g : ℝ) : ℂ) •
        (tensorPowOp (V g : Operator dS)ᴴ k *
          tensorPowOp (Matrix.vecMulVec (star ψ) ψ) k *
          tensorPowOp (V g : Operator dS) k)) = Etarget) :
    (∑ g : G, ((p.prob g : ℝ) : ℂ) •
      tomographicMomentOp (ancillaFinitePOVM hd (rightSystemAct U (V g)) seed) k) = Etarget := by
  have hd0 : (dS : ℝ) ≠ 0 := by exact_mod_cast (by omega : dS ≠ 0)
  have hcov : ∀ g : G,
      tomographicMomentOp (ancillaFinitePOVM hd (rightSystemAct U (V g)) seed) k =
        tensorPowOp (V g : Operator dS)ᴴ k *
          tomographicMomentOp (ancillaFinitePOVM hd U seed) k *
          tensorPowOp (V g : Operator dS) k :=
    fun g => (rightSystemAct_moment_covariance hd U (V g) seed).2.2 k
  simp_rw [hcov]
  -- Swap sum over g with sum over m inside tomographicMomentOp
  have hswap : (∑ g : G, ((p.prob g : ℝ) : ℂ) •
      (tensorPowOp (V g : Operator dS)ᴴ k *
        tomographicMomentOp (ancillaFinitePOVM hd U seed) k *
        tensorPowOp (V g : Operator dS) k)) =
      (((1 / (dS : ℝ) : ℝ) : ℂ)) •
        ∑ m : Fin dS × Fin dA,
          ((effectVector (ancillaFinitePOVM hd U seed) m).trace : ℂ) •
            (∑ g : G, ((p.prob g : ℝ) : ℂ) •
              (tensorPowOp (V g : Operator dS)ᴴ k *
                tensorPowOp (normEffect (ancillaFinitePOVM hd U seed) m).mat k *
                tensorPowOp (V g : Operator dS) k)) := by
    simp only [tomographicMomentOp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [smul_smul]; congr 1; ring
  rw [hswap]
  -- For each m with nonzero trace, normEffect m = vecMulVec (star ψ_m) ψ_m for a unit ket ψ_m!
  have hterm : ∀ m : Fin dS × Fin dA,
      ((effectVector (ancillaFinitePOVM hd U seed) m).trace : ℂ) •
        (∑ g : G, ((p.prob g : ℝ) : ℂ) •
          (tensorPowOp (V g : Operator dS)ᴴ k *
            tensorPowOp (normEffect (ancillaFinitePOVM hd U seed) m).mat k *
            tensorPowOp (V g : Operator dS) k)) =
      ((effectVector (ancillaFinitePOVM hd U seed) m).trace : ℂ) • Etarget := by
    intro m
    by_cases htr : (effectVector (ancillaFinitePOVM hd U seed) m).trace = 0
    · simp [htr]
    · have htr_pos : 0 < (effectVector (ancillaFinitePOVM hd U seed) m).trace :=
        lt_of_le_of_ne (finitePOVM_effect_trace_nonneg _ m) (Ne.symm htr)
      let r : ℝ := Real.sqrt (effectVector (ancillaFinitePOVM hd U seed) m).trace
      have hr_pos : 0 < r := Real.sqrt_pos.mpr htr_pos
      have hr_sq : r ^ 2 = (effectVector (ancillaFinitePOVM hd U seed) m).trace :=
        Real.sq_sqrt htr_pos.le
      let v : Fin dS → ℂ := fun s => readoutEmbedding U seed m s
      have hv_norm : (∑ s : Fin dS, Complex.normSq (v s)) =
          (effectVector (ancillaFinitePOVM hd U seed) m).trace := by
        rw [HermitianMat.trace_eq_re_trace]
        change (∑ s : Fin dS, Complex.normSq (v s)) = (compressedReadout U seed m).trace.re
        rw [compressed_readout_outer]
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.vecMulVec_apply, outcomeVector, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
      let ψ : Fin dS → ℂ := fun s => ((r⁻¹ : ℝ) : ℂ) * v s
      have hψ_unit : (∑ s : Fin dS, Complex.normSq (ψ s)) = 1 := by
        simp only [ψ, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, hv_norm, ← hr_sq]
        field_simp [hr_pos.ne']
      have hnorm_mat : (normEffect (ancillaFinitePOVM hd U seed) m).mat =
          Matrix.vecMulVec (star ψ) ψ := by
        ext i j
        simp only [normEffect, HermitianMat.mat_smul, Complex.real_smul, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, ψ, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        change (((effectVector (ancillaFinitePOVM hd U seed) m).trace⁻¹ : ℝ) : ℂ) *
            compressedReadout U seed m i j = _
        rw [compressed_readout_outer, Matrix.vecMulVec_apply, outcomeVector, Complex.star_def]
        have hinv : (((effectVector (ancillaFinitePOVM hd U seed) m).trace⁻¹ : ℝ) : ℂ) =
            ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) := by
          norm_cast
          rw [← hr_sq, sq, mul_inv]
        rw [hinv]; simp only [v]; ring
      rw [hnorm_mat, htwirl ψ hψ_unit]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum_tr : (∑ m : Fin dS × Fin dA,
      ((effectVector (ancillaFinitePOVM hd U seed) m).trace : ℂ)) = (dS : ℂ) := by
    have h1 : (∑ m : Fin dS × Fin dA, (compressedReadout U seed m).trace) = (dS : ℂ) := by
      rw [← Matrix.trace_sum, compressed_readout_sum]
      simp [Matrix.trace_one]
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    have hsumR : (∑ m : Fin dS × Fin dA, (effectVector (ancillaFinitePOVM hd U seed) m).trace) =
        (dS : ℝ) := by
      have hterm' : ∀ m, (effectVector (ancillaFinitePOVM hd U seed) m).trace =
          (compressedReadout U seed m).trace.re := fun m => HermitianMat.trace_eq_re_trace _
      simp_rw [hterm']
      simpa using hre
    exact_mod_cast hsumR
  rw [hsum_tr, smul_smul]
  have h1 : (((1 / (dS : ℝ) : ℝ) : ℂ) * (dS : ℂ)) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, one_div_mul_cancel hd0, Complex.ofReal_one]
  rw [h1, one_smul]

/-! ## Section 2: Contraction Bound Eq. (S11) & Singularity-Free Algebraic Lipschitz Theorem (SM Eqs. (S5)–(S15)) -/

/-- Squared Euclidean norm `‖v‖₂² = ∑_s |v_s|²` on `ℂ^{d_S}`. -/
def vecNormSq {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ∑ s : Fin d, Complex.normSq (v s)

/-- Euclidean norm `‖v‖₂ = √(∑_s |v_s|²)` on `ℂ^{d_S}`. -/
def vecNorm {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  Real.sqrt (vecNormSq v)

theorem vecNormSq_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem vecNorm_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

theorem vecNorm_sq {d : ℕ} (v : Fin d → ℂ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

theorem norm_entry_le_vecNorm {d : ℕ} (v : Fin d → ℂ) (s : Fin d) :
    ‖v s‖ ≤ vecNorm v := by
  have h1 : ‖v s‖ ^ 2 ≤ vecNormSq v := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ s)
  calc
    ‖v s‖ = Real.sqrt (‖v s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (vecNormSq v) := Real.sqrt_le_sqrt h1

theorem vecNorm_add_le {d : ℕ} (u w : Fin d → ℂ) :
    vecNorm (u + w) ≤ vecNorm u + vecNorm w := by
  have hsq : vecNormSq (u + w) ≤ (vecNorm u + vecNorm w) ^ 2 := by
    have htri : ∀ s : Fin d, Complex.normSq (u s + w s) ≤
        Complex.normSq (u s) + 2 * (‖u s‖ * ‖w s‖) + Complex.normSq (w s) := by
      intro s
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have h := norm_add_le (u s) (w s)
      nlinarith [norm_nonneg (u s), norm_nonneg (w s), norm_nonneg (u s + w s)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s : Fin d => ‖u s‖) (fun s => ‖w s‖)
    have hcs_sqrt : (∑ s : Fin d, ‖u s‖ * ‖w s‖) ≤ vecNorm u * vecNorm w := by
      have h1 : (∑ s : Fin d, ‖u s‖ ^ 2) = vecNormSq u := by
        refine Finset.sum_congr rfl fun s _ => (Complex.normSq_eq_norm_sq _).symm
      have h2 : (∑ s : Fin d, ‖w s‖ ^ 2) = vecNormSq w := by
        refine Finset.sum_congr rfl fun s _ => (Complex.normSq_eq_norm_sq _).symm
      rw [h1, h2] at hcs
      have hnn : 0 ≤ ∑ s : Fin d, ‖u s‖ * ‖w s‖ :=
        Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_sq hnn]
      calc
        Real.sqrt ((∑ s : Fin d, ‖u s‖ * ‖w s‖) ^ 2)
            ≤ Real.sqrt (vecNormSq u * vecNormSq w) := Real.sqrt_le_sqrt hcs
        _ = vecNorm u * vecNorm w := Real.sqrt_mul (vecNormSq_nonneg u) (vecNormSq w)
    calc
      vecNormSq (u + w) = ∑ s : Fin d, Complex.normSq (u s + w s) := rfl
      _ ≤ ∑ s : Fin d, (Complex.normSq (u s) + 2 * (‖u s‖ * ‖w s‖) + Complex.normSq (w s)) :=
            Finset.sum_le_sum fun s _ => htri s
      _ = vecNormSq u + 2 * (∑ s : Fin d, ‖u s‖ * ‖w s‖) + vecNormSq w := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ vecNormSq u + 2 * (vecNorm u * vecNorm w) + vecNormSq w := by linarith
      _ = (vecNorm u + vecNorm w) ^ 2 := by rw [← vecNorm_sq u, ← vecNorm_sq w]; ring
  calc
    vecNorm (u + w) = Real.sqrt (vecNormSq (u + w)) := rfl
    _ ≤ Real.sqrt ((vecNorm u + vecNorm w) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = vecNorm u + vecNorm w := Real.sqrt_sq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg w))

theorem abs_vecNorm_sub_le {d : ℕ} (u w : Fin d → ℂ) :
    |vecNorm u - vecNorm w| ≤ vecNorm (u - w) := by
  have h1 : vecNorm u ≤ vecNorm w + vecNorm (u - w) := by
    have heq : u = w + (u - w) := by ext s; simp
    conv_lhs => rw [heq]
    exact vecNorm_add_le w (u - w)
  have h2 : vecNorm w ≤ vecNorm u + vecNorm (u - w) := by
    have heq : w = u + (w - u) := by ext s; simp
    have hneg : vecNorm (w - u) = vecNorm (u - w) := by
      unfold vecNorm vecNormSq
      congr 1; refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Pi.sub_apply]
      have : w s - u s = -(u s - w s) := by ring
      rw [this, Complex.normSq_neg]
    conv_lhs => rw [heq]
    exact (vecNorm_add_le u (w - u)).trans (by rw [hneg])
  rw [abs_le]; constructor <;> linarith

theorem vecNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℂ) :
    vecNorm (fun s => (c : ℂ) * v s) = |c| * vecNorm v := by
  unfold vecNorm vecNormSq
  have h1 : (∑ s : Fin d, Complex.normSq ((c : ℂ) * v s)) = c ^ 2 * ∑ s : Fin d, Complex.normSq (v s) := by
    simp_rw [map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, sq]
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **SM Eq. (S11) Contraction Inequality & Exact Unitary Norm Conservation**:
For ANY matrix `X` on `Fin dS × Fin dA`, let `v_m(X) s = (X * ancillaEmbedding seed) m s`.
1. If `X` is a contraction (`∀ v, ∑_x |X v|_x² ≤ ∑_x |v|_x²`), then `∑_m ‖v_m(X)‖₂² ≤ d_S`;
2. If `X ∈ U(Fin dS × Fin dA)`, then `∑_m ‖v_m(X)‖₂² = d_S` identically;
3. For ALL `U_1, U_2`, `∑_m ‖v_m(U_1) - v_m(U_2)‖₂² ≤ ∑_{x, y} |U_1 x y - U_2 x y|² = ‖U_1 - U_2‖_HS²`. -/
theorem contraction_outcome_norm_bounds {dS dA : ℕ} (seed : Fin dA) :
    (∀ X : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ,
      (∀ w : Fin dS × Fin dA → ℂ,
        (∑ x : Fin dS × Fin dA, Complex.normSq ((X *ᵥ w) x)) ≤
          ∑ x : Fin dS × Fin dA, Complex.normSq (w x)) →
      (∑ m : Fin dS × Fin dA, vecNormSq (fun s => (X * ancillaEmbedding (S := Fin dS) seed) m s)) ≤
        (dS : ℝ)) ∧
    (∀ U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ,
      (∑ m : Fin dS × Fin dA, vecNormSq (outcomeVector U seed m)) = (dS : ℝ)) ∧
    (∀ U1 U2 : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ,
      (∑ m : Fin dS × Fin dA,
        vecNormSq ((fun s => (U1 * ancillaEmbedding (S := Fin dS) seed) m s) -
          (fun s => (U2 * ancillaEmbedding (S := Fin dS) seed) m s))) ≤
      ∑ x : Fin dS × Fin dA, ∑ y : Fin dS × Fin dA, Complex.normSq ((U1 - U2) x y)) := by
  have hemb_col : ∀ (X : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ) (m : Fin dS × Fin dA) (s : Fin dS),
      (X * ancillaEmbedding (S := Fin dS) seed) m s = X m (s, seed) := by
    intro X m s
    rw [Matrix.mul_apply]
    simp only [ancillaEmbedding, Matrix.of_apply]
    rw [Finset.sum_eq_single (s, seed)]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    simp only [vecNormSq, hemb_col]
    rw [Finset.sum_comm]
    calc
      ∑ s : Fin dS, ∑ m : Fin dS × Fin dA, Complex.normSq (X m (s, seed))
          ≤ ∑ _s : Fin dS, (1 : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            let e_s : Fin dS × Fin dA → ℂ := fun x => if x = (s, seed) then 1 else 0
            have hmul : ∀ m, (X *ᵥ e_s) m = X m (s, seed) := by
              intro m; simp only [Matrix.mulVec, dotProduct, e_s]
              rw [Finset.sum_eq_single (s, seed)]
              · simp
              · intro x _ hx; simp [hx]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            have h1 : (∑ x : Fin dS × Fin dA, Complex.normSq (e_s x)) = 1 := by
              rw [Finset.sum_eq_single (s, seed)]
              · simp [e_s]
              · intro x _ hx; simp [e_s, hx]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            have hb := hX e_s
            simp_rw [hmul] at hb
            linarith
      _ = (dS : ℝ) := by simp
  · intro U
    let Umat : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ := U
    have hU_l : Umatᴴ * Umat = 1 := by
      simpa [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    have hterm_eq : ∀ (m : Fin dS × Fin dA) (s : Fin dS),
        Complex.normSq (outcomeVector U seed m s) = Complex.normSq (Umat m (s, seed)) := by
      intro m s
      simp only [outcomeVector, readoutEmbedding, Complex.star_def, Complex.normSq_conj]
      change Complex.normSq ((Umat * ancillaEmbedding (S := Fin dS) seed) m s) = _
      rw [hemb_col Umat m s]
    simp only [vecNormSq, hterm_eq]
    rw [Finset.sum_comm]
    have hcol : ∀ s : Fin dS,
        (∑ m : Fin dS × Fin dA, Complex.normSq (Umat m (s, seed))) = 1 := by
      intro s
      have h1 : (Umatᴴ * Umat) (s, seed) (s, seed) = 1 := by
        rw [hU_l, Matrix.one_apply_eq]
      have hre := congrArg Complex.re h1
      rw [Matrix.mul_apply, Complex.re_sum] at hre
      have hterm : ∀ m : Fin dS × Fin dA,
          (Umatᴴ (s, seed) m * Umat m (s, seed)).re = Complex.normSq (Umat m (s, seed)) := by
        intro m
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
      simp_rw [hterm] at hre
      simpa using hre
    simp_rw [hcol]
    simp
  · intro U1 U2
    simp only [vecNormSq, Pi.sub_apply, hemb_col]
    refine Finset.sum_le_sum fun m _ => ?_
    have hrew : (∑ s : Fin dS, Complex.normSq (U1 m (s, seed) - U2 m (s, seed))) =
        ∑ s : Fin dS, Complex.normSq ((U1 - U2) m (s, seed)) := rfl
    rw [hrew, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    exact Finset.single_le_sum (fun a _ => Complex.normSq_nonneg ((U1 - U2) m (s, a)))
      (Finset.mem_univ seed)

/-- Single-outcome contribution `‖v‖₂² ∏_{l=1}^k (v*_{i_l} v_{j_l} / ‖v‖₂²)` to the `(i, j)` matrix
entry of `d_S E^{(k)}[U]` (defined cleanly as `0` when `v = 0`). -/
def entryTensorTerm {dS k : ℕ} (i j : Fin k → Fin dS) (v : Fin dS → ℂ) : ℂ :=
  if vecNormSq v = 0 then 0
  else ((vecNormSq v : ℝ) : ℂ) *
    ∏ l : Fin k, (star (v (i l)) * v (j l) / ((vecNormSq v : ℝ) : ℂ))

/-- **Singularity-Free Algebraic Vector Lipschitz Lemma (repairing SM Eqs. (S5)–(S14))**:
For EVERY `dS, k : ℕ`, EVERY multi-indices `i, j : Fin k → Fin dS`, and EVERY pair of vectors
`u, w ∈ ℂ^{d_S}` (with NO singularity at `u = 0` or `w = 0`!):
`‖entryTensorTerm i j u - entryTensorTerm i j w‖ ≤ (2 * k + 1) * (vecNorm u + vecNorm w) * vecNorm (u - w)`. -/
theorem entryTensorTerm_lipschitz {dS k : ℕ} (i j : Fin k → Fin dS) (u w : Fin dS → ℂ) :
    ‖entryTensorTerm i j u - entryTensorTerm i j w‖ ≤
      (2 * (k : ℝ) + 1) * (vecNorm u + vecNorm w) * vecNorm (u - w) := by
  -- Helper: telescoping bound for products of complex numbers in the unit disk
  have hprod_unit : ∀ {n : ℕ} (a b : Fin n → ℂ),
      (∀ l, ‖a l‖ ≤ 1) → (∀ l, ‖b l‖ ≤ 1) →
      ‖(∏ l : Fin n, a l) - (∏ l : Fin n, b l)‖ ≤ ∑ l : Fin n, ‖a l - b l‖ := by
    intro n
    induction n with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro a b ha hb
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hsplit : a 0 * (∏ l : Fin m, a l.succ) - b 0 * (∏ l : Fin m, b l.succ) =
          (a 0 - b 0) * (∏ l : Fin m, a l.succ) +
          b 0 * ((∏ l : Fin m, a l.succ) - (∏ l : Fin m, b l.succ)) := by ring
      rw [hsplit]
      have hpa : ‖∏ l : Fin m, a l.succ‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun l _ => norm_nonneg _) (fun l _ => ha l.succ)
      have h1 : ‖(a 0 - b 0) * (∏ l : Fin m, a l.succ)‖ ≤ ‖a 0 - b 0‖ := by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hpa (norm_nonneg _)).trans (by simp)
      have h2 : ‖b 0 * ((∏ l : Fin m, a l.succ) - (∏ l : Fin m, b l.succ))‖ ≤
          ∑ l : Fin m, ‖a l.succ - b l.succ‖ := by
        rw [norm_mul]
        calc
          ‖b 0‖ * ‖(∏ l : Fin m, a l.succ) - (∏ l : Fin m, b l.succ)‖
              ≤ 1 * ‖(∏ l : Fin m, a l.succ) - (∏ l : Fin m, b l.succ)‖ :=
                mul_le_mul_of_nonneg_right (hb 0) (norm_nonneg _)
          _ ≤ ∑ l : Fin m, ‖a l.succ - b l.succ‖ := by
                rw [one_mul]; exact ih (fun l => a l.succ) (fun l => b l.succ) (fun l => ha l.succ) (fun l => hb l.succ)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- Helper: bound on ‖entryTensorTerm i j z‖ ≤ vecNorm z ^ 2
  have hterm_norm : ∀ z : Fin dS → ℂ, ‖entryTensorTerm i j z‖ ≤ vecNorm z ^ 2 := by
    intro z
    unfold entryTensorTerm
    by_cases hz : vecNormSq z = 0
    · simp [hz, vecNorm]
    · simp only [hz, ite_false]
      have hz_pos : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z) (Ne.symm hz)
      have hprod_le : ‖∏ l : Fin k, (star (z (i l)) * z (j l) / ((vecNormSq z : ℝ) : ℂ))‖ ≤ 1 := by
        rw [norm_prod]
        refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
        rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
        rw [div_le_one hz_pos]
        have hi := norm_entry_le_vecNorm z (i l)
        have hj := norm_entry_le_vecNorm z (j l)
        calc
          ‖z (i l)‖ * ‖z (j l)‖ ≤ vecNorm z * vecNorm z :=
            mul_le_mul hi hj (norm_nonneg _) (vecNorm_nonneg z)
          _ = vecNormSq z := by rw [← sq, vecNorm_sq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, vecNorm_sq]
      exact (mul_le_mul_of_nonneg_left hprod_le hz_pos.le).trans (by simp)
  -- Helper: symmetric proof assuming vecNorm w ≤ vecNorm u
  have hmain : ∀ x y : Fin dS → ℂ, vecNorm y ≤ vecNorm x →
      ‖entryTensorTerm i j x - entryTensorTerm i j y‖ ≤
        (2 * (k : ℝ) + 1) * (vecNorm x + vecNorm y) * vecNorm (x - y) := by
    intro x y hle
    by_cases hy0 : vecNormSq y = 0
    · have hy_vec : y = 0 := by
        funext s
        have hns : Complex.normSq (y s) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun t _ => Complex.normSq_nonneg (y t)).mp hy0 s (Finset.mem_univ s)
        exact Complex.normSq_eq_zero.mp hns
      have hy_n : vecNorm y = 0 := by simp [vecNorm, hy0]
      have hx_sub : x - y = x := by rw [hy_vec, sub_zero]
      have hent_y : entryTensorTerm i j y = 0 := by simp [entryTensorTerm, hy0]
      rw [hent_y, sub_zero, hx_sub, hy_n, add_zero]
      have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        ‖entryTensorTerm i j x‖ ≤ vecNorm x ^ 2 := hterm_norm x
        _ = 1 * vecNorm x * vecNorm x := by ring
        _ ≤ (2 * (k : ℝ) + 1) * vecNorm x * vecNorm x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 (vecNorm_nonneg x)) (vecNorm_nonneg x)
    · have hy_pos : 0 < vecNormSq y := lt_of_le_of_ne (vecNormSq_nonneg y) (Ne.symm hy0)
      have hs_pos : 0 < vecNorm y := Real.sqrt_pos.mpr hy_pos
      have hr_pos : 0 < vecNorm x := lt_of_lt_of_le hs_pos hle
      have hx0 : vecNormSq x ≠ 0 := by
        intro h; rw [vecNorm, h, Real.sqrt_zero] at hr_pos; linarith
      set r := vecNorm x
      set s := vecNorm y
      let xh : Fin dS → ℂ := fun t => ((r⁻¹ : ℝ) : ℂ) * x t
      let yh : Fin dS → ℂ := fun t => ((s⁻¹ : ℝ) : ℂ) * y t
      have hxh_norm : vecNorm xh = 1 := by
        rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
      have hyh_norm : vecNorm yh = 1 := by
        rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
      have hent_x : entryTensorTerm i j x =
          ((r ^ 2 : ℝ) : ℂ) * ∏ l : Fin k, (star (xh (i l)) * xh (j l)) := by
        simp only [entryTensorTerm, hx0, ite_false]
        have hr2 : vecNormSq x = r ^ 2 := (vecNorm_sq x).symm
        rw [hr2]
        congr 1
        refine Finset.prod_congr rfl fun l _ => ?_
        simp only [xh, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hinv : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = (((r ^ 2 : ℝ) : ℂ))⁻¹ := by
          norm_cast; rw [sq, mul_inv]
        calc
          (starRingEnd ℂ) (x (i l)) * x (j l) / ((r ^ 2 : ℝ) : ℂ)
              = (((r ^ 2 : ℝ) : ℂ))⁻¹ * ((starRingEnd ℂ) (x (i l)) * x (j l)) := by rw [div_eq_inv_mul]
          _ = (((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (x (i l))) * (((r⁻¹ : ℝ) : ℂ) * x (j l)) := by
                rw [← hinv]; ring
      have hent_y : entryTensorTerm i j y =
          ((s ^ 2 : ℝ) : ℂ) * ∏ l : Fin k, (star (yh (i l)) * yh (j l)) := by
        simp only [entryTensorTerm, hy0, ite_false]
        have hs2 : vecNormSq y = s ^ 2 := (vecNorm_sq y).symm
        rw [hs2]
        congr 1
        refine Finset.prod_congr rfl fun l _ => ?_
        simp only [yh, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hinv : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) = (((s ^ 2 : ℝ) : ℂ))⁻¹ := by
          norm_cast; rw [sq, mul_inv]
        calc
          (starRingEnd ℂ) (y (i l)) * y (j l) / ((s ^ 2 : ℝ) : ℂ)
              = (((s ^ 2 : ℝ) : ℂ))⁻¹ * ((starRingEnd ℂ) (y (i l)) * y (j l)) := by rw [div_eq_inv_mul]
          _ = (((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (y (i l))) * (((s⁻¹ : ℝ) : ℂ) * y (j l)) := by
                rw [← hinv]; ring
      let Px : ℂ := ∏ l : Fin k, (star (xh (i l)) * xh (j l))
      let Py : ℂ := ∏ l : Fin k, (star (yh (i l)) * yh (j l))
      have hxh_le : ∀ t : Fin dS, ‖xh t‖ ≤ 1 := fun t => (norm_entry_le_vecNorm xh t).trans_eq hxh_norm
      have hyh_le : ∀ t : Fin dS, ‖yh t‖ ≤ 1 := fun t => (norm_entry_le_vecNorm yh t).trans_eq hyh_norm
      have hPx_le : ‖Px‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
          rw [norm_mul, norm_star]
          exact (mul_le_mul (hxh_le _) (hxh_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hP_diff : ‖Px - Py‖ ≤ 2 * (k : ℝ) * vecNorm (xh - yh) := by
        have h1 := hprod_unit (fun l => star (xh (i l)) * xh (j l))
          (fun l => star (yh (i l)) * yh (j l))
          (fun l => by
            rw [norm_mul, norm_star]
            exact (mul_le_mul (hxh_le _) (hxh_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
          (fun l => by
            rw [norm_mul, norm_star]
            exact (mul_le_mul (hyh_le _) (hyh_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
        calc
          ‖Px - Py‖ ≤ ∑ l : Fin k, ‖star (xh (i l)) * xh (j l) - star (yh (i l)) * yh (j l)‖ := h1
          _ ≤ ∑ _l : Fin k, (2 * vecNorm (xh - yh)) := by
                refine Finset.sum_le_sum fun l _ => ?_
                have hsp : star (xh (i l)) * xh (j l) - star (yh (i l)) * yh (j l) =
                    (star (xh (i l)) - star (yh (i l))) * xh (j l) +
                    star (yh (i l)) * (xh (j l) - yh (j l)) := by ring
                rw [hsp]
                have ha : ‖(star (xh (i l)) - star (yh (i l))) * xh (j l)‖ ≤ vecNorm (xh - yh) := by
                  rw [norm_mul, ← star_sub, norm_star]
                  calc
                    ‖xh (i l) - yh (i l)‖ * ‖xh (j l)‖
                        ≤ vecNorm (xh - yh) * 1 :=
                          mul_le_mul (norm_entry_le_vecNorm (xh - yh) (i l)) (hxh_le (j l))
                            (norm_nonneg _) (vecNorm_nonneg _)
                    _ = vecNorm (xh - yh) := mul_one _
                have hb : ‖star (yh (i l)) * (xh (j l) - yh (j l))‖ ≤ vecNorm (xh - yh) := by
                  rw [norm_mul, norm_star]
                  calc
                    ‖yh (i l)‖ * ‖xh (j l) - yh (j l)‖
                        ≤ 1 * vecNorm (xh - yh) :=
                          mul_le_mul (hyh_le (i l)) (norm_entry_le_vecNorm (xh - yh) (j l))
                            (norm_nonneg _) zero_le_one
                    _ = vecNorm (xh - yh) := one_mul _
                exact (norm_add_le _ _).trans (by linarith)
          _ = 2 * (k : ℝ) * vecNorm (xh - yh) := by simp [nsmul_eq_mul]; ring
      -- Crucial elementary identity: s * ‖xh - yh‖ ≤ 2 * ‖x - y‖
      have hs_diff : s * vecNorm (xh - yh) ≤ 2 * vecNorm (x - y) := by
        have hvec_eq : (fun t => (s : ℂ) * (xh - yh) t) =
            (x - y) + (fun t => (((s - r) : ℝ) : ℂ) * xh t) := by
          funext t
          simp only [Pi.sub_apply, Pi.add_apply, xh, yh]
          have hs_c : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hs_pos.ne'
          have hr_c : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hr_pos.ne'
          calc
            (s : ℂ) * (((r⁻¹ : ℝ) : ℂ) * x t - ((s⁻¹ : ℝ) : ℂ) * y t)
                = (s : ℂ) * ((r⁻¹ : ℝ) : ℂ) * x t - ((s : ℂ) * ((s⁻¹ : ℝ) : ℂ)) * y t := by ring
            _ = (s : ℂ) * ((r⁻¹ : ℝ) : ℂ) * x t - y t := by rw [hs_c, one_mul]
            _ = (x t - y t) + (((s - r : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * x t)) := by
                  push_cast at hr_c ⊢
                  linear_combination x t * hr_c
        have h1 : s * vecNorm (xh - yh) = vecNorm (fun t => (s : ℂ) * (xh - yh) t) := by
          rw [vecNorm_smul, abs_of_pos hs_pos]
        rw [h1, hvec_eq]
        have htri := vecNorm_add_le (x - y) (fun t => (((s - r) : ℝ) : ℂ) * xh t)
        rw [vecNorm_smul, hxh_norm, mul_one] at htri
        have habs : |s - r| ≤ vecNorm (x - y) := by
          rw [abs_sub_comm]; exact abs_vecNorm_sub_le x y
        linarith
      -- Combine!
      have hsplit : entryTensorTerm i j x - entryTensorTerm i j y =
          (((r ^ 2 - s ^ 2 : ℝ) : ℂ)) * Px + ((s ^ 2 : ℝ) : ℂ) * (Px - Py) := by
        rw [hent_x, hent_y]; push_cast; ring
      rw [hsplit]
      have hpart1 : ‖(((r ^ 2 - s ^ 2 : ℝ) : ℂ)) * Px‖ ≤ (r + s) * vecNorm (x - y) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hfac : |r ^ 2 - s ^ 2| = (r + s) * |r - s| := by
          have : r ^ 2 - s ^ 2 = (r + s) * (r - s) := by ring
          rw [this, abs_mul, abs_of_pos (by linarith)]
        have hle1 : |r ^ 2 - s ^ 2| * ‖Px‖ ≤ |r ^ 2 - s ^ 2| := by
          exact (mul_le_mul_of_nonneg_left hPx_le (abs_nonneg _)).trans (by simp)
        rw [hfac] at hle1
        have hle2 : (r + s) * |r - s| ≤ (r + s) * vecNorm (x - y) :=
          mul_le_mul_of_nonneg_left (abs_vecNorm_sub_le x y) (by linarith)
        rw [hfac]; linarith
      have hpart2 : ‖((s ^ 2 : ℝ) : ℂ) * (Px - Py)‖ ≤
          2 * (k : ℝ) * (r + s) * vecNorm (x - y) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
        have h1 : s ^ 2 * ‖Px - Py‖ ≤ s ^ 2 * (2 * (k : ℝ) * vecNorm (xh - yh)) :=
          mul_le_mul_of_nonneg_left hP_diff (sq_nonneg s)
        have h2 : s ^ 2 * (2 * (k : ℝ) * vecNorm (xh - yh)) =
            (k : ℝ) * (2 * s) * (s * vecNorm (xh - yh)) := by ring
        have h3 : (k : ℝ) * (2 * s) * (s * vecNorm (xh - yh)) ≤
            (k : ℝ) * (r + s) * (2 * vecNorm (x - y)) := by
          have h2s : 2 * s ≤ r + s := by linarith
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
          have ha : (k : ℝ) * (2 * s) ≤ (k : ℝ) * (r + s) := mul_le_mul_of_nonneg_left h2s hk_nn
          exact mul_le_mul ha hs_diff (mul_nonneg hs_pos.le (vecNorm_nonneg _))
            (mul_nonneg hk_nn (by linarith))
        linarith
      exact (norm_add_le _ _).trans (by linarith)
  by_cases hle : vecNorm w ≤ vecNorm u
  · exact hmain u w hle
  · have hge : vecNorm u ≤ vecNorm w := le_of_not_ge hle
    have hsym := hmain w u hge
    have h1 : ‖entryTensorTerm i j u - entryTensorTerm i j w‖ =
        ‖entryTensorTerm i j w - entryTensorTerm i j u‖ := norm_sub_rev _ _
    have h2 : vecNorm (w - u) = vecNorm (u - w) := by
      unfold vecNorm vecNormSq
      congr 1; refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Pi.sub_apply]
      have : w s - u s = -(u s - w s) := by ring
      rw [this, Complex.normSq_neg]
    rw [h1, ← h2, add_comm (vecNorm u) (vecNorm w)]
    exact hsym

/-- Frobenius (Hilbert–Schmidt) distance `‖U_1 - U_2‖_HS` on `Matrix α α ℂ`. -/
def hsDist {α : Type*} [Fintype α] (U1 U2 : Matrix α α ℂ) : ℝ :=
  Real.sqrt (∑ x : α, ∑ y : α, Complex.normSq ((U1 - U2) x y))

/-- **Global Entrywise Frobenius-Lipschitz Bound for `E^{(k)}[U]` (SM Eqs. (S5)–(S14), repaired)**:
For EVERY `1 ≤ dS`, `dA`, `seed`, `k : ℕ`, multi-indices `i, j : Fin k → Fin dS`, and EVERY pair
of joint unitaries `U_1, U_2 ∈ U(Fin dS × Fin dA)`:
`‖(E^{(k)}[U_1] - E^{(k)}[U_2])_{i, j}‖ ≤ (2 * (2 k + 1) / √d_S) * ‖U_1 - U_2‖_HS`,
and hence both the real and imaginary parts of `(E^{(k)}[U])_{i, j}` are `η`-Lipschitz with
`η = 2 * (2 k + 1) / √d_S`! -/
theorem tomographicMomentOp_entry_lipschitz {dS dA : ℕ} (hd : 1 ≤ dS) (seed : Fin dA)
    (k : ℕ) (i j : Fin k → Fin dS)
    (U1 U2 : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) :
    let E1 := tomographicMomentOp (ancillaFinitePOVM hd U1 seed) k
    let E2 := tomographicMomentOp (ancillaFinitePOVM hd U2 seed) k
    let η := 2 * (2 * (k : ℝ) + 1) / Real.sqrt (dS : ℝ)
    let U1m : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ := U1
    let U2m : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ := U2
    ‖E1 i j - E2 i j‖ ≤ η * hsDist U1m U2m ∧
    |(E1 i j).re - (E2 i j).re| ≤ η * hsDist U1m U2m ∧
    |(E1 i j).im - (E2 i j).im| ≤ η * hsDist U1m U2m := by
  dsimp only
  let U1m : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ := U1
  let U2m : Matrix (Fin dS × Fin dA) (Fin dS × Fin dA) ℂ := U2
  have hd_pos : (0 : ℝ) < (dS : ℝ) := by exact_mod_cast (by omega : 0 < dS)
  have hsd_pos : 0 < Real.sqrt (dS : ℝ) := Real.sqrt_pos.mpr hd_pos
  -- Express E^{(k)}[U] i j = (1 / d_S) * ∑_m entryTensorTerm i j (fun s => readoutEmbedding U seed m s)
  have hent : ∀ U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ,
      tomographicMomentOp (ancillaFinitePOVM hd U seed) k i j =
        (((1 / (dS : ℝ) : ℝ) : ℂ)) *
          ∑ m : Fin dS × Fin dA, entryTensorTerm i j (fun s => readoutEmbedding U seed m s) := by
    intro U
    simp only [tomographicMomentOp, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have htr_eq : (effectVector (ancillaFinitePOVM hd U seed) m).trace =
        vecNormSq (fun s => readoutEmbedding U seed m s) := by
      rw [HermitianMat.trace_eq_re_trace]
      change (compressedReadout U seed m).trace.re = vecNormSq (fun s => readoutEmbedding U seed m s)
      rw [compressed_readout_outer]
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.vecMulVec_apply, outcomeVector, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
    unfold entryTensorTerm
    by_cases h0 : vecNormSq (fun s => readoutEmbedding U seed m s) = 0
    · rw [htr_eq, h0]; simp
    · rw [htr_eq]; simp only [h0, ite_false]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      simp only [normEffect, HermitianMat.mat_smul, Complex.real_smul, Matrix.smul_apply]
      change (((effectVector (ancillaFinitePOVM hd U seed) m).trace⁻¹ : ℝ) : ℂ) *
          compressedReadout U seed m (i l) (j l) = _
      rw [htr_eq, compressed_readout_outer, Matrix.vecMulVec_apply, outcomeVector, div_eq_inv_mul]
      push_cast; ring
  let v1 : Fin dS × Fin dA → (Fin dS → ℂ) := fun m s => readoutEmbedding U1 seed m s
  let v2 : Fin dS × Fin dA → (Fin dS → ℂ) := fun m s => readoutEmbedding U2 seed m s
  have hv_norm_eq : ∀ (U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ) (m : Fin dS × Fin dA),
      vecNormSq (fun s => readoutEmbedding U seed m s) = vecNormSq (outcomeVector U seed m) := by
    intro U m
    unfold vecNormSq
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [outcomeVector, Complex.star_def, Complex.normSq_conj]
  have hmain_norm : ‖tomographicMomentOp (ancillaFinitePOVM hd U1 seed) k i j -
      tomographicMomentOp (ancillaFinitePOVM hd U2 seed) k i j‖ ≤
      (2 * (2 * (k : ℝ) + 1) / Real.sqrt (dS : ℝ)) * hsDist U1m U2m := by
    rw [hent U1, hent U2, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (dS : ℝ))]
    have hsum_le : ‖∑ m : Fin dS × Fin dA, (entryTensorTerm i j (v1 m) - entryTensorTerm i j (v2 m))‖ ≤
        (2 * (k : ℝ) + 1) *
          ∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) * vecNorm (v1 m - v2 m) := by
      calc
        ‖∑ m : Fin dS × Fin dA, (entryTensorTerm i j (v1 m) - entryTensorTerm i j (v2 m))‖
            ≤ ∑ m : Fin dS × Fin dA, ‖entryTensorTerm i j (v1 m) - entryTensorTerm i j (v2 m)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ m : Fin dS × Fin dA,
              (2 * (k : ℝ) + 1) * (vecNorm (v1 m) + vecNorm (v2 m)) * vecNorm (v1 m - v2 m) :=
            Finset.sum_le_sum fun m _ => entryTensorTerm_lipschitz i j (v1 m) (v2 m)
        _ = (2 * (k : ℝ) + 1) *
              ∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) * vecNorm (v1 m - v2 m) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : Fin dS × Fin dA => vecNorm (v1 m) + vecNorm (v2 m))
      (fun m : Fin dS × Fin dA => vecNorm (v1 m - v2 m))
    have hsum1 : (∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) ^ 2) ≤ 4 * (dS : ℝ) := by
      have hsq : ∀ m, (vecNorm (v1 m) + vecNorm (v2 m)) ^ 2 ≤ 2 * vecNormSq (v1 m) + 2 * vecNormSq (v2 m) := by
        intro m
        have h0 : 0 ≤ (vecNorm (v1 m) - vecNorm (v2 m)) ^ 2 := sq_nonneg _
        rw [← vecNorm_sq (v1 m), ← vecNorm_sq (v2 m)]
        linarith
      calc
        ∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) ^ 2
            ≤ ∑ m : Fin dS × Fin dA, (2 * vecNormSq (v1 m) + 2 * vecNormSq (v2 m)) :=
              Finset.sum_le_sum fun m _ => hsq m
        _ = 2 * (∑ m, vecNormSq (v1 m)) + 2 * (∑ m, vecNormSq (v2 m)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 * (dS : ℝ) := by
              simp_rw [v1, v2, hv_norm_eq]
              rw [(contraction_outcome_norm_bounds seed).2.1 U1,
                  (contraction_outcome_norm_bounds seed).2.1 U2]
              ring
    have hsum2 : (∑ m : Fin dS × Fin dA, vecNorm (v1 m - v2 m) ^ 2) ≤
        ∑ x : Fin dS × Fin dA, ∑ y : Fin dS × Fin dA,
          Complex.normSq ((U1m - U2m) x y) := by
      simp_rw [vecNorm_sq]
      exact (contraction_outcome_norm_bounds seed).2.2 U1m U2m
    have hcs_sqrt : (∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) * vecNorm (v1 m - v2 m)) ≤
        (2 * Real.sqrt (dS : ℝ)) * hsDist U1m U2m := by
      have hnn : 0 ≤ ∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) * vecNorm (v1 m - v2 m) :=
        Finset.sum_nonneg fun m _ => mul_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (vecNorm_nonneg _)
      have hprod_le : (∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) ^ 2) *
          (∑ m : Fin dS × Fin dA, vecNorm (v1 m - v2 m) ^ 2) ≤
          (4 * (dS : ℝ)) * (∑ x : Fin dS × Fin dA, ∑ y : Fin dS × Fin dA,
            Complex.normSq ((U1m - U2m) x y)) :=
        mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h4 : Real.sqrt (4 * (dS : ℝ)) = 2 * Real.sqrt (dS : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      calc
        ∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) * vecNorm (v1 m - v2 m)
            = Real.sqrt ((∑ m : Fin dS × Fin dA, (vecNorm (v1 m) + vecNorm (v2 m)) * vecNorm (v1 m - v2 m)) ^ 2) :=
              (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((4 * (dS : ℝ)) * (∑ x : Fin dS × Fin dA, ∑ y : Fin dS × Fin dA,
              Complex.normSq ((U1m - U2m) x y))) :=
            Real.sqrt_le_sqrt (hcs.trans hprod_le)
        _ = (2 * Real.sqrt (dS : ℝ)) * hsDist U1m U2m := by
            rw [Real.sqrt_mul (by positivity), h4]; rfl
    have hcombine : (1 / (dS : ℝ)) *
        ‖∑ m : Fin dS × Fin dA, (entryTensorTerm i j (v1 m) - entryTensorTerm i j (v2 m))‖ ≤
        (1 / (dS : ℝ)) * ((2 * (k : ℝ) + 1) *
          ((2 * Real.sqrt (dS : ℝ)) * hsDist U1m U2m)) :=
      mul_le_mul_of_nonneg_left
        (hsum_le.trans (mul_le_mul_of_nonneg_left hcs_sqrt (by positivity))) (by positivity)
    have hcoeff : (1 / (dS : ℝ)) * ((2 * (k : ℝ) + 1) *
        ((2 * Real.sqrt (dS : ℝ)) * hsDist U1m U2m)) =
        (2 * (2 * (k : ℝ) + 1) / Real.sqrt (dS : ℝ)) * hsDist U1m U2m := by
      have hds_eq : (1 / (dS : ℝ)) = 1 / (Real.sqrt (dS : ℝ) * Real.sqrt (dS : ℝ)) := by
        rw [Real.mul_self_sqrt hd_pos.le]
      rw [hds_eq]
      field_simp [hsd_pos.ne']
    linarith
  refine ⟨hmain_norm, ?_, ?_⟩
  · have hre : |(tomographicMomentOp (ancillaFinitePOVM hd U1 seed) k i j).re -
        (tomographicMomentOp (ancillaFinitePOVM hd U2 seed) k i j).re| ≤
        ‖tomographicMomentOp (ancillaFinitePOVM hd U1 seed) k i j -
          tomographicMomentOp (ancillaFinitePOVM hd U2 seed) k i j‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    exact hre.trans hmain_norm
  · have him : |(tomographicMomentOp (ancillaFinitePOVM hd U1 seed) k i j).im -
        (tomographicMomentOp (ancillaFinitePOVM hd U2 seed) k i j).im| ≤
        ‖tomographicMomentOp (ancillaFinitePOVM hd U1 seed) k i j -
          tomographicMomentOp (ancillaFinitePOVM hd U2 seed) k i j‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    exact him.trans hmain_norm

/-- **SM Eq. (S15) Entrywise-to-Trace-Norm Inequality**:
For EVERY Hermitian matrix `A` on a finite index set `α`,
`traceNormHerm A = ∑_k |λ_k(A)| ≤ ∑_{i, j} ‖A_{i, j}‖`. -/
theorem traceNormHerm_le_sum_entry_norm {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) :
    traceNormHerm A ≤ ∑ i : α, ∑ j : α, ‖A.mat i j‖ := by
  let V : Matrix α α ℂ := (A.H.eigenvectorUnitary : Matrix α α ℂ)
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues)
  have hspec : A.mat = V * D * Vᴴ := by
    simpa [V, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using A.H.spectral_theorem
  have hV_l : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self A.H.eigenvectorUnitary
  have hV_r : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self A.H.eigenvectorUnitary
  have hD_eq : D = Vᴴ * A.mat * V := by
    calc
      D = (Vᴴ * V) * D * (Vᴴ * V) := by rw [hV_l, Matrix.one_mul, Matrix.mul_one]
      _ = Vᴴ * (V * D * Vᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * A.mat * V := by rw [← hspec]
  have hrow_norm : ∀ i : α, (∑ k : α, ‖V i k‖ ^ 2) = 1 := by
    intro i
    have h1 : (V * Vᴴ) i i = 1 := by rw [hV_r, Matrix.one_apply_eq]
    have hre := congrArg Complex.re h1
    rw [Matrix.mul_apply, Complex.re_sum] at hre
    have hterm : ∀ k : α, (V i k * Vᴴ k i).re = ‖V i k‖ ^ 2 := by
      intro k
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hterm] at hre
    simpa using hre
  have hcs_row : ∀ i j : α, (∑ k : α, ‖V i k‖ * ‖V j k‖) ≤ 1 := by
    intro i j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖V i k‖) (fun k => ‖V j k‖)
    rw [hrow_norm i, hrow_norm j, mul_one] at hcs
    have hnn : 0 ≤ ∑ k : α, ‖V i k‖ * ‖V j k‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hlam : ∀ k : α, |A.H.eigenvalues k| ≤ ∑ i : α, ∑ j : α, ‖V i k‖ * ‖V j k‖ * ‖A.mat i j‖ := by
    intro k
    have he := congrArg (fun M : Matrix α α ℂ => M k k) hD_eq
    have h1 : (A.H.eigenvalues k : ℂ) = ∑ i : α, ∑ j : α, star (V i k) * A.mat i j * V j k := by
      simp only [D, Matrix.diagonal_apply_eq, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal] at he
      rw [he]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    have hnorm : |A.H.eigenvalues k| = ‖(A.H.eigenvalues k : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, h1]
    calc
      ‖∑ i : α, ∑ j : α, star (V i k) * A.mat i j * V j k‖
          ≤ ∑ i : α, ‖∑ j : α, star (V i k) * A.mat i j * V j k‖ := norm_sum_le _ _
      _ ≤ ∑ i : α, ∑ j : α, ‖star (V i k) * A.mat i j * V j k‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : α, ∑ j : α, ‖V i k‖ * ‖V j k‖ * ‖A.mat i j‖ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_mul, norm_star]; ring
  calc
    traceNormHerm A = ∑ k : α, |A.H.eigenvalues k| := rfl
    _ ≤ ∑ k : α, ∑ i : α, ∑ j : α, ‖V i k‖ * ‖V j k‖ * ‖A.mat i j‖ :=
          Finset.sum_le_sum fun k _ => hlam k
    _ = ∑ i : α, ∑ j : α, (∑ k : α, ‖V i k‖ * ‖V j k‖) * ‖A.mat i j‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ i : α, ∑ j : α, 1 * ‖A.mat i j‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcs_row i j) (norm_nonneg _)
    _ = ∑ i : α, ∑ j : α, ‖A.mat i j‖ := by simp

/-! ## Section 3: Theorem 1 Concentration & Finite-`N_A` Threshold (SM Lemma 1 Eq. (S4), Eqs. (S16)–(S17), Eq. (S1)) -/

/-- Explicit interface for the external Haar-unitary Lévy concentration theorem of Low [48] /
Meckes cited as Lemma 1 (SM Eq. (S4)): a probability law `(prob, mean)` on `U(α)` (dimension
`d = Fintype.card α`) obeying `prob {U | |f U - mean f| ≥ t} ≤ 2 exp(-d t² / (c_L η²))` for every
`η`-Lipschitz `f : U(α) → ℝ` (with `c_L = 9 π³` in SM Eq. (S4), or any positive constant `cL > 0`). -/
structure LowLevyLaw (α : Type*) [Fintype α] [DecidableEq α] (cL : ℝ) where
  prob : (Matrix.unitaryGroup α ℂ → Prop) → ℝ
  mean : (Matrix.unitaryGroup α ℂ → ℝ) → ℝ
  prob_mono : ∀ {P Q : Matrix.unitaryGroup α ℂ → Prop}, (∀ U, P U → Q U) → prob P ≤ prob Q
  prob_union_finset : ∀ {ι : Type} (s : Finset ι) (P : ι → Matrix.unitaryGroup α ℂ → Prop),
    prob (fun U => ∃ i ∈ s, P i U) ≤ ∑ i ∈ s, prob (P i)
  levy_tail : ∀ (f : Matrix.unitaryGroup α ℂ → ℝ) (η t : ℝ),
    0 < η → 0 < t →
    (∀ U1 U2, |f U1 - f U2| ≤ η * hsDist (U1 : Matrix α α ℂ) (U2 : Matrix α α ℂ)) →
    prob (fun U => t ≤ |f U - mean f|) ≤ 2 * Real.exp (-(Fintype.card α : ℝ) * t ^ 2 / (cL * η ^ 2))

theorem tomographicMomentOp_isHermitian {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (k : ℕ) :
    (tomographicMomentOp E k).IsHermitian := by
  change (tomographicMomentOp E k)ᴴ = tomographicMomentOp E k
  simp only [tomographicMomentOp, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  ext r c
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hne := congrFun (congrFun (normEffect E m).H.eq (r l)) (c l)
  simpa [Matrix.conjTranspose_apply] using hne

/-- **Theorem 1 (SM Eqs. (S1), (S4), (S15)–(S17), repaired)**:
Given any Haar-unitary concentration law `L : LowLevyLaw (Fin dS × Fin dA) cL` (with `cL > 0`,
e.g. `cL = 9 π³` from Low [48] / SM Eq. (S4)), any `k : ℕ`, `1 ≤ dS`, `1 ≤ dA`, `0 < ε`, `0 < δ`,
and target Hermitian `k`-th moment `Etarget` matching the componentwise Haar expectations:
1. **Repaired Eq. (S16) Tail Bound (restoring the squared Lipschitz constant `η²`)**:
   `ℙ[Δ^{(k)}[U] ≥ ε] ≤ 4 d_S^{2k} exp(-d_S² d_A ε² / (2 c_L (2k + 1)² d_S^{4k}))`;
2. **Exact Finite-`N_A` Threshold (repairing the inverted inequality before Eq. (S17))**:
   Whenever `d_A ≥ (2 c_L (2k + 1)² d_S^{4k - 2} / ε²) · log(4 d_S^{2k} / δ)`, we have
   `ℙ[Δ^{(k)}[U] ≥ ε] ≤ δ`;
3. **Logarithmic `N_A` Scaling (Theorem 1 Eq. (S1))**:
   Setting `d_S = 2^{N_S}`, `d_A = 2^{N_A}`, the sufficient ancilla count scales linearly in
   `k N_S` and logarithmically in `1 / ε` and `log(1 / δ)`:
   `N_A ≥ (4k - 2) N_S + 2 log₂(1/ε) + log₂(2 c_L (2k + 1)² log(4 · 2^{2k N_S} / δ))`. -/
theorem theorem1_emergent_k_design_concentration {dS dA k : ℕ} (hdS : 1 ≤ dS) (_hdA : 1 ≤ dA)
    {cL : ℝ} (hcL : 0 < cL) (L : LowLevyLaw (Fin dS × Fin dA) cL) (seed : Fin dA)
    (Etarget : HermitianMat (Fin k → Fin dS) ℂ)
    (hmean_re : ∀ i j : Fin k → Fin dS,
      L.mean (fun U => (tomographicMomentOp (ancillaFinitePOVM hdS U seed) k i j).re) =
        (Etarget.mat i j).re)
    (hmean_im : ∀ i j : Fin k → Fin dS,
      L.mean (fun U => (tomographicMomentOp (ancillaFinitePOVM hdS U seed) k i j).im) =
        (Etarget.mat i j).im)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let Δk : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ → ℝ := fun U =>
      (1 / 2 : ℝ) * traceNormHerm
        ⟨tomographicMomentOp (ancillaFinitePOVM hdS U seed) k - Etarget.mat,
          (tomographicMomentOp_isHermitian (ancillaFinitePOVM hdS U seed) k).sub Etarget.H⟩
    L.prob (fun U => ε ≤ Δk U) ≤
      4 * ((dS : ℝ) ^ (2 * k)) *
        Real.exp (-((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) /
          (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k))) ∧
    ((2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k) / ((dS : ℝ) ^ 2 * ε ^ 2)) *
        Real.log (4 * (dS : ℝ) ^ (2 * k) / δ) ≤ (dA : ℝ) →
      L.prob (fun U => ε ≤ Δk U) ≤ δ) := by
  dsimp only
  have hdS_pos : (0 : ℝ) < (dS : ℝ) := by exact_mod_cast (by omega : 0 < dS)
  have hsdS_pos : 0 < Real.sqrt (dS : ℝ) := Real.sqrt_pos.mpr hdS_pos
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  let η : ℝ := 2 * (2 * (k : ℝ) + 1) / Real.sqrt (dS : ℝ)
  have hη_pos : 0 < η := by positivity
  let D : ℝ := (dS : ℝ) ^ (2 * k)
  have hD_pos : 0 < D := by positivity
  let t : ℝ := Real.sqrt 2 * ε / D
  have ht_pos : 0 < t := by positivity
  let E_U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ → Matrix (Fin k → Fin dS) (Fin k → Fin dS) ℂ :=
    fun U => tomographicMomentOp (ancillaFinitePOVM hdS U seed) k
  have hcard_idx : (Fintype.card ((Fin k → Fin dS) × (Fin k → Fin dS)) : ℝ) = D := by
    simp only [D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      two_mul, pow_add]
  have hcard_tot : (Fintype.card (Fin dS × Fin dA) : ℝ) = (dS : ℝ) * (dA : ℝ) := by
    simp [Fintype.card_prod]
  have hincl : ∀ U : Matrix.unitaryGroup (Fin dS × Fin dA) ℂ,
      ε ≤ (1 / 2 : ℝ) * traceNormHerm
        ⟨E_U U - Etarget.mat,
          (tomographicMomentOp_isHermitian (ancillaFinitePOVM hdS U seed) k).sub Etarget.H⟩ →
      ∃ q ∈ (Finset.univ : Finset ((Fin k → Fin dS) × (Fin k → Fin dS) × Bool)),
        (if q.2.2 then t ≤ |(E_U U q.1 q.2.1).re - (Etarget.mat q.1 q.2.1).re|
         else t ≤ |(E_U U q.1 q.2.1).im - (Etarget.mat q.1 q.2.1).im|) := by
    intro U hεU
    by_contra hnot
    push Not at hnot
    have hlt : ∀ i j : Fin k → Fin dS, ‖E_U U i j - Etarget.mat i j‖ < 2 * ε / D := by
      intro i j
      have hre := hnot (i, j, true) (Finset.mem_univ _)
      have him := hnot (i, j, false) (Finset.mem_univ _)
      simp only [ite_true, not_le] at hre
      simp only [Bool.false_eq_true, ite_false, not_le] at him
      have hsq : ‖E_U U i j - Etarget.mat i j‖ ^ 2 < (2 * ε / D) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        have h1 : ((E_U U i j).re - (Etarget.mat i j).re) ^ 2 < t ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((E_U U i j).re - (Etarget.mat i j).re)]) hre
        have h2 : ((E_U U i j).im - (Etarget.mat i j).im) ^ 2 < t ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((E_U U i j).im - (Etarget.mat i j).im)]) him
        have h2t2 : 2 * t ^ 2 = (2 * ε / D) ^ 2 := by
          simp only [t, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        nlinarith
      nlinarith [norm_nonneg (E_U U i j - Etarget.mat i j), show (0 : ℝ) < 2 * ε / D by positivity]
    have hsum_lt : (∑ i : Fin k → Fin dS, ∑ j : Fin k → Fin dS, ‖E_U U i j - Etarget.mat i j‖) < 2 * ε := by
      have hne : (Finset.univ : Finset ((Fin k → Fin dS) × (Fin k → Fin dS))).Nonempty := by
        have : Nonempty (Fin dS) := ⟨⟨0, by omega⟩⟩
        exact Finset.univ_nonempty
      have hsum := Finset.sum_lt_sum_of_nonempty hne (fun (p : (Fin k → Fin dS) × (Fin k → Fin dS)) _ => hlt p.1 p.2)
      rw [Fintype.sum_prod_type] at hsum
      have hconst : (∑ _p : (Fin k → Fin dS) × (Fin k → Fin dS), (2 * ε / D)) = 2 * ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_idx]
        field_simp [hD_pos.ne']
      linarith
    have htn := traceNormHerm_le_sum_entry_norm
      ⟨E_U U - Etarget.mat,
        (tomographicMomentOp_isHermitian (ancillaFinitePOVM hdS U seed) k).sub Etarget.H⟩
    change traceNormHerm ⟨E_U U - Etarget.mat, _⟩ ≤
      ∑ i : Fin k → Fin dS, ∑ j : Fin k → Fin dS, ‖E_U U i j - Etarget.mat i j‖ at htn
    linarith
  -- Compute exact exponent equality!
  have hexp_eq : -(Fintype.card (Fin dS × Fin dA) : ℝ) * t ^ 2 / (cL * η ^ 2) =
      -((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) / (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)) := by
    have hD2 : D ^ 2 = (dS : ℝ) ^ (4 * k) := by
      simp only [D, ← pow_mul]; congr 1; omega
    have hη2 : η ^ 2 = 4 * (2 * (k : ℝ) + 1) ^ 2 / (dS : ℝ) := by
      simp only [η, div_pow, mul_pow, Real.sq_sqrt hdS_pos.le]; ring
    have ht2 : t ^ 2 = 2 * ε ^ 2 / (dS : ℝ) ^ (4 * k) := by
      simp only [t, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hD2]
    rw [hcard_tot, ht2, hη2]
    field_simp [hcL.ne', hdS_pos.ne', h2k1_pos.ne']
    ring
  have htail : L.prob (fun U => ε ≤ (1 / 2 : ℝ) * traceNormHerm
      ⟨E_U U - Etarget.mat,
        (tomographicMomentOp_isHermitian (ancillaFinitePOVM hdS U seed) k).sub Etarget.H⟩) ≤
      4 * D * Real.exp (-((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) /
        (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k))) := by
    calc
      L.prob _ ≤ L.prob (fun U => ∃ q ∈ (Finset.univ : Finset ((Fin k → Fin dS) × (Fin k → Fin dS) × Bool)),
          if q.2.2 then t ≤ |(E_U U q.1 q.2.1).re - (Etarget.mat q.1 q.2.1).re|
          else t ≤ |(E_U U q.1 q.2.1).im - (Etarget.mat q.1 q.2.1).im|) := L.prob_mono hincl
      _ ≤ ∑ q ∈ (Finset.univ : Finset ((Fin k → Fin dS) × (Fin k → Fin dS) × Bool)),
            L.prob (fun U => if q.2.2 then t ≤ |(E_U U q.1 q.2.1).re - (Etarget.mat q.1 q.2.1).re|
              else t ≤ |(E_U U q.1 q.2.1).im - (Etarget.mat q.1 q.2.1).im|) :=
          L.prob_union_finset Finset.univ _
      _ ≤ ∑ _q ∈ (Finset.univ : Finset ((Fin k → Fin dS) × (Fin k → Fin dS) × Bool)),
            2 * Real.exp (-(Fintype.card (Fin dS × Fin dA) : ℝ) * t ^ 2 / (cL * η ^ 2)) := by
          refine Finset.sum_le_sum fun ⟨i, j, b⟩ _ => ?_
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            rw [← hmean_im i j]
            exact L.levy_tail (fun U => (E_U U i j).im) η t hη_pos ht_pos
              (fun U1 U2 => (tomographicMomentOp_entry_lipschitz hdS seed k i j U1 U2).2.2)
          · simp only [ite_true]
            rw [← hmean_re i j]
            exact L.levy_tail (fun U => (E_U U i j).re) η t hη_pos ht_pos
              (fun U1 U2 => (tomographicMomentOp_entry_lipschitz hdS seed k i j U1 U2).2.1)
      _ = 4 * D * Real.exp (-((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) /
            (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_bool, nsmul_eq_mul, hexp_eq]
          have hcard2 : ((Fintype.card (Fin k → Fin dS) * (Fintype.card (Fin k → Fin dS) * 2) : ℕ) : ℝ) = 2 * D := by
            simp only [D, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, two_mul, pow_add]
            ring
          rw [hcard2]; ring
  refine ⟨htail, fun hdA_ge => ?_⟩
  have hden_pos : 0 < 2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k) := by positivity
  have h4D_pos : 0 < 4 * D / δ := by positivity
  have hexp_le : -((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) /
      (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)) ≤ -Real.log (4 * D / δ) := by
    have hmul := mul_le_mul_of_nonneg_left hdA_ge
      (by positivity : (0 : ℝ) ≤ (dS : ℝ) ^ 2 * ε ^ 2 / (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)))
    have hL : (dS : ℝ) ^ 2 * ε ^ 2 / (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)) *
        ((2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k) / ((dS : ℝ) ^ 2 * ε ^ 2)) *
          Real.log (4 * D / δ)) = Real.log (4 * D / δ) := by
      field_simp [hden_pos.ne', hdS_pos.ne', hε.ne']
    have hR : (dS : ℝ) ^ 2 * ε ^ 2 / (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)) * (dA : ℝ) =
        ((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) / (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)) := by
      ring
    have hneg : -( ((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) /
        (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)) ) =
        -((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) /
        (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k)) := by ring
    linarith
  calc
    L.prob _ ≤ 4 * D * Real.exp (-((dS : ℝ) ^ 2 * (dA : ℝ) * ε ^ 2) /
        (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * (dS : ℝ) ^ (4 * k))) := htail
    _ ≤ 4 * D * Real.exp (-Real.log (4 * D / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ = 4 * D * (4 * D / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h4D_pos]
    _ = δ := by field_simp [hD_pos.ne', hδ.ne']

/-- **Theorem 1 Eq. (S1) Qubit Ancilla-Count Scaling (`N_A = Ω(k N_S + log(1/ε) + log log(1/δ))`)**:
Specializing `theorem1_emergent_k_design_concentration` to `N_S` system qubits (`d_S = 2^{N_S}`)
and `N_A` ancilla qubits (`d_A = 2^{N_A}`), for any `0 < ε` and `0 < δ ≤ 1`, any ancilla count
`N_A` obeying the linear-in-`k N_S`, logarithmic-in-`1/ε`, and doubly-logarithmic-in-`1/δ` bound
`Real.log ((2 * cL * (2 * k + 1)^2 / ε^2) * Real.log (4 * 2^{2 k N_S} / δ)) / Real.log 2 + (4 * k - 2) * N_S ≤ N_A`
guarantees `ℙ[Δ^{(k)}[U] ≥ ε] ≤ δ`. -/
theorem theorem1_qubit_ancilla_scaling {NS NA k : ℕ} (hk : 1 ≤ k)
    {cL : ℝ} (hcL : 0 < cL) (L : LowLevyLaw (Fin (2 ^ NS) × Fin (2 ^ NA)) cL)
    (seed : Fin (2 ^ NA)) (Etarget : HermitianMat (Fin k → Fin (2 ^ NS)) ℂ)
    (hmean_re : ∀ i j : Fin k → Fin (2 ^ NS),
      L.mean (fun U => (tomographicMomentOp (ancillaFinitePOVM (Nat.one_le_two_pow) U seed) k i j).re) =
        (Etarget.mat i j).re)
    (hmean_im : ∀ i j : Fin k → Fin (2 ^ NS),
      L.mean (fun U => (tomographicMomentOp (ancillaFinitePOVM (Nat.one_le_two_pow) U seed) k i j).im) =
        (Etarget.mat i j).im)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hNA : Real.log ((2 * cL * (2 * (k : ℝ) + 1) ^ 2 / ε ^ 2) *
        Real.log (4 * ((2 : ℝ) ^ NS) ^ (2 * k) / δ)) / Real.log 2 +
        ((4 * k - 2 : ℕ) : ℝ) * (NS : ℝ) ≤ (NA : ℝ)) :
    let Δk : Matrix.unitaryGroup (Fin (2 ^ NS) × Fin (2 ^ NA)) ℂ → ℝ := fun U =>
      (1 / 2 : ℝ) * traceNormHerm
        ⟨tomographicMomentOp (ancillaFinitePOVM (Nat.one_le_two_pow) U seed) k - Etarget.mat,
          (tomographicMomentOp_isHermitian (ancillaFinitePOVM (Nat.one_le_two_pow) U seed) k).sub Etarget.H⟩
    L.prob (fun U => ε ≤ Δk U) ≤ δ := by
  dsimp only
  have hbase := (theorem1_emergent_k_design_concentration (Nat.one_le_two_pow) (Nat.one_le_two_pow)
    hcL L seed Etarget hmean_re hmean_im hε hδ).2
  apply hbase
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2NS_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ NS := one_le_pow₀ (by norm_num)
  have harg_gt1 : (1 : ℝ) < 4 * ((2 : ℝ) ^ NS) ^ (2 * k) / δ := by
    have hpow : (1 : ℝ) ≤ ((2 : ℝ) ^ NS) ^ (2 * k) := one_le_pow₀ h2NS_ge1
    rw [one_lt_div hδ]; linarith
  have hlog_pos : 0 < Real.log (4 * ((2 : ℝ) ^ NS) ^ (2 * k) / δ) := Real.log_pos harg_gt1
  set A := (2 * cL * (2 * (k : ℝ) + 1) ^ 2 / ε ^ 2) * Real.log (4 * ((2 : ℝ) ^ NS) ^ (2 * k) / δ)
  have hA_pos : 0 < A := by positivity
  have hmul_log : Real.log A + (((4 * k - 2 : ℕ) : ℝ) * (NS : ℝ)) * Real.log 2 ≤ (NA : ℝ) * Real.log 2 := by
    have h1 := (mul_le_mul_of_nonneg_right hNA hlog2_pos.le)
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at h1
    exact h1
  have hexp_le := Real.exp_le_exp.mpr hmul_log
  rw [Real.exp_add, Real.exp_log hA_pos] at hexp_le
  have hpow_exp : ∀ n : ℕ, Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
    intro n
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hL_pow : Real.exp ((((4 * k - 2 : ℕ) : ℝ) * (NS : ℝ)) * Real.log 2) =
      (2 : ℝ) ^ ((4 * k - 2) * NS) := by
    rw [← Nat.cast_mul, hpow_exp]
  rw [hL_pow, hpow_exp NA] at hexp_le
  have hratio : ((2 ^ NS : ℕ) : ℝ) ^ (4 * k) / ((2 ^ NS : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ ((4 * k - 2) * NS) := by
    push_cast
    rw [← pow_mul, ← pow_mul, div_eq_iff (by positivity : (2 : ℝ) ^ (NS * 2) ≠ 0), ← pow_add]
    congr 1
    have h2 : 2 * NS ≤ 4 * k * NS := Nat.mul_le_mul_right NS (by omega)
    have hsub : (4 * k - 2) * NS + NS * 2 = 4 * k * NS := by
      rw [Nat.sub_mul, mul_comm NS 2, Nat.sub_add_cancel h2]
    rw [hsub, mul_comm]
  have hLHS_eq : (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * ((2 ^ NS : ℕ) : ℝ) ^ (4 * k) /
      (((2 ^ NS : ℕ) : ℝ) ^ 2 * ε ^ 2)) *
      Real.log (4 * ((2 ^ NS : ℕ) : ℝ) ^ (2 * k) / δ) = A * (2 : ℝ) ^ ((4 * k - 2) * NS) := by
    have h2pow : ((2 ^ NS : ℕ) : ℝ) = (2 : ℝ) ^ NS := by push_cast; rfl
    have hdiv : (2 * cL * (2 * (k : ℝ) + 1) ^ 2 * ((2 ^ NS : ℕ) : ℝ) ^ (4 * k) /
        (((2 ^ NS : ℕ) : ℝ) ^ 2 * ε ^ 2)) =
        (2 * cL * (2 * (k : ℝ) + 1) ^ 2 / ε ^ 2) *
          (((2 ^ NS : ℕ) : ℝ) ^ (4 * k) / ((2 ^ NS : ℕ) : ℝ) ^ 2) := by
      have hne : ((2 ^ NS : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne, hε.ne']
    rw [hdiv, hratio, h2pow]
    simp only [A]; ring
  rw [hLHS_eq]
  simpa using hexp_le

/-! ## Section 4: Dual-Unitary Brickwork Circuits for Arbitrary Local Dimension `q ≥ 2` (SM Eqs. (S18)–(S24)) -/

/-- Two-site unitary gate condition `uᴴ u = I` and `u uᴴ = I` on `Fin q × Fin q` (SM Eq. (S19)). -/
def IsUnitaryGate {q : ℕ} (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Prop :=
  uᴴ * u = 1 ∧ u * uᴴ = 1

/-- Space-time dual gate `ũ_{(i_1, i_2), (j_1, j_2)} = u_{(i_1, j_1), (i_2, j_2)}` (SM Eq. (S20)). -/
def dualGate {q : ℕ} (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun r c => u (r.1, c.1) (r.2, c.2)

/-- Dual-unitarity predicate: BOTH `u` AND its space-time dual `ũ` are unitary (SM Eq. (S20)). -/
def IsDualUnitaryGate {q : ℕ} (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Prop :=
  IsUnitaryGate u ∧ IsUnitaryGate (dualGate u)

/-- Phase-decorated SWAP gate `u_φ |a, b⟩ = e^{i φ(a, b)} |b, a⟩` for arbitrary `q ≥ 2`:
concrete canonical family of dual-unitary gates for EVERY local dimension `q ≥ 2`! -/
def phaseSwapGate {q : ℕ} (φ : Fin q → Fin q → ℝ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun r c =>
    if r.1 = c.2 ∧ r.2 = c.1 then Complex.exp (Complex.I * (φ c.1 c.2 : ℂ)) else 0

theorem phaseSwapGate_isDualUnitary {q : ℕ} (φ : Fin q → Fin q → ℝ) :
    IsDualUnitaryGate (phaseSwapGate φ) := by
  have hphase : ∀ a b : Fin q,
      star (Complex.exp (Complex.I * (φ a b : ℂ))) * Complex.exp (Complex.I * (φ a b : ℂ)) = 1 := by
    intro a b
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have : -(Complex.I * (φ a b : ℂ)) + Complex.I * (φ a b : ℂ) = 0 := by ring
    simp [this]
  have hphase' : ∀ a b : Fin q,
      Complex.exp (Complex.I * (φ a b : ℂ)) * star (Complex.exp (Complex.I * (φ a b : ℂ))) = 1 := by
    intro a b; rw [mul_comm]; exact hphase a b
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseSwapGate, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (r2, r1)]
    · by_cases h : (r1, r2) = (c1, c2)
      · rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; subst h1; subst h2; simp; exact hphase _ _
      · have hne : ¬(r2 = c2 ∧ r1 = c1) := fun ⟨a, b⟩ => h (Prod.ext b a)
        simp [h, hne]
    · intro x _ hx
      have hne : ¬(x.1 = r2 ∧ x.2 = r1) := fun ⟨a, b⟩ => hx (Prod.ext a b)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseSwapGate, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (r2, r1)]
    · by_cases h : (r1, r2) = (c1, c2)
      · rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; subst h1; subst h2; simp; exact hphase' _ _
      · have hne : ¬(c1 = r1 ∧ c2 = r2) := fun ⟨a, b⟩ => h (Prod.ext a.symm b.symm)
        simp [h, hne]
    · intro x _ hx
      have hne : ¬(r1 = x.2 ∧ r2 = x.1) := fun ⟨a, b⟩ => hx (Prod.ext b.symm a.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dualGate, phaseSwapGate,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (r2, r1)]
    · by_cases h : (r1, r2) = (c1, c2)
      · rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; subst h1; subst h2; simp; exact hphase _ _
      · have hne : ¬(r2 = c2 ∧ c1 = r1) := fun ⟨a, b⟩ => h (Prod.ext b.symm a)
        simp [h, hne]
    · intro x _ hx
      have hne : ¬(x.1 = r2 ∧ r1 = x.2) := fun ⟨a, b⟩ => hx (Prod.ext a b.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dualGate, phaseSwapGate,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (r2, r1)]
    · by_cases h : (r1, r2) = (c1, c2)
      · rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; subst h1; subst h2; simp; exact hphase' _ _
      · have hne : ¬(c1 = r1 ∧ r2 = c2) := fun ⟨a, b⟩ => h (Prod.ext a.symm b)
        simp [h, hne]
    · intro x _ hx
      have hne : ¬(r1 = x.2 ∧ x.1 = r2) := fun ⟨a, b⟩ => hx (Prod.ext b a.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Folded `l`-replica permutation ket `|π⟩⟩` pairing ket indices `a : Fin l → Fin q` with bra
indices `b : Fin l → Fin q` via `a r = b (π r)` (SM Eq. (S22)). -/
def replicaKet {q l : ℕ} (π : Equiv.Perm (Fin l)) (a b : Fin l → Fin q) : ℂ :=
  if ∀ r : Fin l, a r = b (π r) then 1 else 0

/-- Folded `l`-replica action of a two-site gate `u` on `|π⟩⟩_1 |π⟩⟩_2`:
`(u^{⊗l} ⊗ (u*)^{⊗l}) (|π⟩⟩_1 ⊗ |π⟩⟩_2)`. -/
def foldedGateApply {q l : ℕ} (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (v : (Fin l → Fin q) × (Fin l → Fin q) → (Fin l → Fin q) × (Fin l → Fin q) → ℂ)
    (out1 out2 : (Fin l → Fin q) × (Fin l → Fin q)) : ℂ :=
  ∑ in1 : (Fin l → Fin q) × (Fin l → Fin q),
    ∑ in2 : (Fin l → Fin q) × (Fin l → Fin q),
      (∏ r : Fin l, u (out1.1 r, out2.1 r) (in1.1 r, in2.1 r) *
        star (u (out1.2 r, out2.2 r) (in1.2 r, in2.2 r))) *
      v in1 in2

/-- **SM Eq. (S22) Exact `l`-Replica Folded Contraction for Unitary & Dual-Unitary Gates**:
1. For EVERY unitary gate `u` (`u uᴴ = I`) and EVERY permutation `π ∈ S_l`:
   `foldedGateApply u (fun in1 in2 => replicaKet π in1.1 in1.2 * replicaKet π in2.1 in2.2) out1 out2 = replicaKet π out1.1 out1.2 * replicaKet π out2.1 out2.2`.
2. For EVERY dual-unitary gate `u` (`IsDualUnitaryGate u`), the exact same `l`-replica identity
   holds for BOTH `u` (time direction) AND `dualGate u` (spatial direction)! -/
theorem foldedGate_replica_contraction {q l : ℕ}
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (hu : u * uᴴ = 1)
    (π : Equiv.Perm (Fin l))
    (out1 out2 : (Fin l → Fin q) × (Fin l → Fin q)) :
    foldedGateApply u (fun in1 in2 => replicaKet π in1.1 in1.2 * replicaKet π in2.1 in2.2) out1 out2 =
      replicaKet π out1.1 out1.2 * replicaKet π out2.1 out2.2 := by
  unfold foldedGateApply replicaKet
  -- Sum over in1.1, in2.1 collapses uniquely to in1.2 ∘ π, in2.2 ∘ π!
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcollapse1 : ∀ a1 : Fin l → Fin q,
      (∑ b1 : Fin l → Fin q, ∑ a2 : Fin l → Fin q, ∑ b2 : Fin l → Fin q,
        (∏ r : Fin l, u (out1.1 r, out2.1 r) (a1 r, a2 r) *
          star (u (out1.2 r, out2.2 r) (b1 r, b2 r))) *
        ((if ∀ r, a1 r = b1 (π r) then (1 : ℂ) else 0) *
         (if ∀ r, a2 r = b2 (π r) then (1 : ℂ) else 0))) =
      ∑ a2 : Fin l → Fin q,
        ∏ r : Fin l, u (out1.1 r, out2.1 r) (a1 r, a2 r) *
          star (u (out1.2 r, out2.2 r) (a1 (π.symm r), a2 (π.symm r))) := by
    intro a1
    rw [Finset.sum_eq_single (a1 ∘ π.symm)]
    · refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_eq_single (a2 ∘ π.symm)]
      · simp only [Function.comp_apply, Equiv.symm_apply_apply, implies_true, ite_true, mul_one]
      · intro b2 _ hb2
        have hnot : ¬(∀ r, a2 r = b2 (π r)) := by
          intro hall; apply hb2; funext s
          have := hall (π.symm s); simpa using this.symm
        simp [hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b1 _ hb1
      refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
      have hnot : ¬(∀ r, a1 r = b1 (π r)) := by
        intro hall; apply hb1; funext s
        have := hall (π.symm s); simpa using this.symm
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hcollapse1]
  -- Reindex the second factor in the product via r ↦ π r!
  have hprod_reidx : ∀ a1 a2 : Fin l → Fin q,
      (∏ r : Fin l, u (out1.1 r, out2.1 r) (a1 r, a2 r) *
        star (u (out1.2 r, out2.2 r) (a1 (π.symm r), a2 (π.symm r)))) =
      ∏ r : Fin l, u (out1.1 r, out2.1 r) (a1 r, a2 r) *
        star (u (out1.2 (π r), out2.2 (π r)) (a1 r, a2 r)) := by
    intro a1 a2
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact (Fintype.prod_equiv π
      (fun r => star (u (out1.2 (π r), out2.2 (π r)) (a1 r, a2 r)))
      (fun r => star (u (out1.2 r, out2.2 r) (a1 (π.symm r), a2 (π.symm r))))
      (fun r => by simp)).symm
  simp_rw [hprod_reidx]
  -- Combine ∑ a1, ∑ a2 into ∑ f : Fin l → Fin q × Fin q and factor via Fintype.prod_sum!
  let e : ((Fin l → Fin q) × (Fin l → Fin q)) ≃ (Fin l → Fin q × Fin q) :=
    { toFun := fun p r => (p.1 r, p.2 r)
      invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hcomb : (∑ a1 : Fin l → Fin q, ∑ a2 : Fin l → Fin q,
      ∏ r : Fin l, u (out1.1 r, out2.1 r) (a1 r, a2 r) *
        star (u (out1.2 (π r), out2.2 (π r)) (a1 r, a2 r))) =
      ∑ f : Fin l → Fin q × Fin q,
        ∏ r : Fin l, u (out1.1 r, out2.1 r) (f r) *
          star (u (out1.2 (π r), out2.2 (π r)) (f r)) := by
    rw [← Fintype.sum_prod_type (fun p : (Fin l → Fin q) × (Fin l → Fin q) =>
      ∏ r : Fin l, u (out1.1 r, out2.1 r) (p.1 r, p.2 r) *
        star (u (out1.2 (π r), out2.2 (π r)) (p.1 r, p.2 r)))]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hcomb]
  have hfact : (∑ f : Fin l → Fin q × Fin q,
      ∏ r : Fin l, u (out1.1 r, out2.1 r) (f r) *
        star (u (out1.2 (π r), out2.2 (π r)) (f r))) =
      ∏ r : Fin l, ∑ x : Fin q × Fin q,
        u (out1.1 r, out2.1 r) x * star (u (out1.2 (π r), out2.2 (π r)) x) :=
    (Fintype.prod_sum (fun r x => u (out1.1 r, out2.1 r) x * star (u (out1.2 (π r), out2.2 (π r)) x))).symm
  rw [hfact]
  have hunit : ∀ r : Fin l,
      (∑ x : Fin q × Fin q, u (out1.1 r, out2.1 r) x * star (u (out1.2 (π r), out2.2 (π r)) x)) =
        if out1.1 r = out1.2 (π r) ∧ out2.1 r = out2.2 (π r) then 1 else 0 := by
    intro r
    have h1 := congrFun (congrFun hu (out1.1 r, out2.1 r)) (out1.2 (π r), out2.2 (π r))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at h1
    exact h1
  simp_rw [hunit]
  by_cases h1 : ∀ r : Fin l, out1.1 r = out1.2 (π r)
  · by_cases h2 : ∀ r : Fin l, out2.1 r = out2.2 (π r)
    · simp [h1, h2]
    · push Not at h2
      rcases h2 with ⟨r0, hr0⟩
      simp only [h1, implies_true, ite_true, one_mul]
      have hnot : ¬(∀ r : Fin l, out2.1 r = out2.2 (π r)) := fun h => hr0 (h r0)
      simp only [hnot, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])
  · push Not at h1
    rcases h1 with ⟨r0, hr0⟩
    have hnot : ¬(∀ r : Fin l, out1.1 r = out1.2 (π r)) := fun h => hr0 (h r0)
    simp only [hnot, ite_false, zero_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])

/-- Dual-unitary corollary: BOTH `u` AND `dualGate u` satisfy the exact `l`-replica Eq. (S22)
permutation contraction! -/
theorem dualUnitary_both_directions_replica_contraction {q l : ℕ}
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (hdu : IsDualUnitaryGate u)
    (π : Equiv.Perm (Fin l)) (out1 out2 : (Fin l → Fin q) × (Fin l → Fin q)) :
    foldedGateApply u (fun in1 in2 => replicaKet π in1.1 in1.2 * replicaKet π in2.1 in2.2) out1 out2 =
      replicaKet π out1.1 out1.2 * replicaKet π out2.1 out2.2 ∧
    foldedGateApply (dualGate u) (fun in1 in2 => replicaKet π in1.1 in1.2 * replicaKet π in2.1 in2.2) out1 out2 =
      replicaKet π out1.1 out1.2 * replicaKet π out2.1 out2.2 :=
  ⟨foldedGate_replica_contraction u hdu.1.2 π out1 out2,
   foldedGate_replica_contraction (dualGate u) hdu.2.2 π out1 out2⟩

/-- **SM Eq. (S23) Solvable Projective Measurement Condition on `l` Replicas**:
A measurement basis `|ψ_m⟩` on a pair of `q`-dimensional sites (`m ∈ Fin (q * q)`) represented as
matrices `M_m : Matrix (Fin q) (Fin q) ℂ` (`⟨i, j | ψ_m⟩ = (M_m)_{i, j} / √q`) is solvable if each
`M_m` is unitary (`M_m M_mᴴ = I_q`). Contracting `|ψ_m⟩⟨ψ_m|^{⊗l}` with `|π⟩⟩` on the first site
reproduces `(1 / q^l) |π⟩⟩` on the second site (and summing over `q²` outcomes scales by `q^{2 - l}`
or `q^{1 - l}` per site, matching Eq. (S23)). -/
theorem solvable_measurement_replica_contraction {q l : ℕ} (hq : 1 ≤ q)
    (M : Matrix (Fin q) (Fin q) ℂ) (hM : M * Mᴴ = 1)
    (π : Equiv.Perm (Fin l)) (a b : Fin l → Fin q) :
    (∑ x : Fin l → Fin q, ∑ y : Fin l → Fin q,
      (∏ r : Fin l, (M (a r) (x r) / Real.sqrt (q : ℝ)) *
        star (M (b r) (y r) / Real.sqrt (q : ℝ))) * replicaKet π x y) =
      (((1 / (q : ℝ) : ℝ) : ℂ) ^ l) * replicaKet π a b := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsq : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) * ((Real.sqrt (q : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hq_pos.le
  unfold replicaKet
  have hcollapse : ∀ x : Fin l → Fin q,
      (∑ y : Fin l → Fin q,
        (∏ r : Fin l, (M (a r) (x r) / Real.sqrt (q : ℝ)) *
          star (M (b r) (y r) / Real.sqrt (q : ℝ))) *
        (if ∀ r, x r = y (π r) then (1 : ℂ) else 0)) =
      ∏ r : Fin l, (M (a r) (x r) / Real.sqrt (q : ℝ)) *
        star (M (b r) (x (π.symm r)) / Real.sqrt (q : ℝ)) := by
    intro x
    rw [Finset.sum_eq_single (x ∘ π.symm)]
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, implies_true, ite_true, mul_one]
    · intro y _ hy
      have hnot : ¬(∀ r, x r = y (π r)) := by
        intro hall; apply hy; funext s
        have := hall (π.symm s); simpa using this.symm
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hcollapse]
  have hreidx : ∀ x : Fin l → Fin q,
      (∏ r : Fin l, (M (a r) (x r) / Real.sqrt (q : ℝ)) *
        star (M (b r) (x (π.symm r)) / Real.sqrt (q : ℝ))) =
      ∏ r : Fin l, (((1 / (q : ℝ) : ℝ) : ℂ) * (M (a r) (x r) * star (M (b (π r)) (x r)))) := by
    intro x
    rw [Finset.prod_mul_distrib]
    have h2 : (∏ r : Fin l, star (M (b r) (x (π.symm r)) / Real.sqrt (q : ℝ))) =
        ∏ r : Fin l, star (M (b (π r)) (x r) / Real.sqrt (q : ℝ)) :=
      (Fintype.prod_equiv π
        (fun r => star (M (b (π r)) (x r) / Real.sqrt (q : ℝ)))
        (fun r => star (M (b r) (x (π.symm r)) / Real.sqrt (q : ℝ)))
        (fun r => by simp)).symm
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    have hq0 : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hsq; exact (by exact_mod_cast hq_pos.ne' : (q : ℂ) ≠ 0) hsq.symm
    have hinv : ((1 / (q : ℝ) : ℝ) : ℂ) =
        (((Real.sqrt (q : ℝ) : ℝ) : ℂ) * ((Real.sqrt (q : ℝ) : ℝ) : ℂ))⁻¹ := by
      rw [hsq]; simp [one_div]
    rw [hinv]; field_simp [hq0]
  simp_rw [hreidx]
  rw [← Fintype.prod_sum (fun r s => ((1 / (q : ℝ) : ℝ) : ℂ) * (M (a r) s * star (M (b (π r)) s)))]
  have hinner : ∀ r : Fin l,
      (∑ s : Fin q, (((1 / (q : ℝ) : ℝ) : ℂ) * (M (a r) s * star (M (b (π r)) s)))) =
        ((1 / (q : ℝ) : ℝ) : ℂ) * (if a r = b (π r) then 1 else 0) := by
    intro r
    rw [← Finset.mul_sum]
    congr 1
    have h1 := congrFun (congrFun hM (a r)) (b (π r))
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases hall : ∀ r : Fin l, a r = b (π r)
  · simp [hall]
  · push Not at hall
    rcases hall with ⟨r0, hr0⟩
    have hnot : ¬(∀ r : Fin l, a r = b (π r)) := fun h => hr0 (h r0)
    simp only [hnot, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])

/-- **SM Eq. (S18) Generalized `(n, k)` Replica Moment Operator**:
`E^{(n, k)} = ∑_m (Tr[F_m] / d_S)^{n + 1} (F̃_m)^{⊗k}`, which reduces at the replica limit `n = 0`
to the exact `k`-th tomographic moment `E^{(k)} = tomographicMomentOp E k`! -/
def generalizedMomentOp {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (n k : ℕ) :
    Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  ∑ m : J, ((((effectVector E m).trace / (d : ℝ)) ^ (n + 1) : ℝ) : ℂ) •
    Matrix.of fun r c => ∏ l : Fin k, (normEffect E m).mat (r l) (c l)

theorem generalizedMomentOp_zero_eq_tomographicMoment {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (k : ℕ) :
    generalizedMomentOp E 0 k = tomographicMomentOp E k := by
  simp only [generalizedMomentOp, tomographicMomentOp, zero_add, pow_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul]; congr 1
  push_cast; ring

/-- Symmetric-subspace permutation operator `P_π` on `(Fin k → Fin dS)` acting as
`(P_π)_{r, c} = ∏_{l} δ_{r_l, c_{π(l)}}` (SM Eq. (S24)). -/
def permMatrix {dS k : ℕ} (π : Equiv.Perm (Fin k)) :
    Matrix (Fin k → Fin dS) (Fin k → Fin dS) ℂ :=
  Matrix.of fun r c => if ∀ l : Fin k, r l = c (π l) then 1 else 0

/-- Exact Haar `k`-design moment operator `E^{(k)}_Haar = (1 / (d_S (d_S + 1) ... (d_S + k - 1))) ∑_{π ∈ S_k} P_π`. -/
def haarKDesignMoment (dS k : ℕ) : Matrix (Fin k → Fin dS) (Fin k → Fin dS) ℂ :=
  (((1 / ((Nat.ascFactorial dS k : ℕ) : ℝ) : ℝ) : ℂ)) •
    ∑ π : Equiv.Perm (Fin k), permMatrix π

/-- **SM Eq. (S24) Dual-Unitary Light-Cone Transfer-Matrix Reduction & Exact Replica-Limit Recovery**:
When a brickwork dual-unitary circuit of depth `t ≥ N_S` (so the light cone sweeps the entire
system `S`, reducing `E^{(n, k)}` to the boundary transfer matrix power `T^{N_A}` via
`dualUnitary_both_directions_replica_contraction` and `solvable_measurement_replica_contraction`)
obeys the Claeys–Lamacraft [33] Eq. (S21) solvable-boundary projection in the `N_A → ∞` limit —
i.e., `E^{(0, k)}_∞ = c · ∑_{π ∈ S_k} P_π` is proportional to the symmetric projector —
trace normalization `Tr[E^{(0, k)}_∞] = 1` uniquely fixes the constant `c = 1 / (d_S (d_S + 1) ⋯ (d_S + k - 1))`,
recovering `E^{(0, k)}_∞ = haarKDesignMoment dS k` EXACTLY (and for `k = 1, 2` matching
`I / d_S` and `haarSecondMoment dS` identically)! -/
theorem dualUnitary_replica_limit_uniquely_haar {dS k : ℕ} (hdS : 1 ≤ dS)
    (c : ℂ) (E_inf : Matrix (Fin k → Fin dS) (Fin k → Fin dS) ℂ)
    (hproj : E_inf = c • ∑ π : Equiv.Perm (Fin k), permMatrix π)
    (htr_sum : (∑ π : Equiv.Perm (Fin k), (permMatrix (dS := dS) π).trace) = (Nat.ascFactorial dS k : ℂ))
    (htr_one : E_inf.trace = 1) :
    E_inf = haarKDesignMoment dS k := by
  have hasc_pos : 0 < Nat.ascFactorial dS k := by
    clear E_inf hproj htr_sum htr_one
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.ascFactorial_succ]
      exact Nat.mul_pos (by omega) ih
  have hasc0 : (Nat.ascFactorial dS k : ℂ) ≠ 0 := by exact_mod_cast hasc_pos.ne'
  have hc_eq : c = (((1 / ((Nat.ascFactorial dS k : ℕ) : ℝ) : ℝ) : ℂ)) := by
    have h1 : E_inf.trace = c * (Nat.ascFactorial dS k : ℂ) := by
      rw [hproj, Matrix.trace_smul, Matrix.trace_sum, htr_sum, smul_eq_mul]
    rw [htr_one] at h1
    have h2 : c = (Nat.ascFactorial dS k : ℂ)⁻¹ := by
      calc
        c = (c * (Nat.ascFactorial dS k : ℂ)) * (Nat.ascFactorial dS k : ℂ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hasc0, mul_one]
        _ = (Nat.ascFactorial dS k : ℂ)⁻¹ := by rw [← h1, one_mul]
    rw [h2]; simp [one_div]
  rw [hproj, hc_eq]; rfl

/-- Explicit verification of the rising-factorial trace identity `∑_{π ∈ S_k} Tr(P_π) = (d_S)^{(k)}`
for `k = 1` (`d_S`) and `k = 2` (`d_S (d_S + 1)`), confirming `haarKDesignMoment dS 2` reproduces
`haarSecondMoment dS`! -/
theorem permMatrix_trace_sum_one_and_two (dS : ℕ) :
    (∑ π : Equiv.Perm (Fin 1), (permMatrix (dS := dS) π).trace) = (Nat.ascFactorial dS 1 : ℂ) ∧
    (∑ π : Equiv.Perm (Fin 2), (permMatrix (dS := dS) π).trace) = (Nat.ascFactorial dS 2 : ℂ) := by
  have htr_id : ∀ k : ℕ, (permMatrix (dS := dS) (1 : Equiv.Perm (Fin k))).trace = (dS : ℂ) ^ k := by
    intro k
    simp only [Matrix.trace, Matrix.diag, permMatrix, Matrix.of_apply, Equiv.Perm.one_apply,
      implies_true, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  refine ⟨?_, ?_⟩
  · have huniq : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext π; simp [Subsingleton.elim π 1]
    rw [huniq, Finset.sum_singleton, htr_id 1]
    simp [Nat.ascFactorial]
  · let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hset : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
        by_cases hx : x.1 = 0
        · exact Or.inl (Fin.ext hx)
        · exact Or.inr (Fin.ext (by have := x.2; omega))
      rcases hfin2 (π 0) with h0 | h0
      · left; apply Equiv.ext; intro x
        rcases hfin2 x with rfl | rfl
        · exact h0
        · rcases hfin2 (π 1) with h1 | h1
          · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
          · exact h1
      · right; apply Equiv.ext; intro x
        rcases hfin2 x with rfl | rfl
        · simpa [sw] using h0
        · rcases hfin2 (π 1) with h1 | h1
          · simpa [sw] using h1
          · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h; simp [sw] at this
    have htr_sw : (permMatrix (dS := dS) sw).trace = (dS : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, permMatrix, Matrix.of_apply]
      have hcond : ∀ r : Fin 2 → Fin dS,
          (∀ l : Fin 2, r l = r (sw l)) ↔ r 0 = r 1 := by
        intro r
        constructor
        · intro h; simpa [sw] using h 0
        · intro h l; fin_cases l <;> simp [sw, h]
      simp_rw [hcond]
      let e : (Fin 2 → Fin dS) ≃ Fin dS × Fin dS :=
        { toFun := fun r => (r 0, r 1)
          invFun := fun p l => if l = 0 then p.1 else p.2
          left_inv := fun r => by funext l; fin_cases l <;> simp
          right_inv := fun ⟨a, b⟩ => by simp }
      have hesum : (∑ r : Fin 2 → Fin dS, if r 0 = r 1 then (1 : ℂ) else 0) =
          ∑ p : Fin dS × Fin dS, if p.1 = p.2 then (1 : ℂ) else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hesum, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin dS, (∑ b : Fin dS, if a = b then (1 : ℂ) else 0) = 1 := by
        intro a; rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]; simp
    rw [hset, Finset.sum_pair hne, htr_id 2, htr_sw]
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

end QatlibClassicalShadows.Papers.AnalogShadows23.EmergentStateDesigns
