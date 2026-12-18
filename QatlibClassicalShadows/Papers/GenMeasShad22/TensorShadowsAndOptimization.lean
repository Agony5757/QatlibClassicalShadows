/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.GenMeasShad22.NoiseAndOctahedronOptimality
public import QatlibClassicalShadows.Papers.HomodyneShad25.VarianceAndMultimode
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tensor-Product Local POVM Shadows and Many-Body Optimization Complexity

Formalizes `c011` (`math`, `circuit`, `resource`) and `c012` (`asymptotic`) of [GenMeasShad22]
(`2205.08990v2`, Nguyen, Bönsel, Steinberg, and Gühne, *Optimising shadow tomography with
generalised measurements*, Phys. Rev. Lett. 129, 220502 (2022), pp. 4–5, Eq. (8)):

1. **Tensor-product local POVM shadows (`c011`, p. 4 Eq. (8))**:
   - Exact equivalence `lsShadowNormSq_eq_shadowNorm` bridging `lsMomentOp` / `lsShadowNormSq` to
     `HomodyneShad25.HomodynePOVMAndShadow.varOp` / `shadowNorm`.
   - Joint local product POVM `tensorEffect E k = ⊗_i E_i(k_i)` and joint tensor-product
     least-squares snapshot `tensorLSShadow E hic k = ⊗_i ρ̂_{i, k_i}` (Eq. (8)).
   - Exact frame factorization `tensorFrameOp_product`: `C_{E_tot}(⊗_i A_i) = ⊗_i C_{E_i}(A_i)`,
     proving `C_{E_tot}(⊗_i ρ̂_{i, k_i}) = ⊗_i E_i(k_i)` — so Eq. (8) is the exact least-squares
     inverse of the joint product POVM.
   - Unbiased reconstruction `tensorLSShadow_unbiased_arbitrary_state` for arbitrary (possibly
     entangled) `n`-subsystem density operators `ρ`.
   - Local product score identity `tensorLSShadow_product_score_local`:
     `Re Tr((⊗_i ρ̂_{i, k_i})(⊗_i X_i)) = ∏_i ⟪X_i, ρ̂_{i, k_i}⟫_ℝ`, certifying that product
     observable estimates are computed purely from local data without forming a `2^n × 2^n` matrix.
   - Exact product shadow-norm factorization (`‖X_tot‖_{E_tot}² = ∏_i ‖X_i‖_{E_i}²`), single-shot
     variance bound, support-`V` marginalized local estimator, Chebyshev and shared-record
     median-of-means sample complexity bounds, and local quantum-instrument realization
     (`tensorInstrument_realizes_tensorEffect`).
2. **Many-body optimization parameter count and linear complexity (`c012`, pp. 4–5)**:
   - Lower bound `ic_povm_outcomes_ge_dim_sq`: every IC-POVM on `ℂ^d` has at least `d²` outcomes
     (so `4^n ≤ N` for `n` qubits).
   - Unrestricted `n`-qubit `N`-outcome POVM real parameter count `(N - 1) * 4^n ≥ (4^n - 1) * 4^n`,
     proved to grow exponentially and asymptotically dominate EVERY polynomial `C * n^k`
     (`unrestricted_ic_params_dominates_any_poly`).
   - Restricted identical local `N`-outcome qubit POVM real parameter count `4 * (N - 1)` (constant
     in `n`), whose ratio to unrestricted parameters tends to `0` as `n → ∞`.
   - Exact factorized objective evaluation identity (`factorized_objective_exact_eq`) and explicit
     cost model `factorizedObjectiveCost N n m = localShadowSetupCost N + (localSiteNormCost N + 1) * n * m`,
     proved to be strictly linear (`Θ(n · m)`) in the qubit count `n` and observable count `m`,
     with asymptotic ratio to unrestricted `4^n` cost tending to `0` even for polynomially many
     observables `m(n) = n^k`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Topology Matrix
open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.FiniteStats.BornEstimator (largestEigenvalue)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.CvShadowPrec22.TensorMoments
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.HomodyneShad25.HomodynePOVMAndShadow
open QatlibClassicalShadows.Papers.HomodyneShad25.VarianceAndMultimode
open QatlibClassicalShadows.Papers.GenMeasShad22.GeneralPOVMAndSymmetry
open QatlibClassicalShadows.Papers.GenMeasShad22.NoiseAndOctahedronOptimality

namespace QatlibClassicalShadows.Papers.GenMeasShad22.TensorShadowsAndOptimization

/-! ## Section 1: Tensor-Product Local POVM Shadows & Factorized Estimation (`c011`, Eq. (8)) -/

/-- Exact bridge: `lsMomentOp E hic X` coincides with `varOp E (lsShadow E hic) X`, and
`lsShadowNormSq E hic X` coincides with `shadowNorm hd E (lsShadow E hic) X`. -/
theorem lsShadowNormSq_eq_shadowNorm {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d) [NeZero d]
    (E : FinitePOVM J d) (hic : IsICPOVM E) (X : HermitianMat (Fin d) ℂ) :
    lsMomentOp E hic X = varOp E (lsShadow E hic) X ∧
    lsShadowNormSq E hic X = shadowNorm hd E (lsShadow E hic) X := by
  refine ⟨rfl, ?_⟩
  unfold lsShadowNormSq shadowNorm largestEigenvalue
  rfl

/-- Joint product POVM effect `E_tot(k) = ⊗_{i : Fin n} E_i(k_i)` for `n` local measurements. -/
def tensorEffect {n : ℕ} {d : Fin n → ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)]
    (E : ∀ i, FinitePOVM (J i) (d i)) (k : ∀ i, J i) :
    Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ :=
  multiModeEffect E k

/-- Joint tensor-product least-squares classical shadow `ρ̂_tot(k) = ⊗_{i : Fin n} ρ̂_{i, k_i}`
(p. 4 Eq. (8)). -/
def tensorLSShadow {n : ℕ} {d : Fin n → ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)]
    (E : ∀ i, FinitePOVM (J i) (d i)) (hic : ∀ i, IsICPOVM (E i)) (k : ∀ i, J i) :
    Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ :=
  multiModeSnapshot (fun i => lsShadow (E i) (hic i)) k

private theorem productMatrix_mul_eq {n : ℕ} {d : Fin n → ℕ}
    (A B : ∀ i : Fin n, Operator (d i)) :
    productMatrix A * productMatrix B = productMatrix (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, productMatrix]
  have hterm (z : ∀ i, Fin (d i)) :
      (∏ i, A i (x i) (z i)) * (∏ i, B i (z i) (y i)) =
        ∏ i, (A i (x i) (z i) * B i (z i) (y i)) :=
    (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  exact (Fintype.prod_sum fun i a => A i (x i) a * B i a (y i)).symm

private theorem productMatrix_trace_eq {n : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Operator (d i)) :
    Matrix.trace (productMatrix A) = ∏ i : Fin n, Matrix.trace (A i) := by
  simp only [Matrix.trace, Matrix.diag_apply, productMatrix]
  exact (Fintype.prod_sum fun i a => A i a a).symm

private theorem productMatrix_sum_eq {n : ℕ} {d : Fin n → ℕ} {J : Fin n → Type}
    [∀ i, Fintype (J i)] (A : ∀ i : Fin n, J i → Operator (d i)) :
    (∑ k : ∀ i, J i, productMatrix fun i => A i (k i)) =
      productMatrix fun i => ∑ α : J i, A i α := by
  ext x y
  simp only [Matrix.sum_apply, productMatrix]
  exact (Fintype.prod_sum fun i α => A i α (x i) (y i)).symm

private theorem hermitian_trace_mul_eq_ofReal_inner {d : ℕ}
    (A B : HermitianMat (Fin d) ℂ) :
    Matrix.trace (A.mat * B.mat) = ((⟪A, B⟫_ℝ : ℝ) : ℂ) := by
  have him : (A.mat * B.mat).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (A.mat * B.mat).trace = (A.mat * B.mat).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.H.eq, B.H.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · exact (HermitianMat.inner_eq_re_trace A B).symm
  · exact him

/-- **Exact least-squares frame factorization (`c011`, Eq. (8))**:
The joint frame operator `C_{E_tot}(M) = ∑_k Tr(E_tot(k) M) E_tot(k)` factorizes on every product
operator `⊗_i A_i` as `C_{E_tot}(⊗_i A_i) = ⊗_i C_{E_i}(A_i)`. In particular,
`C_{E_tot}(⊗_i ρ̂_{i, l_i}) = ⊗_i E_i(l_i)`, certifying that the tensor product of local
least-squares shadows IS the exact least-squares shadow of the joint product POVM! -/
theorem tensorLSShadow_frame_factorizes {n : ℕ} {d : Fin n → ℕ} {J : Fin n → Type}
    [∀ i, Fintype (J i)] (E : ∀ i, FinitePOVM (J i) (d i)) (hic : ∀ i, IsICPOVM (E i)) :
    (∀ A : ∀ i, HermitianMat (Fin (d i)) ℂ,
      (∑ k : ∀ i, J i, Matrix.trace (tensorEffect E k * productMatrix fun i => (A i).mat) •
        tensorEffect E k) =
      productMatrix fun i => (lsFrameOp (E i) (A i)).mat) ∧
    (∀ l : ∀ i, J i,
      (∑ k : ∀ i, J i, Matrix.trace (tensorEffect E k * tensorLSShadow E hic l) •
        tensorEffect E k) =
      tensorEffect E l) := by
  have hfac : ∀ A : ∀ i, HermitianMat (Fin (d i)) ℂ,
      (∑ k : ∀ i, J i, Matrix.trace (tensorEffect E k * productMatrix fun i => (A i).mat) •
        tensorEffect E k) =
      productMatrix fun i => (lsFrameOp (E i) (A i)).mat := by
    intro A
    have hterm (k : ∀ i, J i) :
        Matrix.trace (tensorEffect E k * productMatrix fun i => (A i).mat) • tensorEffect E k =
          productMatrix fun i =>
            Matrix.trace ((E i).effect (k i) * (A i).mat) • (E i).effect (k i) := by
      unfold tensorEffect multiModeEffect
      rw [productMatrix_mul_eq, productMatrix_trace_eq]
      ext x y
      simp only [Matrix.smul_apply, productMatrix, smul_eq_mul, Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [productMatrix_sum_eq (fun i α => Matrix.trace ((E i).effect α * (A i).mat) • (E i).effect α)]
    congr 1
    funext i
    rw [lsFrameOp_apply, HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [HermitianMat.mat_smul]
    have htr : ((E i).effect α * (A i).mat).trace = ((⟪effectVector (E i) α, A i⟫_ℝ : ℝ) : ℂ) :=
      hermitian_trace_mul_eq_ofReal_inner (effectVector (E i) α) (A i)
    ext r c
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [htr]; rfl
  refine ⟨hfac, fun l => ?_⟩
  have h := hfac (fun i => lsShadow (E i) (hic i) (l i))
  have hls (i : Fin n) : lsFrameOp (E i) (lsShadow (E i) (hic i) (l i)) = effectVector (E i) (l i) := by
    rw [lsShadow, lsFrameOp_apply_lsFrameEquiv]
  change (∑ k : ∀ i, J i, Matrix.trace (tensorEffect E k *
      productMatrix fun i => (lsShadow (E i) (hic i) (l i)).mat) • tensorEffect E k) = tensorEffect E l
  rw [h]
  unfold tensorEffect multiModeEffect
  congr 1; funext i; rw [hls i]; rfl

/-- **Eq. (8) unbiasedness for arbitrary (possibly entangled) `n`-subsystem states (`c011`)**:
The joint Born expectation of `⊗_i ρ̂_{i, k_i}` equals `ρ` for EVERY density operator `ρ`. -/
theorem tensorLSShadow_unbiased_arbitrary_state {n : ℕ} {d : Fin n → ℕ} {J : Fin n → Type}
    [∀ i, Fintype (J i)] (E : ∀ i, FinitePOVM (J i) (d i)) (hic : ∀ i, IsICPOVM (E i))
    (ρ : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    (∑ k : ∀ i, J i, (Matrix.trace (ρ * tensorEffect E k)).re • tensorLSShadow E hic k) = ρ :=
  multiMode_snapshot_unbiased E (fun i => lsShadow (E i) (hic i))
    (fun i => lsShadow_isDualFrame (E i) (hic i)) ρ hρ_psd hρ_tr

/-- **Local product-score evaluation without forming the full density matrix (`c011`, p. 4 Eq. (8))**:
For ANY product observable `X_tot = ⊗_i X_i` and outcome string `k : ∀ i, J i`, the global trace
`Re Tr((⊗_i ρ̂_{i, k_i}) (⊗_i X_i))` equals the purely local product
`∏_{i : Fin n} ⟪X_i, ρ̂_{i, k_i}⟫_ℝ` (computable in `n` local evaluations!). -/
theorem tensorLSShadow_product_score_local {n : ℕ} {d : Fin n → ℕ} {J : Fin n → Type}
    [∀ i, Fintype (J i)] (E : ∀ i, FinitePOVM (J i) (d i)) (hic : ∀ i, IsICPOVM (E i))
    (X : ∀ i, HermitianMat (Fin (d i)) ℂ) (k : ∀ i, J i) :
    (Matrix.trace (tensorLSShadow E hic k * productMatrix fun i => (X i).mat)).re =
      ∏ i : Fin n, ⟪X i, lsShadow (E i) (hic i) (k i)⟫_ℝ := by
  unfold tensorLSShadow multiModeSnapshot
  rw [productMatrix_mul_eq, productMatrix_trace_eq]
  have hpt (i : Fin n) :
      Matrix.trace ((lsShadow (E i) (hic i) (k i)).mat * (X i).mat) =
        ((⟪X i, lsShadow (E i) (hic i) (k i)⟫_ℝ : ℝ) : ℂ) := by
    rw [hermitian_trace_mul_eq_ofReal_inner, real_inner_comm]
  simp_rw [hpt, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Product shadow-norm factorization, variance bound, and marginalized local estimator (`c011`)**:
1. Exact shadow-norm factorization `‖X̃_tot‖_∞ = ∏_i ‖X_i‖_{E_i}²`.
2. For ANY (possibly entangled) density state `ρ`, the local product score `∏_i ⟪X_i, ρ̂_{i, k_i}⟫`
   is unbiased for `Re Tr(ρ ⊗_i X_i)` and has variance `≤ ∏_i ‖X_i‖_{E_i}²`.
3. For any active subsystem set `V ⊆ Fin n`, the support-only local score `∏_{i ∈ V} ⟪X_i, ρ̂_{i, k_i}⟫`
   is unbiased for `Re Tr(ρ X_V)` with variance `≤ ∏_{i ∈ V} ‖X_i‖_{E_i}²` independently of `n`. -/
theorem tensorLSShadow_product_norm_and_variance {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) [∀ i, NeZero (d i)]
    {J : Fin n → Type} [∀ i, Fintype (J i)]
    (E : ∀ i, FinitePOVM (J i) (d i)) (hic : ∀ i, IsICPOVM (E i))
    (X : ∀ i, HermitianMat (Fin (d i)) ℂ)
    (ρ : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    (‖multiModeVarOp E (fun i => lsShadow (E i) (hic i)) X‖ =
      ∏ i : Fin n, lsShadowNormSq (E i) (hic i) (X i)) ∧
    ((multiModeBornDist E ρ hρ_psd hρ_tr).expect
        (fun k => ∏ i : Fin n, ⟪X i, lsShadow (E i) (hic i) (k i)⟫_ℝ) =
      (Matrix.trace (ρ * productMatrix fun i => (X i).mat)).re) ∧
    ((multiModeBornDist E ρ hρ_psd hρ_tr).variance
        (fun k => ∏ i : Fin n, ⟪X i, lsShadow (E i) (hic i) (k i)⟫_ℝ) ≤
      ∏ i : Fin n, lsShadowNormSq (E i) (hic i) (X i)) ∧
    (∀ V : Finset (Fin n),
      let X_V : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ :=
        productMatrix fun i => if i ∈ V then (X i).mat else (1 : Operator (d i))
      let f_V : (∀ i, J i) → ℝ := fun k => ∏ i ∈ V, ⟪X i, lsShadow (E i) (hic i) (k i)⟫_ℝ
      (multiModeBornDist E ρ hρ_psd hρ_tr).expect f_V = (Matrix.trace (ρ * X_V)).re ∧
      (multiModeBornDist E ρ hρ_psd hρ_tr).variance f_V ≤
        ∏ i ∈ V, lsShadowNormSq (E i) (hic i) (X i)) := by
  have hnorm_eq (i : Fin n) :
      lsShadowNormSq (E i) (hic i) (X i) = shadowNorm (hd i) (E i) (lsShadow (E i) (hic i)) (X i) :=
    (lsShadowNormSq_eq_shadowNorm (hd i) (E i) (hic i) (X i)).2
  have hD : ∀ i, IsDualFrame (effectVector (E i)) (lsShadow (E i) (hic i)) :=
    fun i => lsShadow_isDualFrame (E i) (hic i)
  refine ⟨?_, ?_, ?_, fun V => ?_⟩
  · rw [multiMode_shadowNorm_eq_prod hd E (fun i => lsShadow (E i) (hic i)) X]
    refine Finset.prod_congr rfl fun i _ => (hnorm_eq i).symm
  · have huniv := (multiMode_local_marginalized_unbiased_and_var hd E
      (fun i => lsShadow (E i) (hic i)) hD Finset.univ X ρ hρ_psd hρ_tr).1
    simpa only [Finset.mem_univ, ↓reduceIte] using huniv
  · have hvar := multiMode_variance_le_prod hd E (fun i => lsShadow (E i) (hic i)) X ρ hρ_psd hρ_tr
    simpa only [hnorm_eq] using hvar
  · have hloc := multiMode_local_marginalized_unbiased_and_var hd E
      (fun i => lsShadow (E i) (hic i)) hD V X ρ hρ_psd hρ_tr
    simpa only [hnorm_eq] using hloc

/-- **Chebyshev and shared-record median-of-means sample complexity for local product POVM shadows
(`c011` resource)**:
1. `T ≥ (∏_{i ∈ V} ‖X_i‖_{E_i}²) / (ε² δ)` copies suffice for a single `|V|`-local product
   observable within error `ε` and failure probability `≤ δ`.
2. ONE shared record of `medianShotBudget |Z| v ε δ = O(v · log(|Z|/δ) / ε²)` copies
   simultaneously estimates ALL `|Z|` local product observables whose product shadow norm is `≤ v`. -/
theorem tensorLSShadow_local_chebyshev_and_median {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) [∀ i, NeZero (d i)]
    {J : Fin n → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, FinitePOVM (J i) (d i)) (hic : ∀ i, IsICPOVM (E i))
    (ρ : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    (∀ (V : Finset (Fin n)) (X : ∀ i, HermitianMat (Fin (d i)) ℂ)
      {ε δ : ℝ} (_ : 0 < ε) (_ : 0 < δ) {T : ℕ} (_ : 0 < T),
      (∏ i ∈ V, lsShadowNormSq (E i) (hic i) (X i)) / (ε ^ 2 * δ) ≤ (T : ℝ) →
      let X_V := productMatrix fun i => if i ∈ V then (X i).mat else (1 : Operator (d i))
      let f_V : (∀ i, J i) → ℝ := fun k => ∏ i ∈ V, ⟪X i, lsShadow (E i) (hic i) (k i)⟫_ℝ
      ((multiModeBornDist E ρ hρ_psd hρ_tr).probEvent fun z : Fin T → (∀ i, J i) =>
        ε < |FinDist.avg f_V z - (Matrix.trace (ρ * X_V)).re|) ≤ δ) ∧
    (∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
      (Vs : Z → Finset (Fin n)) (Xs : Z → ∀ i, HermitianMat (Fin (d i)) ℂ)
      {v ε δ : ℝ} (_ : 0 < ε) (_ : 0 < δ),
      (∀ z : Z, (∏ i ∈ Vs z, lsShadowNormSq (E i) (hic i) (Xs z i)) ≤ v) →
      let m := medianBlockSize v ε
      let r := medianHalfWidth (Fintype.card Z) δ
      (∑ record ∈ Finset.univ.filter (fun record =>
          ∃ z : Z,
            let X_loc := productMatrix fun i =>
              if i ∈ Vs z then (Xs z i).mat else (1 : Operator (d i))
            let f_z : (∀ i, J i) → ℝ := fun k => ∏ i ∈ Vs z, ⟪Xs z i, lsShadow (E i) (hic i) (k i)⟫_ℝ
            ε < |sharedShotMedian f_z r m record - (Matrix.trace (ρ * X_loc)).re|),
        (sharedShotLaw (multiModeBornDist E ρ hρ_psd hρ_tr) r m).prob record) ≤ δ) := by
  have hD : ∀ i, IsDualFrame (effectVector (E i)) (lsShadow (E i) (hic i)) :=
    fun i => lsShadow_isDualFrame (E i) (hic i)
  have hnorm_eq (i : Fin n) (A : HermitianMat (Fin (d i)) ℂ) :
      shadowNorm (hd i) (E i) (lsShadow (E i) (hic i)) A = lsShadowNormSq (E i) (hic i) A :=
    ((lsShadowNormSq_eq_shadowNorm (hd i) (E i) (hic i) A).2).symm
  refine ⟨?_, ?_⟩
  · intro V X ε δ hε hδ T hTpos hT
    refine multiMode_local_chebyshev_guarantee hd E (fun i => lsShadow (E i) (hic i)) hD V X ρ
      hρ_psd hρ_tr hε hδ hTpos ?_
    simpa only [hnorm_eq] using hT
  · intro Z _ _ _ Vs Xs v ε δ hε hδ hv
    refine multiMode_local_medianOfMeans_guarantee hd E (fun i => lsShadow (E i) (hic i)) hD Vs Xs ρ
      hρ_psd hρ_tr hε hδ ?_
    intro z; simpa only [hnorm_eq] using hv z

/-- **Operational local quantum-instrument realization (`c011` circuit)**:
Running local quantum instruments `I_i` (with Kraus operators `K_{i, k_i}`) independently on each
subsystem `i : Fin n` yields tensor-product Kraus operators `K_tot(k) = ⊗_i K_{i, k_i}` that form
a valid joint quantum instrument (`∑_k K_tot(k)† K_tot(k) = 1`) realizing the exact joint product
POVM `tensorEffect (fun i => (I i).toPOVM) k` using `n * T` local measurements across `T` fresh
copies! -/
theorem tensorInstrument_realizes_tensorEffect {n : ℕ} {d : Fin n → ℕ} {J : Fin n → Type}
    [∀ i, Fintype (J i)] (I : ∀ i, QuantumInstrument (J i) (d i)) :
    let K_tot : (∀ i, J i) → Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ :=
      fun k => productMatrix fun i => (I i).kraus (k i)
    (∀ k : ∀ i, J i, (K_tot k)ᴴ * K_tot k = tensorEffect (fun i => (I i).toPOVM) k) ∧
    (∑ k : ∀ i, J i, (K_tot k)ᴴ * K_tot k) = 1 := by
  intro K_tot
  have hconj (k : ∀ i, J i) :
      (K_tot k)ᴴ = productMatrix fun i => ((I i).kraus (k i))ᴴ := by
    ext x y
    simp only [K_tot, Matrix.conjTranspose_apply, productMatrix, star_prod]
  have hprod (k : ∀ i, J i) :
      (K_tot k)ᴴ * K_tot k = tensorEffect (fun i => (I i).toPOVM) k := by
    rw [hconj k, productMatrix_mul_eq]
    rfl
  refine ⟨hprod, ?_⟩
  simp_rw [hprod]
  unfold tensorEffect multiModeEffect
  rw [productMatrix_sum_eq (fun i α => ((I i).toPOVM).effect α)]
  have hone : (fun i : Fin n => ∑ α : J i, ((I i).toPOVM).effect α) = fun i => (1 : Operator (d i)) := by
    funext i; exact (I i).sum_kraus
  rw [hone]
  ext x y
  simp only [productMatrix, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ## Section 2: Parameter-Count Growth & Linear Factorized Complexity (`c012`, pp. 4–5) -/

/-- **Minimum outcome count for any IC-POVM**: an informationally complete POVM `E : FinitePOVM J d`
on `ℂ^d` MUST have at least `d²` outcomes (`d² ≤ |J|`), because `povmMap E : Herm(ℂ^d) →ₗ[ℝ] (J → ℝ)`
is injective and `dim_ℝ Herm(ℂ^d) = d²`. -/
theorem ic_povm_outcomes_ge_dim_sq {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (hic : IsICPOVM E) :
    d ^ 2 ≤ Fintype.card J := by
  have hinj : Function.Injective (povmMap E) := by
    intro X Y hXY
    apply sub_eq_zero.mp
    apply hic
    intro k
    have hk := congr_fun hXY k
    change ⟪effectVector E k, X⟫_ℝ = ⟪effectVector E k, Y⟫_ℝ at hk
    rw [inner_sub_right, hk, sub_self]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_hermitianMat, Module.finrank_pi_fintype] at hle
  simpa using hle

/-- Real parameter count of an unrestricted `N`-outcome POVM on `n` qubits (`D = 2^n`, `N - 1`
independent `D × D` Hermitian matrices after enforcing `∑_k E_k = I_{2^n}`):
`(N - 1) * 4^n`. -/
def unrestrictedPOVMParams (n N : ℕ) : ℕ :=
  (N - 1) * 4 ^ n

/-- Real parameter count of a restricted identical local `N`-outcome single-qubit POVM
(`N - 1` independent `2 × 2` Hermitian matrices): `4 * (N - 1)`, independent of `n`. -/
def restrictedLocalPOVMParams (N : ℕ) : ℕ :=
  4 * (N - 1)

/-- Exact real parameter count of an unrestricted `n`-qubit IC-POVM satisfies
`(4^n - 1) * 4^n ≤ unrestrictedPOVMParams n N` (since `4^n = (2^n)^2 ≤ N`). -/
theorem unrestricted_ic_povm_params_ge {J : Type} [Fintype J] (n : ℕ)
    (E : FinitePOVM J (2 ^ n)) (hic : IsICPOVM E) :
    4 ^ n ≤ Fintype.card J ∧
    (4 ^ n - 1) * 4 ^ n ≤ unrestrictedPOVMParams n (Fintype.card J) := by
  have hcard : 4 ^ n ≤ Fintype.card J := by
    have h := ic_povm_outcomes_ge_dim_sq E hic
    have h4 : (2 ^ n) ^ 2 = 4 ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rwa [h4] at h
  refine ⟨hcard, ?_⟩
  unfold unrestrictedPOVMParams
  exact Nat.mul_le_mul_right (4 ^ n) (Nat.sub_le_sub_right hcard 1)

/-- One-time classical setup operations per optimization step for an identical local `N`-outcome
qubit POVM (`4 × 4` Bloch frame assembly `16 * N` + fixed `4 × 4` inversion `64` + `N` shadow
evaluations `16 * N`). Independent of qubit count `n` and observable count `m`. -/
def localShadowSetupCost (N : ℕ) : ℕ :=
  32 * N + 64

/-- Classical arithmetic operations to compute one local `2 × 2` squared shadow norm
`‖X_{j,l}‖_E² = λ_max(∑_{k=1}^N ⟪X_{j,l}, ρ̂_k⟫² E_k)` via the closed-form Bloch eigenvalue
formula `largestEigenvalue_qubitBlochHerm`: `16 * N + 8`, independent of `n` and `m`. -/
def localSiteNormCost (N : ℕ) : ℕ :=
  16 * N + 8

/-- Total classical arithmetic operations to evaluate the factorized optimization objective
`max_{j : Fin m} ∏_{l : Fin n} ‖X_{j, l}‖_E²` for `m` `n`-qubit product observables under an
identical local `N`-outcome qubit POVM `E`:
`localShadowSetupCost N + (localSiteNormCost N + 1) * n * m`. -/
def factorizedObjectiveCost (N n m : ℕ) : ℕ :=
  localShadowSetupCost N + (localSiteNormCost N + 1) * n * m

/-- **Exactness of the factorized objective (`c012`, pp. 4–5)**:
For ANY identical local qubit IC-POVM `E` and ANY finite family of `m` (`m ≥ 1`) `n`-qubit product
observables `Xs : Fin m → Fin n → HermitianMat (Fin 2) ℂ`, the worst-case `2^n × 2^n` squared
shadow norm `max_{j : Fin m} ‖X̃_j‖_∞` equals the purely factorized expression
`max_{j : Fin m} ∏_{l : Fin n} lsShadowNormSq E hic (Xs j l)`. -/
theorem factorized_objective_exact_eq {J : Type} [Fintype J] {n m : ℕ} (hm : 0 < m)
    (E : FinitePOVM J 2) (hic : IsICPOVM E)
    (Xs : Fin m → Fin n → HermitianMat (Fin 2) ℂ) :
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin m => ‖multiModeVarOp (fun _ : Fin n => E) (fun _ : Fin n => lsShadow E hic) (Xs j)‖) =
    Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin m => ∏ l : Fin n, lsShadowNormSq E hic (Xs j l)) := by
  congr 1
  funext j
  rw [multiMode_shadowNorm_eq_prod (fun _ : Fin n => (by decide : 1 ≤ 2))
    (fun _ : Fin n => E) (fun _ : Fin n => lsShadow E hic) (Xs j)]
  refine Finset.prod_congr rfl fun l _ => ?_
  exact ((lsShadowNormSq_eq_shadowNorm (by decide : 1 ≤ 2) E hic (Xs j l)).2).symm

/-- **Asymptotic exponential growth of unrestricted parameters (`c012`, pp. 4–5)**:
1. For EVERY polynomial degree `k : ℕ` and positive constant `C > 0`, the ratio of `C * n^k` to
   the unrestricted `n`-qubit POVM parameter count `(N - 1) * 4^n` (for any fixed `N ≥ 2`) AND
   to the unrestricted IC-POVM minimum parameter count `(4^n - 1) * 4^n` tends to `0` as `n → ∞`.
2. In particular, `∀ᶠ n in atTop, C * (n : ℝ)^k < (unrestrictedPOVMParams n (4^n) : ℝ)`.
3. Meanwhile, `restrictedLocalPOVMParams N = 4 * (N - 1)` is constant in `n`, and its ratio to
   unrestricted `n`-qubit parameters tends to `0` exponentially fast as `n → ∞`. -/
theorem unrestricted_params_exponential_vs_local_constant (k : ℕ) {C : ℝ} (hC : 0 < C) :
    (∀ {N : ℕ}, 2 ≤ N →
      Tendsto (fun n : ℕ => (C * (n : ℝ) ^ k) / (unrestrictedPOVMParams n N : ℝ)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => (C * (n : ℝ) ^ k) / (unrestrictedPOVMParams n (4 ^ n) : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ k < (unrestrictedPOVMParams n (4 ^ n) : ℝ)) ∧
    (∀ N : ℕ, Tendsto (fun n : ℕ => (restrictedLocalPOVMParams N : ℝ) /
      (unrestrictedPOVMParams n (4 ^ n) : ℝ)) atTop (𝓝 0)) := by
  have hpow4 : Tendsto (fun n : ℕ => (n : ℝ) ^ k / (4 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 4)
    exact h
  have hCpow4 : Tendsto (fun n : ℕ => (C * (n : ℝ) ^ k) / (4 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := hpow4.const_mul C
    simp only [mul_zero] at h
    simpa [mul_div_assoc] using h
  have hfixed : ∀ {N : ℕ}, 2 ≤ N →
      Tendsto (fun n : ℕ => (C * (n : ℝ) ^ k) / (unrestrictedPOVMParams n N : ℝ)) atTop (𝓝 0) := by
    intro N hN
    have hNm1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      have : 1 ≤ N - 1 := by omega
      exact_mod_cast this
    refine squeeze_zero_norm' ?_ hCpow4
    filter_upwards with n
    have hden_pos : (0 : ℝ) < (unrestrictedPOVMParams n N : ℝ) := by
      unfold unrestrictedPOVMParams
      have hpos : 0 < (N - 1) * 4 ^ n := Nat.mul_pos (by omega) (by positivity)
      exact_mod_cast hpos
    have hnum_nn : 0 ≤ C * (n : ℝ) ^ k := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    have hcast : (unrestrictedPOVMParams n N : ℝ) = ((N - 1 : ℕ) : ℝ) * (4 : ℝ) ^ n := by
      unfold unrestrictedPOVMParams; push_cast; rfl
    rw [hcast]
    have hle : (4 : ℝ) ^ n ≤ ((N - 1 : ℕ) : ℝ) * (4 : ℝ) ^ n := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
    exact div_le_div_of_nonneg_left hnum_nn (by positivity) hle
  have hic_tendsto :
      Tendsto (fun n : ℕ => (C * (n : ℝ) ^ k) / (unrestrictedPOVMParams n (4 ^ n) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hCpow4
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h4ge : 2 ≤ 4 ^ n := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hNm1 : (1 : ℝ) ≤ ((4 ^ n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 4 ^ n - 1 := by omega
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < (unrestrictedPOVMParams n (4 ^ n) : ℝ) := by
      unfold unrestrictedPOVMParams
      have hpos : 0 < (4 ^ n - 1) * 4 ^ n := Nat.mul_pos (by omega) (by positivity)
      exact_mod_cast hpos
    have hnum_nn : 0 ≤ C * (n : ℝ) ^ k := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    have hcast : (unrestrictedPOVMParams n (4 ^ n) : ℝ) = ((4 ^ n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ n := by
      unfold unrestrictedPOVMParams; push_cast; rfl
    rw [hcast]
    have hle : (4 : ℝ) ^ n ≤ ((4 ^ n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ n := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
    exact div_le_div_of_nonneg_left hnum_nn (by positivity) hle
  have hev_gt : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ k < (unrestrictedPOVMParams n (4 ^ n) : ℝ) := by
    have hlt1 : ∀ᶠ n : ℕ in atTop, (C * (n : ℝ) ^ k) / (unrestrictedPOVMParams n (4 ^ n) : ℝ) < 1 :=
      hic_tendsto.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hlt1, Filter.eventually_ge_atTop 1] with n hlt hn
    have h4ge : 2 ≤ 4 ^ n := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hden_pos : (0 : ℝ) < (unrestrictedPOVMParams n (4 ^ n) : ℝ) := by
      unfold unrestrictedPOVMParams
      have hpos : 0 < (4 ^ n - 1) * 4 ^ n := Nat.mul_pos (by omega) (by positivity)
      exact_mod_cast hpos
    exact (div_lt_one hden_pos).mp hlt
  refine ⟨hfixed, hic_tendsto, hev_gt, fun N => ?_⟩
  have hconst_tendsto :
      Tendsto (fun n : ℕ => ((restrictedLocalPOVMParams N : ℝ) + 1) / (4 : ℝ) ^ n) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 4)).const_mul
      ((restrictedLocalPOVMParams N : ℝ) + 1)
    simpa [div_eq_mul_inv] using h0
  refine squeeze_zero_norm' ?_ hconst_tendsto
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h4ge : 2 ≤ 4 ^ n := by
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hNm1 : (1 : ℝ) ≤ ((4 ^ n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 4 ^ n - 1 := by omega
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (unrestrictedPOVMParams n (4 ^ n) : ℝ) := by
    unfold unrestrictedPOVMParams
    have hpos : 0 < (4 ^ n - 1) * 4 ^ n := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast hpos
  have hnum_nn : 0 ≤ (restrictedLocalPOVMParams N : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  have hcast : (unrestrictedPOVMParams n (4 ^ n) : ℝ) = ((4 ^ n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ n := by
    unfold unrestrictedPOVMParams; push_cast; rfl
  rw [hcast]
  have hle_den : (4 : ℝ) ^ n ≤ ((4 ^ n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ n := by
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
  calc (restrictedLocalPOVMParams N : ℝ) / (((4 ^ n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ n)
      ≤ (restrictedLocalPOVMParams N : ℝ) / (4 : ℝ) ^ n :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) hle_den
    _ ≤ ((restrictedLocalPOVMParams N : ℝ) + 1) / (4 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Linear scaling `Θ(n · m)` of the restricted factorized objective & asymptotic separation
(`c012`, pp. 4–5)**:
1. Exact two-sided linear envelope in `n * m`: for all `N, n ≥ 1, m ≥ 1`,
   `(localSiteNormCost N + 1) * (n * m) ≤ factorizedObjectiveCost N n m ≤ (localShadowSetupCost N + localSiteNormCost N + 1) * (n * m)`.
2. Exact linear asymptotic slope in `n` (fixed `m ≥ 1`):
   `factorizedObjectiveCost N n m / (n * m) → localSiteNormCost N + 1` as `n → ∞`, and likewise
   as `m → ∞` for fixed `n ≥ 1`.
3. Even when the observable count grows polynomially `m(n) = n^k`, the ratio of the restricted
   factorized objective cost to the unrestricted `n`-qubit IC-POVM parameter count tends to `0`
   exponentially fast as `n → ∞`! -/
theorem factorized_objective_linear_scaling_and_separation (N : ℕ) :
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
      (localSiteNormCost N + 1) * (n * m) ≤ factorizedObjectiveCost N n m ∧
      factorizedObjectiveCost N n m ≤ (localShadowSetupCost N + localSiteNormCost N + 1) * (n * m)) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      Tendsto (fun n : ℕ => (factorizedObjectiveCost N n m : ℝ) / ((n : ℝ) * (m : ℝ)))
        atTop (𝓝 ((localSiteNormCost N + 1 : ℕ) : ℝ))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      Tendsto (fun m : ℕ => (factorizedObjectiveCost N n m : ℝ) / ((n : ℝ) * (m : ℝ)))
        atTop (𝓝 ((localSiteNormCost N + 1 : ℕ) : ℝ))) ∧
    (∀ k : ℕ,
      Tendsto (fun n : ℕ => (factorizedObjectiveCost N n (n ^ k) : ℝ) /
        (unrestrictedPOVMParams n (4 ^ n) : ℝ)) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m hn hm
    unfold factorizedObjectiveCost
    have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
    constructor
    · rw [mul_assoc]; exact Nat.le_add_left _ _
    · calc localShadowSetupCost N + (localSiteNormCost N + 1) * n * m
          ≤ localShadowSetupCost N * (n * m) + (localSiteNormCost N + 1) * (n * m) := by
              rw [mul_assoc]
              exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hnm) _
        _ = (localShadowSetupCost N + localSiteNormCost N + 1) * (n * m) := by ring
  · intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hinv : Tendsto (fun n : ℕ => (localShadowSetupCost N : ℝ) / ((n : ℝ) * (m : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((localShadowSetupCost N : ℝ) / (m : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine h1.congr fun n => ?_
      rw [div_div, mul_comm]
    have hlim := hinv.add (tendsto_const_nhds (x := ((localSiteNormCost N + 1 : ℕ) : ℝ)))
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    unfold factorizedObjectiveCost
    push_cast
    field_simp [hn_pos.ne', hm_pos.ne']
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv : Tendsto (fun m : ℕ => (localShadowSetupCost N : ℝ) / ((n : ℝ) * (m : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ((localShadowSetupCost N : ℝ) / (n : ℝ)) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine h1.congr fun m => ?_
      rw [div_div]
    have hlim := hinv.add (tendsto_const_nhds (x := ((localSiteNormCost N + 1 : ℕ) : ℝ)))
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    unfold factorizedObjectiveCost
    push_cast
    field_simp [hn_pos.ne', hm_pos.ne']
  · intro k
    set C : ℝ := ((localShadowSetupCost N + localSiteNormCost N + 1 : ℕ) : ℝ)
    have hC : 0 < C := by
      simp only [C]; exact_mod_cast (by omega : 0 < localShadowSetupCost N + localSiteNormCost N + 1)
    have hdom := (unrestricted_params_exponential_vs_local_constant (k + 1) hC).2.1
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h4ge : 2 ≤ 4 ^ n := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hden_pos : (0 : ℝ) < (unrestrictedPOVMParams n (4 ^ n) : ℝ) := by
      unfold unrestrictedPOVMParams
      have hpos : 0 < (4 ^ n - 1) * 4 ^ n := Nat.mul_pos (by omega) (by positivity)
      exact_mod_cast hpos
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)]
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have hnk_pos : 1 ≤ n ^ k := Nat.one_le_pow k n hn
    have hbound : factorizedObjectiveCost N n (n ^ k) ≤
        (localShadowSetupCost N + localSiteNormCost N + 1) * (n * n ^ k) := by
      unfold factorizedObjectiveCost
      have hnm : 1 ≤ n * n ^ k := Nat.mul_pos hn hnk_pos
      calc localShadowSetupCost N + (localSiteNormCost N + 1) * n * n ^ k
          ≤ localShadowSetupCost N * (n * n ^ k) + (localSiteNormCost N + 1) * (n * n ^ k) := by
              rw [mul_assoc]
              exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hnm) _
        _ = (localShadowSetupCost N + localSiteNormCost N + 1) * (n * n ^ k) := by ring
    have hcast : (factorizedObjectiveCost N n (n ^ k) : ℝ) ≤
        ((localShadowSetupCost N + localSiteNormCost N + 1 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ) ^ k) := by
      exact_mod_cast hbound
    calc (factorizedObjectiveCost N n (n ^ k) : ℝ)
        ≤ C * ((n : ℝ) * (n : ℝ) ^ k) := hcast
      _ = C * (n : ℝ) ^ (k + 1) := by rw [pow_succ']

end QatlibClassicalShadows.Papers.GenMeasShad22.TensorShadowsAndOptimization
