/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian
public import QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covariant Classical Shadows, 3-Design Witnesses, and Sample Complexity

Formalizes [GenFrameShad23] (`2301.13229v3`, Innocenti et al., PRX Quantum 4, 040328 (2023)),
Section II (Eqs. (6)–(8)) and Section VI (Eqs. (38)–(45)), together with concrete finite 3-design
measurement circuits and fresh-copy sample-complexity guarantees:

1. **Section VI (Eqs. (38)–(45))**: Any finite unitary ensemble `(μ, U)` with `μ_s > 0` induces
   a covariant rank-1 POVM `μ_{s,b} = μ_s • U_s† |b⟩⟨b| U_s` whose canonical frame satisfies
   `F_{I/d} = d • M` for the Huang–Kueng–Preskill channel
   `M(ρ) = ∑_{s,b} μ_s ⟨b| U_s ρ U_s† |b⟩ U_s† |b⟩⟨b| U_s`. When `(μ, U)` is a unitary 2-design
   (`2 ≤ d`), the covariant POVM is a weighted complex projective 2-design (tight rank-1 IC-POVM),
   `M(ρ) = (ρ + Tr(ρ) I) / (d + 1)`, canonical duals coincide with HKP classical shadows
   `μ̃^can_{s,b} = M⁻¹(U_s† |b⟩⟨b| U_s) = (d + 1) U_s† |b⟩⟨b| U_s - I`, and the HKP shadow-norm
   quadratic form equals `⟪varOp E D_can O, σ⟫` (Eqs. (42)–(45)).
2. **Concrete 3-design witnesses**:
   - Any `n`-qubit unitary 3-design (`IsQubit3Design`) yields a covariant weighted complex
     projective 3-design (`IsWeighted3Design`), including the explicit 24-element single-qubit
     Clifford ensemble (`clifford1Dist`, `clifford1Op`).
   - Explicit 6-outcome single-qubit MUB IC-POVM (`qubitMUBPOVM`, eigenstates of `Z, X, Y` with
     uniform weight `1/3`), proved directly to be a weighted complex projective 3-design and tight
     rank-1 IC-POVM with `Tr(F_{I/2}⁻¹) = 5` and `Var[ô | ρ] ≤ 3 Tr(O²)`.
3. **Section II (Eqs. (6)–(8)) & multi-observable copy complexity (`c008`)**:
   - Single-shot estimator boundedness `|⟪O, F_α⁻¹(μ_i)⟫| ≤ ‖O‖ √⟪μ_i, F_α⁻²(μ_i)⟫` and
     `‖F_α⁻¹(μ_i)‖² = ⟪μ_i, F_α⁻²(μ_i)⟫ ≤ ‖μ_i‖² · C` (with `‖μ_i‖² ≤ 1` for every rank-1 POVM).
   - Exact mean/variance match of `povmRecordLaw E ρ hρ` with `⟪O, ρ⟫` and `obsVariance`.
   - Chebyshev single-observable sample-mean bound (`FinDist.chebyshev_avg`) and shared-record
     median-of-means simultaneous `M`-observable bound (`shared_shot_median_confidence`),
     yielding dimension-independent fresh-copy complexity `medianShotBudget M (3 * B) ε δ` for
     all weighted 3-designs on traceless observables with `‖O_z‖² ≤ B`, plus an explicit circuit
     and sample resource ledger.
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
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls

namespace QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples

/-! ## Section 1: Covariant Measurement Frames & HKP Equivalence (§VI, Eqs. (38)–(45)) -/

private theorem basisProj_hermitian {d : ℕ} (b : Fin d) : (basisProj b).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, basisProj, Matrix.of_apply]
  by_cases h : c = b ∧ r = b
  · rcases h with ⟨h1, h2⟩; subst h1; subst h2; simp
  · have h' : ¬(r = b ∧ c = b) := fun ⟨a, e⟩ => h ⟨e, a⟩
    simp [h, h']

private theorem basisProj_mul_self {d : ℕ} (b : Fin d) :
    basisProj b * basisProj b = basisProj b := by
  ext r c
  simp only [Matrix.mul_apply, basisProj, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hr : r = b <;> by_cases hc : c = b <;> simp [hr, hc]
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem basisProj_sum_eq_one {d : ℕ} :
    (∑ b : Fin d, basisProj b) = (1 : Operator d) := by
  ext r c
  simp only [Matrix.sum_apply, basisProj, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hrc]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : ¬(r = b ∧ c = b) := fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
    simp [hne]

private theorem basisProj_trace {d : ℕ} (b : Fin d) : (basisProj b).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, basisProj, Matrix.of_apply, and_self]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Rotated computational-basis rank-1 projector `U† |b⟩⟨b| U` as a `HermitianMat`. -/
def rotatedBasisProj {d : ℕ} (U : Operator d) (b : Fin d) : HermitianMat (Fin d) ℂ :=
  ⟨Uᴴ * basisProj b * U, by
    show (Uᴴ * basisProj b * U)ᴴ = Uᴴ * basisProj b * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (basisProj_hermitian b).eq, Matrix.mul_assoc]⟩

theorem rotatedBasisProj_idemp {d : ℕ} {U : Operator d} (hU : Uᴴ * U = 1) (b : Fin d) :
    (rotatedBasisProj U b).mat * (rotatedBasisProj U b).mat = (rotatedBasisProj U b).mat := by
  show (Uᴴ * basisProj b * U) * (Uᴴ * basisProj b * U) = Uᴴ * basisProj b * U
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  calc
    Uᴴ * basisProj b * U * (Uᴴ * basisProj b * U)
        = Uᴴ * basisProj b * (U * Uᴴ) * basisProj b * U := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (basisProj b * basisProj b) * U := by
          rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * basisProj b * U := by rw [basisProj_mul_self]

theorem rotatedBasisProj_trace {d : ℕ} {U : Operator d} (hU : Uᴴ * U = 1) (b : Fin d) :
    (rotatedBasisProj U b).trace = 1 := by
  show (Uᴴ * basisProj b * U).trace.re = 1
  have htr : (Uᴴ * basisProj b * U).trace = 1 := by
    calc
      (Uᴴ * basisProj b * U).trace = (U * (Uᴴ * basisProj b)).trace := by
        rw [Matrix.trace_mul_comm]
      _ = ((U * Uᴴ) * basisProj b).trace := by rw [Matrix.mul_assoc]
      _ = (basisProj b).trace := by rw [mul_eq_one_comm.mp hU, Matrix.one_mul]
      _ = 1 := basisProj_trace b
  rw [htr]; rfl

/-- Covariant IC-POVM associated to any finite unitary ensemble `(μ, U)` on `ℂ^d`:
outcomes `(s, b) ∈ S × Fin d` with effects `μ_{s,b} = μ_s • U_s† |b⟩⟨b| U_s`
(Section VI, Eqs. (39)–(40)). -/
def covariantPOVM {S : Type} [Fintype S] {d : ℕ} (μ : FinDist S) (U : S → Operator d)
    (hU : ∀ s, (U s)ᴴ * U s = 1) : FinitePOVM (S × Fin d) d where
  effect sb := ((μ.prob sb.1 : ℝ) : ℂ) • (rotatedBasisProj (U sb.1) sb.2).mat
  effect_sum := by
    rw [Fintype.sum_prod_type]
    have hinner (s : S) :
        (∑ b : Fin d, ((μ.prob s : ℝ) : ℂ) • ((U s)ᴴ * basisProj b * U s)) =
          ((μ.prob s : ℝ) : ℂ) • (1 : Operator d) := by
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, basisProj_sum_eq_one,
        Matrix.mul_one, hU s]
    change (∑ s : S, ∑ b : Fin d, ((μ.prob s : ℝ) : ℂ) • ((U s)ᴴ * basisProj b * U s)) = 1
    simp_rw [hinner, ← Finset.sum_smul, ← Complex.ofReal_sum, μ.sum_one, Complex.ofReal_one,
      one_smul]
  weight sb := μ.prob sb.1
  weight_nonneg sb := μ.nonneg sb.1
  factor sb := basisProj sb.2 * U sb.1
  effect_eq_factor sb := by
    congr 1
    show (U sb.1)ᴴ * basisProj sb.2 * U sb.1 = (basisProj sb.2 * U sb.1)ᴴ * (basisProj sb.2 * U sb.1)
    calc
      (U sb.1)ᴴ * basisProj sb.2 * U sb.1
          = (U sb.1)ᴴ * (basisProj sb.2 * basisProj sb.2) * U sb.1 := by rw [basisProj_mul_self]
      _ = ((U sb.1)ᴴ * basisProj sb.2) * (basisProj sb.2 * U sb.1) := by
            simp only [Matrix.mul_assoc]
      _ = (basisProj sb.2 * U sb.1)ᴴ * (basisProj sb.2 * U sb.1) := by
            rw [Matrix.conjTranspose_mul, (basisProj_hermitian sb.2).eq]

/-- Rank-1 decomposition `μ_{s,b} = μ_s • (U_s† |b⟩⟨b| U_s)` of `covariantPOVM` when `μ_s > 0`. -/
def covariantRankOneDecomp {S : Type} [Fintype S] {d : ℕ} (μ : FinDist S) (U : S → Operator d)
    (hU : ∀ s, (U s)ᴴ * U s = 1) (hμpos : ∀ s, 0 < μ.prob s) :
    RankOneDecomp (covariantPOVM μ U hU) where
  weight sb := μ.prob sb.1
  proj sb := rotatedBasisProj (U sb.1) sb.2
  weight_pos sb := hμpos sb.1
  proj_idemp sb := rotatedBasisProj_idemp (hU sb.1) sb.2
  proj_trace sb := rotatedBasisProj_trace (hU sb.1) sb.2
  effect_eq sb := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_smul]
    ext a b
    simp [covariantPOVM, effectVector, Matrix.smul_apply, Complex.real_smul]

/-- Huang–Kueng–Preskill measurement channel
`M(ρ) = ∑_s μ_s ∑_b ⟨b| U_s ρ U_s† |b⟩ U_s† |b⟩⟨b| U_s` (Section VI, Eqs. (38), (41)). -/
def hkpChannel {S : Type} [Fintype S] {d : ℕ} (μ : FinDist S) (U : S → Operator d) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  ∑ s : S, ∑ b : Fin d, μ.prob s • outerMap (rotatedBasisProj (U s) b)

/-- Section VI Eq. (44): For ANY finite unitary ensemble `(μ, U)` with `μ_s > 0`, the canonical
frame superoperator of the covariant POVM equals `d` times the HKP channel:
`F_{I/d} = d • M`. -/
theorem covariant_canonFrame_eq_smul_hkpChannel {S : Type} [Fintype S] {d : ℕ} (hd : 1 ≤ d)
    (μ : FinDist S) (U : S → Operator d) (hU : ∀ s, (U s)ᴴ * U s = 1)
    (hμpos : ∀ s, 0 < μ.prob s) :
    canonFrame (covariantPOVM μ U hU) = (d : ℝ) • hkpChannel μ U := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let R := covariantRankOneDecomp μ U hU hμpos
  ext1 X
  simp only [canonFrame, frame, hkpChannel, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have heff : effectVector (covariantPOVM μ U hU) (s, b) = μ.prob s • rotatedBasisProj (U s) b :=
    R.effect_eq (s, b)
  have htr : (effectVector (covariantPOVM μ U hU) (s, b)).trace = μ.prob s :=
    R.effect_trace (s, b)
  have hms : μ.prob s ≠ 0 := (hμpos s).ne'
  rw [htr, heff, real_inner_smul_left, outerMap_apply, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hd0, hms]

/-- Section VI Eqs. (38)–(45): When `(μ, U)` is a finite unitary 2-design (`2 ≤ d`, `μ_s > 0`),
the covariant POVM is a weighted complex projective 2-design (tight rank-1 IC-POVM) with:
1. `IsWeighted2Design` and `IsTightCanonFrame`;
2. HKP depolarizing channel `M(X) = (1 / (d + 1)) • (X + Tr(X) • I)` and its inverse
   `M⁻¹(X) = (d + 1) • X - Tr(X) • I`;
3. Canonical dual equals HKP classical shadow: `μ̃^can_{s,b} = M⁻¹(U_s† |b⟩⟨b| U_s) = (d + 1) U_s† |b⟩⟨b| U_s - I`;
4. Eq. (45): `⟪U_s† |b⟩⟨b| U_s, M⁻¹(O)⟫ = ⟪O, μ̃^can_{s,b}⟫`;
5. Eqs. (42)–(43): HKP shadow-norm quadratic form equals `⟪varOp E D_can O, σ⟫` for every state `σ`! -/
theorem covariant_unitary2Design_hkp_equivalence {S : Type} [Fintype S] {d : ℕ} (hd : 2 ≤ d)
    (μ : FinDist S) (U : S → Operator d) (h2 : IsUnitary2Design μ U)
    (hμpos : ∀ s, 0 < μ.prob s) :
    let E := covariantPOVM μ U h2.1
    let R := covariantRankOneDecomp μ U h2.1 hμpos
    let hkpInv : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
      ((d : ℝ) + 1) • LinearMap.id - outerMap (idHerm d)
    IsWeighted2Design R ∧
    IsTightCanonFrame E ∧
    (∀ X : HermitianMat (Fin d) ℂ,
      hkpChannel μ U X = (((d : ℝ) + 1)⁻¹) • (X + X.trace • idHerm d)) ∧
    (∀ X : HermitianMat (Fin d) ℂ, hkpInv (hkpChannel μ U X) = X) ∧
    (∀ hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ sb, ⟪effectVector E sb, x⟫_ℝ = 0) → x = 0,
      let p_can : S × Fin d → ℝ := fun sb => (effectVector E sb).trace / (d : ℝ)
      let hp : ∀ sb, 0 < p_can sb := fun sb =>
        div_pos (R.effect_trace_pos sb) (by exact_mod_cast (by omega : 0 < d))
      let D_can := weightedDual p_can (effectVector E) hp hic
      (∀ s b, D_can (s, b) = hkpInv (rotatedBasisProj (U s) b)) ∧
      (∀ O s b, ⟪rotatedBasisProj (U s) b, hkpInv O⟫_ℝ = ⟪O, D_can (s, b)⟫_ℝ) ∧
      (∀ O σ : HermitianMat (Fin d) ℂ,
        (∑ s : S, μ.prob s * ∑ b : Fin d,
          ⟪rotatedBasisProj (U s) b, σ⟫_ℝ * ⟪rotatedBasisProj (U s) b, hkpInv O⟫_ℝ ^ 2) =
        ⟪varOp E D_can O, σ⟫_ℝ)) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
  have hd0C : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2C : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have hsub : (d : ℂ) - 1 ≠ 0 := by
      intro h
      have : (d : ℝ) - 1 = 0 := by
        have := congr_arg Complex.re h
        simpa using this
      linarith
    have hadd : (d : ℂ) + 1 ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hfac : (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hsub hadd
  let E := covariantPOVM μ U h2.1
  let R := covariantRankOneDecomp μ U h2.1 hμpos
  let hkpInv : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
    ((d : ℝ) + 1) • LinearMap.id - outerMap (idHerm d)
  -- Step 1: Prove IsWeighted2Design R via unitary2Design_backTwirl2
  have h2d : IsWeighted2Design R := by
    unfold IsWeighted2Design
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hperb (b : Fin d) :
        (∑ s : S, (R.weight (s, b) : ℂ) • ((R.proj (s, b)).mat ⊗ₖ (R.proj (s, b)).mat)) =
          ((1 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) •
            ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapOp (Fin d)) := by
      have hlhs : (∑ s : S, (R.weight (s, b) : ℂ) • ((R.proj (s, b)).mat ⊗ₖ (R.proj (s, b)).mat)) =
          backTwirl2 μ U (basisProj b ⊗ₖ basisProj b) := by
        unfold backTwirl2
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        show ((U s)ᴴ * basisProj b * U s) ⊗ₖ ((U s)ᴴ * basisProj b * U s) =
          ((U s)ᴴ ⊗ₖ (U s)ᴴ) * (basisProj b ⊗ₖ basisProj b) * (U s ⊗ₖ U s)
        rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
      rw [hlhs, unitary2Design_backTwirl2 μ U h2]
      unfold haarTwirl2
      have htr : (basisProj b ⊗ₖ basisProj b).trace = 1 := by
        rw [Matrix.trace_kronecker, basisProj_trace, mul_one]
      have hsw : swapTrace (basisProj b ⊗ₖ basisProj b) = 1 := by
        unfold swapTrace
        rw [Fintype.sum_prod_type]
        simp only [Matrix.kroneckerMap_apply, Prod.swap_prod_mk]
        have hmul : (∑ i : Fin d, ∑ j : Fin d, basisProj b i j * basisProj b j i) =
            (basisProj b * basisProj b).trace := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [hmul, basisProj_mul_self, basisProj_trace]
      rw [htr, hsw, Fintype.card_fin]
      dsimp only
      rw [mul_one, ← smul_add]
      congr 1
      have hsub : (d : ℂ) - 1 ≠ 0 := by
        intro h
        have hre := congr_arg Complex.re h
        simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      have hadd : (d : ℂ) + 1 ≠ 0 := by
        intro h
        have hre := congr_arg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      field_simp [hd0C, hd2C, hsub, hadd]
      ring
    simp_rw [hperb, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have hadd : (d : ℂ) + 1 ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    field_simp [hd0C, hadd]
  have htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd1 R).mpr h2d
  -- Step 2: Explicit HKP channel M(X) = (X + Tr(X) I) / (d + 1) and left-inverse M⁻¹
  have hM_eq : ∀ X : HermitianMat (Fin d) ℂ,
      hkpChannel μ U X = (((d : ℝ) + 1)⁻¹) • (X + X.trace • idHerm d) := by
    intro X
    have hF := congr_arg (fun Φ : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ => Φ X)
      (covariant_canonFrame_eq_smul_hkpChannel hd1 μ U h2.1 hμpos)
    have hT := congr_arg (fun Φ : HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ => Φ X) htight
    have hcomb : (d : ℝ) • hkpChannel μ U X =
        ((d : ℝ) / ((d : ℝ) + 1)) • (X.trace • idHerm d + X) := by
      calc
        (d : ℝ) • hkpChannel μ U X = canonFrame E X := hF.symm
        _ = ((d : ℝ) / ((d : ℝ) + 1)) • (X.trace • idHerm d + X) := by
            simpa [outerMap_apply, idHerm_inner] using hT
    have hdiv := congr_arg (fun v : HermitianMat (Fin d) ℂ => ((d : ℝ)⁻¹) • v) hcomb
    rw [smul_smul, inv_mul_cancel₀ hd0, one_smul, smul_smul, div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, add_comm (X.trace • idHerm d) X] at hdiv
    exact hdiv
  have hM_inv : ∀ X : HermitianMat (Fin d) ℂ, hkpInv (hkpChannel μ U X) = X := by
    intro X
    rw [hM_eq X]
    simp only [hkpInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      outerMap_apply, idHerm_inner, HermitianMat.trace_smul, HermitianMat.trace_add]
    have htr1 : (idHerm d).trace = (d : ℝ) := by
      simp [idHerm, HermitianMat.trace, Matrix.trace_one, Fintype.card_fin]
    rw [htr1, smul_smul, mul_inv_cancel₀ hd1_ne, one_smul]
    have hc : ((d : ℝ) + 1)⁻¹ * (X.trace + X.trace * (d : ℝ)) = X.trace := by
      field_simp [hd1_ne]; ring
    rw [hc, add_sub_cancel_right]
  refine ⟨h2d, htight, hM_eq, hM_inv, ?_⟩
  intro hic
  have hclosed := (tightRankOne_canonical_closed_form hd1 R htight).2 hic
  let p_can : S × Fin d → ℝ := fun sb => (effectVector E sb).trace / (d : ℝ)
  let hp : ∀ sb, 0 < p_can sb := fun sb =>
    div_pos (R.effect_trace_pos sb) (by exact_mod_cast (by omega : 0 < d))
  let D_can := weightedDual p_can (effectVector E) hp hic
  have hD_eq (s : S) (b : Fin d) : D_can (s, b) = hkpInv (rotatedBasisProj (U s) b) := by
    have hd_sb := hclosed.2.2.2.1 (s, b)
    change D_can (s, b) = ((d : ℝ) + 1) • rotatedBasisProj (U s) b - idHerm d at hd_sb
    rw [hd_sb]
    simp only [hkpInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      outerMap_apply, idHerm_inner, rotatedBasisProj_trace (h2.1 s) b, one_smul]
  have h45 (O : HermitianMat (Fin d) ℂ) (s : S) (b : Fin d) :
      ⟪rotatedBasisProj (U s) b, hkpInv O⟫_ℝ = ⟪O, D_can (s, b)⟫_ℝ := by
    rw [hD_eq s b]
    have hsym : ∀ X Y, ⟪X, hkpInv Y⟫_ℝ = ⟪hkpInv X, Y⟫_ℝ := by
      intro X Y
      simp only [hkpInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
        outerMap_symm]
    rw [hsym, real_inner_comm]
  have h43 (O σ : HermitianMat (Fin d) ℂ) :
      (∑ s : S, μ.prob s * ∑ b : Fin d,
        ⟪rotatedBasisProj (U s) b, σ⟫_ℝ * ⟪rotatedBasisProj (U s) b, hkpInv O⟫_ℝ ^ 2) =
      ⟪varOp E D_can O, σ⟫_ℝ := by
    unfold varOp
    rw [sum_inner, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h45 O s b, real_inner_smul_left, R.effect_eq (s, b), real_inner_smul_left]
    dsimp only [R, covariantRankOneDecomp]
    ring
  exact ⟨hD_eq, h45, h43⟩

/-! ## Section 2: Concrete Zero-Axiom 3-Design Witnesses (Qubit 3-Designs, Clifford-24 & MUB-6) -/

/-- Reindex a matrix along an equivalence `e : Fin d ≃ J`. -/
def reindexMatrix {d : ℕ} {J : Type} (e : Fin d ≃ J) (M : Matrix J J ℂ) : Operator d :=
  Matrix.of fun r c => M (e r) (e c)

/-- Any `n`-qubit unitary 3-design (`IsQubit3Design μ U`, `μ_s > 0`), transported to `Fin (2^n)`
along any bijection `e : Fin (2 ^ n) ≃ QubitWord n`, yields a covariant weighted complex projective
3-design (`IsWeighted3Design`), hence satisfies exact Eq. (36) and worst-case `3 Tr(O²)` Eq. (37). -/
theorem qubit3Design_covariant_isWeighted3Design {n : ℕ} {S : Type} [Fintype S]
    (e : Fin (2 ^ n) ≃ QubitWord n) (μ : FinDist S)
    (U : S → Matrix (QubitWord n) (QubitWord n) ℂ)
    (h3 : IsQubit3Design μ U) (hμpos : ∀ s, 0 < μ.prob s) :
    let U' : S → Operator (2 ^ n) := fun s => reindexMatrix e (U s)
    have hU' : ∀ s, (U' s)ᴴ * U' s = 1 := fun s => by
      ext r c
      have hu := congr_fun (congr_fun (h3.is2Design.1 s) (e r)) (e c)
      simp only [U', reindexMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply] at hu ⊢
      have hsum : (∑ j : Fin (2 ^ n), star (U s (e j) (e r)) * U s (e j) (e c)) =
          ∑ y : QubitWord n, star (U s y (e r)) * U s y (e c) :=
        Fintype.sum_equiv e (fun x => star (U s (e x) (e r)) * U s (e x) (e c))
          (fun y => star (U s y (e r)) * U s y (e c)) (fun _ => rfl)
      rw [hsum, hu]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : e r ≠ e c := fun h => hrc (e.injective h)
        simp [hrc, hne]
    IsWeighted3Design (covariantRankOneDecomp μ U' hU' hμpos) := by
  intro U' hU'
  unfold IsWeighted3Design
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hperb (b : Fin (2 ^ n)) :
      (∑ s : S, (μ.prob s : ℂ) •
        kron3 (rotatedBasisProj (U' s) b).mat (rotatedBasisProj (U' s) b).mat
          (rotatedBasisProj (U' s) b).mat) =
      ((6 : ℂ) / ((2 ^ n : ℂ) * ((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2))) • sym3Proj (Fin (2 ^ n)) := by
    have hadj := h3.adjProj3 (e b)
    ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
    have hent := congr_fun (congr_fun hadj (e r1, e r2, e r3)) (e c1, e c2, e c3)
    have hrot (s : S) (a a' : Fin (2 ^ n)) :
        (rotatedBasisProj (U' s) b).mat a a' =
          ((U s)ᴴ * basisProj (e b) * U s) (e a) (e a') := by
      show ((U' s)ᴴ * basisProj b * U' s) a a' = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U', reindexMatrix,
        basisProj, Matrix.of_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single (e b)]
          · rw [Finset.sum_eq_single (e b)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx
            have h0 : (∑ y : QubitWord n, star (U s y (e a)) *
                if y = e b ∧ x = e b then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun y _ => by simp [hx]
            rw [h0, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx
        have h0 : (∑ y : Fin (2 ^ n), star (U s (e y) (e a)) *
            if y = b ∧ x = b then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hx]
        rw [h0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hlhs :
        (∑ s : S, (μ.prob s : ℂ) •
          kron3 (rotatedBasisProj (U' s) b).mat (rotatedBasisProj (U' s) b).mat
            (rotatedBasisProj (U' s) b).mat) (r1, r2, r3) (c1, c2, c3) =
        twirl3 μ (fun s => (U s)ᴴ) (kron3 (basisProj (e b)) (basisProj (e b)) (basisProj (e b)))
          (e r1, e r2, e r3) (e c1, e c2, e c3) := by
      unfold twirl3
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hterm :
          kron3 (U s)ᴴ (U s)ᴴ (U s)ᴴ *
              kron3 (basisProj (e b)) (basisProj (e b)) (basisProj (e b)) *
              kron3 (U s)ᴴᴴ (U s)ᴴᴴ (U s)ᴴᴴ =
            kron3 ((U s)ᴴ * basisProj (e b) * U s) ((U s)ᴴ * basisProj (e b) * U s)
              ((U s)ᴴ * basisProj (e b) * U s) := by
        simp only [Matrix.conjTranspose_conjTranspose]
        have hk : ∀ A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (QubitWord n) (QubitWord n) ℂ,
            kron3 A₁ B₁ C₁ * kron3 A₂ B₂ C₂ = kron3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
          intro A₁ B₁ C₁ A₂ B₂ C₂
          ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
          simp only [Matrix.mul_apply, kron3, Matrix.of_apply, Fintype.sum_prod_type]
          calc
            (∑ a : QubitWord n, ∑ d1 : QubitWord n, ∑ d2 : QubitWord n,
                A₁ x1 a * B₁ x2 d1 * C₁ x3 d2 * (A₂ a y1 * B₂ d1 y2 * C₂ d2 y3))
                = ∑ a : QubitWord n, ∑ d1 : QubitWord n,
                    (A₁ x1 a * A₂ a y1 * (B₁ x2 d1 * B₂ d1 y2)) *
                      ∑ d2 : QubitWord n, C₁ x3 d2 * C₂ d2 y3 := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d1 _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun d2 _ => by ring
            _ = (∑ a : QubitWord n, A₁ x1 a * A₂ a y1) *
                  (∑ d1 : QubitWord n, B₁ x2 d1 * B₂ d1 y2) *
                    (∑ d2 : QubitWord n, C₁ x3 d2 * C₂ d2 y3) := by
                  have h1 : ∀ a, (∑ d1 : QubitWord n,
                      (A₁ x1 a * A₂ a y1 * (B₁ x2 d1 * B₂ d1 y2)) *
                        ∑ d2 : QubitWord n, C₁ x3 d2 * C₂ d2 y3) =
                      (A₁ x1 a * A₂ a y1) * (∑ d1 : QubitWord n, B₁ x2 d1 * B₂ d1 y2) *
                        ∑ d2 : QubitWord n, C₁ x3 d2 * C₂ d2 y3 := fun a => by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
                  simp_rw [h1, ← Finset.sum_mul]
        rw [hk, hk]
      rw [hterm]
      simp only [kron3, Matrix.of_apply, hrot]
    have hsym3 : sym3Proj (QubitWord n) (e r1, e r2, e r3) (e c1, e c2, e c3) =
        sym3Proj (Fin (2 ^ n)) (r1, r2, r3) (c1, c2, c3) := by
      simp [sym3Proj, Prod.mk.injEq, e.injective.eq_iff]
    rw [hlhs, hent]
    simp only [Matrix.smul_apply, smul_eq_mul, hsym3]
  change (∑ b : Fin (2 ^ n), ∑ s : S, (μ.prob s : ℂ) •
      kron3 (rotatedBasisProj (U' s) b).mat (rotatedBasisProj (U' s) b).mat
        (rotatedBasisProj (U' s) b).mat) = _
  simp_rw [hperb, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 : (2 : ℂ) ^ n + 1 ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, hpow, Complex.one_re, Complex.zero_re] at hre
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have h2 : (2 : ℂ) ^ n + 2 ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, hpow, Complex.re_ofNat, Complex.zero_re] at hre
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  push_cast
  field_simp [h2n, h1, h2]

/-- Concrete 24-element single-qubit Clifford covariant shadow (`clifford1Dist`, `clifford1Op`):
simultaneously a weighted complex projective 3-design, tight rank-1 IC-POVM, and HKP classical
shadow with exact non-averaged variance Eq. (36) and `Var[ô | ρ] ≤ 3 Tr(O²)` Eq. (37). -/
theorem clifford1_covariant_isWeighted3Design :
    IsWeighted3Design (covariantRankOneDecomp clifford1Dist clifford1Op clifford1Op_unitary
      (fun _ => by norm_num [clifford1Dist])) := by
  let e1 : Fin (2 ^ 1) ≃ QubitWord 1 :=
    { toFun := fun b _ => b
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => by funext i; fin_cases i; rfl }
  let eqG : (Fin 1 → Clifford1) ≃ Clifford1 :=
    { toFun := fun g => g 0
      invFun := fun c _ => c
      left_inv := fun g => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  have h3 := qubit3Design_covariant_isWeighted3Design e1 (localCliffordDist 1) localCliffordOp
    localClifford1_isQubit3Design (fun _ => by
      simp [localCliffordDist])
  have hprob (g : Fin 1 → Clifford1) : (localCliffordDist 1).prob g = clifford1Dist.prob (eqG g) := by
    simp [localCliffordDist, clifford1Dist]
  have hop (g : Fin 1 → Clifford1) :
      reindexMatrix e1 (localCliffordOp g) = clifford1Op (eqG g) := by
    ext r c
    simp [reindexMatrix, localCliffordOp, e1, eqG]
  unfold IsWeighted3Design at h3 ⊢
  have h3' :
      (∑ i : (Fin 1 → Clifford1) × Fin 2,
        ((localCliffordDist 1).prob i.1 : ℂ) •
          kron3 (rotatedBasisProj (reindexMatrix e1 (localCliffordOp i.1)) i.2).mat
            (rotatedBasisProj (reindexMatrix e1 (localCliffordOp i.1)) i.2).mat
            (rotatedBasisProj (reindexMatrix e1 (localCliffordOp i.1)) i.2).mat) =
      ((6 : ℂ) / (((2 : ℂ) + 1) * ((2 : ℂ) + 2))) • sym3Proj (Fin 2) := by
    simpa [covariantRankOneDecomp] using h3
  rw [Nat.cast_ofNat, ← h3']
  refine Fintype.sum_equiv (Equiv.prodCongr eqG.symm (Equiv.refl (Fin 2))) _ _ (fun ⟨g, b⟩ => ?_)
  simp only [covariantRankOneDecomp, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [hprob (eqG.symm g), hop (eqG.symm g), Equiv.apply_symm_apply]

/-- Explicit 2×2 matrix of the 6 single-qubit MUB pure-state projectors (`±Z, ±X, ±Y`). -/
def qubitMUBMat : Fin 6 → Operator 2
  | ⟨0, _⟩ => !![1, 0; 0, 0]
  | ⟨1, _⟩ => !![0, 0; 0, 1]
  | ⟨2, _⟩ => !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  | ⟨3, _⟩ => !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2]
  | ⟨4, _⟩ => !![1 / 2, -(Complex.I / 2); Complex.I / 2, 1 / 2]
  | ⟨5, _⟩ => !![1 / 2, Complex.I / 2; -(Complex.I / 2), 1 / 2]

/-- Single-qubit MUB pure-state rank-1 projectors along `±Z, ±X, ±Y` (Section V p. 9). -/
def qubitMUBProj (i : Fin 6) : HermitianMat (Fin 2) ℂ :=
  ⟨qubitMUBMat i, by
    fin_cases i <;>
      (ext r c; fin_cases r <;> fin_cases c <;>
        (simp [qubitMUBMat]; try ring))⟩

/-- Explicit 6-outcome single-qubit MUB IC-POVM `μ_i = (1/3) • P_i` (`i : Fin 6`). -/
def qubitMUBPOVM : FinitePOVM (Fin 6) 2 where
  effect i := ((1 / 3 : ℝ) : ℂ) • (qubitMUBProj i).mat
  effect_sum := by
    ext r c
    rw [Matrix.sum_apply, Fin.sum_univ_six]
    fin_cases r <;> fin_cases c <;>
      (simp [qubitMUBProj, qubitMUBMat]; try ring)
  weight _ := 1 / 3
  weight_nonneg _ := by norm_num
  factor i := (qubitMUBProj i).mat
  effect_eq_factor i := by
    congr 1
    have hH : (qubitMUBProj i).matᴴ = (qubitMUBProj i).mat := (qubitMUBProj i).H.eq
    rw [hH]
    fin_cases i <;>
      (ext r c; fin_cases r <;> fin_cases c <;>
        simp [qubitMUBProj, qubitMUBMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> try norm_num [Complex.I_sq])

/-- Rank-1 decomposition of `qubitMUBPOVM` with uniform weight `w_i = 1/3`. -/
def qubitMUBRankOneDecomp : RankOneDecomp qubitMUBPOVM where
  weight _ := 1 / 3
  proj := qubitMUBProj
  weight_pos _ := by norm_num
  proj_idemp i := by
    fin_cases i <;>
      (ext r c; fin_cases r <;> fin_cases c <;>
        simp [qubitMUBProj, qubitMUBMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> try norm_num [Complex.I_sq])
  proj_trace i := by
    fin_cases i <;>
      (simp [HermitianMat.trace, qubitMUBProj, qubitMUBMat, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two]; try norm_num)
  effect_eq i := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_smul]
    ext r c
    simp [qubitMUBPOVM, effectVector, Matrix.smul_apply, Complex.real_smul]

/-- Section V p. 9 concrete verification: the 6-outcome single-qubit MUB IC-POVM is a genuine
weighted complex projective 3-design (`IsWeighted3Design`), hence a tight rank-1 IC-POVM with
`Tr(F_{I/2}⁻¹) = 5`, optimal state MSE `5 - Tr(ρ²)`, and worst-case variance `≤ 3 Tr(O²)`. -/
theorem qubitMUB_isWeighted3Design_and_tight :
    IsWeighted3Design qubitMUBRankOneDecomp ∧
    IsTightCanonFrame qubitMUBPOVM ∧
    (∀ hic,
      let p : Fin 6 → ℝ := fun i => (effectVector qubitMUBPOVM i).trace / 2
      let hp : ∀ i, 0 < p i := fun i => div_pos (qubitMUBRankOneDecomp.effect_trace_pos i) (by norm_num)
      LinearMap.trace ℝ (HermitianMat (Fin 2) ℂ)
        (weightedFrameInverse p (effectVector qubitMUBPOVM) hp hic).toLinearMap = 5) := by
  have h3 : IsWeighted3Design qubitMUBRankOneDecomp := by
    unfold IsWeighted3Design
    ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron3, sym3Proj, Matrix.of_apply,
      qubitMUBRankOneDecomp, qubitMUBProj]
    rw [Fin.sum_univ_six]
    fin_cases r1 <;> fin_cases r2 <;> fin_cases r3 <;>
      fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
      (simp [qubitMUBMat]; try ring_nf; try norm_num [Complex.I_sq])
  have h2d := weighted3Design_isWeighted2Design qubitMUBRankOneDecomp h3
  have htight := (tightRankOne_iff_weighted2Design (by omega) qubitMUBRankOneDecomp).mpr h2d
  refine ⟨h3, htight, fun hic => ?_⟩
  have hclosed := (tightRankOne_canonical_closed_form (by omega) qubitMUBRankOneDecomp htight).2 hic
  simpa using (by linarith [hclosed.2.2.1] :
    LinearMap.trace ℝ (HermitianMat (Fin 2) ℂ)
      (weightedFrameInverse (fun i => (effectVector qubitMUBPOVM i).trace / 2)
        (effectVector qubitMUBPOVM)
        (fun i => div_pos (qubitMUBRankOneDecomp.effect_trace_pos i) (by norm_num)) hic).toLinearMap = 5)

/-! ## Section 3: Single-Shot Boundedness (§II Eqs. (6)–(8)) & Sample Complexity (`c008`) -/

/-- Section II Eqs. (6)–(8): Single-shot estimator boundedness for ANY IC-POVM `E`, rescaled
frame `F_α`, and observable `O`:
1. `‖F_α⁻¹(μ_i)‖² = ⟪μ_i, (F_α⁻¹ ∘ F_α⁻¹)(μ_i)⟫_ℝ` (Eq. (7));
2. `|⟪O, F_α⁻¹(μ_i)⟫_ℝ| ≤ ‖O‖ * Real.sqrt ⟪μ_i, (F_α⁻¹ ∘ F_α⁻¹)(μ_i)⟫_ℝ` (Eq. (6));
3. For any operator-norm bound `C ≥ 0` on `F_α⁻²`, `⟪μ_i, F_α⁻²(μ_i)⟫_ℝ ≤ ‖μ_i‖² * C` (Eq. (8a));
4. For any rank-1 POVM decomposition `R` (`μ_i = w_i P_i`), `w_i ≤ 1`, hence `‖μ_i‖² ≤ 1` and
   `|⟪O, F_α⁻¹(μ_i)⟫_ℝ| ≤ ‖O‖ * Real.sqrt C` (Eq. (8b)). -/
theorem single_shot_boundedness_and_frame_norm {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (α : J → ℝ) (hα : ∀ i, 0 < α i)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (O : HermitianMat (Fin d) ℂ) (i : J) :
    let Finv := (weightedFrameInverse α (effectVector E) hα hic).toLinearMap
    let Finv2 := Finv.comp Finv
    ‖Finv (effectVector E i)‖ ^ 2 = ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ ∧
    |⟪O, Finv (effectVector E i)⟫_ℝ| ≤
      ‖O‖ * Real.sqrt ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ ∧
    (∀ C : ℝ, 0 ≤ C → (∀ X : HermitianMat (Fin d) ℂ, ⟪X, Finv2 X⟫_ℝ ≤ C * ‖X‖ ^ 2) →
      ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ ≤ ‖effectVector E i‖ ^ 2 * C ∧
      (∀ R : RankOneDecomp E,
        R.weight i ≤ 1 ∧ ‖effectVector E i‖ ^ 2 ≤ 1 ∧
        ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ ≤ C ∧
        |⟪O, Finv (effectVector E i)⟫_ℝ| ≤ ‖O‖ * Real.sqrt C)) := by
  dsimp only
  let Finv := (weightedFrameInverse α (effectVector E) hα hic).toLinearMap
  let Finv2 := Finv.comp Finv
  have hFinv_sym : ∀ u v, ⟪Finv u, v⟫_ℝ = ⟪u, Finv v⟫_ℝ := by
    intro u v
    have hu : frame α (effectVector E) (Finv u) = u :=
      (weightedFrameInverse α (effectVector E) hα hic).symm_apply_apply u
    have hv : frame α (effectVector E) (Finv v) = v :=
      (weightedFrameInverse α (effectVector E) hα hic).symm_apply_apply v
    calc
      ⟪Finv u, v⟫_ℝ = ⟪Finv u, frame α (effectVector E) (Finv v)⟫_ℝ := by rw [hv]
      _ = ⟪frame α (effectVector E) (Finv u), Finv v⟫_ℝ := (frame_symm _ _ _ _).symm
      _ = ⟪u, Finv v⟫_ℝ := by rw [hu]
  have h7 : ‖Finv (effectVector E i)‖ ^ 2 = ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hFinv_sym]
    rfl
  have h6 : |⟪O, Finv (effectVector E i)⟫_ℝ| ≤
      ‖O‖ * Real.sqrt ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ := by
    have hcs := abs_real_inner_le_norm O (Finv (effectVector E i))
    rwa [← Real.sqrt_sq (norm_nonneg (Finv (effectVector E i))), h7] at hcs
  refine ⟨h7, h6, fun C hC hbound => ?_⟩
  have h8a : ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ ≤ ‖effectVector E i‖ ^ 2 * C := by
    rw [mul_comm]
    exact hbound (effectVector E i)
  refine ⟨h8a, fun R => ?_⟩
  -- For any rank-1 POVM effect μ_i = w_i P_i, ∑_j μ_j = I and μ_j ≥ 0 ⇒ w_i = ⟪μ_i, P_i⟫ ≤ ⟪I, P_i⟫ = 1
  have hwi_le_one : R.weight i ≤ 1 := by
    have hsum : (∑ j : J, effectVector E j) = idHerm d := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      change ∑ j : J, E.effect j = 1
      exact E.effect_sum
    have hinner_sum : (∑ j : J, ⟪effectVector E j, R.proj i⟫_ℝ) = 1 := by
      rw [← sum_inner, hsum, idHerm_inner, R.proj_trace i]
    have hterm_nonneg (j : J) : 0 ≤ ⟪effectVector E j, R.proj i⟫_ℝ := by
      rw [R.effect_eq j, real_inner_smul_left]
      have hnn : 0 ≤ ⟪R.proj j, R.proj i⟫_ℝ := by
        rw [HermitianMat.inner_eq_re_trace]
        have hP : (R.proj j).mat * (R.proj i).mat =
            ((R.proj j).mat * (R.proj j).mat) * ((R.proj i).mat * (R.proj i).mat) := by
          rw [R.proj_idemp j, R.proj_idemp i]
        have hpsd : ((R.proj i).mat * (R.proj j).mat * (R.proj i).mat).PosSemidef := by
          have hj_psd : (R.proj j).mat.PosSemidef := by
            have h1 := Matrix.posSemidef_conjTranspose_mul_self (R.proj j).mat
            simpa [(R.proj j).H.eq, R.proj_idemp j] using h1
          have hmul := hj_psd.mul_mul_conjTranspose_same (R.proj i).mat
          simpa [(R.proj i).H.eq] using hmul
        have htr_eq : ((R.proj j).mat * (R.proj i).mat).trace =
            ((R.proj i).mat * (R.proj j).mat * (R.proj i).mat).trace := by
          calc
            ((R.proj j).mat * (R.proj i).mat).trace
                = ((R.proj j).mat * ((R.proj i).mat * (R.proj i).mat)).trace := by
                  rw [R.proj_idemp i]
            _ = ((R.proj i).mat * (R.proj j).mat * (R.proj i).mat).trace := by
                  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        change ((R.proj j).mat * (R.proj i).mat).trace.re ≥ 0
        rw [htr_eq]
        exact (Complex.le_def.mp hpsd.trace_nonneg).1
      exact mul_nonneg (le_of_lt (R.weight_pos j)) hnn
    have hdiag : ⟪effectVector E i, R.proj i⟫_ℝ = R.weight i := by
      rw [R.effect_eq i, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hpnorm : ‖R.proj i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
        change ((R.proj i).mat * (R.proj i).mat).trace.re = 1
        rw [R.proj_idemp i]
        exact R.proj_trace i
      rw [hpnorm, mul_one]
    have hle := Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ i)
    linarith
  have hnorm_le_one : ‖effectVector E i‖ ^ 2 ≤ 1 := by
    rw [R.effect_eq i, norm_smul, Real.norm_eq_abs, abs_of_pos (R.weight_pos i), mul_pow]
    have hpnorm : ‖R.proj i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
      change ((R.proj i).mat * (R.proj i).mat).trace.re = 1
      rw [R.proj_idemp i]
      exact R.proj_trace i
    rw [hpnorm, mul_one]
    have hwp := le_of_lt (R.weight_pos i)
    nlinarith
  have h8b : ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ ≤ C := by
    calc
      ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ ≤ ‖effectVector E i‖ ^ 2 * C := h8a
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right hnorm_le_one hC
      _ = C := one_mul C
  have h6b : |⟪O, Finv (effectVector E i)⟫_ℝ| ≤ ‖O‖ * Real.sqrt C := by
    calc
      |⟪O, Finv (effectVector E i)⟫_ℝ|
          ≤ ‖O‖ * Real.sqrt ⟪effectVector E i, Finv2 (effectVector E i)⟫_ℝ := h6
      _ ≤ ‖O‖ * Real.sqrt C :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h8b) (norm_nonneg O)
  exact ⟨hwi_le_one, hnorm_le_one, h8b, h6b⟩

/-- Mean of the single-shot observable score `i ↦ ⟪O, D i⟫_ℝ` under `povmRecordLaw E ρ hρ`
equals `⟪O, ρ⟫_ℝ` for every dual frame `D`. -/
theorem povmRecordLaw_expect_eq {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (O : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).expect (fun i => ⟪O, D i⟫_ℝ) = ⟪O, densityHerm ρ hρ⟫_ℝ := by
  unfold FinDist.expect
  have hprob (i : J) : (povmRecordLaw E ρ hρ).prob i = ⟪effectVector E i, densityHerm ρ hρ⟫_ℝ := by
    rw [HermitianMat.inner_eq_re_trace]; rfl
  simp_rw [hprob]
  calc
    (∑ i : J, ⟪effectVector E i, densityHerm ρ hρ⟫_ℝ * ⟪O, D i⟫_ℝ)
        = ⟪O, ∑ i : J, ⟪effectVector E i, densityHerm ρ hρ⟫_ℝ • D i⟫_ℝ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => (real_inner_smul_right O (D i) _).symm
    _ = ⟪O, densityHerm ρ hρ⟫_ℝ := by rw [hD (densityHerm ρ hρ)]

/-- Variance of the single-shot observable score `i ↦ ⟪O, D i⟫_ℝ` under `povmRecordLaw E ρ hρ`
equals `obsVariance E D (densityHerm ρ hρ) O` for every dual frame `D`. -/
theorem povmRecordLaw_variance_eq {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (O : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).variance (fun i => ⟪O, D i⟫_ℝ) =
      obsVariance E D (densityHerm ρ hρ) O := by
  unfold FinDist.variance obsVariance
  rw [povmRecordLaw_expect_eq E D hD hρ O]
  have hprob (i : J) : (povmRecordLaw E ρ hρ).prob i = ⟪effectVector E i, densityHerm ρ hρ⟫_ℝ := by
    rw [HermitianMat.inner_eq_re_trace]; rfl
  have hsum_p : (∑ i : J, (povmRecordLaw E ρ hρ).prob i) = 1 := (povmRecordLaw E ρ hρ).sum_one
  have hsum_f : (∑ i : J, (povmRecordLaw E ρ hρ).prob i * ⟪O, D i⟫_ℝ) = ⟪O, densityHerm ρ hρ⟫_ℝ :=
    povmRecordLaw_expect_eq E D hD hρ O
  have hexp : ∀ i : J, (povmRecordLaw E ρ hρ).prob i * (⟪O, D i⟫_ℝ - ⟪O, densityHerm ρ hρ⟫_ℝ) ^ 2 =
      (povmRecordLaw E ρ hρ).prob i * ⟪O, D i⟫_ℝ ^ 2 -
      2 * ⟪O, densityHerm ρ hρ⟫_ℝ * ((povmRecordLaw E ρ hρ).prob i * ⟪O, D i⟫_ℝ) +
      ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 * (povmRecordLaw E ρ hρ).prob i := fun i => by ring
  calc
    (∑ i : J, (povmRecordLaw E ρ hρ).prob i * (⟪O, D i⟫_ℝ - ⟪O, densityHerm ρ hρ⟫_ℝ) ^ 2)
        = (∑ i : J, (povmRecordLaw E ρ hρ).prob i * ⟪O, D i⟫_ℝ ^ 2) -
            2 * ⟪O, densityHerm ρ hρ⟫_ℝ * (∑ i : J, (povmRecordLaw E ρ hρ).prob i * ⟪O, D i⟫_ℝ) +
            ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 * (∑ i : J, (povmRecordLaw E ρ hρ).prob i) := by
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : J, ⟪effectVector E i, densityHerm ρ hρ⟫_ℝ * ⟪O, D i⟫_ℝ ^ 2) -
          ⟪O, densityHerm ρ hρ⟫_ℝ ^ 2 := by
          rw [hsum_p, hsum_f]
          simp_rw [hprob]
          ring

/-- Single-observable Chebyshev sample-mean copy guarantee for any IC-POVM `E` and dual frame `D`:
for `L ≥ ⌈v / (ε² δ)⌉` independent measurement shots (`obsVariance ≤ v`), the sample mean
achieves additive accuracy `ε` with failure probability at most `δ`. -/
theorem povm_chebyshev_sample_guarantee {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (O : HermitianMat (Fin d) ℂ)
    {v ε δ : ℝ} (hv : obsVariance E D (densityHerm ρ hρ) O ≤ v)
    (hε : 0 < ε) (hδ : 0 < δ) {L : ℕ} (hLpos : 0 < L)
    (hL : v / (ε ^ 2 * δ) ≤ (L : ℝ)) :
    ((povmRecordLaw E ρ hρ).probEvent fun ω : Fin L → J =>
      ε < |FinDist.avg (fun i => ⟪O, D i⟫_ℝ) ω - ⟪O, densityHerm ρ hρ⟫_ℝ|) ≤ δ := by
  have hcheb := (povmRecordLaw E ρ hρ).chebyshev_avg (fun i => ⟪O, D i⟫_ℝ) hLpos ε hε
  rw [povmRecordLaw_expect_eq E D hD hρ O, povmRecordLaw_variance_eq E D hD hρ O] at hcheb
  have hden : 0 < (L : ℝ) * ε ^ 2 := mul_pos (Nat.cast_pos.mpr hLpos) (sq_pos_of_pos hε)
  calc
    ((povmRecordLaw E ρ hρ).probEvent fun ω : Fin L → J =>
        ε < |FinDist.avg (fun i => ⟪O, D i⟫_ℝ) ω - ⟪O, densityHerm ρ hρ⟫_ℝ|)
        ≤ obsVariance E D (densityHerm ρ hρ) O / ((L : ℝ) * ε ^ 2) := hcheb
    _ ≤ v / ((L : ℝ) * ε ^ 2) := div_le_div_of_nonneg_right hv (le_of_lt hden)
    _ ≤ δ := by
        rw [div_le_iff₀ hden]
        have hmul := (div_le_iff₀ (mul_pos (sq_pos_of_pos hε) hδ)).mp hL
        linarith

/-- Multi-observable shared-record median-of-means guarantee for any IC-POVM `E` and dual frame
`D`: ONE shared stream of `medianShotBudget |Z| v ε δ = (2 * r + 1) * m` independent copies
simultaneously estimates every `O_z` (`z ∈ Z`) to accuracy `ε` with total failure probability `≤ δ`,
whenever `obsVariance E D ρ (O_z) ≤ v` for all `z`. -/
theorem povm_shared_median_of_means_guarantee {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {d : ℕ}
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (Os : Z → HermitianMat (Fin d) ℂ) {v ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hv : ∀ z, obsVariance E D (densityHerm ρ hρ) (Os z) ≤ v) :
    let m := medianBlockSize v ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (fun i => ⟪Os z, D i⟫_ℝ) r m record -
          ⟪Os z, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw E ρ hρ) r m).prob record) ≤ δ :=
  shared_shot_median_confidence (povmRecordLaw E ρ hρ)
    (fun z i => ⟪Os z, D i⟫_ℝ) (fun z => ⟪Os z, densityHerm ρ hρ⟫_ℝ)
    hε hδ
    (fun z => povmRecordLaw_expect_eq E D hD hρ (Os z))
    (fun z => by rw [povmRecordLaw_variance_eq E D hD hρ (Os z)]; exact hv z)

/-- Dimension-independent simultaneous multi-observable fresh-copy complexity for ANY weighted
complex projective 3-design (`IsWeighted3Design R`) in ANY Hilbert space dimension `d ≥ 1`
(including `qubitMUBPOVM`, `clifford1`, and arbitrary `n`-qubit unitary 3-designs):
for EVERY density state `ρ` and EVERY finite family `{O_z}_{z ∈ Z}` of traceless observables
with `‖O_z‖² ≤ B`, the shared median-of-means budget `medianShotBudget |Z| (3 * B) ε δ` —
**completely independent of the Hilbert space dimension `d`** — guarantees simultaneous error `≤ ε`
with total failure probability `≤ δ`. -/
theorem weighted3Design_dim_independent_sample_complexity {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (Os : Z → HermitianMat (Fin d) ℂ) (hO_tr : ∀ z, (Os z).trace = 0)
    {B ε δ : ℝ} (hB : ∀ z, ‖Os z‖ ^ 2 ≤ B) (hε : 0 < ε) (hδ : 0 < δ) :
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let m := medianBlockSize (3 * B) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (fun i => ⟪Os z, D_can i⟫_ℝ) r m record -
          ⟪Os z, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw E ρ hρ) r m).prob record) ≤ δ := by
  dsimp only
  have h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
  let hic := (tightRankOne_canonical_closed_form hd R htight).1
  let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
  let hp : ∀ i, 0 < p_can i := fun i =>
    div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
  let D_can := weightedDual p_can (effectVector E) hp hic
  have hD : IsDualFrame (effectVector E) D_can := fun x =>
    weighted_dual_reconstruct p_can (effectVector E) hp hic x
  refine povm_shared_median_of_means_guarantee E D_can hD hρ Os hε hδ (fun z => ?_)
  have h3b := (weighted3Design_worst_case_variance_bound hd R h3 hρ (Os z) (hO_tr z)).2
  have hle : obsVariance E D_can (densityHerm ρ hρ) (Os z) ≤ 3 * ‖Os z‖ ^ 2 := h3b
  linarith [hB z]

/-- Concrete circuit and sample-budget resource ledger summarizing the ancilla-free covariant
random-unitary and single-qubit MUB / Clifford-24 measurement protocols of [GenFrameShad23]:
1. `covariantPOVM` uses 0 ancillas, 1 unitary rotation circuit + 1 computational-basis measurement
   per state copy;
2. `qubitMUBPOVM` uses 6 outcomes (`3` Pauli settings, depth `1`, `0` entangling gates) while
   `clifford1` covariant shadow uses `24` unitary settings (`48` outcomes, depth `1`, `0` entangling
   gates);
3. For any `M` traceless observables with `‖O_z‖² ≤ B`, the 3-design median-of-means fresh-copy
   budget `medianShotBudget M (3 * B) ε δ` is monotonically bounded in `B` and independent of `d`. -/
def covariantAncillas : ℕ := 0
def qubitMUBOutcomes : ℕ := 6
def qubitMUBSettings : ℕ := 3
def qubitMUBDepth : ℕ := 1
def qubitMUBEntanglingGates : ℕ := 0
def clifford1CovariantOutcomes : ℕ := 48

theorem covariant_resource_ledger (M : ℕ) {B₁ B₂ ε δ : ℝ} (hB : B₁ ≤ B₂) :
    covariantAncillas = 0 ∧
    qubitMUBOutcomes = 2 * qubitMUBSettings ∧
    qubitMUBDepth = 1 ∧
    qubitMUBEntanglingGates = 0 ∧
    clifford1CovariantOutcomes = Fintype.card (Clifford1 × Fin 2) ∧
    medianShotBudget M (3 * B₁) ε δ ≤ medianShotBudget M (3 * B₂) ε δ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · decide
  · unfold medianShotBudget medianBlockSize
    refine Nat.mul_le_mul_left _ (max_le_max (le_refl _) (Nat.ceil_mono ?_))
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)

end QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
