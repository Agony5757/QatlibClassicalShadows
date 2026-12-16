/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HuHamShad21.VarianceFormFactors
public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sample Complexity Theorems (Theorems 1 & 2) and Nonlinear `k`-Copy Shadow Estimation

Formalizes [HuHamShad21] (`2102.10132v2`, Hong-Ye Hu & Yi-Zhuang You,
*Hamiltonian-Driven Shadow Tomography of Quantum States*), Eqs. (4), (12)–(14), (19),
Theorems 1–2, and Appendix E (Eqs. (E1)–(E5)):

1. **Variance identity, shift invariance, and Chebyshev sample complexity (Eqs. (12)–(14))**:
   Proves `Var(ô) = E[ô²] - (E[ô])² ≤ E[ô²]` (Eq. (14)), exact invariance of single-shot
   variance under scalar observable shifts `O ↦ O + c I` (justifying tracelessness `Tr(O) = 0`),
   and Chebyshev sample complexity `M ≥ Var(ô) / (ε δ²) ⇒ Pr(|o_avg - o| ≥ δ) ≤ ε` (Eq. (13),
   matching both the paper's `≥ δ` event and upstream `FinDist.chebyshev_avg`).
2. **Theorem 1 (off-diagonal) & Theorem 2 (traceless diagonal) sample complexity (`c005`, `c006`)**:
   General Theorems 1–2 from any single-shot second-moment upper bound `E[ô²] ≤ Tr(O²) F`,
   unconditional finite-`D` realizations on `ρ = I/D` using Module 2's exact `maxMixed_secondMoment_hamChannel`,
   explicit constant-copy (`O(1 / (ε δ²))`) intermediate-window diagonal Pauli sample complexity
   versus `Θ(D / (ε δ²))` for unitary 2-design shadows, and shared-record median-of-means
   simultaneous estimation of finite observable families via upstream `shared_shot_median_confidence`.
3. **Nonlinear `k`-copy shadow estimation, exact Eq. (E1) factorization, and Eq. (19) / (E4)–(E5)
   product variance bounds (`c011`)**:
   Defines `k`-fold tensor products `kTensor` on `Fin k → Fin D`, proves exact `k`-copy unbiasedness
   `E[Tr(O (ρ̂₁ ⊗ ⋯ ⊗ ρ̂_k))] = Tr(O ρ⊗k)` for every `k : ℕ` (generalizing Eq. (4)), exact SWAP
   purity unbiasedness `E[Tr(S (ρ̂₁ ⊗ ρ̂₂))] = Tr(ρ²)`, exact independent `k`-copy second-moment
   factorization (Eq. (E1)), the 8 sector-pair form factors `F_α(t)` (Eq. (E4)), and the Eq. (19) /
   Eq. (E5) product variance and copy-complexity bounds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction
open QatlibClassicalShadows.Papers.HuHamShad21.VarianceFormFactors

namespace QatlibClassicalShadows.Papers.HuHamShad21.SampleComplexityAndNonlinear

/-! ## Section 1: Variance Bound (Eq. (14)), Shift Invariance, and Chebyshev Copy Complexity (Eqs. (12)–(13)) -/

/-- Exact variance identity `Var(f) = E[f²] - (E[f])²` for any finite distribution. -/
theorem variance_eq_secondMoment_sub_sq {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) :
    p.variance f = p.expect (fun x => f x ^ 2) - (p.expect f) ^ 2 := by
  unfold FinDist.variance FinDist.expect
  have hexpand : ∀ x : X, p.prob x * (f x - ∑ y, p.prob y * f y) ^ 2 =
      p.prob x * f x ^ 2 - 2 * (∑ y, p.prob y * f y) * (p.prob x * f x) +
        (∑ y, p.prob y * f y) ^ 2 * p.prob x := fun x => by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one,
    mul_one]
  ring

/-- Eq. (14): Single-shot variance is bounded by the second moment `Var(f) ≤ E[f²]`. -/
theorem variance_le_secondMoment {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) :
    p.variance f ≤ p.expect (fun x => f x ^ 2) := by
  rw [variance_eq_secondMoment_sub_sq]
  linarith [sq_nonneg (p.expect f)]

/-- Adding a constant `c` shifts `expect` by `c` and leaves `variance` invariant. -/
theorem expect_add_const {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (c : ℝ) :
    p.expect (fun x => f x + c) = p.expect f + c := by
  unfold FinDist.expect
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one, one_mul]

theorem variance_add_const {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (c : ℝ) :
    p.variance (fun x => f x + c) = p.variance f := by
  unfold FinDist.variance
  rw [expect_add_const]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Chebyshev tail bound for the non-strict deviation event `Pr(|avg f - E[f]| ≥ δ) ≤ Var(f)/(M δ²)`
(Main Text p. 3, immediately preceding Eq. (13)). -/
theorem chebyshev_avg_ge {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (p : FinDist X) (f : X → ℝ) (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    FinDist.probEvent (L := M) p (fun ω : Fin M → X => δ ≤ |FinDist.avg f ω - p.expect f|) ≤
      p.variance f / ((M : ℝ) * δ ^ 2) := by
  have hnn : ∀ ω : Fin M → X, 0 ≤ p.probOf ω :=
    fun ω => Finset.prod_nonneg fun i _ => p.nonneg _
  have hstep1 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → X => δ ≤ |FinDist.avg f ω - p.expect f|),
        p.probOf ω ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → X => δ ≤ |FinDist.avg f ω - p.expect f|),
        p.probOf ω * (FinDist.avg f ω - p.expect f) ^ 2 / δ ^ 2 := by
    refine Finset.sum_le_sum fun ω hω => ?_
    have hge : δ ≤ |FinDist.avg f ω - p.expect f| := (Finset.mem_filter.mp hω).2
    have hsq : δ ^ 2 ≤ (FinDist.avg f ω - p.expect f) ^ 2 := by
      have h1 := sq_le_sq.mpr (by simpa [abs_of_pos hδ] using hge :
        |δ| ≤ |FinDist.avg f ω - p.expect f|)
      exact h1
    calc
      p.probOf ω = p.probOf ω * 1 := by ring
      _ ≤ p.probOf ω * ((FinDist.avg f ω - p.expect f) ^ 2 / δ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (hnn ω)
            rw [one_le_div (sq_pos_of_pos hδ)]
            exact hsq
      _ = p.probOf ω * (FinDist.avg f ω - p.expect f) ^ 2 / δ ^ 2 := by ring
  have hstep2 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → X => δ ≤ |FinDist.avg f ω - p.expect f|),
        p.probOf ω * (FinDist.avg f ω - p.expect f) ^ 2 / δ ^ 2 ≤
      ∑ ω : Fin M → X, p.probOf ω * (FinDist.avg f ω - p.expect f) ^ 2 / δ ^ 2 := by
    refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
    exact div_nonneg (mul_nonneg (hnn ω) (sq_nonneg _)) (sq_nonneg δ)
  have hstep3 :
      (∑ ω : Fin M → X, p.probOf ω * (FinDist.avg f ω - p.expect f) ^ 2 / δ ^ 2) =
        p.variance f / ((M : ℝ) * δ ^ 2) := by
    rw [← Finset.sum_div, FinDist.expect_avg_sub_sq p f hM, div_div]
  unfold FinDist.probEvent
  linarith

/-- Eq. (13): Whenever `M ≥ V / (ε δ²)` with `p.variance f ≤ V`, the empirical average over `M`
independent copies satisfies `Pr(|avg f - E[f]| ≥ δ) ≤ ε` (and likewise for strict `>`). -/
theorem chebyshev_sample_complexity {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (p : FinDist X) (f : X → ℝ) (hM : 0 < M) {V δ ε : ℝ}
    (hvar : p.variance f ≤ V) (hδ : 0 < δ) (hε : 0 < ε)
    (hbudget : V / (ε * δ ^ 2) ≤ (M : ℝ)) :
    FinDist.probEvent (L := M) p (fun ω : Fin M → X => δ ≤ |FinDist.avg f ω - p.expect f|) ≤ ε ∧
    FinDist.probEvent (L := M) p (fun ω : Fin M → X => δ < |FinDist.avg f ω - p.expect f|) ≤ ε := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hden : 0 < (M : ℝ) * δ ^ 2 := mul_pos hMpos (sq_pos_of_pos hδ)
  have hbound : p.variance f / ((M : ℝ) * δ ^ 2) ≤ ε := by
    have hV : V ≤ ε * ((M : ℝ) * δ ^ 2) := by
      have h1 := (div_le_iff₀ (mul_pos hε (sq_pos_of_pos hδ))).mp hbudget
      linarith
    have h1 : p.variance f ≤ ε * ((M : ℝ) * δ ^ 2) := le_trans hvar hV
    exact (div_le_iff₀ hden).mpr h1
  exact ⟨le_trans (chebyshev_avg_ge p f hM hδ) hbound,
    le_trans (FinDist.chebyshev_avg p f hM δ hδ) hbound⟩

/-! ## Section 2: Theorems 1 & 2 (Off-Diagonal and Diagonal Sample Complexity) & Shared-Record Median -/

/-- Single-shot classical shadow score `ô(U, b) = Re Tr(O M⁻¹(σ̂(U, b)))` (Eq. (3)). -/
def hamShadowScore {ι : Type} {D : ℕ} (U : ι → Operator D)
    (Minv : Operator D →ₗ[ℂ] Operator D) (O : Operator D) (p : ι × Fin D) : ℝ :=
  (O * Minv (snapshot (U p.1) p.2)).trace.re

/-- Adding a scalar multiple `c • I` to `O` shifts `hamShadowScore` by `c` whenever `Minv`
preserves trace, leaving single-shot variance completely unchanged (Main Text p. 3 & App. C). -/
theorem hamShadowScore_add_scalar {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D)
    (hMinv_tr : ∀ σ : Operator D, (Minv σ).trace = σ.trace)
    {ρ : Operator D} (hρ : IsDensityOperator ρ) (O : Operator D) (c : ℝ) :
    (∀ p : ι × Fin D,
      hamShadowScore U Minv (O + (c : ℂ) • (1 : Operator D)) p =
        hamShadowScore U Minv O p + c) ∧
    (shadowShotLaw μ U hU hρ).variance (hamShadowScore U Minv (O + (c : ℂ) • (1 : Operator D))) =
      (shadowShotLaw μ U hU hρ).variance (hamShadowScore U Minv O) := by
  have hshift : ∀ p : ι × Fin D,
      hamShadowScore U Minv (O + (c : ℂ) • (1 : Operator D)) p =
        hamShadowScore U Minv O p + c := fun p => by
    unfold hamShadowScore
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hMinv_tr, snapshot_trace (hU p.1) p.2, mul_one, Complex.add_re,
      Complex.ofReal_re]
  refine ⟨hshift, ?_⟩
  have hfun : hamShadowScore U Minv (O + (c : ℂ) • (1 : Operator D)) =
      fun p => hamShadowScore U Minv O p + c := funext hshift
  rw [hfun]
  exact variance_add_const _ _ c

/-- **Theorem 1 (Off-Diagonal Observable Sample Complexity, Main Text p. 4, Claim `c005`)**:
For any unbiased Hamiltonian-driven shadow ensemble `(μ, U, Minv)` and off-diagonal observable
`O_o` whose single-shot second moment is bounded by `Tr(O_o²) · F_o`,
`M ≥ Tr(O_o²) · F_o / (ε δ²)` independent copies of `ρ` suffice to estimate `Tr(O_o ρ)` within
additive error `δ` with failure probability at most `ε`. -/
theorem theorem1_offDiag_sample_complexity {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (hinv : Minv (shadowChannel μ U ρ) = ρ)
    {Oo : Operator D} (hOo : offDiagPart Oo = Oo) {FoBound δ ε : ℝ}
    (hsecond : (shadowShotLaw μ U hU hρ).expect (fun p => hamShadowScore U Minv Oo p ^ 2) ≤
      (Oo * Oo).trace.re * FoBound)
    {M : ℕ} (hM : 0 < M) (hδ : 0 < δ) (hε : 0 < ε)
    (hbudget : (Oo * Oo).trace.re * FoBound / (ε * δ ^ 2) ≤ (M : ℝ)) :
    FinDist.probEvent (L := M) (shadowShotLaw μ U hU hρ)
      (fun ω => δ ≤ |FinDist.avg (hamShadowScore U Minv Oo) ω - (Oo * ρ).trace.re|) ≤ ε := by
  have _ := hOo
  have hmean : (shadowShotLaw μ U hU hρ).expect (hamShadowScore U Minv Oo) = (Oo * ρ).trace.re :=
    linear_estimator_unbiased μ U hU Minv hρ hinv Oo
  have hvar : (shadowShotLaw μ U hU hρ).variance (hamShadowScore U Minv Oo) ≤
      (Oo * Oo).trace.re * FoBound :=
    le_trans (variance_le_secondMoment _ _) hsecond
  rw [← hmean]
  exact (chebyshev_sample_complexity (shadowShotLaw μ U hU hρ) (hamShadowScore U Minv Oo)
    hM hvar hδ hε hbudget).1

/-- **Theorem 2 (Traceless Diagonal Observable Sample Complexity, Main Text p. 4, Claim `c006`)**:
For any unbiased Hamiltonian-driven shadow ensemble `(μ, U, Minv)` and traceless diagonal
observable `O_d` whose single-shot second moment is bounded by `Tr(O_d²) · F_d`,
`M ≥ Tr(O_d²) · F_d / (ε δ²)` independent copies of `ρ` suffice to estimate `Tr(O_d ρ)` within
additive error `δ` with failure probability at most `ε`. -/
theorem theorem2_diag_sample_complexity {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (hinv : Minv (shadowChannel μ U ρ) = ρ)
    {Od : Operator D} (hOd : tracelessDiagPart Od = Od) {FdBound δ ε : ℝ}
    (hsecond : (shadowShotLaw μ U hU hρ).expect (fun p => hamShadowScore U Minv Od p ^ 2) ≤
      (Od * Od).trace.re * FdBound)
    {M : ℕ} (hM : 0 < M) (hδ : 0 < δ) (hε : 0 < ε)
    (hbudget : (Od * Od).trace.re * FdBound / (ε * δ ^ 2) ≤ (M : ℝ)) :
    FinDist.probEvent (L := M) (shadowShotLaw μ U hU hρ)
      (fun ω => δ ≤ |FinDist.avg (hamShadowScore U Minv Od) ω - (Od * ρ).trace.re|) ≤ ε := by
  have _ := hOd
  have hmean : (shadowShotLaw μ U hU hρ).expect (hamShadowScore U Minv Od) = (Od * ρ).trace.re :=
    linear_estimator_unbiased μ U hU Minv hρ hinv Od
  have hvar : (shadowShotLaw μ U hU hρ).variance (hamShadowScore U Minv Od) ≤
      (Od * Od).trace.re * FdBound :=
    le_trans (variance_le_secondMoment _ _) hsecond
  rw [← hmean]
  exact (chebyshev_sample_complexity (shadowShotLaw μ U hU hρ) (hamShadowScore U Minv Od)
    hM hvar hδ hε hbudget).1

/-- **Unconditional Finite-`D` Theorems 1 & 2 on the Maximally Mixed State `ρ = I / D`**:
Without any diagrammatic approximation hypothesis, for ANY finite unitary ensemble realizing
`hamChannel D r₁ r₂` (`offRateD ≠ 0, diagRateD ≠ 0`):
- Off-diagonal Hermitian `O_o` is estimated with `M ≥ (α_D / D) Tr(O_o²) / (ε δ²)` copies;
- Traceless diagonal Hermitian `O_d` is estimated with `M ≥ (β_D / D) Tr(O_d²) / (ε δ²)` copies. -/
theorem unconditional_maxMixed_theorems_one_and_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD : 0 < D) (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    {r1 r2 : ℝ} (ho : offRateD D r1 r2 ≠ 0) (hd : diagRateD D r1 r2 ≠ 0)
    (hchan : ∀ X : Operator D, shadowChannel μ U X = hamChannel D r1 r2 X)
    {Oo Od : Operator D}
    (hOoH : Oo.IsHermitian) (hOo : offDiagPart Oo = Oo)
    (hOdH : Od.IsHermitian) (hOd : tracelessDiagPart Od = Od)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {Mo Md : ℕ} (hMo : 0 < Mo) (hMd : 0 < Md)
    (hbud_o : (Oo * Oo).trace.re * (alphaD D r1 r2 / (D : ℝ)) / (ε * δ ^ 2) ≤ (Mo : ℝ))
    (hbud_d : (Od * Od).trace.re * (betaD D r1 r2 / (D : ℝ)) / (ε * δ ^ 2) ≤ (Md : ℝ)) :
    let Minv := twoRateLinearMap (alphaD D r1 r2) (betaD D r1 r2)
    let law := shadowShotLaw μ U hU (maxMixedState_density hD)
    FinDist.probEvent (L := Mo) law
      (fun ω => δ ≤ |FinDist.avg (hamShadowScore U Minv Oo) ω -
        (Oo * maxMixedState D).trace.re|) ≤ ε ∧
    FinDist.probEvent (L := Md) law
      (fun ω => δ ≤ |FinDist.avg (hamShadowScore U Minv Od) ω -
        (Od * maxMixedState D).trace.re|) ≤ ε := by
  dsimp only
  let Minv := twoRateLinearMap (D := D) (alphaD D r1 r2) (betaD D r1 r2)
  have hinv : Minv (shadowChannel μ U (maxMixedState D)) = maxMixedState D := by
    rw [hchan (maxMixedState D)]
    exact hamRecon_hamChannel hD ho hd (maxMixedState D)
  have hOo_tr : Oo.trace = 0 := by rw [← hOo, trace_offDiagPart]
  have hOd_tr : Od.trace = 0 := by rw [← hOd, trace_tracelessDiagPart hD]
  have hOo_td : tracelessDiagPart Oo = 0 := by rw [← hOo, tracelessDiagPart_offDiagPart]
  have hOd_od : offDiagPart Od = 0 := by rw [← hOd, offDiagPart_tracelessDiagPart]
  have hsec_o :
      (shadowShotLaw μ U hU (maxMixedState_density hD)).expect
        (fun p => hamShadowScore U Minv Oo p ^ 2) ≤
        (Oo * Oo).trace.re * (alphaD D r1 r2 / (D : ℝ)) := by
    have h := maxMixed_secondMoment_hamChannel hD μ U hU ho hd hchan hOoH hOo_tr
    rw [hOo, hOo_td, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero, add_zero] at h
    change (shadowShotLaw μ U hU (maxMixedState_density hD)).expect
      (fun p => ((Oo * twoRateLinearMap (alphaD D r1 r2) (betaD D r1 r2)
        (snapshot (U p.1) p.2)).trace.re) ^ 2) ≤ _
    rw [h]; linarith
  have hsec_d :
      (shadowShotLaw μ U hU (maxMixedState_density hD)).expect
        (fun p => hamShadowScore U Minv Od p ^ 2) ≤
        (Od * Od).trace.re * (betaD D r1 r2 / (D : ℝ)) := by
    have h := maxMixed_secondMoment_hamChannel hD μ U hU ho hd hchan hOdH hOd_tr
    rw [hOd, hOd_od, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero, zero_add] at h
    change (shadowShotLaw μ U hU (maxMixedState_density hD)).expect
      (fun p => ((Od * twoRateLinearMap (alphaD D r1 r2) (betaD D r1 r2)
        (snapshot (U p.1) p.2)).trace.re) ^ 2) ≤ _
    rw [h]; linarith
  exact ⟨theorem1_offDiag_sample_complexity μ U hU Minv (maxMixedState_density hD) hinv hOo
      hsec_o hMo hδ hε hbud_o,
    theorem2_diag_sample_complexity μ U hU Minv (maxMixedState_density hD) hinv hOd
      hsec_d hMd hδ hε hbud_d⟩

/-- **Intermediate-Window Pauli Copy-Complexity Advantage (Constant vs Exponential in `N`)**:
For any traceless diagonal Pauli `O_d` (`O_d² = I`, `Tr(O_d²) = D`) in the intermediate band
`c₁ ≤ |r| ≤ c₂ < 1`, the diagonal variance upper bound `Tr(O_d²) · F_d(D, r, O_d, ρ)` is bounded
by the `D`-INDEPENDENT constant `C(c₁) = 1/c₁⁴ + 1/c₁² + 6/c₁⁴ + 2/c₁⁸ = O(1)` (so `O(1/(ε δ²))`
copies suffice instead of `Θ(D/(ε δ²))` for unitary 2-design shadows!), while off-diagonal Paulis
retain `Tr(O_o²) · F_o ≤ D · (1/(1 - c₂⁴) + 2/D) = O(D)`. -/
theorem intermediate_window_pauli_constant_diag_copies {D : ℕ} (hD : 0 < D)
    {c1 c2 r : ℝ} (hc1 : 0 < c1) (hc2 : c2 < 1) (hlo : c1 ≤ |r|) (hhi : |r| ≤ c2)
    {Oo Od ρ : Operator D} (hOo_sq : Oo * Oo = 1) (hOd_sq : Od * Od = 1)
    (hρ : IsDensityOperator ρ) :
    (Oo * Oo).trace.re * Fo D r Oo ρ ≤ (D : ℝ) * (1 / (1 - c2 ^ 4)) + 2 ∧
    (Od * Od).trace.re * Fd D r Od ρ ≤ 7 / c1 ^ 4 + 1 / c1 ^ 2 + 2 / c1 ^ 8 := by
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hTrO : (Oo * Oo).trace.re = (D : ℝ) := by
    rw [hOo_sq, Matrix.trace_one, Fintype.card_fin]; simp
  have hTrD : (Od * Od).trace.re = (D : ℝ) := by
    rw [hOd_sq, Matrix.trace_one, Fintype.card_fin]; simp
  have ⟨hFo, hFd⟩ :=
    intermediate_window_simultaneous_advantage hD hc1 hc2 hlo hhi hOo_sq hOd_sq hρ
  constructor
  · rw [hTrO]
    have hmul := mul_le_mul_of_nonneg_left hFo hDpos.le
    have hrew : (D : ℝ) * (1 / (1 - c2 ^ 4) + 2 / (D : ℝ)) =
        (D : ℝ) * (1 / (1 - c2 ^ 4)) + 2 := by
      field_simp [hDpos.ne']
    linarith
  · rw [hTrD]
    have hmul := mul_le_mul_of_nonneg_left hFd hDpos.le
    have hrew : (D : ℝ) * ((1 / c1 ^ 4 + 1 / c1 ^ 2 + 6 / ((D : ℝ) * c1 ^ 4) +
        2 / ((D : ℝ) ^ 2 * c1 ^ 8)) / (D : ℝ)) =
        1 / c1 ^ 4 + 1 / c1 ^ 2 + 6 / ((D : ℝ) * c1 ^ 4) + 2 / ((D : ℝ) ^ 2 * c1 ^ 8) := by
      field_simp [hDpos.ne']
    have h1 : 6 / ((D : ℝ) * c1 ^ 4) ≤ 6 / c1 ^ 4 := by
      refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hc1 4) ?_
      nlinarith [pow_pos hc1 4]
    have h2 : 2 / ((D : ℝ) ^ 2 * c1 ^ 8) ≤ 2 / c1 ^ 8 := by
      refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hc1 8) ?_
      have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
      nlinarith [pow_pos hc1 8]
    have h7 : 1 / c1 ^ 4 + 6 / c1 ^ 4 = 7 / c1 ^ 4 := by ring
    linarith

/-- **Multi-Observable Median-of-Means Enhancement (reusing upstream `SharedShotMedian`)**:
For any finite nonempty family of observables `{O_z}_{z ∈ Z}` with uniform single-shot variance
bound `v`, a single shared stream of `medianShotBudget (Fintype.card Z) v δ ε` Hamiltonian-driven
shadow copies simultaneously estimates ALL `|Z|` expectations `Tr(O_z ρ)` within additive error
`δ` with joint failure probability at most `ε`. -/
theorem hamShadow_shared_median_confidence {ι Z : Type} [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {D : ℕ}
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (hinv : Minv (shadowChannel μ U ρ) = ρ) (O : Z → Operator D)
    {v δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hvar : ∀ z : Z, (shadowShotLaw μ U hU hρ).variance (hamShadowScore U Minv (O z)) ≤ v) :
    let m := medianBlockSize v δ
    let r := medianHalfWidth (Fintype.card Z) ε
    (∑ record ∈ Finset.univ.filter
        (fun record => ∃ z : Z,
          δ < |sharedShotMedian (hamShadowScore U Minv (O z)) r m record - (O z * ρ).trace.re|),
        (sharedShotLaw (shadowShotLaw μ U hU hρ) r m).prob record) ≤ ε :=
  shared_shot_median_confidence (shadowShotLaw μ U hU hρ)
    (fun z => hamShadowScore U Minv (O z)) (fun z => (O z * ρ).trace.re)
    hδ hε (fun z => linear_estimator_unbiased μ U hU Minv hρ hinv (O z)) hvar

/-! ## Section 3: Nonlinear `k`-Copy Shadow Estimation & Appendix E Variance Bounds (Eqs. (4), (19), (E1)–(E5)) -/

/-- `k`-fold tensor product `A 0 ⊗ ⋯ ⊗ A (k-1)` as a matrix on `Fin k → Fin D`. -/
def kTensor {k D : ℕ} (A : Fin k → Operator D) :
    Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ :=
  Matrix.of fun r c => ∏ j : Fin k, A j (r j) (c j)

theorem kTensor_mul {k D : ℕ} (A B : Fin k → Operator D) :
    kTensor A * kTensor B = kTensor (fun j => A j * B j) := by
  ext r c
  simp only [Matrix.mul_apply, kTensor, Matrix.of_apply]
  have hmul : ∀ m : Fin k → Fin D,
      (∏ j : Fin k, A j (r j) (m j)) * (∏ j : Fin k, B j (m j) (c j)) =
        ∏ j : Fin k, A j (r j) (m j) * B j (m j) (c j) :=
    fun m => (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  exact (Fintype.prod_sum fun j x => A j (r j) x * B j x (c j)).symm

theorem kTensor_trace {k D : ℕ} (A : Fin k → Operator D) :
    (kTensor A).trace = ∏ j : Fin k, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag, kTensor, Matrix.of_apply]
  exact (Fintype.prod_sum fun j x => A j x x).symm

/-- `k`-copy nonlinear classical shadow estimator `ô_k = Re Tr(O (ρ̂₁ ⊗ ⋯ ⊗ ρ̂_k))` (App. E, Eq. (19)). -/
def kCopyEstimate {ι : Type} {k D : ℕ} (U : ι → Operator D)
    (Minv : Operator D →ₗ[ℂ] Operator D)
    (O : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ)
    (ω : Fin k → ι × Fin D) : ℝ :=
  (O * kTensor (fun j => Minv (snapshot (U (ω j).1) (ω j).2))).trace.re

/-- **General `k`-copy Unbiasedness (Eq. (4) for all `k : ℕ`, Appendix E)**:
For EVERY `k : ℕ` and EVERY `k`-copy observable `O`, averaging `kCopyEstimate U Minv O ω` over
`k` independent draws from `shadowShotLaw` equals `Re Tr(O ρ⊗k)` identically. -/
theorem kCopyEstimate_unbiased {ι : Type} [Fintype ι] {k D : ℕ}
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (hinv : Minv (shadowChannel μ U ρ) = ρ)
    (O : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ) :
    let law := shadowShotLaw μ U hU hρ
    (∑ ω : Fin k → ι × Fin D, law.probOf ω * kCopyEstimate U Minv O ω) =
      (O * kTensor (fun _ : Fin k => ρ)).trace.re := by
  dsimp only
  let law := shadowShotLaw μ U hU hρ
  have hmean :
      (∑ p : ι × Fin D, (law.prob p : ℂ) • Minv (snapshot (U p.1) p.2)) = ρ := by
    rw [Fintype.sum_prod_type]
    have hrew :
        (∑ i : ι, ∑ b : Fin D, (law.prob (i, b) : ℂ) • Minv (snapshot (U i) b)) =
          ∑ i : ι, (μ.prob i : ℂ) •
            ∑ b : Fin D, ((U i * ρ * (U i)ᴴ) b b) • Minv (snapshot (U i) b) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [law, shadowShotLaw, Complex.ofReal_mul, smul_smul,
        bornProb_eq_complex (U i) hρ.1.isHermitian b]
    exact hrew.trans (classicalShadow_unbiased μ U Minv hinv)
  have htensor :
      (∑ ω : Fin k → ι × Fin D, (law.probOf ω : ℂ) •
          kTensor (fun j => Minv (snapshot (U (ω j).1) (ω j).2))) =
        kTensor (fun _ : Fin k => ρ) := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kTensor, Matrix.of_apply]
    have hprod_prob : ∀ ω : Fin k → ι × Fin D,
        (law.probOf ω : ℂ) * ∏ j : Fin k, Minv (snapshot (U (ω j).1) (ω j).2) (r j) (c j) =
          ∏ j : Fin k, (law.prob (ω j) : ℂ) * Minv (snapshot (U (ω j).1) (ω j).2) (r j) (c j) := by
      intro ω
      unfold FinDist.probOf
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod_prob]
    rw [← Fintype.prod_sum fun j p => (law.prob p : ℂ) * Minv (snapshot (U p.1) p.2) (r j) (c j)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hentry := congrFun (congrFun hmean (r j)) (c j)
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hentry
  have hC :
      (∑ ω : Fin k → ι × Fin D, (law.probOf ω : ℂ) *
          (O * kTensor (fun j => Minv (snapshot (U (ω j).1) (ω j).2))).trace) =
        (O * kTensor (fun _ : Fin k => ρ)).trace := by
    calc
      (∑ ω : Fin k → ι × Fin D, (law.probOf ω : ℂ) *
          (O * kTensor (fun j => Minv (snapshot (U (ω j).1) (ω j).2))).trace)
          = (O * ∑ ω : Fin k → ι × Fin D, (law.probOf ω : ℂ) •
              kTensor (fun j => Minv (snapshot (U (ω j).1) (ω j).2))).trace := by
            simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
              smul_eq_mul]
      _ = (O * kTensor (fun _ : Fin k => ρ)).trace := by rw [htensor]
  have hre := congrArg Complex.re hC
  simpa only [kCopyEstimate, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hre

/-- Two-copy SWAP operator `S` on `Fin 2 → Fin D`, satisfying `Tr(S (ρ ⊗ ρ)) = Tr(ρ²)`. -/
def swapOp (D : ℕ) : Matrix (Fin 2 → Fin D) (Fin 2 → Fin D) ℂ :=
  Matrix.of fun r c => if r 0 = c 1 ∧ r 1 = c 0 then (1 : ℂ) else 0

theorem trace_swapOp_mul_kTensor {D : ℕ} (A B : Operator D) :
    (swapOp D * kTensor (fun j : Fin 2 => if j = 0 then A else B)).trace = (A * B).trace := by
  let e : (Fin 2 → Fin D) ≃ Fin D × Fin D :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p j => if j = 0 then p.1 else p.2
      left_inv := fun f => by funext j; fin_cases j <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, kTensor, Matrix.of_apply,
    Fin.prod_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hinner (a b : Fin D) :
      (∑ x : Fin 2 → Fin D,
        (if a = x 1 ∧ b = x 0 then (1 : ℂ) else 0) * (A (x 0) a * B (x 1) b)) =
      A b a * B a b := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
    have hstep :
        (∑ x : Fin D, ∑ y : Fin D, (if a = y ∧ b = x then (1 : ℂ) else 0) * (A x a * B y b)) =
        ∑ x : Fin D, ∑ y : Fin D, if x = b then (if y = a then A x a * B y b else 0) else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x = b
      · subst hx
        by_cases hy : y = a
        · subst hy; simp
        · have hy' : a ≠ y := Ne.symm hy
          simp [hy, hy']
      · have hx' : b ≠ x := Ne.symm hx
        simp [hx, hx']
    rw [hstep]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  simp_rw [hinner, e, Equiv.coe_fn_symm_mk, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [Finset.sum_comm]

/-- Exact Eq. (4) purity estimator: `E[kCopyEstimate U Minv (swapOp D)] = Re Tr(ρ²)`. -/
theorem swap_purity_unbiased {ι : Type} [Fintype ι] {D : ℕ}
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (hinv : Minv (shadowChannel μ U ρ) = ρ) :
    let law := shadowShotLaw μ U hU hρ
    (∑ ω : Fin 2 → ι × Fin D, law.probOf ω * kCopyEstimate U Minv (swapOp D) ω) =
      (ρ * ρ).trace.re := by
  dsimp only
  rw [kCopyEstimate_unbiased μ U hU Minv hρ hinv (swapOp D)]
  have hEq : kTensor (fun _ : Fin 2 => ρ) = kTensor (fun j : Fin 2 => if j = 0 then ρ else ρ) := by
    congr 1; funext j; simp
  rw [hEq, trace_swapOp_mul_kTensor]

/-- **Appendix E Eq. (E1) Exact Independent `k`-Copy Second-Moment Factorization (Product Form)**:
For ANY `k`-copy tensor-product observable `O = kTensor O_j` where every factor `O_j` and every
reconstructed shadow `Minv (snapshot (U i) b)` is Hermitian (so each single-copy trace is real),
the `k`-copy second moment factors EXACTLY into the product of the `k` single-copy second moments:
`E[kCopyEstimate(⊗_j O_j)²] = ∏_j E[hamShadowScore(O_j)²]`. -/
theorem kCopy_product_secondMoment_factorizes {ι : Type} [Fintype ι] {k D : ℕ}
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D)
    (hMinvH : ∀ A : Operator D, A.IsHermitian → (Minv A).IsHermitian)
    {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (O : Fin k → Operator D) (hOH : ∀ j : Fin k, (O j).IsHermitian) :
    let law := shadowShotLaw μ U hU hρ
    (∑ ω : Fin k → ι × Fin D, law.probOf ω * kCopyEstimate U Minv (kTensor O) ω ^ 2) =
      ∏ j : Fin k, law.expect (fun p => hamShadowScore U Minv (O j) p ^ 2) := by
  dsimp only
  let law := shadowShotLaw μ U hU hρ
  have hreal (j : Fin k) (p : ι × Fin D) :
      ((O j * Minv (snapshot (U p.1) p.2)).trace) =
        ((hamShadowScore U Minv (O j) p : ℝ) : ℂ) := by
    have hMH : (Minv (snapshot (U p.1) p.2)).IsHermitian :=
      hMinvH _ (snapshot_hermitian (U p.1) p.2)
    have hstar : star (O j * Minv (snapshot (U p.1) p.2)).trace =
        (O j * Minv (snapshot (U p.1) p.2)).trace := by
      calc
        star (O j * Minv (snapshot (U p.1) p.2)).trace
            = ((O j * Minv (snapshot (U p.1) p.2))ᴴ).trace := (Matrix.trace_conjTranspose _).symm
        _ = (Minv (snapshot (U p.1) p.2) * O j).trace := by
              rw [Matrix.conjTranspose_mul, hMH.eq, (hOH j).eq]
        _ = (O j * Minv (snapshot (U p.1) p.2)).trace := Matrix.trace_mul_comm _ _
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have hest (ω : Fin k → ι × Fin D) :
      kCopyEstimate U Minv (kTensor O) ω =
        ∏ j : Fin k, hamShadowScore U Minv (O j) (ω j) := by
    unfold kCopyEstimate
    rw [kTensor_mul, kTensor_trace]
    have hprod : (∏ j : Fin k, (O j * Minv (snapshot (U (ω j).1) (ω j).2)).trace) =
        ((∏ j : Fin k, hamShadowScore U Minv (O j) (ω j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun j _ => hreal j (ω j)
    rw [hprod, Complex.ofReal_re]
  have hsq : ∀ ω : Fin k → ι × Fin D,
      kCopyEstimate U Minv (kTensor O) ω ^ 2 =
        ∏ j : Fin k, hamShadowScore U Minv (O j) (ω j) ^ 2 := fun ω => by
    rw [hest ω, Finset.prod_pow]
  simp_rw [hsq]
  exact FinDist.expect_prod law (fun j p => hamShadowScore U Minv (O j) p ^ 2)

/-- **Appendix E Eq. (E1) General `k`-Copy Operator Tensor Factorization**:
For ANY (possibly entangled) `k`-copy operator `O : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ`,
the complex second moment `E[(Tr(O (ρ̂₁ ⊗ ⋯ ⊗ ρ̂_k)))²]` factors identically through the `k`-fold
tensor power of the single-copy second-moment kernel
`V_exact(a, b, c, d) = E[ρ̂_{a b} · ρ̂_{c d}]`. -/
def singleCopySecondMomentKernel {ι : Type} [Fintype ι] {D : ℕ}
    (law : FinDist (ι × Fin D)) (U : ι → Operator D) (Minv : Operator D →ₗ[ℂ] Operator D)
    (a b c d : Fin D) : ℂ :=
  ∑ p : ι × Fin D, (law.prob p : ℂ) *
    (Minv (snapshot (U p.1) p.2) a b * Minv (snapshot (U p.1) p.2) c d)

theorem appendixE_eqE1_general_kCopy_factorization {ι : Type} [Fintype ι] {k D : ℕ}
    (law : FinDist (ι × Fin D)) (U : ι → Operator D) (Minv : Operator D →ₗ[ℂ] Operator D)
    (O : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ) :
    (∑ ω : Fin k → ι × Fin D, (law.probOf ω : ℂ) *
        (O * kTensor (fun j => Minv (snapshot (U (ω j).1) (ω j).2))).trace ^ 2) =
      ∑ r₁ : Fin k → Fin D, ∑ c₁ : Fin k → Fin D,
      ∑ r₂ : Fin k → Fin D, ∑ c₂ : Fin k → Fin D,
        (O r₁ c₁ * O r₂ c₂) *
          ∏ j : Fin k, singleCopySecondMomentKernel law U Minv (c₁ j) (r₁ j) (c₂ j) (r₂ j) := by
  have hexpand (ω : Fin k → ι × Fin D) :
      (O * kTensor (fun j => Minv (snapshot (U (ω j).1) (ω j).2))).trace ^ 2 =
        ∑ r₁ : Fin k → Fin D, ∑ c₁ : Fin k → Fin D,
        ∑ r₂ : Fin k → Fin D, ∑ c₂ : Fin k → Fin D,
          (O r₁ c₁ * O r₂ c₂) *
            ∏ j : Fin k,
              (Minv (snapshot (U (ω j).1) (ω j).2) (c₁ j) (r₁ j) *
               Minv (snapshot (U (ω j).1) (ω j).2) (c₂ j) (r₂ j)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kTensor, Matrix.of_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun c₁ _ =>
      Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  have hpull :
      (∑ ω : Fin k → ι × Fin D,
        (law.probOf ω : ℂ) * ((O r₁ c₁ * O r₂ c₂) *
          ∏ j : Fin k,
            (Minv (snapshot (U (ω j).1) (ω j).2) (c₁ j) (r₁ j) *
             Minv (snapshot (U (ω j).1) (ω j).2) (c₂ j) (r₂ j)))) =
      (O r₁ c₁ * O r₂ c₂) *
        ∑ ω : Fin k → ι × Fin D,
          ∏ j : Fin k,
            ((law.prob (ω j) : ℂ) *
              (Minv (snapshot (U (ω j).1) (ω j).2) (c₁ j) (r₁ j) *
               Minv (snapshot (U (ω j).1) (ω j).2) (c₂ j) (r₂ j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold FinDist.probOf
    rw [Complex.ofReal_prod, mul_left_comm, ← Finset.prod_mul_distrib]
  rw [hpull]
  congr 1
  exact (Fintype.prod_sum fun j p =>
    (law.prob p : ℂ) *
      (Minv (snapshot (U p.1) p.2) (c₁ j) (r₁ j) *
       Minv (snapshot (U p.1) p.2) (c₂ j) (r₂ j))).symm

/-- The 8 sector-pair labels `α̃ = (α^L, α^R) ∈ {(o,o), (d,d), (I,o), (o,I), (I,d), (d,I), (o,d), (d,o)}`
from Eq. (19) and Appendix E Eqs. (E4)–(E5). -/
inductive SectorPair : Type
  | oo | dd | Io | oI | Id | dI | od | do_
  deriving DecidableEq

instance : Fintype SectorPair where
  elems := {.oo, .dd, .Io, .oI, .Id, .dI, .od, .do_}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> simp

/-- Appendix E Eq. (E4) combined sector form factors `F_{α̃}(t)`:
- `F_{(o,o)} = f₁ + f₂ + f₃`,
- `F_{(d,d)} = f₄ + f₅`,
- `F_{(I,o)} = F_{(o,I)} = f₆`,
- `F_{(I,d)} = F_{(d,I)} = f₇`,
- `F_{(o,d)} = F_{(d,o)} = f₈`. -/
def sectorFormFactor (D r : ℝ) : SectorPair → ℝ
  | .oo => f1 r + f2 r + f3 D r
  | .dd => f4 D r + f5 D r
  | .Io => f6 D r
  | .oI => f6 D r
  | .Id => f7 D r
  | .dI => f7 D r
  | .od => f8 D r
  | .do_ => f8 D r

theorem sectorFormFactor_nonneg {D r : ℝ} (hD : 0 < D) (hr : |r| < 1) (α : SectorPair) :
    0 ≤ sectorFormFactor D r α := by
  have hr4_ne : r ^ 4 ≠ 1 := by
    have hsq : r ^ 2 < 1 := by
      have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
      simpa using h
    nlinarith [sq_nonneg r]
  cases α with
  | oo =>
      have h1 := (f1_bounds hr).1
      have h2 := (f2_bounds hr).1
      have h3 := f3_nonneg hD.le hr
      simp only [sectorFormFactor]; linarith
  | dd =>
      have h4 := (f4_bounds hD r).1
      have h5 := f5_pos hD r
      simp only [sectorFormFactor]; linarith
  | Io =>
      simp only [sectorFormFactor, f6_eq_r_sq_div_D hD.ne' hr4_ne]; positivity
  | oI =>
      simp only [sectorFormFactor, f6_eq_r_sq_div_D hD.ne' hr4_ne]; positivity
  | Id =>
      simp only [sectorFormFactor]; exact (f7_bounds hD.le hr.le).1
  | dI =>
      simp only [sectorFormFactor]; exact (f7_bounds hD.le hr.le).1
  | od =>
      simp only [sectorFormFactor]; exact (f8_pos hD hr).le
  | do_ =>
      simp only [sectorFormFactor]; exact (f8_pos hD hr).le

theorem sectorFormFactor_long_time (D : ℝ) :
    sectorFormFactor D 0 .oo = 3 ∧
    sectorFormFactor D 0 .dd = 3 ∧
    sectorFormFactor D 0 .Io = 0 ∧
    sectorFormFactor D 0 .oI = 0 ∧
    sectorFormFactor D 0 .Id = 0 ∧
    sectorFormFactor D 0 .dI = 0 ∧
    sectorFormFactor D 0 .od = 2 ∧
    sectorFormFactor D 0 .do_ = 2 := by
  simp [sectorFormFactor]
  norm_num

/-- Single-leg contraction upper bounds underlying Appendix E Eq. (E5) (using `Tr(A² ρ) ≤ Tr(A²)`
and `Tr(A² diag(ρ)) ≤ Tr(A²)` for every density operator `ρ` and Hermitian `A`):
- `correctedOffDiagVar D r O_o ρ ≤ Tr(O_o²) · F_{(o,o)}(t)`,
- `diagVar D r O_d ρ ≤ Tr(O_d²) · F_{(d,d)}(t)`. -/
theorem single_leg_sector_upper_bounds {D : ℕ} (hD : 0 < D) {r : ℝ} (hr : |r| < 1)
    {Oo Od ρ : Operator D}
    (hOoH : Oo.IsHermitian) (hOo : offDiagPart Oo = Oo)
    (hOdH : Od.IsHermitian) (hOd : tracelessDiagPart Od = Od)
    (hρ : IsDensityOperator ρ) :
    correctedOffDiagVar D r Oo ρ ≤ (Oo * Oo).trace.re * sectorFormFactor (D : ℝ) r .oo ∧
    diagVar D r Od ρ ≤ (Od * Od).trace.re * sectorFormFactor (D : ℝ) r .dd := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hOo_psd : (Oo * Oo).PosSemidef := by
    simpa [hOoH.eq] using Matrix.posSemidef_conjTranspose_mul_self Oo
  have hOd_psd : (Od * Od).PosSemidef := by
    simpa [hOdH.eq] using Matrix.posSemidef_conjTranspose_mul_self Od
  have hOo_ρ := (trace_mul_density_bounds hOo_psd hρ).2
  have hOo_diag := (trace_mul_density_bounds hOo_psd (diagPart_density hρ)).2
  have hOd_ρ := (trace_mul_density_bounds hOd_psd hρ).2
  have hf2_pos : 0 ≤ f2 r := by linarith [(f2_bounds hr).1]
  have hf3_pos : 0 ≤ f3 (D : ℝ) r := f3_nonneg hDpos.le hr
  have hf5_pos : 0 ≤ f5 (D : ℝ) r := (f5_pos hDpos r).le
  constructor
  · unfold correctedOffDiagVar sectorFormFactor
    simp only [hOo]
    have h2 := mul_le_mul_of_nonneg_left hOo_ρ hf2_pos
    have h3 := mul_le_mul_of_nonneg_left hOo_diag hf3_pos
    linarith
  · unfold diagVar sectorFormFactor
    simp only [hOd]
    have h5 := mul_le_mul_of_nonneg_left hOd_ρ hf5_pos
    linarith

/-- **Eq. (19) & Appendix E Eq. (E5) Nonlinear `k`-Copy Product Variance Bound**:
For any `k`-copy product observable `O = ⊗_{j=1}^k O_j` where each Hermitian factor `O_j` lies
in the off-diagonal (`s j = true`) or traceless-diagonal (`s j = false`) sector and satisfies the
single-leg diagrammatic second-moment bound, the `k`-copy shadow estimator satisfies
`Var(ô_k) ≤ E[ô_k²] ≤ Tr(O²) · ∏_{j=1}^k F_{α_j}(t)` (Eq. (19) / Eq. (E5)), and in the long-time
limit (`r = 0`) scales as `3^k Tr(O²)`. -/
theorem eq19_nonlinear_kCopy_product_variance_bound {ι : Type} [Fintype ι] {k D : ℕ} (hD : 0 < D)
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D)
    (hMinvH : ∀ A : Operator D, A.IsHermitian → (Minv A).IsHermitian)
    {ρ : Operator D} (hρ : IsDensityOperator ρ)
    {r : ℝ} (hr : |r| < 1)
    (O : Fin k → Operator D) (hOH : ∀ j : Fin k, (O j).IsHermitian)
    (isOff : Fin k → Bool)
    (hsector : ∀ j : Fin k,
      if isOff j then offDiagPart (O j) = O j else tracelessDiagPart (O j) = O j)
    (hleg : ∀ j : Fin k,
      (shadowShotLaw μ U hU hρ).expect (fun p => hamShadowScore U Minv (O j) p ^ 2) ≤
        if isOff j then correctedOffDiagVar D r (O j) ρ else diagVar D r (O j) ρ) :
    let law := shadowShotLaw μ U hU hρ
    let sec : Fin k → SectorPair := fun j => if isOff j then .oo else .dd
    (∑ ω : Fin k → ι × Fin D, law.probOf ω * kCopyEstimate U Minv (kTensor O) ω ^ 2) ≤
      (∏ j : Fin k, (O j * O j).trace.re) * ∏ j : Fin k, sectorFormFactor (D : ℝ) r (sec j) := by
  dsimp only
  rw [kCopy_product_secondMoment_factorizes μ U hU Minv hMinvH hρ O hOH, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · exact Finset.sum_nonneg fun p _ => mul_nonneg ((shadowShotLaw μ U hU hρ).nonneg p) (sq_nonneg _)
  · have hstep := hleg j
    have hs := hsector j
    cases hbo : isOff j
    · simp only [hbo, Bool.false_eq_true, ↓reduceIte] at hstep hs ⊢
      have hdummy : offDiagPart (0 : Operator D) = 0 := by simp [offDiagPart, diagPart]
      have hbd := (single_leg_sector_upper_bounds hD hr
        (Matrix.isHermitian_zero : (0 : Operator D).IsHermitian) hdummy (hOH j) hs hρ).2
      exact le_trans hstep hbd
    · simp only [hbo, ↓reduceIte] at hstep hs ⊢
      have hdummy : tracelessDiagPart (0 : Operator D) = 0 := by
        simp [tracelessDiagPart, diagPart, scalarPart]
      have hbd := (single_leg_sector_upper_bounds hD hr (hOH j) hs
        (Matrix.isHermitian_zero : (0 : Operator D).IsHermitian) hdummy hρ).1
      exact le_trans hstep hbd

/-- **General Eq. (19) & Appendix E Eq. (E5) Summand Bound & Batch Copy Complexity**:
Whenever the `k`-copy second moment admits the Eq. (E3) sector expansion bounded legwise by
`sectorBound α ≥ 0` (via `Tr(A ρ) ≤ Tr(A)` on each positive contraction),
`M_batch ≥ (∑_α sectorBound α · ∏_j F_{α_j}(t)) / (ε δ²)` independent `k`-copy batches
(i.e. `k · M_batch` total state copies) suffice to estimate `Tr(O ρ⊗k)` within additive error `δ`
and failure probability at most `ε`. -/
theorem eq19_general_kCopy_batch_complexity {ι : Type} [Fintype ι] [DecidableEq ι]
    {k D : ℕ} (hD : 0 < D) (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (hinv : Minv (shadowChannel μ U ρ) = ρ)
    (O : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ)
    {r δ ε : ℝ} (hr : |r| < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (sectorBound : (Fin k → SectorPair) → ℝ)
    (hE5 : (∑ ω : Fin k → ι × Fin D,
        (shadowShotLaw μ U hU hρ).probOf ω * kCopyEstimate U Minv O ω ^ 2) ≤
      ∑ α : Fin k → SectorPair,
        sectorBound α * ∏ j : Fin k, sectorFormFactor (D : ℝ) r (α j))
    {Mbatch : ℕ} (hM : 0 < Mbatch)
    (hbudget : (∑ α : Fin k → SectorPair,
        sectorBound α * ∏ j : Fin k, sectorFormFactor (D : ℝ) r (α j)) / (ε * δ ^ 2) ≤
      (Mbatch : ℝ)) :
    let batchLaw : FinDist (Fin k → ι × Fin D) :=
      { prob := (shadowShotLaw μ U hU hρ).probOf
        nonneg := fun ω => Finset.prod_nonneg fun j _ => (shadowShotLaw μ U hU hρ).nonneg (ω j)
        sum_one := (shadowShotLaw μ U hU hρ).sum_probOf k }
    FinDist.probEvent (L := Mbatch) batchLaw
      (fun batches => δ ≤ |FinDist.avg (kCopyEstimate U Minv O) batches -
        (O * kTensor (fun _ : Fin k => ρ)).trace.re|) ≤ ε := by
  have _ := hD
  have _ := hr
  dsimp only
  let batchLaw : FinDist (Fin k → ι × Fin D) :=
    { prob := (shadowShotLaw μ U hU hρ).probOf
      nonneg := fun ω => Finset.prod_nonneg fun j _ => (shadowShotLaw μ U hU hρ).nonneg (ω j)
      sum_one := (shadowShotLaw μ U hU hρ).sum_probOf k }
  have hmean : batchLaw.expect (kCopyEstimate U Minv O) =
      (O * kTensor (fun _ : Fin k => ρ)).trace.re :=
    kCopyEstimate_unbiased μ U hU Minv hρ hinv O
  have hvar : batchLaw.variance (kCopyEstimate U Minv O) ≤
      ∑ α : Fin k → SectorPair,
        sectorBound α * ∏ j : Fin k, sectorFormFactor (D : ℝ) r (α j) :=
    le_trans (variance_le_secondMoment batchLaw (kCopyEstimate U Minv O)) hE5
  rw [← hmean]
  exact (chebyshev_sample_complexity batchLaw (kCopyEstimate U Minv O) hM hvar hδ hε hbudget).1

end QatlibClassicalShadows.Papers.HuHamShad21.SampleComplexityAndNonlinear
