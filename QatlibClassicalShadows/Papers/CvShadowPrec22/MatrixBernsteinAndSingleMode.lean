/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteMatrixTail
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matrix Bernstein inequality, single-mode CV shadows, and homodyne sample complexity

This module formalizes Sections II and III.A of Gandhari, Albert, Gerrits, Taylor, and Gullans,
*Precision Bounds on Continuous-Variable State Tomography using Classical Shadows*
(`arXiv:2211.05149v2`).

* Proves the general Tropp (2015) Matrix Bernstein tail bound for independent finite-law Hermitian
  random matrices with separate variance parameter `ν²` and pointwise range bound `R` (lifting the
  small-deviation `ε ≤ 1`, `R = B` restriction of `FiniteMatrixTail`).
* Proves the centered-vs.-uncentered second-moment inequality `𝔼[(S - ρ)²] ≤ 𝔼[S²]`, trace-norm
  and operator-norm equivalence `‖X‖_∞ ≤ ‖X‖_1 ≤ N ‖X‖_∞`, and Lemma II.1 (Eqs. (6)–(7)) in both
  trace norm and operator norm.
* Formalizes finite-Fock quadrature operators, truncated CCR, pattern-function snapshots (Eq. (11)),
  Theorem III.1 (Eqs. (13)–(16)), and the exact `O(N^(13/3) log N)` asymptotic scaling under the
  imported Artiles–Gill–Guţă pattern-function norm hypothesis.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode

open Matrix Filter Topology
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

noncomputable section

/-! ### Part 1: Scalar and matrix Bernstein MGF bounds -/

/-- Factorial lower bound `2 * 3^m ≤ (m + 2)!` for all `m : ℕ`. -/
theorem bernstein_fact_bound (m : ℕ) :
    (2 : ℝ) * (3 : ℝ) ^ m ≤ ((m + 2).factorial : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hmul : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 3 by omega)
    have hpos : (0 : ℝ) ≤ (2 : ℝ) * (3 : ℝ) ^ m := by positivity
    calc
      (2 : ℝ) * (3 : ℝ) ^ (m + 1) = (3 : ℝ) * ((2 : ℝ) * (3 : ℝ) ^ m) := by ring
      _ ≤ ((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) := by
        exact mul_le_mul hmul ih hpos (by positivity)
      _ = ((m + 3).factorial : ℝ) := by
        have hnat : (m + 3) * (m + 2).factorial = (m + 3).factorial :=
          (Nat.factorial_succ (m + 2)).symm
        exact_mod_cast hnat

/-- Scalar Bernstein MGF inequality: for `|x| ≤ R`, `0 ≤ θ`, and `θ * R < 3`,
`exp(θ x) ≤ 1 + θ x + (θ² / (2 (1 - θ R / 3))) x²`. -/
theorem exp_le_bernstein_scalar {x R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (hθR : θ * R < 3) (hx : |x| ≤ R) :
    Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * R / 3))) * x ^ 2 := by
  have hexp : HasSum (fun n : ℕ => (θ * x) ^ n / (n.factorial : ℝ)) (Real.exp (θ * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (θ * x)
  have hshift :
      HasSum (fun m : ℕ => (θ * x) ^ (m + 2) / ((m + 2).factorial : ℝ))
        (Real.exp (θ * x) - (1 + θ * x)) := by
    have h := (hasSum_nat_add_iff' 2).mpr hexp
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have hq_nonneg : 0 ≤ θ * R / 3 := by positivity
  have hq_lt : θ * R / 3 < 1 := by linarith
  have hgeom :
      HasSum (fun m : ℕ => (θ ^ 2 * x ^ 2 / 2) * (θ * R / 3) ^ m)
        ((θ ^ 2 * x ^ 2 / 2) * (1 - θ * R / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one hq_nonneg hq_lt).mul_left (θ ^ 2 * x ^ 2 / 2)
  have hterm : ∀ m : ℕ,
      (θ * x) ^ (m + 2) / ((m + 2).factorial : ℝ) ≤
        (θ ^ 2 * x ^ 2 / 2) * (θ * R / 3) ^ m := by
    intro m
    have hfact_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) := by positivity
    have hfact_ge : (2 : ℝ) * (3 : ℝ) ^ m ≤ ((m + 2).factorial : ℝ) := bernstein_fact_bound m
    have habs_le : (θ * x) ^ (m + 2) ≤ (θ * R) ^ m * (θ ^ 2 * x ^ 2) := by
      have h1 : (θ * x) ^ (m + 2) ≤ |(θ * x) ^ (m + 2)| := le_abs_self _
      have h2 : |(θ * x) ^ (m + 2)| = (θ * |x|) ^ m * (θ ^ 2 * x ^ 2) := by
        rw [abs_pow, pow_add, pow_two, abs_mul, abs_of_nonneg hθ]
        ring_nf
        rw [sq_abs]
        ring
      have h3 : (θ * |x|) ^ m ≤ (θ * R) ^ m := by
        gcongr
      calc
        (θ * x) ^ (m + 2) ≤ (θ * |x|) ^ m * (θ ^ 2 * x ^ 2) := h2 ▸ h1
        _ ≤ (θ * R) ^ m * (θ ^ 2 * x ^ 2) := by gcongr
    have hnum_nonneg : 0 ≤ (θ * R) ^ m * (θ ^ 2 * x ^ 2) := by positivity
    calc
      (θ * x) ^ (m + 2) / ((m + 2).factorial : ℝ)
          ≤ ((θ * R) ^ m * (θ ^ 2 * x ^ 2)) / ((m + 2).factorial : ℝ) := by gcongr
      _ ≤ ((θ * R) ^ m * (θ ^ 2 * x ^ 2)) / ((2 : ℝ) * (3 : ℝ) ^ m) := by
        exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hfact_ge
      _ = (θ ^ 2 * x ^ 2 / 2) * (θ * R / 3) ^ m := by
        rw [div_pow]
        ring
  have hle : Real.exp (θ * x) - (1 + θ * x) ≤ (θ ^ 2 * x ^ 2 / 2) * (1 - θ * R / 3)⁻¹ := by
    rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
    exact Summable.tsum_le_tsum hterm hshift.summable hgeom.summable
  have hrewrite :
      (θ ^ 2 * x ^ 2 / 2) * (1 - θ * R / 3)⁻¹ =
        (θ ^ 2 / (2 * (1 - θ * R / 3))) * x ^ 2 := by
    field_simp
  linarith

/-- Matrix Bernstein MGF bound lifted to Hermitian matrices via functional calculus. -/
theorem exp_le_bernstein_matrix (d : ℕ) (hd : 0 < d) (Y : Operator d)
    (hY : Y.IsHermitian) {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (hθR : θ * R < 3) (hbound : ‖Y‖ ≤ R) :
    NormedSpace.exp (θ • Y) ≤
      1 + θ • Y + (θ ^ 2 / (2 * (1 - θ * R / 3))) • Y ^ 2 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let H : HermitianMat (Fin d) ℂ := ⟨Y, hY⟩
  let c : ℝ := θ ^ 2 / (2 * (1 - θ * R / 3))
  have hcf : (θ • H).exp ≤ 1 + θ • H + c • H ^ 2 := by
    have hcomp : (θ • H).exp = H.cfc (fun y : ℝ => Real.exp (θ * y)) := by
      rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := θ),
        ← HermitianMat.cfc_comp_apply]
    have hf : H.cfc (fun y : ℝ => Real.exp (θ * y)) ≤
        H.cfc (fun y : ℝ => 1 + θ * y + c * y ^ 2) := by
      rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
      intro i
      have hEig : |H.H.eigenvalues i| ≤ ‖Y‖ := by
        simpa only [Real.norm_eq_abs] using!
          spectrum.norm_le_norm_of_mem (hY.eigenvalues_mem_spectrum_real i)
      exact sub_nonneg.mpr (exp_le_bernstein_scalar hR hθ hθR (hEig.trans hbound))
    have hp : H.cfc (fun y : ℝ => 1 + θ * y + c * y ^ 2) = 1 + θ • H + c • H ^ 2 := by
      rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_add_apply,
        HermitianMat.cfc_const, HermitianMat.cfc_const_mul_id]
      have hpow : H.cfc (fun y : ℝ => y ^ 2) = H ^ 2 := HermitianMat.cfc_pow H (n := 2)
      rw [HermitianMat.cfc_const_mul, hpow]
      simp
    rw [hcomp, ← hp]
    exact hf
  have hH : H.mat = Y := rfl
  have hmat : (θ • H).exp.mat = NormedSpace.exp (θ • Y) := by
    simpa [HermitianMat.mat_smul, hH] using mmw_hermitian_exp_mat (θ • H)
  apply Matrix.le_iff.mpr
  have hh := HermitianMat.le_iff.mp hcf
  simpa only [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_pow, hmat, hH, c] using hh

/-- One-draw matrix MGF bound for a centered Hermitian random matrix with separate range `R`
and second-moment bound `νsq`. -/
theorem one_draw_matrix_mgf_bernstein {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian)
    {R νsq θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ) (hθR : θ * R < 3)
    (hrange : ∀ o, ‖X o‖ ≤ R)
    (hmean : ∑ o, p.prob o • X o = 0)
    (hvar : finiteMatrixSecond p X ≤ νsq • (1 : Operator d)) :
    oneDrawMatrixMgf p X θ ≤
      Real.exp (θ ^ 2 * νsq / (2 * (1 - θ * R / 3))) • (1 : Operator d) := by
  let c : ℝ := θ ^ 2 / (2 * (1 - θ * R / 3))
  have hc : 0 ≤ c := by
    dsimp [c]
    have hden : 0 < 1 - θ * R / 3 := by linarith
    positivity
  have hconst : (∑ o, p.prob o • (1 : Operator d)) = 1 := by
    rw [← Finset.sum_smul, p.sum_one, one_smul]
  have hpull : ∀ (a : ℝ) (Y : Ω → Operator d),
      (∑ o, p.prob o • (a • Y o)) = a • ∑ o, p.prob o • Y o := by
    intro a Y
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [smul_comm]
  have hweight : ∀ o, NormedSpace.exp (θ • X o) ≤ 1 + θ • X o + c • X o ^ 2 := fun o =>
    exp_le_bernstein_matrix d hd (X o) (hX o) hR hθ hθR (hrange o)
  have hmul_eq : c * νsq = θ ^ 2 * νsq / (2 * (1 - θ * R / 3)) := by
    dsimp [c]; ring
  calc
    oneDrawMatrixMgf p X θ ≤ ∑ o, p.prob o • (1 + θ • X o + c • X o ^ 2) :=
      Finset.sum_le_sum fun o _ => smul_le_smul_of_nonneg_left (hweight o) (p.nonneg o)
    _ = 1 + c • finiteMatrixSecond p X := by
      simp only [smul_add, Finset.sum_add_distrib, hpull, hconst, hmean, smul_zero,
        add_zero, finiteMatrixSecond]
    _ ≤ (1 + c * νsq) • (1 : Operator d) := by
      have hv := smul_le_smul_of_nonneg_left hvar hc
      rw [smul_smul] at hv
      rw [add_smul, one_smul]
      exact add_le_add (le_refl (1 : Operator d)) hv
    _ ≤ Real.exp (c * νsq) • (1 : Operator d) := by
      apply smul_le_smul_of_nonneg_right _ (show (0 : Operator d) ≤ 1 from zero_le_one)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (θ ^ 2 * νsq / (2 * (1 - θ * R / 3))) • (1 : Operator d) := by
      rw [hmul_eq]

/-! ### Part 2: Matrix second moment, Loewner order, and trace-norm equivalence -/

/-- Any Hermitian matrix is dominated in Loewner order by `‖A‖ • 1`. -/
theorem hermitian_le_opNorm_smul_one {d : ℕ} (A : Operator d) (hA : A.IsHermitian) :
    A ≤ ‖A‖ • (1 : Operator d) := by
  by_cases hd : 0 < d
  · let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let H : HermitianMat (Fin d) ℂ := ⟨A, hA⟩
    have hH : H.mat = A := rfl
    have hcf : H ≤ ‖A‖ • (1 : HermitianMat (Fin d) ℂ) := by
      have hf : H.cfc id ≤ H.cfc (fun _ : ℝ => ‖A‖) := by
        rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
        intro i
        have hEig : |H.H.eigenvalues i| ≤ ‖A‖ := by
          simpa only [Real.norm_eq_abs] using!
            spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i)
        exact sub_nonneg.mpr ((le_abs_self _).trans hEig)
      have hid : H.cfc id = H := HermitianMat.cfc_id' H
      have hconst : H.cfc (fun _ : ℝ => ‖A‖) = ‖A‖ • (1 : HermitianMat (Fin d) ℂ) := by
        simp [HermitianMat.cfc_const]
      rwa [hid, hconst] at hf
    apply Matrix.le_iff.mpr
    have hh := HermitianMat.le_iff.mp hcf
    simpa only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, hH] using hh
  · have hd0 : d = 0 := by omega
    subst hd0
    have hzero : ‖A‖ • (1 : Operator 0) - A = 0 := Subsingleton.elim _ _
    rw [Matrix.le_iff, hzero]
    exact Matrix.PosSemidef.zero

/-- A centered matrix second moment equals the uncentered second moment minus the squared mean. -/
theorem centered_second_moment_eq {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator d) :
    let μ := ∑ o, p.prob o • S o
    finiteMatrixSecond p (fun o => S o - μ) = finiteMatrixSecond p S - μ ^ 2 := by
  intro μ
  have hconst : (∑ o, p.prob o • (μ ^ 2)) = μ ^ 2 := by
    rw [← Finset.sum_smul, p.sum_one, one_smul]
  have hleft : (∑ o, p.prob o • (S o * μ)) = μ * μ := by
    have h : (∑ o, p.prob o • (S o * μ)) = (∑ o, p.prob o • S o) * μ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun o _ => (Matrix.smul_mul (p.prob o) (S o) μ).symm
    exact h
  have hright : (∑ o, p.prob o • (μ * S o)) = μ * μ := by
    have h : (∑ o, p.prob o • (μ * S o)) = μ * (∑ o, p.prob o • S o) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => (Matrix.mul_smul μ (p.prob o) (S o)).symm
    exact h
  have hexpand : ∀ o, (S o - μ) ^ 2 = S o ^ 2 - S o * μ - μ * S o + μ ^ 2 := by
    intro o
    simp only [pow_two, Matrix.sub_mul, Matrix.mul_sub]
    abel
  simp only [finiteMatrixSecond, hexpand, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hleft, hright, hconst, ← pow_two]
  abel

/-- Replacing centered variance `𝔼[(S - ρ)²]` by uncentered `𝔼[S²]` is a Loewner upper bound
(justifying Gandhari et al., p. 4 Eq. (7a) remark). -/
theorem centered_second_moment_le_uncentered {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator d) (hS : ∀ o, (S o).IsHermitian) :
    let μ := ∑ o, p.prob o • S o
    finiteMatrixSecond p (fun o => S o - μ) ≤ finiteMatrixSecond p S := by
  intro μ
  rw [centered_second_moment_eq p S]
  have hμ : μ.IsHermitian :=
    isSelfAdjoint_sum _ fun o _ => (hS o).smul (by simp [IsSelfAdjoint])
  have hsq : (μ ^ 2).PosSemidef := by
    rw [pow_two]
    simpa [hμ.eq] using Matrix.posSemidef_conjTranspose_mul_self μ
  rw [Matrix.le_iff]
  simpa [sub_sub_cancel_left] using hsq

/-- Centered matrix second moment is bounded by `‖𝔼[S²]‖_∞ • 1`. -/
theorem centered_second_moment_le_uncentered_norm {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator d) (hS : ∀ o, (S o).IsHermitian) :
    let μ := ∑ o, p.prob o • S o
    finiteMatrixSecond p (fun o => S o - μ) ≤ ‖finiteMatrixSecond p S‖ • (1 : Operator d) := by
  intro μ
  have h1 := centered_second_moment_le_uncentered p S hS
  have hH : (finiteMatrixSecond p S).IsHermitian := by
    apply isSelfAdjoint_sum
    intro o _
    have hsq : (S o ^ 2).IsHermitian := by
      rw [pow_two, Matrix.IsHermitian, Matrix.conjTranspose_mul, (hS o).eq]
    exact hsq.smul (by simp [IsSelfAdjoint])
  exact h1.trans (hermitian_le_opNorm_smul_one _ hH)

/-- Pointwise operator-norm bound `‖S o‖² ≤ B` implies `‖𝔼[S²]‖_∞ ≤ B` (Eqs. (15a)–(15d)). -/
theorem uncentered_second_moment_norm_le_pointwise {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator d) {B : ℝ}
    (hB : ∀ o, ‖S o‖ ^ 2 ≤ B) :
    ‖finiteMatrixSecond p S‖ ≤ B := by
  calc
    ‖finiteMatrixSecond p S‖
        ≤ ∑ o, ‖p.prob o • S o ^ 2‖ := norm_sum_le _ _
    _ = ∑ o, p.prob o * ‖S o ^ 2‖ := by
      apply Finset.sum_congr rfl
      intro o _
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg o)]
    _ ≤ ∑ o, p.prob o * ‖S o‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro o _
      exact mul_le_mul_of_nonneg_left (norm_pow_le' (S o) (by decide)) (p.nonneg o)
    _ ≤ ∑ o, p.prob o * B := by
      apply Finset.sum_le_sum
      intro o _
      exact mul_le_mul_of_nonneg_left (hB o) (p.nonneg o)
    _ = B := by
      rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- The real trace exponential of a scaled Hermitian matrix is the sum of exponentials of its
scaled eigenvalues. -/
private theorem traceExp_eq_sum_eigenvalues {d : ℕ} (A : Operator d) (hA : A.IsHermitian)
    (θ : ℝ) :
    traceExp (θ • A) = ∑ j, Real.exp (θ * hA.eigenvalues j) := by
  let H : HermitianMat (Fin d) ℂ := ⟨A, hA⟩
  have hh : H.cfc (fun x => Real.exp (θ * x)) = (θ • H).exp := by
    rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := θ),
      ← HermitianMat.cfc_comp_apply]
  have hm := H.trace_cfc_eq (fun x => Real.exp (θ * x))
  rw [hh, HermitianMat.trace_eq_re_trace, mmw_hermitian_exp_mat, HermitianMat.mat_smul] at hm
  exact hm

/-- Operator norm of a Hermitian matrix equals the maximum absolute eigenvalue. -/
theorem hermitian_opNorm_eq_pi_norm_eigenvalues {d : ℕ} (A : Operator d) (hA : A.IsHermitian) :
    ‖A‖ = ‖fun i => (hA.eigenvalues i : ℂ)‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rfl

/-- Two-sided spectral threshold for the trace exponential. -/
private theorem exp_threshold_of_opNorm_le {d : ℕ} (A : Operator d) (hA : A.IsHermitian)
    (θ b : ℝ) (hθ : 0 ≤ θ) (hb : 0 < b) (h : b ≤ ‖A‖) :
    Real.exp (θ * b) ≤ traceExp (θ • A) + traceExp ((-θ) • A) := by
  have hn := hermitian_opNorm_eq_pi_norm_eigenvalues A hA
  have hlarge : ∃ i, b ≤ |hA.eigenvalues i| := by
    by_contra! hs
    apply not_lt_of_ge h
    rw [hn]
    exact (pi_norm_lt_iff hb).mpr fun i => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hs i
  obtain ⟨i, hi⟩ := hlarge
  rw [traceExp_eq_sum_eigenvalues A hA θ, traceExp_eq_sum_eigenvalues A hA (-θ)]
  rcases le_abs.mp hi with hright | hleft
  · have term : Real.exp (θ * b) ≤ Real.exp (θ * hA.eigenvalues i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hright hθ)
    have hp : Real.exp (θ * hA.eigenvalues i) ≤ ∑ j, Real.exp (θ * hA.eigenvalues j) :=
      Finset.single_le_sum (f := fun j : Fin d => Real.exp (θ * hA.eigenvalues j))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hnon : 0 ≤ ∑ j, Real.exp (-θ * hA.eigenvalues j) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    exact (term.trans hp).trans (le_add_of_nonneg_right hnon)
  · have term : Real.exp (θ * b) ≤ Real.exp ((-θ) * hA.eigenvalues i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hleft hθ]
    have hp : Real.exp (-θ * hA.eigenvalues i) ≤ ∑ j, Real.exp (-θ * hA.eigenvalues j) :=
      Finset.single_le_sum (f := fun j : Fin d => Real.exp (-θ * hA.eigenvalues j))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hnon : 0 ≤ ∑ j, Real.exp (θ * hA.eigenvalues j) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    exact (term.trans hp).trans (le_add_of_nonneg_left hnon)

/-- Two-sided trace-exponential Markov inequality for finite independent Hermitian sums. -/
theorem two_sided_trace_markov {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian) (T : ℕ)
    (θ b : ℝ) (hθ : 0 ≤ θ) (hb : 0 < b) :
    p.probEvent (fun z : Fin T → Ω => b ≤ ‖∑ t, X (z t)‖) * Real.exp (θ * b) ≤
      (∑ z : Fin T → Ω, p.probOf z * traceExp (θ • ∑ t, X (z t))) +
      (∑ z : Fin T → Ω, p.probOf z * traceExp ((-θ) • ∑ t, X (z t))) := by
  rw [FinDist.probEvent, Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  let S : Operator d := ∑ t : Fin T, X (z t)
  have hn : 0 ≤ p.probOf z := Finset.prod_nonneg fun t _ => p.nonneg (z t)
  have hs : S.IsHermitian := isSelfAdjoint_sum _ fun t _ => hX (z t)
  have hpos (s : ℝ) : 0 ≤ traceExp (s • S) :=
    (mmw_exp_positive_trace d _ hd (hs.smul (by simp [IsSelfAdjoint]))).2.1.le
  by_cases h : b ≤ ‖S‖
  · change (if b ≤ ‖S‖ then p.probOf z else 0) * Real.exp (θ * b) ≤ _
    rw [ite_eq_left h, ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_threshold_of_opNorm_le S hs θ b hθ hb h) hn
  · change (if b ≤ ‖S‖ then p.probOf z else 0) * Real.exp (θ * b) ≤ _
    rw [ite_eq_right h, zero_mul]
    exact add_nonneg (mul_nonneg hn (hpos θ)) (mul_nonneg hn (hpos (-θ)))

/-- General Tropp (2015) Matrix Bernstein inequality for independent finite-law Hermitian sums:
for arbitrary `ε > 0`, `νsq > 0`, and `R > 0`,
`Pr(‖∑_{t=1}^T X_t‖_∞ ≥ T ε) ≤ 2 d exp(-T ε² / (2 (ν² + R ε / 3)))`. -/
theorem matrix_bernstein_tail {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian)
    {R νsq : ℝ} (hR : 0 < R) (hν : 0 < νsq)
    (hrange : ∀ o, ‖X o‖ ≤ R)
    (hmean : ∑ o, p.prob o • X o = 0)
    (hvar : finiteMatrixSecond p X ≤ νsq • (1 : Operator d))
    (T : ℕ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    p.probEvent (fun z : Fin T → Ω => (T : ℝ) * ε ≤ ‖∑ t, X (z t)‖) ≤
      2 * (d : ℝ) * Real.exp (-(T : ℝ) * ε ^ 2 / (2 * (νsq + R * ε / 3))) := by
  let denom : ℝ := νsq + R * ε / 3
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let θ : ℝ := ε / denom
  have hθ_pos : 0 < θ := div_pos hε hdenom
  have hθ : 0 ≤ θ := hθ_pos.le
  have hθR : θ * R < 3 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    dsimp [denom]
    linarith
  let exponent : ℝ := θ ^ 2 * νsq / (2 * (1 - θ * R / 3))
  let C : ℝ := Real.exp exponent
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hm_pos := one_draw_matrix_mgf_bernstein hd p X hX hR hθ hθR hrange hmean hvar
  have hXneg : ∀ o, (-X o).IsHermitian := fun o => (hX o).neg
  have hrange_neg : ∀ o, ‖-X o‖ ≤ R := fun o => by rw [norm_neg]; exact hrange o
  have hmean_neg : ∑ o, p.prob o • (-X o) = 0 := by
    simp only [smul_neg, Finset.sum_neg_distrib, hmean, neg_zero]
  have hvar_neg : finiteMatrixSecond p (fun o => -X o) ≤ νsq • (1 : Operator d) := by
    simpa [finiteMatrixSecond, neg_sq] using hvar
  have hm_neg_raw :=
    one_draw_matrix_mgf_bernstein hd p (fun o => -X o) hXneg hR hθ hθR hrange_neg hmean_neg hvar_neg
  have hm_neg : oneDrawMatrixMgf p X (-θ) ≤ C • (1 : Operator d) := by
    have heq : oneDrawMatrixMgf p (fun o => -X o) θ = oneDrawMatrixMgf p X (-θ) := by
      simp only [oneDrawMatrixMgf, smul_neg, neg_smul]
    rwa [heq] at hm_neg_raw
  have htr_pos := finite_independent_trace_exp_le hd p X hX θ C hC hm_pos T
  have htr_neg := finite_independent_trace_exp_le hd p X hX (-θ) C hC hm_neg T
  let b : ℝ := (T : ℝ) * ε
  have hb : 0 < b := by dsimp [b]; positivity
  have hmark := two_sided_trace_markov hd p X hX T θ b hθ hb
  have hall := hmark.trans (add_le_add htr_pos htr_neg)
  have hsub : 1 - θ * R / 3 = νsq / denom := by
    dsimp [θ, denom]
    field_simp
    ring
  have hexp_simpl : (T : ℝ) * exponent - θ * b =
      -(T : ℝ) * ε ^ 2 / (2 * (νsq + R * ε / 3)) := by
    dsimp only [exponent, b]
    rw [hsub]
    dsimp only [θ, denom]
    field_simp
    ring
  calc
    p.probEvent (fun z : Fin T → Ω => (T : ℝ) * ε ≤ ‖∑ t, X (z t)‖)
        ≤ ((d : ℝ) * C ^ T + (d : ℝ) * C ^ T) / Real.exp (θ * b) :=
      (le_div_iff₀ (Real.exp_pos (θ * b))).2 hall
    _ = 2 * (d : ℝ) * Real.exp (-(T : ℝ) * ε ^ 2 / (2 * (νsq + R * ε / 3))) := by
      rw [show (d : ℝ) * C ^ T + (d : ℝ) * C ^ T = 2 * (d : ℝ) * C ^ T by ring, mul_div_assoc]
      congr 1
      dsimp only [C]
      rw [← Real.exp_nat_mul, ← Real.exp_sub, hexp_simpl]

/-! ### Part 3: Shadow estimator, regularization, and trace-norm equivalence -/

/-- Classical shadow of size `T` formed by averaging `T` independent snapshots (Eq. (3)). -/
def shadowAverage {d : ℕ} {Ω : Type*} (S : Ω → Operator d) {T : ℕ} (z : Fin T → Ω) :
    Operator d :=
  ((T : ℝ)⁻¹ : ℝ) • ∑ t, S (z t)

/-- Unbiasedness of the size-`T` shadow estimator (Eq. (4)): `𝔼_𝒯[σ_T] = 𝔼_μ[σ(μ)]`. -/
theorem shadowAverage_expectation {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator d) {T : ℕ} (hT : 0 < T) :
    ∑ z : Fin T → Ω, p.probOf z • shadowAverage S z = ∑ o, p.prob o • S o := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hcoord : ∀ t : Fin T,
      ∑ z : Fin T → Ω, p.probOf z • S (z t) = ∑ o, p.prob o • S o := by
    intro t
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    have hre : ∀ c : Ω → ℝ,
        ∑ z : Fin T → Ω, p.probOf z * c (z t) = ∑ o, p.prob o * c o := by
      intro c
      have hprod := p.expect_prod (L := T) (fun s x => if s = t then c x else 1)
      have hlhs :
          (∑ z : Fin T → Ω, p.probOf z * ∏ s : Fin T, (if s = t then c (z s) else 1)) =
            ∑ z : Fin T → Ω, p.probOf z * c (z t) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.prod_ite_eq' Finset.univ t (fun s => c (z s))]
        simp
      have hrhs :
          (∏ s : Fin T, ∑ x, p.prob x * (if s = t then c x else 1)) = ∑ o, p.prob o * c o := by
        have hstep : ∀ s : Fin T,
            (∑ x, p.prob x * (if s = t then c x else 1)) =
              if s = t then ∑ x, p.prob x * c x else 1 := by
          intro s
          by_cases hst : s = t
          · simp [hst]
          · simp [hst, p.sum_one]
        simp_rw [hstep]
        rw [Finset.prod_ite_eq' Finset.univ t]
        simp
      exact hlhs.symm.trans (hprod.trans hrhs)
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact hre (fun o => (S o i j).re)
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact hre (fun o => (S o i j).im)
  calc
    ∑ z : Fin T → Ω, p.probOf z • shadowAverage S z
        = ((T : ℝ)⁻¹ : ℝ) • ∑ z : Fin T → Ω, p.probOf z • ∑ t, S (z t) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [shadowAverage, smul_comm (p.probOf z)]
    _ = ((T : ℝ)⁻¹ : ℝ) • ∑ t : Fin T, ∑ z : Fin T → Ω, p.probOf z • S (z t) := by
      congr 1
      simp_rw [Finset.smul_sum]
      exact Finset.sum_comm
    _ = ((T : ℝ)⁻¹ : ℝ) • ∑ _t : Fin T, ∑ o, p.prob o • S o := by
      congr 1
      exact Finset.sum_congr rfl fun t _ => hcoord t
    _ = ∑ o, p.prob o • S o := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hTne, one_smul]

/-- Regularized (Fock-projected) shadow `P_N σ_T P_N` commutes with averaging (Eq. (5)). -/
theorem regularizedShadow_eq_average {d : ℕ} {Ω : Type*}
    (P : Operator d) (S : Ω → Operator d) {T : ℕ} (z : Fin T → Ω) :
    P * shadowAverage S z * P = shadowAverage (fun o => P * S o * P) z := by
  simp only [shadowAverage, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]

/-- Projecting a positive semidefinite state by a Hermitian projector `P` yields a PSD matrix. -/
theorem regularizedState_psd {d : ℕ} (P ρ : Operator d) (hP : P.IsHermitian)
    (hρ : ρ.PosSemidef) :
    (P * ρ * P).PosSemidef := by
  simpa [hP.eq] using hρ.mul_mul_conjTranspose_same P

/-- Operator norm of a projected state is at most `1` whenever `‖P‖ ≤ 1` and `‖ρ‖ ≤ 1`. -/
theorem regularizedState_opNorm_le_one {d : ℕ} (P ρ : Operator d)
    (hP : ‖P‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1) :
    ‖P * ρ * P‖ ≤ 1 := by
  calc
    ‖P * ρ * P‖ ≤ ‖P * ρ‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖ρ‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg P)
    _ ≤ (1 * 1) * 1 := by gcongr
    _ = 1 := by norm_num

/-- Trace norm (Schatten 1-norm) of a Hermitian matrix as the sum of absolute eigenvalues. -/
def hermitianTraceNorm {d : ℕ} (A : Operator d) (hA : A.IsHermitian) : ℝ :=
  ∑ i : Fin d, |hA.eigenvalues i|

theorem hermitianTraceNorm_nonneg {d : ℕ} (A : Operator d) (hA : A.IsHermitian) :
    0 ≤ hermitianTraceNorm A hA :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Operator norm is bounded above by trace norm: `‖A‖_∞ ≤ ‖A‖_1`. -/
theorem opNorm_le_hermitianTraceNorm {d : ℕ} (A : Operator d) (hA : A.IsHermitian) :
    ‖A‖ ≤ hermitianTraceNorm A hA := by
  rw [hermitian_opNorm_eq_pi_norm_eigenvalues A hA]
  refine (pi_norm_le_iff_of_nonneg (hermitianTraceNorm_nonneg A hA)).mpr fun i => ?_
  unfold hermitianTraceNorm
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    (Finset.single_le_sum (f := fun j : Fin d => |hA.eigenvalues j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- Trace norm is bounded above by dimension times operator norm: `‖A‖_1 ≤ d ‖A‖_∞`. -/
theorem hermitianTraceNorm_le_dim_mul_opNorm {d : ℕ} (A : Operator d) (hA : A.IsHermitian) :
    hermitianTraceNorm A hA ≤ (d : ℝ) * ‖A‖ := by
  have hle : ∀ i : Fin d, |hA.eigenvalues i| ≤ ‖A‖ := by
    intro i
    rw [hermitian_opNorm_eq_pi_norm_eigenvalues A hA]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm (fun j : Fin d => (hA.eigenvalues j : ℂ)) i)
  calc
    hermitianTraceNorm A hA = ∑ i : Fin d, |hA.eigenvalues i| := rfl
    _ ≤ ∑ _i : Fin d, ‖A‖ := Finset.sum_le_sum fun i _ => hle i
    _ = (d : ℝ) * ‖A‖ := by simp

/-- Complement probability identity for finite independent sample records. -/
theorem probEvent_compl {Ω : Type} [Fintype Ω] (p : FinDist Ω) {T : ℕ}
    (E : (Fin T → Ω) → Prop) [DecidablePred E] :
    p.probEvent (fun z => ¬ E z) = 1 - p.probEvent E := by
  have hsum : p.probEvent E + p.probEvent (fun z => ¬ E z) = 1 := by
    unfold FinDist.probEvent
    rw [Finset.sum_filter_add_sum_filter_not, p.sum_probOf]
  linarith

/-- Monotonicity of `probEvent` under event implication. -/
theorem probEvent_mono {Ω : Type} [Fintype Ω] (p : FinDist Ω) {T : ℕ}
    {E₁ E₂ : (Fin T → Ω) → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ z, E₁ z → E₂ z) :
    p.probEvent E₁ ≤ p.probEvent E₂ := by
  unfold FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact h z hz
  · intro z _ _
    exact Finset.prod_nonneg fun t _ => p.nonneg (z t)

/-- Matrix Bernstein tail directly for the size-`T` sample average `σ_T - ρ`. -/
theorem matrix_bernstein_tail_sample_average {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator d) (ρ : Operator d)
    (hS : ∀ o, (S o).IsHermitian)
    (hunbiased : ∑ o, p.prob o • S o = ρ)
    {R νsq : ℝ} (hR : 0 < R) (hν : 0 < νsq)
    (hrange : ∀ o, ‖S o - ρ‖ ≤ R)
    (hvar : finiteMatrixSecond p (fun o => S o - ρ) ≤ νsq • (1 : Operator d))
    (T : ℕ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    p.probEvent (fun z : Fin T → Ω => ε ≤ ‖shadowAverage S z - ρ‖) ≤
      2 * (d : ℝ) * Real.exp (-(T : ℝ) * ε ^ 2 / (2 * (νsq + R * ε / 3))) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hρ : ρ.IsHermitian := by
    rw [← hunbiased]
    exact isSelfAdjoint_sum _ fun o _ => (hS o).smul (by simp [IsSelfAdjoint])
  let X : Ω → Operator d := fun o => S o - ρ
  have hX : ∀ o, (X o).IsHermitian := fun o => (hS o).sub hρ
  have hmean : ∑ o, p.prob o • X o = 0 := by
    simp only [X, smul_sub, Finset.sum_sub_distrib, hunbiased, ← Finset.sum_smul,
      p.sum_one, one_smul, sub_self]
  have hsub : ∀ z : Fin T → Ω,
      shadowAverage S z - ρ = ((T : ℝ)⁻¹ : ℝ) • ∑ t, X (z t) := by
    intro z
    simp only [shadowAverage, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hTpos.ne', one_smul]
  have hevent :
      (fun z : Fin T → Ω => ε ≤ ‖shadowAverage S z - ρ‖) =
        (fun z : Fin T → Ω => (T : ℝ) * ε ≤ ‖∑ t, X (z t)‖) := by
    funext z
    rw [hsub z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
    exact propext (by
      rw [inv_mul_eq_div, le_div_iff₀ hTpos, mul_comm ε (T : ℝ)])
  have hprob :
      p.probEvent (fun z : Fin T → Ω => ε ≤ ‖shadowAverage S z - ρ‖) =
        p.probEvent (fun z : Fin T → Ω => (T : ℝ) * ε ≤ ‖∑ t, X (z t)‖) := by
    unfold FinDist.probEvent
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_iff_iff.mp (congrFun hevent z)
  rw [hprob]
  exact matrix_bernstein_tail hd p X hX hR hν hrange hmean hvar T hT hε

/-! ### Part 4: Lemma II.1 — General single-mode shadow sample complexity -/

/-- Exact Matrix Bernstein inversion: `2 d exp(-T ε² / (2 B)) ≤ δ` whenever
`T ≥ (2 B / ε²) (log(2 d) + log(1/δ))`. -/
theorem bernstein_exp_le_delta {d : ℕ} (hd : 0 < d) {T : ℕ} {B ε δ : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ)
    (hT : 2 * B / ε ^ 2 * (Real.log (2 * (d : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    2 * (d : ℝ) * Real.exp (-(T : ℝ) * ε ^ 2 / (2 * B)) ≤ δ := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hlog_eq : Real.log (2 * (d : ℝ)) + Real.log (1 / δ) = Real.log (2 * (d : ℝ) / δ) := by
    rw [← Real.log_mul hd_pos.ne' (one_div_pos.mpr hδ).ne']
    ring_nf
  have hstep : Real.log (2 * (d : ℝ) / δ) ≤ (T : ℝ) * ε ^ 2 / (2 * B) := by
    rw [← hlog_eq, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hT (sq_nonneg ε)
    have hsimp : 2 * B / ε ^ 2 * (Real.log (2 * (d : ℝ)) + Real.log (1 / δ)) * ε ^ 2 =
        (Real.log (2 * (d : ℝ)) + Real.log (1 / δ)) * (2 * B) := by
      field_simp
    linarith
  have hexp : Real.exp (-(T : ℝ) * ε ^ 2 / (2 * B)) ≤ δ / (2 * (d : ℝ)) := by
    have hneg : -(T : ℝ) * ε ^ 2 / (2 * B) ≤ Real.log (δ / (2 * (d : ℝ))) := by
      rw [Real.log_div hδ.ne' hd_pos.ne', Real.log_div hd_pos.ne' hδ.ne'] at *
      have heq : -(T : ℝ) * ε ^ 2 / (2 * B) = -((T : ℝ) * ε ^ 2 / (2 * B)) := by ring
      rw [heq]
      linarith
    calc
      Real.exp (-(T : ℝ) * ε ^ 2 / (2 * B))
          ≤ Real.exp (Real.log (δ / (2 * (d : ℝ)))) := Real.exp_le_exp.mpr hneg
      _ = δ / (2 * (d : ℝ)) := Real.exp_log (div_pos hδ hd_pos)
  calc
    2 * (d : ℝ) * Real.exp (-(T : ℝ) * ε ^ 2 / (2 * B))
        ≤ 2 * (d : ℝ) * (δ / (2 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp hd_pos.le
    _ = δ := by field_simp

/-- Sharp operator-norm Lemma II.1 (direct Matrix Bernstein without the extra `N²` trace-norm
conversion factor): `T ≥ (2 (ν² + R ε / 3) / ε²) (log(2N) + log(1/δ))` suffices for
`Pr(‖σ_T - ρ‖_∞ ≤ ε) ≥ 1 - δ`. -/
theorem lemma_II_1_opNorm_sharp {N : ℕ} (hN : 0 < N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) (ρ : Operator N)
    (hS : ∀ o, (S o).IsHermitian) (hunbiased : ∑ o, p.prob o • S o = ρ)
    {R νsq ε δ : ℝ} (hR : 0 < R) (hν : 0 < νsq) (hε : 0 < ε) (hδ : 0 < δ)
    (hrange : ∀ o, ‖S o - ρ‖ ≤ R)
    (hvar : finiteMatrixSecond p (fun o => S o - ρ) ≤ νsq • (1 : Operator N))
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 2 * (νsq + R * ε / 3) / ε ^ 2 * (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ ε) := by
  have hfail :
      p.probEvent (fun z : Fin T → Ω => ε < ‖shadowAverage S z - ρ‖) ≤ δ := by
    calc
      p.probEvent (fun z : Fin T → Ω => ε < ‖shadowAverage S z - ρ‖)
          ≤ p.probEvent (fun z : Fin T → Ω => ε ≤ ‖shadowAverage S z - ρ‖) :=
        probEvent_mono p fun _ hz => le_of_lt hz
      _ ≤ 2 * (N : ℝ) * Real.exp (-(T : ℝ) * ε ^ 2 / (2 * (νsq + R * ε / 3))) :=
        matrix_bernstein_tail_sample_average hN p S ρ hS hunbiased hR hν hrange hvar T hT_pos hε
      _ ≤ δ := bernstein_exp_le_delta hN (by positivity) hε hδ hT
  have hcompl :
      p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ ε) =
        1 - p.probEvent (fun z : Fin T → Ω => ε < ‖shadowAverage S z - ρ‖) := by
    have h := probEvent_compl p (fun z : Fin T → Ω => ε < ‖shadowAverage S z - ρ‖)
    simpa only [not_lt] using h
  linarith

/-- Trace-norm Lemma II.1 with the exact `R ε / (3 N)` denominator from the proof on p. 4:
`T ≥ (2 N² (ν² + R ε / (3 N)) / ε²) (log(2N) + log(1/δ))` implies
`Pr(‖σ_T - ρ‖_1 ≤ ε) ≥ 1 - δ` (and hence also `Pr(‖σ_T - ρ‖_∞ ≤ ε) ≥ 1 - δ`). -/
theorem lemma_II_1_traceNorm {N : ℕ} (hN : 0 < N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) (ρ : Operator N)
    (hS : ∀ o, (S o).IsHermitian) (hunbiased : ∑ o, p.prob o • S o = ρ)
    {R νsq ε δ : ℝ} (hR : 0 < R) (hν : 0 < νsq) (hε : 0 < ε) (hδ : 0 < δ)
    (hrange : ∀ o, ‖S o - ρ‖ ≤ R)
    (hvar : finiteMatrixSecond p (fun o => S o - ρ) ≤ νsq • (1 : Operator N))
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 2 * (N : ℝ) ^ 2 * (νsq + R * ε / (3 * (N : ℝ))) / ε ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    (∀ hdiff : ∀ z : Fin T → Ω, (shadowAverage S z - ρ).IsHermitian,
      1 - δ ≤ p.probEvent (fun z : Fin T → Ω => hermitianTraceNorm (shadowAverage S z - ρ) (hdiff z) ≤ ε)) ∧
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ ε) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let ε' : ℝ := ε / (N : ℝ)
  have hε' : 0 < ε' := div_pos hε hNpos
  have hT_eq :
      2 * (νsq + R * ε' / 3) / ε' ^ 2 =
        2 * (N : ℝ) ^ 2 * (νsq + R * ε / (3 * (N : ℝ))) / ε ^ 2 := by
    dsimp [ε']
    field_simp
  have hT' :
      2 * (νsq + R * ε' / 3) / ε' ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ) := by
    rwa [hT_eq]
  have hop' := lemma_II_1_opNorm_sharp hN p S ρ hS hunbiased hR hν hε' hδ hrange hvar T hT_pos hT'
  constructor
  · intro hdiff
    refine hop'.trans (probEvent_mono p fun z hz => ?_)
    have htr := hermitianTraceNorm_le_dim_mul_opNorm (shadowAverage S z - ρ) (hdiff z)
    have hmul : (N : ℝ) * ‖shadowAverage S z - ρ‖ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hz hNpos.le
      dsimp [ε'] at this
      rwa [mul_div_cancel₀ _ hNpos.ne'] at this
    exact htr.trans hmul
  · refine hop'.trans (probEvent_mono p fun z hz => ?_)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact hz.trans (div_le_self hε.le hN1)

/-- Exact printed Lemma II.1, Eq. (6) (with `R ε / (2 N)`): since `1/3 ≤ 1/2`, the printed
sample budget guarantees both `‖σ_T - ρ‖_1 ≤ ε` and `‖σ_T - ρ‖_∞ ≤ ε` with probability `≥ 1 - δ`. -/
theorem lemma_II_1_printed {N : ℕ} (hN : 0 < N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) (ρ : Operator N)
    (hS : ∀ o, (S o).IsHermitian) (hunbiased : ∑ o, p.prob o • S o = ρ)
    {R νsq ε δ : ℝ} (hR : 0 < R) (hν : 0 < νsq) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hrange : ∀ o, ‖S o - ρ‖ ≤ R)
    (hvar : finiteMatrixSecond p (fun o => S o - ρ) ≤ νsq • (1 : Operator N))
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 2 * (N : ℝ) ^ 2 * (νsq + R * ε / (2 * (N : ℝ))) / ε ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    (∀ hdiff : ∀ z : Fin T → Ω, (shadowAverage S z - ρ).IsHermitian,
      1 - δ ≤ p.probEvent (fun z : Fin T → Ω => hermitianTraceNorm (shadowAverage S z - ρ) (hdiff z) ≤ ε)) ∧
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ ε) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) + Real.log (1 / δ) := by
    have h1 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith)
    have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    linarith
  have h3le2 : R * ε / (3 * (N : ℝ)) ≤ R * ε / (2 * (N : ℝ)) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hT3 :
      2 * (N : ℝ) ^ 2 * (νsq + R * ε / (3 * (N : ℝ))) / ε ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ) := by
    refine le_trans ?_ hT
    gcongr
  exact lemma_II_1_traceNorm hN p S ρ hS hunbiased hR hν hε hδ hrange hvar T hT_pos hT3

/-- Lemma II.1 directly driven by the uncentered second-moment parameter `ν² = ‖𝔼[S²]‖_∞`
(Eq. (7a)). -/
theorem lemma_II_1_from_uncentered_variance {N : ℕ} (hN : 0 < N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) (ρ : Operator N)
    (hS : ∀ o, (S o).IsHermitian) (hunbiased : ∑ o, p.prob o • S o = ρ)
    {R νsq ε δ : ℝ} (hR : 0 < R) (hν : 0 < νsq) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hrange : ∀ o, ‖S o - ρ‖ ≤ R)
    (huncentered : ‖finiteMatrixSecond p S‖ ≤ νsq)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 2 * (N : ℝ) ^ 2 * (νsq + R * ε / (2 * (N : ℝ))) / ε ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ ε) := by
  have hvar : finiteMatrixSecond p (fun o => S o - ρ) ≤ νsq • (1 : Operator N) := by
    have h1 := centered_second_moment_le_uncentered_norm p S hS
    rw [hunbiased] at h1
    exact h1.trans (smul_le_smul_of_nonneg_right huncentered (show (0 : Operator N) ≤ 1 from zero_le_one))
  exact (lemma_II_1_printed hN p S ρ hS hunbiased hR hν hε hδ hδ1 hrange hvar T hT_pos hT).2

/-! ### Part 5: Section III.A — Quadratures, pattern functions, and Theorem III.1 -/

/-- Truncated Fock-space lowering operator `a` on `Fin N`: `a |n+1⟩ = √(n+1) |n⟩`. -/
def fockLower (N : ℕ) : Operator N :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then ((Real.sqrt (j.val : ℝ) : ℝ) : ℂ) else 0

/-- Truncated Fock-space raising operator `a†` on `Fin N`. -/
def fockRaise (N : ℕ) : Operator N :=
  (fockLower N)ᴴ

/-- General quadrature operator `X_θ = (a e^{-iθ} + a† e^{iθ}) / √2` on the truncated
`N`-photon Fock space (Eq. (8)). -/
def quadratureOp (N : ℕ) (θ : ℝ) : Operator N :=
  ((Real.sqrt 2)⁻¹ : ℂ) •
    (Complex.exp (-(Complex.I * (θ : ℂ))) • fockLower N +
      Complex.exp (Complex.I * (θ : ℂ)) • fockRaise N)

/-- Every quadrature operator `X_θ` is Hermitian. -/
theorem quadratureOp_isHermitian (N : ℕ) (θ : ℝ) :
    (quadratureOp N θ).IsHermitian := by
  rw [Matrix.IsHermitian]
  unfold quadratureOp fockRaise
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, Complex.star_def,
    ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, neg_neg]
  have hsqrt : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [hsqrt, add_comm]

/-- At `θ = 0`, `X_0 = (a + a†) / √2` is the position quadrature. -/
theorem quadratureOp_zero (N : ℕ) :
    quadratureOp N 0 = ((Real.sqrt 2)⁻¹ : ℂ) • (fockLower N + fockRaise N) := by
  simp [quadratureOp]

/-- At `θ = π/2`, `X_{π/2} = (-i a + i a†) / √2` is the momentum quadrature. -/
theorem quadratureOp_pi_div_two (N : ℕ) :
    quadratureOp N (Real.pi / 2) =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((-Complex.I) • fockLower N + Complex.I • fockRaise N) := by
  unfold quadratureOp
  have hpos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]
    simp [Complex.ofReal_div]
  have hneg : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, hpos, Complex.inv_I]
  rw [hpos, hneg]

/-- Truncated canonical commutation relation `[a_N, a_N†] = I - N |N-1⟩⟨N-1|`, exhibiting the exact
Fock-space cutoff boundary term at `i = N - 1`. -/
theorem truncated_ccr (N : ℕ) (i j : Fin N) :
    (fockLower N * fockRaise N - fockRaise N * fockLower N) i j =
      if i = j then (if i.val + 1 = N then (1 - (N : ℂ)) else 1) else 0 := by
  have hlow_raise : (fockLower N * fockRaise N) i j =
      if i = j ∧ i.val + 1 < N then ((i.val + 1 : ℕ) : ℂ) else 0 := by
    simp only [Matrix.mul_apply, fockLower, fockRaise, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hlt : i.val + 1 < N
    · let k0 : Fin N := ⟨i.val + 1, hlt⟩
      rw [Finset.sum_eq_single k0]
      · by_cases hij : i = j
        · subst hij
          simp only [k0, true_and, hlt, ite_true, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          simp
        · have hjne : ¬ (j.val + 1 = k0.val) := by
            intro h
            exact hij (Fin.ext (by dsimp [k0] at h; omega))
          rw [ite_eq_left rfl, ite_eq_right hjne, star_zero, mul_zero,
            ite_eq_right (fun h => hij h.1)]
      · intro k _ hk
        have hne : ¬ (i.val + 1 = k.val) := by
          intro h
          exact hk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · have hzero : ∀ k : Fin N, ¬ (i.val + 1 = k.val) := by
        intro k h
        have := k.isLt
        omega
      simp [hlt, hzero]
  have hraise_low : (fockRaise N * fockLower N) i j =
      if i = j ∧ 0 < i.val then ((i.val : ℕ) : ℂ) else 0 := by
    simp only [Matrix.mul_apply, fockLower, fockRaise, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hpos : 0 < i.val
    · let k0 : Fin N := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · have hi1 : k0.val + 1 = i.val := by simp [k0]; omega
        by_cases hij : i = j
        · subst hij
          simp only [hi1, true_and, hpos, ite_true, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          simp
        · have hjne : ¬ (k0.val + 1 = j.val) := by
            intro h
            exact hij (Fin.ext (by omega))
          rw [ite_eq_left hi1, ite_eq_right hjne, mul_zero, ite_eq_right (fun h => hij h.1)]
      · intro k _ hk
        have hne : ¬ (k.val + 1 = i.val) := by
          intro h
          exact hk (Fin.ext (by simp [k0]; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · have hzero : ∀ k : Fin N, ¬ (k.val + 1 = i.val) := by
        intro k h
        omega
      simp [hpos, hzero]
  simp only [Matrix.sub_apply, hlow_raise, hraise_low]
  by_cases hij : i = j
  · subst hij
    have hiLt := i.isLt
    by_cases htop : i.val + 1 = N
    · have hnotlt : ¬ (i.val + 1 < N) := by omega
      rw [ite_eq_right (fun h => hnotlt h.2), ite_eq_left rfl, ite_eq_left htop]
      by_cases hpos : 0 < i.val
      · rw [ite_eq_left ⟨rfl, hpos⟩]
        have hi_eq : (i.val : ℂ) = (N : ℂ) - 1 := by
          have : (i.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast htop
          linear_combination this
        rw [hi_eq]; ring
      · have hN1 : N = 1 := by omega
        rw [ite_eq_right (fun h => hpos h.2), hN1]
        norm_num
    · have hlt : i.val + 1 < N := by omega
      rw [ite_eq_left ⟨rfl, hlt⟩, ite_eq_left rfl, ite_eq_right htop]
      by_cases hpos : 0 < i.val
      · rw [ite_eq_left ⟨rfl, hpos⟩]
        push_cast
        ring
      · have hi0 : i.val = 0 := by omega
        rw [ite_eq_right (fun h => hpos h.2), hi0]
        norm_num
  · simp [hij]

/-- Homodyne pattern-function snapshot matrix `⟨m|F(x_θ, θ)|n⟩ = e^{i(m-n)θ} f_{mn}(x_θ)`
on the truncated `N`-photon subspace (Eq. (11)). -/
def homodyneSnapshot (N : ℕ) (f : Fin N → Fin N → ℝ) (θ : ℝ) : Operator N :=
  Matrix.of fun m n =>
    Complex.exp (Complex.I * (((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * (f m n : ℂ)

/-- Symmetry of real pattern functions `f_{mn}(x) = f_{nm}(x)` makes `F(x_θ, θ)` Hermitian
(p. 4 Eq. (11)). -/
theorem homodyneSnapshot_isHermitian (N : ℕ) (f : Fin N → Fin N → ℝ)
    (hf : ∀ m n, f m n = f n m) (θ : ℝ) :
    (homodyneSnapshot N f θ).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, homodyneSnapshot, Matrix.of_apply,
    Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, hf n m]
  congr 1
  congr 1
  push_cast
  ring

/-- Equation (14): under the Artiles–Gill–Guţă [20, Thm. 3.2] pattern-function operator-norm bound
`‖S o‖² ≤ C₁ N^(7/3)` and `‖ρ‖ ≤ 1`, the centered deviation radius satisfies
`‖S o - ρ‖ ≤ √C₁ N^(7/6) + 1`. -/
theorem homodyne_range_bound_eq14 {N : ℕ} {Ω : Type*}
    (S : Ω → Operator N) (ρ : Operator N) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hρ : ‖ρ‖ ≤ 1)
    (hAGG : ∀ o, ‖S o‖ ^ 2 ≤ C₁ * (N : ℝ) ^ ((7 : ℝ) / 3)) (o : Ω) :
    ‖S o - ρ‖ ≤ Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) + 1 := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hnorm : ‖S o‖ ≤ Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) := by
    have hsq : (Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6)) ^ 2 = C₁ * (N : ℝ) ^ ((7 : ℝ) / 3) := by
      rw [mul_pow, Real.sq_sqrt hC₁, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    have hnonneg : 0 ≤ Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) := by positivity
    nlinarith [hAGG o, norm_nonneg (S o)]
  calc
    ‖S o - ρ‖ ≤ ‖S o‖ + ‖ρ‖ := norm_sub_le (S o) ρ
    _ ≤ Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) + 1 := add_le_add hnorm hρ

/-- Equations (15a)–(15d): under `‖S o‖² ≤ C₁ N^(7/3)`, the uncentered homodyne second-moment
norm satisfies `‖𝔼[S²]‖_∞ ≤ C₁ N^(7/3)`. -/
theorem homodyne_variance_bound_eq15 {N : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) {C₁ : ℝ}
    (hAGG : ∀ o, ‖S o‖ ^ 2 ≤ C₁ * (N : ℝ) ^ ((7 : ℝ) / 3)) :
    ‖finiteMatrixSecond p S‖ ≤ C₁ * (N : ℝ) ^ ((7 : ℝ) / 3) :=
  uncentered_second_moment_norm_le_pointwise p S hAGG

/-- Exact Eq. (16) homodyne sample budget (including subleading `1 + √C₁ N^(1/6) ε / 2`). -/
def homodyneSampleBudgetEq16 (N : ℕ) (C₁ ε δ : ℝ) : ℝ :=
  2 * (N : ℝ) ^ 2 * (C₁ * (N : ℝ) ^ ((7 : ℝ) / 3) + 1 +
      Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 6) * ε / 2) / ε ^ 2 *
    (Real.log (2 * (N : ℝ)) + Real.log (1 / δ))

/-- Printed headline Theorem III.1 homodyne sample budget `(2 N^(13/3) C₁ / ε²) (log(1/δ) + log(2N))`. -/
def homodyneSampleBudgetPrinted (N : ℕ) (C₁ ε δ : ℝ) : ℝ :=
  2 * (N : ℝ) ^ ((13 : ℝ) / 3) * C₁ / ε ^ 2 * (Real.log (1 / δ) + Real.log (2 * (N : ℝ)))

/-- Exponent identity `2 + 7/3 = 13/3 = 4 + 1/3` for homodyne scaling. -/
theorem homodyne_exponent_identity (N : ℕ) :
    (N : ℝ) ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 3) = (N : ℝ) ^ ((13 : ℝ) / 3) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  by_cases hN : N = 0
  · subst hN
    rw [Nat.cast_zero, zero_pow (by decide), zero_mul, Real.zero_rpow (by norm_num)]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
    norm_num

/-- Theorem III.1 (Eq. (16), trace-norm and operator-norm guarantee for all `N ≥ 1`):
under the imported pattern-function norm bound `‖S o‖² ≤ C₁ N^(7/3)` (`C₁ > 0`), any sample size
`T ≥ homodyneSampleBudgetEq16 N C₁ ε δ` ensures both `‖σ_T - ρ‖_1 ≤ ε` and `‖σ_T - ρ‖_∞ ≤ ε`
with probability at least `1 - δ`. -/
theorem theorem_III_1_eq16_traceNorm {N : ℕ} (hN : 0 < N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) (ρ : Operator N)
    (hS : ∀ o, (S o).IsHermitian) (hunbiased : ∑ o, p.prob o • S o = ρ)
    (hρ : ‖ρ‖ ≤ 1) {C₁ ε δ : ℝ} (hC₁ : 0 < C₁)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hAGG : ∀ o, ‖S o‖ ^ 2 ≤ C₁ * (N : ℝ) ^ ((7 : ℝ) / 3))
    (T : ℕ) (hT_pos : 0 < T)
    (hT : homodyneSampleBudgetEq16 N C₁ ε δ ≤ (T : ℝ)) :
    (∀ hdiff : ∀ z : Fin T → Ω, (shadowAverage S z - ρ).IsHermitian,
      1 - δ ≤ p.probEvent (fun z : Fin T → Ω => hermitianTraceNorm (shadowAverage S z - ρ) (hdiff z) ≤ ε)) ∧
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ ε) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let R : ℝ := Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) + 1
  let νsq : ℝ := C₁ * (N : ℝ) ^ ((7 : ℝ) / 3)
  have hR : 0 < R := by dsimp [R]; positivity
  have hν : 0 < νsq := by dsimp [νsq]; positivity
  have hrange : ∀ o, ‖S o - ρ‖ ≤ R := fun o =>
    homodyne_range_bound_eq14 S ρ hC₁.le hρ hAGG o
  have hvar : finiteMatrixSecond p (fun o => S o - ρ) ≤ νsq • (1 : Operator N) := by
    have h1 := centered_second_moment_le_uncentered_norm p S hS
    rw [hunbiased] at h1
    have h2 : ‖finiteMatrixSecond p S‖ ≤ νsq := homodyne_variance_bound_eq15 p S hAGG
    exact h1.trans (smul_le_smul_of_nonneg_right h2 (show (0 : Operator N) ≤ 1 from zero_le_one))
  have hpow_div : (N : ℝ) ^ ((7 : ℝ) / 6) / (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
    norm_num
  have hRterm : R * ε / (2 * (N : ℝ)) ≤ 1 + Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 6) * ε / 2 := by
    have hsplit : R * ε / (2 * (N : ℝ)) =
        Real.sqrt C₁ * ((N : ℝ) ^ ((7 : ℝ) / 6) / (N : ℝ)) * ε / 2 + ε / (2 * (N : ℝ)) := by
      dsimp [R]; ring
    rw [hsplit, hpow_div]
    have hsmall : ε / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) + Real.log (1 / δ) := by
    have h1 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    linarith
  have hinner :
      νsq + R * ε / (2 * (N : ℝ)) ≤
        C₁ * (N : ℝ) ^ ((7 : ℝ) / 3) + 1 + Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 6) * ε / 2 := by
    dsimp [νsq]
    linarith
  have hT_lem :
      2 * (N : ℝ) ^ 2 * (νsq + R * ε / (2 * (N : ℝ))) / ε ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ) := by
    refine le_trans ?_ hT
    unfold homodyneSampleBudgetEq16
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinner (by positivity))
        (sq_nonneg ε))
      hlog_nonneg
  exact lemma_II_1_printed hN p S ρ hS hunbiased hR hν hε hδ hδ1 hrange hvar T hT_pos hT_lem

/-- Exact printed Theorem III.1 (p. 5 headline formula without omitted subleading terms):
for every `N ≥ 2` and `C₁ ≥ 1` (necessarily satisfied whenever `‖F^{(1)}‖_∞ ≥ 1`), direct
operator-norm Matrix Bernstein shows that the printed budget
`T ≥ (2 N^(13/3) C₁ / ε²) (log(1/δ) + log(2N))` literally guarantees
`Pr(‖σ_T^{(N)} - ρ^{(N)}‖_∞ ≤ ε) ≥ 1 - δ`. -/
theorem theorem_III_1_homodyne_printed {N : ℕ} (hN : 2 ≤ N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) (ρ : Operator N)
    (hS : ∀ o, (S o).IsHermitian) (hunbiased : ∑ o, p.prob o • S o = ρ)
    (hρ : ‖ρ‖ ≤ 1) {C₁ ε δ : ℝ} (hC₁ : 1 ≤ C₁)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hAGG : ∀ o, ‖S o‖ ^ 2 ≤ C₁ * (N : ℝ) ^ ((7 : ℝ) / 3))
    (T : ℕ) (hT_pos : 0 < T)
    (hT : homodyneSampleBudgetPrinted N C₁ ε δ ≤ (T : ℝ)) :
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ ε) := by
  have hN0 : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hC₁pos : 0 < C₁ := by linarith
  let R : ℝ := Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) + 1
  let νsq : ℝ := C₁ * (N : ℝ) ^ ((7 : ℝ) / 3)
  have hR : 0 < R := by dsimp [R]; positivity
  have hν : 0 < νsq := by dsimp [νsq]; positivity
  have hrange : ∀ o, ‖S o - ρ‖ ≤ R := fun o =>
    homodyne_range_bound_eq14 S ρ hC₁pos.le hρ hAGG o
  have hvar : finiteMatrixSecond p (fun o => S o - ρ) ≤ νsq • (1 : Operator N) := by
    have h1 := centered_second_moment_le_uncentered_norm p S hS
    rw [hunbiased] at h1
    have h2 : ‖finiteMatrixSecond p S‖ ≤ νsq := homodyne_variance_bound_eq15 p S hAGG
    exact h1.trans (smul_le_smul_of_nonneg_right h2 (show (0 : Operator N) ≤ 1 from zero_le_one))
  have h1_le_ν : 1 ≤ νsq := by
    dsimp [νsq]
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hsqrt_le : Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) ≤ νsq := by
    have hsq : (Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6)) ^ 2 = νsq := by
      dsimp [νsq]
      rw [mul_pow, Real.sq_sqrt hC₁pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    nlinarith [sq_nonneg (Real.sqrt C₁ * (N : ℝ) ^ ((7 : ℝ) / 6) - 1)]
  have hR_le : R ≤ 2 * νsq := by
    dsimp [R]; linarith
  have hdom : νsq + R * ε / 3 ≤ (N : ℝ) ^ 2 * νsq := by
    have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hRε : R * ε / 3 ≤ 2 * νsq / 3 := by nlinarith
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) + Real.log (1 / δ) := by
    have h1 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    linarith
  have hT_sharp :
      2 * (νsq + R * ε / 3) / ε ^ 2 * (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ) := by
    refine le_trans ?_ hT
    unfold homodyneSampleBudgetPrinted
    rw [add_comm (Real.log (1 / δ))]
    have hrewrite :
        2 * (N : ℝ) ^ ((13 : ℝ) / 3) * C₁ / ε ^ 2 =
          2 * ((N : ℝ) ^ 2 * νsq) / ε ^ 2 := by
      dsimp [νsq]
      rw [← homodyne_exponent_identity N]
      ring
    rw [hrewrite]
    gcongr
  exact lemma_II_1_opNorm_sharp hN0 p S ρ hS hunbiased hR hν hε hδ hrange hvar T hT_pos hT_sharp

/-- Asymptotic scaling of the exact Eq. (16) homodyne sample budget:
`homodyneSampleBudgetEq16 N C₁ ε δ / (N^(13/3) log N) → 2 C₁ / ε²` as `N → ∞`. -/
theorem theorem_III_1_asymptotic_scaling {C₁ ε δ : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (_hδ : 0 < δ) :
    Tendsto
      (fun N : ℕ =>
        homodyneSampleBudgetEq16 N C₁ ε δ / ((N : ℝ) ^ ((13 : ℝ) / 3) * Real.log (N : ℝ)))
      atTop (nhds (2 * C₁ / ε ^ 2)) := by
  have hinv_73 : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((7 : ℝ) / 3))⁻¹) atTop (nhds 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 3)).comp tendsto_natCast_atTop_atTop
      |>.inv_tendsto_atTop
  have hinv_136 : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((13 : ℝ) / 6))⁻¹) atTop (nhds 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 6)).comp tendsto_natCast_atTop_atTop
      |>.inv_tendsto_atTop
  have hinv_log : Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hfactor1 :
      Tendsto
        (fun N : ℕ =>
          C₁ + ((N : ℝ) ^ ((7 : ℝ) / 3))⁻¹ +
            (Real.sqrt C₁ * ε / 2) * ((N : ℝ) ^ ((13 : ℝ) / 6))⁻¹)
        atTop (nhds C₁) := by
    have h1 := tendsto_const_nhds (x := C₁) |>.add hinv_73
    have h2 := h1.add (hinv_136.const_mul (Real.sqrt C₁ * ε / 2))
    simpa using h2
  have hfactor2 :
      Tendsto
        (fun N : ℕ => 1 + (Real.log 2 + Real.log (1 / δ)) * (Real.log (N : ℝ))⁻¹)
        atTop (nhds 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add
      (hinv_log.const_mul (Real.log 2 + Real.log (1 / δ)))
    simpa using h
  have hprod :
      Tendsto
        (fun N : ℕ =>
          (2 / ε ^ 2) *
            ((C₁ + ((N : ℝ) ^ ((7 : ℝ) / 3))⁻¹ +
              (Real.sqrt C₁ * ε / 2) * ((N : ℝ) ^ ((13 : ℝ) / 6))⁻¹) *
            (1 + (Real.log 2 + Real.log (1 / δ)) * (Real.log (N : ℝ))⁻¹)))
        atTop (nhds (2 * C₁ / ε ^ 2)) := by
    have h := (hfactor1.mul hfactor2).const_mul (2 / ε ^ 2)
    have hlim : (2 / ε ^ 2) * (C₁ * 1) = 2 * C₁ / ε ^ 2 := by ring
    rwa [hlim] at h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpow13 : (N : ℝ) ^ ((13 : ℝ) / 3) = (N : ℝ) ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 3) :=
    (homodyne_exponent_identity N).symm
  have hpow16 :
      (N : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ) ^ ((7 : ℝ) / 3) = ((N : ℝ) ^ ((13 : ℝ) / 6))⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos,
      ← Real.rpow_neg hNpos.le]
    norm_num
  have hlog2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) hNpos.ne'
  unfold homodyneSampleBudgetEq16
  rw [hpow13, hlog2N]
  have h1 :
      (C₁ * (N : ℝ) ^ ((7 : ℝ) / 3) + 1 + Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 6) * ε / 2) /
        (N : ℝ) ^ ((7 : ℝ) / 3) =
      C₁ + ((N : ℝ) ^ ((7 : ℝ) / 3))⁻¹ +
        (Real.sqrt C₁ * ε / 2) * ((N : ℝ) ^ ((13 : ℝ) / 6))⁻¹ := by
    rw [add_div, add_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hNpos _).ne', one_div]
    congr 1
    calc
      Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 6) * ε / 2 / (N : ℝ) ^ ((7 : ℝ) / 3)
          = (Real.sqrt C₁ * ε / 2) * ((N : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ) ^ ((7 : ℝ) / 3)) := by ring
      _ = (Real.sqrt C₁ * ε / 2) * ((N : ℝ) ^ ((13 : ℝ) / 6))⁻¹ := by rw [hpow16]
  have h2 :
      (Real.log 2 + Real.log (N : ℝ) + Real.log (1 / δ)) / Real.log (N : ℝ) =
        1 + (Real.log 2 + Real.log (1 / δ)) * (Real.log (N : ℝ))⁻¹ := by
    field_simp [hlogN_pos.ne']
    ring
  calc
    (2 / ε ^ 2) *
        ((C₁ + ((N : ℝ) ^ ((7 : ℝ) / 3))⁻¹ +
          (Real.sqrt C₁ * ε / 2) * ((N : ℝ) ^ ((13 : ℝ) / 6))⁻¹) *
        (1 + (Real.log 2 + Real.log (1 / δ)) * (Real.log (N : ℝ))⁻¹))
        = (2 / ε ^ 2) *
            (((C₁ * (N : ℝ) ^ ((7 : ℝ) / 3) + 1 +
              Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 6) * ε / 2) / (N : ℝ) ^ ((7 : ℝ) / 3)) *
            ((Real.log 2 + Real.log (N : ℝ) + Real.log (1 / δ)) / Real.log (N : ℝ))) := by
      rw [h1, h2]
    _ = 2 * (N : ℝ) ^ 2 *
          (C₁ * (N : ℝ) ^ ((7 : ℝ) / 3) + 1 +
            Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 6) * ε / 2) / ε ^ 2 *
          (Real.log 2 + Real.log (N : ℝ) + Real.log (1 / δ)) /
          ((N : ℝ) ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 3) * Real.log (N : ℝ)) := by
      field_simp [hNpos.ne', hlogN_pos.ne', (Real.rpow_pos_of_pos hNpos _).ne', hε.ne']

end

end QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
