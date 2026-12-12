/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Displaced-Fock PNR, photon-parity, and heterodyne CV shadows

This module formalizes Section III.B and Appendix A (Eqs. (17)–(25) and (A1)–(A5)) of
Gandhari, Albert, Gerrits, Taylor, and Gullans, *Precision Bounds on Continuous-Variable State
Tomography using Classical Shadows* (`arXiv:2211.05149v2`).

* Formalizes the `T_r`-operator eigenvalues `λ_r^{(n)}` (Eq. (20)), the dual involution
  `T̄_r = T_{-r}` (Eq. (18)), monotonicity across `n`, and the exact product bound (Eq. (A2b)–(A2c)).
* Constructs truncated displaced-Fock `T_r` operators and PNR/parity snapshots, proving the range
  bound (Eq. (A2)), variance bound (Eq. (A3)–(A4)), and sample-complexity guarantees for both
  general `|r| < 1` (Eq. (A5)) and photon-parity `r = 0` (`O(N⁴ log N)`, Eq. (24)).
* Proves asymptotic `O(N⁴ log N)` dominance over the `O(N^(13/3) log N)` homodyne upper bound,
  exponential divergence `((1+|r|)/(1-|r|))^(2N)` beating every polynomial for `0 < |r| < 1`,
  divergence at the ill-conditioned heterodyne endpoint `r → -1⁺`, and explicit triangle
  separation of statistical error from phase-space/Fock truncation bias.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace QatlibClassicalShadows.Papers.CvShadowPrec22.PNRAndParityShadows

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

noncomputable section

/-! ### Part 1: `T_r`-operator eigenvalues and dual involution (Eqs. (18)–(20)) -/

/-- Dual parameter map `r ↦ -r` expressing `T̄_r(α, α*) = T_{-r}(α, α*)` (Eq. (18)). -/
def pnrDualParam (r : ℝ) : ℝ := -r

/-- The dual parameter map is involutive. -/
theorem pnrDualParam_involutive (r : ℝ) : pnrDualParam (pnrDualParam r) = r := by
  simp [pnrDualParam]

/-- Eigenvalues `λ_r^{(n)} = 2 (-1)^n (1 - r)^n / (π (1 + r)^{n+1})` of `T_r(α, α*)` (Eq. (20)). -/
def pnrEigenvalue (r : ℝ) (n : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ n * (1 - r) ^ n / (Real.pi * (1 + r) ^ (n + 1))

/-- At `r = 0` (photon-parity / Wigner representation), `|λ_0^{(n)}| = 2 / π` is independent of `n`. -/
theorem pnrEigenvalue_zero_abs (n : ℕ) :
    |pnrEigenvalue 0 n| = 2 / Real.pi := by
  unfold pnrEigenvalue
  have hpi : 0 < Real.pi := Real.pi_pos
  simp [abs_div, abs_mul, abs_pow, abs_of_pos hpi]

/-- Closed-form absolute value of `λ_r^{(n)}` for `-1 < r < 1`. -/
theorem pnrEigenvalue_abs {r : ℝ} (hr : |r| < 1) (n : ℕ) :
    |pnrEigenvalue r n| =
      (2 / (Real.pi * (1 + r))) * ((1 - r) / (1 + r)) ^ n := by
  have h1 : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  have h2 : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold pnrEigenvalue
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_pos h2,
    abs_mul, abs_of_pos hpi, abs_pow, abs_of_pos h1, pow_succ, div_pow]
  field_simp

/-- For `0 ≤ r < 1`, `|λ_r^{(n)}|` is nonincreasing in `n`, so its maximum is `|λ_r^{(0)}|`. -/
theorem pnrEigenvalue_nonneg_le_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    |pnrEigenvalue r n| ≤ |pnrEigenvalue r 0| := by
  have hr : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [pnrEigenvalue_abs hr n, pnrEigenvalue_abs hr 0, pow_zero, mul_one]
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 1 - r := by linarith
  have hratio_nonneg : 0 ≤ (1 - r) / (1 + r) := div_nonneg h2.le h1.le
  have hratio_le : (1 - r) / (1 + r) ≤ 1 := (div_le_one h1).mpr (by linarith)
  have hpow : ((1 - r) / (1 + r)) ^ n ≤ 1 := pow_le_one₀ hratio_nonneg hratio_le
  have hpref : 0 ≤ 2 / (Real.pi * (1 + r)) := by positivity
  calc
    (2 / (Real.pi * (1 + r))) * ((1 - r) / (1 + r)) ^ n
        ≤ (2 / (Real.pi * (1 + r))) * 1 := mul_le_mul_of_nonneg_left hpow hpref
    _ = 2 / (Real.pi * (1 + r)) := mul_one _

/-- Explicit value of `|λ_r^{(0)}|` for `-1 < r < 1`. -/
theorem pnrEigenvalue_zero_index {r : ℝ} (hr : |r| < 1) :
    |pnrEigenvalue r 0| = 2 / (Real.pi * (1 + r)) := by
  rw [pnrEigenvalue_abs hr 0, pow_zero, mul_one]

/-- For `0 ≤ r < 1`, `|λ_{-r}^{(n)}|` is nondecreasing in `n`, so for `n ≤ N` it is bounded by
`|λ_{-r}^{(N)}| = (2 / (π (1 - r))) ((1 + r) / (1 - r))^N`. -/
theorem pnrEigenvalue_neg_le_top {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {n N : ℕ} (hn : n ≤ N) :
    |pnrEigenvalue (-r) n| ≤ |pnrEigenvalue (-r) N| := by
  have hneg : |-r| < 1 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith, hr1⟩
  rw [pnrEigenvalue_abs hneg n, pnrEigenvalue_abs hneg N]
  have h1 : 0 < 1 - r := by linarith
  have hratio : 1 ≤ (1 - -r) / (1 + -r) := by
    rw [sub_neg_eq_add, ← sub_eq_add_neg, one_le_div h1]
    linarith
  have hpow : ((1 - -r) / (1 + -r)) ^ n ≤ ((1 - -r) / (1 + -r)) ^ N :=
    pow_le_pow_right₀ hratio hn
  have hpref : 0 ≤ 2 / (Real.pi * (1 + -r)) := by
    have : 0 < 1 + -r := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left hpow hpref

/-- Exact Appendix A Eqs. (A2b)–(A2c) product identity for `|λ_{|r|}^{(0)} λ_{-|r|}^{(N)}|`. -/
theorem pnrEigenvalue_extremal_product {r : ℝ} (hr : |r| < 1) (N : ℕ) :
    |pnrEigenvalue |r| 0 * pnrEigenvalue (-|r|) N| =
      (4 / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N := by
  have habs : |(|r|)| < 1 := by rwa [abs_abs]
  have hneg : |(-(|r|))| < 1 := by rwa [abs_neg, abs_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1p : 0 < 1 + |r| := by linarith [abs_nonneg r]
  have h1m : 0 < 1 - |r| := by linarith
  rw [abs_mul, pnrEigenvalue_zero_index habs, pnrEigenvalue_abs hneg N]
  have hsub1 : 1 - -|r| = 1 + |r| := by ring
  have hsub2 : 1 + -|r| = 1 - |r| := by ring
  rw [hsub1, hsub2]
  have h1sq : (1 - |r| ^ 2) ≠ 0 := by nlinarith [abs_nonneg r]
  field_simp [hpi.ne', h1p.ne', h1m.ne', h1sq]
  ring

/-- Universal product bound `|λ_r^{(n)} λ_{-r}^{(m)}| ≤ |λ_{|r|}^{(0)} λ_{-|r|}^{(N)}|`
for all `|r| < 1` and `n, m ≤ N` (Eqs. (A2b)–(A2c), symmetric in `±r`). -/
theorem pnrEigenvalue_product_bound {r : ℝ} (hr : |r| < 1) {n m N : ℕ}
    (hn : n ≤ N) (hm : m ≤ N) :
    |pnrEigenvalue r n * pnrEigenvalue (-r) m| ≤
      (4 / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N := by
  rw [← pnrEigenvalue_extremal_product hr N, abs_mul, abs_mul]
  by_cases hr0 : 0 ≤ r
  · have habs : |r| = r := abs_of_nonneg hr0
    have hr1 : r < 1 := (abs_lt.mp hr).2
    rw [habs]
    exact mul_le_mul (pnrEigenvalue_nonneg_le_zero hr0 hr1 n)
      (pnrEigenvalue_neg_le_top hr0 hr1 hm) (abs_nonneg _) (abs_nonneg _)
  · push Not at hr0
    have habs : |r| = -r := abs_of_neg hr0
    have hnr0 : 0 ≤ -r := by linarith
    have hnr1 : -r < 1 := by linarith [(abs_lt.mp hr).1]
    rw [habs, neg_neg, mul_comm |pnrEigenvalue (-r) 0|]
    have h1 := pnrEigenvalue_neg_le_top hnr0 hnr1 hn
    rw [neg_neg] at h1
    have h2 := pnrEigenvalue_nonneg_le_zero hnr0 hnr1 m
    exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)

/-- At `r = 0`, the product bound is exact with value `4 / π²` (p. 11 remark after Eq. (A2c)). -/
theorem pnrEigenvalue_product_zero (n m : ℕ) :
    |pnrEigenvalue 0 n * pnrEigenvalue (-0) m| = 4 / Real.pi ^ 2 := by
  rw [neg_zero, abs_mul, pnrEigenvalue_zero_abs, pnrEigenvalue_zero_abs]
  ring

/-! ### Part 2: Truncated displaced-Fock `T_r` operators and PNR snapshots -/

/-- Truncated `N`-dimensional `T_r` operator `∑_{n=0}^{N-1} λ_r^{(n)} D(α)|n⟩⟨n|D(α)†`
associated with a unitary displacement `U = D(α)` on `Fin N` (Eq. (19)). -/
def truncatedTOp (N : ℕ) (r : ℝ) (U : Operator N) : Operator N :=
  U * Matrix.diagonal (fun n : Fin N => (pnrEigenvalue r n.val : ℂ)) * Uᴴ

/-- Every truncated `T_r` operator is Hermitian. -/
theorem truncatedTOp_isHermitian (N : ℕ) (r : ℝ) (U : Operator N) :
    (truncatedTOp N r U).IsHermitian := by
  rw [Matrix.IsHermitian]
  unfold truncatedTOp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply]

/-- Exact operator norm of a unitarily displaced `T_r` operator equals its maximum absolute
eigenvalue on `{0, …, N-1}`. -/
theorem truncatedTOp_opNorm_eq (N : ℕ) (r : ℝ) (U : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖truncatedTOp N r U‖ = ‖fun n : Fin N => (pnrEigenvalue r n.val : ℂ)‖ := by
  let u : Matrix.unitaryGroup (Fin N) ℂ := ⟨U, hU⟩
  have heq : truncatedTOp N r U =
      (u : Operator N) * Matrix.diagonal (fun n : Fin N => (pnrEigenvalue r n.val : ℂ)) *
        ((star u : Matrix.unitaryGroup (Fin N) ℂ) : Operator N) := rfl
  rw [heq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]

/-- At `r = 0` and `N > 0`, every unitarily displaced truncated parity operator `T_0` has exact
operator norm `2 / π`. -/
theorem truncatedTOp_zero_opNorm {N : ℕ} (hN : 0 < N) (U : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖truncatedTOp N 0 U‖ = 2 / Real.pi := by
  rw [truncatedTOp_opNorm_eq N 0 U hU]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun n => ?_
    simp [Complex.norm_real, pnrEigenvalue_zero_abs]
  · have h := norm_le_pi_norm (fun n : Fin N => (pnrEigenvalue 0 n.val : ℂ)) ⟨0, hN⟩
    simpa [Complex.norm_real, pnrEigenvalue_zero_abs] using h

/-- Single-shot truncated PNR/parity snapshot `A λ_r^{(n)} T̄_r^{(N)}(α)` (Eq. (22) & (A1)). -/
def pnrSnapshot (N : ℕ) (r A : ℝ) (n : Fin N) (U : Operator N) : Operator N :=
  (A * pnrEigenvalue r n.val : ℝ) • truncatedTOp N (pnrDualParam r) U

/-- Every PNR/parity snapshot is Hermitian. -/
theorem pnrSnapshot_isHermitian (N : ℕ) (r A : ℝ) (n : Fin N) (U : Operator N) :
    (pnrSnapshot N r A n U).IsHermitian :=
  (truncatedTOp_isHermitian N (pnrDualParam r) U).smul (by simp [IsSelfAdjoint])

/-- Operator norm of any single-shot PNR snapshot is bounded by
`(4 A / (π² (1 - |r|²))) ((1 + |r|) / (1 - |r|))^N` (Eqs. (A2b)–(A2c)). -/
theorem pnrSnapshot_opNorm_le {N : ℕ} {r A : ℝ} (hr : |r| < 1) (hA : 0 ≤ A)
    (n : Fin N) (U : Operator N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖pnrSnapshot N r A n U‖ ≤
      (4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N := by
  unfold pnrSnapshot pnrDualParam
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hA,
    truncatedTOp_opNorm_eq N (-r) U hU]
  have hpi_bound :
      ‖fun m : Fin N => (pnrEigenvalue (-r) m.val : ℂ)‖ * |pnrEigenvalue r n.val| ≤
        (4 / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N := by
    by_cases hN : 0 < N
    · have hnonneg :
          0 ≤ (4 / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N := by
        have h1m : 0 < 1 - |r| := by linarith
        have h1sq : 0 < 1 - |r| ^ 2 := by nlinarith [abs_nonneg r]
        positivity
      have hsup :
          ‖fun m : Fin N => (pnrEigenvalue (-r) m.val : ℂ)‖ ≤
            |pnrEigenvalue (-r) n.val| ∨ True := Or.inr trivial
      -- Bound `‖f‖ * c = ‖fun m => c * f m‖` directly via `pi_norm_le_iff_of_nonneg`.
      have hmul :
          ‖fun m : Fin N => (pnrEigenvalue (-r) m.val : ℂ)‖ * |pnrEigenvalue r n.val| =
            ‖fun m : Fin N => ((pnrEigenvalue r n.val * pnrEigenvalue (-r) m.val : ℝ) : ℂ)‖ := by
        rw [mul_comm, ← Real.norm_eq_abs, ← Complex.norm_real]
        have hsmul :
            (fun m : Fin N => ((pnrEigenvalue r n.val * pnrEigenvalue (-r) m.val : ℝ) : ℂ)) =
              (pnrEigenvalue r n.val : ℂ) • (fun m : Fin N => (pnrEigenvalue (-r) m.val : ℂ)) := by
          ext m; simp
        rw [hsmul, norm_smul]
      rw [hmul]
      refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun m => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pnrEigenvalue_product_bound hr (le_of_lt n.isLt) (le_of_lt m.isLt)
    · have hN0 : N = 0 := by omega
      subst hN0
      exact absurd n.isLt (Nat.not_lt_zero _)
  calc
    A * |pnrEigenvalue r n.val| * ‖fun m : Fin N => (pnrEigenvalue (-r) m.val : ℂ)‖
        = A * (‖fun m : Fin N => (pnrEigenvalue (-r) m.val : ℂ)‖ * |pnrEigenvalue r n.val|) := by
      ring
    _ ≤ A * ((4 / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N) :=
      mul_le_mul_of_nonneg_left hpi_bound hA
    _ = (4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N := by ring

/-- Equation (A2c) range parameter `R` for PNR/parity shadows. -/
def pnrRangeBound (A r : ℝ) (N : ℕ) : ℝ :=
  (2 * A * |pnrEigenvalue (-|r|) N|) / (Real.pi * (1 + |r|)) + A

/-- Explicit formula for `pnrRangeBound` matching Eq. (A2c). -/
theorem pnrRangeBound_eq {A r : ℝ} (hr : |r| < 1) (N : ℕ) :
    pnrRangeBound A r N =
      (4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N + A := by
  unfold pnrRangeBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1p : 0 < 1 + |r| := by linarith [abs_nonneg r]
  have h1m : 0 < 1 - |r| := by linarith
  have hneg : |(-(|r|))| < 1 := by rwa [abs_neg, abs_abs]
  rw [pnrEigenvalue_abs hneg N]
  have hsub1 : 1 - -|r| = 1 + |r| := by ring
  have hsub2 : 1 + -|r| = 1 - |r| := by ring
  rw [hsub1, hsub2]
  have h1sq : (1 - |r| ^ 2) ≠ 0 := by nlinarith [abs_nonneg r]
  field_simp [hpi.ne', h1p.ne', h1m.ne', h1sq]
  ring

/-- Equation (A2a)–(A2c) range bound: for `1 ≤ A` and `‖ρ‖ ≤ 1`,
`‖S(n, α) - ρ‖ ≤ pnrRangeBound A r N`. -/
theorem pnr_range_bound_eqA2 {N : ℕ} {r A : ℝ} (hr : |r| < 1) (hA : 1 ≤ A)
    (n : Fin N) (U ρ : Operator N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hρ : ‖ρ‖ ≤ 1) :
    ‖pnrSnapshot N r A n U - ρ‖ ≤ pnrRangeBound A r N := by
  rw [pnrRangeBound_eq hr N]
  calc
    ‖pnrSnapshot N r A n U - ρ‖ ≤ ‖pnrSnapshot N r A n U‖ + ‖ρ‖ := norm_sub_le _ _
    _ ≤ (4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N + A :=
      add_le_add (pnrSnapshot_opNorm_le hr (by linarith) n U hU) (hρ.trans hA)

/-- Equation (A4) variance upper bound
`ν² ≤ (16 A² / (π⁴ (1 - |r|²)²)) ((1 + |r|) / (1 - |r|))^(2 N)`. -/
def pnrVarianceBound (A r : ℝ) (N : ℕ) : ℝ :=
  (16 * A ^ 2 / (Real.pi ^ 4 * (1 - |r| ^ 2) ^ 2)) * ((1 + |r|) / (1 - |r|)) ^ (2 * N)

/-- At `r = 0`, Eq. (A4) reduces to `16 A² / π⁴`. -/
theorem pnrVarianceBound_zero (A : ℝ) (N : ℕ) :
    pnrVarianceBound A 0 N = 16 * A ^ 2 / Real.pi ^ 4 := by
  simp [pnrVarianceBound]

/-- Equations (A3a)–(A4): uncentered second-moment norm of any finite-law PNR/parity snapshot
ensemble is bounded by `pnrVarianceBound A r N`. -/
theorem pnr_variance_bound_eqA4 {N : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    {r A : ℝ} (hr : |r| < 1) (hA : 0 ≤ A)
    (nOf : Ω → Fin N) (UOf : Ω → Operator N)
    (hU : ∀ o, UOf o ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖finiteMatrixSecond p (fun o => pnrSnapshot N r A (nOf o) (UOf o))‖ ≤
      pnrVarianceBound A r N := by
  apply uncentered_second_moment_norm_le_pointwise
  intro o
  have h1 := pnrSnapshot_opNorm_le hr hA (nOf o) (UOf o) (hU o)
  have hsq :
      ((4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N) ^ 2 =
        pnrVarianceBound A r N := by
    unfold pnrVarianceBound
    have h1sq : (1 - |r| ^ 2) ≠ 0 := by nlinarith [abs_nonneg r]
    rw [mul_pow, ← pow_mul, mul_comm N 2]
    field_simp [Real.pi_pos.ne', h1sq]
    ring
  rw [← hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-! ### Part 3: Sample complexity for parity (`r = 0`, Eq. (24)) and general `|r| < 1` (Eq. (A5)) -/

/-- General printed Eq. (A5) sample budget parameterized by phase-space area `A`. -/
def pnrSampleBudgetGeneral (N : ℕ) (A r ε δ : ℝ) : ℝ :=
  32 * (N : ℝ) ^ 2 * A ^ 2 / (Real.pi ^ 4 * ε ^ 2 * (1 - |r| ^ 2) ^ 2) *
    ((1 + |r|) / (1 - |r|)) ^ (2 * N) * (Real.log (2 * (N : ℝ)) + Real.log (1 / δ))

/-- Printed Eq. (A5) sample budget with linear area scaling `A = a N`. -/
def pnrSampleBudgetEqA5 (N : ℕ) (a r ε δ : ℝ) : ℝ :=
  32 * a ^ 2 * (N : ℝ) ^ 4 / (Real.pi ^ 4 * ε ^ 2 * (1 - |r| ^ 2) ^ 2) *
    ((1 + |r|) / (1 - |r|)) ^ (2 * N) * (Real.log (2 * (N : ℝ)) + Real.log (1 / δ))

/-- Printed Eq. (24) photon-parity (`r = 0`) sample budget
`(32 N² A² / (π⁴ ε²)) (log(2N) + log(1/δ))`. -/
def pnrSampleBudgetParityEq24 (N : ℕ) (A ε δ : ℝ) : ℝ :=
  32 * (N : ℝ) ^ 2 * A ^ 2 / (Real.pi ^ 4 * ε ^ 2) *
    (Real.log (2 * (N : ℝ)) + Real.log (1 / δ))

theorem pnrSampleBudgetGeneral_zero (N : ℕ) (A ε δ : ℝ) :
    pnrSampleBudgetGeneral N A 0 ε δ = pnrSampleBudgetParityEq24 N A ε δ := by
  simp [pnrSampleBudgetGeneral, pnrSampleBudgetParityEq24]

theorem pnrSampleBudgetGeneral_linear_area (N : ℕ) (a r ε δ : ℝ) :
    pnrSampleBudgetGeneral N (a * (N : ℝ)) r ε δ = pnrSampleBudgetEqA5 N a r ε δ := by
  unfold pnrSampleBudgetGeneral pnrSampleBudgetEqA5
  ring

/-- Full trace-norm and operator-norm Lemma II.1 guarantee for PNR/parity shadows (all `N ≥ 1`,
`|r| < 1`, retaining the explicit `R ε / (2 N)` Bernstein term). -/
theorem pnr_general_traceNorm_sample_bound {N : ℕ} (hN : 0 < N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) {r A ε δ : ℝ} (hr : |r| < 1) (hA : 1 ≤ A)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (nOf : Ω → Fin N) (UOf : Ω → Operator N) (ρ_trunc : Operator N)
    (hU : ∀ o, UOf o ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hunbiased : ∑ o, p.prob o • pnrSnapshot N r A (nOf o) (UOf o) = ρ_trunc)
    (hρ : ‖ρ_trunc‖ ≤ 1)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 2 * (N : ℝ) ^ 2 * (pnrVarianceBound A r N + pnrRangeBound A r N * ε / (2 * (N : ℝ))) /
        ε ^ 2 * (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    let S := fun o => pnrSnapshot N r A (nOf o) (UOf o)
    (∀ hdiff : ∀ z : Fin T → Ω, (shadowAverage S z - ρ_trunc).IsHermitian,
      1 - δ ≤ p.probEvent (fun z : Fin T → Ω =>
        hermitianTraceNorm (shadowAverage S z - ρ_trunc) (hdiff z) ≤ ε)) ∧
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ_trunc‖ ≤ ε) := by
  intro S
  have h1m : 0 < 1 - |r| := by linarith
  have h1p : 0 < 1 + |r| := by linarith [abs_nonneg r]
  have h1sq : 0 < 1 - |r| ^ 2 := by nlinarith [abs_nonneg r]
  have hR : 0 < pnrRangeBound A r N := by
    rw [pnrRangeBound_eq hr N]
    positivity
  have hν : 0 < pnrVarianceBound A r N := by
    unfold pnrVarianceBound
    positivity
  have hS : ∀ o, (S o).IsHermitian := fun o => pnrSnapshot_isHermitian N r A (nOf o) (UOf o)
  have hrange : ∀ o, ‖S o - ρ_trunc‖ ≤ pnrRangeBound A r N := fun o =>
    pnr_range_bound_eqA2 hr hA (nOf o) (UOf o) ρ_trunc (hU o) hρ
  have hvar : finiteMatrixSecond p (fun o => S o - ρ_trunc) ≤ pnrVarianceBound A r N • (1 : Operator N) := by
    have h1 := centered_second_moment_le_uncentered_norm p S hS
    rw [hunbiased] at h1
    have h2 : ‖finiteMatrixSecond p S‖ ≤ pnrVarianceBound A r N :=
      pnr_variance_bound_eqA4 (A := A) p hr (by linarith) nOf UOf hU
    exact h1.trans (smul_le_smul_of_nonneg_right h2 (show (0 : Operator N) ≤ 1 from zero_le_one))
  exact lemma_II_1_printed hN p S ρ_trunc hS hunbiased hR hν hε hδ hδ1 hrange hvar T hT_pos hT

/-- Exact printed Eq. (A5) operator-norm guarantee for general `|r| < 1`:
whenever `N ≥ 2` and `π² / 4 ≤ A` (automatically satisfied by the disk area `A = 4 π N`),
direct Matrix Bernstein shows that the printed Eq. (A5) sample budget literally suffices for
`Pr(‖σ_T - ρ_trunc‖_∞ ≤ ε) ≥ 1 - δ` without dropping subleading terms. -/
theorem pnr_general_eqA5_printed {N : ℕ} (hN : 2 ≤ N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) {r A ε δ : ℝ} (hr : |r| < 1) (hA : Real.pi ^ 2 / 4 ≤ A)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (nOf : Ω → Fin N) (UOf : Ω → Operator N) (ρ_trunc : Operator N)
    (hU : ∀ o, UOf o ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hunbiased : ∑ o, p.prob o • pnrSnapshot N r A (nOf o) (UOf o) = ρ_trunc)
    (hρ : ‖ρ_trunc‖ ≤ 1)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : pnrSampleBudgetGeneral N A r ε δ ≤ (T : ℝ)) :
    let S := fun o => pnrSnapshot N r A (nOf o) (UOf o)
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ_trunc‖ ≤ ε) := by
  intro S
  have hN0 : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hA1 : 1 ≤ A := by nlinarith
  have h1m : 0 < 1 - |r| := by linarith
  have h1p : 0 < 1 + |r| := by linarith [abs_nonneg r]
  have h1sq : 0 < 1 - |r| ^ 2 := by nlinarith [abs_nonneg r]
  have h1sq_le : 1 - |r| ^ 2 ≤ 1 := by nlinarith [sq_nonneg |r|]
  have hratio_ge : 1 ≤ (1 + |r|) / (1 - |r|) := (one_le_div h1m).mpr (by linarith [abs_nonneg r])
  have hpow_ge : 1 ≤ ((1 + |r|) / (1 - |r|)) ^ N := one_le_pow₀ hratio_ge
  let M : ℝ := (4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]
    have h4A : Real.pi ^ 2 * (1 - |r| ^ 2) ≤ 4 * A := by
      have : Real.pi ^ 2 * (1 - |r| ^ 2) ≤ Real.pi ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h1sq_le (sq_nonneg Real.pi)
      linarith
    have hfrac : 1 ≤ 4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2)) :=
      (one_le_div (by positivity)).mpr h4A
    nlinarith
  have hA_le_M : A ≤ (Real.pi ^ 2 / 4) * M := by
    dsimp [M]
    have hfrac : 4 * A / Real.pi ^ 2 ≤ 4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_of_le_one_right (sq_nonneg Real.pi) h1sq_le
    have h1 : 4 * A / Real.pi ^ 2 ≤ (4 * A / (Real.pi ^ 2 * (1 - |r| ^ 2))) * ((1 + |r|) / (1 - |r|)) ^ N :=
      hfrac.trans (le_mul_of_one_le_right (by positivity) hpow_ge)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 4)
    have hcancel : Real.pi ^ 2 / 4 * (4 * A / Real.pi ^ 2) = A := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hM_sq : M ^ 2 = pnrVarianceBound A r N := by
    dsimp [M]
    unfold pnrVarianceBound
    rw [mul_pow, ← pow_mul, mul_comm N 2]
    field_simp [Real.pi_pos.ne', h1sq.ne']
    ring
  have hR_eq : pnrRangeBound A r N = M + A := pnrRangeBound_eq hr N
  have hR_le : pnrRangeBound A r N ≤ 5 * M := by
    rw [hR_eq]
    have hpi_sq : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith
    nlinarith
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith
  have hdom : pnrVarianceBound A r N + pnrRangeBound A r N * ε / 3 ≤
      (N : ℝ) ^ 2 * pnrVarianceBound A r N := by
    have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hRε : pnrRangeBound A r N * ε / 3 ≤ 5 * M ^ 2 / 3 := by nlinarith
    rw [← hM_sq]
    nlinarith
  have hR : 0 < pnrRangeBound A r N := by rw [hR_eq]; positivity
  have hν : 0 < pnrVarianceBound A r N := by rw [← hM_sq]; positivity
  have hS : ∀ o, (S o).IsHermitian := fun o => pnrSnapshot_isHermitian N r A (nOf o) (UOf o)
  have hrange : ∀ o, ‖S o - ρ_trunc‖ ≤ pnrRangeBound A r N := fun o =>
    pnr_range_bound_eqA2 hr hA1 (nOf o) (UOf o) ρ_trunc (hU o) hρ
  have hvar : finiteMatrixSecond p (fun o => S o - ρ_trunc) ≤ pnrVarianceBound A r N • (1 : Operator N) := by
    have h1 := centered_second_moment_le_uncentered_norm p S hS
    rw [hunbiased] at h1
    have h2 : ‖finiteMatrixSecond p S‖ ≤ pnrVarianceBound A r N :=
      pnr_variance_bound_eqA4 (A := A) p hr (by linarith) nOf UOf hU
    exact h1.trans (smul_le_smul_of_nonneg_right h2 (show (0 : Operator N) ≤ 1 from zero_le_one))
  have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) + Real.log (1 / δ) := by
    have h1 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    linarith
  have hbudget_eq :
      2 * ((N : ℝ) ^ 2 * pnrVarianceBound A r N) / ε ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) = pnrSampleBudgetGeneral N A r ε δ := by
    unfold pnrVarianceBound pnrSampleBudgetGeneral
    field_simp [Real.pi_pos.ne', h1sq.ne', hε.ne']
    ring
  have hT_sharp :
      2 * (pnrVarianceBound A r N + pnrRangeBound A r N * ε / 3) / ε ^ 2 *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ) := by
    refine le_trans ?_ hT
    rw [← hbudget_eq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdom (by norm_num))
        (sq_nonneg ε))
      hlog_nonneg
  exact lemma_II_1_opNorm_sharp hN0 p S ρ_trunc hS hunbiased hR hν hε hδ hrange hvar T hT_pos hT_sharp

/-- Printed Eq. (24) photon-parity (`r = 0`) sample-complexity guarantee:
for `N ≥ 2` and `π² / 4 ≤ A` (in particular `A = 4 π N`),
`T ≥ (32 N² A² / (π⁴ ε²)) (log(2N) + log(1/δ))` guarantees `Pr(‖σ_T - ρ_trunc‖_∞ ≤ ε) ≥ 1 - δ`. -/
theorem pnr_parity_eq24_printed {N : ℕ} (hN : 2 ≤ N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) {A ε δ : ℝ} (hA : Real.pi ^ 2 / 4 ≤ A)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (nOf : Ω → Fin N) (UOf : Ω → Operator N) (ρ_trunc : Operator N)
    (hU : ∀ o, UOf o ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hunbiased : ∑ o, p.prob o • pnrSnapshot N 0 A (nOf o) (UOf o) = ρ_trunc)
    (hρ : ‖ρ_trunc‖ ≤ 1)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : pnrSampleBudgetParityEq24 N A ε δ ≤ (T : ℝ)) :
    let S := fun o => pnrSnapshot N 0 A (nOf o) (UOf o)
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ_trunc‖ ≤ ε) := by
  rw [← pnrSampleBudgetGeneral_zero] at hT
  exact pnr_general_eqA5_printed hN p (by norm_num : |(0 : ℝ)| < 1) hA hε hε1 hδ hδ1
    nOf UOf ρ_trunc hU hunbiased hρ T hT_pos hT

/-- Specialization to the disk truncation area `A = 4 π N` (p. 6, `α_max² = N`):
`T ≥ (512 N⁴ / (π² ε²)) (log(2N) + log(1/δ))` suffices for photon-parity `r = 0` shadows. -/
theorem pnr_parity_disk_area_bound {N : ℕ} (hN : 2 ≤ N) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (nOf : Ω → Fin N) (UOf : Ω → Operator N) (ρ_trunc : Operator N)
    (hU : ∀ o, UOf o ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hunbiased : ∑ o, p.prob o • pnrSnapshot N 0 (4 * Real.pi * (N : ℝ)) (nOf o) (UOf o) = ρ_trunc)
    (hρ : ‖ρ_trunc‖ ≤ 1)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 512 * (N : ℝ) ^ 4 / (Real.pi ^ 2 * ε ^ 2) *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) ≤ (T : ℝ)) :
    let S := fun o => pnrSnapshot N 0 (4 * Real.pi * (N : ℝ)) (nOf o) (UOf o)
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ_trunc‖ ≤ ε) := by
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hA : Real.pi ^ 2 / 4 ≤ 4 * Real.pi * (N : ℝ) := by nlinarith [Real.pi_pos]
  have hbudget : pnrSampleBudgetParityEq24 N (4 * Real.pi * (N : ℝ)) ε δ =
      512 * (N : ℝ) ^ 4 / (Real.pi ^ 2 * ε ^ 2) *
        (Real.log (2 * (N : ℝ)) + Real.log (1 / δ)) := by
    unfold pnrSampleBudgetParityEq24
    field_simp [Real.pi_pos.ne', hε.ne']
    ring
  rw [← hbudget] at hT
  exact pnr_parity_eq24_printed hN p hA hε hε1 hδ hδ1 nOf UOf ρ_trunc hU hunbiased hρ T hT_pos hT

/-! ### Part 4: Asymptotic `O(N⁴ log N)`, exponential divergence (`r ≠ 0`), and heterodyne singularity -/

/-- Exact `O(N⁴ log N)` asymptotic scaling of the `r = 0` PNR/parity sample budget with `A = a N`:
`pnrSampleBudgetEqA5 N a 0 ε δ / (N⁴ log N) → 32 a² / (π⁴ ε²)` as `N → ∞`. -/
theorem pnr_parity_asymptotic_N4_logN {a ε δ : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ =>
        pnrSampleBudgetEqA5 N a 0 ε δ / ((N : ℝ) ^ 4 * Real.log (N : ℝ)))
      atTop (nhds (32 * a ^ 2 / (Real.pi ^ 4 * ε ^ 2))) := by
  have hinv_log : Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hfactor :
      Tendsto
        (fun N : ℕ => 1 + (Real.log 2 + Real.log (1 / δ)) * (Real.log (N : ℝ))⁻¹)
        atTop (nhds 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add
      (hinv_log.const_mul (Real.log 2 + Real.log (1 / δ)))
    simpa using h
  have hlim :
      Tendsto
        (fun N : ℕ =>
          (32 * a ^ 2 / (Real.pi ^ 4 * ε ^ 2)) *
            (1 + (Real.log 2 + Real.log (1 / δ)) * (Real.log (N : ℝ))⁻¹))
        atTop (nhds (32 * a ^ 2 / (Real.pi ^ 4 * ε ^ 2))) := by
    simpa using hfactor.const_mul (32 * a ^ 2 / (Real.pi ^ 4 * ε ^ 2))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold pnrSampleBudgetEqA5
  rw [Real.log_mul (by norm_num) hNpos.ne']
  simp only [abs_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, one_pow,
    div_one, mul_one]
  field_simp [hNpos.ne', hlogN_pos.ne', Real.pi_pos.ne', hε.ne']
  ring

/-- The `r = 0` PNR/parity `O(N⁴ log N)` upper bound asymptotically beats the `O(N^(13/3) log N)`
homodyne upper bound (p. 6 remark): their ratio decays as `O(N^(-1/3)) → 0` as `N → ∞`. -/
theorem pnr_beats_homodyne_asymptotically {a C₁ ε δ : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    Tendsto
      (fun N : ℕ =>
        pnrSampleBudgetEqA5 N a 0 ε δ / homodyneSampleBudgetPrinted N C₁ ε δ)
      atTop (nhds 0) := by
  have hpow : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (nhds 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      |>.inv_tendsto_atTop
  have hlim :
      Tendsto
        (fun N : ℕ => (16 * a ^ 2 / (Real.pi ^ 4 * C₁)) * ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
        atTop (nhds 0) := by
    simpa using hpow.const_mul (16 * a ^ 2 / (Real.pi ^ 4 * C₁))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (1 / δ) + Real.log (2 * (N : ℝ)) := by
    have h1 : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).mpr hδ1)
    have h2 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith)
    linarith
  have hpow_split : (N : ℝ) ^ ((13 : ℝ) / 3) = (N : ℝ) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_add hNpos]
    norm_num
  unfold pnrSampleBudgetEqA5 homodyneSampleBudgetPrinted
  rw [hpow_split, add_comm (Real.log (2 * (N : ℝ))) (Real.log (1 / δ))]
  simp only [abs_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, one_pow,
    div_one, mul_one]
  set L : ℝ := Real.log (1 / δ) + Real.log (2 * (N : ℝ))
  have hL : L ≠ 0 := hlog_pos.ne'
  field_simp [hNpos.ne', hL, Real.pi_pos.ne', hC₁.ne', hε.ne',
    (Real.rpow_pos_of_pos hNpos _).ne']
  ring

/-- Super-polynomial / exponential divergence for every `0 < |r| < 1` (Appendix A Eq. (A5)):
for any polynomial degree `k`, `N^k / ((1 + |r|) / (1 - |r|))^(2 N) → 0` as `N → ∞`. -/
theorem pnr_exponential_divergence_nonzero_r {r : ℝ} (hr0 : r ≠ 0) (hr1 : |r| < 1) (k : ℕ) :
    Tendsto
      (fun N : ℕ => (N : ℝ) ^ k / ((1 + |r|) / (1 - |r|)) ^ (2 * N))
      atTop (nhds 0) := by
  have habs_pos : 0 < |r| := abs_pos.mpr hr0
  have h1m : 0 < 1 - |r| := by linarith
  let b : ℝ := ((1 + |r|) / (1 - |r|)) ^ 2
  have hb : 1 < b := by
    dsimp [b]
    have hgt : 1 < (1 + |r|) / (1 - |r|) := (one_lt_div h1m).mpr (by linarith)
    nlinarith
  have h := tendsto_pow_const_div_const_pow_of_one_lt k hb
  refine h.congr fun N => ?_
  dsimp [b]
  rw [← pow_mul]

/-- Heterodyne endpoint singularity (`r → -1⁺`, p. 6 lines 680–692): for every Fock level `n`,
`|λ_r^{(n)}|` grows beyond any finite threshold as `r → -1⁺`. -/
theorem heterodyne_endpoint_divergence (n : ℕ) (M : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, -1 < r → r < -1 + η → M < |pnrEigenvalue r n| := by
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right M 1)
  let η : ℝ := min 1 (1 / (Real.pi * B))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η, hη, fun r hr1 hr2 => ?_⟩
  have hlt1 : r < 0 := by
    have : η ≤ 1 := min_le_left _ _
    linarith
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨hr1, by linarith⟩
  have h1p : 0 < 1 + r := by linarith
  have h1m : 0 < 1 - r := by linarith
  have hratio_ge : 1 ≤ (1 - r) / (1 + r) := (one_le_div h1p).mpr (by linarith)
  have hpow_ge : 1 ≤ ((1 - r) / (1 + r)) ^ n := one_le_pow₀ hratio_ge
  have h1p_lt : 1 + r < 1 / (Real.pi * B) := by
    have : η ≤ 1 / (Real.pi * B) := min_le_right _ _
    linarith
  have hpref : 2 * B < 2 / (Real.pi * (1 + r)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul : Real.pi * B * (1 + r) < 1 := by
      have := mul_lt_mul_of_pos_left h1p_lt (by positivity : 0 < Real.pi * B)
      rwa [mul_one_div_cancel (by positivity : Real.pi * B ≠ 0)] at this
    linarith
  rw [pnrEigenvalue_abs hr_abs n]
  have hle : 2 / (Real.pi * (1 + r)) ≤ (2 / (Real.pi * (1 + r))) * ((1 - r) / (1 + r)) ^ n :=
    le_mul_of_one_le_right (by positivity) hpow_ge
  have hMB : M ≤ B := le_max_left M 1
  linarith

/-- Explicit separation of statistical estimation error from phase-space / Fock truncation bias
(p. 6 & `c002`): if `‖ρ_trunc - ρ_target‖ ≤ η` and the statistical shadow error is at most `ε`
with probability `≥ 1 - δ`, then total error is at most `ε + η` with probability `≥ 1 - δ`. -/
theorem truncation_and_statistical_triangle {N : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator N) (ρ_trunc ρ_target : Operator N)
    {T : ℕ} {ε η δ : ℝ}
    (hbias : ‖ρ_trunc - ρ_target‖ ≤ η)
    (hstat : 1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ_trunc‖ ≤ ε)) :
    1 - δ ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ_target‖ ≤ ε + η) := by
  refine hstat.trans (probEvent_mono p fun z hz => ?_)
  have hsplit : shadowAverage S z - ρ_target =
      (shadowAverage S z - ρ_trunc) + (ρ_trunc - ρ_target) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hz hbias)

end

end QatlibClassicalShadows.Papers.CvShadowPrec22.PNRAndParityShadows
