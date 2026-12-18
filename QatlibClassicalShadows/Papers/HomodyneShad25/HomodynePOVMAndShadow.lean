/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HomodyneShad25.VacuumBins
public import QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
public import QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrete Homodyne POVM, Hermite–Gaussian Integrals, and Classical Shadows

Formalizes §§II–III (pp. 2–4, Eqs. (1)–(17)) of [HomodyneShad25] (`2512.13146v1`, Yang, Sun, and
Zhou, *Practical Homodyne Shadow Estimation*), covering claims `c005` and `c001` plus machine-checked
Erratum `e004` (and interfacing directly with the preserved `VacuumBins` module and `e001`):

1. **Physicist's Hermite polynomials and exact Gaussian orthogonality (`c005`, `c001`)**:
   - Defines `physHermite n : Polynomial ℝ` (`H_0 = 1`, `H_1 = 2x`,
     `H_{n+2} = 2x H_{n+1} - 2(n+1) H_n`), proves degree `n`, leading coefficient `2^n`,
     parity `H_n(-x) = (-1)^n H_n(x)`, derivative `H_{n+1}' = 2(n+1) H_n`, Rodrigues-type
     derivative `d/dx (H_n(x) e^{-x²}) = -H_{n+1}(x) e^{-x²}`, integrability of `P(x) e^{-x²}`
     for every real polynomial `P`, and exact full-line orthogonality & normalization
     `∫_ℝ H_m(x) H_n(x) e^{-x²} dx = δ_{m,n} 2^n n! √π`.
2. **Quadrature bins, Fock-basis Hermite–Gaussian effects, and `c005` vacuum & full-line laws**:
   - Defines Fock wavefunctions `fockWavefn n x` (Eq. (7)), bin integrals `homodyneIntegral S m n`
     (Eq. (8)), full real-line partitions `RealLinePartition M`, and phase-normalized POVM
     elements `homodyneEffect nmax N S k` (Eqs. (1)–(2), (4), (8)).
   - Bridges directly to `Qatlib.Papers.HomodyneShad25.VacuumBins` (`homodyneIntegral_Ico_vacuum`,
     `homodyneEffect_vacuum_phase_indep`, `homodyneEffect_vacuum_lt_one`) and proves exact
     positive semidefiniteness and full real-line POVM normalization
     `∑_{i : Fin M} Π_{i,k} = (1/N) I` and `∑_{i,k} Π_{i,k} = I` (`homodynePOVM`).
3. **Weighted frame map `C_E`, unbiased shadow snapshots, shadow norm, and Erratum `e004` (`c001`)**:
   - Reuses `frame`, `weightedFrameInverse`, `weightedDual`, `povmRecordLaw`, and `varOp` to
     establish Eqs. (9)–(15): invertibility of `C_E` from informational completeness, unbiased
     state snapshots `ρ̂_{i,k} = C_E⁻¹(Π_{i,k} / w_i)`, unbiased observable estimation `E[X̂] = ⟨X⟩`,
     and the shadow-norm variance bound `var(X̂) ≤ ‖X‖_E = λ_max(X̃)`.
   - **Erratum `e004`**: `erratum_e004_bernstein_missing_range` refutes the printed Bernstein bounds
     Eqs. (16)–(17) (`2 exp(-T ε² / (2 (‖X‖_E + 2ε/3)))`), which omit the single-shot range factor
     `R = max |X̂ - ⟨X⟩|` from the linear denominator `R ε / 3`.
   - Delivers repaired bounded-snapshot Bernstein (`repaired_homodyne_bernstein_tail`, via
     `matrix_bernstein_tail_sample_average` at `d = 1`), range-free Chebyshev
     (`homodyne_chebyshev_sample_guarantee`), and shared-record median-of-means
     (`homodyne_medianOfMeans_sample_guarantee`).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Topology Polynomial
open scoped BigOperators InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.HomodyneShad25.VacuumBins
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
open QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode

namespace QatlibClassicalShadows.Papers.HomodyneShad25.HomodynePOVMAndShadow

/-! ## Section 1: Physicist's Hermite Polynomials and Exact Gaussian Orthogonality -/

/-- Physicist's Hermite polynomials `H_n(x)` satisfying `H_0 = 1`, `H_1 = 2x`, and
`H_{n+2}(x) = 2x H_{n+1}(x) - 2(n+1) H_n(x)`. -/
def physHermite : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C 2 * X
  | n + 2 => C 2 * X * physHermite (n + 1) - C (2 * (n + 1 : ℝ)) * physHermite n

@[simp] theorem physHermite_zero : physHermite 0 = 1 := rfl
@[simp] theorem physHermite_one : physHermite 1 = C 2 * X := rfl

theorem physHermite_succ_succ (n : ℕ) :
    physHermite (n + 2) = C 2 * X * physHermite (n + 1) - C (2 * (n + 1 : ℝ)) * physHermite n :=
  rfl

/-- Strong induction helper: degree and leading coefficient of `physHermite n`. -/
theorem physHermite_deg_lead (n : ℕ) :
    (physHermite n).natDegree = n ∧ (physHermite n).leadingCoeff = (2 : ℝ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp [physHermite]
    | 1 =>
      have hd : (C (2 : ℝ) * X).natDegree = 1 := by
        rw [natDegree_C_mul_X 2 (by norm_num)]
      have hl : (C (2 : ℝ) * X).leadingCoeff = 2 := by
        rw [leadingCoeff_C_mul_X]
      exact ⟨hd, by simp⟩
    | k + 2 =>
      rcases ih (k + 1) (by omega) with ⟨hd1, hl1⟩
      rcases ih k (by omega) with ⟨hd0, hl0⟩
      have h1ne : physHermite (k + 1) ≠ 0 := by
        intro h; rw [h, leadingCoeff_zero] at hl1
        have : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        linarith
      have h2X : (C (2 : ℝ) * X).natDegree = 1 := natDegree_C_mul_X 2 (by norm_num)
      have h2Xne : C (2 : ℝ) * X ≠ 0 := by
        intro h
        have := congrArg (fun p => p.coeff 1) h
        simp at this
      have hA_deg : (C (2 : ℝ) * X * physHermite (k + 1)).natDegree = k + 2 := by
        rw [natDegree_mul h2Xne h1ne, h2X, hd1]; omega
      have hA_lead : (C (2 : ℝ) * X * physHermite (k + 1)).leadingCoeff = (2 : ℝ) ^ (k + 2) := by
        rw [leadingCoeff_mul, leadingCoeff_C_mul_X, hl1]; ring
      have hB_deg : (C (2 * (k + 1 : ℝ)) * physHermite k).natDegree ≤ k := by
        calc (C (2 * (k + 1 : ℝ)) * physHermite k).natDegree
            ≤ (C (2 * (k + 1 : ℝ))).natDegree + (physHermite k).natDegree := natDegree_mul_le
          _ = k := by rw [natDegree_C, zero_add, hd0]
      have hlt : (C (2 * (k + 1 : ℝ)) * physHermite k).natDegree <
          (C (2 : ℝ) * X * physHermite (k + 1)).natDegree := by omega
      rw [physHermite_succ_succ]
      constructor
      · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hA_deg]
      · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), hA_lead]

theorem physHermite_natDegree (n : ℕ) : (physHermite n).natDegree = n :=
  (physHermite_deg_lead n).1

theorem physHermite_leadingCoeff (n : ℕ) : (physHermite n).leadingCoeff = (2 : ℝ) ^ n :=
  (physHermite_deg_lead n).2

theorem physHermite_ne_zero (n : ℕ) : physHermite n ≠ 0 := by
  intro h
  have hl := physHermite_leadingCoeff n
  rw [h, leadingCoeff_zero] at hl
  have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  linarith

/-- Parity symmetry of physicist's Hermite polynomials: `H_n(-x) = (-1)^n H_n(x)`. -/
theorem physHermite_parity (n : ℕ) (x : ℝ) :
    (physHermite n).eval (-x) = (-1 : ℝ) ^ n * (physHermite n).eval x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [physHermite]
    | 1 => simp [physHermite]
    | k + 2 =>
      rw [physHermite_succ_succ]
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Derivative identity `H_{n+1}' = 2(n+1) H_n` for physicist's Hermite polynomials. -/
theorem physHermite_derivative (n : ℕ) :
    Polynomial.derivative (physHermite (n + 1)) = C (2 * (n + 1 : ℝ)) * physHermite n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp [physHermite]
    | k + 1 =>
      rw [physHermite_succ_succ]
      simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one]
      rw [ih k (by omega)]
      have hrec : C (2 : ℝ) * X * (C (2 * (k + 1 : ℝ)) * physHermite k) -
          C (2 * (k + 1 : ℝ)) * Polynomial.derivative (physHermite k) =
          C (2 * (k + 1 : ℝ)) * physHermite (k + 1) := by
        match k with
        | 0 =>
          simp [physHermite]
          ring
        | j + 1 =>
          rw [ih j (by omega)]
          have hstep := physHermite_succ_succ j
          calc C (2 : ℝ) * X * (C (2 * ((j + 1 : ℕ) + 1 : ℝ)) * physHermite (j + 1)) -
                C (2 * ((j + 1 : ℕ) + 1 : ℝ)) * (C (2 * ((j : ℕ) + 1 : ℝ)) * physHermite j)
              = C (2 * ((j + 1 : ℕ) + 1 : ℝ)) *
                  (C (2 : ℝ) * X * physHermite (j + 1) - C (2 * ((j : ℕ) + 1 : ℝ)) * physHermite j) := by
                ring
            _ = C (2 * ((j + 1 : ℕ) + 1 : ℝ)) * physHermite (j + 2) := by rw [← hstep]
      have hcast2 : C (2 : ℝ) * physHermite (k + 1) +
          C (2 * (k + 1 : ℝ)) * physHermite (k + 1) =
          C (2 * ((k + 1 : ℕ) + 1 : ℝ)) * physHermite (k + 1) := by
        rw [← add_mul, ← map_add]
        congr 2; push_cast; ring
      calc C (2 : ℝ) * physHermite (k + 1) +
            C (2 : ℝ) * X * (C (2 * (k + 1 : ℝ)) * physHermite k) -
            C (2 * (k + 1 : ℝ)) * Polynomial.derivative (physHermite k)
          = C (2 : ℝ) * physHermite (k + 1) +
              (C (2 : ℝ) * X * (C (2 * (k + 1 : ℝ)) * physHermite k) -
                C (2 * (k + 1 : ℝ)) * Polynomial.derivative (physHermite k)) := by ring
        _ = C (2 : ℝ) * physHermite (k + 1) +
              C (2 * (k + 1 : ℝ)) * physHermite (k + 1) := by rw [hrec]
        _ = C (2 * ((k + 1 : ℕ) + 1 : ℝ)) * physHermite (k + 1) := hcast2

/-- Rodrigues lowering identity: `d/dx [H_n(x) e^{-x²}] = -H_{n+1}(x) e^{-x²}`. -/
theorem hasDerivAt_physHermite_mul_gaussian (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (physHermite n).eval y * Real.exp (-(y ^ 2)))
      (-((physHermite (n + 1)).eval x) * Real.exp (-(x ^ 2))) x := by
  have hd_poly : HasDerivAt (fun y => (physHermite n).eval y)
      ((Polynomial.derivative (physHermite n)).eval x) x :=
    (physHermite n).hasDerivAt x
  have hd_exp : HasDerivAt (fun y => Real.exp (-(y ^ 2)))
      (Real.exp (-(x ^ 2)) * (-2 * x)) x := by
    have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).neg
    have h1 : -(2 * x ^ (2 - 1)) = -2 * x := by ring
    rw [h1] at hsq
    exact hsq.exp
  have hmul := hd_poly.mul hd_exp
  convert hmul using 1
  match n with
  | 0 =>
    simp [physHermite]
    ring
  | k + 1 =>
    rw [physHermite_derivative k, physHermite_succ_succ k]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    ring

/-- Every monomial times `e^{-x²}` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_pow_mul_gaussian (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2))) := by
  have hkgt : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdom : Integrable (fun x : ℝ => |x| ^ (k : ℝ) * Real.exp (-(x ^ 2))) := by
    have hpos : IntegrableOn (fun x : ℝ => x ^ (k : ℝ) * Real.exp (-(x ^ 2))) (Ioi 0) := by
      simpa only [neg_mul, one_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := (k : ℝ)) hkgt)
    rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, ?_⟩
    · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      simp only [Function.comp_def, neg_sq, neg_preimage, neg_Iio, neg_zero, abs_neg]
      refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
    · refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_pow 2).neg)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_pos _).le,
      Real.rpow_natCast]

/-- Every polynomial times `e^{-x²}` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_poly_mul_gaussian (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x * Real.exp (-(x ^ 2))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ => (p + q).eval x * Real.exp (-(x ^ 2))) =
        (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2)) + q.eval x * Real.exp (-(x ^ 2))) := by
      funext x; simp [add_mul]
    rw [heq]
    exact hp.add hq
  | monomial n a =>
    have heq : (fun x : ℝ => (Polynomial.monomial n a).eval x * Real.exp (-(x ^ 2))) =
        (fun x : ℝ => a * (x ^ n * Real.exp (-(x ^ 2)))) := by
      funext x; simp [Polynomial.eval_monomial, mul_assoc]
    rw [heq]
    exact (integrable_pow_mul_gaussian n).const_mul a

/-- Exact orthogonality and normalization of physicist's Hermite polynomials on `ℝ`:
`∫_ℝ H_m(x) H_n(x) e^{-x²} dx = δ_{m, n} · 2^n · n! · √π`. -/
theorem integral_physHermite_mul_gaussian (m n : ℕ) :
    (∫ x : ℝ, (physHermite m).eval x * (physHermite n).eval x * Real.exp (-(x ^ 2))) =
      if m = n then (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * Real.sqrt Real.pi else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp only [physHermite_zero, eval_one, one_mul, ↓reduceIte, pow_zero, Nat.factorial_zero,
        Nat.cast_one]
      exact gauss_integral
    | succ k =>
      simp only [physHermite_zero, eval_one, mul_one, Nat.succ_ne_zero, ↓reduceIte]
      have h0 : (∫ x : ℝ, -((physHermite (k + 1)).eval x) * Real.exp (-(x ^ 2))) = 0 := by
        exact integral_eq_zero_of_hasDerivAt_of_integrable
          (fun x => hasDerivAt_physHermite_mul_gaussian k x)
          (by
            have := integrable_poly_mul_gaussian (-(physHermite (k + 1)))
            simpa only [eval_neg] using this)
          (integrable_poly_mul_gaussian (physHermite k))
      have hneg : (∫ x : ℝ, -((physHermite (k + 1)).eval x) * Real.exp (-(x ^ 2))) =
          -(∫ x : ℝ, (physHermite (k + 1)).eval x * Real.exp (-(x ^ 2))) := by
        rw [← integral_neg]
        congr 1; funext x; ring
      linarith
  | succ n ih =>
    cases m with
    | zero =>
      simp only [physHermite_zero, eval_one, one_mul, Nat.zero_ne_add_one, ↓reduceIte]
      have h0 : (∫ x : ℝ, -((physHermite (n + 1)).eval x) * Real.exp (-(x ^ 2))) = 0 := by
        exact integral_eq_zero_of_hasDerivAt_of_integrable
          (fun x => hasDerivAt_physHermite_mul_gaussian n x)
          (by
            have := integrable_poly_mul_gaussian (-(physHermite (n + 1)))
            simpa only [eval_neg] using this)
          (integrable_poly_mul_gaussian (physHermite n))
      have hneg : (∫ x : ℝ, -((physHermite (n + 1)).eval x) * Real.exp (-(x ^ 2))) =
          -(∫ x : ℝ, (physHermite (n + 1)).eval x * Real.exp (-(x ^ 2))) := by
        rw [← integral_neg]
        congr 1; funext x; ring
      linarith
    | succ m =>
      have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := fun x => (physHermite (m + 1)).eval x)
        (u' := fun x => (Polynomial.derivative (physHermite (m + 1))).eval x)
        (v := fun x => (physHermite n).eval x * Real.exp (-(x ^ 2)))
        (v' := fun x => -((physHermite (n + 1)).eval x) * Real.exp (-(x ^ 2)))
        (fun x _ => (physHermite (m + 1)).hasDerivAt x)
        (fun x _ => hasDerivAt_physHermite_mul_gaussian n x)
        (by
          have h := integrable_poly_mul_gaussian (-(physHermite (m + 1) * physHermite (n + 1)))
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [eval_neg, eval_mul, Pi.mul_apply]; ring)
        (by
          have h := integrable_poly_mul_gaussian (Polynomial.derivative (physHermite (m + 1)) * physHermite n)
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [eval_mul, Pi.mul_apply]; ring)
        (by
          have h := integrable_poly_mul_gaussian (physHermite (m + 1) * physHermite n)
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [eval_mul, Pi.mul_apply]; ring)
      have hLHS : (∫ x : ℝ, (physHermite (m + 1)).eval x *
            (-((physHermite (n + 1)).eval x) * Real.exp (-(x ^ 2)))) =
          -(∫ x : ℝ, (physHermite (m + 1)).eval x * (physHermite (n + 1)).eval x *
            Real.exp (-(x ^ 2))) := by
        rw [← integral_neg]
        congr 1; funext x; ring
      have hRHS : (∫ x : ℝ, (Polynomial.derivative (physHermite (m + 1))).eval x *
            ((physHermite n).eval x * Real.exp (-(x ^ 2)))) =
          (2 * (m + 1 : ℝ)) *
            ∫ x : ℝ, (physHermite m).eval x * (physHermite n).eval x * Real.exp (-(x ^ 2)) := by
        rw [physHermite_derivative m, ← integral_const_mul]
        congr 1; funext x
        simp only [eval_mul, eval_C]
        ring
      rw [hLHS, hRHS, ih m] at hibp
      have hval : (∫ x : ℝ, (physHermite (m + 1)).eval x * (physHermite (n + 1)).eval x *
          Real.exp (-(x ^ 2))) =
          (2 * (m + 1 : ℝ)) *
            (if m = n then (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * Real.sqrt Real.pi else 0) := by
        linarith
      rw [hval]
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      · simp [hmn]

/-! ## Section 2: Quadrature Bins, Fock Wavefunctions, and Full-Line POVM Normalization (`c005`) -/

/-- Normalization factor `1 / √(2^n n! √π)` of the `n`-th Fock quadrature wavefunction (Eq. (7)). -/
def hermiteNormConst (n : ℕ) : ℝ :=
  1 / Real.sqrt ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * Real.sqrt Real.pi)

theorem hermiteNormConst_pos (n : ℕ) : 0 < hermiteNormConst n := by
  unfold hermiteNormConst
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpi : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact div_pos one_pos (Real.sqrt_pos.mpr (by positivity))

/-- Real envelope of the `n`-th Fock quadrature wavefunction (Eq. (7), `ψ_n(x_θ) = e^{i n θ} fockWavefn n x`). -/
def fockWavefn (n : ℕ) (x : ℝ) : ℝ :=
  hermiteNormConst n * (physHermite n).eval x * Real.exp (-(x ^ 2) / 2)

theorem fockWavefn_mul_eq (m n : ℕ) (x : ℝ) :
    fockWavefn m x * fockWavefn n x =
      (hermiteNormConst m * hermiteNormConst n) *
        ((physHermite m).eval x * (physHermite n).eval x * Real.exp (-(x ^ 2))) := by
  unfold fockWavefn
  have hexp : Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) = Real.exp (-(x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc hermiteNormConst m * (physHermite m).eval x * Real.exp (-(x ^ 2) / 2) *
        (hermiteNormConst n * (physHermite n).eval x * Real.exp (-(x ^ 2) / 2))
      = (hermiteNormConst m * hermiteNormConst n) *
        ((physHermite m).eval x * (physHermite n).eval x *
          (Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2))) := by ring
    _ = _ := by rw [hexp]

theorem integrable_fockWavefn_mul (m n : ℕ) :
    Integrable (fun x : ℝ => fockWavefn m x * fockWavefn n x) := by
  simp_rw [fockWavefn_mul_eq]
  have h := integrable_poly_mul_gaussian (physHermite m * physHermite n)
  refine (h.const_mul (hermiteNormConst m * hermiteNormConst n)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp [eval_mul]

/-- Hermite–Gaussian integral over a measurable quadrature bin `S ⊆ ℝ` (Eq. (8) / Eq. (25)):
`H_S^{(m,n)} = ∫_{x ∈ S} ψ_m(x) ψ_n(x) dx`. -/
def homodyneIntegral (S : Set ℝ) (m n : ℕ) : ℝ :=
  ∫ x in S, fockWavefn m x * fockWavefn n x

theorem homodyneIntegral_symm (S : Set ℝ) (m n : ℕ) :
    homodyneIntegral S m n = homodyneIntegral S n m := by
  unfold homodyneIntegral
  congr 1; funext x; ring

/-- Full-line orthonormality: `H_ℝ^{(m, n)} = δ_{m, n}`. -/
theorem homodyneIntegral_univ (m n : ℕ) :
    homodyneIntegral Set.univ m n = if m = n then 1 else 0 := by
  unfold homodyneIntegral
  rw [setIntegral_univ]
  simp_rw [fockWavefn_mul_eq]
  rw [integral_const_mul, integral_physHermite_mul_gaussian m n]
  by_cases h : m = n
  · subst h
    simp only [↓reduceIte, hermiteNormConst]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.sqrt Real.pi := by
      have hf : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hp : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    rw [one_div, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [h]

/-- Exact vacuum bridge (`c005`): on any half-open bin `[a, b)`, `homodyneIntegral (Ico a b) 0 0`
equals `VacuumBins.vacuumBinMass a b = (1/√π) ∫_a^b e^{-x²} dx`. -/
theorem homodyneIntegral_Ico_vacuum {a b : ℝ} (hab : a ≤ b) :
    homodyneIntegral (Set.Ico a b) 0 0 = vacuumBinMass a b := by
  rw [bin_eq_halfopen hab]
  unfold homodyneIntegral vacuumGaussian
  simp_rw [fockWavefn_mul_eq, physHermite_zero, eval_one, one_mul]
  rw [integral_const_mul]
  have hc : hermiteNormConst 0 * hermiteNormConst 0 = (Real.sqrt Real.pi)⁻¹ := by
    unfold hermiteNormConst
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_div, ← mul_inv]
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)]
  rw [hc, div_eq_inv_mul]

/-- Every vacuum bin mass is nonnegative (`c005`). -/
theorem homodyneIntegral_vacuum_nonneg (S : Set ℝ) :
    0 ≤ homodyneIntegral S 0 0 := by
  unfold homodyneIntegral
  refine setIntegral_nonneg_of_ae ?_
  exact Filter.Eventually.of_forall fun x => mul_self_nonneg (fockWavefn 0 x)

/-- Every bounded half-open vacuum bin mass is strictly less than `1` (`c005`). -/
theorem homodyneIntegral_Ico_vacuum_lt_one {a b : ℝ} (hab : a ≤ b) :
    homodyneIntegral (Set.Ico a b) 0 0 < 1 := by
  rw [homodyneIntegral_Ico_vacuum hab]
  exact window_mass_lt hab

/-- A full partition of the real line `ℝ` into `M ≥ 1` disjoint measurable bins
`(-∞, c_0), [c_0, c_1), ..., [c_{M-2}, +∞)` (or `ℝ` itself when `M = 1`), resolving the
finite-window tail deficit documented in `e001` (`c005`, `c001`). -/
structure RealLinePartition (M : ℕ) where
  pos : 0 < M
  cut : Fin (M - 1) → ℝ
  mono : Monotone cut

/-- The `i`-th bin of a `RealLinePartition M`. -/
def RealLinePartition.bin {M : ℕ} (P : RealLinePartition M) (i : Fin M) : Set ℝ :=
  if h0 : i.1 = 0 then
    if h1 : 1 < M then Set.Iio (P.cut ⟨0, by omega⟩) else Set.univ
  else if hlast : i.1 + 1 = M then
    Set.Ici (P.cut ⟨i.1 - 1, by omega⟩)
  else
    Set.Ico (P.cut ⟨i.1 - 1, by omega⟩) (P.cut ⟨i.1, by omega⟩)

theorem RealLinePartition.bin_measurable {M : ℕ} (P : RealLinePartition M) (i : Fin M) :
    MeasurableSet (P.bin i) := by
  unfold RealLinePartition.bin
  split_ifs
  · exact measurableSet_Iio
  · exact MeasurableSet.univ
  · exact measurableSet_Ici
  · exact measurableSet_Ico

theorem RealLinePartition.bin_pairwiseDisjoint {M : ℕ} (P : RealLinePartition M) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint P.bin := by
  intro i _ j _ hij
  change Disjoint (P.bin i) (P.bin j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hcase : ∀ (a b : Fin M), a.1 < b.1 → x ∈ P.bin a → x ∈ P.bin b → False := by
    intro a b hab hxa hxb
    have hM1 : 1 < M := by omega
    have hlt_a : x < P.cut ⟨a.1, by omega⟩ := by
      unfold RealLinePartition.bin at hxa
      by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceDIte, hM1] at hxa
        simpa [ha0] using hxa
      · have halast : a.1 + 1 ≠ M := by omega
        simp only [ha0, ↓reduceDIte, halast] at hxa
        exact hxa.2
    have hge_b : P.cut ⟨b.1 - 1, by omega⟩ ≤ x := by
      unfold RealLinePartition.bin at hxb
      have hb0 : b.1 ≠ 0 := by omega
      simp only [hb0, ↓reduceDIte] at hxb
      by_cases hblast : b.1 + 1 = M
      · simp only [hblast, ↓reduceDIte] at hxb
        exact hxb
      · simp only [hblast, ↓reduceDIte] at hxb
        exact hxb.1
    have hmono : P.cut ⟨a.1, by omega⟩ ≤ P.cut ⟨b.1 - 1, by omega⟩ :=
      P.mono (show (⟨a.1, by omega⟩ : Fin (M - 1)) ≤ ⟨b.1 - 1, by omega⟩ by
        change a.1 ≤ b.1 - 1; omega)
    linarith
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hcase i j hlt hxi hxj
  · exact hcase j i hgt hxj hxi

theorem RealLinePartition.iUnion_bin_eq_univ {M : ℕ} (P : RealLinePartition M) :
    (⋃ i : Fin M, P.bin i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hM1 : 1 < M
  · by_cases hlt0 : x < P.cut ⟨0, by omega⟩
    · refine ⟨⟨0, P.pos⟩, ?_⟩
      unfold RealLinePartition.bin
      simp [hM1, hlt0]
    · -- Let S = {k : Fin (M - 1) | P.cut k ≤ x}, nonempty since 0 ∈ S
      let S : Finset (Fin (M - 1)) := Finset.univ.filter fun k => P.cut k ≤ x
      have h0mem : (⟨0, by omega⟩ : Fin (M - 1)) ∈ S := by
        simp [S, le_of_not_gt hlt0]
      let k := S.max' ⟨⟨0, by omega⟩, h0mem⟩
      have hk_mem : k ∈ S := Finset.max'_mem S _
      have hk_le : P.cut k ≤ x := (Finset.mem_filter.mp hk_mem).2
      refine ⟨⟨k.1 + 1, by omega⟩, ?_⟩
      unfold RealLinePartition.bin
      have hne0 : k.1 + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      by_cases hlast : k.1 + 1 + 1 = M
      · simp only [hlast, ↓reduceDIte, Set.mem_Ici]
        simpa using hk_le
      · simp only [hlast, ↓reduceDIte, Set.mem_Ico]
        refine ⟨by simpa using hk_le, ?_⟩
        by_contra hge
        have hmem_next : (⟨k.1 + 1, by omega⟩ : Fin (M - 1)) ∈ S := by
          simp [S, le_of_not_gt hge]
        have hle_max : (⟨k.1 + 1, by omega⟩ : Fin (M - 1)) ≤ k :=
          Finset.le_max' S _ hmem_next
        change k.1 + 1 ≤ k.1 at hle_max
        omega
  · refine ⟨⟨0, P.pos⟩, ?_⟩
    unfold RealLinePartition.bin
    simp [hM1]

/-- Exact full-line sum of Hermite–Gaussian integrals over any `RealLinePartition M`:
`∑_{i : Fin M} H_{I_i}^{(m, n)} = δ_{m, n}` (`c005`, `c001`). -/
theorem sum_homodyneIntegral_realLinePartition {M : ℕ} (P : RealLinePartition M) (m n : ℕ) :
    (∑ i : Fin M, homodyneIntegral (P.bin i) m n) = if m = n then 1 else 0 := by
  unfold homodyneIntegral
  rw [← integral_biUnion_finset Finset.univ
    (fun i _ => P.bin_measurable i)
    (fun i _ j _ hij => P.bin_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hij)
    (fun i _ => (integrable_fockWavefn_mul m n).integrableOn)]
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin M)), P.bin i) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using P.iUnion_bin_eq_univ
  rw [hunion]
  exact homodyneIntegral_univ m n

/-- Full real-line vacuum normalization (`c005`): the vacuum bin masses over any full partition of
`ℝ` sum to `1`. -/
theorem sum_vacuum_realLinePartition {M : ℕ} (P : RealLinePartition M) :
    (∑ i : Fin M, homodyneIntegral (P.bin i) 0 0) = 1 := by
  simpa using sum_homodyneIntegral_realLinePartition P 0 0

/-! ## Section 3: Discrete Homodyne POVM Elements (Eqs. (1)–(8)) -/

/-- Discrete uniform local-oscillator phase `θ_k = 2π k / N` (Eq. (1)). -/
def homodyneAngle (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.pi * (k.1 : ℝ) / (N : ℝ)

/-- Phase-normalized Fock-basis discrete homodyne POVM element on cutoff `nmax` (Eqs. (2), (4), (8)
with explicit `1 / N` uniform phase-selection probability):
`(Π_{S, k})_{m, n} = (1 / N) · e^{i (m - n) θ_k} · H_S^{(m, n)}`. -/
def homodyneEffect (nmax N : ℕ) (S : Set ℝ) (k : Fin N) : Operator (nmax + 1) :=
  Matrix.of fun m n =>
    ((1 / (N : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
      (homodyneIntegral S m.1 n.1 : ℂ)

/-- Vacuum `(0, 0)` entry of `homodyneEffect` is independent of phase `k` and equals `(1/N) H_S^{(0,0)}`
(`c005`). -/
theorem homodyneEffect_vacuum_entry (nmax N : ℕ) (S : Set ℝ) (k : Fin N) :
    homodyneEffect nmax N S k ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
      (((1 / (N : ℝ)) * homodyneIntegral S 0 0 : ℝ) : ℂ) := by
  simp [homodyneEffect]

theorem homodyneEffect_isHermitian (nmax N : ℕ) (S : Set ℝ) (k : Fin N) :
    (homodyneEffect nmax N S k).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, homodyneEffect, Matrix.of_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    map_intCast]
  rw [homodyneIntegral_symm S n.1 m.1]
  have hexp :
      Complex.exp (-Complex.I * (((n.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) =
      Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp]

/-- Every discrete homodyne effect `homodyneEffect nmax N S k` is positive semidefinite
(`vᴴ Π_{S,k} v = (1/N) ∫_S |∑_m star(v_m) e^{i m θ_k} ψ_m(x)|² dx ≥ 0`). -/
theorem homodyneEffect_posSemidef (nmax N : ℕ) (S : Set ℝ) (k : Fin N) :
    (homodyneEffect nmax N S k).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨homodyneEffect_isHermitian nmax N S k, fun v => ?_⟩
  have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  let φ : ℝ → ℂ := fun x =>
    ∑ m : Fin (nmax + 1), star (v m) *
      Complex.exp (Complex.I * (m.1 : ℂ) * (homodyneAngle N k : ℂ)) * (fockWavefn m.1 x : ℂ)
  have hquad :
      (star v ⬝ᵥ (homodyneEffect nmax N S k).mulVec v) =
        (((1 / (N : ℝ)) * ∫ x in S, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq (x : ℝ) :
        ((‖φ x‖ ^ 2 : ℝ) : ℂ) =
          ∑ m : Fin (nmax + 1), ∑ n : Fin (nmax + 1),
            star (v m) * v n *
              Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
              ((fockWavefn m.1 x * fockWavefn n.1 x : ℝ) : ℂ) := by
      have h1 : ((‖φ x‖ ^ 2 : ℝ) : ℂ) = φ x * star (φ x) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1]
      simp only [φ, star_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [star_mul', Complex.star_def, starRingEnd_self_apply, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal, Complex.ofReal_mul]
      have hexp :
          Complex.exp (Complex.I * (m.1 : ℂ) * (homodyneAngle N k : ℂ)) *
            Complex.exp (-Complex.I * (n.1 : ℂ) * (homodyneAngle N k : ℂ)) =
          Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [← hexp]
      ring
    have hterm_int (m n : Fin (nmax + 1)) :
        IntegrableOn (fun x : ℝ =>
          star (v m) * v n *
            Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
            ((fockWavefn m.1 x * fockWavefn n.1 x : ℝ) : ℂ)) S :=
      (((integrable_fockWavefn_mul m.1 n.1).integrableOn).ofReal).const_mul _
    have hint_sum :
        (∫ x in S, ((‖φ x‖ ^ 2 : ℝ) : ℂ)) =
          ∑ m : Fin (nmax + 1), ∑ n : Fin (nmax + 1),
            star (v m) * v n *
              Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
              (homodyneIntegral S m.1 n.1 : ℂ) := by
      simp_rw [hnorm_sq]
      rw [integral_finsetSum _ fun m _ =>
        integrable_finsetSum _ fun n _ => hterm_int m n]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ fun n _ => hterm_int m n]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul]
      congr 1
      exact integral_ofReal
    have hofR : ((∫ x in S, ‖φ x‖ ^ 2 : ℝ) : ℂ) = ∫ x in S, ((‖φ x‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [Complex.ofReal_mul, hofR, hint_sum]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, homodyneEffect, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hquad]
  have hnonneg : 0 ≤ (1 / (N : ℝ)) * ∫ x in S, ‖φ x‖ ^ 2 :=
    mul_nonneg hN (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg _))
  exact Complex.zero_le_real.mpr hnonneg

/-- Phase-conditional normalization on a full real-line partition (`∑_{i=1}^M Π_{i,k} = (1/N) I`,
text below Eq. (4)). -/
theorem homodyneEffect_sum_phase_eq {nmax N M : ℕ} (P : RealLinePartition M) (k : Fin N) :
    (∑ i : Fin M, homodyneEffect nmax N (P.bin i) k) =
      ((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Operator (nmax + 1)) := by
  ext m n
  simp only [Matrix.sum_apply, homodyneEffect, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [sum_homodyneIntegral_realLinePartition P m.1 n.1]
  by_cases h : m = n
  · subst h; simp
  · have hne : m.1 ≠ n.1 := Fin.val_ne_of_ne h
    simp [h, hne]

/-- Full POVM normalization over all phases and full-line bins (`∑_{k, i} Π_{i,k} = I`, Eq. (4)). -/
theorem homodyneEffect_sum_all_eq_one {nmax N M : ℕ} (hN : 0 < N) (P : RealLinePartition M) :
    (∑ p : Fin M × Fin N, homodyneEffect nmax N (P.bin p.1) p.2) = (1 : Operator (nmax + 1)) := by
  rw [Fintype.sum_prod_type_right]
  simp_rw [homodyneEffect_sum_phase_eq P]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (N : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) = 1 := by
    push_cast; field_simp [hNne]
  rw [h1, one_smul]

/-- Positive-semidefinite spectral square-root factor `F` satisfying `Fᴴ * F = M`. -/
def psdFactor {d : ℕ} {M : Operator d} (hM : M.PosSemidef) : Operator d :=
  (hM.isHermitian.eigenvectorUnitary : Operator d) *
    Matrix.diagonal (fun k => ((Real.sqrt (hM.isHermitian.eigenvalues k) : ℝ) : ℂ)) *
    (hM.isHermitian.eigenvectorUnitary : Operator d)ᴴ

theorem psdFactor_conjTranspose_mul_self {d : ℕ} {M : Operator d} (hM : M.PosSemidef) :
    (psdFactor hM)ᴴ * psdFactor hM = M := by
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
  calc (psdFactor hM)ᴴ * psdFactor hM
      = (U * Dsqrtᴴ * Uᴴ) * (U * Dsqrt * Uᴴ) := by
          simp only [psdFactor, U, Dsqrt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
    _ = U * Dsqrt * (Uᴴ * U) * Dsqrt * Uᴴ := by
          rw [hDsqrt_herm]; simp only [Matrix.mul_assoc]
    _ = U * (Dsqrt * Dsqrt) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = M := by rw [hDsq, ← hspec]

/-- Genuine `FinitePOVM` packaging the normalized discrete homodyne measurement on a full
real-line partition `P : RealLinePartition M` with `N > 0` phases and cutoff `nmax` (`c001`, `c005`). -/
def homodynePOVM (nmax N M : ℕ) (hN : 0 < N) (P : RealLinePartition M) :
    FinitePOVM (Fin M × Fin N) (nmax + 1) where
  effect p := homodyneEffect nmax N (P.bin p.1) p.2
  effect_sum := homodyneEffect_sum_all_eq_one hN P
  weight _ := 1
  weight_nonneg _ := zero_le_one
  factor p := psdFactor (homodyneEffect_posSemidef nmax N (P.bin p.1) p.2)
  effect_eq_factor p := by
    rw [Complex.ofReal_one, one_smul, psdFactor_conjTranspose_mul_self]

/-! ## Section 4: Frame Map `C_E`, Unbiased Snapshots, Shadow Norm, and Erratum `e004` (`c001`) -/

/-- Informational completeness of a finite POVM `E`: no nonzero Hermitian operator is annihilated
by all effects. -/
def IsIC {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) : Prop :=
  ∀ x : HermitianMat (Fin d) ℂ, (∀ α : J, ⟪effectVector E α, x⟫_ℝ = 0) → x = 0

/-- Bin-width-weighted frame superoperator `C_E(ρ) = ∑_α (Tr(ρ Π_α) / w_α) Π_α` of Eq. (9). -/
def homodyneFrameMap {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (w : J → ℝ) :
    HermitianMat (Fin d) ℂ →ₗ[ℝ] HermitianMat (Fin d) ℂ :=
  frame w (effectVector E)

/-- Classical shadow snapshot `ρ̂_α = C_E⁻¹(Π_α / w_α)` of Eq. (10) when `w_α > 0` and `E` is IC. -/
def homodyneSnapshot {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (w : J → ℝ) (hw : ∀ α, 0 < w α) (hic : IsIC E) (α : J) :
    HermitianMat (Fin d) ℂ :=
  weightedDual w (effectVector E) hw hic α

/-- Equations (11)–(13) (`c001`): the snapshot estimator `ρ̂_α = C_E⁻¹(Π_α / w_α)` is unbiased for
every density operator `ρ`. -/
theorem homodyneSnapshot_unbiased_state {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (w : J → ℝ) (hw : ∀ α, 0 < w α) (hic : IsIC E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) :
    (∑ α : J, (povmRecordLaw E ρ hρ).prob α • homodyneSnapshot E w hw hic α) =
      densityHerm ρ hρ := by
  have hprob (α : J) : (povmRecordLaw E ρ hρ).prob α = ⟪effectVector E α, densityHerm ρ hρ⟫_ℝ := by
    rw [HermitianMat.inner_eq_re_trace]; rfl
  simp_rw [hprob]
  exact weighted_dual_reconstruct w (effectVector E) hw hic (densityHerm ρ hρ)

/-- Equation (14) (`c001`): observable expectation `E[Tr(X ρ̂)] = Tr(X ρ)` under `povmRecordLaw`. -/
theorem homodyneSnapshot_unbiased_obs {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (w : J → ℝ) (hw : ∀ α, 0 < w α) (hic : IsIC E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (X : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).expect (fun α => ⟪X, homodyneSnapshot E w hw hic α⟫_ℝ) =
      ⟪X, densityHerm ρ hρ⟫_ℝ :=
  povmRecordLaw_expect_eq E (homodyneSnapshot E w hw hic)
    (fun x => weighted_dual_reconstruct w (effectVector E) hw hic x) hρ X

/-- Shadow norm `‖X‖_E = λ_max(∑_α |Tr(ρ̂_α X)|² Π_α)` of Eq. (15) (for `d ≥ 1`). -/
def shadowNorm {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (X : HermitianMat (Fin d) ℂ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (varOp E D X).H.eigenvalues

theorem shadowNorm_nonneg {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (X : HermitianMat (Fin d) ℂ) :
    0 ≤ shadowNorm hd E D X := by
  have hpsd := varOp_posSemidef E D X
  have heig0 : 0 ≤ (varOp E D X).H.eigenvalues ⟨0, hd⟩ :=
    (varOp E D X).H.posSemidef_iff_eigenvalues_nonneg.mp hpsd ⟨0, hd⟩
  exact le_trans heig0 (Finset.le_sup' (varOp E D X).H.eigenvalues (Finset.mem_univ ⟨0, hd⟩))

/-- Equation (15) (`c001`): for every density state `ρ`, single-shot variance is bounded by the
shadow norm `var(X̂) ≤ ‖X‖_E`. -/
theorem variance_le_shadowNorm {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (X : HermitianMat (Fin d) ℂ) :
    (povmRecordLaw E ρ hρ).variance (fun α => ⟪X, D α⟫_ℝ) ≤ shadowNorm hd E D X := by
  rw [povmRecordLaw_variance_eq E D hD hρ X]
  have hbounds := (state_dependent_variance_bounds hd E D X hρ).2 0 (shadowNorm hd E D X)
    (fun k => (varOp E D X).H.posSemidef_iff_eigenvalues_nonneg.mp (varOp_posSemidef E D X) k)
    (fun k => Finset.le_sup' (varOp E D X).H.eigenvalues (Finset.mem_univ k))
  exact hbounds.2.2

/-- Loewner upper bound transfers directly to the shadow norm: if `C • I - X̃` is PSD, then
`‖X‖_E ≤ C` (used in Eqs. (62)–(63)). -/
theorem shadowNorm_le_of_loewner {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (X : HermitianMat (Fin d) ℂ)
    {C : ℝ} (hC : ((C : ℂ) • (1 : Operator d) - (varOp E D X).mat).PosSemidef) :
    shadowNorm hd E D X ≤ C := by
  unfold shadowNorm
  refine Finset.sup'_le _ _ fun k _ => ?_
  let v : Fin d → ℂ := (varOp E D X).H.eigenvectorBasis k
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have horth := (varOp E D X).H.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at horth
    have hsq : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      have h1 : (Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2)) ^ 2 = 1 ^ 2 := by rw [horth]
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h1
    have hdot : (star v ⬝ᵥ v) = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_mul']
    rw [hdot, hsq, Complex.ofReal_one]
  have hv_eig : (varOp E D X).mat.mulVec v = ((varOp E D X).H.eigenvalues k : ℂ) • v := by
    simpa [v] using (varOp E D X).H.mulVec_eigenvectorBasis k
  have hnonneg : (0 : ℂ) ≤ star v ⬝ᵥ (((C : ℂ) • (1 : Operator d) - (varOp E D X).mat).mulVec v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 v
  have heval : star v ⬝ᵥ (((C : ℂ) • (1 : Operator d) - (varOp E D X).mat).mulVec v) =
      ((C - (varOp E D X).H.eigenvalues k : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, Complex.ofReal_sub]
  rw [heval] at hnonneg
  have hre : 0 ≤ C - (varOp E D X).H.eigenvalues k := Complex.zero_le_real.mp hnonneg
  linarith

/-- **Erratum `e004` (`c001`, §III p. 3 Eqs. (16)–(17))**: printed Bernstein's inequality
`P(|X̂ - ⟨X⟩| ≥ ε) ≤ 2 exp(-ε² / (2 (v + 2ε/3)))` omits the single-shot range factor `R` from the
linear denominator `R ε / 3`. On a concrete 2-outcome zero-mean distribution (`T = 1`, `p = 1/1000`,
outcomes `+1000` and `-1000/999`), `Var ≤ 1002`, `ε = 1000`, `P(|Y| ≥ ε) = 1/1000`, strictly
exceeding the printed right-hand side `2 exp(-1000² / (2 (1002 + 2000/3)))`. -/
theorem erratum_e004_bernstein_missing_range :
    let p : FinDist (Fin 2) :=
      { prob := fun i => if i = 0 then (1 : ℝ) / 1000 else 999 / 1000
        nonneg := fun i => by fin_cases i <;> norm_num
        sum_one := by simp [Fin.sum_univ_two]; norm_num }
    let Y : Fin 2 → ℝ := fun i => if i = 0 then 1000 else -(1000 : ℝ) / 999
    let v : ℝ := 1002
    let ε : ℝ := 1000
    p.expect Y = 0 ∧
    p.variance Y ≤ v ∧
    p.probEvent (fun z : Fin 1 → Fin 2 => ε ≤ |FinDist.avg Y z - p.expect Y|) = 1 / 1000 ∧
    2 * Real.exp (-(ε ^ 2) / (2 * (v + 2 * ε / 3))) <
      p.probEvent (fun z : Fin 1 → Fin 2 => ε ≤ |FinDist.avg Y z - p.expect Y|) := by
  intro p Y v ε
  have hexp : p.expect Y = 0 := by
    simp [FinDist.expect, p, Y, Fin.sum_univ_two]
  have hvar : p.variance Y ≤ v := by
    unfold FinDist.variance
    rw [hexp]
    unfold FinDist.expect
    rw [Fin.sum_univ_two]
    dsimp only [p, Y, v]
    norm_num
  have hprob :
      p.probEvent (fun z : Fin 1 → Fin 2 => ε ≤ |FinDist.avg Y z - p.expect Y|) = 1 / 1000 := by
    unfold FinDist.probEvent FinDist.probOf
    have hfilt :
        (Finset.univ.filter fun z : Fin 1 → Fin 2 => ε ≤ |FinDist.avg Y z - p.expect Y|) =
          {fun _ => 0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hexp,
        sub_zero, FinDist.avg, Fin.sum_univ_one, Nat.cast_one, div_one]
      have h0 : z 0 = 0 ∨ z 0 = 1 := by
        generalize z 0 = a
        fin_cases a <;> simp
      constructor
      · intro hge
        funext t
        have ht : t = 0 := Subsingleton.elim t 0
        subst ht
        rcases h0 with h | h
        · exact h
        · exfalso
          simp only [h, Y, ε, Fin.isValue, one_ne_zero, ↓reduceIte] at hge
          norm_num at hge
      · intro hz
        rw [hz]
        simp [Y, ε]
    rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one]
    simp [p]
  refine ⟨hexp, hvar, hprob, ?_⟩
  rw [hprob]
  -- Show 2 * exp(-1000^2 / (2 * (1002 + 2000/3))) < 1/1000 using exp(-10) < 1/2000
  have harg : -(ε ^ 2) / (2 * (v + 2 * ε / 3)) ≤ -10 := by
    dsimp only [v, ε]; norm_num
  have hexp_le : Real.exp (-(ε ^ 2) / (2 * (v + 2 * ε / 3))) ≤ Real.exp (-10) :=
    Real.exp_le_exp.mpr harg
  have h10 : (2001 : ℝ) < Real.exp 10 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (1024 : ℝ) ≤ Real.exp 10 := by
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    -- Tighter: e ≥ 5/2 since exp(1) ≥ 1 + 1 + 1/2 = 2.5, and (5/2)^10 = 9536.7 > 2001!
    have he25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    calc (2001 : ℝ) < (5 / 2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he25 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_neg10 : Real.exp (-10) < 1 / 2000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)]
    linarith
  linarith

/-- Repaired Eq. (17) (`c001`): bounded-snapshot scalar Bernstein tail for `T` i.i.d. homodyne
snapshots with explicit range `R` (`|Tr(ρ̂_α X) - ⟨X⟩| ≤ R`) and variance `≤ v` (e.g. `v = ‖X‖_E`),
derived directly from `matrix_bernstein_tail_sample_average` at `d = 1`. -/
theorem repaired_homodyne_bernstein_tail {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (D : J → HermitianMat (Fin d) ℂ) (hD : IsDualFrame (effectVector E) D)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (X : HermitianMat (Fin d) ℂ)
    {R v : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hrange : ∀ α : J, |⟪X, D α⟫_ℝ - ⟪X, densityHerm ρ hρ⟫_ℝ| ≤ R)
    (hvar : obsVariance E D (densityHerm ρ hρ) X ≤ v)
    (T : ℕ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    (povmRecordLaw E ρ hρ).probEvent (fun z : Fin T → J =>
      ε ≤ |FinDist.avg (fun α => ⟪X, D α⟫_ℝ) z - ⟪X, densityHerm ρ hρ⟫_ℝ|) ≤
      2 * Real.exp (-(T : ℝ) * ε ^ 2 / (2 * (v + R * ε / 3))) := by
  let p := povmRecordLaw E ρ hρ
  let μ : ℝ := ⟪X, densityHerm ρ hρ⟫_ℝ
  let S : J → Operator 1 := fun α => Matrix.of fun _ _ => (⟪X, D α⟫_ℝ : ℂ)
  let Mμ : Operator 1 := Matrix.of fun _ _ => (μ : ℂ)
  have hS_herm (α : J) : (S α).IsHermitian := by
    ext i j; simp [S, Matrix.conjTranspose_apply]
  have hunbiased : ∑ α : J, p.prob α • S α = Mμ := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, S, Mμ, Matrix.of_apply, Complex.real_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    exact povmRecordLaw_expect_eq E D hD hρ X
  have hnorm1 (x : ℝ) : ‖(Matrix.of fun (_ _ : Fin 1) => (x : ℂ) : Operator 1)‖ = |x| := by
    have hdiag : (Matrix.of fun (_ _ : Fin 1) => (x : ℂ) : Operator 1) =
        Matrix.diagonal (fun _ : Fin 1 => (x : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    have hpi : ‖(fun _ : Fin 1 => (x : ℂ))‖ = ‖(x : ℂ)‖ := by
      rw [Pi.norm_def]
      simp
    rw [hpi, Complex.norm_real, Real.norm_eq_abs]
  have hrange1 (α : J) : ‖S α - Mμ‖ ≤ R := by
    have hsub : S α - Mμ = Matrix.of fun (_ _ : Fin 1) => ((⟪X, D α⟫_ℝ - μ : ℝ) : ℂ) := by
      ext i j; simp [S, Mμ]
    rw [hsub, hnorm1]
    exact hrange α
  have hvar1 : finiteMatrixSecond p (fun α => S α - Mμ) ≤ v • (1 : Operator 1) := by
    have hMat : finiteMatrixSecond p (fun α => S α - Mμ) =
        ((p.variance (fun α => ⟪X, D α⟫_ℝ) : ℝ) : ℂ) • (1 : Operator 1) := by
      ext i j
      fin_cases i; fin_cases j
      simp only [finiteMatrixSecond, sq, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.sub_apply, S, Mμ, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        mul_one, Fin.sum_univ_one, Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum]
      congr 1
      unfold FinDist.variance
      rw [povmRecordLaw_expect_eq E D hD hρ X]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    rw [hMat]
    have hle : p.variance (fun α => ⟪X, D α⟫_ℝ) ≤ v := by
      rw [povmRecordLaw_variance_eq E D hD hρ X]; exact hvar
    have hsub : v • (1 : Operator 1) -
        ((p.variance (fun α => ⟪X, D α⟫_ℝ) : ℝ) : ℂ) • (1 : Operator 1) =
        ((v - p.variance (fun α => ⟪X, D α⟫_ℝ) : ℝ) : ℂ) • (1 : Operator 1) := by
      ext i j; fin_cases i; fin_cases j; simp [Complex.real_smul]
    rw [Matrix.le_iff, hsub]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.conjTranspose_apply]
    · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
        Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def]
      have hre : (starRingEnd ℂ) (w 0) *
          (((v - p.variance (fun α => ⟪X, D α⟫_ℝ) : ℝ) : ℂ) * w 0) =
          (((v - p.variance (fun α => ⟪X, D α⟫_ℝ)) * ‖w 0‖ ^ 2 : ℝ) : ℂ) := by
        calc (starRingEnd ℂ) (w 0) * (((v - p.variance (fun α => ⟪X, D α⟫_ℝ) : ℝ) : ℂ) * w 0)
            = (((v - p.variance (fun α => ⟪X, D α⟫_ℝ) : ℝ) : ℂ)) *
                ((starRingEnd ℂ) (w 0) * w 0) := by ring
          _ = (((v - p.variance (fun α => ⟪X, D α⟫_ℝ)) * ‖w 0‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hre]
      exact Complex.zero_le_real.mpr (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))
  have hmb := matrix_bernstein_tail_sample_average (d := 1) (by omega) p S Mμ hS_herm
    hunbiased hR hv hrange1 hvar1 T hT hε
  have hevent (z : Fin T → J) :
      ‖shadowAverage S z - Mμ‖ = |FinDist.avg (fun α => ⟪X, D α⟫_ℝ) z - μ| := by
    have hsub : shadowAverage S z - Mμ =
        Matrix.of fun (_ _ : Fin 1) => ((FinDist.avg (fun α => ⟪X, D α⟫_ℝ) z - μ : ℝ) : ℂ) := by
      ext i j
      simp only [shadowAverage, FinDist.avg, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        S, Mμ, Matrix.of_apply, Complex.real_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub]
      congr 1; ring
    rw [hsub, hnorm1]
  have hprob_eq :
      p.probEvent (fun z : Fin T → J => ε ≤ |FinDist.avg (fun α => ⟪X, D α⟫_ℝ) z - μ|) =
      p.probEvent (fun z : Fin T → J => ε ≤ ‖shadowAverage S z - Mμ‖) := by
    unfold FinDist.probEvent
    congr 1; ext z; simp [hevent z]
  rw [hprob_eq]
  simpa using hmb

/-- Range-free Chebyshev sample-complexity guarantee using `shadowNorm` (`c001`, `c003`). -/
theorem homodyne_chebyshev_sample_guarantee {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
    (hd : 1 ≤ d) (E : FinitePOVM J d) (w : J → ℝ) (hw : ∀ α, 0 < w α) (hic : IsIC E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (X : HermitianMat (Fin d) ℂ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {T : ℕ} (hTpos : 0 < T)
    (hT : shadowNorm hd E (homodyneSnapshot E w hw hic) X / (ε ^ 2 * δ) ≤ (T : ℝ)) :
    ((povmRecordLaw E ρ hρ).probEvent fun z : Fin T → J =>
      ε < |FinDist.avg (fun α => ⟪X, homodyneSnapshot E w hw hic α⟫_ℝ) z -
        ⟪X, densityHerm ρ hρ⟫_ℝ|) ≤ δ := by
  have hD : IsDualFrame (effectVector E) (homodyneSnapshot E w hw hic) := fun x =>
    weighted_dual_reconstruct w (effectVector E) hw hic x
  have hv : obsVariance E (homodyneSnapshot E w hw hic) (densityHerm ρ hρ) X ≤
      shadowNorm hd E (homodyneSnapshot E w hw hic) X := by
    rw [← povmRecordLaw_variance_eq E (homodyneSnapshot E w hw hic) hD hρ X]
    exact variance_le_shadowNorm hd E (homodyneSnapshot E w hw hic) hD hρ X
  exact povm_chebyshev_sample_guarantee E (homodyneSnapshot E w hw hic) hD hρ X hv hε hδ hTpos hT

/-- Shared-record median-of-means multi-observable guarantee using `shadowNorm` (`c001`, `c003`). -/
theorem homodyne_medianOfMeans_sample_guarantee {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (w : J → ℝ) (hw : ∀ α, 0 < w α) (hic : IsIC E)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (Xs : Z → HermitianMat (Fin d) ℂ) {v ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hv : ∀ z, shadowNorm hd E (homodyneSnapshot E w hw hic) (Xs z) ≤ v) :
    let D := homodyneSnapshot E w hw hic
    let m := medianBlockSize v ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (fun α => ⟪Xs z, D α⟫_ℝ) r m record -
          ⟪Xs z, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw E ρ hρ) r m).prob record) ≤ δ := by
  have hD : IsDualFrame (effectVector E) (homodyneSnapshot E w hw hic) := fun x =>
    weighted_dual_reconstruct w (effectVector E) hw hic x
  refine povm_shared_median_of_means_guarantee E (homodyneSnapshot E w hw hic) hD hρ Xs hε hδ
    (fun z => ?_)
  have hvz : obsVariance E (homodyneSnapshot E w hw hic) (densityHerm ρ hρ) (Xs z) ≤
      shadowNorm hd E (homodyneSnapshot E w hw hic) (Xs z) := by
    rw [← povmRecordLaw_variance_eq E (homodyneSnapshot E w hw hic) hD hρ (Xs z)]
    exact variance_le_shadowNorm hd E (homodyneSnapshot E w hw hic) hD hρ (Xs z)
  exact le_trans hvz (hv z)

end QatlibClassicalShadows.Papers.HomodyneShad25.HomodynePOVMAndShadow
