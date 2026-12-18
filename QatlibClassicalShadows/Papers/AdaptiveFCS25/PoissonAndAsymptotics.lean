/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibClassicalShadows.Papers.AdaptiveFCS25.SlrwSpectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Poisson summation, Gaussian error bounds, Lemma 4–5, and Theorem 1 refutation

This module formalizes the analytic and asymptotic theory of the SLRW shadow
coefficient `α^L_{S, 2t+1}` in
[Bian and Wu, 2025](https://arxiv.org/abs/2501.09574v1) (Sec. III.C, Eq. (19),
Eq. (21); App. F, Lemmas 4–5, Eqs. (F1)–(F11); App. G, Theorem 1):

* **Exact Poisson summation identity (App. F, Eq. (F6))**:
  Derived from Mathlib's `Complex.tsum_exp_neg_quadratic`:
  `∑' k : ℤ, exp (-k² π² t / (2 N²)) cos (k π d / N) = N √(2 / (π t)) ∑' k : ℤ, exp (-(2Nk + d)² / (2t))`.
* **Erratum `e002` (False `O(e^{-π² t / 2})` remainder in Lemma 4 Eq. (F1)/(F7)
  and `O(e^{-π² d})` in Eq. (19))**:
  Evaluated at `N = 2, i = j = 0`, where `3 α^L = 1/2 + (1/2) 4^{-t}` while the
  Poisson sum is `≥ 1/2 + (1/2) exp (-π² t / 8)` (since every `1 + cos (k π / 2) ≥ 0`),
  yielding an asymptotic gap `≥ (1/6) (exp (-π² t / 8) - 4^{-t}) ≫ exp (-π² t / 2)`
  and refuting both Lemma 4 and Eq. (19).
* **Repaired Lemma 4 (`repaired_lemma4_poisson_error_bound`)**:
  Elementary uniform upper bound
  `|3 α^L(N, i, j, t) - poissonApprox3 N i j t| ≤ 24 / (π t^{3/2}) + 2 exp (-2t) + (2/N + 6 / (π √(2t))) exp (-π² t / 2)`
  holding for ALL `N ≥ 1`, `t ≥ 1`, `i, j : Fin N` (replacing the false
  `O(e^{-π² t / 2})` error by the true `O(t^{-3/2} + e^{-2t} + e^{-π² t / 2})`
  scale).
* **Exact `cosh`-superharmonic upper bound on the reflecting SLRW propagator**:
  `3 α^L(N, 0, N - 1, t) ≤ 2 exp (-2 (N - 1/2)² / (4t + 1))` for all `N ≥ 1, t : ℕ`.
* **Repaired Lemma 5 (App. F, Eqs. (F8)–(F11))**:
  Repairs the sign flip in Eq. (F10) (`+(i - j)` instead of `-(i - j)`) and
  proves the true inverse-polynomial lower bound `α^L = Ω(1 / poly(n))` at
  `d = Θ(max{d_int² / log n, d_int})` (correcting the reversed `O(1 / poly(n))`
  printed in the statement of Lemma 5).
* **Erratum `e004` (Refutation of Theorem 1's `O(n / ε²)` up to a log factor at
  `d^* = Θ(max{d_int² / log n, d_int})`) and Repaired Depth Scaling**:
  Proves both (1) directly via the `cosh` bound that at explicit depth
  `t(N) = ⌊(N - 1/2)² / (4 log (2N))⌋ = Θ(d_int² / log n)`, `1 / α^L ≥ (3/2) n²`,
  exceeding `M n (log n)^r` for every `M > 0, r : ℕ`, AND (2) universally for
  EVERY constant `C > 0` that at `t(N) = ⌊C (N - 1)² / log (2N)⌋`,
  `1 / α^L = Ω(n^{1 + 1/(2C)} / √(log n)) ≠ O(n (log n)^r)`. Proves the
  repaired depth scaling `t = ⌈a²⌉` (`d = Θ(d_int²)`) achieving `α^L = Ω(1 / n)`
  (matching global FCS `O(n / ε²)` without polynomial overhead) and
  `t = ⌈a² / log (log n)⌉` achieving `α^L = Ω(1 / (n polylog n))`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix
open Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

namespace Qatlib.Papers.AdaptiveFCS25.PoissonAndAsymptotics

/-! ## Section 1: Elementary calculus & Gaussian sum inequalities -/

/-- `x * cos x ≤ sin x` on `[0, π / 2]`. -/
private theorem mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let g : ℝ → ℝ := fun u => Real.sin u - u * Real.cos u
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt g (u * Real.sin u) u := by
    intro u _
    have h1 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
    have h2 : HasDerivAt (fun v => v * Real.cos v) (1 * Real.cos u + u * (-Real.sin u)) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_cos u)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u (Set.Ioo_subset_Icc_self hu)).deriv]
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ Real.pi := by linarith [hu.2, Real.pi_pos]
      exact mul_nonneg hu0 (Real.sin_nonneg_of_nonneg_of_le_pi hu0 hu1)
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- Elementary Gaussian upper bound `cos x ≤ exp (-x² / 2)` on `[0, π / 2]`. -/
theorem cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun u => Real.cos u * Real.exp (u ^ 2 / 2)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt f ((u * Real.cos u - Real.sin u) * Real.exp (u ^ 2 / 2)) u := by
    intro u _
    have h1 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
    have h2 : HasDerivAt (fun v => v ^ 2 / 2) u u := by
      convert ((hasDerivAt_pow 2 u).div_const 2) using 1
      ring
    have h3 : HasDerivAt (fun v => Real.exp (v ^ 2 / 2)) (Real.exp (u ^ 2 / 2) * u) u :=
      h2.exp
    convert h1.mul h3 using 1
    ring
  have hanti : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (Real.continuous_cos.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u (Set.Ioo_subset_Icc_self hu)).deriv]
      have hle := mul_cos_le_sin hu.1.le hu.2.le
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hle : f x ≤ f 0 := hanti ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp only [f, Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at hle
  have hmul : Real.cos x * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) ≤
      1 * Real.exp (-(x ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Elementary Taylor lower bound `1 - x² / 2 ≤ cos x` for `x ≥ 0`. -/
theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx0 : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
  have hderiv : ∀ u : ℝ, HasDerivAt g (u - Real.sin u) u := by
    intro u
    have h1 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
    have h2 : HasDerivAt (fun v => 1 - v ^ 2 / 2) (-u) u := by
      have hp : HasDerivAt (fun v => v ^ 2 / 2) u u := by
        convert ((hasDerivAt_pow 2 u).div_const 2) using 1
        ring
      convert (hasDerivAt_const u (1 : ℝ)).sub hp using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · intro u _
      exact (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hderiv u).deriv]
      have hsin := Real.sin_le (le_of_lt hu)
      linarith
  have h0 : g 0 ≤ g x := hmono le_rfl hx0 hx0
  simp only [g, Real.cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at h0
  linarith

/-- Elementary exponential lower bound `exp (-u - u²) ≤ 1 - u` on `[0, 1 / 2]`. -/
theorem exp_neg_sub_sq_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-u - u ^ 2) ≤ 1 - u := by
  let g : ℝ → ℝ := fun v => (1 - v) * Real.exp (v + v ^ 2)
  have hderiv : ∀ v : ℝ, HasDerivAt g (v * (1 - 2 * v) * Real.exp (v + v ^ 2)) v := by
    intro v
    have h1 : HasDerivAt (fun t => 1 - t) (-1) v := by
      convert (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v) using 1
      · ext t; simp
      · norm_num
    have h2 : HasDerivAt (fun t => t + t ^ 2) (1 + 2 * v) v := by
      convert (hasDerivAt_id v).add (hasDerivAt_pow 2 v) using 1
      · ext t; simp
      · simp
    convert h1.mul h2.exp using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.add (continuous_pow 2)))).continuousOn
    · intro v _
      exact (hderiv v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hderiv v).deriv]
      have hv0 : 0 ≤ v := hv.1.le
      have hv1 : 0 ≤ 1 - 2 * v := by linarith [hv.2]
      exact mul_nonneg (mul_nonneg hv0 hv1) (Real.exp_pos _).le
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [g, sub_zero, zero_pow two_ne_zero, add_zero, Real.exp_zero, mul_one] at h0
  have hmul : 1 * Real.exp (-u - u ^ 2) ≤ (1 - u) * Real.exp (u + u ^ 2) * Real.exp (-u - u ^ 2) :=
    mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
  rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
  have hcancel : u + u ^ 2 + (-u - u ^ 2) = 0 := by ring
  rw [hcancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- On `[0, 1]`, `exp (-2 t x² - t x⁴) ≤ cos^{4t}(x) ≤ exp (-2 t x²)`, hence
`0 ≤ exp (-2 t x²) - cos^{4t}(x) ≤ t x⁴ exp (-2 t x²)`. -/
theorem exp_sub_cos_pow_bound (t : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t) ∧
    Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t) ≤
      (t : ℝ) * x ^ 4 * Real.exp (-2 * (t : ℝ) * x ^ 2) := by
  have hxpi : x ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_nn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi⟩
  have hcos_ub : Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := cos_le_exp_neg_sq_div_two hx0 hxpi
  have hpow_ub : (Real.cos x) ^ (4 * t) ≤ Real.exp (-2 * (t : ℝ) * x ^ 2) := by
    calc
      (Real.cos x) ^ (4 * t) ≤ (Real.exp (-(x ^ 2 / 2))) ^ (4 * t) :=
        pow_le_pow_left₀ hcos_nn hcos_ub (4 * t)
      _ = Real.exp ((4 * t : ℕ) * (-(x ^ 2 / 2))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-2 * (t : ℝ) * x ^ 2) := by push_cast; ring_nf
  have hu0 : 0 ≤ x ^ 2 / 2 := by positivity
  have hu1 : x ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hcos_lb : Real.exp (-(x ^ 2 / 2) - (x ^ 2 / 2) ^ 2) ≤ Real.cos x :=
    le_trans (exp_neg_sub_sq_le_one_sub hu0 hu1) (one_sub_sq_div_two_le_cos hx0)
  have hpow_lb : Real.exp (-2 * (t : ℝ) * x ^ 2 - (t : ℝ) * x ^ 4) ≤ (Real.cos x) ^ (4 * t) := by
    calc
      Real.exp (-2 * (t : ℝ) * x ^ 2 - (t : ℝ) * x ^ 4)
        = Real.exp ((4 * t : ℕ) * (-(x ^ 2 / 2) - (x ^ 2 / 2) ^ 2)) := by
          congr 1; push_cast; ring
      _ = (Real.exp (-(x ^ 2 / 2) - (x ^ 2 / 2) ^ 2)) ^ (4 * t) := Real.exp_nat_mul _ _
      _ ≤ (Real.cos x) ^ (4 * t) := pow_le_pow_left₀ (Real.exp_pos _).le hcos_lb (4 * t)
  have hdiff : Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t) ≤
      Real.exp (-2 * (t : ℝ) * x ^ 2) * (1 - Real.exp (-((t : ℝ) * x ^ 4))) := by
    have hmul : Real.exp (-2 * (t : ℝ) * x ^ 2) * Real.exp (-((t : ℝ) * x ^ 4)) =
        Real.exp (-2 * (t : ℝ) * x ^ 2 - (t : ℝ) * x ^ 4) := by
      rw [sub_eq_add_neg, Real.exp_add]
    linarith [hmul, hpow_lb]
  have h1m : 1 - Real.exp (-((t : ℝ) * x ^ 4)) ≤ (t : ℝ) * x ^ 4 := by
    have h := Real.add_one_le_exp (-((t : ℝ) * x ^ 4))
    linarith
  refine ⟨by linarith, ?_⟩
  calc
    Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t)
      ≤ Real.exp (-2 * (t : ℝ) * x ^ 2) * (1 - Real.exp (-((t : ℝ) * x ^ 4))) := hdiff
    _ ≤ Real.exp (-2 * (t : ℝ) * x ^ 2) * ((t : ℝ) * x ^ 4) :=
        mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le
    _ = (t : ℝ) * x ^ 4 * Real.exp (-2 * (t : ℝ) * x ^ 2) := by ring

/-- Quadratic exponential bound `z² ≤ 2 exp z` for `z ≥ 0`. -/
private theorem sq_le_two_exp {z : ℝ} (hz : 0 ≤ z) : z ^ 2 ≤ 2 * Real.exp z := by
  let g : ℝ → ℝ := fun u => Real.exp u - (1 + u + u ^ 2 / 2)
  have hderiv : ∀ u : ℝ, HasDerivAt g (Real.exp u - (1 + u)) u := by
    intro u
    have h1 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun v => 1 + v + v ^ 2 / 2) (1 + u) u := by
      have hp : HasDerivAt (fun v => v ^ 2 / 2) u u := by
        convert ((hasDerivAt_pow 2 u).div_const 2) using 1
        ring
      convert ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).add hp using 1
      · ext v; simp
      · norm_num
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_exp.sub ((continuous_const.add continuous_id).add
        ((continuous_pow 2).div_const 2))).continuousOn
    · intro u _; exact (hderiv u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hderiv u).deriv]
      linarith [Real.add_one_le_exp u]
  have h0 : g 0 ≤ g z := hmono le_rfl hz hz
  simp only [g, Real.exp_zero, add_zero, zero_pow two_ne_zero, zero_div, sub_self] at h0
  linarith

/-- Elementary telescoping Gaussian sum bound (zero measure theory):
for EVERY `c > 0` and EVERY `M : ℕ`, `∑_{k = 1}^{M} exp (-c k²) ≤ 3 / √c`. -/
theorem sum_exp_neg_mul_sq_le (c : ℝ) (hc : 0 < c) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, Real.exp (-c * (k : ℝ) ^ 2) ≤ 3 / Real.sqrt c := by
  have hrec : ∀ k : ℕ, 2 ≤ k → Real.exp (-c * (k : ℝ) ^ 2) ≤
      (1 / c) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    intro k hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkm : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hexp : Real.exp (-c * (k : ℝ) ^ 2) ≤ 1 / (c * (k : ℝ) ^ 2) := by
      have h1 : c * (k : ℝ) ^ 2 ≤ Real.exp (c * (k : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp (c * (k : ℝ) ^ 2)]
      have hpos : 0 < c * (k : ℝ) ^ 2 := by positivity
      rw [show -c * (k : ℝ) ^ 2 = -(c * (k : ℝ) ^ 2) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ hpos h1
    have hdiff : 1 / (c * (k : ℝ) ^ 2) ≤ (1 / c) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      have hsub : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp [hkm.ne', hk0.ne']
        ring
      rw [hsub, one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    exact le_trans hexp hdiff
  have htele : ∀ a b : ℕ, 1 ≤ a →
      ∑ k ∈ Finset.Icc (a + 1) b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / (a : ℝ) := by
    intro a b ha
    by_cases hab : b < a
    · have hempty : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
    · push Not at hab
      have hexact : ∀ m : ℕ, a ≤ m →
          ∑ k ∈ Finset.Icc (a + 1) m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
            1 / (a : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases hma : m < a
          · have hmeq : m + 1 = a := by omega
            subst hmeq
            have hempty : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hempty, Finset.sum_empty, sub_self]
          · push Not at hma
            have hs : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs, Finset.sum_insert (by simp), ihm hma]
            push_cast
            ring
      rw [hexact b hab]
      have hpos : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
      linarith
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  by_cases hc1 : 1 ≤ c
  · have hle_sqrt : Real.sqrt c ≤ c := by
      have hsq : (Real.sqrt c) ^ 2 ≤ c ^ 2 := by
        rw [Real.sq_sqrt hc.le]; nlinarith
      nlinarith [hsqrt]
    have hinv_le : 1 / c ≤ 1 / Real.sqrt c := one_div_le_one_div_of_le hsqrt hle_sqrt
    by_cases hM0 : M = 0
    · subst hM0; simp; positivity
    · have hM1 : 1 ≤ M := by omega
      have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1term : Real.exp (-c * ((1 : ℕ) : ℝ) ^ 2) ≤ 1 / c := by
        have h1 : c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
        simp only [Nat.cast_one, one_pow, mul_one, Real.exp_neg, one_div]
        exact inv_anti₀ hc h1
      have htail : ∑ k ∈ Finset.Icc 2 M, Real.exp (-c * (k : ℝ) ^ 2) ≤ 1 / c := by
        calc
          ∑ k ∈ Finset.Icc 2 M, Real.exp (-c * (k : ℝ) ^ 2)
            ≤ ∑ k ∈ Finset.Icc 2 M, (1 / c) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
              Finset.sum_le_sum fun k hk => hrec k (Finset.mem_Icc.mp hk).1
          _ = (1 / c) * ∑ k ∈ Finset.Icc 2 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / c) * (1 / ((1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (htele 1 M le_rfl) (by positivity)
          _ = 1 / c := by norm_num
      have h3 : (2 : ℝ) / Real.sqrt c ≤ 3 / Real.sqrt c :=
        div_le_div_of_nonneg_right (by norm_num) hsqrt.le
      have h2eq : (1 / Real.sqrt c) + (1 / Real.sqrt c) = 2 / Real.sqrt c := by ring
      linarith
  · push Not at hc1
    have hsqrt_lt1 : Real.sqrt c < 1 := by
      have : Real.sqrt c < Real.sqrt 1 := Real.sqrt_lt_sqrt hc.le hc1
      simpa using this
    let R : ℕ := Nat.floor (1 / Real.sqrt c)
    have hR1 : 1 ≤ R := by
      have hge : (1 : ℝ) ≤ 1 / Real.sqrt c := (one_le_div hsqrt).mpr hsqrt_lt1.le
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hge).ne'
    have hR_le : (R : ℝ) ≤ 1 / Real.sqrt c := Nat.floor_le (by positivity)
    have hR_gt : 1 / Real.sqrt c < (R : ℝ) + 1 := Nat.lt_floor_add_one (1 / Real.sqrt c)
    have hR_half : 1 / (2 * Real.sqrt c) ≤ (R : ℝ) := by
      have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      have h2 : 1 / Real.sqrt c < 2 * (R : ℝ) := by linarith
      have : 1 / (2 * Real.sqrt c) = (1 / Real.sqrt c) / 2 := by ring
      linarith
    have hpart : Finset.Icc 1 M =
        (Finset.Icc 1 (min M R)) ∪ (Finset.Icc (R + 1) M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, le_min_iff]; omega
    have hdisj : Disjoint (Finset.Icc 1 (min M R)) (Finset.Icc (R + 1) M) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, le_min_iff] at hk1 hk2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hhead : ∑ k ∈ Finset.Icc 1 (min M R), Real.exp (-c * (k : ℝ) ^ 2) ≤ 1 / Real.sqrt c := by
      calc
        ∑ k ∈ Finset.Icc 1 (min M R), Real.exp (-c * (k : ℝ) ^ 2)
          ≤ ∑ _k ∈ Finset.Icc 1 (min M R), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => Real.exp_le_one_iff.mpr ?_
            have : 0 ≤ c * (k : ℝ) ^ 2 := by positivity
            linarith
        _ = ((Finset.Icc 1 (min M R)).card : ℝ) := by simp
        _ ≤ (R : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : min M R + 1 - 1 ≤ R)
        _ ≤ 1 / Real.sqrt c := hR_le
    have htail : ∑ k ∈ Finset.Icc (R + 1) M, Real.exp (-c * (k : ℝ) ^ 2) ≤ 2 / Real.sqrt c := by
      calc
        ∑ k ∈ Finset.Icc (R + 1) M, Real.exp (-c * (k : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc (R + 1) M, (1 / c) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum fun k hk => hrec k (by have := (Finset.mem_Icc.mp hk).1; omega)
        _ = (1 / c) * ∑ k ∈ Finset.Icc (R + 1) M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / c) * (1 / (R : ℝ)) :=
            mul_le_mul_of_nonneg_left (htele R M hR1) (by positivity)
        _ ≤ (1 / c) * (2 * Real.sqrt c) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinv := one_div_le_one_div_of_le (by positivity : 0 < 1 / (2 * Real.sqrt c)) hR_half
            simpa [one_div_one_div] using hinv
        _ = 2 / Real.sqrt c := by
            field_simp [hc.ne', hsqrt.ne']
            nlinarith [Real.mul_self_sqrt hc.le]
    have h3eq : 1 / Real.sqrt c + 2 / Real.sqrt c = 3 / Real.sqrt c := by ring
    linarith

/-- Summability of `k : ℤ ↦ exp (-c * (k + s)²)` for `c > 0`. -/
theorem summable_exp_neg_mul_shift_sq {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-c * ((k : ℝ) + s) ^ 2) := by
  have hnat : ∀ r : ℝ, Summable fun n : ℕ => Real.exp (-c * ((n : ℝ) + r) ^ 2) := by
    intro r
    -- For n ≥ |r| + 1, (n + r)² ≥ n - |r| ... even simpler: for n ≥ ⌈|r|⌉ + 1, n + r ≥ n - ⌈|r|⌉
    let M : ℕ := Nat.ceil |r| + 1
    have hshift : Summable fun n : ℕ => Real.exp (-c * ((n + M : ℕ) : ℝ) + c * (|r| : ℝ)) := by
      have hrew : (fun n : ℕ => Real.exp (-c * ((n + M : ℕ) : ℝ) + c * |r|)) =
          fun n : ℕ => Real.exp (-c * (M : ℝ) + c * |r|) * (Real.exp (-c)) ^ n := by
        ext n
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hrew]
      refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _
      exact Real.exp_lt_one_iff.mpr (by linarith)
    refine (summable_nat_add_iff M).mp ?_
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hshift
    apply Real.exp_le_exp.mpr
    have hMr : |r| ≤ (M : ℝ) - 1 := by
      have : |r| ≤ (Nat.ceil |r| : ℝ) := Nat.le_ceil |r|
      have : (M : ℝ) = (Nat.ceil |r| : ℝ) + 1 := by simp [M]
      linarith
    have hge1 : 1 ≤ ((n + M : ℕ) : ℝ) + r := by
      have hneg : -|r| ≤ r := neg_abs_le r
      push_cast; linarith
    have hsq : ((n + M : ℕ) : ℝ) - |r| ≤ (((n + M : ℕ) : ℝ) + r) ^ 2 := by
      have hle : ((n + M : ℕ) : ℝ) - |r| ≤ ((n + M : ℕ) : ℝ) + r := by
        linarith [neg_abs_le r]
      nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat s, ?_⟩
  refine (hnat (-s)).congr fun n => ?_
  congr 1; push_cast; ring

theorem summable_exp_neg_mul_nat_sq {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2) := by
  have h := (summable_exp_neg_mul_shift_sq hc 0).comp_injective Int.ofNat_injective
  exact h.congr fun k => by simp

theorem tsum_nat_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) :
    ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 3 / Real.sqrt c := by
  have hsum : Summable fun k : ℕ => Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (summable_exp_neg_mul_nat_sq hc)
  refine hsum.tsum_le_of_sum_range_le fun M => ?_
  have hrew : ∑ k ∈ Finset.range M, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 M, Real.exp (-c * (k : ℝ) ^ 2) := by
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro k _; rfl
  rw [hrew]
  exact sum_exp_neg_mul_sq_le c hc M

/-! ## Section 2: Exact Poisson summation identity (App. F, Eq. (F6)) -/

/-- **Exact Poisson summation identity (App. F, Eq. (F6))**:
For all `N ≥ 1`, `t > 0`, and shift `d : ℝ`:
`∑' k : ℤ, exp (-k² π² t / (2 N²)) cos (k π d / N) = N √(2 / (π t)) ∑' k : ℤ, exp (-(2Nk + d)² / (2t))`. -/
theorem poisson_cosine_gaussian_eq (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : 0 < t) (d : ℝ) :
    ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * t) / (2 * (N : ℝ) ^ 2)) *
        Real.cos ((k : ℝ) * Real.pi * d / (N : ℝ)) =
      (N : ℝ) * Real.sqrt (2 / (Real.pi * t)) *
        ∑' k : ℤ, Real.exp (-((2 * (N : ℝ) * (k : ℝ) + d) ^ 2) / (2 * t)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set aR : ℝ := Real.pi * t / (2 * (N : ℝ) ^ 2)
  have haR : 0 < aR := by positivity
  set a : ℂ := (aR : ℂ)
  set b : ℂ := Complex.I * ((d / (2 * (N : ℝ)) : ℝ) : ℂ)
  have ha : 0 < a.re := by simpa [a] using haR
  have hpoisson := Complex.tsum_exp_neg_quadratic ha b
  -- Take real parts of both sides
  have hre := congrArg Complex.re hpoisson
  -- Summability of LHS complex series
  have hsumL : Summable fun n : ℤ =>
      Complex.exp (-↑Real.pi * a * (n : ℂ) ^ 2 + 2 * ↑Real.pi * b * (n : ℂ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => Real.exp (-(Real.pi * aR) * (n : ℝ) ^ 2)) ?_ ?_
    · simpa using summable_exp_neg_mul_shift_sq (mul_pos Real.pi_pos haR) 0
    · intro n
      rw [Complex.norm_exp]
      have hre_arg : (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)).re =
          -(Real.pi * aR) * (n : ℝ) ^ 2 := by
        have h1 : -(Real.pi : ℂ) * a * (n : ℂ) ^ 2 = ((-(Real.pi * aR) * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
          simp only [a]; push_cast; ring
        have h2 : 2 * (Real.pi : ℂ) * b * (n : ℂ) =
            (((2 * Real.pi * (d / (2 * (N : ℝ))) * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          simp only [b]; push_cast; ring
        rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      rw [hre_arg]
  -- Summability of RHS complex series
  have hEqR : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2) =
        (Real.exp (-((2 * (N : ℝ) * (n : ℝ) - d) ^ 2) / (2 * t)) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    have hIb : Complex.I * b = -((d / (2 * (N : ℝ)) : ℝ) : ℂ) := by
      simp [b, ← mul_assoc]
    rw [hIb]
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [a, aR]
    push_cast
    field_simp [hNC, hpi, htC]
    ring
  -- Evaluate LHS real part
  have hLHS :
      (∑' n : ℤ, Complex.exp (-↑Real.pi * a * (n : ℂ) ^ 2 + 2 * ↑Real.pi * b * (n : ℂ))).re =
      ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * t) / (2 * (N : ℝ) ^ 2)) *
        Real.cos ((k : ℝ) * Real.pi * d / (N : ℝ)) := by
    rw [Complex.re_tsum hsumL]
    refine tsum_congr fun k => ?_
    rw [Complex.exp_add, Complex.mul_re]
    have h1 : -↑Real.pi * a * (k : ℂ) ^ 2 =
        ((-( (k : ℝ) ^ 2 * Real.pi ^ 2 * t) / (2 * (N : ℝ) ^ 2) : ℝ) : ℂ) := by
      simp only [a, aR]; push_cast; ring
    have h2 : 2 * ↑Real.pi * b * (k : ℂ) =
        (((k : ℝ) * Real.pi * d / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [b]; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
  -- Evaluate RHS real part
  have hRHS :
      (1 / a ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-↑Real.pi / a * ((n : ℂ) + Complex.I * b) ^ 2)).re =
      (N : ℝ) * Real.sqrt (2 / (Real.pi * t)) *
        ∑' k : ℤ, Real.exp (-((2 * (N : ℝ) * (k : ℝ) + d) ^ 2) / (2 * t)) := by
    simp_rw [hEqR, ← Complex.ofReal_tsum]
    have hcpow : (1 : ℂ) / a ^ (1 / 2 : ℂ) = ((1 / Real.sqrt aR : ℝ) : ℂ) := by
      have ha1 : a ^ (1 / 2 : ℂ) = ((aR ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        simpa [a] using (Complex.ofReal_cpow haR.le (1 / 2 : ℝ)).symm
      rw [ha1, ← Real.sqrt_eq_rpow]
      push_cast; rfl
    rw [hcpow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsqrt_eq : 1 / Real.sqrt aR = (N : ℝ) * Real.sqrt (2 / (Real.pi * t)) := by
      have ha_eq : aR = (Real.pi * t / 2) / (N : ℝ) ^ 2 := by
        simp only [aR]; ring
      rw [ha_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hNpos.le, one_div_div,
          div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
    rw [hsqrt_eq]
    congr 1
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun k => ?_
    congr 1; simp only [Equiv.neg_apply, Int.cast_neg]; ring
  rw [← hLHS, ← hRHS]
  exact hre

/-- Three times the Poisson-summation approximation of `α^L` from Lemma 4
(Eqs. (F1), (F7), and Eq. (19)):
`(1 / √(2 π t)) ∑_{k ∈ ℤ} (exp (-(2Nk + i - j)² / (2t)) + exp (-(2Nk + i + j + 1)² / (2t)))`
(with `0`-indexed `i, j : Fin N`, so `i + j + 1` matches the paper's `1`-indexed `i + j - 1`). -/
noncomputable def poissonApprox3 (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * (t : ℝ))) *
    ∑' k : ℤ,
      (Real.exp (-((2 * (N : ℝ) * (k : ℝ) + ((i.val : ℝ) - (j.val : ℝ))) ^ 2) / (2 * (t : ℝ))) +
       Real.exp (-((2 * (N : ℝ) * (k : ℝ) + ((i.val : ℝ) + (j.val : ℝ) + 1)) ^ 2) / (2 * (t : ℝ))))

/-- Poisson-summation approximation of `α^L` (Lemma 4 Eq. (F1) without remainder). -/
noncomputable def poissonApprox (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  poissonApprox3 N i j t / 3

/-- **Exact equivalence of Eqs. (F5) and (F7)**: for all `N ≥ 1`, `t ≥ 1`,
`poissonApprox3 N i j t` equals the exact infinite Gaussian–cosine series
`-(1/N) + (1/N) ∑'_{k : ℕ} exp (-k² π² t / (2 N²)) [cos (k π (i - j) / N) + cos (k π (i + j + 1) / N)]`. -/
theorem poissonApprox3_eq_gaussian_cosine_tsum (N : ℕ) (hN : 0 < N)
    (i j : Fin N) (t : ℕ) (ht : 0 < t) :
    poissonApprox3 N i j t =
      -(1 / (N : ℝ)) + (1 / (N : ℝ)) *
        ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          (Real.cos ((k : ℝ) * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ)) +
           Real.cos ((k : ℝ) * Real.pi * ((i.val : ℝ) + (j.val : ℝ) + 1) / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set a : ℝ := (i.val : ℝ) - (j.val : ℝ)
  set b : ℝ := (i.val : ℝ) + (j.val : ℝ) + 1
  have hp1 := poisson_cosine_gaussian_eq N hN htpos a
  have hp2 := poisson_cosine_gaussian_eq N hN htpos b
  have hsum_even : ∀ d : ℝ,
      ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          Real.cos ((k : ℝ) * Real.pi * d / (N : ℝ)) =
      2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          Real.cos ((k : ℝ) * Real.pi * d / (N : ℝ))) - 1 := by
    intro d
    let f : ℤ → ℝ := fun k =>
      Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
        Real.cos ((k : ℝ) * Real.pi * d / (N : ℝ))
    have hc : 0 < Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2) := by positivity
    have hf_sum : Summable f := by
      refine Summable.of_norm_bounded (g := fun k : ℤ => Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * ((k : ℝ) + 0) ^ 2))
        (summable_exp_neg_mul_shift_sq hc 0) fun k => ?_
      simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have harg : -((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2) =
          -(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * ((k : ℝ) + 0) ^ 2 := by ring
      rw [harg]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hnat_neg := tsum_nat_add_neg hf_sum
    have heven : ∀ n : ℕ, f (n : ℤ) + f (-(n : ℤ)) = 2 * f (n : ℤ) := by
      intro n
      simp only [f, Int.cast_neg, neg_sq, neg_mul, neg_div, Real.cos_neg]
      ring
    simp_rw [heven, tsum_mul_left] at hnat_neg
    have hf0 : f 0 = 1 := by simp [f]
    change ∑' k : ℤ, f k = 2 * (∑' k : ℕ, f (k : ℤ)) - 1
    linarith [hnat_neg, hf0]
  have hsum_z : ∀ d : ℝ, Summable fun k : ℤ =>
      Real.exp (-((2 * (N : ℝ) * (k : ℝ) + d) ^ 2) / (2 * (t : ℝ))) := by
    intro d
    have hc : 0 < 2 * (N : ℝ) ^ 2 / (t : ℝ) := by positivity
    have hrew : (fun k : ℤ => Real.exp (-((2 * (N : ℝ) * (k : ℝ) + d) ^ 2) / (2 * (t : ℝ)))) =
        fun k : ℤ => Real.exp (-(2 * (N : ℝ) ^ 2 / (t : ℝ)) * ((k : ℝ) + d / (2 * (N : ℝ))) ^ 2) := by
      ext k; congr 1; field_simp [hNpos.ne', htpos.ne']
    rw [hrew]
    exact summable_exp_neg_mul_shift_sq hc (d / (2 * (N : ℝ)))
  have hsum_n : ∀ d : ℝ, Summable fun k : ℕ =>
      Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
        Real.cos ((k : ℝ) * Real.pi * d / (N : ℝ)) := by
    intro d
    have hc : 0 < Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2) := by positivity
    refine Summable.of_norm_bounded (g := fun k : ℕ => Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2))
      (summable_exp_neg_mul_nat_sq hc) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have harg : -((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2) =
        -(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2 := by ring
    rw [harg]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  unfold poissonApprox3
  rw [(hsum_z a).tsum_add (hsum_z b)]
  have hsqrt_rel : (1 / Real.sqrt (2 * Real.pi * (t : ℝ))) =
      (1 / (2 * (N : ℝ))) * ((N : ℝ) * Real.sqrt (2 / (Real.pi * (t : ℝ)))) := by
    have h1 : Real.sqrt (2 / (Real.pi * (t : ℝ))) = 2 / Real.sqrt (2 * Real.pi * (t : ℝ)) := by
      have hsq : (2 / Real.sqrt (2 * Real.pi * (t : ℝ))) ^ 2 = 2 / (Real.pi * (t : ℝ)) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_ne_zero, htpos.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [h1]
    field_simp [hNpos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (t : ℝ))).ne']
  rw [hsqrt_rel, mul_assoc, mul_add, ← hp1, ← hp2, hsum_even a, hsum_even b]
  have hadd_n :
      (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          Real.cos ((k : ℝ) * Real.pi * a / (N : ℝ))) +
      (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          Real.cos ((k : ℝ) * Real.pi * b / (N : ℝ))) =
      ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
        (Real.cos ((k : ℝ) * Real.pi * a / (N : ℝ)) + Real.cos ((k : ℝ) * Real.pi * b / (N : ℝ))) := by
    rw [← (hsum_n a).tsum_add (hsum_n b)]
    refine tsum_congr fun k => by ring
  have hcombine :
      (2 * ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          Real.cos ((k : ℝ) * Real.pi * a / (N : ℝ))) - 1 +
      ((2 * ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          Real.cos ((k : ℝ) * Real.pi * b / (N : ℝ))) - 1) =
      2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          (Real.cos ((k : ℝ) * Real.pi * a / (N : ℝ)) + Real.cos ((k : ℝ) * Real.pi * b / (N : ℝ)))) - 2 := by
    linarith [hadd_n]
  rw [hcombine]
  set S : ℝ := ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) *
      (Real.cos ((k : ℝ) * Real.pi * a / (N : ℝ)) + Real.cos ((k : ℝ) * Real.pi * b / (N : ℝ)))
  change (1 / (2 * (N : ℝ))) * (2 * S - 2) = -(1 / (N : ℝ)) + (1 / (N : ℝ)) * S
  field_simp [hNpos.ne']
  ring

/-! ## Section 3: Erratum `e002` — Refutation of Lemma 4's `O(e^{-π² t / 2})` remainder -/

/-- Exact value of `3 * α^L` at `N = 2, i = j = 0`: `1 / 2 + (1 / 2) * (1 / 4)^t`. -/
theorem three_alphaLDiag_N2_eq (t : ℕ) :
    3 * alphaLDiag t (0 : Fin 2) (0 : Fin 2) = 1 / 2 + (1 / 2) * (1 / 4 : ℝ) ^ t := by
  rw [alphaL_formula (by omega) t (0 : Fin 2) (0 : Fin 2)]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  have hcos1 : Real.cos (Real.pi * (1 : ℝ) * (0 - 0) / 2) = 1 := by simp
  have hcos2 : Real.cos (Real.pi * (1 : ℝ) * (0 + 0 + 1) / 2) = 0 := by
    have : Real.pi * (1 : ℝ) * (0 + 0 + 1) / 2 = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
  have hlam : slrwLambda 2 1 = 1 / 2 := by
    rw [slrwLambda_eq]
    have : Real.pi * (1 : ℝ) / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
    push_cast
    rw [this, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [hcos1, hcos2, hlam, pow_mul]
  norm_num

/-- Lower bound on `poissonApprox3 2 0 0 t` for all `t ≥ 1`: every term in the
infinite cosine series has `1 + cos (k π / 2) ≥ 0`, so keeping just the `k = 1`
term gives `poissonApprox3 2 0 0 t ≥ 1 / 2 + (1 / 2) * exp (-π² t / 8)`. -/
theorem poissonApprox3_N2_ge (t : ℕ) (ht : 0 < t) :
    1 / 2 + (1 / 2) * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 8)) ≤
      poissonApprox3 2 (0 : Fin 2) (0 : Fin 2) t := by
  rw [poissonApprox3_eq_gaussian_cosine_tsum 2 (by omega) (0 : Fin 2) (0 : Fin 2) t ht]
  let g : ℕ → ℝ := fun k =>
    Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (2 : ℝ) ^ 2)) *
      (Real.cos ((k : ℝ) * Real.pi * (0 - 0) / 2) +
       Real.cos ((k : ℝ) * Real.pi * (0 + 0 + 1) / 2))
  have hsum : Summable g := by
    have hc : 0 < Real.pi ^ 2 * (t : ℝ) / 8 := by positivity
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 8) * (k : ℝ) ^ 2))
      ((summable_exp_neg_mul_nat_sq hc).mul_left 2) fun k => ?_
    simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have harg : -((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (2 : ℝ) ^ 2) =
        -(Real.pi ^ 2 * (t : ℝ) / 8) * (k : ℝ) ^ 2 := by ring
    rw [harg]
    have hcos : |Real.cos ((k : ℝ) * Real.pi * (0 - 0) / 2) +
        Real.cos ((k : ℝ) * Real.pi * (0 + 0 + 1) / 2)| ≤ 2 := by
      calc
        |Real.cos _ + Real.cos _| ≤ |Real.cos _| + |Real.cos _| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    nlinarith [Real.exp_pos (-(Real.pi ^ 2 * (t : ℝ) / 8) * (k : ℝ) ^ 2)]
  have hnn : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    simp only [g, sub_self, mul_zero, zero_div, Real.cos_zero]
    have hc : -1 ≤ Real.cos ((k : ℝ) * Real.pi * (0 + 0 + 1) / 2) := Real.neg_one_le_cos _
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hge : g 0 + g 1 ≤ ∑' k : ℕ, g k := by
    have h2 : ∑ k ∈ ({0, 1} : Finset ℕ), g k ≤ ∑' k : ℕ, g k :=
      hsum.sum_le_tsum {0, 1} (fun k _ => hnn k)
    simpa [Finset.sum_pair] using h2
  have hg0 : g 0 = 2 := by simp [g]; norm_num
  have hg1 : g 1 = Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 8)) := by
    simp only [g, Nat.cast_one, one_pow, one_mul, sub_self, mul_zero, zero_div, Real.cos_zero]
    have hpi2 : Real.pi * (0 + 0 + 1) / 2 = Real.pi / 2 := by ring
    rw [hpi2, Real.cos_pi_div_two, add_zero, mul_one]
    congr 1; ring
  have hrhs_eq :
      -(1 / ((2 : ℕ) : ℝ)) + 1 / ((2 : ℕ) : ℝ) *
        ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * ((2 : ℕ) : ℝ) ^ 2)) *
          (Real.cos ((k : ℝ) * Real.pi * ((((0 : Fin 2).val : ℝ) - ((0 : Fin 2).val : ℝ))) / ((2 : ℕ) : ℝ)) +
           Real.cos ((k : ℝ) * Real.pi * ((((0 : Fin 2).val : ℝ) + ((0 : Fin 2).val : ℝ) + 1)) / ((2 : ℕ) : ℝ))) =
      -(1 / 2) + 1 / 2 * ∑' k : ℕ, g k := by
    simp only [g, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
  rw [hrhs_eq]
  rw [hg0, hg1] at hge
  linarith

/-- **Erratum `e002` (Refutation of Lemma 4's `O(e^{-π² t / 2})` and Eq. (19)'s
`O(e^{-π² d})` remainders)**:
At `N = 2, i = j = 0`, the exact difference `poissonApprox 2 0 0 t - α^L(t)` is
at least `(1 / 6) * (exp (-π² t / 8) - 4^{-t})`, which decays like
`exp (-π² t / 8)` and exceeds EVERY constant multiple of `exp (-π² t / 2)`
(and `exp (-π² (2t + 1))`) for sufficiently large `t`. -/
theorem erratum_e002_lemma4_exp_remainder_refutation :
    (∀ t : ℕ, 0 < t →
      (1 / 6) * (Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 8)) - (1 / 4 : ℝ) ^ t) ≤
        poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t - alphaLDiag t (0 : Fin 2) (0 : Fin 2)) ∧
    (¬ ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      |alphaLDiag t (0 : Fin 2) (0 : Fin 2) - poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t| ≤
        C * Real.exp (-(Real.pi ^ 2 / 2 * (t : ℝ)))) ∧
    (¬ ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      |alphaLDiag t (0 : Fin 2) (0 : Fin 2) - poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t| ≤
        C * Real.exp (-(Real.pi ^ 2 * (2 * (t : ℝ) + 1)))) := by
  have hgap : ∀ t : ℕ, 0 < t →
      (1 / 6) * (Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 8)) - (1 / 4 : ℝ) ^ t) ≤
        poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t - alphaLDiag t (0 : Fin 2) (0 : Fin 2) := by
    intro t ht
    have h1 := three_alphaLDiag_N2_eq t
    have h2 := poissonApprox3_N2_ge t ht
    unfold poissonApprox
    linarith
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hpi_gt : 3.14 < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi8 : Real.pi ^ 2 / 8 < 1.25 := by nlinarith
  have hlog4 : 1.38 < Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have h4_eq : ∀ t : ℕ, (1 / 4 : ℝ) ^ t = Real.exp (-Real.log 4 * (t : ℝ)) := by
    intro t
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow,
        show ((4 : ℝ) ^ t)⁻¹ = Real.exp (-(t : ℝ) * Real.log 4) by
          rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    congr 1; ring
  have hno_half : ¬ ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      |alphaLDiag t (0 : Fin 2) (0 : Fin 2) - poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t| ≤
        C * Real.exp (-(Real.pi ^ 2 / 2 * (t : ℝ))) := by
    rintro ⟨C, hC⟩
    -- Choose t large enough that (1/4)^t ≤ (1/2) exp (-π² t / 8) and 12 * max C 1 < exp (3 π² t / 8)
    let t0 : ℕ := max 10 (Nat.ceil (12 * max C 1))
    have ht0 : 1 ≤ t0 := by omega
    have hbound := hC t0 ht0
    have hlow := hgap t0 (by omega)
    have habs : poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t0 - alphaLDiag t0 (0 : Fin 2) (0 : Fin 2) ≤
        |alphaLDiag t0 (0 : Fin 2) (0 : Fin 2) - poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hdom : (1 / 4 : ℝ) ^ t0 ≤ (1 / 2) * Real.exp (-(Real.pi ^ 2 * (t0 : ℝ) / 8)) := by
      rw [h4_eq t0]
      have ht10 : (10 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast le_max_left 10 _
      have hdiff : (1 : ℝ) ≤ (Real.log 4 - Real.pi ^ 2 / 8) * (t0 : ℝ) := by nlinarith
      have h2le : (2 : ℝ) ≤ Real.exp ((Real.log 4 - Real.pi ^ 2 / 8) * (t0 : ℝ)) := by
        linarith [Real.add_one_le_exp ((Real.log 4 - Real.pi ^ 2 / 8) * (t0 : ℝ))]
      have hprod : Real.exp (-Real.log 4 * (t0 : ℝ)) *
          Real.exp ((Real.log 4 - Real.pi ^ 2 / 8) * (t0 : ℝ)) =
          Real.exp (-(Real.pi ^ 2 * (t0 : ℝ) / 8)) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-Real.log 4 * (t0 : ℝ))]
    have hcomb : (1 / 12) * Real.exp (-(Real.pi ^ 2 * (t0 : ℝ) / 8)) ≤
        C * Real.exp (-(Real.pi ^ 2 / 2 * (t0 : ℝ))) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (Real.exp_pos (Real.pi ^ 2 / 2 * (t0 : ℝ))).le
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one] at hmul
    have hexp_arg : -(Real.pi ^ 2 * (t0 : ℝ) / 8) + Real.pi ^ 2 / 2 * (t0 : ℝ) =
        3 * Real.pi ^ 2 / 8 * (t0 : ℝ) := by ring
    rw [hexp_arg] at hmul
    have hpi3 : (3 : ℝ) ≤ 3 * Real.pi ^ 2 / 8 := by nlinarith
    have ht_ge : 12 * max C 1 ≤ (t0 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 10 _)
    have hlin : (t0 : ℝ) < Real.exp (3 * Real.pi ^ 2 / 8 * (t0 : ℝ)) := by
      have h1 := Real.add_one_le_exp (3 * Real.pi ^ 2 / 8 * (t0 : ℝ))
      have ht_pos : (0 : ℝ) < (t0 : ℝ) := by exact_mod_cast (by omega : 0 < t0)
      nlinarith
    have hCmax : C ≤ max C 1 := le_max_left C 1
    have h1max : 1 ≤ max C 1 := le_max_right C 1
    linarith
  refine ⟨hgap, hno_half, ?_⟩
  rintro ⟨C, hC⟩
  apply hno_half
  refine ⟨max C 0, fun t ht => ?_⟩
  have h1 := hC t ht
  have hexp_le : Real.exp (-(Real.pi ^ 2 * (2 * (t : ℝ) + 1))) ≤
      Real.exp (-(Real.pi ^ 2 / 2 * (t : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith
  have hC0 : C ≤ max C 0 := le_max_left C 0
  have hmax0 : 0 ≤ max C 0 := le_max_right C 0
  calc
    |alphaLDiag t (0 : Fin 2) (0 : Fin 2) - poissonApprox 2 (0 : Fin 2) (0 : Fin 2) t|
      ≤ C * Real.exp (-(Real.pi ^ 2 * (2 * (t : ℝ) + 1))) := h1
    _ ≤ max C 0 * Real.exp (-(Real.pi ^ 2 * (2 * (t : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hC0 (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (-(Real.pi ^ 2 / 2 * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le hmax0

/-! ## Section 4: Repaired Lemma 4 — Uniform `O(t^{-3/2} + e^{-2t} + e^{-π² t / 2})` bound -/

/-- **Repaired Lemma 4 (Uniform Poisson-summation error bound for ALL `N ≥ 1`,
`t ≥ 1`, `i, j : Fin N`)**:
Replaces the false `O(e^{-π² t / 2})` error of Lemma 4 (Eqs. (F1), (F4)–(F7))
and `O(e^{-π² d})` of Eq. (19) with the true uniform bound
`|3 α^L(N, i, j, t) - poissonApprox3 N i j t| ≤ 24 / (π * t * √t) + 2 exp (-2t) + (2/N + 6 √2 / (π √t)) exp (-π² t / 2)`. -/
theorem repaired_lemma4_poisson_error_bound (N : ℕ) (hN : 0 < N)
    (i j : Fin N) (t : ℕ) (ht : 0 < t) :
    |3 * alphaLDiag t i j - poissonApprox3 N i j t| ≤
      24 / (Real.pi * (t : ℝ) * Real.sqrt (t : ℝ)) +
      2 * Real.exp (-2 * (t : ℝ)) +
      (2 / (N : ℝ) + 6 * Real.sqrt 2 / (Real.pi * Real.sqrt (t : ℝ))) *
        Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set a : ℝ := (i.val : ℝ) - (j.val : ℝ)
  set b : ℝ := (i.val : ℝ) + (j.val : ℝ) + 1
  let w : ℕ → ℝ := fun k =>
    Real.cos ((k : ℝ) * Real.pi * a / (N : ℝ)) + Real.cos ((k : ℝ) * Real.pi * b / (N : ℝ))
  have hw_abs : ∀ k : ℕ, |w k| ≤ 2 := fun k => by
    calc
      |w k| ≤ |Real.cos _| + |Real.cos _| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  -- Rewrite 3 * alphaLDiag using k = 1..N-1
  have hL : 3 * alphaLDiag t i j =
      1 / (N : ℝ) + (1 / (N : ℝ)) *
        ∑ k ∈ Finset.Ico 1 N, w k * (Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t) := by
    rw [alphaL_formula hN t i j, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [slrwLambda_eq]
    have hpow : (Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ))) ^ 2) ^ (2 * t) =
        (Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t) := by
      rw [← pow_mul]; congr 1; ring
    have harg1 : Real.pi * (k : ℝ) * a / (N : ℝ) = (k : ℝ) * Real.pi * a / (N : ℝ) := by ring
    have harg2 : Real.pi * (k : ℝ) * b / (N : ℝ) = (k : ℝ) * Real.pi * b / (N : ℝ) := by ring
    simp only [w]
    rw [hpow, harg1, harg2]
    ring
  -- Rewrite poissonApprox3 by splitting k = 0, 1..N-1, and k ≥ N
  let g : ℕ → ℝ := fun k =>
    Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) * w k
  have hc2 : 0 < Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2) := by positivity
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2))
      ((summable_exp_neg_mul_nat_sq hc2).mul_left 2) fun k => ?_
    simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have harg : -((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2) =
        -(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2 := by ring
    rw [harg]
    nlinarith [hw_abs k, Real.exp_pos (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2)]
  have hP : poissonApprox3 N i j t =
      1 / (N : ℝ) + (1 / (N : ℝ)) * (∑ k ∈ Finset.Ico 1 N, g k) +
      (1 / (N : ℝ)) * (∑' m : ℕ, g (m + N)) := by
    rw [poissonApprox3_eq_gaussian_cosine_tsum N hN i j t ht]
    change -(1 / (N : ℝ)) + 1 / (N : ℝ) * ∑' k : ℕ, g k = _
    rw [← hg_sum.sum_add_tsum_nat_add N]
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hg0 : g 0 = 2 := by simp [g, w]; norm_num
    rw [hg0]
    ring
  -- Express the difference as finite Gaussian-replacement error + infinite tail
  have hdiff : 3 * alphaLDiag t i j - poissonApprox3 N i j t =
      (1 / (N : ℝ)) *
        (∑ k ∈ Finset.Ico 1 N,
          w k * ((Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t) -
            Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)))) -
      (1 / (N : ℝ)) * (∑' m : ℕ, g (m + N)) := by
    rw [hL, hP]
    have hsub :
        (∑ k ∈ Finset.Ico 1 N, w k * (Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t)) -
        (∑ k ∈ Finset.Ico 1 N, g k) =
        ∑ k ∈ Finset.Ico 1 N,
          w k * ((Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t) -
            Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp only [g]; ring
    linarith [congrArg (fun z => (1 / (N : ℝ)) * z) hsub]
  -- Bound Part 1: finite sum over k ∈ Ico 1 N
  have hpart1 :
      |(1 / (N : ℝ)) *
        ∑ k ∈ Finset.Ico 1 N,
          w k * ((Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t) -
            Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)))| ≤
      24 / (Real.pi * (t : ℝ) * Real.sqrt (t : ℝ)) + 2 * Real.exp (-2 * (t : ℝ)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    have hterm : ∀ k ∈ Finset.Ico 1 N,
        |w k * ((Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t) -
          Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)))| ≤
        (4 / (t : ℝ)) * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2) +
          2 * Real.exp (-2 * (t : ℝ)) := by
      intro k hk
      set x : ℝ := Real.pi * (k : ℝ) / (2 * (N : ℝ))
      have hx0 : 0 ≤ x := by positivity
      have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
      have hx_pi2 : x ≤ Real.pi / 2 := by
        have : x = (Real.pi / 2) * ((k : ℝ) / (N : ℝ)) := by simp only [x]; ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hNpos).mpr hk_lt.le)
      have harg_x : -((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2) =
          -2 * (t : ℝ) * x ^ 2 := by simp only [x]; ring
      rw [harg_x, abs_mul, abs_sub_comm]
      by_cases hx1 : x ≤ 1
      · have hb := exp_sub_cos_pow_bound t hx0 hx1
        rw [abs_of_nonneg hb.1]
        have htx : (t : ℝ) * x ^ 4 * Real.exp (-2 * (t : ℝ) * x ^ 2) ≤
            (2 / (t : ℝ)) * Real.exp (-(t : ℝ) * x ^ 2) := by
          have hz := sq_le_two_exp (show 0 ≤ (t : ℝ) * x ^ 2 by positivity)
          have hmul := mul_le_mul_of_nonneg_right hz (Real.exp_pos (-2 * (t : ℝ) * x ^ 2)).le
          have hexp_comb : 2 * Real.exp ((t : ℝ) * x ^ 2) * Real.exp (-2 * (t : ℝ) * x ^ 2) =
              2 * Real.exp (-(t : ℝ) * x ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [hexp_comb] at hmul
          have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr htpos.le)
          have hlhs : (t : ℝ)⁻¹ * (((t : ℝ) * x ^ 2) ^ 2 * Real.exp (-2 * (t : ℝ) * x ^ 2)) =
              (t : ℝ) * x ^ 4 * Real.exp (-2 * (t : ℝ) * x ^ 2) := by
            field_simp [htpos.ne']
          have hrhs : (t : ℝ)⁻¹ * (2 * Real.exp (-(t : ℝ) * x ^ 2)) =
              (2 / (t : ℝ)) * Real.exp (-(t : ℝ) * x ^ 2) := by ring
          linarith
        have hx_exp : -(t : ℝ) * x ^ 2 = -(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2 := by
          simp only [x]; ring
        rw [hx_exp] at htx
        have hmul2 : |w k| * (Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t)) ≤
            (4 / (t : ℝ)) * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2) := by
          calc
            |w k| * (Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t))
              ≤ 2 * (Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t)) :=
                mul_le_mul_of_nonneg_right (hw_abs k) hb.1
            _ ≤ 2 * ((2 / (t : ℝ)) * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (le_trans hb.2 htx) (by norm_num)
            _ = (4 / (t : ℝ)) * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2) := by ring
        have hpos2 : 0 ≤ 2 * Real.exp (-2 * (t : ℝ)) := by positivity
        linarith
      · push Not at hx1
        have hcos_nn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx_pi2⟩
        have hpow_ub : (Real.cos x) ^ (4 * t) ≤ Real.exp (-2 * (t : ℝ) * x ^ 2) := by
          calc
            (Real.cos x) ^ (4 * t) ≤ (Real.exp (-(x ^ 2 / 2))) ^ (4 * t) :=
              pow_le_pow_left₀ hcos_nn (cos_le_exp_neg_sq_div_two hx0 hx_pi2) (4 * t)
            _ = Real.exp ((4 * t : ℕ) * (-(x ^ 2 / 2))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-2 * (t : ℝ) * x ^ 2) := by push_cast; ring_nf
        have hnn : 0 ≤ Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t) := by linarith
        rw [abs_of_nonneg hnn]
        have hle_exp : Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t) ≤
            Real.exp (-2 * (t : ℝ)) := by
          have hx2 : 1 ≤ x ^ 2 := by nlinarith
          have h1 : Real.exp (-2 * (t : ℝ) * x ^ 2) ≤ Real.exp (-2 * (t : ℝ)) := by
            apply Real.exp_le_exp.mpr
            nlinarith
          have h2 : 0 ≤ (Real.cos x) ^ (4 * t) := pow_nonneg hcos_nn _
          linarith
        have hmul2 : |w k| * (Real.exp (-2 * (t : ℝ) * x ^ 2) - (Real.cos x) ^ (4 * t)) ≤
            2 * Real.exp (-2 * (t : ℝ)) :=
          le_trans (mul_le_mul_of_nonneg_right (hw_abs k) hnn)
            (mul_le_mul_of_nonneg_left hle_exp (by norm_num))
        have hpos1 : 0 ≤ (4 / (t : ℝ)) * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2) := by
          positivity
        linarith
    calc
      (1 / (N : ℝ)) * |∑ k ∈ Finset.Ico 1 N, _|
        ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N,
            |w k * ((Real.cos (Real.pi * (k : ℝ) / (2 * (N : ℝ)))) ^ (4 * t) -
              Real.exp (-((k : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N,
            ((4 / (t : ℝ)) * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2) +
              2 * Real.exp (-2 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (1 / (N : ℝ)) * ((4 / (t : ℝ)) *
            ∑ k ∈ Finset.Ico 1 N, Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) * (k : ℝ) ^ 2) +
            ((Finset.Ico 1 N).card : ℝ) * (2 * Real.exp (-2 * (t : ℝ)))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (N : ℝ)) * ((4 / (t : ℝ)) * (3 / Real.sqrt (Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2))) +
            (N : ℝ) * (2 * Real.exp (-2 * (t : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub : Finset.Ico 1 N ⊆ Finset.Icc 1 N := fun k hk => by
              simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
            exact le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le)
              (sum_exp_neg_mul_sq_le _ (by positivity) N)
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]
            exact_mod_cast (by omega : N - 1 ≤ N)
      _ = 24 / (Real.pi * (t : ℝ) * Real.sqrt (t : ℝ)) + 2 * Real.exp (-2 * (t : ℝ)) := by
          have hsq : Real.sqrt (Real.pi ^ 2 * (t : ℝ) / (4 * (N : ℝ) ^ 2)) =
              Real.pi * Real.sqrt (t : ℝ) / (2 * (N : ℝ)) := by
            have h4 : (4 : ℝ) * (N : ℝ) ^ 2 = (2 * (N : ℝ)) ^ 2 := by ring
            rw [h4, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
                Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq (by positivity)]
          rw [hsq]
          field_simp [hNpos.ne', Real.pi_ne_zero, htpos.ne', (Real.sqrt_pos.mpr htpos).ne']
          ring
  -- Bound Part 2: infinite Gaussian tail m ≥ 0 (k = m + N ≥ N)
  have hpart2 :
      |(1 / (N : ℝ)) * ∑' m : ℕ, g (m + N)| ≤
      (2 / (N : ℝ) + 6 * Real.sqrt 2 / (Real.pi * Real.sqrt (t : ℝ))) *
        Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    have hg_shift : Summable fun m : ℕ => g (m + N) := (summable_nat_add_iff N).mpr hg_sum
    have habs_tsum : |∑' m : ℕ, g (m + N)| ≤ ∑' m : ℕ, |g (m + N)| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg_shift.norm
    have hdom : ∀ m : ℕ, |g (m + N)| ≤
        2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) *
          Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (m : ℝ) ^ 2) := by
      intro m
      simp only [g, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsq : ((m : ℝ) + (N : ℝ)) ^ 2 ≥ (N : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
        have hmn : 0 ≤ (m : ℝ) * (N : ℝ) := by positivity
        nlinarith
      have hexp_le :
          Real.exp (-(((m + N : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2)) ≤
          Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) *
            Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (m : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hrew : -(Real.pi ^ 2 * (t : ℝ) / 2) +
            -(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (m : ℝ) ^ 2 =
            -(((N : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2 * (t : ℝ)) / (2 * (N : ℝ) ^ 2) := by
          field_simp [hNpos.ne']; ring
        rw [hrew]
        push_cast
        have hnum : ((N : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2 * (t : ℝ) ≤
            ((m : ℝ) + (N : ℝ)) ^ 2 * Real.pi ^ 2 * (t : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) htpos.le
        have hd : 0 < 2 * (N : ℝ) ^ 2 := by positivity
        exact div_le_div_of_nonneg_right (neg_le_neg hnum) hd.le
      calc
        Real.exp _ * |w (m + N)| ≤ Real.exp _ * 2 :=
          mul_le_mul_of_nonneg_left (hw_abs (m + N)) (Real.exp_pos _).le
        _ = 2 * Real.exp _ := mul_comm _ _
        _ ≤ 2 * (Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) *
              Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = _ := by ring
    have htsum_dom : ∑' m : ℕ, |g (m + N)| ≤
        2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) *
          (1 + 3 / Real.sqrt (Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2))) := by
      calc
        ∑' m : ℕ, |g (m + N)|
          ≤ ∑' m : ℕ, (2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2))) *
              Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (m : ℝ) ^ 2) :=
            hg_shift.abs.tsum_le_tsum hdom ((summable_exp_neg_mul_nat_sq hc2).mul_left _)
        _ = (2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2))) *
              ∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * (m : ℝ) ^ 2) :=
            tsum_mul_left
        _ = (2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2))) *
              (1 + ∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [(summable_exp_neg_mul_nat_sq hc2).tsum_eq_zero_add]
            simp
        _ ≤ (2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2))) *
              (1 + 3 / Real.sqrt (Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add_right (tsum_nat_exp_neg_mul_sq_le hc2) 1) (by positivity)
    have hsq2 : Real.sqrt (Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)) =
        Real.pi * Real.sqrt (t : ℝ) / (Real.sqrt 2 * (N : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq hNpos.le]
    calc
      (1 / (N : ℝ)) * |∑' m : ℕ, g (m + N)|
        ≤ (1 / (N : ℝ)) * (2 * Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) *
            (1 + 3 / Real.sqrt (Real.pi ^ 2 * (t : ℝ) / (2 * (N : ℝ) ^ 2)))) :=
          mul_le_mul_of_nonneg_left (le_trans habs_tsum htsum_dom) (by positivity)
      _ = (2 / (N : ℝ) + 6 * Real.sqrt 2 / (Real.pi * Real.sqrt (t : ℝ))) *
            Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) := by
          rw [hsq2]
          field_simp [hNpos.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr htpos).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          ring
  rw [hdiff]
  calc
    |(1 / (N : ℝ)) * _ - (1 / (N : ℝ)) * _|
      ≤ |(1 / (N : ℝ)) * _| + |(1 / (N : ℝ)) * _| := abs_sub _ _
    _ ≤ _ := add_le_add hpart1 hpart2

/-! ## Section 5: Exact `cosh` superharmonic upper bound on the reflecting SLRW -/

private theorem hasDerivAt_cosh_real (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have heq : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
  rw [heq]
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  convert ((h1.add h2).div_const 2) using 1
  rw [Real.sinh_eq]; ring

private theorem hasDerivAt_sinh_real (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have heq : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
  rw [heq]
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  convert ((h1.sub h2).div_const 2) using 1
  rw [Real.cosh_eq]; ring

private theorem sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- `sinh u ≤ u * cosh u` for `u ≥ 0`. -/
private theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  let g : ℝ → ℝ := fun v => v * Real.cosh v - Real.sinh v
  have hderiv : ∀ v : ℝ, HasDerivAt g (v * Real.sinh v) v := by
    intro v
    have h1 : HasDerivAt (fun t => t * Real.cosh t) (1 * Real.cosh v + v * Real.sinh v) v :=
      (hasDerivAt_id v).mul (hasDerivAt_cosh_real v)
    convert h1.sub (hasDerivAt_sinh_real v) using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · intro v _; exact (hderiv v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      rw [(hderiv v).deriv]
      exact mul_nonneg hv.le (sinh_nonneg_of_nonneg hv.le)
  have h0 : g 0 ≤ g u := hmono le_rfl hu hu
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- Elementary Gaussian upper bound `cosh u ≤ exp (u² / 2)` for all `u : ℝ`. -/
theorem cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices hpos : ∀ v : ℝ, 0 ≤ v → Real.cosh v ≤ Real.exp (v ^ 2 / 2) by
    rcases le_or_gt 0 u with hu | hu
    · exact hpos u hu
    · simpa [Real.cosh_neg, neg_sq] using hpos (-u) (by linarith)
  intro v hv
  let f : ℝ → ℝ := fun t => Real.cosh t * Real.exp (-(t ^ 2 / 2))
  have hderiv : ∀ t : ℝ, HasDerivAt f ((Real.sinh t - t * Real.cosh t) * Real.exp (-(t ^ 2 / 2))) t := by
    intro t
    have h1 : HasDerivAt Real.cosh (Real.sinh t) t := hasDerivAt_cosh_real t
    have h2 : HasDerivAt (fun s => -(s ^ 2 / 2)) (-t) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1
      ring
    convert h1.mul h2.exp using 1
    ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cosh.mul (Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg))).continuousOn
    · intro t _; exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [sinh_le_mul_cosh ht.le]) (Real.exp_pos _).le
  have hle : f v ≤ f 0 := hanti le_rfl hv hv
  simp only [f, Real.cosh_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (v ^ 2 / 2)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Nonnegativity of every entry of `slrwStep N` and its powers. -/
theorem slrwStep_entry_nonneg (N : ℕ) (i j : Fin N) : 0 ≤ slrwStep N i j := by
  dsimp [slrwStep, slrwEntry]
  have h1 : (0 : ℝ) ≤ if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 / 4 else 0 := by
    split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if i.val = j.val then 1 / 2 else 0 := by split_ifs <;> norm_num
  have h3 : (0 : ℝ) ≤ if i.val = 0 ∧ j.val = 0 then 1 / 4 else 0 := by split_ifs <;> norm_num
  have h4 : (0 : ℝ) ≤ if i.val + 1 = N ∧ j.val = i.val then 1 / 4 else 0 := by
    split_ifs <;> norm_num
  linarith

theorem slrwStep_pow_entry_nonneg (N : ℕ) (m : ℕ) (i j : Fin N) :
    0 ≤ (slrwStep N ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (slrwStep_entry_nonneg N k j)

/-- Exact identity `3 * alphaLDiag t i j = (slrwStep N ^ (2 * t)) i j` from
symmetry of `slrwStep N`. -/
theorem three_alphaLDiag_eq_slrwStep_pow_two_mul {N : ℕ} (_hN : 0 < N)
    (t : ℕ) (i j : Fin N) :
    3 * alphaLDiag t i j = (slrwStep N ^ (2 * t)) i j := by
  unfold alphaLDiag
  rw [show (3 : ℝ) * (1 / 3 * ∑ μ : Fin N, (slrwStep N ^ t) μ i * (slrwStep N ^ t) μ j) =
      ∑ μ : Fin N, (slrwStep N ^ t) μ i * (slrwStep N ^ t) μ j by ring]
  have hsymm : ∀ m : ℕ, (slrwStep N ^ m)ᵀ = slrwStep N ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.transpose_mul, ih, slrwStep_symm, ← pow_succ', ← pow_succ]
  have h2t : slrwStep N ^ (2 * t) = slrwStep N ^ t * slrwStep N ^ t := by
    rw [two_mul, pow_add]
  rw [h2t, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hT := congr_fun (congr_fun (hsymm t) μ) i
  rw [Matrix.transpose_apply] at hT
  rw [hT]

/-- Superharmonic `cosh` inequality for one step of the reflecting SLRW:
for every `N ≥ 1`, `μ : Fin N`, and `λ ≥ 0`,
`∑ ν, slrwStep N μ ν * cosh (λ * (ν + 1/2)) ≤ cosh (λ/2)² * cosh (λ * (μ + 1/2))`. -/
theorem slrwStep_cosh_superharmonic (N : ℕ) (hN : 0 < N) (μ : Fin N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ ν : Fin N, slrwStep N μ ν * Real.cosh (lam * ((ν.val : ℝ) + 1 / 2)) ≤
      (Real.cosh (lam / 2)) ^ 2 * Real.cosh (lam * ((μ.val : ℝ) + 1 / 2)) := by
  let g : ℕ → ℝ := fun k => Real.cosh (lam * ((k : ℝ) + 1 / 2))
  have happ := slrwStep_apply hN μ g
  change ∑ ν : Fin N, slrwStep N μ ν * g ν.val ≤ (Real.cosh (lam / 2)) ^ 2 * g μ.val
  rw [happ]
  have hid : ∀ u : ℝ,
      1 / 4 * Real.cosh (u - lam) + 1 / 2 * Real.cosh u + 1 / 4 * Real.cosh (u + lam) =
        (Real.cosh (lam / 2)) ^ 2 * Real.cosh u := by
    intro u
    simp only [Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    have hl : Real.exp lam = Real.exp (lam / 2) * Real.exp (lam / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hl, mul_inv]
    have hp : Real.exp (lam / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hu : Real.exp u ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hp, hu]
    ring
  have hcosh_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.cosh x ≤ Real.cosh y := by
    intro x y hx hxy
    have hmono : MonotoneOn Real.cosh (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
        (fun t _ => (hasDerivAt_cosh_real t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hasDerivAt_cosh_real t).deriv]
          exact sinh_nonneg_of_nonneg ht.le)
    exact hmono hx (le_trans hx hxy) hxy
  have hleft :
      (if 0 < μ.val then (1 : ℝ) / 4 * g (μ.val - 1) else 0) +
      (if μ.val = 0 then (1 : ℝ) / 4 * g 0 else 0) =
      1 / 4 * Real.cosh (lam * ((μ.val : ℝ) + 1 / 2) - lam) := by
    by_cases h0 : μ.val = 0
    · simp only [h0, lt_self_iff_false, ↓reduceIte, g, Nat.cast_zero, zero_add]
      have : lam * (1 / 2) - lam = -(lam * (1 / 2)) := by ring
      rw [this, Real.cosh_neg]
    · have hpos : 0 < μ.val := by omega
      simp only [hpos, h0, ↓reduceIte, add_zero, g]
      congr 2
      rw [Nat.cast_sub (by omega : 1 ≤ μ.val)]
      push_cast; ring
  have hright :
      (if μ.val + 1 < N then (1 : ℝ) / 4 * g (μ.val + 1) else 0) +
      (if μ.val + 1 = N then (1 : ℝ) / 4 * g μ.val else 0) ≤
      1 / 4 * Real.cosh (lam * ((μ.val : ℝ) + 1 / 2) + lam) := by
    by_cases htop : μ.val + 1 = N
    · simp only [htop, lt_self_iff_false, ↓reduceIte, zero_add, g]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact hcosh_mono _ _ (by positivity) (by linarith)
    · have hlt : μ.val + 1 < N := by omega
      simp only [hlt, htop, ↓reduceIte, add_zero, g]
      apply le_of_eq
      congr 2; push_cast; ring
  have hspec := hid (lam * ((μ.val : ℝ) + 1 / 2))
  linarith [hleft, hright, hspec]

/-- **Exact `cosh`-Chernoff upper bound on endpoint SLRW collision `3 α^L(N, 0, N-1, t)`**:
For EVERY `N ≥ 1` and `t : ℕ`,
`3 * alphaLDiag t ⟨0, hN⟩ ⟨N - 1, _⟩ ≤ 2 * exp (-2 * (N - 1/2)² / (4 t + 1))`. -/
theorem alphaLDiag_endpoints_le_exp (N : ℕ) (hN : 0 < N) (t : ℕ) :
    3 * alphaLDiag t ⟨0, hN⟩ ⟨N - 1, by omega⟩ ≤
      2 * Real.exp (-(2 * ((N : ℝ) - 1 / 2) ^ 2 / (4 * (t : ℝ) + 1))) := by
  have hiter : ∀ (m : ℕ) (lam : ℝ), 0 ≤ lam → ∀ μ : Fin N,
      ∑ ν : Fin N, (slrwStep N ^ m) μ ν * Real.cosh (lam * ((ν.val : ℝ) + 1 / 2)) ≤
        (Real.cosh (lam / 2)) ^ (2 * m) * Real.cosh (lam * ((μ.val : ℝ) + 1 / 2)) := by
    intro m lam hlam
    induction m with
    | zero =>
      intro μ
      simp [Matrix.one_apply]
    | succ m ih =>
      intro μ
      rw [pow_succ']
      calc
        ∑ ν : Fin N, (slrwStep N * slrwStep N ^ m) μ ν * Real.cosh (lam * ((ν.val : ℝ) + 1 / 2))
          = ∑ k : Fin N, slrwStep N μ k *
              ∑ ν : Fin N, (slrwStep N ^ m) k ν * Real.cosh (lam * ((ν.val : ℝ) + 1 / 2)) := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ν _ => by ring
        _ ≤ ∑ k : Fin N, slrwStep N μ k *
              ((Real.cosh (lam / 2)) ^ (2 * m) * Real.cosh (lam * ((k.val : ℝ) + 1 / 2))) := by
            refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (ih k) (slrwStep_entry_nonneg N μ k)
        _ = (Real.cosh (lam / 2)) ^ (2 * m) *
              ∑ k : Fin N, slrwStep N μ k * Real.cosh (lam * ((k.val : ℝ) + 1 / 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (Real.cosh (lam / 2)) ^ (2 * m) *
              ((Real.cosh (lam / 2)) ^ 2 * Real.cosh (lam * ((μ.val : ℝ) + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (slrwStep_cosh_superharmonic N hN μ hlam) (by positivity)
        _ = (Real.cosh (lam / 2)) ^ (2 * (m + 1)) * Real.cosh (lam * ((μ.val : ℝ) + 1 / 2)) := by
            have hpow : 2 * (m + 1) = 2 * m + 2 := by ring
            rw [hpow, pow_add]; ring
  set lam : ℝ := 4 * ((N : ℝ) - 1 / 2) / (4 * (t : ℝ) + 1)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (by positivity)
  have hbound := hiter (2 * t) lam hlam ⟨0, hN⟩
  have hsingle :
      (slrwStep N ^ (2 * t)) ⟨0, hN⟩ ⟨N - 1, by omega⟩ *
        Real.cosh (lam * (((N - 1 : ℕ) : ℝ) + 1 / 2)) ≤
      ∑ ν : Fin N, (slrwStep N ^ (2 * t)) ⟨0, hN⟩ ν *
        Real.cosh (lam * ((ν.val : ℝ) + 1 / 2)) := by
    refine Finset.single_le_sum (f := fun ν : Fin N =>
      (slrwStep N ^ (2 * t)) ⟨0, hN⟩ ν * Real.cosh (lam * ((ν.val : ℝ) + 1 / 2)))
      (fun ν _ => mul_nonneg (slrwStep_pow_entry_nonneg N (2 * t) _ ν) (Real.cosh_pos _).le)
      (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))
  have hcomb := le_trans hsingle hbound
  have hNcast : (((N - 1 : ℕ) : ℝ) + 1 / 2) = (N : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  have h0cast : (((0 : ℕ) : ℝ) + 1 / 2) = 1 / 2 := by norm_num
  rw [hNcast, h0cast, ← three_alphaLDiag_eq_slrwStep_pow_two_mul hN] at hcomb
  have hcosh_lb : Real.exp (lam * ((N : ℝ) - 1 / 2)) / 2 ≤
      Real.cosh (lam * ((N : ℝ) - 1 / 2)) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(lam * ((N : ℝ) - 1 / 2)))
    linarith
  have hcosh_ub : (Real.cosh (lam / 2)) ^ (2 * (2 * t)) * Real.cosh (lam * (1 / 2)) ≤
      Real.exp ((4 * (t : ℝ) + 1) * lam ^ 2 / 8) := by
    have hpow : (Real.cosh (lam / 2)) ^ (2 * (2 * t)) * Real.cosh (lam * (1 / 2)) =
        (Real.cosh (lam / 2)) ^ (4 * t + 1) := by
      have : lam * (1 / 2) = lam / 2 := by ring
      rw [this, pow_succ]; congr 2; ring
    rw [hpow]
    calc
      (Real.cosh (lam / 2)) ^ (4 * t + 1)
        ≤ (Real.exp ((lam / 2) ^ 2 / 2)) ^ (4 * t + 1) :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_half_sq (lam / 2)) _
      _ = Real.exp (((4 * t + 1 : ℕ) : ℝ) * ((lam / 2) ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((4 * (t : ℝ) + 1) * lam ^ 2 / 8) := by congr 1; push_cast; ring
  have halpha_nn : 0 ≤ 3 * alphaLDiag t ⟨0, hN⟩ ⟨N - 1, by omega⟩ := by
    rw [three_alphaLDiag_eq_slrwStep_pow_two_mul hN]
    exact slrwStep_pow_entry_nonneg N (2 * t) _ _
  have hstep :
      3 * alphaLDiag t ⟨0, hN⟩ ⟨N - 1, by omega⟩ * (Real.exp (lam * ((N : ℝ) - 1 / 2)) / 2) ≤
        Real.exp ((4 * (t : ℝ) + 1) * lam ^ 2 / 8) :=
    le_trans (mul_le_mul_of_nonneg_left hcosh_lb halpha_nn) (le_trans hcomb hcosh_ub)
  have hmul := mul_le_mul_of_nonneg_right hstep
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (-(lam * ((N : ℝ) - 1 / 2)))).le)
  have hlhs :
      3 * alphaLDiag t ⟨0, hN⟩ ⟨N - 1, by omega⟩ * (Real.exp (lam * ((N : ℝ) - 1 / 2)) / 2) *
        (2 * Real.exp (-(lam * ((N : ℝ) - 1 / 2)))) =
      3 * alphaLDiag t ⟨0, hN⟩ ⟨N - 1, by omega⟩ := by
    have hcancel : Real.exp (lam * ((N : ℝ) - 1 / 2)) * Real.exp (-(lam * ((N : ℝ) - 1 / 2))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      _ = 3 * alphaLDiag t ⟨0, hN⟩ ⟨N - 1, by omega⟩ *
            (Real.exp (lam * ((N : ℝ) - 1 / 2)) * Real.exp (-(lam * ((N : ℝ) - 1 / 2)))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hrhs :
      Real.exp ((4 * (t : ℝ) + 1) * lam ^ 2 / 8) * (2 * Real.exp (-(lam * ((N : ℝ) - 1 / 2)))) =
      2 * Real.exp (-(2 * ((N : ℝ) - 1 / 2) ^ 2 / (4 * (t : ℝ) + 1))) := by
    rw [mul_comm (2 : ℝ), ← mul_assoc, ← Real.exp_add, mul_comm _ (2 : ℝ)]
    congr 2
    have h4t : (4 * (t : ℝ) + 1) ≠ 0 := by positivity
    simp only [lam]
    field_simp [h4t]
    ring
  linarith

/-! ## Section 6: Repaired Lemma 5 & Erratum `e004` (Theorem 1 Refutation & Repair) -/

/-- **Repaired App. F Eq. (F10) algebraic identity**:
The paper's Eq. (F10) misprints `-(i - j)` instead of `+(i - j)` in the
factorization of `(2Nq + d)² - (2Nk + d)²`. -/
theorem repaired_eq_F10_exponent_identity (N k q : ℤ) (d t : ℝ) (ht : t ≠ 0) :
    ((2 * (N : ℝ) * (q : ℝ) + d) ^ 2 - (2 * (N : ℝ) * (k : ℝ) + d) ^ 2) / (2 * t) =
      -(2 * (N : ℝ) * ((k : ℝ) - (q : ℝ)) * ((N : ℝ) * ((q : ℝ) + (k : ℝ)) + d)) / t := by
  field_simp [ht]
  ring

/-- **Lower bound on `poissonApprox3` from its `k = 0` Gaussian term**:
Since every summand in `poissonApprox3` is strictly positive, dropping `k ≠ 0`
and the `b`-term gives `poissonApprox3 N i j t ≥ exp (-(i - j)² / (2t)) / √(2 π t)`. -/
theorem poissonApprox3_ge_zero_mode (N : ℕ) (hN : 0 < N) (i j : Fin N)
    (t : ℕ) (ht : 0 < t) :
    Real.exp (-(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ))) /
        Real.sqrt (2 * Real.pi * (t : ℝ)) ≤
      poissonApprox3 N i j t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  unfold poissonApprox3
  have hsum_z : ∀ d : ℝ, Summable fun k : ℤ =>
      Real.exp (-((2 * (N : ℝ) * (k : ℝ) + d) ^ 2) / (2 * (t : ℝ))) := by
    intro d
    have hc : 0 < 2 * (N : ℝ) ^ 2 / (t : ℝ) := by positivity
    have hrew : (fun k : ℤ => Real.exp (-((2 * (N : ℝ) * (k : ℝ) + d) ^ 2) / (2 * (t : ℝ)))) =
        fun k : ℤ => Real.exp (-(2 * (N : ℝ) ^ 2 / (t : ℝ)) * ((k : ℝ) + d / (2 * (N : ℝ))) ^ 2) := by
      ext k; congr 1; field_simp [hNpos.ne', htpos.ne']
    rw [hrew]
    exact summable_exp_neg_mul_shift_sq hc (d / (2 * (N : ℝ)))
  have hsum := (hsum_z ((i.val : ℝ) - (j.val : ℝ))).add (hsum_z ((i.val : ℝ) + (j.val : ℝ) + 1))
  have h0 :
      Real.exp (-(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ))) ≤
      ∑' k : ℤ,
        (Real.exp (-((2 * (N : ℝ) * (k : ℝ) + ((i.val : ℝ) - (j.val : ℝ))) ^ 2) / (2 * (t : ℝ))) +
         Real.exp (-((2 * (N : ℝ) * (k : ℝ) + ((i.val : ℝ) + (j.val : ℝ) + 1)) ^ 2) / (2 * (t : ℝ)))) := by
    have hle := hsum.le_tsum (0 : ℤ) (fun k _ => by positivity)
    have h0eq :
        Real.exp (-((2 * (N : ℝ) * ((0 : ℤ) : ℝ) + ((i.val : ℝ) - (j.val : ℝ))) ^ 2) / (2 * (t : ℝ))) =
        Real.exp (-(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ))) := by
      simp
    linarith [Real.exp_pos (-((2 * (N : ℝ) * ((0 : ℤ) : ℝ) + ((i.val : ℝ) + (j.val : ℝ) + 1)) ^ 2) / (2 * (t : ℝ)))]
  rw [div_eq_inv_mul, mul_comm (Real.sqrt _ )⁻¹, one_div]
  rw [mul_comm _ (Real.sqrt _)⁻¹]
  exact mul_le_mul_of_nonneg_left h0 (by positivity)

/-- **Repaired Lemma 5 (`α^L = Ω(1 / poly(n))` at `d = Θ(max{d_int² / log n, d_int})`)**:
Correcting the reversed `O(1 / poly(n))` in the statement of Lemma 5 (p. 21),
for any constant `c > 0`, when `t ≥ c * a² / log n` (so `exp (-a² / (2t)) ≥ n^{-1/(2c)}`)
and `t` is large enough that the uniform Lemma 4 error is at most half the main
term, `3 α^L ≥ (1 / (2 √(2 π t))) * n^{-1/(2c)} = Ω(1 / poly(n))`. -/
theorem repaired_lemma5_inv_poly_lower_bound (N : ℕ) (hN : 0 < N)
    (i j : Fin N) (t : ℕ) (ht : 0 < t) {c n : ℝ} (hc : 0 < c) (hn : 1 < n)
    (ht_depth : c * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 / Real.log n ≤ (t : ℝ))
    (herr : 24 / (Real.pi * (t : ℝ) * Real.sqrt (t : ℝ)) +
            2 * Real.exp (-2 * (t : ℝ)) +
            (2 / (N : ℝ) + 6 * Real.sqrt 2 / (Real.pi * Real.sqrt (t : ℝ))) *
              Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) ≤
            (1 / (2 * Real.sqrt (2 * Real.pi * (t : ℝ)))) * n ^ (-(1 / (2 * c)))) :
    (1 / (6 * Real.sqrt (2 * Real.pi * (t : ℝ)))) * n ^ (-(1 / (2 * c))) ≤
      alphaLDiag t i j := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hlogn : 0 < Real.log n := Real.log_pos hn
  have hn0 : 0 < n := by linarith
  have hexp_ge : n ^ (-(1 / (2 * c))) ≤
      Real.exp (-(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ))) := by
    rw [Real.rpow_def_of_pos hn0]
    apply Real.exp_le_exp.mpr
    have hmul : c * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 ≤ (t : ℝ) * Real.log n :=
      (div_le_iff₀ hlogn).mp ht_depth
    have hdiv : ((i.val : ℝ) - (j.val : ℝ)) ^ 2 / (2 * (t : ℝ)) ≤ Real.log n / (2 * c) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hrhs : Real.log n * -(1 / (2 * c)) = -(Real.log n / (2 * c)) := by ring
    have hlhs : -(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ)) =
        -(((i.val : ℝ) - (j.val : ℝ)) ^ 2 / (2 * (t : ℝ))) := neg_div _ _
    rw [hrhs, hlhs]
    linarith
  have hmain : (1 / Real.sqrt (2 * Real.pi * (t : ℝ))) * n ^ (-(1 / (2 * c))) ≤
      poissonApprox3 N i j t := by
    calc
      (1 / Real.sqrt (2 * Real.pi * (t : ℝ))) * n ^ (-(1 / (2 * c)))
        ≤ Real.exp (-(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ))) /
            Real.sqrt (2 * Real.pi * (t : ℝ)) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hexp_ge (Real.sqrt_nonneg _)
      _ ≤ poissonApprox3 N i j t := poissonApprox3_ge_zero_mode N hN i j t ht
  have hlem4 := repaired_lemma4_poisson_error_bound N hN i j t ht
  have hsub : poissonApprox3 N i j t - 3 * alphaLDiag t i j ≤
      |3 * alphaLDiag t i j - poissonApprox3 N i j t| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hhalf : (1 / (2 * Real.sqrt (2 * Real.pi * (t : ℝ)))) * n ^ (-(1 / (2 * c))) =
      (1 / Real.sqrt (2 * Real.pi * (t : ℝ))) * n ^ (-(1 / (2 * c))) -
      (1 / (2 * Real.sqrt (2 * Real.pi * (t : ℝ)))) * n ^ (-(1 / (2 * c))) := by ring
  have hdiv3 : (1 / (6 * Real.sqrt (2 * Real.pi * (t : ℝ)))) * n ^ (-(1 / (2 * c))) * 3 =
      (1 / (2 * Real.sqrt (2 * Real.pi * (t : ℝ)))) * n ^ (-(1 / (2 * c))) := by ring
  linarith

/-- Clean unconditional version of **Erratum `e004`** with `t(N) = ⌊(N - 1/2)² / (5 log (2N))⌋`:
For EVERY `N ≥ 3`, `4 t(N) + 1 ≤ (N - 1/2)² / log (2N)` holds strictly, hence
`α^L(N, 0, N - 1, t(N)) ≤ 2 / (3 n²)`, refuting `1 / α^L = O(n (log n)^r)`
(and hence Theorem 1's `O(n / ε²)` up to a logarithmic factor) for EVERY `M > 0`
and EVERY exponent `r : ℕ`. -/
theorem erratum_e004_theorem1_log_factor_refutation :
    (∀ (N : ℕ) (_hN : 3 ≤ N),
      let n : ℝ := (2 * N : ℝ)
      let t : ℕ := Nat.floor (((N : ℝ) - 1 / 2) ^ 2 / (5 * Real.log n))
      alphaLDiag (N := N) t ⟨0, by omega⟩ ⟨N - 1, by omega⟩ ≤ 2 / (3 * n ^ 2)) ∧
    (∀ (M : ℝ) (r : ℕ), 0 < M →
      ∃ (N : ℕ) (_hN : 3 ≤ N),
        let n : ℝ := (2 * N : ℝ)
        let t : ℕ := Nat.floor (((N : ℝ) - 1 / 2) ^ 2 / (5 * Real.log n))
        alphaLDiag (N := N) t ⟨0, by omega⟩ ⟨N - 1, by omega⟩ <
          1 / (M * n * (Real.log n) ^ r)) := by
  have hmain' : ∀ (N : ℕ) (_hN : 3 ≤ N),
      let n : ℝ := (2 * N : ℝ)
      let t : ℕ := Nat.floor (((N : ℝ) - 1 / 2) ^ 2 / (5 * Real.log n))
      alphaLDiag (N := N) t ⟨0, by omega⟩ ⟨N - 1, by omega⟩ ≤ 2 / (3 * n ^ 2) := by
    intro N hN n t
    have hNpos : 0 < N := by omega
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hn6 : (6 : ℝ) ≤ n := by simp only [n]; linarith
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hbound := alphaLDiag_endpoints_le_exp N hNpos t
    have h4t1 : 4 * (t : ℝ) + 1 ≤ ((N : ℝ) - 1 / 2) ^ 2 / Real.log n := by
      by_cases ht0 : t = 0
      · rw [ht0]; simp only [Nat.cast_zero, mul_zero, zero_add]
        rw [one_le_div hlog_pos]
        -- Need log(2N) ≤ (N - 1/2)² for N ≥ 3: log(2N) ≤ 2N - 1 ≤ (N - 1/2)² for N ≥ 3!
        have h1 : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos (by linarith)
        have h2 : n - 1 ≤ ((N : ℝ) - 1 / 2) ^ 2 := by
          simp only [n]; nlinarith
        exact le_trans h1 h2
      · -- t ≥ 1 ⇒ ((N - 1/2)² / (5 log n)) ≥ 1 ⇒ 5 log n ≤ (N - 1/2)² ⇒ 1 ≤ (N-1/2)² / (5 log n)!
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
        have ht_le : (t : ℝ) ≤ ((N : ℝ) - 1 / 2) ^ 2 / (5 * Real.log n) :=
          Nat.floor_le (by positivity)
        have h5 : 4 * (t : ℝ) + 1 ≤ 5 * (t : ℝ) := by linarith
        calc
          4 * (t : ℝ) + 1 ≤ 5 * (t : ℝ) := h5
          _ ≤ 5 * (((N : ℝ) - 1 / 2) ^ 2 / (5 * Real.log n)) := by linarith
          _ = ((N : ℝ) - 1 / 2) ^ 2 / Real.log n := by field_simp [hlog_pos.ne']
    have hexp_ge : 2 * Real.log n ≤ 2 * ((N : ℝ) - 1 / 2) ^ 2 / (4 * (t : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h4t1 hlog_pos.le
      rw [mul_div_cancel₀ _ hlog_pos.ne'] at hmul
      linarith
    have hexp_le : Real.exp (-(2 * ((N : ℝ) - 1 / 2) ^ 2 / (4 * (t : ℝ) + 1))) ≤ 1 / n ^ 2 := by
      calc
        Real.exp (-(2 * ((N : ℝ) - 1 / 2) ^ 2 / (4 * (t : ℝ) + 1)))
          ≤ Real.exp (-(2 * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (2 * Real.log n))⁻¹ := Real.exp_neg _
        _ = (n ^ 2)⁻¹ := by
            rw [show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
                Real.exp_nat_mul, Real.exp_log (by linarith)]
        _ = 1 / n ^ 2 := (one_div _).symm
    have h3le : 3 * alphaLDiag t ⟨0, hNpos⟩ ⟨N - 1, by omega⟩ ≤ 2 / n ^ 2 := by
      calc
        3 * alphaLDiag t ⟨0, hNpos⟩ ⟨N - 1, by omega⟩
          ≤ 2 * Real.exp (-(2 * ((N : ℝ) - 1 / 2) ^ 2 / (4 * (t : ℝ) + 1))) := hbound
        _ ≤ 2 * (1 / n ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 2 / n ^ 2 := by ring
    have : 2 / (3 * n ^ 2) = (2 / n ^ 2) / 3 := by ring
    linarith
  refine ⟨hmain', fun M r hM => ?_⟩
  -- For any M > 0 and r : ℕ, show (log n)^r / n → 0, so eventually 2/(3 n^2) < 1/(M n (log n)^r)
  -- Elementary bound: log x ≤ x^(1/(2*(r+1))) * (2*(r+1)), i.e., for y = n^(1/(2(r+1))), log n = 2(r+1) log y ≤ 2(r+1) y!
  let p : ℕ := 2 * (r + 1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  -- Choose N large enough that (2N)^(1/2) > M * (p : ℝ)^r + 1
  let K : ℝ := max 3 (M * (p : ℝ) ^ r + 1)
  let N : ℕ := Nat.ceil (K ^ 2) + 3
  refine ⟨N, by omega, ?_⟩
  set n : ℝ := (2 * N : ℝ)
  set t : ℕ := Nat.floor (((N : ℝ) - 1 / 2) ^ 2 / (5 * Real.log n))
  have hle := hmain' N (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hn6 : (6 : ℝ) ≤ n := by simp only [n]; linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  -- Bound log n ≤ p * n^(1/p)
  have hlog_rpow : Real.log n ≤ (p : ℝ) * n ^ (1 / (p : ℝ)) := by
    have hy : 0 < n ^ (1 / (p : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : Real.log (n ^ (1 / (p : ℝ))) ≤ n ^ (1 / (p : ℝ)) - 1 := Real.log_le_sub_one_of_pos hy
    rw [Real.log_rpow (by linarith)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
    rw [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at hmul
    linarith
  have hlog_pow : (Real.log n) ^ r ≤ (p : ℝ) ^ r * Real.sqrt n := by
    calc
      (Real.log n) ^ r ≤ ((p : ℝ) * n ^ (1 / (p : ℝ))) ^ r :=
        pow_le_pow_left₀ hlog_pos.le hlog_rpow r
      _ = (p : ℝ) ^ r * (n ^ (1 / (p : ℝ))) ^ r := mul_pow _ _ _
      _ = (p : ℝ) ^ r * n ^ ((r : ℝ) / (p : ℝ)) := by
          rw [← Real.rpow_natCast (n ^ (1 / (p : ℝ))) r, ← Real.rpow_mul (by linarith)]
          congr 2; ring
      _ ≤ (p : ℝ) ^ r * n ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by positivity)
          have hrp : (r : ℝ) / (p : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hp_pos (by norm_num)]
            have : (p : ℝ) = 2 * ((r : ℝ) + 1) := by simp [p]
            linarith
          exact hrp
      _ = (p : ℝ) ^ r * Real.sqrt n := by rw [← Real.sqrt_eq_rpow]
  have hK_lt_sqrt : K < Real.sqrt n := by
    have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 3 _)
    have hK2 : K ^ 2 < n := by
      have hceil : K ^ 2 ≤ (Nat.ceil (K ^ 2) : ℝ) := Nat.le_ceil _
      have hN_eq : (N : ℝ) = (Nat.ceil (K ^ 2) : ℝ) + 3 := by simp [N]
      simp only [n]; linarith
    calc
      K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hKpos.le).symm
      _ < Real.sqrt n := Real.sqrt_lt_sqrt (sq_nonneg K) hK2
  have hMlog : 2 * M * (Real.log n) ^ r < 3 * n := by
    have hKge : M * (p : ℝ) ^ r + 1 ≤ K := le_max_right 3 _
    have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
    have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
      have : Real.sqrt 1 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
      simpa using this
    calc
      2 * M * (Real.log n) ^ r
        ≤ 2 * M * ((p : ℝ) ^ r * Real.sqrt n) := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = 2 * (M * (p : ℝ) ^ r) * Real.sqrt n := by ring
      _ < 2 * Real.sqrt n * Real.sqrt n := by
          have : M * (p : ℝ) ^ r < Real.sqrt n := by linarith
          nlinarith [Real.sqrt_pos.mpr (by linarith : 0 < n)]
      _ = 2 * n := by rw [mul_assoc, hsqn]
      _ < 3 * n := by linarith
  have hlt : 2 / (3 * n ^ 2) < 1 / (M * n * (Real.log n) ^ r) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hle hlt

/-- **Repaired depth scaling for global-FCS sample complexity `O(n / ε²)`**:
At quadratic depth `t ≥ a²` (so `d = Θ(d_int²)` rather than `d_int² / log n`),
the Gaussian factor `exp (-a² / (2t)) ≥ exp (-1/2)` is a universal positive
constant (no polynomial decay `n^{-1/(2C)}`!), so `α^L ≥ Ω(1 / √t) = Ω(1 / n)`
whenever the uniform Lemma 4 error is at most half the main term. -/
theorem repaired_theorem1_quadratic_depth_fcs_scaling (N : ℕ) (hN : 0 < N)
    (i j : Fin N) (t : ℕ) (ht : 0 < t)
    (ht_quad : ((i.val : ℝ) - (j.val : ℝ)) ^ 2 ≤ (t : ℝ))
    (herr : 24 / (Real.pi * (t : ℝ) * Real.sqrt (t : ℝ)) +
            2 * Real.exp (-2 * (t : ℝ)) +
            (2 / (N : ℝ) + 6 * Real.sqrt 2 / (Real.pi * Real.sqrt (t : ℝ))) *
              Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) ≤
            Real.exp (-1 / 2) / (2 * Real.sqrt (2 * Real.pi * (t : ℝ)))) :
    Real.exp (-1 / 2) / (6 * Real.sqrt (2 * Real.pi * (t : ℝ))) ≤ alphaLDiag t i j := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hexp_ge : Real.exp (-1 / 2) ≤
      Real.exp (-(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hdiv : ((i.val : ℝ) - (j.val : ℝ)) ^ 2 / (2 * (t : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlhs : -(((i.val : ℝ) - (j.val : ℝ)) ^ 2) / (2 * (t : ℝ)) =
        -(((i.val : ℝ) - (j.val : ℝ)) ^ 2 / (2 * (t : ℝ))) := neg_div _ _
    have hrhs : (-1 : ℝ) / 2 = -(1 / 2) := neg_div _ _
    rw [hlhs, hrhs]
    linarith
  have hmain : Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi * (t : ℝ)) ≤
      poissonApprox3 N i j t :=
    le_trans (div_le_div_of_nonneg_right hexp_ge (Real.sqrt_nonneg _))
      (poissonApprox3_ge_zero_mode N hN i j t ht)
  have hlem4 := repaired_lemma4_poisson_error_bound N hN i j t ht
  have hsub : poissonApprox3 N i j t - 3 * alphaLDiag t i j ≤
      |3 * alphaLDiag t i j - poissonApprox3 N i j t| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hhalf : Real.exp (-1 / 2) / (2 * Real.sqrt (2 * Real.pi * (t : ℝ))) =
      Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi * (t : ℝ)) -
      Real.exp (-1 / 2) / (2 * Real.sqrt (2 * Real.pi * (t : ℝ))) := by ring
  have hdiv3 : Real.exp (-1 / 2) / (6 * Real.sqrt (2 * Real.pi * (t : ℝ))) * 3 =
      Real.exp (-1 / 2) / (2 * Real.sqrt (2 * Real.pi * (t : ℝ))) := by ring
  linarith

end Qatlib.Papers.AdaptiveFCS25.PoissonAndAsymptotics
