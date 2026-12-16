/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limiting moments of Clifford shadow estimates

Helsen and Walter give an exact alternating binomial sum for the limiting moment
of an estimator at a fixed order in arXiv:2212.06240v2, page 16, Corollary 14.
The product in the final summand dominates the absolute sum of the earlier terms
up to a constant. At even orders, normalizing that product by the printed scale
yields a sequence bounded by a decaying geometric progression. This gives an
arbitrarily late violating order for every proposed positive lower constant.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.ThriftyShadow22.MainResults.MomentGrowth

open Filter Finset Topology

/-- Product of the integer factors appearing in the limiting moment formula. -/
def factors (k : ℕ) : ℝ := ∏ i ∈ range k, ((2 : ℝ)^i + 1)

/-- The right-hand side of the exact fixed-order limit in Corollary 14. -/
def limitMoment (m : ℕ) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k : ℝ) * (-1)^(m-k) * factors k

private theorem factors_succ (n : ℕ) : factors (n+1) = factors n * (2^n+1) := by
  simp [factors, prod_range_succ]

private theorem factors_pos (n : ℕ) : 0 < factors n := by
  unfold factors
  exact prod_pos fun _ _ => by positivity

private theorem factors_mono : Monotone factors :=
  monotone_nat_of_le_succ fun k => by
    rw [factors_succ]
    nlinarith [mul_pos (factors_pos k) (show 0 < (2:ℝ)^k by positivity)]

private theorem choose_sum (n : ℕ) :
    ∑ k ∈ range (n+1), (n.choose k : ℝ) = (2:ℝ)^n := by
  exact_mod_cast Nat.sum_range_choose n

/-- The alternating sum is bounded above by three times its final product. -/
theorem moment_le_final (m : ℕ) : limitMoment (m+1) ≤ 3 * factors (m+1) := by
  have hsum : ∑ k ∈ range (m+1), ((m+1).choose k : ℝ) ≤ (2:ℝ)^(m+1) := by
    have he := choose_sum (m+1)
    rw [sum_range_succ (fun k => ((m+1).choose k : ℝ)) (m+1)] at he
    simp only [Nat.choose_self, Nat.cast_one] at he
    linarith
  unfold limitMoment
  rw [sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
  have h := calc
    ∑ k ∈ range (m+1), (((m+1).choose k : ℝ) * (-1)^(m+1-k) * factors k)
        ≤ ∑ k ∈ range (m+1), (((m+1).choose k : ℝ) * factors m) := by
          apply sum_le_sum
          intro k hk
          have hs : (-1:ℝ)^(m+1-k) ≤ 1 := by
            calc
              _ ≤ |(-1:ℝ)^(m+1-k)| := le_abs_self _
              _ = 1 := by rw [abs_pow]; norm_num
          have hf := factors_mono (show k ≤ m by simpa using mem_range.mp hk)
          calc
            _ ≤ ((m+1).choose k : ℝ) * 1 * factors k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (factors_pos k).le
            _ ≤ _ := by simpa using (mul_le_mul_of_nonneg_left hf (show 0 ≤ ((m+1).choose k : ℝ) by positivity))
    _ = (∑ k ∈ range (m+1), ((m+1).choose k : ℝ)) * factors m := by rw [sum_mul]
    _ ≤ (2:ℝ)^(m+1) * factors m := mul_le_mul_of_nonneg_right hsum (factors_pos m).le
  rw [factors_succ, pow_succ] at *
  nlinarith [factors_pos m]

private theorem factors_pair (n : ℕ) (hn : 1 ≤ n) :
    factors (2*n+2) ≤ 3 * (2:ℝ)^(4*n) * factors (2*n) := by
  have hx : (4:ℝ) ≤ 2^(2*n) := by
    calc
      4 = (2:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show 4*n=2*n+2*n by omega, pow_add]
  rw [factors_succ, factors_succ, pow_succ]
  have h : ((2:ℝ)^(2*n)+1) * (2^(2*n)*2+1) ≤ 3*(2^(2*n)*2^(2*n)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (2:ℝ)^(2*n) + 1 by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h (factors_pos (2*n)).le]

private theorem even_prod_bound (n : ℕ) :
    factors (2*(n+1)) ≤ 2 * (3/4:ℝ)^n * 2^(2*(n+1)^2) := by
  induction n with
  | zero => norm_num [factors, prod_range_succ]
  | succ n ih =>
    let j := n+1
    have h := factors_pair j (by dsimp [j]; omega)
    calc
      factors (2*(n+1+1)) = factors (2*j+2) := by rfl
      _ ≤ 3 * (2:ℝ)^(4*j) * factors (2*j) := h
      _ ≤ 3 * (2:ℝ)^(4*j) * (2 * (3/4:ℝ)^n * 2^(2*j^2)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2 * (3/4:ℝ)^(n+1) * 2^(2*(n+1+1)^2) := by
        have he : 2*(n+1+1)^2 = 2*j^2+4*j+2 := by dsimp [j]; ring
        rw [he, pow_add, pow_add, pow_succ (3/4:ℝ)]; ring

/-- No positive constant is a lower bound coefficient at the printed scale,
even after discarding any fixed initial segment of moment orders. -/
theorem no_omega_lower (c : ℝ) (hc : 0 < c) (cutoff : ℕ) :
    ∃ n : ℕ, cutoff ≤ 2*(n+1) ∧
      limitMoment (2*(n+1)) < c * (2:ℝ)^(2*(n+1)^2) := by
  have ht : Tendsto (fun n : ℕ => (3/4:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall := ht.eventually_lt_const (show 0 < c/6 by positivity)
  obtain ⟨n, hn, hs⟩ := ((eventually_ge_atTop cutoff).and hsmall).exists
  refine ⟨n, by omega, ?_⟩
  have hu := moment_le_final (2*n+1)
  have hi : 2*n+1+1 = 2*(n+1) := by omega
  rw [hi] at hu
  have he := even_prod_bound n
  have hcoeff : 3*(2*(3/4:ℝ)^n) < c := by change (3/4:ℝ)^n < c/6 at hs; linarith
  nlinarith only [hu, he, mul_lt_mul_of_pos_right hcoeff (show 0 < (2:ℝ)^(2*(n+1)^2) by positivity)]

/-- The exact limiting moments contradict the eventual lower bound at
the real exponent printed in the final display of Corollary 14. -/
theorem not_printed_lb :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ cutoff : ℕ, ∀ m : ℕ, cutoff ≤ m →
        c * (2 : ℝ)^((m : ℝ)^2 / 2) ≤ limitMoment m := by
  rintro ⟨c, hc, cutoff, hlower⟩
  obtain ⟨n, hn, hsmall⟩ := no_omega_lower c hc cutoff
  have h := hlower (2*(n+1)) hn
  have hexp : ((2*(n+1) : ℕ) : ℝ)^2 / 2 = ((2*(n+1)^2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_natCast] at h
  exact (not_lt_of_ge h) hsmall

end Qatlib.Papers.ThriftyShadow22.MainResults.MomentGrowth
