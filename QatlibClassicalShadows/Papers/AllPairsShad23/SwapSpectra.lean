/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AllPairsShad23.PairSector
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Swap spectra, pairing fractions, and reconstruction bounds

This module implements the recurrences in supplement §II of
[AllPairsShad23] (`arXiv:2311.09291v2`).  It proves the first two rows/columns of
the integer transform, the unit eigenvalue in the symmetric sector, the strict
active-region count from Eq. (41), and the polynomial volume bound used in
Eqs. (14) and (54).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

namespace Qatlib.Papers.AllPairsShad23.SwapSpectra

open scoped BigOperators
open Asymptotics Filter

/-- Number of pairings, including the paper's convention that one unmatched site is
left over at odd volume. -/
def pairCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (if Even (n + 2) then n + 1 else n + 2) * pairCount n

/-- Pairing counts are positive at both parities. -/
theorem pairCount_pos (V : ℕ) : 0 < pairCount V := by
  induction V using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn _ =>
    rw [pairCount]
    exact Nat.mul_pos (by split_ifs <;> omega) hn

/-- Two-step pairing recurrence in the form used for a volume ratio. -/
theorem pairCount_step (n : ℕ) :
    pairCount (n + 2) ≤ (n + 2) * pairCount n := by
  rw [pairCount]
  split_ifs
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.le_refl _

/-- The fraction of pairings matching all `p` creation--annihilation pairs, Eq. (10). -/
noncomputable def pairingFraction (V p : ℕ) : ℝ :=
  p.factorial * pairCount (V - 2 * p) / pairCount V

/-- The physical pairing fraction is strictly positive. -/
theorem pairingFraction_pos (V p : ℕ) : 0 < pairingFraction V p := by
  have hV : 0 < (pairCount V : ℝ) := by exact_mod_cast pairCount_pos V
  have hrest : 0 < (pairCount (V - 2 * p) : ℝ) := by exact_mod_cast pairCount_pos _
  unfold pairingFraction
  positivity

/-- Removing two sites reduces the pairing-count ratio by at most one factor of `V`. -/
theorem pairCount_le_volume_pow (V p : ℕ) (hp : 2 * p ≤ V) :
    pairCount V ≤ V ^ p * pairCount (V - 2 * p) := by
  induction p generalizing V with
  | zero => simp
  | succ p ih =>
    obtain ⟨n, rfl⟩ : ∃ n, V = n + 2 := ⟨V - 2, by omega⟩
    have hrest : pairCount n ≤ (n + 2) ^ p * pairCount (n - 2 * p) :=
      (ih n (by omega)).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by omega) p))
    calc
      pairCount (n + 2) ≤ (n + 2) * pairCount n := pairCount_step n
      _ ≤ (n + 2) * ((n + 2) ^ p * pairCount (n - 2 * p)) :=
        Nat.mul_le_mul_left _ hrest
      _ = (n + 2) ^ (p + 1) * pairCount (n + 2 - 2 * (p + 1)) := by
        rw [show n + 2 - 2 * (p + 1) = n - 2 * p by omega, pow_succ]
        ring

/-- Inverse pairing fraction is bounded by the explicit polynomial factor `V^p/p!`. -/
theorem pairingFraction_inv_le (V p : ℕ) (hp : 2 * p ≤ V) :
    (pairingFraction V p)⁻¹ ≤ (V : ℝ) ^ p / p.factorial := by
  have hcount := pairCount_le_volume_pow V p hp
  have hfact : 0 < (p.factorial : ℝ) := by positivity
  have hpair : 0 < (pairCount (V - 2 * p) : ℝ) := by exact_mod_cast pairCount_pos _
  have hcountR : (pairCount V : ℝ) * p.factorial ≤
      ((V : ℝ) ^ p * pairCount (V - 2 * p)) * p.factorial := by
    exact_mod_cast Nat.mul_le_mul_right p.factorial hcount
  unfold pairingFraction
  rw [inv_div, div_le_div_iff₀ (mul_pos hfact hpair) hfact]
  nlinarith

/-- At fixed creation--annihilation pair count, the inverse pairing fraction has the
paper's polynomial asymptotic growth, without an unproved optimality assertion. -/
theorem pairingFraction_inv_isBigO (p : ℕ) :
    (fun V : ℕ => (pairingFraction V p)⁻¹) =O[atTop] (fun V : ℕ => (V : ℝ) ^ p) := by
  rw [isBigO_iff]
  refine ⟨1 / p.factorial, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * p)] with V hV
  have h := pairingFraction_inv_le V p hV
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_pos.mpr (pairingFraction_pos V p)).le,
    abs_of_nonneg (by positivity : 0 ≤ (V : ℝ) ^ p)]
  simpa [div_eq_mul_inv, mul_comm] using h

/-- Eq. (22): the signed binomial transform between swap amplitudes and irrep
coefficients, with `x + y = d` and `x ≤ min(λ₂,d)`. -/
def swapTransform (V n lambda2 d : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (min lambda2 d + 1),
    (-1 : ℤ) ^ x * (Nat.choose lambda2 x : ℤ) *
      (Nat.choose (n - lambda2) (d - x) : ℤ) *
      (Nat.choose (V - n - lambda2) (d - x) : ℤ)

/-- The zero-swap column of `G` is identically one. -/
theorem swapTransform_zero (V n lambda2 : ℕ) : swapTransform V n lambda2 0 = 1 := by
  simp [swapTransform]

/-- Eq. (22) at distance one: `G_{λ1} = (n_z-λ₂)(V-n_z-λ₂)-λ₂`. -/
theorem swapTransform_one (V n lambda2 : ℕ) :
    swapTransform V n lambda2 1 =
      ((n - lambda2 : ℕ) : ℤ) * ((V - n - lambda2 : ℕ) : ℤ) - lambda2 := by
  by_cases hl : lambda2 = 0
  · subst lambda2
    simp [swapTransform]
  · have hmin : min lambda2 1 = 1 := Nat.min_eq_right (Nat.one_le_iff_ne_zero.mpr hl)
    simp [swapTransform, hmin, Finset.sum_range_succ, Nat.choose_one_right, sub_eq_add_neg]

/-- Zero-swap amplitude `α₀^{V,n_z}` from Eq. (16), including the parity restriction on
mixed `I/Z` pairings. -/
noncomputable def zeroSwapAmplitude (V n : ℕ) : ℚ :=
  (pairCount V : ℚ)⁻¹ * ∑ m ∈ Finset.range (n + 1),
    if m % 2 = n % 2 then
      (2 / 3 : ℚ) ^ m * Nat.choose n m * Nat.choose (V - n) m * m.factorial *
        pairCount (n - m) * pairCount (V - n - m)
    else 0

/-- On the all-identity sector the zero-swap amplitude is exactly one. -/
theorem zeroSwapAmplitude_vacuum (V : ℕ) : zeroSwapAmplitude V 0 = 1 := by
  have h : (pairCount V : ℚ) ≠ 0 := by exact_mod_cast (pairCount_pos V).ne'
  simpa [zeroSwapAmplitude, pairCount] using (inv_mul_cancel₀ h)

/-- General swap amplitude recursion, Eq. (17). -/
noncomputable def swapAmplitude (V n d : ℕ) : ℚ :=
  (1 / 3 : ℚ) ^ d * (d.factorial * pairCount (V - 2 * d) : ℚ) / pairCount V *
    zeroSwapAmplitude (V - 2 * d) (n - d)

/-- Irrep coefficients obtained by evaluating Eq. (21) at `n_z = λ₂`. -/
noncomputable def irrepCoefficient (V lambda2 : ℕ) : ℚ :=
  ∑ d ∈ Finset.range (lambda2 + 1),
    swapAmplitude V lambda2 d * (swapTransform V lambda2 lambda2 d : ℚ)

/-- The fully symmetric irrep has unit channel eigenvalue. -/
theorem irrepCoefficient_zero (V : ℕ) : irrepCoefficient V 0 = 1 := by
  have h : (pairCount V : ℚ) ≠ 0 := by exact_mod_cast (pairCount_pos V).ne'
  simp [irrepCoefficient, swapAmplitude, swapTransform, zeroSwapAmplitude_vacuum, h]

/-- Number of active-region strings in Eq. (41): choose the changed original `Z`
positions and the replacement positions, subject to `k_a ≤ d`. -/
def activeRegionCount (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (d + 1),
    Nat.choose n d * Nat.choose n k

/-- Padding the second sum by zeros expresses the active-region count over a rectangle. -/
theorem activeRegionCount_eq_padded (n : ℕ) :
    activeRegionCount n = ∑ d ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      if k ≤ d then Nat.choose n d * Nat.choose n k else 0 := by
  unfold activeRegionCount
  apply Finset.sum_congr rfl
  intro d hd
  calc
    (∑ k ∈ Finset.range (d + 1), Nat.choose n d * Nat.choose n k) =
        ∑ k ∈ Finset.range (d + 1),
          if k ≤ d then Nat.choose n d * Nat.choose n k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkd : k ≤ d := by
        have := Finset.mem_range.mp hk
        omega
      simp [hkd]
    _ = ∑ k ∈ Finset.range (n + 1),
          if k ≤ d then Nat.choose n d * Nat.choose n k else 0 := by
      have hdn : d < n + 1 := Finset.mem_range.mp hd
      apply Finset.sum_subset (Finset.range_subset_range.mpr (show d + 1 ≤ n + 1 by omega))
      intro k hkn hkd
      have hdk : d < k := by
        simp only [Finset.mem_range] at hkn hkd
        omega
      simp [Nat.not_le.mpr hdk]

/-- Eq. (41), with its necessary nonempty-sector hypothesis: the active-region count is
strictly below `4^n_z`.  At `n_z = 0` both sides are one. -/
theorem activeRegionCount_lt (n : ℕ) (hn : 0 < n) : activeRegionCount n < 4 ^ n := by
  have hinner (d : ℕ) :
      (∑ k ∈ Finset.range (n + 1), if k ≤ d then Nat.choose n d * Nat.choose n k else 0) ≤
        Nat.choose n d * 2 ^ n := by
    rw [← Nat.sum_range_choose n, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    split_ifs <;> omega
  have hzeroSum :
      (∑ k ∈ Finset.range (n + 1), if k ≤ 0 then Nat.choose n 0 * Nat.choose n k else 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      simp [Nat.not_le.mpr hbpos]
    · simp
  have hpow : 1 < 2 ^ n := by
    simpa using Nat.pow_lt_pow_right (by omega : 1 < 2) hn
  have hzero :
      (∑ k ∈ Finset.range (n + 1), if k ≤ 0 then Nat.choose n 0 * Nat.choose n k else 0) <
        Nat.choose n 0 * 2 ^ n := by simpa using hzeroSum.trans_lt hpow
  rw [activeRegionCount_eq_padded]
  calc
    (∑ d ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if k ≤ d then Nat.choose n d * Nat.choose n k else 0) <
        ∑ d ∈ Finset.range (n + 1), Nat.choose n d * 2 ^ n :=
      Finset.sum_lt_sum (fun d _ => hinner d) ⟨0, Finset.mem_range.mpr (by omega), hzero⟩
    _ = (2 ^ n) * (2 ^ n) := by rw [← Finset.sum_mul, Nat.sum_range_choose]
    _ = 4 ^ n := by norm_num [← mul_pow]

/-- The variance prefactor in Eq. (54), separated from median-of-means repetitions. -/
noncomputable def sampleBudget (epsilon f : ℝ) (p z : ℕ) (operatorNorm : ℝ) : ℝ :=
  (1 / epsilon ^ 2) * f⁻¹ * (3 / 2 : ℝ) ^ (p + 2 * z) * operatorNorm ^ 2

/-- Substituting the pairing-count bound gives the explicit `V^p` sample-budget upper
bound at fixed `p` and `z`. -/
theorem sampleBudget_le_polynomial (epsilon : ℝ) (V p z : ℕ) (operatorNorm : ℝ)
    (hp : 2 * p ≤ V) :
    sampleBudget epsilon (pairingFraction V p) p z operatorNorm ≤
      ((V : ℝ) ^ p / p.factorial) *
        ((1 / epsilon ^ 2) * (3 / 2 : ℝ) ^ (p + 2 * z) * operatorNorm ^ 2) := by
  have hcoef : 0 ≤ (1 / epsilon ^ 2) * (3 / 2 : ℝ) ^ (p + 2 * z) * operatorNorm ^ 2 := by
    positivity
  calc
    sampleBudget epsilon (pairingFraction V p) p z operatorNorm =
        (pairingFraction V p)⁻¹ *
          ((1 / epsilon ^ 2) * (3 / 2 : ℝ) ^ (p + 2 * z) * operatorNorm ^ 2) := by
      unfold sampleBudget
      ring
    _ ≤ ((V : ℝ) ^ p / p.factorial) *
          ((1 / epsilon ^ 2) * (3 / 2 : ℝ) ^ (p + 2 * z) * operatorNorm ^ 2) :=
      mul_le_mul_of_nonneg_right (pairingFraction_inv_le V p hp) hcoef

/-- One two-site reduction in the pairing count, with the odd-volume convention. -/
def pairingStep (V : ℕ) : ℕ := if Even V then V - 1 else V

private theorem pairingStep_pos (V : ℕ) (hV : 0 < V) : 0 < pairingStep V := by
  unfold pairingStep
  split_ifs with h
  · have hV1 : V ≠ 1 := by
      intro h1
      subst V
      norm_num at h
    omega
  · omega

private theorem pairingStep_le (V : ℕ) : pairingStep V ≤ V := by
  unfold pairingStep
  split_ifs <;> omega

private theorem sub_one_le_pairingStep (V : ℕ) : V - 1 ≤ pairingStep V := by
  unfold pairingStep
  split_ifs <;> omega

/-- Exact descending product form of the pairing count. -/
theorem pairCount_eq_prod (V p : ℕ) (hp : 2 * p ≤ V) :
    pairCount V = (∏ j ∈ Finset.range p, pairingStep (V - 2 * j)) * pairCount (V - 2 * p) := by
  induction p generalizing V with
  | zero => simp
  | succ p ih =>
    obtain ⟨n, rfl⟩ : ∃ n, V = n + 2 := ⟨V - 2, by omega⟩
    rw [pairCount, ih n (by omega), Finset.prod_range_succ']
    have hshift (j : ℕ) : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
    simp_rw [hshift]
    simp only [Nat.mul_zero, Nat.sub_zero]
    have hfirst : pairingStep (n + 2) = if Even (n + 2) then n + 1 else n + 2 := by
      unfold pairingStep
      split_ifs <;> omega
    rw [← hfirst]
    ring

/-- The elementary descending product is `Nat.descFactorial`. -/
theorem prod_range_sub_eq_descFactorial (n p : ℕ) (hp : p ≤ n) :
    (∏ j ∈ Finset.range p, (n - j)) = n.descFactorial p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ]
    ring

/-- The volume-dependent factor in the `d=0, m=λ₂` term of Eq. (23). -/
noncomputable def zeroSwapVolumeFactor (V lambda2 : ℕ) : ℝ :=
  Nat.choose (V - lambda2) lambda2 * pairingFraction V lambda2

/-- Its prefactor is the leading zero-swap contribution to the irrep coefficient. -/
noncomputable def zeroSwapLeadingTerm (V lambda2 : ℕ) : ℝ :=
  (2 / 3 : ℝ) ^ lambda2 * zeroSwapVolumeFactor V lambda2

/-- Explicit finite-product representation of the dominant zero-swap volume factor. -/
theorem zeroSwapVolumeFactor_eq_prod (V p : ℕ) (hp : 2 * p ≤ V) :
    zeroSwapVolumeFactor V p = ∏ j ∈ Finset.range p,
      ((V - p - j : ℕ) : ℝ) / (pairingStep (V - 2 * j) : ℝ) := by
  have hrest : (pairCount (V - 2 * p) : ℝ) ≠ 0 := by
    exact_mod_cast (pairCount_pos _).ne'
  have hstep (j : ℕ) (hj : j ∈ Finset.range p) : 0 < V - 2 * j := by
    rw [Finset.mem_range] at hj
    omega
  have hprod : 0 < ∏ j ∈ Finset.range p, pairingStep (V - 2 * j) := by
    exact Finset.prod_pos fun j hj => pairingStep_pos _ (hstep j hj)
  have hdesc : ((V - p).descFactorial p : ℝ) =
      p.factorial * (Nat.choose (V - p) p : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (V - p) p
  have hprodR : (∏ j ∈ Finset.range p, (pairingStep (V - 2 * j) : ℝ)) ≠ 0 := by
    exact_mod_cast hprod.ne'
  calc
    zeroSwapVolumeFactor V p =
        (p.factorial * (Nat.choose (V - p) p : ℝ) * pairCount (V - 2 * p)) /
          ((∏ j ∈ Finset.range p, (pairingStep (V - 2 * j) : ℝ)) * pairCount (V - 2 * p)) := by
      rw [zeroSwapVolumeFactor, pairingFraction, pairCount_eq_prod V p hp]
      push_cast
      ring
    _ = ((V - p).descFactorial p : ℝ) * pairCount (V - 2 * p) /
          ((∏ j ∈ Finset.range p, (pairingStep (V - 2 * j) : ℝ)) * pairCount (V - 2 * p)) := by
      rw [hdesc]
    _ = ((V - p).descFactorial p : ℝ) /
          (∏ j ∈ Finset.range p, (pairingStep (V - 2 * j) : ℝ)) := by
      field_simp [hrest, hprodR]
    _ = ∏ j ∈ Finset.range p,
          ((V - p - j : ℕ) : ℝ) / (pairingStep (V - 2 * j) : ℝ) := by
      rw [← prod_range_sub_eq_descFactorial (V - p) p (by omega), Finset.prod_div_distrib]
      push_cast
      rfl

/-- A shifted natural-number ratio tends to one, including all small-`V` values through
truncated subtraction. -/
theorem tendsto_nat_sub_div_nat_sub (a b : ℕ) :
    Tendsto (fun V : ℕ => ((V - a : ℕ) : ℝ) / ((V - b : ℕ) : ℝ)) atTop (nhds 1) := by
  have hinv : Tendsto (fun V : ℕ => (V : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun V : ℕ => 1 - (a : ℝ) / (V : ℝ)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun V : ℕ => (a : ℝ) / (V : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (a : ℝ)
    simpa using tendsto_const_nhds.sub hdiv
  have hden : Tendsto (fun V : ℕ => 1 - (b : ℝ) / (V : ℝ)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun V : ℕ => (b : ℝ) / (V : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (b : ℝ)
    simpa using tendsto_const_nhds.sub hdiv
  have hlim := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have heq : ((fun V : ℕ => 1 - (a : ℝ) / (V : ℝ)) / (fun V : ℕ => 1 - (b : ℝ) / (V : ℝ))) =ᶠ[atTop]
      (fun V : ℕ => ((V - a : ℕ) : ℝ) / ((V - b : ℕ) : ℝ)) := by
    filter_upwards [eventually_gt_atTop (max a b)] with V hV
    have ha : a ≤ V := by omega
    have hb : b ≤ V := by omega
    have hV0 : (V : ℝ) ≠ 0 := by exact_mod_cast (show V ≠ 0 by omega)
    have hden0 : ((V - b : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show V - b ≠ 0 by omega)
    change (1 - (a : ℝ) / (V : ℝ)) / (1 - (b : ℝ) / (V : ℝ)) =
      ((V - a : ℕ) : ℝ) / ((V - b : ℕ) : ℝ)
    rw [Nat.cast_sub ha, Nat.cast_sub hb]
    field_simp [hV0, hden0]
  simpa only [div_one] using hlim.congr' heq

/-- Every factor in the zero-swap product tends to one, uniformly over its finite index
set; the two parity cases are enclosed by consecutive shifted denominators. -/
theorem zeroSwapVolumeFactor_tendsto (p : ℕ) :
    Tendsto (fun V : ℕ => ∏ j ∈ Finset.range p,
      ((V - p - j : ℕ) : ℝ) / (pairingStep (V - 2 * j) : ℝ)) atTop (nhds 1) := by
  rw [show nhds (1 : ℝ) = nhds (∏ _j ∈ Finset.range p, (1 : ℝ)) by simp]
  apply tendsto_finsetProd
  intro j hj
  rw [Finset.mem_range] at hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nat_sub_div_nat_sub (p + j) (2 * j))
    (tendsto_nat_sub_div_nat_sub (p + j) (2 * j + 1)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * p)] with V hV
    have hstep : 0 < (pairingStep (V - 2 * j) : ℝ) := by
      exact_mod_cast pairingStep_pos _ (by omega)
    have hden : 0 < ((V - 2 * j : ℕ) : ℝ) := by exact_mod_cast (show 0 < V - 2 * j by omega)
    rw [div_le_div_iff₀ hden hstep]
    simp only [Nat.sub_add_eq]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast pairingStep_le (V - 2 * j)) (by positivity)
  · filter_upwards [eventually_ge_atTop (2 * p)] with V hV
    have hstep : 0 < (pairingStep (V - 2 * j) : ℝ) := by
      exact_mod_cast pairingStep_pos _ (by omega)
    have hden : 0 < ((V - (2 * j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < V - (2 * j + 1) by omega)
    rw [div_le_div_iff₀ hstep hden]
    simp only [Nat.sub_add_eq]
    have hle : V - (2 * j + 1) ≤ pairingStep (V - 2 * j) := by
      rw [show V - (2 * j + 1) = V - 2 * j - 1 by omega]
      exact sub_one_le_pairingStep _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)

/-- The zero-swap volume factor tends to one at every fixed `λ₂`. -/
theorem zeroSwapVolumeFactor_tendsto_one (lambda2 : ℕ) :
    Tendsto (zeroSwapVolumeFactor · lambda2) atTop (nhds 1) := by
  apply (zeroSwapVolumeFactor_tendsto lambda2).congr'
  filter_upwards [eventually_ge_atTop (2 * lambda2)] with V hV
  exact (zeroSwapVolumeFactor_eq_prod V lambda2 hV).symm

/-- Leading term in Eq. (25): the `d=0, m=λ₂` contribution tends to `(2/3)^λ₂`.
This theorem does not assert a bound for the remaining swap distances. -/
theorem zeroSwapLeadingTerm_tendsto (lambda2 : ℕ) :
    Tendsto (zeroSwapLeadingTerm · lambda2) atTop (nhds ((2 / 3 : ℝ) ^ lambda2)) := by
  simpa [zeroSwapLeadingTerm] using
    (zeroSwapVolumeFactor_tendsto_one lambda2).const_mul ((2 / 3 : ℝ) ^ lambda2)

end Qatlib.Papers.AllPairsShad23.SwapSpectra
