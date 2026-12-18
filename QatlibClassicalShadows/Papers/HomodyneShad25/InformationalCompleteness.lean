/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HomodyneShad25.HomodynePOVMAndShadow
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Informational Completeness Conditions for Discrete Homodyne POVMs

Formalizes §IV (pp. 4–7, Theorems IV.1–IV.2, Lemmas 1–2, Algorithm 1, Eqs. (18)–(48)) of
[HomodyneShad25] (`2512.13146v1`, Yang, Sun, and Zhou, *Practical Homodyne Shadow Estimation*),
covering claim `c002` together with machine-checked Erratum `e003`:

1. **Lemma 1 (p. 5, Eqs. (23), (31), (34)–(36))**:
   - Discrete Fourier orthogonality of `e^{i d θ_k}` (`θ_k = 2π k / N`) for `|d| < N`.
   - When `N ≥ 2 n_max + 1`, the phase trigonometric matrix `A` has full column rank (over both
     `ℝ` and `ℂ`), yielding the exact block-diagonal decoupling `r · E = 0 ↔ ∀ a, r_a ∈ ker(H_a)`
     of Eqs. (26)–(33).
2. **Lemma 2 & Theorem IV.1 (pp. 4–6, Eqs. (18), (37)–(40))**:
   - For every `a ≤ n_max`, the polynomials `{H_m(x) H_{m+a}(x) : 0 ≤ m ≤ n_max - a}` have strictly
     distinct degrees `2m + a`, so any nontrivial real linear combination `P(x)` is nonzero and
     `t ↦ ∫ P(x) e^{-x²} dx` is eventually strictly monotone (or strictly antitone), vanishing at
     most once in its tail.
   - Inductive simultaneous rank-lifting across all `n_max + 1` diagonal offsets `a` proves
     Theorem IV.1 unconditionally for **both**:
     - exact full real-line partitions `RealLinePartition M` (`theoremIV1_fullLine_IC`, yielding a
       genuinely normalized `FinitePOVM` with `IsIC` and invertible frame map `C_E` whenever
       `N ≥ 2 n_max + 1` and `M ≥ n_max + 1`), and
     - bounded finite bins `[x_i, x_{i+1})` (`theoremIV1_bounded_IC`).
3. **Theorem IV.2 (pp. 6–7, Eqs. (41)–(48))**:
   - Necessary phase conditions: for ANY quadrature binning `{S_i}`, informational completeness
     requires `N ≥ 2 n_max + 1` or (`n_max < N ≤ 2 n_max` and `Odd N`).
   - Proved via explicit indistinguishable pure-state superpositions `(|0⟩ ± i|N⟩)/√2` (`1 ≤ N ≤ n_max`)
     and `(|0⟩ ± i|N/2⟩)/√2` (`n_max < N ≤ 2 n_max`, `Even N`), also correcting the sign factor
     `(-1)^k` in Eqs. (47)–(48).
4. **Erratum `e003` (Algorithm 1, p. 6)**:
   - Because `H_m(x)² e^{-x²}` is even for every `m`, Algorithm 1's symmetric equal-spaced bins
     `[-L + (2L/M) i, -L + (2L/M)(i+1))` satisfy `H_i^{(m,m)} = H_{M-1-i}^{(m,m)}` for every `L > 0`.
   - Whenever `n_max ≥ 1` and `1 ≤ M ≤ 2 n_max` (covering all `n_max + 1 ≤ M ≤ 2 n_max` permitted
     by Algorithm 1's input conditions), `rank(H_0) ≤ ⌈M / 2⌉ ≤ n_max < n_max + 1`, so there exists
     a nonzero diagonal Hermitian matrix annihilated by EVERY POVM element for EVERY `L > 0`,
     proving Algorithm 1 never terminates (`erratum_e003_algorithm1_symmetric_rank_deficient`).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Topology Polynomial
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.HomodyneShad25.HomodynePOVMAndShadow

namespace QatlibClassicalShadows.Papers.HomodyneShad25.InformationalCompleteness

/-! ## Section 1: Lemma 1 — Discrete Fourier Orthogonality and Phase Matrix Full Column Rank -/

/-- Exact discrete Fourier orthogonality: for `0 < N` and nonzero integer frequency `d` with
`|d| < N`, `∑_{k=0}^{N-1} e^{i d (2π k / N)} = 0`. -/
theorem sum_exp_homodyneAngle {N : ℕ} (hN : 0 < N) (d : ℤ) (hd0 : d ≠ 0) (hdN : |d| < (N : ℤ)) :
    (∑ k : Fin N, Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ))) = 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (d : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ))
  have hpow (k : ℕ) :
      ζ ^ k = Complex.exp (Complex.I * (d : ℂ) * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_eq :
      (∑ k : Fin N, Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ))) =
        ∑ k ∈ Finset.range N, ζ ^ k := by
    unfold homodyneAngle
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      Complex.exp (Complex.I * (d : ℂ) * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)))]
    refine Finset.sum_congr rfl fun k _ => (hpow k).symm
  rw [hsum_eq]
  have hζN : ζ ^ N = 1 := by
    rw [hpow N]
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have harg : (2 * Real.pi * (N : ℝ) / (N : ℝ)) = 2 * Real.pi := by field_simp [hNne]
    rw [harg]
    have heq : Complex.I * (d : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I d
  have hζne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hmul : (d : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I =
        ((m : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by
      have : Complex.I * (d : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) =
          (d : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by ring
      rw [← this, hm]; ring
    have hcancel := mul_right_cancel₀ Complex.I_ne_zero hmul
    have hreal : (d : ℝ) * (2 * Real.pi / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      have hre := congrArg Complex.re hcancel
      simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hd_eq : (d : ℝ) = (m : ℝ) * (N : ℝ) := by
      have h1' : (d : ℝ) / (N : ℝ) = (m : ℝ) := by
        have : ((d : ℝ) / (N : ℝ)) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
          linarith [show (d : ℝ) * (2 * Real.pi / (N : ℝ)) = ((d : ℝ) / (N : ℝ)) * (2 * Real.pi) by ring]
        exact mul_right_cancel₀ h2pi this
      exact (div_eq_iff hNne).mp h1'
    have hd_int : d = m * (N : ℤ) := by
      have : ((d : ℤ) : ℝ) = ((m * (N : ℤ) : ℤ) : ℝ) := by push_cast; exact hd_eq
      exact Int.cast_injective this
    by_cases hm0 : m = 0
    · rw [hm0, zero_mul] at hd_int; exact hd0 hd_int
    · have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
      have habs : |d| = |m| * (N : ℤ) := by
        rw [hd_int, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
      have hge : (N : ℤ) ≤ |d| := by nlinarith
      linarith
  rw [geom_sum_eq hζne, hζN, sub_self, zero_div]

/-- Lemma 1 (p. 5, Eqs. (34)–(36)): if `N ≥ 2 nmax + 1`, then any trigonometric polynomial
`c 0 + ∑_{a=1}^{nmax} (c a cos(a θ_k) + s a sin(a θ_k))` (over `ℂ` or `ℝ`) that vanishes at all
`N` uniform phases `θ_k = 2π k / N` has identically zero coefficients. -/
theorem lemma1_phase_fullColumnRank {nmax N : ℕ} (hN : 2 * nmax + 1 ≤ N)
    (c s : ℕ → ℂ)
    (hzero : ∀ k : Fin N,
      c 0 + ∑ a ∈ Finset.Icc 1 nmax,
        (c a * (Real.cos ((a : ℝ) * homodyneAngle N k) : ℂ) +
         s a * (Real.sin ((a : ℝ) * homodyneAngle N k) : ℂ)) = 0) :
    c 0 = 0 ∧ ∀ a ∈ Finset.Icc 1 nmax, c a = 0 ∧ s a = 0 := by
  have hNpos : 0 < N := by omega
  let α : ℤ → ℂ := fun d =>
    if d = 0 then c 0
    else if 0 < d then (c d.toNat - Complex.I * s d.toNat) / 2
    else (c (-d).toNat + Complex.I * s (-d).toNat) / 2
  have hexpand (k : Fin N) :
      (∑ d ∈ Finset.Icc (-(nmax : ℤ)) (nmax : ℤ),
        α d * Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ))) = 0 := by
    have hsplit :
        (∑ d ∈ Finset.Icc (-(nmax : ℤ)) (nmax : ℤ),
          α d * Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ))) =
        c 0 + ∑ a ∈ Finset.Icc 1 nmax,
          (α (a : ℤ) * Complex.exp (Complex.I * (a : ℂ) * (homodyneAngle N k : ℂ)) +
           α (-(a : ℤ)) * Complex.exp (Complex.I * (-(a : ℂ)) * (homodyneAngle N k : ℂ))) := by
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(nmax : ℤ)) (nmax : ℤ) := by
        simp [Finset.mem_Icc]
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0term : α 0 * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) = c 0 := by
        simp [α]
      rw [h0term]
      congr 1
      have hpart : (Finset.Icc (-(nmax : ℤ)) (nmax : ℤ)).erase 0 =
          Finset.Icc (1 : ℤ) (nmax : ℤ) ∪ Finset.Icc (-(nmax : ℤ)) (-1 : ℤ) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℤ) (nmax : ℤ)) (Finset.Icc (-(nmax : ℤ)) (-1 : ℤ)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_Icc] at hz1 hz2
        omega
      rw [hpart, Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_bij (fun (z : ℤ) _ => z.toNat) ?_ ?_ ?_ ?_
        · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
        · intro z₁ hz₁ z₂ hz₂ h; simp only [Finset.mem_Icc] at hz₁ hz₂; omega
        · intro a ha; simp only [Finset.mem_Icc] at ha
          exact ⟨(a : ℤ), by simp only [Finset.mem_Icc]; omega, by simp⟩
        · intro z hz; simp only [Finset.mem_Icc] at hz
          have hz_eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
          have hz_cast : ((z.toNat : ℕ) : ℂ) = (z : ℂ) := by exact_mod_cast hz_eq
          rw [hz_eq, hz_cast]
      · refine Finset.sum_bij (fun (z : ℤ) _ => (-z).toNat) ?_ ?_ ?_ ?_
        · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
        · intro z₁ hz₁ z₂ hz₂ h; simp only [Finset.mem_Icc] at hz₁ hz₂; omega
        · intro a ha; simp only [Finset.mem_Icc] at ha
          exact ⟨-(a : ℤ), by simp only [Finset.mem_Icc]; omega, by simp⟩
        · intro z hz; simp only [Finset.mem_Icc] at hz
          have hz_eq : -(((-z).toNat : ℕ) : ℤ) = z := by
            have := Int.toNat_of_nonneg (show 0 ≤ -z by omega)
            omega
          have hz_cast : -(((-z).toNat : ℕ) : ℂ) = (z : ℂ) := by
            exact_mod_cast hz_eq
          rw [hz_eq, hz_cast]
    rw [hsplit, ← hzero k]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha0 : a ≠ 0 := by omega
    have ha_pos : 0 < a := by omega
    have hα_pos : α (a : ℤ) = (c a - Complex.I * s a) / 2 := by
      simp [α, ha0, ha_pos]
    have hα_neg : α (-(a : ℤ)) = (c a + Complex.I * s a) / 2 := by
      simp [α, ha0]
    rw [hα_pos, hα_neg]
    let θ : ℝ := (a : ℝ) * homodyneAngle N k
    have he1 : Complex.exp (Complex.I * (a : ℂ) * (homodyneAngle N k : ℂ)) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      have : Complex.I * (a : ℂ) * (homodyneAngle N k : ℂ) = (θ : ℂ) * Complex.I := by
        dsimp [θ]; push_cast; ring
      rw [this, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have he2 : Complex.exp (Complex.I * (-(a : ℂ)) * (homodyneAngle N k : ℂ)) =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      have : Complex.I * (-(a : ℂ)) * (homodyneAngle N k : ℂ) = (-(θ : ℂ)) * Complex.I := by
        dsimp [θ]; push_cast; ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [he1, he2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    dsimp [θ]
    linear_combination -((s a * (Real.sin ((a : ℝ) * homodyneAngle N k) : ℂ)) * hI2)
  have hα_zero (b : ℤ) (hb : b ∈ Finset.Icc (-(nmax : ℤ)) (nmax : ℤ)) : α b = 0 := by
    have hsum0 :
        (∑ k : Fin N, Complex.exp (-(Complex.I * (b : ℂ) * (homodyneAngle N k : ℂ))) *
          ∑ d ∈ Finset.Icc (-(nmax : ℤ)) (nmax : ℤ),
            α d * Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ))) = 0 := by
      simp_rw [hexpand, mul_zero, Finset.sum_const_zero]
    have hswap :
        (∑ k : Fin N, Complex.exp (-(Complex.I * (b : ℂ) * (homodyneAngle N k : ℂ))) *
          ∑ d ∈ Finset.Icc (-(nmax : ℤ)) (nmax : ℤ),
            α d * Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ))) =
        ∑ d ∈ Finset.Icc (-(nmax : ℤ)) (nmax : ℤ),
          α d * ∑ k : Fin N, Complex.exp (Complex.I * ((d - b : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp :
          Complex.exp (-(Complex.I * (b : ℂ) * (homodyneAngle N k : ℂ))) *
            Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ)) =
          Complex.exp (Complex.I * ((d - b : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (-(Complex.I * (b : ℂ) * (homodyneAngle N k : ℂ))) *
            (α d * Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ)))
          = α d * (Complex.exp (-(Complex.I * (b : ℂ) * (homodyneAngle N k : ℂ))) *
              Complex.exp (Complex.I * (d : ℂ) * (homodyneAngle N k : ℂ))) := by ring
        _ = _ := by rw [hexp]
    rw [hswap, Finset.sum_eq_single b] at hsum0
    · simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum0
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      exact (mul_eq_zero.mp hsum0).resolve_right hNne
    · intro d hd hdb
      have hdb_ne : d - b ≠ 0 := sub_ne_zero.mpr hdb
      have hdb_abs : |d - b| < (N : ℤ) := by
        simp only [Finset.mem_Icc] at hd hb
        rw [abs_lt]; omega
      rw [sum_exp_homodyneAngle hNpos (d - b) hdb_ne hdb_abs, mul_zero]
    · intro hm; exact absurd hb hm
  refine ⟨by simpa [α] using hα_zero 0 (by simp [Finset.mem_Icc]), fun a ha => ?_⟩
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have han : a ≤ nmax := (Finset.mem_Icc.mp ha).2
  have h1 := hα_zero (a : ℤ) (by simp only [Finset.mem_Icc]; omega)
  have h2 := hα_zero (-(a : ℤ)) (by simp only [Finset.mem_Icc]; omega)
  have hpos : (0 : ℤ) < (a : ℤ) := by omega
  have hne : (a : ℤ) ≠ 0 := by omega
  have hneg_ne : -(a : ℤ) ≠ 0 := by omega
  have hneg_notpos : ¬((0 : ℤ) < -(a : ℤ)) := by omega
  simp only [α, hne, hpos, ↓reduceIte, Int.toNat_natCast] at h1
  simp only [α, hneg_ne, hneg_notpos, ↓reduceIte, neg_neg, Int.toNat_natCast] at h2
  have hc : c a = 0 := by linear_combination h1 + h2
  have hs : s a = 0 := by
    have hIs : Complex.I * s a = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp hIs).resolve_left Complex.I_ne_zero
  exact ⟨hc, hs⟩

/-- Real specialization of Lemma 1 (p. 5, Eq. (34)): the `N × (2 nmax + 1)` real phase matrix `A`
has trivial kernel whenever `N ≥ 2 nmax + 1`. -/
theorem lemma1_phase_fullColumnRank_real {nmax N : ℕ} (hN : 2 * nmax + 1 ≤ N)
    (c s : ℕ → ℝ)
    (hzero : ∀ k : Fin N,
      c 0 + ∑ a ∈ Finset.Icc 1 nmax,
        (c a * Real.cos ((a : ℝ) * homodyneAngle N k) +
         s a * Real.sin ((a : ℝ) * homodyneAngle N k)) = 0) :
    c 0 = 0 ∧ ∀ a ∈ Finset.Icc 1 nmax, c a = 0 ∧ s a = 0 := by
  have hC := lemma1_phase_fullColumnRank hN (fun a => (c a : ℂ)) (fun a => (s a : ℂ)) (fun k => by
    have hk := congrArg (fun x : ℝ => (x : ℂ)) (hzero k)
    simpa [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using hk)
  exact ⟨Complex.ofReal_eq_zero.mp hC.1,
    fun a ha => ⟨Complex.ofReal_eq_zero.mp (hC.2 a ha).1, Complex.ofReal_eq_zero.mp (hC.2 a ha).2⟩⟩

/-! ## Section 2: Block Decoupling of the Measurement Matrix (Eqs. (26)–(33)) -/

/-- The `(nmax + 1)`-cutoff diagonal Hermite block condition (`H_a` full column rank for every
offset `a = 0, ..., nmax`, Eq. (38)): for every offset `a ≤ nmax`, the `M` bin integrals
`i ↦ (m ↦ H_{S i}^{(m, m + a)})` span `ℝ^{nmax - a + 1}` (equivalently `H_a` has trivial kernel). -/
def HermiteBlocksFullRank (nmax M : ℕ) (S : Fin M → Set ℝ) : Prop :=
  ∀ (a : ℕ) (_ha : a ≤ nmax) (q : Fin (nmax - a + 1) → ℝ),
    (∀ i : Fin M, (∑ m : Fin (nmax - a + 1), homodyneIntegral (S i) m.1 (m.1 + a) * q m) = 0) →
    q = 0

/-- Equations (26)–(33) decoupling: when `N ≥ 2 nmax + 1` and `HermiteBlocksFullRank nmax M S`
holds, the discrete homodyne operators `{homodyneEffect nmax N (S i) k}` annihilate NO nonzero
operator `X : Operator (nmax + 1)` (full matrix-space informational completeness). -/
theorem homodyne_effects_complete_of_blocks {nmax N M : ℕ} (hN : 2 * nmax + 1 ≤ N)
    (S : Fin M → Set ℝ) (hH : HermiteBlocksFullRank nmax M S)
    (X : Operator (nmax + 1))
    (hX : ∀ (i : Fin M) (k : Fin N), (homodyneEffect nmax N (S i) k * X).trace = 0) :
    X = 0 := by
  have hNpos : 0 < N := by omega
  have hNne : ((1 / (N : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero this)
  -- For each bin i, rewrite Tr(Π_{i,k} X) = 0 as a trig polynomial in θ_k
  have hblocks (i : Fin M) :
      (∑ m : Fin (nmax + 1), (homodyneIntegral (S i) m.1 m.1 : ℂ) * X m m) = 0 ∧
      ∀ (a : ℕ) (ha : a ∈ Finset.Icc 1 nmax),
        (∑ m : Fin (nmax - a + 1),
          (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
            X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; have := (Finset.mem_Icc.mp ha).2; omega⟩) = 0 ∧
        (∑ m : Fin (nmax - a + 1),
          (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
            X ⟨m.1 + a, by have := m.isLt; have := (Finset.mem_Icc.mp ha).2; omega⟩ ⟨m.1, by have := m.isLt; omega⟩) = 0 := by
    let c : ℕ → ℂ := fun a =>
      if h0 : a = 0 then
        ∑ m : Fin (nmax + 1), (homodyneIntegral (S i) m.1 m.1 : ℂ) * X m m
      else if ha : a ≤ nmax then
        ∑ m : Fin (nmax - a + 1),
          (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
            (X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; omega⟩ +
             X ⟨m.1 + a, by have := m.isLt; omega⟩ ⟨m.1, by have := m.isLt; omega⟩)
      else 0
    let s : ℕ → ℂ := fun a =>
      if h0 : a = 0 then 0
      else if ha : a ≤ nmax then
        Complex.I * ∑ m : Fin (nmax - a + 1),
          (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
            (X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; omega⟩ -
             X ⟨m.1 + a, by have := m.isLt; omega⟩ ⟨m.1, by have := m.isLt; omega⟩)
      else 0
    have htrig (k : Fin N) :
        c 0 + ∑ a ∈ Finset.Icc 1 nmax,
          (c a * (Real.cos ((a : ℝ) * homodyneAngle N k) : ℂ) +
           s a * (Real.sin ((a : ℝ) * homodyneAngle N k) : ℂ)) = 0 := by
      have htr := hX i k
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, homodyneEffect, Matrix.of_apply] at htr
      have hpull :
          (∑ m : Fin (nmax + 1), ∑ n : Fin (nmax + 1),
            ((1 / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
              (homodyneIntegral (S i) m.1 n.1 : ℂ) * X n m) =
          ((1 / (N : ℝ) : ℝ) : ℂ) *
            ∑ m : Fin (nmax + 1), ∑ n : Fin (nmax + 1),
              Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
                (homodyneIntegral (S i) m.1 n.1 : ℂ) * X n m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hpull] at htr
      have hsum0 := (mul_eq_zero.mp htr).resolve_left hNne
      -- Partition (m, n) into m = n, m < n (a = n - m), and m > n (a = m - n)
      have hdecomp :
          (∑ m : Fin (nmax + 1), ∑ n : Fin (nmax + 1),
            Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
              (homodyneIntegral (S i) m.1 n.1 : ℂ) * X n m) =
          c 0 + ∑ a ∈ Finset.Icc 1 nmax,
            (c a * (Real.cos ((a : ℝ) * homodyneAngle N k) : ℂ) +
             s a * (Real.sin ((a : ℝ) * homodyneAngle N k) : ℂ)) := by
        rw [← Fintype.sum_prod_type']
        let f : Fin (nmax + 1) × Fin (nmax + 1) → ℂ := fun p =>
          Complex.exp (Complex.I * (((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) *
            (homodyneIntegral (S i) p.1.1 p.2.1 : ℂ) * X p.2 p.1
        change (∑ p : Fin (nmax + 1) × Fin (nmax + 1), f p) = _
        let S0 := Finset.univ.filter (fun p : Fin (nmax + 1) × Fin (nmax + 1) => p.1.1 = p.2.1)
        let Spos := Finset.univ.filter (fun p : Fin (nmax + 1) × Fin (nmax + 1) => p.2.1 < p.1.1)
        let Sneg := Finset.univ.filter (fun p : Fin (nmax + 1) × Fin (nmax + 1) => p.1.1 < p.2.1)
        have hpart : (Finset.univ : Finset (Fin (nmax + 1) × Fin (nmax + 1))) =
            S0 ∪ (Spos ∪ Sneg) := by
          ext p
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
            S0, Spos, Sneg]
          omega
        have hd1 : Disjoint S0 (Spos ∪ Sneg) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, S0, Spos, Sneg] at h1 h2
          omega
        have hd2 : Disjoint Spos Sneg := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg] at h1 h2
          omega
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
        have hS0 : (∑ p ∈ S0, f p) = c 0 := by
          simp only [c, ↓reduceDIte]
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ h₁ p₂ h₂ heq
            have h1' : p₁.1.1 = p₁.2.1 := (Finset.mem_filter.mp h₁).2
            have h2' : p₂.1.1 = p₂.2.1 := (Finset.mem_filter.mp h₂).2
            have hval : p₁.1.1 = p₂.1.1 := congrArg Fin.val heq
            exact Prod.ext heq (Fin.ext (by omega))
          · intro m _
            exact ⟨(m, m), by simp [S0], rfl⟩
          · intro p hmn
            have hmn' : p.1.1 = p.2.1 := (Finset.mem_filter.mp hmn).2
            have hmeq : p.1 = p.2 := Fin.ext hmn'
            simp [f, hmeq]
        have hSpos :
            (∑ p ∈ Spos, f p) =
              ∑ a ∈ Finset.Icc 1 nmax,
                if ha : a ≤ nmax then
                  Complex.exp (Complex.I * (a : ℂ) * (homodyneAngle N k : ℂ)) *
                    ∑ m : Fin (nmax - a + 1),
                      (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
                        X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; omega⟩
                else 0 := by
          have hpair :
              (∑ p ∈ Spos, f p) =
                ∑ a ∈ Finset.Icc 1 nmax,
                  ∑ p ∈ Spos.filter (fun p => p.1.1 - p.2.1 = a), f p := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
                true_and, Spos]
              constructor
              · intro hlt
                refine ⟨p.1.1 - p.2.1, ⟨by omega, by have := p.1.isLt; omega⟩, hlt, rfl⟩
              · rintro ⟨a, _, hlt, _⟩; exact hlt
            · intro a₁ _ a₂ _ hne
              show Disjoint _ _
              rw [Finset.disjoint_left]; intro p h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [hpair]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have han : a ≤ nmax := (Finset.mem_Icc.mp ha).2
          simp only [han, ↓reduceDIte]
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun p hp =>
              ⟨p.2.1, by
                have hp1 : p.2.1 < p.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                have hp2 : p.1.1 - p.2.1 = a := (Finset.mem_filter.mp hp).2
                have := p.1.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ h₁ p₂ h₂ heq
            have hlt1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
            have hdiff1 : p₁.1.1 - p₁.2.1 = a := (Finset.mem_filter.mp h₁).2
            have hlt2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
            have hdiff2 : p₂.1.1 - p₂.2.1 = a := (Finset.mem_filter.mp h₂).2
            have hn : p₁.2.1 = p₂.2.1 := congrArg (Fin.val : Fin (nmax - a + 1) → ℕ) heq
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext hn)
          · intro m _
            have hm_lt := m.isLt
            refine ⟨(⟨m.1 + a, by omega⟩, ⟨m.1, by omega⟩), ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Spos]
            omega
          · intro p hmn
            have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmn).1).2
            have hdiff : p.1.1 - p.2.1 = a := (Finset.mem_filter.mp hmn).2
            have hm_lt := p.1.isLt
            dsimp only [f]
            have hsub : ((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) = (a : ℤ) := by omega
            have hm_add : p.2.1 + a = p.1.1 := by omega
            have hXeq : X ⟨p.2.1, by omega⟩ ⟨p.2.1 + a, by omega⟩ = X p.2 p.1 := by
              congr 1; exact Fin.ext hm_add
            have hHeq : homodyneIntegral (S i) p.1.1 p.2.1 = homodyneIntegral (S i) p.2.1 (p.2.1 + a) := by
              rw [homodyneIntegral_symm, hm_add]
            rw [hsub, hXeq, hHeq]
            push_cast
            ring
        have hSneg :
            (∑ p ∈ Sneg, f p) =
              ∑ a ∈ Finset.Icc 1 nmax,
                if ha : a ≤ nmax then
                  Complex.exp (Complex.I * (-(a : ℂ)) * (homodyneAngle N k : ℂ)) *
                    ∑ m : Fin (nmax - a + 1),
                      (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
                        X ⟨m.1 + a, by have := m.isLt; omega⟩ ⟨m.1, by have := m.isLt; omega⟩
                else 0 := by
          have hpair :
              (∑ p ∈ Sneg, f p) =
                ∑ a ∈ Finset.Icc 1 nmax,
                  ∑ p ∈ Sneg.filter (fun p => p.2.1 - p.1.1 = a), f p := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
                true_and, Sneg]
              constructor
              · intro hlt
                refine ⟨p.2.1 - p.1.1, ⟨by omega, by have := p.2.isLt; omega⟩, hlt, rfl⟩
              · rintro ⟨a, _, hlt, _⟩; exact hlt
            · intro a₁ _ a₂ _ hne
              show Disjoint _ _
              rw [Finset.disjoint_left]; intro p h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [hpair]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have han : a ≤ nmax := (Finset.mem_Icc.mp ha).2
          simp only [han, ↓reduceDIte]
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun p hp =>
              ⟨p.1.1, by
                have hp1 : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                have hp2 : p.2.1 - p.1.1 = a := (Finset.mem_filter.mp hp).2
                have := p.2.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ h₁ p₂ h₂ heq
            have hlt1 : p₁.1.1 < p₁.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
            have hdiff1 : p₁.2.1 - p₁.1.1 = a := (Finset.mem_filter.mp h₁).2
            have hlt2 : p₂.1.1 < p₂.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
            have hdiff2 : p₂.2.1 - p₂.1.1 = a := (Finset.mem_filter.mp h₂).2
            have hm : p₁.1.1 = p₂.1.1 := congrArg (Fin.val : Fin (nmax - a + 1) → ℕ) heq
            exact Prod.ext (Fin.ext hm) (Fin.ext (by omega))
          · intro m _
            have hm_lt := m.isLt
            refine ⟨(⟨m.1, by omega⟩, ⟨m.1 + a, by omega⟩), ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sneg]
            omega
          · intro p hmn
            have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmn).1).2
            have hdiff : p.2.1 - p.1.1 = a := (Finset.mem_filter.mp hmn).2
            have hn_lt := p.2.isLt
            dsimp only [f]
            have hsub : (((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℂ) = -(a : ℂ) := by
              have : (p.1.1 : ℤ) - (p.2.1 : ℤ) = -(a : ℤ) := by omega
              exact_mod_cast this
            have hn_add : p.1.1 + a = p.2.1 := by omega
            have hXeq : X ⟨p.1.1 + a, by omega⟩ ⟨p.1.1, by omega⟩ = X p.2 p.1 := by
              congr 1; exact Fin.ext hn_add
            have hHeq : homodyneIntegral (S i) p.1.1 p.2.1 = homodyneIntegral (S i) p.1.1 (p.1.1 + a) := by
              rw [hn_add]
            rw [hsub, hXeq, hHeq]
            ring
        rw [hS0, hSpos, hSneg, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have han : a ≤ nmax := (Finset.mem_Icc.mp ha).2
        have ha0 : a ≠ 0 := by omega
        simp only [c, s, ha0, han, ↓reduceDIte]
        let A := ∑ m : Fin (nmax - a + 1),
          (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
            X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; omega⟩
        let B := ∑ m : Fin (nmax - a + 1),
          (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
            X ⟨m.1 + a, by have := m.isLt; omega⟩ ⟨m.1, by have := m.isLt; omega⟩
        have hadd : (∑ m : Fin (nmax - a + 1),
            (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
              (X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; omega⟩ +
               X ⟨m.1 + a, by have := m.isLt; omega⟩ ⟨m.1, by have := m.isLt; omega⟩)) =
            A + B := by
          dsimp only [A, B]; simp_rw [mul_add, Finset.sum_add_distrib]
        have hsub : (∑ m : Fin (nmax - a + 1),
            (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
              (X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; omega⟩ -
               X ⟨m.1 + a, by have := m.isLt; omega⟩ ⟨m.1, by have := m.isLt; omega⟩)) =
            A - B := by
          dsimp only [A, B]; simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hadd, hsub]
        let θ : ℝ := (a : ℝ) * homodyneAngle N k
        have he1 : Complex.exp (Complex.I * (a : ℂ) * (homodyneAngle N k : ℂ)) =
            (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
          have : Complex.I * (a : ℂ) * (homodyneAngle N k : ℂ) = (θ : ℂ) * Complex.I := by
            dsimp [θ]; push_cast; ring
          rw [this, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
        have he2 : Complex.exp (Complex.I * (-(a : ℂ)) * (homodyneAngle N k : ℂ)) =
            (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
          have : Complex.I * (-(a : ℂ)) * (homodyneAngle N k : ℂ) = (-(θ : ℂ)) * Complex.I := by
            dsimp [θ]; push_cast; ring
          rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_cos, Complex.ofReal_sin]; ring
        change Complex.exp (Complex.I * (a : ℂ) * (homodyneAngle N k : ℂ)) * A +
            Complex.exp (Complex.I * (-(a : ℂ)) * (homodyneAngle N k : ℂ)) * B = _
        rw [he1, he2]
        dsimp [θ]; ring
      rw [← hdecomp]
      exact hsum0
    have hlem1 := lemma1_phase_fullColumnRank hN c s htrig
    refine ⟨by simpa [c] using hlem1.1, fun a ha => ?_⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have han : a ≤ nmax := (Finset.mem_Icc.mp ha).2
    have ha0 : a ≠ 0 := by omega
    have hca := (hlem1.2 a ha).1
    have hsa := (hlem1.2 a ha).2
    simp only [c, s, ha0, han, ↓reduceDIte] at hca hsa
    have hsa' := (mul_eq_zero.mp hsa).resolve_left Complex.I_ne_zero
    let A := ∑ m : Fin (nmax - a + 1),
      (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
        X ⟨m.1, by have := m.isLt; omega⟩ ⟨m.1 + a, by have := m.isLt; omega⟩
    let B := ∑ m : Fin (nmax - a + 1),
      (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) *
        X ⟨m.1 + a, by have := m.isLt; omega⟩ ⟨m.1, by have := m.isLt; omega⟩
    have hAB : A + B = 0 := by
      simpa only [A, B, mul_add, Finset.sum_add_distrib] using hca
    have hAB' : A - B = 0 := by
      simpa only [A, B, mul_sub, Finset.sum_sub_distrib] using hsa'
    exact ⟨by linear_combination (hAB + hAB') / 2, by linear_combination (hAB - hAB') / 2⟩
  -- Apply HermiteBlocksFullRank to real and imaginary parts of each diagonal offset a
  have hcomplex_ker (a : ℕ) (ha : a ≤ nmax) (q : Fin (nmax - a + 1) → ℂ)
      (hq : ∀ i : Fin M, (∑ m : Fin (nmax - a + 1), (homodyneIntegral (S i) m.1 (m.1 + a) : ℂ) * q m) = 0) :
      q = 0 := by
    have hre : (fun m => (q m).re) = 0 := hH a ha (fun m => (q m).re) (fun i => by
      have hi := congrArg Complex.re (hq i)
      simpa [Complex.re_sum, Complex.mul_re] using hi)
    have him : (fun m => (q m).im) = 0 := hH a ha (fun m => (q m).im) (fun i => by
      have hi := congrArg Complex.im (hq i)
      simpa [Complex.im_sum, Complex.mul_im] using hi)
    funext m
    exact Complex.ext (congrFun hre m) (congrFun him m)
  ext m n
  simp only [Matrix.zero_apply]
  rcases lt_trichotomy m.1 n.1 with hlt | heq | hgt
  · let a := n.1 - m.1
    have ha1 : 1 ≤ a := by omega
    have han : a ≤ nmax := by have := n.isLt; omega
    have hq := hcomplex_ker a han
      (fun j => X ⟨j.1, by have := j.isLt; omega⟩ ⟨j.1 + a, by have := j.isLt; omega⟩)
      (fun i => ((hblocks i).2 a (Finset.mem_Icc.mpr ⟨ha1, han⟩)).1)
    have hm_idx : m.1 < nmax - a + 1 := by have := n.isLt; omega
    have hval := congrFun hq ⟨m.1, hm_idx⟩
    have hm1 : (⟨m.1, by have := m.isLt; omega⟩ : Fin (nmax + 1)) = m := rfl
    have hn1 : (⟨m.1 + a, by have := n.isLt; dsimp [a]; omega⟩ : Fin (nmax + 1)) = n :=
      Fin.ext (by dsimp [a]; omega)
    simpa only [hm1, hn1, Pi.zero_apply] using hval
  · have hmn : m = n := Fin.ext heq
    subst hmn
    have hq := hcomplex_ker 0 (Nat.zero_le nmax)
      (fun j => X j j)
      (fun i => by
        have h0 := (hblocks i).1
        simpa only [Nat.sub_zero, add_zero] using h0)
    have hval := congrFun hq m
    simpa only [Pi.zero_apply] using hval
  · let a := m.1 - n.1
    have ha1 : 1 ≤ a := by omega
    have han : a ≤ nmax := by have := m.isLt; omega
    have hq := hcomplex_ker a han
      (fun j => X ⟨j.1 + a, by have := j.isLt; omega⟩ ⟨j.1, by have := j.isLt; omega⟩)
      (fun i => ((hblocks i).2 a (Finset.mem_Icc.mpr ⟨ha1, han⟩)).2)
    have hn_idx : n.1 < nmax - a + 1 := by have := m.isLt; omega
    have hval := congrFun hq ⟨n.1, hn_idx⟩
    have hm1 : (⟨n.1 + a, by have := m.isLt; dsimp [a]; omega⟩ : Fin (nmax + 1)) = m :=
      Fin.ext (by dsimp [a]; omega)
    have hn1 : (⟨n.1, by have := n.isLt; omega⟩ : Fin (nmax + 1)) = n := rfl
    simpa only [hm1, hn1, Pi.zero_apply] using hval

/-! ## Section 3: Lemma 2 & Theorem IV.1 — Existence of Informationally Complete Bins -/

/-- For every offset `a ≤ nmax` and every nonzero vector `q : Fin (nmax - a + 1) → ℝ`, the weighted
Hermite polynomial combination `∑_m q_m c_m c_{m+a} H_m(x) H_{m+a}(x)` is a nonzero polynomial. -/
theorem hermite_comb_poly_ne_zero {nmax a : ℕ} (_ha : a ≤ nmax)
    (q : Fin (nmax - a + 1) → ℝ) (hq : q ≠ 0) :
    (∑ m : Fin (nmax - a + 1),
      C (q m * hermiteNormConst m.1 * hermiteNormConst (m.1 + a)) *
        (physHermite m.1 * physHermite (m.1 + a))) ≠ 0 := by
  let S : Finset (Fin (nmax - a + 1)) := Finset.univ.filter fun m => q m ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hq; funext m
    by_contra hm
    have : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    rw [hemp] at this
    exact Finset.notMem_empty _ this
  let m0 := S.max' hSne
  have hm0_ne : q m0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  let d0 : ℕ := 2 * m0.1 + a
  intro hzero
  have hcoeff := congrArg (fun P : Polynomial ℝ => P.coeff d0) hzero
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  have hother (m : Fin (nmax - a + 1)) (hm : m ≠ m0) :
      (C (q m * hermiteNormConst m.1 * hermiteNormConst (m.1 + a)) *
        (physHermite m.1 * physHermite (m.1 + a))).coeff d0 = 0 := by
    by_cases hqm : q m = 0
    · simp [hqm]
    · have hmem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm⟩
      have hle : m ≤ m0 := Finset.le_max' S m hmem
      have hlt : m.1 < m0.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hm)
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (C (q m * hermiteNormConst m.1 * hermiteNormConst (m.1 + a)) *
              (physHermite m.1 * physHermite (m.1 + a))).natDegree
          ≤ (C (q m * hermiteNormConst m.1 * hermiteNormConst (m.1 + a))).natDegree +
              (physHermite m.1 * physHermite (m.1 + a)).natDegree := natDegree_mul_le
        _ ≤ 0 + ((physHermite m.1).natDegree + (physHermite (m.1 + a)).natDegree) := by
              rw [natDegree_C]; exact Nat.add_le_add_left natDegree_mul_le 0
        _ = 2 * m.1 + a := by rw [physHermite_natDegree, physHermite_natDegree]; omega
        _ < d0 := by dsimp [d0]; omega
  rw [Finset.sum_eq_single m0 (fun m _ hm => hother m hm)
    (fun hm => absurd (Finset.mem_univ _) hm)] at hcoeff
  have hdeg_prod : (physHermite m0.1 * physHermite (m0.1 + a)).natDegree = d0 := by
    rw [natDegree_mul (physHermite_ne_zero _) (physHermite_ne_zero _),
      physHermite_natDegree, physHermite_natDegree]
    dsimp [d0]; omega
  have hlead_prod : (physHermite m0.1 * physHermite (m0.1 + a)).leadingCoeff = (2 : ℝ) ^ d0 := by
    rw [leadingCoeff_mul, physHermite_leadingCoeff, physHermite_leadingCoeff, ← pow_add]
    congr 1; dsimp [d0]; omega
  rw [Polynomial.coeff_C_mul, ← hdeg_prod, Polynomial.coeff_natDegree, hlead_prod] at hcoeff
  have hc1 : 0 < hermiteNormConst m0.1 := hermiteNormConst_pos _
  have hc2 : 0 < hermiteNormConst (m0.1 + a) := hermiteNormConst_pos _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ d0 := by positivity
  have hprod_ne : q m0 * hermiteNormConst m0.1 * hermiteNormConst (m0.1 + a) * (2 : ℝ) ^ d0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hm0_ne hc1.ne') hc2.ne') h2.ne'
  exact hprod_ne hcoeff

/-- Any nonzero real polynomial has constant strict sign for all sufficiently large `x ≥ R`. -/
theorem poly_eventually_const_sign {P : Polynomial ℝ} (hP : P ≠ 0) (x0 : ℝ) :
    ∃ R : ℝ, x0 ≤ R ∧ ((∀ x, R ≤ x → 0 < P.eval x) ∨ (∀ x, R ≤ x → P.eval x < 0)) := by
  have hpos_of_lc : ∀ Q : Polynomial ℝ, 0 < Q.leadingCoeff →
      ∃ R : ℝ, x0 ≤ R ∧ ∀ x, R ≤ x → 0 < Q.eval x := by
    intro Q hlc
    let d := Q.natDegree
    let S : ℝ := ∑ i ∈ Finset.range d, |Q.coeff i|
    let R : ℝ := max (max x0 1) (1 + 2 * S / Q.leadingCoeff)
    refine ⟨R, le_trans (le_max_left x0 1) (le_max_left _ _), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right x0 1) (le_max_left _ _)) hx
    have hx_pos : 0 < x := by linarith
    have hxS : 1 + 2 * S / Q.leadingCoeff ≤ x := le_trans (le_max_right _ _) hx
    have hsplit : Q.eval x = Q.leadingCoeff * x ^ d + ∑ i ∈ Finset.range d, Q.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have htail : |∑ i ∈ Finset.range d, Q.coeff i * x ^ i| ≤ S * x ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, Q.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range d, |Q.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, |Q.coeff i| * x ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [abs_mul, abs_pow, abs_of_pos hx_pos]
              have hle : i ≤ d - 1 := by
                have := Finset.mem_range.mp hi; omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hle) (abs_nonneg _)
        _ = S * x ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hbound : S * x ^ (d - 1) < Q.leadingCoeff * x ^ d := by
      by_cases hd0 : d = 0
      · have hS0 : S = 0 := by simp [S, hd0]
        rw [hS0, zero_mul, hd0, pow_zero, mul_one]
        exact hlc
      · have hd1 : d = (d - 1) + 1 := by omega
        have hpow : x ^ d = x ^ (d - 1) * x := by conv_lhs => rw [hd1, pow_succ]
        rw [hpow]
        have hSlt : S < Q.leadingCoeff * x := by
          have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have h1 : Q.leadingCoeff + 2 * S ≤ Q.leadingCoeff * x := by
            have := mul_le_mul_of_nonneg_left hxS hlc.le
            have hsimp : Q.leadingCoeff * (1 + 2 * S / Q.leadingCoeff) = Q.leadingCoeff + 2 * S := by
              field_simp [hlc.ne']
            linarith
          linarith
        have hxpow_pos : 0 < x ^ (d - 1) := pow_pos hx_pos _
        nlinarith
    have hlow : -(S * x ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, Q.coeff i * x ^ i := (abs_le.mp htail).1
    linarith
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rcases lt_or_gt_of_ne hlc with hlt | hgt
  · have hneg_lc : 0 < (-P).leadingCoeff := by rw [Polynomial.leadingCoeff_neg]; linarith
    rcases hpos_of_lc (-P) hneg_lc with ⟨R, hR, hpos⟩
    refine ⟨R, hR, Or.inr fun x hx => ?_⟩
    have := hpos x hx
    rw [Polynomial.eval_neg] at this
    linarith
  · rcases hpos_of_lc P hgt with ⟨R, hR, hpos⟩
    exact ⟨R, hR, Or.inl hpos⟩

/-- If `f` is continuous and strictly positive on `[R, ∞)`, then both `t ↦ ∫_{Ico x0 t} f` and
`t ↦ ∫_{Iio t} f` are strictly increasing on `[R, ∞)`. -/
private theorem strictMonoOn_setIntegral_Ico {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f) {x0 R : ℝ} (hR : x0 ≤ R) (hpos : ∀ x, R ≤ x → 0 < f x) :
    StrictMonoOn (fun t => ∫ x in Set.Ico x0 t, f x) (Set.Ici R) := by
  intro s hs t ht hst
  dsimp only
  have hdisj : Disjoint (Set.Ico x0 s) (Set.Ico s t) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt.mpr hx2.1 hx1.2
  have h1 : (∫ x in Set.Ico x0 t, f x) =
      (∫ x in Set.Ico x0 s, f x) + (∫ x in Set.Ico s t, f x) := by
    have hunion : Set.Ico x0 t = Set.Ico x0 s ∪ Set.Ico s t :=
      (Set.Ico_union_Ico_eq_Ico (le_trans hR hs) hst.le).symm
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
      hf_int.integrableOn hf_int.integrableOn]
  rw [h1]
  have hpos_int : 0 < ∫ x in Set.Ico s t, f x := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst.le]
    exact intervalIntegral.integral_pos hst hf_cont.continuousOn
      (fun x hx => (hpos x (le_trans hs hx.1.le)).le)
      ⟨s, ⟨le_rfl, hst.le⟩, hpos s hs⟩
  linarith

private theorem strictMonoOn_setIntegral_Iio {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f) {R : ℝ} (hpos : ∀ x, R ≤ x → 0 < f x) :
    StrictMonoOn (fun t => ∫ x in Set.Iio t, f x) (Set.Ici R) := by
  intro s hs t ht hst
  dsimp only
  have h1 : (∫ x in Set.Iio t, f x) =
      (∫ x in Set.Iio s, f x) + (∫ x in Set.Ico s t, f x) := by
    have hunion : Set.Iio t = Set.Iio s ∪ Set.Ico s t := (Set.Iio_union_Ico_eq_Iio hst.le).symm
    have hdisj : Disjoint (Set.Iio s) (Set.Ico s t) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt.mpr hx2.1 hx1
    rw [hunion, setIntegral_union hdisj measurableSet_Ico hf_int.integrableOn hf_int.integrableOn]
  rw [h1]
  have hpos_int : 0 < ∫ x in Set.Ico s t, f x := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst.le]
    exact intervalIntegral.integral_pos hst hf_cont.continuousOn
      (fun x hx => (hpos x (le_trans hs hx.1.le)).le)
      ⟨s, ⟨le_rfl, hst.le⟩, hpos s hs⟩
  linarith

/-- Pigeonhole zero-avoidance lemma: given finitely many functions `F : Fin K → ℝ → ℝ` that are each
strictly monotone or strictly antitone on `[R, ∞)`, there exists `t > R` where ALL `F j t ≠ 0`
simultaneously. -/
theorem exists_simultaneous_nonzero_of_tail_mono {K : ℕ} (F : Fin K → ℝ → ℝ) (R : ℝ)
    (hmono : ∀ j : Fin K, StrictMonoOn (F j) (Set.Ici R) ∨ StrictAntiOn (F j) (Set.Ici R)) :
    ∃ t : ℝ, R < t ∧ ∀ j : Fin K, F j t ≠ 0 := by
  by_contra hall
  push Not at hall
  have hpick : ∀ r : Fin (K + 1), ∃ j : Fin K, F j (R + 1 + (r.1 : ℝ)) = 0 := fun r =>
    hall (R + 1 + (r.1 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) r.1])
  choose g hg using hpick
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨r₁, r₂, hne, hgeq⟩
  let x₁ : ℝ := R + 1 + (r₁.1 : ℝ)
  let x₂ : ℝ := R + 1 + (r₂.1 : ℝ)
  have hx₁ : x₁ ∈ Set.Ici R := by
    show R ≤ R + 1 + (r₁.1 : ℝ); linarith [Nat.cast_nonneg (α := ℝ) r₁.1]
  have hx₂ : x₂ ∈ Set.Ici R := by
    show R ≤ R + 1 + (r₂.1 : ℝ); linarith [Nat.cast_nonneg (α := ℝ) r₂.1]
  have hxne : x₁ ≠ x₂ := by
    intro h
    have : (r₁.1 : ℝ) = (r₂.1 : ℝ) := by dsimp [x₁, x₂] at h; linarith
    exact hne (Fin.ext (Nat.cast_injective this))
  have hfeq : F (g r₁) x₁ = F (g r₁) x₂ := by
    rw [hg r₁, hgeq, hg r₂]
  rcases hmono (g r₁) with hm | ha
  · exact hxne (hm.injOn hx₁ hx₂ hfeq)
  · exact hxne (ha.injOn hx₁ hx₂ hfeq)

/-- Helper: given any proper submodule `W` of `Fin d → ℝ`, there exists a nonzero vector `q`
orthogonal to every `w ∈ W` (`∑ m, w m * q m = 0`). -/
private theorem exists_nonzero_orth_to_submodule {d : ℕ} (W : Submodule ℝ (Fin d → ℝ))
    (hW : W ≠ ⊤) :
    ∃ q : Fin d → ℝ, q ≠ 0 ∧ ∀ w ∈ W, (∑ m : Fin d, w m * q m) = 0 := by
  -- Transport along WithLp.equiv 2 (Fin d → ℝ) to EuclideanSpace ℝ (Fin d)
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W.map e.toLinearMap
  have hU : U ≠ ⊤ := by
    intro htop
    apply hW
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ U := by rw [htop]; trivial
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
    have : y = x := e.injective hyx
    rwa [← this]
  have horth_ne : Uᗮ ≠ ⊥ := by
    intro hbot
    apply hU
    rw [← Submodule.orthogonal_orthogonal U, hbot, Submodule.bot_orthogonal_eq_top]
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨u, hu_mem, hu_ne⟩
  refine ⟨e.symm u, fun h0 => hu_ne (e.symm.injective (by simp [h0])), fun w hw => ?_⟩
  have hinner : ⟪u, e w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal U u).mp hu_mem (e w) (Submodule.mem_map_of_mem hw)
  have hdot : ⟪u, e w⟫_ℝ = ∑ m : Fin d, w m * (e.symm u) m := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial, e]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (e w).ofLp m * u.ofLp m = w m * (e.symm u) m
    rfl
  linarith

/-- One simultaneous rank-lifting step for `Iio` (first cut `c_0`) or `Ico x_prev` (subsequent cuts)
across all `a : Fin (nmax + 1)` simultaneously. -/
private theorem exists_simultaneous_rank_lift (nmax : ℕ) (useIio : Bool) (xprev : ℝ)
    (W : ∀ a : Fin (nmax + 1), Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ)) :
    ∃ t : ℝ, xprev < t ∧
      ∀ a : Fin (nmax + 1), W a ≠ ⊤ →
        (fun m : Fin (nmax - a.1 + 1) =>
          homodyneIntegral (if useIio then Set.Iio t else Set.Ico xprev t) m.1 (m.1 + a.1)) ∉ W a := by
  have hchoose (a : Fin (nmax + 1)) :
      ∃ q : Fin (nmax - a.1 + 1) → ℝ,
        q ≠ 0 ∧ (W a ≠ ⊤ → ∀ w ∈ W a, (∑ m, w m * q m) = 0) := by
    by_cases htop : W a = ⊤
    · refine ⟨fun _ => 1, ?_, fun h => absurd htop h⟩
      intro h0
      have := congrFun h0 ⟨0, Nat.succ_pos _⟩
      norm_num at this
    · rcases exists_nonzero_orth_to_submodule (W a) htop with ⟨q, hq_ne, hq_orth⟩
      exact ⟨q, hq_ne, fun _ => hq_orth⟩
  choose q hq_ne hq_orth using hchoose
  let P : Fin (nmax + 1) → Polynomial ℝ := fun a =>
    ∑ m : Fin (nmax - a.1 + 1),
      C (q a m * hermiteNormConst m.1 * hermiteNormConst (m.1 + a.1)) *
        (physHermite m.1 * physHermite (m.1 + a.1))
  have hP_ne (a : Fin (nmax + 1)) : P a ≠ 0 :=
    hermite_comb_poly_ne_zero (Nat.le_of_lt_succ a.isLt) (q a) (hq_ne a)
  have hsign (a : Fin (nmax + 1)) := poly_eventually_const_sign (hP_ne a) xprev
  choose R hR_ge hR_sign using hsign
  let Rmax : ℝ := Finset.univ.sup' ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ R
  have hRmax_ge (a : Fin (nmax + 1)) : R a ≤ Rmax :=
    Finset.le_sup' R (Finset.mem_univ a)
  have hRmax_xprev : xprev ≤ Rmax :=
    le_trans (hR_ge ⟨0, Nat.succ_pos _⟩) (hRmax_ge ⟨0, Nat.succ_pos _⟩)
  let F : Fin (nmax + 1) → ℝ → ℝ := fun a t =>
    ∑ m : Fin (nmax - a.1 + 1),
      homodyneIntegral (if useIio then Set.Iio t else Set.Ico xprev t) m.1 (m.1 + a.1) * q a m
  have hF_eq (a : Fin (nmax + 1)) (t : ℝ) :
      F a t = ∫ x in (if useIio then Set.Iio t else Set.Ico xprev t),
        (P a).eval x * Real.exp (-(x ^ 2)) := by
    dsimp only [F, homodyneIntegral]
    have hmul (m : Fin (nmax - a.1 + 1)) :
        (∫ x in (if useIio then Set.Iio t else Set.Ico xprev t),
          fockWavefn m.1 x * fockWavefn (m.1 + a.1) x) * q a m =
        ∫ x in (if useIio then Set.Iio t else Set.Ico xprev t),
          (q a m * hermiteNormConst m.1 * hermiteNormConst (m.1 + a.1)) *
            ((physHermite m.1).eval x * (physHermite (m.1 + a.1)).eval x * Real.exp (-(x ^ 2))) := by
      rw [mul_comm, ← integral_const_mul]
      congr 1; funext x; rw [fockWavefn_mul_eq]; ring
    simp_rw [hmul]
    rw [← integral_finsetSum _ fun m _ => by
      have hi := (integrable_poly_mul_gaussian (physHermite m.1 * physHermite (m.1 + a.1))).const_mul
        (q a m * hermiteNormConst m.1 * hermiteNormConst (m.1 + a.1))
      refine hi.integrableOn.congr_fun (fun x _ => ?_) (by split_ifs <;> simp)
      simp [eval_mul]]
    congr 1; funext x
    simp only [P, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hmono (a : Fin (nmax + 1)) :
      StrictMonoOn (F a) (Set.Ici Rmax) ∨ StrictAntiOn (F a) (Set.Ici Rmax) := by
    have hcont : Continuous (fun x => (P a).eval x * Real.exp (-(x ^ 2))) :=
      (P a).continuous.mul (Real.continuous_exp.comp (continuous_pow 2).neg)
    have hint : Integrable (fun x => (P a).eval x * Real.exp (-(x ^ 2))) :=
      integrable_poly_mul_gaussian (P a)
    rcases hR_sign a with hpos | hneg
    · left
      have hpos' : ∀ x, Rmax ≤ x → 0 < (P a).eval x * Real.exp (-(x ^ 2)) := fun x hx =>
        mul_pos (hpos x (le_trans (hRmax_ge a) hx)) (Real.exp_pos _)
      have hsm : StrictMonoOn (fun t => ∫ x in (if useIio then Set.Iio t else Set.Ico xprev t),
          (P a).eval x * Real.exp (-(x ^ 2))) (Set.Ici Rmax) := by
        cases useIio
        · simpa using strictMonoOn_setIntegral_Ico hcont hint hRmax_xprev hpos'
        · simpa using strictMonoOn_setIntegral_Iio hcont hint hpos'
      intro s hs t ht hst
      rw [hF_eq a s, hF_eq a t]
      exact hsm hs ht hst
    · right
      have hpos' : ∀ x, Rmax ≤ x → 0 < (-P a).eval x * Real.exp (-(x ^ 2)) := fun x hx => by
        rw [eval_neg]
        exact mul_pos (neg_pos.mpr (hneg x (le_trans (hRmax_ge a) hx))) (Real.exp_pos _)
      have hcont' : Continuous (fun x => (-P a).eval x * Real.exp (-(x ^ 2))) :=
        (-P a).continuous.mul (Real.continuous_exp.comp (continuous_pow 2).neg)
      have hint' : Integrable (fun x => (-P a).eval x * Real.exp (-(x ^ 2))) :=
        integrable_poly_mul_gaussian (-P a)
      have hsm : StrictMonoOn (fun t => ∫ x in (if useIio then Set.Iio t else Set.Ico xprev t),
          (-P a).eval x * Real.exp (-(x ^ 2))) (Set.Ici Rmax) := by
        cases useIio
        · simpa using strictMonoOn_setIntegral_Ico hcont' hint' hRmax_xprev hpos'
        · simpa using strictMonoOn_setIntegral_Iio hcont' hint' hpos'
      intro s hs t ht hst
      rw [hF_eq a s, hF_eq a t]
      have hlt := hsm hs ht hst
      dsimp only at hlt
      have hneg_int (u : ℝ) :
          (∫ x in (if useIio then Set.Iio u else Set.Ico xprev u), (-P a).eval x * Real.exp (-(x ^ 2))) =
          -(∫ x in (if useIio then Set.Iio u else Set.Ico xprev u), (P a).eval x * Real.exp (-(x ^ 2))) := by
        rw [← integral_neg]; congr 1; funext x; simp [eval_neg]
      rw [hneg_int s, hneg_int t] at hlt
      linarith
  rcases exists_simultaneous_nonzero_of_tail_mono F Rmax hmono with ⟨t, ht_gt, ht_ne⟩
  refine ⟨t, lt_of_le_of_lt hRmax_xprev ht_gt, fun a hne hmem => ?_⟩
  exact ht_ne a (hq_orth a hne _ hmem)

/-- Helper: adding a vector `v ∉ W` strictly increases `Module.finrank ℝ`. -/
private theorem finrank_sup_span_gt {d : ℕ} (W : Submodule ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) (hv : v ∉ W) :
    Module.finrank ℝ W + 1 ≤ Module.finrank ℝ (W ⊔ Submodule.span ℝ {v} : Submodule ℝ (Fin d → ℝ)) := by
  have hlt : W < W ⊔ Submodule.span ℝ {v} := by
    rw [lt_iff_le_and_ne]
    refine ⟨le_sup_left, fun heq => hv ?_⟩
    have : v ∈ W ⊔ Submodule.span ℝ {v} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    rwa [← heq] at this
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- **Lemma 2 (full real-line version, p. 5 Eq. (37))**: for every `nmax` and `M ≥ nmax + 1`, there
exists a full real-line partition `P : RealLinePartition M` (with strictly increasing cuts) such
that ALL `nmax + 1` Hermite blocks `H_a` (`a = 0, ..., nmax`) simultaneously have full column rank. -/
theorem lemma2_realLinePartition_fullRank {nmax M : ℕ} (hM : nmax + 1 ≤ M) :
    ∃ P : RealLinePartition M, HermiteBlocksFullRank nmax M P.bin := by
  -- Inductively build r cuts (0 ≤ r ≤ nmax) such that:
  -- for a = 0, span({ones} ∪ {bin_0, ..., bin_{r-1}}) has finrank ≥ r + 1;
  -- for a ≥ 1, span({bin_0, ..., bin_{r-1}}) has finrank ≥ min r (nmax - a + 1).
  let ones : Fin (nmax + 1) → ℝ := fun _ => 1
  have hind : ∀ r : ℕ, r ≤ nmax →
      ∃ (c : Fin r → ℝ), StrictMono c ∧
        (∀ a : Fin (nmax + 1),
          let bins : Fin r → Set ℝ := fun j =>
            if h0 : j.1 = 0 then Set.Iio (c j) else Set.Ico (c ⟨j.1 - 1, by omega⟩) (c j)
          let W0 : Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ) :=
            if ha0 : a.1 = 0 then
              Submodule.span ℝ {fun _ => (1 : ℝ)}
            else ⊥
          let Wr : Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ) :=
            W0 ⊔ Submodule.span ℝ
              (Set.range fun j : Fin r => fun m : Fin (nmax - a.1 + 1) =>
                homodyneIntegral (bins j) m.1 (m.1 + a.1))
          min (if a.1 = 0 then r + 1 else r) (nmax - a.1 + 1) ≤ Module.finrank ℝ Wr) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => i.elim0, fun a => ?_⟩
      by_cases ha0 : a.1 = 0
      · have ha_eq : a = ⟨0, Nat.succ_pos _⟩ := Fin.ext ha0
        subst ha_eq
        dsimp only
        simp only [↓reduceIte, zero_add]
        have h1 : (1 : ℕ) ≤ Module.finrank ℝ (Submodule.span ℝ {fun _ : Fin (nmax - 0 + 1) => (1 : ℝ)}) := by
          have hne : (fun _ : Fin (nmax - 0 + 1) => (1 : ℝ)) ≠ 0 := by
            intro h; have := congrFun h ⟨0, Nat.succ_pos _⟩; norm_num at this
          rw [finrank_span_singleton hne]
        have hle : Module.finrank ℝ (Submodule.span ℝ {fun _ : Fin (nmax - 0 + 1) => (1 : ℝ)}) ≤
            Module.finrank ℝ
              ((Submodule.span ℝ {fun _ : Fin (nmax - 0 + 1) => (1 : ℝ)} ⊔
                Submodule.span ℝ (Set.range fun j : Fin 0 => fun m : Fin (nmax - 0 + 1) =>
                  homodyneIntegral (if h0 : j.1 = 0 then Set.Iio (Fin.elim0 j) else Set.Ico (Fin.elim0 ⟨j.1 - 1, by omega⟩) (Fin.elim0 j)) m.1 (m.1 + 0))) :
                Submodule ℝ (Fin (nmax - 0 + 1) → ℝ)) :=
          Submodule.finrank_mono le_sup_left
        exact le_trans (min_le_left _ _) (le_trans h1 hle)
      · simp [ha0]
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨c, hc_mono, hrank⟩
      let bins_r : Fin r → Set ℝ := fun j =>
        if h0 : j.1 = 0 then Set.Iio (c j) else Set.Ico (c ⟨j.1 - 1, by omega⟩) (c j)
      let W : ∀ a : Fin (nmax + 1), Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ) := fun a =>
        (if a.1 = 0 then Submodule.span ℝ {fun _ => (1 : ℝ)} else ⊥) ⊔
        Submodule.span ℝ (Set.range fun j : Fin r => fun m : Fin (nmax - a.1 + 1) =>
          homodyneIntegral (bins_r j) m.1 (m.1 + a.1))
      let useIio : Bool := decide (r = 0)
      let xprev : ℝ := if hr0 : r = 0 then 0 else c ⟨r - 1, by omega⟩
      rcases exists_simultaneous_rank_lift nmax useIio xprev W with ⟨t, ht_gt, hnotmem⟩
      let c' : Fin (r + 1) → ℝ := fun j =>
        if hj : j.1 < r then c ⟨j.1, hj⟩ else t
      have hc'_mono : StrictMono c' := by
        intro i j hij
        by_cases hjr : j.1 < r
        · have hir : i.1 < r := lt_trans hij hjr
          simp only [c', hir, hjr, ↓reduceDIte]
          exact hc_mono (show (⟨i.1, hir⟩ : Fin r) < ⟨j.1, hjr⟩ from hij)
        · have hir : i.1 < r := by have := j.isLt; omega
          simp only [c', hir, hjr, ↓reduceDIte]
          have hr0 : r ≠ 0 := by omega
          have hxprev : xprev = c ⟨r - 1, by omega⟩ := by simp [xprev, hr0]
          have hle : c ⟨i.1, hir⟩ ≤ c ⟨r - 1, by omega⟩ :=
            hc_mono.monotone (show (⟨i.1, hir⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ by
              change i.1 ≤ r - 1; omega)
          linarith
      refine ⟨c', hc'_mono, fun a => ?_⟩
      -- Show W a ≤ W' a and new vector ∈ W' a
      let bins' : Fin (r + 1) → Set ℝ := fun j =>
        if h0 : j.1 = 0 then Set.Iio (c' j) else Set.Ico (c' ⟨j.1 - 1, by omega⟩) (c' j)
      let W' : Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ) :=
        (if a.1 = 0 then Submodule.span ℝ {fun _ => (1 : ℝ)} else ⊥) ⊔
        Submodule.span ℝ (Set.range fun j : Fin (r + 1) => fun m : Fin (nmax - a.1 + 1) =>
          homodyneIntegral (bins' j) m.1 (m.1 + a.1))
      have hbin_old (j : Fin r) : bins' ⟨j.1, by omega⟩ = bins_r j := by
        dsimp only [bins', bins_r, c']
        by_cases hj0 : j.1 = 0
        · have hrpos : 0 < r := by have := j.isLt; omega
          have hj_eq : (⟨0, hrpos⟩ : Fin r) = j := Fin.ext hj0.symm
          simp [hj0, hrpos, hj_eq]
        · have hjm : j.1 - 1 < r := by have := j.isLt; omega
          simp [hj0, j.isLt, hjm]
      have hbin_new : bins' ⟨r, by omega⟩ = (if useIio then Set.Iio t else Set.Ico xprev t) := by
        dsimp only [bins', c', useIio, xprev]
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hrm : r - 1 < r := by omega
          simp [hr0, hrm]
      have hW_le : W a ≤ W' := by
        refine sup_le le_sup_left ?_
        refine le_trans (Submodule.span_mono ?_) le_sup_right
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j.1, by omega⟩, by simp only [hbin_old j]⟩
      let vnew : Fin (nmax - a.1 + 1) → ℝ := fun m =>
        homodyneIntegral (if useIio then Set.Iio t else Set.Ico xprev t) m.1 (m.1 + a.1)
      have hv_mem : vnew ∈ W' := by
        refine Submodule.mem_sup_right (Submodule.subset_span ?_)
        exact ⟨⟨r, by omega⟩, by simp only [vnew, hbin_new]⟩
      change min (if a.1 = 0 then r + 1 + 1 else r + 1) (nmax - a.1 + 1) ≤ Module.finrank ℝ W'
      by_cases htop : W a = ⊤
      · have hW'top : W' = ⊤ := eq_top_iff.mpr (htop ▸ hW_le)
        rw [hW'top, finrank_top, Module.finrank_fin_fun]
        exact min_le_right _ _
      · have hv_notmem : vnew ∉ W a := hnotmem a htop
        have hsup_le : W a ⊔ Submodule.span ℝ {vnew} ≤ W' :=
          sup_le hW_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
        have hstep := le_trans (finrank_sup_span_gt (W a) vnew hv_notmem) (Submodule.finrank_mono hsup_le)
        have hprev : min (if a.1 = 0 then r + 1 else r) (nmax - a.1 + 1) ≤ Module.finrank ℝ (W a) :=
          hrank a
        have hlt_dim : Module.finrank ℝ (W a) < nmax - a.1 + 1 := by
          by_contra hge
          apply htop
          apply Submodule.eq_top_of_finrank_eq
          have hle_dim : Module.finrank ℝ (W a) ≤ nmax - a.1 + 1 := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W a)
          rw [Module.finrank_fin_fun]
          omega
        by_cases ha0 : a.1 = 0 <;> simp only [ha0, ↓reduceIte] at hprev ⊢ <;> omega
  rcases hind nmax le_rfl with ⟨c0, hc0_mono, hrank⟩
  -- Extend the nmax strictly increasing cuts to M - 1 monotone cuts
  let cutM : Fin (M - 1) → ℝ := fun j =>
    if hj : j.1 < nmax then c0 ⟨j.1, hj⟩
    else (if hn : nmax = 0 then 0 else c0 ⟨nmax - 1, by omega⟩) + ((j.1 - nmax + 1 : ℕ) : ℝ)
  have hcutM_mono : Monotone cutM := by
    intro i j hij
    by_cases hjn : j.1 < nmax
    · have hin : i.1 < nmax := lt_of_le_of_lt hij hjn
      simp only [cutM, hin, hjn, ↓reduceDIte]
      exact hc0_mono.monotone (show (⟨i.1, hin⟩ : Fin nmax) ≤ ⟨j.1, hjn⟩ from hij)
    · by_cases hin : i.1 < nmax
      · simp only [cutM, hin, hjn, ↓reduceDIte]
        have hn0 : nmax ≠ 0 := by omega
        simp only [hn0, ↓reduceDIte]
        have hle : c0 ⟨i.1, hin⟩ ≤ c0 ⟨nmax - 1, by omega⟩ :=
          hc0_mono.monotone (show (⟨i.1, hin⟩ : Fin nmax) ≤ ⟨nmax - 1, by omega⟩ by
            change i.1 ≤ nmax - 1; omega)
        linarith [Nat.cast_nonneg (α := ℝ) (j.1 - nmax + 1)]
      · simp only [cutM, hin, hjn, ↓reduceDIte]
        have hle : i.1 - nmax + 1 ≤ j.1 - nmax + 1 := by omega
        have hleR : ((i.1 - nmax + 1 : ℕ) : ℝ) ≤ ((j.1 - nmax + 1 : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
  let P : RealLinePartition M := ⟨by omega, cutM, hcutM_mono⟩
  refine ⟨P, fun a ha q hq => ?_⟩
  let bins0 : Fin nmax → Set ℝ := fun j =>
    if h0 : j.1 = 0 then Set.Iio (c0 j) else Set.Ico (c0 ⟨j.1 - 1, by omega⟩) (c0 j)
  have hbin_match (j : Fin nmax) : P.bin ⟨j.1, by have := j.isLt; omega⟩ = bins0 j := by
    have hj_lt := j.isLt
    dsimp only [P, RealLinePartition.bin, bins0, cutM]
    have hM1 : 1 < M := by omega
    have hnotlast : j.1 + 1 ≠ M := by omega
    by_cases hj0 : j.1 = 0
    · have hnpos : 0 < nmax := by omega
      have hj_eq : (⟨0, hnpos⟩ : Fin nmax) = j := Fin.ext hj0.symm
      simp [hj0, hM1, hnpos, hj_eq]
    · have hjm : j.1 - 1 < nmax := by omega
      simp [hj0, hnotlast, hj_lt, hjm]
  -- Every vector in W_nmax is orthogonal to q
  let W0 : Submodule ℝ (Fin (nmax - a + 1) → ℝ) :=
    if a = 0 then Submodule.span ℝ {fun _ => (1 : ℝ)} else ⊥
  let Wfull : Submodule ℝ (Fin (nmax - a + 1) → ℝ) :=
    W0 ⊔ Submodule.span ℝ
      (Set.range fun j : Fin nmax => fun m : Fin (nmax - a + 1) =>
        homodyneIntegral (bins0 j) m.1 (m.1 + a))
  have hWfull_top : Wfull = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hr : min (if a = 0 then nmax + 1 else nmax) (nmax - a + 1) ≤ Module.finrank ℝ Wfull :=
      hrank ⟨a, Nat.lt_succ_of_le ha⟩
    have hle_dim : Module.finrank ℝ Wfull ≤ nmax - a + 1 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le Wfull
    rw [Module.finrank_fin_fun]
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte] at hr; omega
    · simp only [ha0, ↓reduceIte] at hr; omega
  have horth_all : ∀ w ∈ Wfull, (∑ m : Fin (nmax - a + 1), w m * q m) = 0 := by
    intro w hw
    let φ : (Fin (nmax - a + 1) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.mk₂ ℝ (fun (v u : Fin (nmax - a + 1) → ℝ) => ∑ m, v m * u m)
        (fun v₁ v₂ u => by simp [add_mul, Finset.sum_add_distrib])
        (fun r v u => by simp [mul_assoc, Finset.mul_sum])
        (fun v u₁ u₂ => by simp [mul_add, Finset.sum_add_distrib])
        (fun r v u => by simp [mul_left_comm, Finset.mul_sum])).flip q
    have hle_ker : Wfull ≤ LinearMap.ker φ := by
      refine sup_le ?_ ?_
      · by_cases ha0 : a = 0
        · subst ha0
          refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
          change (∑ m : Fin (nmax - 0 + 1), (1 : ℝ) * q m) = 0
          have hsum_all : (∑ i : Fin M, ∑ m : Fin (nmax - 0 + 1),
              homodyneIntegral (P.bin i) m.1 (m.1 + 0) * q m) = 0 := by
            simp_rw [hq, Finset.sum_const_zero]
          rw [Finset.sum_comm] at hsum_all
          have hrew : (∑ m : Fin (nmax - 0 + 1), ∑ i : Fin M,
              homodyneIntegral (P.bin i) m.1 (m.1 + 0) * q m) =
              ∑ m : Fin (nmax - 0 + 1), (1 : ℝ) * q m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_mul, add_zero, sum_homodyneIntegral_realLinePartition P m.1 m.1]
            simp
          rw [← hrew]; exact hsum_all
        · simp [W0, ha0]
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change (∑ m : Fin (nmax - a + 1), homodyneIntegral (bins0 j) m.1 (m.1 + a) * q m) = 0
        rw [← hbin_match j]
        exact hq ⟨j.1, by have := j.isLt; omega⟩
    exact hle_ker hw
  funext m0
  have hbasis := horth_all (Pi.single m0 1) (by rw [hWfull_top]; trivial)
  rw [Finset.sum_eq_single m0] at hbasis
  · simpa [Pi.single_eq_same] using hbasis
  · intro m _ hm; simp [Pi.single_eq_of_ne hm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Theorem IV.1 (exact normalized full real-line version, pp. 4–5 Eq. (18))**:
for every photon cutoff `nmax`, `N ≥ 2 nmax + 1`, and `M ≥ nmax + 1`, there exists a full
real-line partition `P : RealLinePartition M` whose genuine normalized `homodynePOVM` is
informationally complete (`IsIC`) and therefore has an invertible weighted frame map `C_E`. -/
theorem theoremIV1_fullLine_IC {nmax N M : ℕ} (hN : 2 * nmax + 1 ≤ N) (hM : nmax + 1 ≤ M) :
    ∃ P : RealLinePartition M, IsIC (homodynePOVM nmax N M (by omega) P) := by
  rcases lemma2_realLinePartition_fullRank hM with ⟨P, hH⟩
  refine ⟨P, fun x hx => ?_⟩
  apply Subtype.ext
  refine homodyne_effects_complete_of_blocks hN P.bin hH x.mat (fun i k => ?_)
  have hre : ((homodyneEffect nmax N (P.bin i) k * x.mat).trace).re = 0 := by
    have h0 := hx (i, k)
    rw [HermitianMat.inner_eq_re_trace] at h0
    exact h0
  have hherm : ((homodyneEffect nmax N (P.bin i) k * x.mat).trace).im = 0 := by
    have h1 := homodyneEffect_isHermitian nmax N (P.bin i) k
    have h2 := x.H
    have hconj : star (homodyneEffect nmax N (P.bin i) k * x.mat).trace =
        (homodyneEffect nmax N (P.bin i) k * x.mat).trace := by
      calc star (homodyneEffect nmax N (P.bin i) k * x.mat).trace
          = ((homodyneEffect nmax N (P.bin i) k * x.mat)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
        _ = (x.matᴴ * (homodyneEffect nmax N (P.bin i) k)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = (x.mat * homodyneEffect nmax N (P.bin i) k).trace := by rw [h1.eq, h2.eq]
        _ = (homodyneEffect nmax N (P.bin i) k * x.mat).trace := Matrix.trace_mul_comm _ _
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact Complex.ext hre hherm

/-- **Theorem IV.1 (bounded finite bins version, pp. 4–5 Eqs. (18), (37))**:
for every `nmax`, `N ≥ 2 nmax + 1`, and `M ≥ nmax + 1`, there exist strictly increasing finite
endpoints `x : Fin (M + 1) → ℝ` such that the bounded-bin operators `homodyneEffect nmax N [x_i, x_{i+1}) k`
separate all `(nmax + 1) × (nmax + 1)` operators. -/
theorem theoremIV1_bounded_IC {nmax N M : ℕ} (hN : 2 * nmax + 1 ≤ N) (hM : nmax + 1 ≤ M) :
    ∃ x : Fin (M + 1) → ℝ, StrictMono x ∧
      ∀ X : Operator (nmax + 1),
        (∀ (i : Fin M) (k : Fin N),
          (homodyneEffect nmax N (Set.Ico (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) k * X).trace = 0) →
        X = 0 := by
  have hind : ∀ r : ℕ, r ≤ nmax + 1 →
      ∃ (x : Fin (r + 1) → ℝ), StrictMono x ∧
        ∀ a : Fin (nmax + 1),
          let Wr : Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ) :=
            Submodule.span ℝ (Set.range fun j : Fin r => fun m : Fin (nmax - a.1 + 1) =>
              homodyneIntegral (Set.Ico (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) m.1 (m.1 + a.1))
          min r (nmax - a.1 + 1) ≤ Module.finrank ℝ Wr := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun i j hij => absurd hij (by omega), fun a => by simp⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨x, hx_mono, hrank⟩
      let W : ∀ a : Fin (nmax + 1), Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ) := fun a =>
        Submodule.span ℝ (Set.range fun j : Fin r => fun m : Fin (nmax - a.1 + 1) =>
          homodyneIntegral (Set.Ico (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) m.1 (m.1 + a.1))
      rcases exists_simultaneous_rank_lift nmax false (x ⟨r, by omega⟩) W with ⟨t, ht_gt, hnotmem⟩
      let x' : Fin (r + 2) → ℝ := fun j =>
        if hj : j.1 ≤ r then x ⟨j.1, by omega⟩ else t
      have hx'_mono : StrictMono x' := by
        intro i j hij
        by_cases hjr : j.1 ≤ r
        · have hir : i.1 ≤ r := le_trans (le_of_lt hij) hjr
          simp only [x', hir, hjr, ↓reduceDIte]
          exact hx_mono (show (⟨i.1, by omega⟩ : Fin (r + 1)) < ⟨j.1, by omega⟩ from hij)
        · have hir : i.1 ≤ r := by have := j.isLt; omega
          simp only [x', hir, hjr, ↓reduceDIte]
          have hle : x ⟨i.1, by omega⟩ ≤ x ⟨r, by omega⟩ :=
            hx_mono.monotone (show (⟨i.1, by omega⟩ : Fin (r + 1)) ≤ ⟨r, by omega⟩ from hir)
          linarith
      refine ⟨x', hx'_mono, fun a => ?_⟩
      let W' : Submodule ℝ (Fin (nmax - a.1 + 1) → ℝ) :=
        Submodule.span ℝ (Set.range fun j : Fin (r + 1) => fun m : Fin (nmax - a.1 + 1) =>
          homodyneIntegral (Set.Ico (x' ⟨j.1, by omega⟩) (x' ⟨j.1 + 1, by omega⟩)) m.1 (m.1 + a.1))
      have hW_le : W a ≤ W' := by
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        refine ⟨⟨j.1, by omega⟩, ?_⟩
        funext m
        have hj1 : j.1 ≤ r := by omega
        have hj2 : j.1 + 1 ≤ r := by omega
        simp [x', hj1, hj2]
      let vnew : Fin (nmax - a.1 + 1) → ℝ := fun m =>
        homodyneIntegral (Set.Ico (x ⟨r, by omega⟩) t) m.1 (m.1 + a.1)
      have hv_mem : vnew ∈ W' := by
        refine Submodule.subset_span ⟨⟨r, by omega⟩, ?_⟩
        funext m
        have hr2 : ¬(r + 1 ≤ r) := by omega
        simp [vnew, x', hr2]
      change min (r + 1) (nmax - a.1 + 1) ≤ Module.finrank ℝ W'
      by_cases htop : W a = ⊤
      · have hW'top : W' = ⊤ := eq_top_iff.mpr (htop ▸ hW_le)
        rw [hW'top, finrank_top, Module.finrank_fin_fun]
        exact min_le_right _ _
      · have hv_notmem : vnew ∉ W a := by simpa [vnew] using hnotmem a htop
        have hsup_le : W a ⊔ Submodule.span ℝ {vnew} ≤ W' :=
          sup_le hW_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
        have hstep := le_trans (finrank_sup_span_gt (W a) vnew hv_notmem) (Submodule.finrank_mono hsup_le)
        have hprev : min r (nmax - a.1 + 1) ≤ Module.finrank ℝ (W a) := hrank a
        have hlt_dim : Module.finrank ℝ (W a) < nmax - a.1 + 1 := by
          by_contra hge
          apply htop
          apply Submodule.eq_top_of_finrank_eq
          have hle_dim : Module.finrank ℝ (W a) ≤ nmax - a.1 + 1 := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W a)
          rw [Module.finrank_fin_fun]
          omega
        omega
  rcases hind (nmax + 1) le_rfl with ⟨x0, hx0_mono, hrank⟩
  let xM : Fin (M + 1) → ℝ := fun j =>
    if hj : j.1 ≤ nmax + 1 then x0 ⟨j.1, by omega⟩
    else x0 ⟨nmax + 1, by omega⟩ + ((j.1 - (nmax + 1) : ℕ) : ℝ)
  have hxM_mono : StrictMono xM := by
    intro i j hij
    by_cases hjn : j.1 ≤ nmax + 1
    · have hin : i.1 ≤ nmax + 1 := le_trans (le_of_lt hij) hjn
      simp only [xM, hin, hjn, ↓reduceDIte]
      exact hx0_mono (show (⟨i.1, by omega⟩ : Fin (nmax + 2)) < ⟨j.1, by omega⟩ from hij)
    · by_cases hin : i.1 ≤ nmax + 1
      · simp only [xM, hin, hjn, ↓reduceDIte]
        have hle : x0 ⟨i.1, by omega⟩ ≤ x0 ⟨nmax + 1, by omega⟩ :=
          hx0_mono.monotone (show (⟨i.1, by omega⟩ : Fin (nmax + 2)) ≤ ⟨nmax + 1, by omega⟩ from hin)
        have hpos : (0 : ℝ) < ((j.1 - (nmax + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j.1 - (nmax + 1))
        linarith
      · simp only [xM, hin, hjn, ↓reduceDIte]
        have hlt : i.1 - (nmax + 1) < j.1 - (nmax + 1) := by omega
        have hltR : ((i.1 - (nmax + 1) : ℕ) : ℝ) < ((j.1 - (nmax + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
  refine ⟨xM, hxM_mono, fun X hX => homodyne_effects_complete_of_blocks hN
    (fun i : Fin M => Set.Ico (xM ⟨i.1, by omega⟩) (xM ⟨i.1 + 1, by omega⟩)) ?_ X hX⟩
  intro a ha q hq
  let Wfull : Submodule ℝ (Fin (nmax - a + 1) → ℝ) :=
    Submodule.span ℝ (Set.range fun j : Fin (nmax + 1) => fun m : Fin (nmax - a + 1) =>
      homodyneIntegral (Set.Ico (x0 ⟨j.1, by omega⟩) (x0 ⟨j.1 + 1, by omega⟩)) m.1 (m.1 + a))
  have hWfull_top : Wfull = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hr : min (nmax + 1) (nmax - a + 1) ≤ Module.finrank ℝ Wfull :=
      hrank ⟨a, Nat.lt_succ_of_le ha⟩
    have hle_dim : Module.finrank ℝ Wfull ≤ nmax - a + 1 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le Wfull
    rw [Module.finrank_fin_fun]
    omega
  have horth_all : ∀ w ∈ Wfull, (∑ m : Fin (nmax - a + 1), w m * q m) = 0 := by
    intro w hw
    let φ : (Fin (nmax - a + 1) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.mk₂ ℝ (fun (v u : Fin (nmax - a + 1) → ℝ) => ∑ m, v m * u m)
        (fun v₁ v₂ u => by simp [add_mul, Finset.sum_add_distrib])
        (fun r v u => by simp [mul_assoc, Finset.mul_sum])
        (fun v u₁ u₂ => by simp [mul_add, Finset.sum_add_distrib])
        (fun r v u => by simp [mul_left_comm, Finset.mul_sum])).flip q
    have hle_ker : Wfull ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change (∑ m : Fin (nmax - a + 1),
        homodyneIntegral (Set.Ico (x0 ⟨j.1, by omega⟩) (x0 ⟨j.1 + 1, by omega⟩)) m.1 (m.1 + a) * q m) = 0
      have hj1 : j.1 ≤ nmax + 1 := by have := j.isLt; omega
      have hj2 : j.1 + 1 ≤ nmax + 1 := by have := j.isLt; omega
      have heq := hq ⟨j.1, by have := j.isLt; omega⟩
      simpa [xM, hj1, hj2] using heq
    exact hle_ker hw
  funext m0
  have hbasis := horth_all (Pi.single m0 1) (by rw [hWfull_top]; trivial)
  rw [Finset.sum_eq_single m0] at hbasis
  · simpa [Pi.single_eq_same] using hbasis
  · intro m _ hm; simp [Pi.single_eq_of_ne hm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ## Section 4: Theorem IV.2 — Necessary Phase Conditions (pp. 6–7, Eqs. (41)–(48)) -/

/-- Pure state density operator `|ψ_±⟩⟨ψ_±|` for `|ψ_±⟩ = (|0⟩ ± i |r⟩) / √2` (`1 ≤ r ≤ nmax`),
used in Theorem IV.2 (Eqs. (41) and (46)). -/
def phaseTestDensity (nmax : ℕ) (r : Fin (nmax + 1)) (sgn : ℝ) : Operator (nmax + 1) :=
  let v : Fin (nmax + 1) → ℂ := fun m =>
    if m.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if m = r then ((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
    else 0
  Matrix.of fun m n => v m * star (v n)

theorem phaseTestDensity_isDensity {nmax : ℕ} {r : Fin (nmax + 1)} (hr : 0 < r.1)
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    IsDensityOperator (phaseTestDensity nmax r sgn) := by
  let v : Fin (nmax + 1) → ℂ := fun m =>
    if m.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if m = r then ((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
    else 0
  have h0ne : (⟨0, Nat.succ_pos _⟩ : Fin (nmax + 1)) ≠ r := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hpsd : (phaseTestDensity nmax r sgn).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
    · ext m n
      change star (v n * star (v m)) = v m * star (v n)
      rw [star_mul', star_star, mul_comm]
    · have hdot : (star w ⬝ᵥ (phaseTestDensity nmax r sgn).mulVec w) =
          (∑ m, star (w m) * v m) * star (∑ m, star (w m) * v m) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, phaseTestDensity, Matrix.of_apply,
          star_sum, star_mul', star_star]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hdot, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
  have htr : (phaseTestDensity nmax r sgn).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, phaseTestDensity, Matrix.of_apply]
    have hsum : (∑ m : Fin (nmax + 1), v m * star (v m)) =
        v ⟨0, Nat.succ_pos _⟩ * star (v ⟨0, Nat.succ_pos _⟩) + v r * star (v r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, Nat.succ_pos _⟩)]
      congr 1
      rw [Finset.sum_eq_single r]
      · intro m hm hmr
        have hm0 : m.1 ≠ 0 := by
          intro h0; exact (Finset.mem_erase.mp hm).1 (Fin.ext h0)
        have hvm : v m = 0 := by simp only [v, hm0, hmr, ↓reduceIte]
        rw [hvm, zero_mul]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ r⟩) hnot
    rw [hsum]
    have hr0 : r.1 ≠ 0 := by omega
    have h0val : v ⟨0, Nat.succ_pos _⟩ * star (v ⟨0, Nat.succ_pos _⟩) = (1 / 2 : ℂ) := by
      simp only [v, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [this]; norm_num
    have hrval : v r * star (v r) = (1 / 2 : ℂ) := by
      have hvr : v r = ((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
        simp only [v, hr0, ↓reduceIte]
      have hstarI : star (((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) =
          -Complex.I * ((sgn / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_comm]
      rw [hvr, hstarI]
      have hI : Complex.I * -Complex.I = 1 := by
        have := Complex.I_mul_I; linear_combination -this
      have hmul : (((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
            (-Complex.I * ((sgn / Real.sqrt 2 : ℝ) : ℂ)) =
          (((sgn ^ 2 / 2 : ℝ) : ℂ)) := by
        calc (((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
              (-Complex.I * ((sgn / Real.sqrt 2 : ℝ) : ℂ))
            = (((sgn / Real.sqrt 2 : ℝ) * (sgn / Real.sqrt 2) : ℝ) : ℂ) * (Complex.I * -Complex.I) := by
                push_cast; ring
          _ = (((sgn ^ 2 / 2 : ℝ) : ℂ)) := by
                rw [hI, mul_one]
                congr 1
                rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)]
      rw [hmul, hsgn]; norm_num
    rw [h0val, hrval]; norm_num
  exact ⟨hpsd, htr⟩

/-- Exact indistinguishability lemma underlying Theorem IV.2 (pp. 6–7, Eqs. (42)–(48)):
if `r θ_k` is an integer multiple of `π` for all `k` (so `e^{±i r θ_k} = (-1)^{m k} ∈ ℝ`), then
`|0⟩ + i|r⟩` and `|0⟩ - i|r⟩` produce IDENTICAL measurement probabilities for EVERY bin `S` and
EVERY phase `k`, while being distinct density operators (`r > 0`). -/
theorem phaseTestDensity_indistinguishable {nmax N : ℕ} {r : Fin (nmax + 1)} (hr : 0 < r.1)
    (hreal : ∀ k : Fin N,
      Complex.exp (Complex.I * (-(r.1 : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) =
        Complex.exp (Complex.I * ((r.1 : ℤ) : ℂ) * (homodyneAngle N k : ℂ))) :
    phaseTestDensity nmax r 1 ≠ phaseTestDensity nmax r (-1) ∧
    ∀ (S : Set ℝ) (k : Fin N),
      (homodyneEffect nmax N S k * phaseTestDensity nmax r 1).trace =
        (homodyneEffect nmax N S k * phaseTestDensity nmax r (-1)).trace := by
  have hr0 : r.1 ≠ 0 := by omega
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hneg : ((-1 / Real.sqrt 2 : ℝ) : ℂ) = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; ring
  have hstarI (x : ℝ) : star (((x : ℝ) : ℂ) * Complex.I) = -Complex.I * (x : ℂ) := by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_comm]
  have hstarR (x : ℝ) : star ((x : ℝ) : ℂ) = (x : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  let v (sgn : ℝ) (m : Fin (nmax + 1)) : ℂ :=
    if m.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if m = r then ((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
    else 0
  have hv_zero (sgn : ℝ) (m : Fin (nmax + 1)) (hm0 : m.1 = 0) :
      v sgn m = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [v, hm0, ↓reduceIte]
  have hv_r (sgn : ℝ) : v sgn r = ((sgn / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    simp only [v, hr0, ↓reduceIte]
  have hv_other (sgn : ℝ) (m : Fin (nmax + 1)) (hm0 : m.1 ≠ 0) (hmr : m ≠ r) :
      v sgn m = 0 := by
    simp only [v, hm0, hmr, ↓reduceIte]
  have hent_eval (sgn : ℝ) :
      phaseTestDensity nmax r sgn ⟨0, Nat.succ_pos _⟩ r =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((sgn / Real.sqrt 2 : ℝ) : ℂ)) := by
    change v sgn ⟨0, Nat.succ_pos _⟩ * star (v sgn r) = _
    rw [hv_zero sgn ⟨0, Nat.succ_pos _⟩ rfl, hv_r sgn, hstarI]
  have hne : phaseTestDensity nmax r 1 ≠ phaseTestDensity nmax r (-1) := by
    intro h
    have hent := congrArg (fun M : Operator (nmax + 1) => M ⟨0, Nat.succ_pos _⟩ r) h
    rw [hent_eval 1, hent_eval (-1)] at hent
    have hdiff : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((-1 / Real.sqrt 2 : ℝ) : ℂ)) = 0 :=
      sub_eq_zero.mpr hent
    have hsimp : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((-1 / Real.sqrt 2 : ℝ) : ℂ)) =
        -Complex.I := by
      rw [hneg]
      linear_combination -2 * Complex.I * hsq
    rw [hsimp] at hdiff
    exact Complex.I_ne_zero (neg_eq_zero.mp hdiff)
  refine ⟨hne, fun S k => ?_⟩
  -- Compute Tr(Π * (ρ₊ - ρ₋)) = 0
  have hsub : (homodyneEffect nmax N S k * phaseTestDensity nmax r 1).trace -
      (homodyneEffect nmax N S k * phaseTestDensity nmax r (-1)).trace =
      (homodyneEffect nmax N S k * (phaseTestDensity nmax r 1 - phaseTestDensity nmax r (-1))).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  apply sub_eq_zero.mp
  rw [hsub]
  let Δ := phaseTestDensity nmax r 1 - phaseTestDensity nmax r (-1)
  have hΔ_entry (a b : Fin (nmax + 1)) :
      Δ a b =
        if a.1 = 0 ∧ b = r then -Complex.I
        else if a = r ∧ b.1 = 0 then Complex.I
        else 0 := by
    change v 1 a * star (v 1 b) - v (-1) a * star (v (-1) b) = _
    by_cases ha0 : a.1 = 0
    · have har_ne : a ≠ r := fun h => hr0 (h ▸ ha0)
      rw [hv_zero 1 a ha0, hv_zero (-1) a ha0]
      by_cases hbr : b = r
      · subst hbr
        rw [hv_r 1, hv_r (-1), hstarI, hstarI]
        simp only [ha0, and_self, ↓reduceIte]
        rw [hneg]
        linear_combination -2 * Complex.I * hsq
      · by_cases hb0 : b.1 = 0
        · rw [hv_zero 1 b hb0, hv_zero (-1) b hb0, sub_self]
          simp only [hbr, and_false, ↓reduceIte, har_ne, false_and]
        · rw [hv_other 1 b hb0 hbr, hv_other (-1) b hb0 hbr, star_zero, mul_zero, sub_self]
          simp only [hbr, and_false, ↓reduceIte, har_ne, false_and]
    · by_cases har : a = r
      · subst har
        rw [hv_r 1, hv_r (-1)]
        by_cases hb0 : b.1 = 0
        · rw [hv_zero 1 b hb0, hv_zero (-1) b hb0, hstarR]
          simp only [hr0, false_and, ↓reduceIte, hb0, and_self]
          rw [hneg]
          linear_combination 2 * Complex.I * hsq
        · by_cases hbr : b = a
          · subst hbr
            rw [hv_r 1, hv_r (-1), hstarI, hstarI]
            simp only [hr0, false_and, ↓reduceIte, and_false]
            rw [hneg]; ring
          · rw [hv_other 1 b hb0 hbr, hv_other (-1) b hb0 hbr, star_zero, mul_zero, mul_zero, sub_self]
            simp only [hr0, false_and, ↓reduceIte, hb0, and_false]
      · rw [hv_other 1 a ha0 har, hv_other (-1) a ha0 har, zero_mul, zero_mul, sub_self]
        simp only [ha0, false_and, ↓reduceIte, har]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hinner (a : Fin (nmax + 1)) :
      (∑ b : Fin (nmax + 1), homodyneEffect nmax N S k a b * Δ b a) =
      if a = r then homodyneEffect nmax N S k r ⟨0, Nat.succ_pos _⟩ * (-Complex.I)
      else if a.1 = 0 then homodyneEffect nmax N S k ⟨0, Nat.succ_pos _⟩ r * Complex.I
      else 0 := by
    by_cases har : a = r
    · subst har
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
      · rw [hΔ_entry]; simp
      · intro b _ hb
        rw [hΔ_entry]
        have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        simp only [hb0, false_and, ↓reduceIte, hr0, and_false, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · by_cases ha0 : a.1 = 0
      · have ha_eq : a = ⟨0, Nat.succ_pos _⟩ := Fin.ext ha0
        subst ha_eq
        simp only [har, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · rw [hΔ_entry]; simp [hr0]
        · intro b _ hbr
          rw [hΔ_entry]
          have h0r : (⟨0, Nat.succ_pos _⟩ : Fin (nmax + 1)) ≠ r := har
          simp only [h0r, and_false, ↓reduceIte, hbr, false_and, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [har, ha0, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [hΔ_entry]
        simp only [har, and_false, ↓reduceIte, ha0, mul_zero]
  rw [Finset.sum_congr rfl fun a _ => hinner a]
  have h0ne : (⟨0, Nat.succ_pos _⟩ : Fin (nmax + 1)) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
  · simp only [h0ne, ↓reduceIte]
    have heq_eff :
        homodyneEffect nmax N S k r ⟨0, Nat.succ_pos _⟩ =
        homodyneEffect nmax N S k ⟨0, Nat.succ_pos _⟩ r := by
      simp only [homodyneEffect, Matrix.of_apply, Nat.cast_zero, sub_zero, zero_sub,
        Int.cast_neg, Int.cast_natCast]
      have hreal' :
          Complex.exp (Complex.I * (r.1 : ℂ) * (homodyneAngle N k : ℂ)) =
          Complex.exp (Complex.I * -(r.1 : ℂ) * (homodyneAngle N k : ℂ)) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using (hreal k).symm
      rw [homodyneIntegral_symm S r.1 0, hreal']
    rw [heq_eff]; ring
  · intro a ha ha0'
    have har' : a ≠ r := (Finset.mem_erase.mp ha).1
    have ha0v : a.1 ≠ 0 := fun h => ha0' (Fin.ext h)
    simp [har', ha0v]
  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨h0ne, Finset.mem_univ _⟩) hnot

/-- **Theorem IV.2 (pp. 6–7, Eqs. (41)–(48))**: necessary phase condition for informational
completeness on cutoff `nmax`. If the uniform-phase discrete homodyne measurement with `N` phases
distinguishes all density operators (for ANY choice of quadrature bins `S`), then either
`N ≥ 2 nmax + 1`, or `nmax < N ≤ 2 nmax` with `N` odd. -/
theorem theoremIV2_necessary_phase_condition {nmax N M : ℕ} (hNpos : 0 < N)
    (S : Fin M → Set ℝ)
    (hic : ∀ ρ₁ ρ₂ : Operator (nmax + 1), IsDensityOperator ρ₁ → IsDensityOperator ρ₂ →
      (∀ (i : Fin M) (k : Fin N), (homodyneEffect nmax N (S i) k * ρ₁).trace =
        (homodyneEffect nmax N (S i) k * ρ₂).trace) → ρ₁ = ρ₂) :
    2 * nmax + 1 ≤ N ∨ (nmax < N ∧ N ≤ 2 * nmax ∧ Odd N) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hN_le, hcase2⟩
  by_cases hle : N ≤ nmax
  · -- Case 1: 1 ≤ N ≤ nmax, use |φ_±⟩ = (|0⟩ ± i |N⟩)/√2 (Eqs. (41)–(44))
    let r : Fin (nmax + 1) := ⟨N, by omega⟩
    have hreal (k : Fin N) :
        Complex.exp (Complex.I * (-(r.1 : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) =
        Complex.exp (Complex.I * ((r.1 : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) := by
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have h1 : Complex.I * ((N : ℤ) : ℂ) * (homodyneAngle N k : ℂ) =
          (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
        unfold homodyneAngle
        have : (N : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) = (k.1 : ℝ) * (2 * Real.pi) := by
          field_simp [hNne]
        have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
        push_cast at hC ⊢
        linear_combination hC
      have h2 : Complex.I * (-(N : ℤ) : ℂ) * (homodyneAngle N k : ℂ) =
          ((- (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast at h1 ⊢
        linear_combination -h1
      change Complex.exp (Complex.I * (-(N : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) =
        Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (homodyneAngle N k : ℂ))
      rw [h1, h2, Complex.exp_int_mul_two_pi_mul_I (-(k.1 : ℤ)),
        Complex.exp_nat_mul_two_pi_mul_I k.1]
    rcases phaseTestDensity_indistinguishable (nmax := nmax) (N := N) (r := r) hNpos hreal with
      ⟨hne, hind⟩
    exact hne (hic _ _ (phaseTestDensity_isDensity hNpos (by norm_num))
      (phaseTestDensity_isDensity hNpos (by norm_num)) (fun i k => hind (S i) k))
  · -- Case 2: nmax < N ≤ 2 * nmax and N is even, use |ψ_±⟩ = (|0⟩ ± i |N/2⟩)/√2 (Eqs. (45)–(48))
    have hgt : nmax < N := Nat.lt_of_not_ge hle
    have hN2 : N ≤ 2 * nmax := by omega
    have hnotOdd : ¬Odd N := hcase2 hgt hN2
    rw [Nat.not_odd_iff_even] at hnotOdd
    rcases hnotOdd with ⟨q, hq⟩
    have hq_pos : 0 < q := by omega
    have hq_le : q ≤ nmax := by omega
    let r : Fin (nmax + 1) := ⟨q, by omega⟩
    -- Note corrected phase factor: e^{±i q θ_k} = e^{±i π k} = (-1)^k (real!)
    have hreal (k : Fin N) :
        Complex.exp (Complex.I * (-(r.1 : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) =
        Complex.exp (Complex.I * ((r.1 : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) := by
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have harg : (q : ℝ) * homodyneAngle N k = (k.1 : ℝ) * Real.pi := by
        unfold homodyneAngle
        have hNq : (N : ℝ) = 2 * (q : ℝ) := by rw [hq]; push_cast; ring
        rw [hNq]
        field_simp [hqne]
      have h1 : Complex.I * ((q : ℤ) : ℂ) * (homodyneAngle N k : ℂ) =
          (k.1 : ℂ) * (Real.pi * Complex.I) := by
        have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) harg
        push_cast at hC ⊢
        linear_combination hC
      have h2 : Complex.I * (-(q : ℤ) : ℂ) * (homodyneAngle N k : ℂ) =
          (k.1 : ℂ) * (-(Real.pi * Complex.I)) := by
        push_cast at h1 ⊢
        linear_combination -h1
      change Complex.exp (Complex.I * (-(q : ℤ) : ℂ) * (homodyneAngle N k : ℂ)) =
        Complex.exp (Complex.I * ((q : ℤ) : ℂ) * (homodyneAngle N k : ℂ))
      rw [h1, h2, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg_one]
    rcases phaseTestDensity_indistinguishable (nmax := nmax) (N := N) (r := r) hq_pos hreal with
      ⟨hne, hind⟩
    exact hne (hic _ _ (phaseTestDensity_isDensity hq_pos (by norm_num))
      (phaseTestDensity_isDensity hq_pos (by norm_num)) (fun i k => hind (S i) k))

/-- Corollary for `homodynePOVM`: `IsIC (homodynePOVM nmax N M hN P)` implies Theorem IV.2's
necessary phase condition. -/
theorem theoremIV2_homodynePOVM {nmax N M : ℕ} (hN : 0 < N) (P : RealLinePartition M)
    (hic : IsIC (homodynePOVM nmax N M hN P)) :
    2 * nmax + 1 ≤ N ∨ (nmax < N ∧ N ≤ 2 * nmax ∧ Odd N) := by
  refine theoremIV2_necessary_phase_condition hN P.bin fun ρ₁ ρ₂ hρ₁ hρ₂ heq => ?_
  have hdiff : densityHerm ρ₁ hρ₁ - densityHerm ρ₂ hρ₂ = 0 := by
    refine hic (densityHerm ρ₁ hρ₁ - densityHerm ρ₂ hρ₂) fun ⟨i, k⟩ => ?_
    rw [inner_sub_right, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    change (homodyneEffect nmax N (P.bin i) k * ρ₁).trace.re -
      (homodyneEffect nmax N (P.bin i) k * ρ₂).trace.re = 0
    rw [heq i k, sub_self]
  have hEq := sub_eq_zero.mp hdiff
  exact congrArg Subtype.val hEq

/-! ## Section 5: Erratum `e003` — Algorithm 1 Symmetric Bins Fail for All `M ≤ 2 nmax` -/

/-- Equal-spaced symmetric bin `I_i = [-L + (2L/M) i, -L + (2L/M)(i+1))` produced by Algorithm 1
(p. 6, lines 4–8). -/
def alg1Bin (L : ℝ) (M : ℕ) (i : Fin M) : Set ℝ :=
  let Δ := 2 * L / (M : ℝ)
  Set.Ico (-L + Δ * (i.1 : ℝ)) (-L + Δ * ((i.1 + 1 : ℕ) : ℝ))

/-- Even symmetry of diagonal Hermite–Gaussian integrals: `∫_{[-b, -a)} ψ_m(x)² dx = ∫_{[a, b)} ψ_m(x)² dx`. -/
theorem homodyneIntegral_neg_Ico_diag (a b : ℝ) (m : ℕ) :
    homodyneIntegral (Set.Ico (-b) (-a)) m m = homodyneIntegral (Set.Ico a b) m m := by
  unfold homodyneIntegral
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]
  have heven (x : ℝ) : fockWavefn m (-x) * fockWavefn m (-x) = fockWavefn m x * fockWavefn m x := by
    simp_rw [fockWavefn_mul_eq, physHermite_parity, neg_sq]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination (hermiteNormConst m * hermiteNormConst m *
      ((physHermite m).eval x * (physHermite m).eval x * Real.exp (-(x ^ 2)))) * hsq
  have hcomp :
      (∫ x in Set.Ioc (-b) (-a), fockWavefn m x * fockWavefn m x) =
      ∫ x in (fun y : ℝ => -y) ⁻¹' Set.Ioc (-b) (-a),
        fockWavefn m (-x) * fockWavefn m (-x) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun x => fockWavefn m x * fockWavefn m x)
      (Set.Ioc (-b) (-a))).symm
  rw [hcomp]
  have hpre : (fun y : ℝ => -y) ⁻¹' Set.Ioc (-b) (-a) = Set.Ico a b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, integral_Ico_eq_integral_Ioc]
  congr 1; funext x; exact heven x

/-- Reflected bins `i` and `M - 1 - i` in Algorithm 1 have IDENTICAL diagonal Hermite integrals
for EVERY Fock index `m` and EVERY range `L > 0`. -/
theorem alg1Bin_diagonal_symm (L : ℝ) {M : ℕ} (i : Fin M) (m : ℕ) :
    homodyneIntegral (alg1Bin L M i) m m =
      homodyneIntegral (alg1Bin L M ⟨M - 1 - i.1, by omega⟩) m m := by
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  let Δ := 2 * L / (M : ℝ)
  have ha : -(-L + Δ * (((M - 1 - i.1 : ℕ) + 1 : ℕ) : ℝ)) = -L + Δ * (i.1 : ℝ) := by
    have hnat : (M - 1 - i.1) + 1 = M - i.1 := by omega
    rw [hnat, Nat.cast_sub (le_of_lt i.isLt)]
    dsimp [Δ]; field_simp [hMne]; ring
  have hb : -(-L + Δ * ((M - 1 - i.1 : ℕ) : ℝ)) = -L + Δ * ((i.1 + 1 : ℕ) : ℝ) := by
    have hnat : M - 1 - i.1 = M - (i.1 + 1) := by omega
    rw [hnat, Nat.cast_sub (Nat.succ_le_of_lt i.isLt)]
    dsimp [Δ]; push_cast; field_simp [hMne]; ring
  have hset : alg1Bin L M i =
      Set.Ico (-(-L + Δ * (((M - 1 - i.1 : ℕ) + 1 : ℕ) : ℝ)))
              (-(-L + Δ * ((M - 1 - i.1 : ℕ) : ℝ))) := by
    unfold alg1Bin; rw [ha, hb]
  rw [hset]
  exact homodyneIntegral_neg_Ico_diag _ _ m

/-- **Erratum `e003` (`c002`, §IV p. 6 Algorithm 1)**:
for EVERY photon cutoff `nmax ≥ 1`, EVERY bin count `1 ≤ M ≤ 2 * nmax` (covering ALL
`nmax + 1 ≤ M ≤ 2 * nmax` permitted by Algorithm 1's input specification), EVERY phase count `N`,
and EVERY interval half-width `L > 0`, Algorithm 1's symmetric equal-spaced bins `[-L, L]` ALWAYS
produce a rank-deficient measurement matrix: there exists a nonzero diagonal Hermitian matrix `D`
orthogonal to EVERY POVM element `homodyneEffect nmax N (alg1Bin L M i) k`. Consequently,
Algorithm 1's `while ¬isComplete` loop NEVER terminates for `nmax + 1 ≤ M ≤ 2 * nmax`. -/
theorem erratum_e003_algorithm1_symmetric_rank_deficient {nmax M N : ℕ}
    (_hnmax : 1 ≤ nmax) (hM_pos : 1 ≤ M) (hM_le : M ≤ 2 * nmax) (L : ℝ) :
    ∃ D : Operator (nmax + 1), D.IsHermitian ∧ D ≠ 0 ∧
      ∀ (i : Fin M) (k : Fin N), (homodyneEffect nmax N (alg1Bin L M i) k * D).trace = 0 := by
  let K : ℕ := (M + 1) / 2
  have hK_le : K ≤ nmax := by dsimp [K]; omega
  have hK_lt : K < nmax + 1 := by omega
  -- Linear map from diagonal vectors ℝ^{nmax+1} to the first K = ⌈M/2⌉ bins
  let T : (Fin (nmax + 1) → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun d j =>
        ∑ m : Fin (nmax + 1), homodyneIntegral (alg1Bin L M ⟨j.1, by omega⟩) m.1 m.1 * d m
      map_add' := fun d₁ d₂ => by
        funext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c d => by
        funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring }
  have hfin : Module.finrank ℝ (Fin K → ℝ) < Module.finrank ℝ (Fin (nmax + 1) → ℝ) := by
    simpa [Module.finrank_fin_fun] using hK_lt
  have hnotinj : ¬Function.Injective T := fun hinj =>
    not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    exact hnotinj (LinearMap.ker_eq_bot.mp hbot)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨d, hd_ker, hd_ne⟩
  let D : Operator (nmax + 1) := Matrix.diagonal fun m => (d m : ℂ)
  have hD_herm : D.IsHermitian := by
    ext a b
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hD_ne : D ≠ 0 := by
    intro h0
    apply hd_ne; funext m
    have := congrArg (fun M : Operator (nmax + 1) => M m m) h0
    simpa [D] using this
  refine ⟨D, hD_herm, hD_ne, fun i k => ?_⟩
  have htr :
      (homodyneEffect nmax N (alg1Bin L M i) k * D).trace =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ((∑ m : Fin (nmax + 1), homodyneIntegral (alg1Bin L M i) m.1 m.1 * d m : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, homodyneEffect, Matrix.of_apply,
      sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [htr]
  have hzero_real : (∑ m : Fin (nmax + 1), homodyneIntegral (alg1Bin L M i) m.1 m.1 * d m) = 0 := by
    have hker_eq : ∀ j : Fin K, T d j = 0 := fun j => congrFun (LinearMap.mem_ker.mp hd_ker) j
    by_cases hi : i.1 < K
    · simpa [T] using hker_eq ⟨i.1, hi⟩
    · have href_lt : M - 1 - i.1 < K := by dsimp [K]; have := i.isLt; omega
      have hsymm :
          (∑ m : Fin (nmax + 1), homodyneIntegral (alg1Bin L M i) m.1 m.1 * d m) =
          ∑ m : Fin (nmax + 1),
            homodyneIntegral (alg1Bin L M ⟨M - 1 - i.1, by omega⟩) m.1 m.1 * d m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [alg1Bin_diagonal_symm L i m.1]
      rw [hsymm]
      simpa [T] using hker_eq ⟨M - 1 - i.1, href_lt⟩
  rw [hzero_real, Complex.ofReal_zero, mul_zero]

end QatlibClassicalShadows.Papers.HomodyneShad25.InformationalCompleteness
