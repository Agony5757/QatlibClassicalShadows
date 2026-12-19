/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.ConditionalGroups
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex diagonal optimization and the pairwise Γ bound

This module proves Remarks 2 and 3 and Eqs. (16)–(18) of [HadfieldLoc20]
on the strictly positive local simplex.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.DiagonalOptimization

open Set
open scoped BigOperators

/-- Strictly positive product probability distributions on the three local Pauli axes. -/
def PositiveSimplex (n : ℕ) : Set (Fin n → Fin 3 → ℝ) :=
  {b | (∀ i q, 0 < b i q) ∧ ∀ i, ∑ q, b i q = 1}

/-- The strictly positive product simplex is convex. -/
theorem convex_positiveSimplex (n : ℕ) : Convex ℝ (PositiveSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i q
    have hax := mul_nonneg ha (hx.1 i q).le
    have hby := mul_nonneg hb (hy.1 i q).le
    have hpos : 0 < a * x i q + b * y i q := by
      rcases ha.eq_or_lt with ha0 | ha0
      · subst a
        simp only [zero_mul, zero_add] at hab ⊢
        subst b
        simpa using hy.1 i q
      · have := mul_pos ha0 (hx.1 i q)
        linarith
    exact hpos
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2 i, hy.2 i]
    simpa using hab

/-- A reciprocal coordinate monomial, the posynomial factor in Eq. (16). -/
noncomputable def reciprocalMonomial {n : ℕ} (s : Finset (Fin n × Fin 3))
    (b : Fin n → Fin 3 → ℝ) : ℝ := ∏ q ∈ s, (b q.1 q.2)⁻¹

private theorem reciprocalMonomial_nonneg {n : ℕ} (s : Finset (Fin n × Fin 3))
    {b : Fin n → Fin 3 → ℝ} (hb : b ∈ PositiveSimplex n) :
    0 ≤ reciprocalMonomial s b := by
  apply Finset.prod_nonneg
  intro q _
  exact (inv_pos.mpr (hb.1 q.1 q.2)).le

private theorem reciprocalMonomial_eq_exp {n : ℕ} (s : Finset (Fin n × Fin 3))
    {b : Fin n → Fin 3 → ℝ} (hb : b ∈ PositiveSimplex n) :
    reciprocalMonomial s b = Real.exp (∑ q ∈ s, -Real.log (b q.1 q.2)) := by
  unfold reciprocalMonomial
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro q _
  rw [Real.exp_neg, Real.exp_log (hb.1 q.1 q.2)]

/-- Products of reciprocal coordinate monomials are convex on the positive simplex. -/
theorem convexOn_reciprocalMonomial {n : ℕ} (s : Finset (Fin n × Fin 3)) :
    ConvexOn ℝ (PositiveSimplex n) (reciprocalMonomial s) := by
  refine ⟨convex_positiveSimplex n, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_positiveSimplex n) hx hy ha hb hab
  rw [reciprocalMonomial_eq_exp s hxy, reciprocalMonomial_eq_exp s hx,
    reciprocalMonomial_eq_exp s hy]
  have hlog : (∑ q ∈ s, -Real.log ((a • x + b • y) q.1 q.2)) ≤
      a * (∑ q ∈ s, -Real.log (x q.1 q.2)) +
        b * (∑ q ∈ s, -Real.log (y q.1 q.2)) := by
    calc
      _ ≤ ∑ q ∈ s, (a * -Real.log (x q.1 q.2) + b * -Real.log (y q.1 q.2)) := by
        apply Finset.sum_le_sum
        intro q _
        have h := strictConcaveOn_log_Ioi.concaveOn.2 (hx.1 q.1 q.2) (hy.1 q.1 q.2)
          ha hb hab
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
        linarith
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ Real.exp (a * (∑ q ∈ s, -Real.log (x q.1 q.2)) +
        b * (∑ q ∈ s, -Real.log (y q.1 q.2))) := Real.exp_le_exp.mpr hlog
    _ ≤ a * Real.exp (∑ q ∈ s, -Real.log (x q.1 q.2)) +
        b * Real.exp (∑ q ∈ s, -Real.log (y q.1 q.2)) := by
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private theorem convexOn_weighted_sum {ι : Type*} [DecidableEq ι]
    {n : ℕ} (s : Finset ι) (c : ι → ℝ) (f : ι → (Fin n → Fin 3 → ℝ) → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, ConvexOn ℝ (PositiveSimplex n) (f i)) :
    ConvexOn ℝ (PositiveSimplex n) (fun b => ∑ i ∈ s, c i * f i b) := by
  refine ⟨convex_positiveSimplex n, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  calc
    _ ≤ ∑ i ∈ s, c i * (a * f i x + b * f i y) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left ((hf i hi).2 hx hy ha hb hab) (hc i hi)
    _ = ∑ i ∈ s, (a * (c i * f i x) + b * (c i * f i y)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- A finite diagonal objective with squared nonnegative coefficients. -/
noncomputable def diagonalObjective {ι : Type*} [DecidableEq ι] {n : ℕ}
    (terms : Finset ι) (c : ι → ℝ) (support : ι → Finset (Fin n × Fin 3))
    (b : Fin n → Fin 3 → ℝ) : ℝ :=
  ∑ j ∈ terms, c j ^ 2 * reciprocalMonomial (support j) b

/-- Eq. (16) is convex on the strictly positive product simplex. -/
theorem convexOn_diagonalObjective {ι : Type*} [DecidableEq ι] {n : ℕ}
    (terms : Finset ι) (c : ι → ℝ) (support : ι → Finset (Fin n × Fin 3)) :
    ConvexOn ℝ (PositiveSimplex n) (diagonalObjective terms c support) := by
  apply convexOn_weighted_sum
  · intro j _
    positivity
  · intro j _
    exact convexOn_reciprocalMonomial (support j)

/-- The Γ coefficient associated with two Pauli supports. -/
noncomputable def gamma {ι : Type*} [DecidableEq ι] {n : ℕ}
    (c : ι → ℝ) (support : ι → Finset (Fin n × Fin 3))
    (b : Fin n → Fin 3 → ℝ) (p q : ι) : ℝ :=
  |c p| * |c q| * reciprocalMonomial (support p ∩ support q) b

private theorem probability_le_one {n : ℕ} {b : Fin n → Fin 3 → ℝ}
    (hb : b ∈ PositiveSimplex n) (i : Fin n) (q : Fin 3) : b i q ≤ 1 := by
  calc
    b i q ≤ ∑ r, b i r := Finset.single_le_sum
      (fun r _ => (hb.1 i r).le) (Finset.mem_univ q)
    _ = 1 := hb.2 i

private theorem one_le_reciprocalMonomial {n : ℕ} (s : Finset (Fin n × Fin 3))
    {b : Fin n → Fin 3 → ℝ} (hb : b ∈ PositiveSimplex n) :
    1 ≤ reciprocalMonomial s b := by
  induction s using Finset.induction_on with
  | empty => simp [reciprocalMonomial]
  | @insert q s hq ih =>
      have hq1 : 1 ≤ (b q.1 q.2)⁻¹ :=
        (one_le_inv₀ (hb.1 q.1 q.2)).2 (probability_le_one hb q.1 q.2)
      have hmul := mul_le_mul hq1 ih (by positivity) (by positivity)
      simpa only [one_mul, reciprocalMonomial, Finset.prod_insert hq] using hmul

private theorem monomial_inter_sq_le {n : ℕ} (s t : Finset (Fin n × Fin 3))
    {b : Fin n → Fin 3 → ℝ} (hb : b ∈ PositiveSimplex n) :
    reciprocalMonomial (s ∩ t) b ^ 2 ≤ reciprocalMonomial s b * reciprocalMonomial t b := by
  classical
  let f := fun q : Fin n × Fin 3 => (b q.1 q.2)⁻¹
  have hs : reciprocalMonomial s b = (∏ q ∈ s ∩ t, f q) * ∏ q ∈ s \ t, f q :=
    (Finset.prod_inter_mul_prod_sdiff s t f).symm
  have ht : reciprocalMonomial t b = (∏ q ∈ s ∩ t, f q) * ∏ q ∈ t \ s, f q := by
    rw [Finset.inter_comm]
    exact (Finset.prod_inter_mul_prod_sdiff t s f).symm
  have hds : 1 ≤ ∏ q ∈ s \ t, f q := one_le_reciprocalMonomial (s \ t) hb
  have hdt : 1 ≤ ∏ q ∈ t \ s, f q := one_le_reciprocalMonomial (t \ s) hb
  have hdtotal : 1 ≤ (∏ q ∈ s \ t, f q) * ∏ q ∈ t \ s, f q := by
    have hmul := mul_le_mul hds hdt (by positivity) (by positivity)
    simpa using hmul
  have hi : 0 ≤ (∏ q ∈ s ∩ t, f q) ^ 2 := sq_nonneg _
  calc
    (∏ q ∈ s ∩ t, f q) ^ 2 ≤ (∏ q ∈ s ∩ t, f q) ^ 2 *
        ((∏ q ∈ s \ t, f q) * ∏ q ∈ t \ s, f q) := by
      exact le_mul_of_one_le_right hi hdtotal
    _ = reciprocalMonomial s b * reciprocalMonomial t b := by rw [hs, ht]; ring

/-- Eq. (17): each off-diagonal Γ term is bounded by the diagonal average. -/
theorem gamma_le_average {ι : Type*} [DecidableEq ι] {n : ℕ}
    (c : ι → ℝ) (support : ι → Finset (Fin n × Fin 3))
    {b : Fin n → Fin 3 → ℝ} (hb : b ∈ PositiveSimplex n) (p q : ι) :
    gamma c support b p q ≤ (gamma c support b p p + gamma c support b q q) / 2 := by
  have hs := reciprocalMonomial_nonneg (support p) hb
  have ht := reciprocalMonomial_nonneg (support q) hb
  have hi := reciprocalMonomial_nonneg (support p ∩ support q) hb
  have hroot : reciprocalMonomial (support p ∩ support q) b ≤
      Real.sqrt (reciprocalMonomial (support p) b) *
        Real.sqrt (reciprocalMonomial (support q) b) := by
    calc
      reciprocalMonomial (support p ∩ support q) b =
          Real.sqrt (reciprocalMonomial (support p ∩ support q) b ^ 2) :=
        (Real.sqrt_sq hi).symm
      _ ≤ Real.sqrt (reciprocalMonomial (support p) b * reciprocalMonomial (support q) b) :=
        Real.sqrt_le_sqrt (monomial_inter_sq_le (support p) (support q) hb)
      _ = _ := Real.sqrt_mul hs _
  have hsquare := sq_nonneg (|c p| * Real.sqrt (reciprocalMonomial (support p) b) -
    |c q| * Real.sqrt (reciprocalMonomial (support q) b))
  have hps := Real.sq_sqrt hs
  have hqt := Real.sq_sqrt ht
  have hscaled := mul_le_mul_of_nonneg_left hroot
    (mul_nonneg (abs_nonneg (c p)) (abs_nonneg (c q)))
  simp only [gamma, Finset.inter_self]
  nlinarith [abs_nonneg (c p), abs_nonneg (c q)]

/-- Eq. (18): the full Γ sum is at most the number of terms times the diagonal sum. -/
theorem gamma_sum_le_card_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (c : ι → ℝ) (support : ι → Finset (Fin n × Fin 3))
    {b : Fin n → Fin 3 → ℝ} (hb : b ∈ PositiveSimplex n) :
    (∑ p, ∑ q, gamma c support b p q) ≤
      (Fintype.card ι : ℝ) * ∑ q, gamma c support b q q := by
  calc
    (∑ p, ∑ q, gamma c support b p q) ≤
        ∑ p, ∑ q, (gamma c support b p p + gamma c support b q q) / 2 := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro q _
      exact gamma_le_average c support hb p q
    _ = (Fintype.card ι : ℝ) * ∑ q, gamma c support b q q := by
      let A : ℝ := ∑ q : ι, gamma c support b q q
      have hfirst : (∑ p : ι, ∑ q : ι, gamma c support b p p) = (Fintype.card ι : ℝ) * A := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A]
        rw [← Finset.mul_sum]
      have hsecond : (∑ p : ι, ∑ q : ι, gamma c support b q q) = (Fintype.card ι : ℝ) * A := by
        rw [Finset.sum_comm]
        exact hfirst
      calc
        (∑ p, ∑ q, (gamma c support b p p + gamma c support b q q) / 2) =
            (∑ p, ∑ q, gamma c support b p p) / 2 +
              (∑ p, ∑ q, gamma c support b q q) / 2 := by
          conv_rhs =>
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          conv_rhs =>
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro q _
          exact add_div _ _ _
        _ = (Fintype.card ι : ℝ) * A / 2 + (Fintype.card ι : ℝ) * A / 2 := by
          rw [hfirst, hsecond]
        _ = (Fintype.card ι : ℝ) * A := add_halves _

end Qatlib.Papers.HadfieldShad20.MainResults.DiagonalOptimization
