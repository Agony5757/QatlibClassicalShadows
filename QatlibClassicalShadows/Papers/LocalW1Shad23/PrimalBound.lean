/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.LocalW1Shad23.PrimalBound

/-- A nonnegative feasible solution of the primal linear program in Proposition 2.6. -/
def Feasible {Q R : Type*} [Fintype Q] (support : R → Finset Q) (weight : R → ℝ)
    (a : Q → ℝ) : Prop :=
  0 ≤ a ∧ ∀ r, weight r ≤ ∑ q ∈ support r, a q

/-- The primal value in Eq. (2.14), with `weight r` representing the partial-trace ratio. -/
noncomputable def primalValue {Q R : Type*} [Fintype Q] (support : R → Finset Q)
    (weight : R → ℝ) : ℝ :=
  sInf ((fun a : Q → ℝ => ∑ q, a q) '' {a | Feasible support weight a})

/-- The first upper bound in Proposition 2.6: the pointwise peak of the partial-trace ratios
gives a feasible primal solution, hence bounds the local quantum W1 primal value. -/
theorem primal_le_sum_peak {Q R : Type*} [Fintype Q] [Fintype R]
    (support : R → Finset Q) (weight : R → ℝ) (peak : Q → ℝ)
    (hpeak : 0 ≤ peak) (hsupport : ∀ r, (support r).Nonempty)
    (hratio : ∀ r q, q ∈ support r → weight r / (support r).card ≤ peak q) :
    primalValue support weight ≤ ∑ q, peak q := by
  have hfeas : Feasible support weight peak := by
    refine ⟨hpeak, fun r => ?_⟩
    have hc : ((support r).card : ℝ) ≠ 0 := by
      simpa using Finset.card_ne_zero.mpr (hsupport r)
    calc weight r = ((support r).card : ℝ) * (weight r / (support r).card) :=
          (mul_div_cancel₀ (weight r) hc).symm
      _ = ∑ q ∈ support r, weight r / (support r).card := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
      _ ≤ ∑ q ∈ support r, peak q := Finset.sum_le_sum (hratio r)
  have hmem : ∑ q, peak q ∈
      (fun a : Q → ℝ => ∑ q, a q) '' {a | Feasible support weight a} :=
    Set.mem_image_of_mem _ hfeas
  have hbdd : BddBelow ((fun a : Q → ℝ => ∑ q, a q) '' {a | Feasible support weight a}) := by
    refine ⟨0, ?_⟩
    rintro y hy
    obtain ⟨a, ha, rfl⟩ := (Set.mem_image _ _ _).mp hy
    have ha' : Feasible support weight a := ha
    exact Finset.sum_nonneg (fun q _ => ha'.1 q)
  exact csInf_le hbdd hmem

/-- The second upper bound in Proposition 2.6: a uniform peak `C` yields at most `n * C`. -/
theorem primal_le_card_peak {Q R : Type*} [Fintype Q] [Fintype R]
    (support : R → Finset Q) (weight : R → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hsupport : ∀ r, (support r).Nonempty)
    (hratio : ∀ r q, q ∈ support r → weight r / (support r).card ≤ C) :
    primalValue support weight ≤ (Fintype.card Q : ℝ) * C := by
  have h := primal_le_sum_peak support weight (fun _ => C) (fun _ => hC) hsupport
    (fun r q hq => hratio r q hq)
  calc primalValue support weight ≤ ∑ q, C := h
    _ = (Fintype.card Q : ℝ) * C := by
        simp [Finset.card_univ]

end Qatlib.Papers.LocalW1Shad23.PrimalBound
