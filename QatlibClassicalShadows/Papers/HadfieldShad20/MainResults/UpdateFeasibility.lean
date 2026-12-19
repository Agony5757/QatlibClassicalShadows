/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.DiagonalOptimization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Feasibility of the closed and damped diagonal updates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.UpdateFeasibility

open Qatlib.Papers.HadfieldShad20.MainResults.DiagonalOptimization
open scoped BigOperators

/-- The total current weight on nonidentity Pauli terms at site `i`. -/
noncomputable def diagonalDenominator {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : ι → Fin n → Option (Fin 3)) (a : ι → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if (w j i).isSome then a j else 0

/-- The part of that weight assigned to axis `q` at site `i`. -/
noncomputable def diagonalNumerator {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : ι → Fin n → Option (Fin 3)) (a : ι → ℝ) (i : Fin n) (q : Fin 3) : ℝ :=
  ∑ j, if w j i = some q then a j else 0

/-- Eq. (20) after cancelling the common current-value factor. -/
noncomputable def diagonalClosed {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : ι → Fin n → Option (Fin 3)) (a : ι → ℝ) (i : Fin n) (q : Fin 3) : ℝ :=
  diagonalNumerator w a i q / diagonalDenominator w a i

/-- The closed local update is normalized whenever its denominator is positive. -/
theorem diagonalClosed_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : ι → Fin n → Option (Fin 3)) (a : ι → ℝ) (i : Fin n)
    (hd : 0 < diagonalDenominator w a i) :
    ∑ q, diagonalClosed w a i q = 1 := by
  have hn : (∑ q, diagonalNumerator w a i q) = diagonalDenominator w a i := by
    unfold diagonalNumerator diagonalDenominator
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases h : w j i with
    | none => simp
    | some q => simp
  unfold diagonalClosed
  rw [← Finset.sum_div, hn, div_self hd.ne']

/-- A zero denominator gives the explicitly separated zero branch of the closed formula. -/
theorem diagonalClosed_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : ι → Fin n → Option (Fin 3)) (a : ι → ℝ) (i : Fin n) (q : Fin 3)
    (hd : diagonalDenominator w a i = 0) : diagonalClosed w a i q = 0 := by
  simp [diagonalClosed, hd]

/-- The relaxed synchronous update used in Eq. (19). -/
noncomputable def dampedUpdate {n : ℕ} (delta : ℝ) (x y : Fin n → Fin 3 → ℝ)
    (i : Fin n) (q : Fin 3) : ℝ := (1 - delta) * x i q + delta * y i q

/-- Strictly interior damping preserves the positive product simplex. -/
theorem dampedUpdate_mem {n : ℕ} {delta : ℝ} (hd0 : 0 < delta) (hd1 : delta < 1)
    {x y : Fin n → Fin 3 → ℝ} (hx : x ∈ PositiveSimplex n) (hy : y ∈ PositiveSimplex n) :
    dampedUpdate delta x y ∈ PositiveSimplex n := by
  constructor
  · intro i q
    have hleft := mul_pos (sub_pos.mpr hd1) (hx.1 i q)
    have hright := mul_pos hd0 (hy.1 i q)
    exact add_pos hleft hright
  · intro i
    simp only [dampedUpdate]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2 i, hy.2 i]
    ring

end Qatlib.Papers.HadfieldShad20.MainResults.UpdateFeasibility
