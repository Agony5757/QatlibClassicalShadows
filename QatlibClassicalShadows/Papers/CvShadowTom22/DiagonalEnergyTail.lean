/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Energy-weighted diagonal Fock truncation

For a finite nonnegative diagonal occupation law, the discarded weighted
entries are nonnegative. Their sum is the exact trace norm of the diagonal
tail.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.CvShadowTom22.DiagonalEnergyTail

noncomputable section

/-- The shifted number weight for a one-mode Fock index. -/
def shifted (occupation : ℕ) : ℝ := (occupation : ℝ) + 1

/-- The diagonal contribution dropped by Fock compression at the given cutoff. -/
def tailWeight (cutoff order occupation : ℕ) (mass : ℝ) : ℝ :=
  if cutoff < occupation then shifted occupation ^ order * mass else 0

/-- Diagonal discarded weight has trace norm equal to its sum of nonnegative entries. -/
theorem trace_norm_tail {d : ℕ} (cutoff order : ℕ) (mass : Fin d → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) :
    (Matrix.diagonal (fun i : Fin d => tailWeight cutoff order i.val (mass i))).traceNorm =
      ∑ i : Fin d, tailWeight cutoff order i.val (mass i) := by
  have hPSD : (Matrix.diagonal (fun i : Fin d => tailWeight cutoff order i.val (mass i))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ tailWeight cutoff order i.val (mass i)
    unfold tailWeight
    split
    · exact mul_nonneg (pow_nonneg (by unfold shifted; positivity) _) (nonneg i)
    · exact le_rfl
  calc
    _ = (Matrix.diagonal (fun i : Fin d => tailWeight cutoff order i.val (mass i))).trace := by
      exact hPSD.traceNorm_eq_trace
    _ = _ := Matrix.trace_diagonal _

/-- A shifted energy moment bounds every weighted omitted diagonal entry. -/
theorem weighted_entry_le (cutoff order moment occupation : ℕ) (mass : ℝ)
    (order_le : order ≤ moment) (nonneg : 0 ≤ mass) :
    (shifted (cutoff + 1)) ^ (moment - order) * tailWeight cutoff order occupation mass ≤
      shifted occupation ^ moment * mass := by
  unfold tailWeight
  split
  · rename_i dropped
    have base_le : shifted (cutoff + 1) ≤ shifted occupation := by
      unfold shifted
      have bound : ((cutoff + 1 : ℕ) : ℝ) ≤ (occupation : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt dropped
      exact add_le_add_left bound 1
    have base_nonneg : 0 ≤ shifted (cutoff + 1) := by unfold shifted; positivity
    have factor : (shifted (cutoff + 1)) ^ (moment - order) ≤
        shifted occupation ^ (moment - order) := pow_le_pow_left₀ base_nonneg base_le _
    calc
      _ ≤ shifted occupation ^ (moment - order) * (shifted occupation ^ order * mass) :=
        mul_le_mul_of_nonneg_right factor (mul_nonneg (pow_nonneg (base_nonneg.trans base_le) _) nonneg)
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel order_le]
  · simp only [mul_zero]
    exact mul_nonneg (pow_nonneg (by unfold shifted; positivity) _) nonneg

/-- Finite diagonal Fock states obey the shifted-moment truncation estimate entry by entry. -/
theorem diagonal_tail_bound {d : ℕ} (cutoff order moment : ℕ) (mass : Fin d → ℝ)
    (order_le : order ≤ moment) (nonneg : ∀ i, 0 ≤ mass i) :
    (shifted (cutoff + 1)) ^ (moment - order) *
      (Matrix.diagonal (fun i : Fin d => tailWeight cutoff order i.val (mass i))).traceNorm ≤
        ∑ i : Fin d, shifted i.val ^ moment * mass i := by
  rw [trace_norm_tail cutoff order mass nonneg, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => weighted_entry_le cutoff order moment i.val (mass i) order_le (nonneg i)

end
end Qatlib.Papers.CvShadowTom22.DiagonalEnergyTail
