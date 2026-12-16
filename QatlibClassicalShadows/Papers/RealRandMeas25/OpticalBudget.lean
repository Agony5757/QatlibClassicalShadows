/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Optical settings for real and complex randomized measurements

[RealRandMeas25], Section VI. The triangular optical mesh has one real
rotation for each ordered pair of wire indices with the lower index first.
The complex mesh adds one phase for each such rotation and a relative
output phase on every wire except the reference wire. The count concerns
adjustable settings, with a global phase omitted.
-/

@[expose] public section

namespace Qatlib.Papers.RealRandMeas25.OpticalBudget

/-- The mixer linking the smaller wire to the larger wire j. -/
abbrev RotationSetting (d : ℕ) := Σ j : Fin d, Fin j.val

/-- Complex mixing uses an angle and a phase per pair, plus the d−1 relative
phases of the outputs. -/
abbrev ComplexSetting (d : ℕ) := (RotationSetting d ⊕ RotationSetting d) ⊕ Fin (d - 1)

/-- The real optical mesh contains one adjustment per pair of distinct wires. -/
theorem real_settings (d : ℕ) :
    Fintype.card (RotationSetting d) = d * (d - 1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
  exact Finset.sum_range_id d

/-- Doubling the number of pair rotations counts each orientation of a distinct pair. -/
theorem doubled_real_settings (d : ℕ) :
    Fintype.card (RotationSetting d) * 2 = d * (d - 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
  exact Finset.sum_range_id_mul_two d

/-- For a nonempty register the complex mesh has d²−1 adjustable settings
after fixing the common output phase. -/
theorem complex_settings (d : ℕ) :
    Fintype.card (ComplexSetting d) = d ^ 2 - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [← Nat.mul_two, doubled_real_settings]
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.add_one_sub_one]
    have h : (d + 1) ^ 2 = ((d + 1) * d + d) + 1 := by ring
    rw [h, Nat.add_sub_cancel]

end Qatlib.Papers.RealRandMeas25.OpticalBudget
