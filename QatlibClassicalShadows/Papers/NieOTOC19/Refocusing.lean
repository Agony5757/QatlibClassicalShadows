/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed durations for ideal NMR refocusing

[NieOTOC19], §III.B, Eqs. (7), (11), and (12), Fig. 4(b). An ideal
pi pulse reverses the sign of its site's Z term. For a two-site ZZ term
one intervening sign reversal gives a negative interval between the two
pulse times. These identities concern ideal instantaneous pulses and
the effective commuting diagonal terms.
-/

@[expose] public section

namespace Qatlib.Papers.NieOTOC19.Refocusing

/-- A diagonal Pauli Z acting on the selected site of a two-spin register. -/
def pairSiteZ (onFirst : Bool) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.diagonal (fun bits => if (if onFirst then bits.1 else bits.2) then -1 else 1)

/-- On the basis state with opposite site signs, the repeated first-site
factor in Eq. (6) yields +1 while the two-site coupling yields -1. -/
theorem repeated_site_term_ne_pair :
    pairSiteZ true * pairSiteZ true ≠ pairSiteZ true * pairSiteZ false := by
  intro h
  have hentry := congrArg
    (fun (M : Matrix (Bool × Bool) (Bool × Bool) ℝ) => M (false, true) (false, true)) h
  norm_num [pairSiteZ, Matrix.diagonal_mul_diagonal] at hentry

/-- Integrated ZZ sign for pulses at a and b in a window of length T. -/
def pairSignedDuration (T a b : ℝ) : ℝ :=
  min a b - (max a b - min a b) + (T - max a b)

/-- The opposite-sign window between the two pulses contributes with weight
minus one, which subtracts twice its length from the total. -/
theorem pair_signed_duration (T a b : ℝ) :
    pairSignedDuration T a b = T - 2 * |a - b| := by
  rcases le_total a b with h | h
  · rw [pairSignedDuration, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [pairSignedDuration, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- For normalized pulse locations the effective coupling fraction has a
factor of two multiplying the absolute separation. -/
theorem normalized_pair_coupling (T a b : ℝ) (hT : 0 < T) :
    pairSignedDuration T (a * T) (b * T) / T = 1 - 2 * |a - b| := by
  rw [pair_signed_duration, ← sub_mul, abs_mul, abs_of_pos hT]
  field_simp

/-- With the fourth-spin pulse first, the C3--C4 coupling accumulates for the
signed duration in the third line of Eq. (11). -/
theorem ordered_pair_coupling (T t₃ t₄ : ℝ) (h : t₄ ≤ t₃) :
    pairSignedDuration T t₃ t₄ = T + 2 * (t₄ - t₃) := by
  rw [pair_signed_duration, abs_of_nonneg (sub_nonneg.mpr h)]
  ring

/-- A site with a single reversal has the signed duration in the second
line of Eq. (11). The other site can be represented by a boundary pulse. -/
theorem single_flip_duration (T t : ℝ) (h : t ≤ T) :
    pairSignedDuration T t T = 2 * t - T := by
  rw [pair_signed_duration, abs_of_nonpos (sub_nonpos.mpr h)]
  ring

/-- A pulse at one half of the window and a pulse at its beginning give a zero
average pair coupling. This supplies a witness against the printed Eq. (7)
factor, which gives one half at the same separation. -/
theorem half_window_pair_coupling :
    pairSignedDuration 1 (1 / 2) 0 = 0 ∧ (1 : ℝ) - |1 / 2 - 0| = 1 / 2 := by
  norm_num [pair_signed_duration]

/-- An ideal echo on the fourth site retains its own offset, weighted by the
difference between the times before and after its pulse. -/
def echoAngle (frequency T pulseTime : ℝ) : ℝ :=
  frequency * pulseTime - frequency * (T - pulseTime)

/-- An echo on C4 has coefficient omega4. Using omega3 changes the result
provided the offsets differ and the signed duration is nonzero. -/
theorem fourth_offset_required (omega3 omega4 T pulseTime : ℝ)
    (hω : omega4 ≠ omega3) (ht : 2 * pulseTime - T ≠ 0) :
    echoAngle omega4 T pulseTime ≠ omega3 * (2 * pulseTime - T) := by
  intro h
  have hzero : (omega4 - omega3) * (2 * pulseTime - T) = 0 := by
    unfold echoAngle at h
    linear_combination h
  exact (mul_ne_zero (sub_ne_zero.mpr hω) ht) hzero

end Qatlib.Papers.NieOTOC19.Refocusing
