/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The real relative-error criterion

A real estimate lies between the sorted multiplicative endpoints of the true
expectation. At zero expectation, this criterion forces the estimate to be
exactly zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.RelErrShadLB25.RelativeAccuracy

/-- The relative-error criterion for a real expectation, including negative and zero means. -/
def Accuracy (error estimate target : ℝ) : Prop :=
  |estimate - target| ≤ error * |target|

/-- Relative error places the estimate between the sorted multiplicative endpoints. -/
theorem relative_accuracy_iff (error estimate target : ℝ) (nonnegative : 0 ≤ error) :
    Accuracy error estimate target ↔
      min ((1 - error) * target) ((1 + error) * target) ≤ estimate ∧
        estimate ≤ max ((1 - error) * target) ((1 + error) * target) := by
  have bounds :
      min ((1 - error) * target) ((1 + error) * target) = target - error * |target| ∧
        max ((1 - error) * target) ((1 + error) * target) = target + error * |target| := by
    by_cases sign : 0 ≤ target
    · have ordered : (1 - error) * target ≤ (1 + error) * target := by
        nlinarith only [mul_nonneg nonnegative sign]
      rw [min_eq_left ordered, max_eq_right ordered, abs_of_nonneg sign]
      constructor <;> ring
    · have target_nonpositive : target ≤ 0 := (lt_of_not_ge sign).le
      have ordered : (1 + error) * target ≤ (1 - error) * target := by
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos nonnegative target_nonpositive]
      rw [min_eq_right ordered, max_eq_left ordered, abs_of_nonpos target_nonpositive]
      constructor <;> ring
  rw [Accuracy, abs_le, bounds.1, bounds.2]
  constructor <;> rintro ⟨low, high⟩ <;> constructor <;> linarith

/-- A zero expectation requires an exact estimate in the relative-error model. -/
theorem relative_accuracy_zero (error estimate : ℝ) :
    Accuracy error estimate 0 ↔ estimate = 0 := by
  simp [Accuracy, abs_nonpos_iff]

/-- Alice sends no bits when the only allowed observable is the identity. -/
def emptyMessage {ι : Type*} (_ : Matrix ι ι ℂ) : List Bool := []

/-- Bob returns the exact expectation of the identity for a trace-one input. -/
def identityAnswer (_ : List Bool) : ℝ := 1

/-- Every trace-one input admits exact identity expectation with zero message length. -/
theorem identity_zero_message {ι : Type*} [Fintype ι] [DecidableEq ι]
    (state : Matrix ι ι ℂ) (trace_one : state.trace = 1)
    (error : ℝ) (nonnegative : 0 ≤ error) :
    (emptyMessage (1 : Matrix ι ι ℂ)).length = 0 ∧
      Accuracy error (identityAnswer (emptyMessage (1 : Matrix ι ι ℂ)))
        ((1 : Matrix ι ι ℂ) * state).trace.re := by
  have target : ((1 : Matrix ι ι ℂ) * state).trace.re = 1 := by
    simp [trace_one]
  rw [target]
  simp [emptyMessage, identityAnswer, Accuracy, nonnegative]

end Qatlib.Papers.RelErrShadLB25.RelativeAccuracy
