module

public import QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The periodic two-copy transfer matrix

In Eq. (15) of [BrickShad23], the first layer chooses identity or swap on
each brick. The second layer chooses the same two operators with coefficients
`-1` and `4`. Contracting a shared site gives trace four when the choices agree
and trace two when they differ. Each second-layer brick joins two successive
first-layer choices, giving a two-state transfer matrix on the periodic ring.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.BrickShad23.TraceRecurrence
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds

namespace QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer

/-- Trace of the product of two binary swap choices on a duplicated qubit. -/
def siteTrace (left right : Fin 2) : ℝ := if left = right then 4 else 2

/-- One transition sums both second-layer choices in `4F − 1`. -/
def transfer : Matrix (Fin 2) (Fin 2) ℝ := fun left right =>
  ∑ b : Fin 2, (if b = 0 then -1 else 4) * siteTrace left b * siteTrace right b

/-- The finite sums give the entries of the periodic transfer matrix. -/
theorem transfer_entries : transfer = !![0, 24; 24, 60] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transfer, siteTrace, Fin.sum_univ_two]

private theorem transfer_sq : transfer ^ 2 = (60 : ℝ) • transfer + (576 : ℝ) • 1 := by
  rw [transfer_entries, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem trace_recur (n : ℕ) :
    (transfer ^ (n + 2)).trace = 60 * (transfer ^ (n + 1)).trace + 576 * (transfer ^ n).trace := by
  rw [pow_add transfer n 2, transfer_sq, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ← pow_succ]
  simp only [smul_eq_mul]

/-- The closed periodic contraction matches the scalar recurrence of Eqs. (31)–(38). -/
theorem transfer_trace (k : ℕ) : (transfer ^ (k + 1)).trace = periodicTrace k := by
  have paired (n : ℕ) : (transfer ^ (n + 1)).trace = periodicTrace n ∧
      (transfer ^ (n + 2)).trace = periodicTrace (n + 1) := by
    induction n with
    | zero =>
        constructor
        · norm_num [transfer_entries, Matrix.trace, Fin.sum_univ_two, periodicTrace, periodicAux]
        · norm_num [transfer_entries, Matrix.trace, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
            periodicTrace, periodicAux]
    | succ n ih =>
        exact ⟨ih.2, by rw [trace_recur (n + 1), periodic_recur n, ih.1, ih.2]⟩
  exact (paired k).1

/-- Normalizing the trace of the transfer power gives the frame factor in Eq. (10). -/
theorem factor_from_transfer (k : ℕ) :
    (transfer ^ (k + 1)).trace / (300 : ℝ) ^ (k + 1) = periodicFactor k := by
  rw [transfer_trace, periodicFactor]

end QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer
