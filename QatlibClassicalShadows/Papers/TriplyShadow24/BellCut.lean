/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.TwoCopyEval25.MainResults.BellMagnitude
import Mathlib.Tactic.Linarith

/-!
# Thresholding the two-copy Bell score

King et al., arXiv:2404.19211v1, equations (8)–(12). The finite estimate uses
actual outcomes of the pairwise Bell analyzer. On the squared-score error
event, retaining a word certifies magnitude at least half the tolerance.
Releasing a zero prediction for a discarded word incurs at most the desired
error.
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.TriplyShadow24.BellCut

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Papers.TwoCopyEval25.MainResults
open Qatlib.Papers.ExpLearnHuang21
open scoped Kronecker

set_option autoImplicit false

/-- The retained words have large true magnitude, and every discarded word can be
approximated by zero. The same conclusion applies to each word in a shared record. -/
theorem selected_cut {n : ℕ} (word : PauliWord n)
    (state : Matrix (Reg n) (Reg n) ℂ) (hermitian : state.IsHermitian)
    (estimate tolerance : ℝ) (nonnegative : 0 ≤ tolerance)
    (scoreError :
      |estimate - (∑ bits : HomBits n,
        (pairedScore word bits : ℂ) * pairedWeight state bits).re| ≤ (tolerance / 4) ^ 2) :
    let magnitude := Real.sqrt (max 0 estimate)
    let truth := ‖(pauliWordOp n word * state).trace‖
    (3 * tolerance / 4 ≤ magnitude → tolerance / 2 ≤ truth) ∧
    (magnitude < 3 * tolerance / 4 → truth < tolerance) := by
  dsimp
  have deviation := magnitude_error_of_score word state hermitian
    estimate (tolerance / 4) (by linarith) scoreError
  have bounds := abs_le.mp deviation
  exact ⟨fun retained => by linarith [bounds.2], fun released => by linarith [bounds.1]⟩

/-- Bell readout on the unknown state and a prepared mimicking state has the
product moment in equation (12). The matrix identity holds on both inputs. -/
theorem paired_product {n : ℕ} (word : PauliWord n)
    (state mimic : Matrix (Reg n) (Reg n) ℂ) :
    (∑ bits : HomBits n, (pairedScore word bits : ℂ) *
      (pairedAnalyzer n * (state ⊗ₖ mimic) * (pairedAnalyzer n)ᴴ) bits bits) =
      (pauliWordOp n word * state).trace * (pauliWordOp n word * mimic).trace := by
  let score := diagonal (fun bits : HomBits n => (pairedScore word bits : ℂ))
  let analyzer := pairedAnalyzer n
  calc
    _ = (score * (analyzer * (state ⊗ₖ mimic) * analyzerᴴ)).trace := by
      simp only [score, analyzer, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    _ = ((analyzerᴴ * score * analyzer) * (state ⊗ₖ mimic)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = _ := by
      have observable : analyzerᴴ * score * analyzer =
          (pauliWordOp n word) ⊗ₖ (pauliWordOp n word) :=
        measured_pauli_operator word
      rw [observable, ← mul_kronecker_mul, trace_kronecker]

/-- The source's magnitude margin and product-error budget preserve the sign
after dividing by the known nonzero mimicking-state mean. -/
theorem sign_recovery {state mimic estimate tolerance : ℝ} (positive : 0 < tolerance)
    (stateLarge : tolerance / 2 ≤ |state|) (mimicLarge : tolerance / 4 ≤ |mimic|)
    (error : |estimate - state * mimic| ≤ tolerance ^ 2 / 16) :
    (0 < state → 0 < estimate / mimic) ∧ (state < 0 → estimate / mimic < 0) := by
  have productLarge : (tolerance / 2) * (tolerance / 4) ≤ |state * mimic| := by
    rw [abs_mul]
    exact mul_le_mul stateLarge mimicLarge (by linarith) (abs_nonneg _)
  have errors := abs_le.mp error
  have squarePositive : 0 < tolerance ^ 2 := by
    nlinarith [mul_pos positive positive]
  have estPos (h : 0 < state * mimic) : 0 < estimate := by
    rw [abs_of_pos h] at productLarge
    nlinarith [errors.1]
  have estNeg (h : state * mimic < 0) : estimate < 0 := by
    rw [abs_of_neg h] at productLarge
    nlinarith [errors.2]
  have mimicNonzero : mimic ≠ 0 := by
    intro zero
    rw [zero, abs_zero] at mimicLarge
    linarith
  constructor
  · intro statePos
    rcases lt_or_gt_of_ne mimicNonzero with mimicNeg | mimicPos
    · exact div_pos_of_neg_of_neg (estNeg (mul_neg_of_pos_of_neg statePos mimicNeg)) mimicNeg
    · exact div_pos (estPos (mul_pos statePos mimicPos)) mimicPos
  · intro stateNeg
    rcases lt_or_gt_of_ne mimicNonzero with mimicNeg | mimicPos
    · exact div_neg_of_pos_of_neg (estPos (mul_pos_of_neg_of_neg stateNeg mimicNeg)) mimicNeg
    · exact div_neg_of_neg_of_pos (estNeg (mul_neg_of_neg_of_pos stateNeg mimicPos)) mimicPos

end Qatlib.Papers.TriplyShadow24.BellCut
