/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.StateHSP24.MainResults.SourceSwapTest
import Mathlib.Tactic

/-!
# Purity and the two-copy swap

[Zhang et al., main text p. 4 and Supplemental Eq. (22)](https://arxiv.org/pdf/2106.10190v2#page=4).
The unweighted trace of the tensor product does not compute the trace
of the product for two trace-one estimates. The corrected pair kernel
uses the swap as in the supplemental cyclic moment.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.ZhangExpShad21.PurityInsertion

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.StateHSP24.MainResults

set_option autoImplicit false

/-- Every pair of trace-one snapshots contributes one to the printed trace. -/
theorem printed_pair {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    (TensorGate A B).trace = 1 := by
  rw [trace_tensorGate, ha, hb, mul_one]

/-- The corrected two-copy kernel agrees with the product trace. -/
theorem swap_pair {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (swapOp d * TensorGate A B).trace = (A * B).trace :=
  trace_swapOp_tensorGate d A B

/-- Summing the printed kernel over all ordered distinct records and dividing by
the published pair count still gives one. -/
theorem printed_mean {d N : ℕ} (samples : 1 < N)
    (shots : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (trace_one : ∀ j, (shots j).trace = 1) :
    (∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      (TensorGate (shots p.1) (shots p.2)).trace) / ((N * (N - 1) : ℕ) : ℂ) = 1 := by
  have product_pos : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
  have nonzero : ((N * (N - 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt product_pos
  simp only [printed_pair _ _ (trace_one _) (trace_one _), Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [show N * N - N = N * (N - 1) by rw [Nat.mul_sub_left_distrib, Nat.mul_one], div_self nonzero]

/-- The maximally mixed qubit input. -/
def mixed : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The maximally mixed input gives one for the printed kernel and one half for
the corrected purity kernel. -/
theorem mixed_counterexample :
    (TensorGate mixed mixed).trace = 1 ∧
      (swapOp 2 * TensorGate mixed mixed).trace = (1 / 2 : ℂ) := by
  have one : mixed.trace = 1 := by
    norm_num [mixed, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  refine ⟨printed_pair mixed mixed one one, ?_⟩
  rw [swap_pair mixed mixed]
  norm_num [mixed, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]

end Qatlib.Papers.ZhangExpShad21.PurityInsertion
