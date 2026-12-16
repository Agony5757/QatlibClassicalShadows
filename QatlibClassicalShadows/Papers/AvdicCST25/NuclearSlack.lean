/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ReferenceError.DensityToRaw.ChannelTraceContraction

/-!
# The nuclear deviation in constrained shadow tomography

The positive semidefinite slacks of Eqs. (8)–(11) of
[AvdicCST25](https://arxiv.org/abs/2511.09717v1) attain the nuclear norm of a fixed
Hermitian deviation. Writing the deviation as `E₁ - E₂` with `E₁, E₂ ⪰ 0`, the real trace
of the sum is the trace norm exactly for the spectral split, and the trace-norm triangle
inequality certifies that no other admissible pair does better. This is the step that
replaces `‖·‖∗` by `Tr(E₁ + E₂)` in the semidefinite program of Eq. (11).

## Main statements

* `SlackCostLaw`: the exact fixed-deviation slack-cost proposition of Eqs. (8)–(11).
* `nuclear_norm_exact_slack`: the proposition holds for every finite Hermitian deviation.
-/

@[expose] public section

set_option autoImplicit false
open scoped ComplexOrder

open Qatlib.Concepts.ReferenceError.DensityToRaw.HermitianSplit
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AvdicCST25.NuclearSlack

/-- The positive spectral part of a Hermitian matrix is positive semidefinite. -/
private theorem positive_part_psd {n : ℕ} {E : Operator n} (hE : E.IsHermitian) :
    (posPart hE).PosSemidef := by
  refine (Matrix.posSemidef_diagonal_iff.mpr ?_).mul_mul_conjTranspose_same _
  intro i
  exact RCLike.ofReal_nonneg.mpr (le_max_right _ _)

/-- The negative spectral part of a Hermitian matrix is positive semidefinite. -/
private theorem negative_part_psd {n : ℕ} {E : Operator n} (hE : E.IsHermitian) :
    (negPart hE).PosSemidef := by
  refine (Matrix.posSemidef_diagonal_iff.mpr ?_).mul_mul_conjTranspose_same _
  intro i
  exact RCLike.ofReal_nonneg.mpr (le_max_right _ _)

/-- For positive semidefinite slacks the real trace of the sum is the sum of the trace norms. -/
private theorem psd_cost {n : ℕ} {P N : Operator n}
    (hP : P.PosSemidef) (hN : N.PosSemidef) :
    (P + N).trace.re = P.traceNorm + N.traceNorm := by
  have hp := congrArg Complex.re hP.traceNorm_eq_trace
  have hn := congrArg Complex.re hN.traceNorm_eq_trace
  rw [Matrix.trace_add, Complex.add_re]
  exact congrArg₂ (· + ·) hp.symm hn.symm

/-- For a Hermitian shadow-deviation matrix, positive semidefinite slack matrices
attain and certify the minimum nuclear penalty in Eqs. (8)–(11) of arXiv:2511.09717v1. -/
def SlackCostLaw : Prop :=
  ∀ (n : ℕ) (E : Operator n), E.IsHermitian →
    (∃ P N : Operator n, P.PosSemidef ∧ N.PosSemidef ∧ P - N = E ∧
      (P + N).trace.re = E.traceNorm) ∧
    (∀ P N : Operator n, P.PosSemidef → N.PosSemidef → P - N = E →
      E.traceNorm ≤ (P + N).trace.re)

/-- Spectral parts attain the penalty, and the trace-norm triangle inequality gives the
lower bound for every admissible slack pair. -/
theorem nuclear_norm_exact_slack : SlackCostLaw := by
  intro n E hE
  refine ⟨⟨posPart hE, negPart hE, positive_part_psd hE, negative_part_psd hE,
    sub_posPart_negPart hE, ?_⟩, ?_⟩
  · rw [psd_cost (positive_part_psd hE) (negative_part_psd hE),
      ← traceNorm_sub_posPart_negPart hE]
  · intro P N hP hN hdiff
    have hbound := Matrix.traceNorm_add_le P (-N)
    rw [← sub_eq_add_neg, hdiff, Matrix.traceNorm_neg] at hbound
    rwa [psd_cost hP hN]

end Qatlib.Papers.AvdicCST25.NuclearSlack
