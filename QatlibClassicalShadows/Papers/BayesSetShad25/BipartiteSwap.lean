/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoisyLearn26.MainResults.SwapTrick
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# The bipartite swap contraction of two distinct snapshots

[BayesSetShad25], Sec. IV E, Observation IV.4 and Appendix J
([arXiv:2509.18674v2](https://arxiv.org/abs/2509.18674v2)). The second-order Rényi
entanglement entropy estimator of Algorithm 3 contracts two snapshot matrices `X` and `Y`
against the operator `S_A` that exchanges the `A` subsystems of the two copies. Appendix J
evaluates this contraction: the trace of `S_A (X ⊗ Y)` equals the trace of the product of the
partial traces, and when the snapshots factor across the bipartition as `X_A ⊗ X_B` with
unit-trace `B` blocks, this reduces to `tr (X_A Y_A)` — line 6 of Algorithm 3 is the average
of local snapshots of `tr (ρ²_A)`.

The two-copy contraction matrix and the `A`-swap are those of
`Qatlib.Papers.NoisyLearn26.MainResults.SwapTrick`, whose `swap_trick` is the equal-snapshot
specialization `X = Y` of `swap_pair_trick` below.

## Main statements

* `swap_pair_trick`: Appendix J, first display — the partial trace contraction identity for
  two distinct snapshots.
* `swap_pair_product_unit_trace`: Observation IV.4 — for product snapshots with unit-trace
  `B` blocks, the contraction equals `tr (X_A Y_A)`.

## References

* [Cha, Kim and Lee, 2025][BayesSetShad25]
-/

set_option autoImplicit false
open scoped BigOperators

namespace Qatlib.Papers.BayesSetShad25.BipartiteSwap

open Qatlib.Papers.NoisyLearn26.MainResults.SwapTrick
open Matrix

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- The two-copy matrix of two distinct snapshots `X` and `Y` on the bipartite system
`I × C`, with entries `X p.1 q.1 * Y p.2 q.2`; it is `kron X` when `Y = X`. -/
def kron2 (X Y : Matrix (I × C) (I × C) ℂ) :
    Matrix ((I × C) × (I × C)) ((I × C) × (I × C)) ℂ :=
  fun p q => X p.1 q.1 * Y p.2 q.2

/-- The product snapshot `X ⊗ U` on `I × C` of an `I`-block matrix and a `C`-block
matrix, the factored form of the Pauli snapshots of Eq. (B1). -/
def tensorAB (X : Matrix I I ℂ) (U : Matrix C C ℂ) : Matrix (I × C) (I × C) ℂ :=
  fun p q => X p.1 q.1 * U p.2 q.2

omit [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] in
/-- The two-copy matrix of equal snapshots is the `kron` of the source module. -/
theorem kron2_self (X : Matrix (I × C) (I × C) ℂ) : kron2 X X = kron X := rfl

/-- Appendix J, first display: the trace of the `A`-swap contraction of the two-copy matrix
of two distinct snapshots equals the trace of the product of their partial traces. -/
theorem swap_pair_trick (X Y : Matrix (I × C) (I × C) ℂ) :
    Matrix.trace (swapOp (I := I) (C := C) * kron2 X Y) =
      Matrix.trace (partialTrace X * partialTrace Y) := by
  have hcoll : ∀ x : (I × C) × (I × C),
      (∑ y, (if x = swapEquiv y then (1 : ℂ) else 0) * (X y.1 x.1 * Y y.2 x.2))
        = X (swapEquiv x).1 x.1 * Y (swapEquiv x).2 x.2 := by
    intro x
    rw [Finset.sum_eq_single (swapEquiv x)]
    · simp
    · intro y _ hy
      have hne : x ≠ swapEquiv y := by
        intro h
        apply hy
        rw [h, swapEquiv_swapEquiv]
      simp [hne]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  have hL : Matrix.trace (swapOp (I := I) (C := C) * kron2 X Y) =
      ∑ i : I, ∑ c1 : C, ∑ j : I, ∑ c2 : C,
        X (i, c1) (j, c1) * Y (j, c2) (i, c2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, kron2]
    simp only [hcoll]
    rw [Fintype.sum_equiv swapEquiv
      (fun x : (I × C) × (I × C) => X (swapEquiv x).1 x.1 * Y (swapEquiv x).2 x.2)
      (fun y : (I × C) × (I × C) => X y.1 (swapEquiv y).1 * Y y.2 (swapEquiv y).2)
      (fun x => by simp)]
    simp only [Fintype.sum_prod_type, swapEquiv_fst, swapEquiv_snd]
  have hR : Matrix.trace (partialTrace X * partialTrace Y) =
      ∑ i : I, ∑ c1 : C, ∑ j : I, ∑ c2 : C,
        X (i, c1) (j, c1) * Y (j, c2) (i, c2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpt : ∀ j : I, (∑ c : C, X (i, c) (j, c)) * (∑ c : C, Y (j, c) (i, c))
        = ∑ c1 : C, ∑ c2 : C, X (i, c1) (j, c1) * Y (j, c2) (i, c2) :=
      fun j => Fintype.sum_mul_sum (fun c => X (i, c) (j, c)) (fun c => Y (j, c) (i, c))
    simp only [hpt]
    exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j c1 => ∑ c2 : C, X (i, c1) (j, c1) * Y (j, c2) (i, c2))
  rw [hL, hR]

omit [Fintype I] [DecidableEq I] [DecidableEq C] in
/-- The partial trace of a product snapshot is the `I`-block scaled by the trace of the
`C`-block. -/
theorem partialTrace_tensorAB (X : Matrix I I ℂ) (U : Matrix C C ℂ) :
    partialTrace (tensorAB X U) = (Matrix.trace U) • X := by
  ext i j
  have hsum : ∑ c : C, X i j * U c c = X i j * Matrix.trace U := by
    simp [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  simp only [partialTrace, tensorAB, Matrix.smul_apply, smul_eq_mul]
  rw [hsum]
  ring

/-- Appendix J, middle display: the contraction of two product snapshots equals the trace
of the product of their `A` blocks times the product of the `B`-block traces. -/
theorem swap_pair_product (X_A Y_A : Matrix I I ℂ) (X_B Y_B : Matrix C C ℂ) :
    Matrix.trace (swapOp (I := I) (C := C) * kron2 (tensorAB X_A X_B) (tensorAB Y_A Y_B)) =
      Matrix.trace (X_A * Y_A) * Matrix.trace X_B * Matrix.trace Y_B := by
  rw [swap_pair_trick, partialTrace_tensorAB, partialTrace_tensorAB]
  have hsmul : (Matrix.trace X_B • X_A) * (Matrix.trace Y_B • Y_A)
      = (Matrix.trace X_B * Matrix.trace Y_B) • (X_A * Y_A) :=
    smul_mul_smul _ _ _ _
  rw [hsmul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Observation IV.4: when the `B`-blocks of the two product snapshots have unit trace, the
`A`-swap contraction of the two-copy matrix equals the trace of the product of the `A`
blocks, so line 6 of Algorithm 3 reduces to the average of local snapshots of
`tr (ρ²_A)`. -/
theorem swap_pair_product_unit_trace (X_A Y_A : Matrix I I ℂ) (X_B Y_B : Matrix C C ℂ)
    (hX : Matrix.trace X_B = 1) (hY : Matrix.trace Y_B = 1) :
    Matrix.trace (swapOp (I := I) (C := C) * kron2 (tensorAB X_A X_B) (tensorAB Y_A Y_B)) =
      Matrix.trace (X_A * Y_A) := by
  rw [swap_pair_product, hX, hY]
  ring

end Qatlib.Papers.BayesSetShad25.BipartiteSwap
