/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MonitoredShad23.ShadowChannel
import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorRegisters

/-!
# Two-replica formula for the monitored shadow channel

The two-replica state given by equation (18) in
[Ippoliti and Khemani](https://arxiv.org/abs/2307.15011v3)
recovers the actual shadow output through the right partial trace in
equation (17). All sums are over the finite trajectory records.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.MonitoredShad23

open Matrix Qatlib
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Kronecker RealInnerProductSpace

variable {O : Type*} [Fintype O] {d : ℕ}

/-- Equation (18): the second moment of the dual ensemble on the two replicas. -/
def replicaMoment (K : O → Operator d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ o, recordWeight (K o) • ((dualSnapshot (K o)).mat ⊗ₖ (dualSnapshot (K o)).mat)

private theorem traceRight_kronecker_complex {R S : Type*} [Fintype S]
    (A : Matrix R R ℂ) (B : Matrix S S ℂ) :
    Matrix.traceRight (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp [Matrix.traceRight, Matrix.trace, Finset.mul_sum, mul_comm]

private theorem traceRight_sum_complex
    (parts : O → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix.traceRight (∑ o, parts o) = ∑ o, Matrix.traceRight (parts o) := by
  ext i j
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Partial tracing one term of the second moment produces its trace pairing
times the snapshot on the replica that remains. -/
theorem replica_term_trace (S A : HermitianMat (Fin d) ℂ) :
    Matrix.traceRight (((1 : Operator d) ⊗ₖ A.mat) * (S.mat ⊗ₖ S.mat)) =
      ⟪S, A⟫ • S.mat := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, traceRight_kronecker_complex, Matrix.trace_mul_comm,
    ← HermitianMat.inner_eq_trace_mul (R := ℝ) S A]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- The actual finite measure-and-prepare output equals the right partial trace
of the measured operator against the two-replica moment, as in equation (17). -/
theorem dual_shadow_eq_partial_trace (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1)
    (hd : d ≠ 0) (A : HermitianMat (Fin d) ℂ) :
    (dualShadow K complete A).mat =
      (d : ℝ) • Matrix.traceRight (((1 : Operator d) ⊗ₖ A.mat) * replicaMoment K) := by
  rw [dual_shadow_eq_moment K complete hd A, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
    replicaMoment, Matrix.mul_sum, traceRight_sum_complex]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [Matrix.mul_smul, Matrix.traceRight_smul, replica_term_trace, HermitianMat.mat_smul, smul_smul]

end Qatlib.Papers.MonitoredShad23
