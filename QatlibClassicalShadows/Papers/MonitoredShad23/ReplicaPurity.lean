/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MonitoredShad23.ReplicaMoment
public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.PartialSwapEvolution

/-!
# Average purity from the monitored replica moment

The replica swap in equation (19) of
[Ippoliti and Khemani](https://arxiv.org/abs/2307.15011v3)
pairs the second moment with the average trace of squared dual snapshots.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.MonitoredShad23

open Matrix Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CopyEvolution.Discriminate
open scoped BigOperators Kronecker

/-- Tracing a tensor square against register swap gives the trace of the square. -/
theorem replica_swap_trace_square {d : ℕ} (A : Operator d) :
    Matrix.trace (swapRegisterMatrix d * (A ⊗ₖ A)) = Matrix.trace (A * A) := by
  classical
  have entry (x : Fin d × Fin d) :
      (swapRegisterMatrix d * (A ⊗ₖ A)) x x = A x.2 x.1 * A x.1 x.2 := by
    simp only [Matrix.mul_apply, swapRegisterMatrix_apply]
    rw [Fintype.sum_eq_single (Prod.swap x)
      (fun p hp => by rw [ite_eq_right (fun e => hp (by rw [e, Prod.swap_swap])), zero_mul])]
    rw [Prod.swap_swap, ite_eq_left rfl, one_mul]
    rfl
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, entry, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The true register swap has the average dual-snapshot purity as its
pairing with the second moment, including the zero-mass outcomes. -/
theorem replica_moment_average_purity {O : Type*} [Fintype O] {d : ℕ}
    (K : O → Operator d) :
    Matrix.trace (swapRegisterMatrix d * replicaMoment K) =
      ∑ o, recordWeight (K o) • Matrix.trace ((dualSnapshot (K o)).mat * (dualSnapshot (K o)).mat) := by
  rw [replicaMoment, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [Matrix.mul_smul, Matrix.trace_smul, replica_swap_trace_square]

end Qatlib.Papers.MonitoredShad23
