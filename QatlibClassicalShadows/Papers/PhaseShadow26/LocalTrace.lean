/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.PhaseShadow26.LocalTrace

/-- Eq. (9) of arXiv:2501.17837v2 uses the trace of a tensor product of local operators
being the product of their traces, avoiding construction of the global density matrix. -/
theorem trace_tensor_product {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (Matrix.kronecker A B).trace = A.trace * B.trace :=
  Matrix.trace_kronecker A B

end Qatlib.Papers.PhaseShadow26.LocalTrace
