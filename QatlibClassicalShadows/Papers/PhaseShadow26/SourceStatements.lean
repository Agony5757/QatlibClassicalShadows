/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.PhaseShadow26.LocalTrace

/-!
# Exact statement of the local-operator tensor-product trace law

Equation (9) of the [fixed preprint](https://arxiv.org/abs/2501.17837v2) evaluates
the shadow estimate of a product observable by tracing each single-qubit factor
separately, using `tr (⊗ᵢ Aᵢ) = ∏ᵢ tr Aᵢ`. This module fixes the finite
versioned proposition for the ordinary consumer; the proof lives in
`Qatlib.Papers.PhaseShadow26.LocalTrace`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Papers.PhaseShadow26.LocalTrace

namespace Qatlib.Papers.PhaseShadow26.SourceStatements

/-- The trace of a Kronecker product of two finite complex matrices is the product
of their traces, the algebraic identity used in Eq. (9). -/
def LocalTraceProduct : Prop :=
  ∀ {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ),
    (Matrix.kronecker A B).trace = A.trace * B.trace

/-- The two-factor Kronecker trace identity recursively covers the product of local
operators in Eq. (9). -/
theorem local_trace_product_exact : LocalTraceProduct :=
  fun A B => trace_tensor_product A B

end Qatlib.Papers.PhaseShadow26.SourceStatements
