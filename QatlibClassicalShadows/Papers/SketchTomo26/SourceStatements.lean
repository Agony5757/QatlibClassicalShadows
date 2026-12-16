/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.SketchTomo26.ObservableError

/-!
# Exact source statement for the Frobenius-to-observable error step

Section 2.1 of [SketchTomo26] ([arXiv:2512.03333v2](https://arxiv.org/abs/2512.03333v2))
argues that the Frobenius-norm convergence of the sketch-tomography output `ρ̃` makes
observable estimates `tr (O ρ̃)` accurate for *every* global observable `O`, local or
not. The quantitative step is the Cauchy–Schwarz inequality in the Hilbert–Schmidt
inner product; it is recorded here as a closed proposition over an arbitrary real inner
product space, with the matrix case obtained by instantiating the space of real matrices
with the Frobenius inner product.

This is partial coverage of the source claim: only the algebraic Cauchy–Schwarz step is
formalized. The non-asymptotic bound `‖ρ - ρ̃‖_F < ε` with probability `1 - δ` at
`B ≥ O(n² log(n/δ) ε⁻²)` classical-shadow samples (Proposition 1), and the tensor-train
perturbation analysis of Appendix D that produces it, are not part of this proposition.

## Main statements

* `ObservableErrorBound`: the Frobenius-to-observable error inequality for all real
  inner product spaces.
* `observable_error_bound_exact`: the source proof module establishes the proposition.

## References

* [Sketch, Tomography, 2026][SketchTomo26]
-/

public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Qatlib.Papers.SketchTomo26.SourceStatements

open Qatlib.Papers.SketchTomo26.ObservableError

universe u

/-- Section 2.1 of the source: for every reconstruction error `ρ̃ - ρ` and every
observable `O`, the Hilbert–Schmidt overlap of `O` with the error is at most
`‖O‖ * ‖ρ̃ - ρ‖`. Instantiating `E` with real matrices under the Frobenius inner
product turns this into the paper's `|tr (O (ρ̃ - ρ))| ≤ ‖O‖_F ‖ρ̃ - ρ‖_F`. -/
def ObservableErrorBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (O ρt ρ : E),
    |⟪O, ρt - ρ⟫_ℝ| ≤ ‖O‖ * ‖ρt - ρ‖

/-- The Frobenius-error module establishes the Cauchy–Schwarz step at the full
real-inner-product-space type. -/
theorem observable_error_bound_exact : ObservableErrorBound :=
  fun O ρt ρ => observable_error_of_frobenius ρt ρ O

end Qatlib.Papers.SketchTomo26.SourceStatements
