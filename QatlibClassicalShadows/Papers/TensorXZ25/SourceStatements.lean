/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.TensorXZ25.RealTomography

/-!
# Exact source statement for the one-qubit random-XZ base case

Appendix D, Lemma 5 of [TensorXZ25] states that random-XZ measurements determine a real
pure state up to a global sign. This module fixes the exact versioned proposition for the
`k = 1` base case: two real amplitudes with equal squares and equal products agree either
as a pair or as a pair with both signs flipped. The deterministic proof lives in
`Qatlib.Papers.TensorXZ25.RealTomography`.

The registration is a partial-coverage entry. The inductive step over the qubit count and
the tomographic-completeness conclusion of Theorem 1 are separate source obligations and
are not claimed here.

## Main statements

* `OneQubitXzUniqueUpToSign`: Appendix D, Lemma 5 for one qubit.
* `one_qubit_xz_unique_up_to_sign_exact`: the paper proof module establishes it.

## References

* [Teng, Samajdar, Van Kirk, Wilde, Sachdev, Eisert, Sweke and Najafi, 2025][TensorXZ25]
  ([arXiv:2406.00193v4](https://arxiv.org/abs/2406.00193v4))
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.TensorXZ25.SourceStatements

open Qatlib.Papers.TensorXZ25.RealTomography

/-- Appendix D, Lemma 5, base case: equal amplitude squares and equal amplitude products
of two real one-qubit vectors force the vectors to agree up to one global sign. -/
def OneQubitXzUniqueUpToSign : Prop :=
  ∀ (c₀ c₁ d₀ d₁ : ℝ), c₀ ^ 2 = d₀ ^ 2 → c₁ ^ 2 = d₁ ^ 2 → c₀ * c₁ = d₀ * d₁ →
    (c₀ = d₀ ∧ c₁ = d₁) ∨ (c₀ = -d₀ ∧ c₁ = -d₁)

/-- The paper proof module establishes the entire versioned proposition of the one-qubit
base case. -/
theorem one_qubit_xz_unique_up_to_sign_exact : OneQubitXzUniqueUpToSign :=
  fun c₀ c₁ d₀ d₁ hz₀ hz₁ hx => one_qubit_xz_unique_up_to_sign c₀ c₁ d₀ d₁ hz₀ hz₁ hx

end Qatlib.Papers.TensorXZ25.SourceStatements
