/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base case of the random-XZ completeness lemma

Appendix D, Lemma 5 of [TensorXZ25] shows by induction on the qubit count that random-XZ
measurements determine a real pure state up to a global sign. The `k = 1` base case is the
two-amplitude sign-recovery statement below: the squared moduli of the two
computational-basis amplitudes are the `Z`-basis probabilities, and their product is the
`X` expectation value, so those values recover the relative sign of the amplitudes.

This module formalizes only the base case. The multi-qubit induction step and the
tomographic-completeness statement of Theorem 1 are not covered here.

## Main statements

* `one_qubit_xz_unique_up_to_sign`: Appendix D, Lemma 5 for one qubit.

## References

* [Teng, Samajdar, Van Kirk, Wilde, Sachdev, Eisert, Sweke and Najafi, 2025][TensorXZ25]
  ([arXiv:2406.00193v4](https://arxiv.org/abs/2406.00193v4))
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.TensorXZ25.RealTomography

/-- Appendix D, Lemma 5, base case of arXiv:2406.00193v4: equal computational-basis
amplitude squares and equal `X`-expectation products determine two real one-qubit vectors
up to one global sign. A vanishing amplitude leaves the sign of the other amplitude free,
and both disjuncts still describe the resulting pair. -/
theorem one_qubit_xz_unique_up_to_sign (c₀ c₁ d₀ d₁ : ℝ)
    (hz₀ : c₀ ^ 2 = d₀ ^ 2) (hz₁ : c₁ ^ 2 = d₁ ^ 2)
    (hx : c₀ * c₁ = d₀ * d₁) :
    (c₀ = d₀ ∧ c₁ = d₁) ∨ (c₀ = -d₀ ∧ c₁ = -d₁) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz₀ with h₀ | h₀
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz₁ with h₁ | h₁
    · exact Or.inl ⟨h₀, h₁⟩
    · have hzero : d₀ * d₁ = 0 := by
        rw [h₀, h₁] at hx
        nlinarith
      rcases mul_eq_zero.mp hzero with hd0 | hd1
      · exact Or.inr ⟨by rw [h₀, hd0]; ring, h₁⟩
      · exact Or.inl ⟨h₀, by rw [h₁, hd1]; ring⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz₁ with h₁ | h₁
    · have hzero : d₀ * d₁ = 0 := by
        rw [h₀, h₁] at hx
        nlinarith
      rcases mul_eq_zero.mp hzero with hd0 | hd1
      · exact Or.inl ⟨by rw [h₀, hd0]; ring, h₁⟩
      · exact Or.inr ⟨h₀, by rw [h₁, hd1]; ring⟩
    · exact Or.inr ⟨h₀, h₁⟩

end Qatlib.Papers.TensorXZ25.RealTomography
