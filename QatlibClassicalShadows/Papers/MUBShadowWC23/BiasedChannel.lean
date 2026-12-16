/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MUBShadowWC23.UniformChannel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Biased reconstruction with the full favored basis

The favored basis is measured with a factor of `1 + m` in
[MUBShadowWC23], Appendix A(b). Its contribution is the full trace
pairing sum over outcomes. The projection onto this basis preserves the
trace and the identity. These identities give the inverse in (A14).
-/

namespace Qatlib.Papers.MUBShadowWC23.BiasedChannel

open UniformChannel
open scoped BigOperators
open Matrix

/-- The favored-basis part fixes the identity because all outcomes have trace one. -/
theorem basis_map_one {d : ℕ} (frame : MubProjectors d) (basis : Fin (d + 1)) :
    basisMap frame basis (1 : Operator d) = 1 := by
  simp [basis_map_apply, frame.atomTrace, frame.complete]

/-- Dephasing in the favored basis preserves the actual trace. -/
theorem basis_map_trace {d : ℕ} (frame : MubProjectors d) (basis : Fin (d + 1))
    (input : Operator d) : (basisMap frame basis input).trace = input.trace := by
  rw [basis_map_apply]
  simp only [trace_sum, trace_smul, frame.atomTrace, smul_eq_mul, mul_one]
  rw [← trace_sum, ← Matrix.mul_sum, frame.complete, Matrix.mul_one]

/-- Measuring the favored basis twice acts as measuring it once on the channel output. -/
theorem basis_map_idempotent {d : ℕ} (frame : MubProjectors d) (basis : Fin (d + 1))
    (input : Operator d) :
    basisMap frame basis (basisMap frame basis input) = basisMap frame basis input := by
  rw [basis_map_apply frame basis input]
  simp only [map_sum, map_smul, same_basis_atom]

/-- The weighted channel uses all bases with an additional favored-basis term. -/
noncomputable def biasedChannel {d : ℕ} (frame : MubProjectors d) (basis : Fin (d + 1))
    (bias : ℂ) (input : Operator d) : Operator d :=
  (1 / ((d : ℂ) + 1 + bias)) • (numerator frame input + bias • basisMap frame basis input)

/-- Appendix A's biased inverse uses the sum over the complete favored basis. -/
noncomputable def biasedInverse {d : ℕ} (frame : MubProjectors d) (basis : Fin (d + 1))
    (bias : ℂ) (outcome : Operator d) : Operator d :=
  ((d : ℂ) + 1 + bias) • (outcome - (bias / (1 + bias)) • basisMap frame basis outcome) -
    (outcome.trace / (1 + bias)) • 1

/-- The weighted channel is trace preserving whenever its weight denominator is nonzero. -/
theorem biased_trace {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (basis : Fin (d + 1)) (bias : ℂ) (hweights : (d : ℂ) + 1 + bias ≠ 0)
    (input : Operator d) (coeff : Fin (d + 1) → Fin d → ℂ)
    (expansion : input = ∑ j, ∑ k, coeff j k • frame.atom j k) :
    (biasedChannel frame basis bias input).trace = input.trace := by
  rw [biasedChannel, numerator_expansion frame hd input coeff expansion]
  simp only [trace_smul, trace_add, trace_one, Fintype.card_fin, basis_map_trace, smul_eq_mul]
  field_simp
  ring

/-- Equation (A14) inverts (A13) on each informationally complete expansion. -/
theorem invert_biased {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (basis : Fin (d + 1)) (bias : ℂ)
    (hweights : (d : ℂ) + 1 + bias ≠ 0) (hfavored : 1 + bias ≠ 0)
    (input : Operator d) (coeff : Fin (d + 1) → Fin d → ℂ)
    (expansion : input = ∑ j, ∑ k, coeff j k • frame.atom j k) :
    biasedInverse frame basis bias (biasedChannel frame basis bias input) = input := by
  rw [biasedInverse, biased_trace frame hd basis bias hweights input coeff expansion,
    biasedChannel, numerator_expansion frame hd input coeff expansion]
  simp only [map_smul, map_add, basis_map_one, basis_map_idempotent]
  match_scalars
  all_goals field_simp
  all_goals ring

end Qatlib.Papers.MUBShadowWC23.BiasedChannel
