/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MUBShadowWC23.UniformChannel

@[expose] public section

/-!
# The squared trace-overlap sum

Appendix B, Proposition 2 of [MUBShadowWC23], evaluates the sum of squares
of the actual trace pairings of a traceless observable. Contracting the
uniform channel formula with that same observable yields the trace of
its square.
-/

namespace Qatlib.Papers.MUBShadowWC23.TraceSquare

open UniformChannel
open scoped BigOperators
open Matrix

/-- The sum in Proposition 2 is the trace of the squared traceless operator. -/
theorem trace_overlap_squares {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (input : Operator d) (traceless : input.trace = 0)
    (coeff : Fin (d + 1) → Fin d → ℂ)
    (expansion : input = ∑ j, ∑ k, coeff j k • frame.atom j k) :
    (∑ j, ∑ k, (input * frame.atom j k).trace ^ 2) = (input * input).trace := by
  have hcontract : (input * numerator frame input).trace =
      ∑ j, ∑ k, (input * frame.atom j k).trace ^ 2 := by
    simp only [numerator, LinearMap.sum_apply, basis_map_apply, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul, pow_two]
  rw [← hcontract, numerator_expansion frame hd input coeff expansion, traceless,
    zero_smul, add_zero]

end Qatlib.Papers.MUBShadowWC23.TraceSquare
