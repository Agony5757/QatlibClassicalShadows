/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp

/-!
# Residue and pole cancellation for the SAC discrepancy

Equation (2) of arXiv:2511.02912v6 defines the discrepancy
`D_α(z) = S_z(ρ)/(z - 1) - α/(z - 1)` on the `z` plane. Multiplying by
`z - 1` isolates the residue `S(1) - α` of the simple pole at the von
Neumann point `z = 1`; when `α = S(1)` the pole is cancelled and the
remaining quotient tends to the derivative.

Both limits are taken in the punctured neighbourhood `𝓝[≠] 1`. This is
the standard convention for a residue: the expression is not defined at
`z = 1`, and with Lean's total division it evaluates to `0` there. A
limit along the full neighbourhood `𝓝 1` would therefore force the value
at `z = 1` to equal the residue or the derivative, which fails for
generic `S` (for example `S = 0`, `α = 1` for the residue, and `S = id`
for the derivative).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.StabAnalytic26.PoleResidue

open Filter Topology

/-- Eq. (2) of arXiv:2511.02912v6: multiplication by `z - 1` isolates the residue
`S(1) - α` of the SAC discrepancy at the von Neumann point, as a punctured limit. -/
theorem renyi_residue (S : ℂ → ℂ) (α : ℂ) (hS : ContinuousAt S 1) :
    Tendsto (fun z => (z - 1) * (S z / (z - 1) - α / (z - 1)))
      (𝓝[≠] 1) (𝓝 (S 1 - α)) := by
  have hEq : (fun z : ℂ => (z - 1) * (S z / (z - 1) - α / (z - 1)))
      =ᶠ[𝓝[≠] (1 : ℂ)] (fun z => S z - α) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hz']
  exact Tendsto.congr' hEq.symm ((hS.tendsto.sub_const α).mono_left nhdsWithin_le_nhds)

/-- When `α = S(1)`, the same discrepancy has the removable-singularity limit
given by the derivative, which is the pole-cancellation criterion used by SAC. -/
theorem renyi_pole_cancel (S : ℂ → ℂ) (hS : DifferentiableAt ℂ S 1) :
    Tendsto (fun z => (S z - S 1) / (z - 1)) (𝓝[≠] 1) (𝓝 (deriv S 1)) :=
  Tendsto.congr (fun z => slope_def_field S 1 z) hS.hasDerivAt.tendsto_slope

end Qatlib.Papers.StabAnalytic26.PoleResidue
