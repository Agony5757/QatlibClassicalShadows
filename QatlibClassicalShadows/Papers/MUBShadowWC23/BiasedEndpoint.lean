/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite bias at the single-support endpoint

[MUBShadowWC23], Theorem 2, compares a finite biased ensemble with
the choice of setting prescribed for a sparse rank-one observable.
When the support has one element that setting has prescribed
probability one. The original estimator then has a direct fixed-basis
implementation by recording whether the specified outcome occurs.
-/

namespace Qatlib.Papers.MUBShadowWC23.BiasedEndpoint

/-- The probability assigned to the favored basis in the source's family. -/
noncomputable def favoredMass (dimension bias : ℝ) : ℝ :=
  (1 + bias) / (dimension + 1 + bias)

/-- Any finite full-support choice assigns strictly less than unit mass to one basis. -/
theorem favored_mass_lt_one {dimension bias : ℝ} (hd : 0 < dimension) (hb : -1 < bias) :
    favoredMass dimension bias < 1 := by
  have positive : 0 < dimension + 1 + bias := by linarith
  exact (div_lt_one positive).2 (by linarith)

/-- The prescribed probability at support one lies at the boundary of the sampling family. -/
theorem support_one_no_finite_bias {dimension : ℝ} (hd : 0 < dimension) :
    ¬ ∃ bias : ℝ, -1 < bias ∧ favoredMass dimension bias = 1 := by
  rintro ⟨bias, hb, heq⟩
  exact (ne_of_lt (favored_mass_lt_one hd hb)) heq

/-- The indicator for the one specified outcome has actual Born mean and bounded variance. -/
theorem fixed_basis_indicator_variance {p : ℝ} (hp : 0 ≤ p) (hone : p ≤ 1) :
    let mean := p * 1 + (1 - p) * 0
    let second := p * (1 : ℝ)^2 + (1 - p) * (0 : ℝ)^2
    mean = p ∧ 0 ≤ second - mean ^ 2 ∧ second - mean ^ 2 ≤ 1 / 4 := by
  simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨trivial, ?_, ?_⟩
  · nlinarith [mul_nonneg hp (sub_nonneg.mpr hone)]
  · nlinarith [sq_nonneg (p - 1 / 2)]

end Qatlib.Papers.MUBShadowWC23.BiasedEndpoint
