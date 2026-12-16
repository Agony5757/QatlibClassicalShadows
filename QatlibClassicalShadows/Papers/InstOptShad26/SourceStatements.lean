/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.InstOptShad26.ErrorBounds

/-!
# Exact source statements for the union-bound and norm-comparison steps

[InstOptShad26], Corollary 2.5, PDF p. 10 (printed p. 8)
([arXiv:2602.04952v3](https://arxiv.org/abs/2602.04952v3)): the paper argues that
estimating each of `m` observables one by one turns a per-observable failure
probability into `O(log (m/δ))` by the union bound. The source obligation recorded
here is exactly the union-bound inequality over a finite family of events.

[InstOptShad26], Section 10, Eq. (10.24), PDF p. 62 (printed p. 60): on the unit `ℓ¹` sphere
the squared `ℓ²` norm is bounded by one. The source obligation recorded here is the
unnormalized finite-dimensional form of that `p = 1` branch.

Both obligations are partial coverage of their claims: the union bound is one step of
the Corollary 2.5 equivalence argument, and the norm comparison is the `p = 1` branch
of Eq. (10.24). The sample-complexity equivalence, the `p ∈ [2, ∞]` branch, and the
Fisher-information main theorem are outside this module.

## Main statements

* `ObliviousUnionBound`: the finite-family union bound used in Corollary 2.5.
* `oblivious_union_bound_exact`: the paper proof module establishes the full bound.
* `L2SqLeL1Sq`: the `p = 1` branch of Eq. (10.24).
* `l2_sq_le_l1_sq_exact`: the paper proof module establishes the full bound.

## References

* [Chen, Gong, Zhou, 2026][InstOptShad26]
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.InstOptShad26.SourceStatements

open MeasureTheory
open Qatlib.Papers.InstOptShad26.ErrorBounds

universe u

/-- Corollary 2.5 of the source: for every finite family of events, the measure of
their union is at most the sum of their measures, which is the union-bound step that
converts `log (1/δ)` into `log (m/δ)` for `m` observables. -/
def ObliviousUnionBound : Prop :=
  ∀ {Ω : Type u} {m : ℕ} [MeasurableSpace Ω] (μ : Measure Ω) (E : Fin m → Set Ω),
    μ (⋃ i, E i) ≤ ∑ i, μ (E i)

/-- Eq. (10.24), `p = 1`, of the source: the squared `ℓ²` norm of a finite real
vector is at most the square of its `ℓ¹` norm, which is the bound `max ‖θ‖₂² ≤ 1` on
the unit `ℓ¹` sphere. -/
def L2SqLeL1Sq : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2

/-- The paper proof module establishes the union bound of Corollary 2.5 at the full
finite-family type. -/
theorem oblivious_union_bound_exact : ObliviousUnionBound :=
  fun μ E => oblivious_union_bound μ E

/-- The paper proof module establishes the `p = 1` norm comparison of Eq. (10.24) at
the full finite-vector type. -/
theorem l2_sq_le_l1_sq_exact : L2SqLeL1Sq :=
  fun x => l2_sq_le_l1_sq x

end Qatlib.Papers.InstOptShad26.SourceStatements
