/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Union bound and the `p = 1` norm comparison

Two elementary bounds used in [InstOptShad26]
([arXiv:2602.04952v3](https://arxiv.org/abs/2602.04952v3)):

* Corollary 2.5, PDF p. 10 (printed p. 8), converts a per-observable failure probability into
  a simultaneous one by applying the union bound over the `m` observables. Only that
  union-bound step is recorded here; the corollary's sample-complexity equivalence
  itself is not formalized.
* Section 10, Eq. (10.24), PDF p. 62 (printed p. 60), bounds `‖θ‖₂²` on the unit `ℓ¹` sphere by
  one. Only the `p = 1` case is recorded; the `p ∈ [2, ∞]` branch with its
  `(d - 1)^(1 - 2/p)` factor and the dimension-dependent argument around it are not
  formalized.

## Main statements

* `oblivious_union_bound`: subadditivity of a measure over a finite index set.
* `l2_sq_le_l1_sq`: the squared `ℓ²` norm is at most the square of the `ℓ¹` norm.

## References

* [Chen, Gong, Zhou, 2026][InstOptShad26]
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.InstOptShad26.ErrorBounds

open MeasureTheory

/-- Corollary 2.5 of arXiv:2602.04952v3 uses this union bound when an oblivious
single-observable protocol is applied to each of finitely many observables in turn. -/
theorem oblivious_union_bound {Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Fin m → Set Ω) :
    μ (⋃ i, E i) ≤ ∑ i, μ (E i) :=
  measure_iUnion_fintype_le μ E

/-- Section 10, Eq. (10.24), `p = 1`: on the unit `ℓ¹` sphere the squared
`ℓ²` norm is at most one; this unnormalized form is the same finite-dimensional bound. -/
theorem l2_sq_le_l1_sq {m : ℕ} (x : Fin m → ℝ) :
    ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  calc
    ∑ i, x i ^ 2 = ∑ i, |x i| * |x i| :=
      Finset.sum_congr rfl fun i _ => by rw [sq, abs_mul_abs_self]
    _ ≤ ∑ i, ∑ j, |x i| * |x j| := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hterm : ∀ j, 0 ≤ |x i| * |x j| :=
        fun j => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      calc
        |x i| * |x i| = (fun j => |x i| * |x j|) i := rfl
        _ ≤ ∑ j, |x i| * |x j| :=
          Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)

end Qatlib.Papers.InstOptShad26.ErrorBounds
