/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalW1Shad23.PrimalBound

/-!
# Exact source statements for the local quantum W1 primal upper bounds

[LocalW1Shad23], "Classical shadows meet quantum optimal mass transport",
Proposition 2.6 with the proof input Eq. (2.24)
([arXiv:2309.08426v1](https://arxiv.org/abs/2309.08426v1)). The proposition bounds the
primal linear-program value of Eq. (2.14) by the peak of the partial-trace ratios
`‖Tr_{Λ^c} Δ‖₁ / (2 |Λ| c_|Λ|)`: the first inequality of Eq. (2.23) sums the pointwise
peak over the sites, and the second inequality replaces the sum by `n` times the uniform
peak. In the formalization `weight r` represents the ratio `‖Tr_{Λ^c} Δ‖₁ / (2 c_|Λ|)`,
`support r` the region `Λ`, and `peak q` the maximum of `weight r / |Λ|` over the regions
containing `q`.

## Main statements

* `SumPeakBound`: the first inequality of Eq. (2.23), the summed non-uniform peak bound.
* `CardPeakBound`: the second inequality of Eq. (2.23), the uniform peak `n * C` bound.
* `sum_peak_bound_exact`: the paper module establishes the summed peak bound.
* `card_peak_bound_exact`: the paper module establishes the uniform peak bound.

## References

* [De Palma et al., 2023][LocalW1Shad23]
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.LocalW1Shad23.SourceStatements

open Qatlib.Papers.LocalW1Shad23.PrimalBound

/-- The first inequality of Eq. (2.23) in Proposition 2.6, at the Eq. (2.14) primal value:
for every finite region system with nonempty supports, every nonnegative weight function
and every pointwise peak dominating the averaged weight `weight r / |support r|` on each
support, the primal value is at most the sum of the peak over the sites. This is the
bound obtained by feeding the Eq. (2.24) peak assignment into the primal program. -/
def SumPeakBound : Prop :=
  ∀ {Q R : Type*} [Fintype Q] [Fintype R] (support : R → Finset Q) (weight : R → ℝ)
    (peak : Q → ℝ), 0 ≤ peak → (∀ r, (support r).Nonempty) →
    (∀ r q, q ∈ support r → weight r / (support r).card ≤ peak q) →
    primalValue support weight ≤ ∑ q, peak q

/-- The second inequality of Eq. (2.23) in Proposition 2.6: when the averaged weight
`weight r / |support r|` is bounded by a uniform constant `C` on every support, the sum
of the pointwise peaks is at most the number of sites times `C`, so the primal value is
bounded by `n * C`. -/
def CardPeakBound : Prop :=
  ∀ {Q R : Type*} [Fintype Q] [Fintype R] (support : R → Finset Q) (weight : R → ℝ)
    (C : ℝ), 0 ≤ C → (∀ r, (support r).Nonempty) →
    (∀ r q, q ∈ support r → weight r / (support r).card ≤ C) →
    primalValue support weight ≤ (Fintype.card Q : ℝ) * C

/-- The paper proof module establishes the first inequality of Eq. (2.23): the peak
assignment of Eq. (2.24) is a nonnegative feasible solution of the Eq. (2.14) primal
program, so the primal value is at most the sum of the peaks. -/
theorem sum_peak_bound_exact : SumPeakBound := by
  intro Q R _ _ support weight peak hpeak hsupport hratio
  exact primal_le_sum_peak support weight peak hpeak hsupport hratio

/-- The paper proof module establishes the second inequality of Eq. (2.23): a uniform
peak `C` summed over the `n` sites gives the `n * C` bound. -/
theorem card_peak_bound_exact : CardPeakBound := by
  intro Q R _ _ support weight C hC hsupport hratio
  exact primal_le_card_peak support weight C hC hsupport hratio

end Qatlib.Papers.LocalW1Shad23.SourceStatements
