/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowChange26.BettingIncrement

/-!
# Exact statements of the Eq. (24) betting-increment laws

Section 3.3 of arXiv:2602.11846v1 fixes the one-step capital multiplier
`Lt = 1 + λt ôt` of Eq. (24) together with the betting range
`Λ = (-u⁻¹, -l⁻¹)` for an estimate `ôt` confined to `[l, u]`. This module
fixes the two versioned propositions for the ordinary consumer: the unit
expectation of the increment under a zero-mean (pre-change) estimate, and
the nonnegativity of every increment over the betting range. Both laws
enter the proof of Theorem 1 (ARL control, Sec. 3.4.1 and Appendix C);
the accumulation (25)-(27), the stopping rule and the ARL bound (30) are
not formalized. The proofs live in
`Qatlib.Papers.ShadowChange26.BettingIncrement`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open Qatlib.Papers.ShadowChange26.BettingIncrement

namespace Qatlib.Papers.ShadowChange26.SourceStatements

/-- Eq. (24) under a zero-mean pre-change estimate: the one-step capital
increment `1 + λ ô` of any bet size `λ` has expectation one under a
probability law. -/
def CapitalIncrementMean : Prop :=
  ∀ {Ω : Type*} [MeasureSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (lam : ℝ)
    (o : Ω → ℝ), Integrable o μ → ∫ x, o x ∂μ = 0 → ∫ x, 1 + lam * o x ∂μ = 1

/-- Eq. (24) over the betting range `Λ = (-u⁻¹, -l⁻¹)`: every one-step
capital increment `1 + λ ô` is nonnegative whenever the estimate is
confined to `[l, u]` with `l < 0 < u`. -/
def CapitalIncrementNonneg : Prop :=
  ∀ {lam o l u : ℝ}, l < 0 → 0 < u → -1 / u < lam → lam < -1 / l → l ≤ o → o ≤ u →
    0 ≤ 1 + lam * o

/-- The expected one-step capital increment of Eq. (24) is exactly one for a
zero-mean estimate under a probability law. -/
theorem capital_increment_mean_exact : CapitalIncrementMean :=
  fun μ _ lam o ho hmean => capital_increment_mean μ lam o ho hmean

/-- Every one-step capital increment of Eq. (24) is nonnegative over the
betting range `Λ = (-u⁻¹, -l⁻¹)`. -/
theorem capital_increment_nonneg_exact : CapitalIncrementNonneg :=
  fun hl hu hlamlower hlamupper hol hou =>
    capital_increment_nonneg hl hu hlamlower hlamupper hol hou

end Qatlib.Papers.ShadowChange26.SourceStatements
