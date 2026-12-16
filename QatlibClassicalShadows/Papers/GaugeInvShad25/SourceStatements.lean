/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.GaugeInvShad25.DualPairShadow

/-!
# Exact source statements for the gauge-invariant shadow paper

[GaugeInvShad25], Sec. 3.1.4, Eqs. (17)-(23)
([arXiv:2511.02904v2](https://arxiv.org/abs/2511.02904v2)). The statement records the
pair-level content of the Global Dual Pairs classical-shadow protocol at its fixed
paper locator: the averaged pair channel of Eq. (21) in closed form, its diagonal
action on the sixteen two-qubit Pauli strings of Eq. (22) with the paper's
coefficient classification, and the unbiasedness of the shadow estimator built from
the inverse channel of Eq. (23) for every gauge-invariant (parity-preserving) pair
observable.

## Main statements

* `DualPairsShadowLaw`: the full versioned proposition for Eqs. (21)-(23).
* `dual_pairs_shadow_law_exact`: the paper module establishes the entire proposition.

## References

* [Bringewatt et al., 2026][GaugeInvShad25]
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.GaugeInvShad25.SourceStatements

open Qatlib.Papers.GaugeInvShad25.DualPairShadow

/-- The full pair-level law of the Global Dual Pairs shadow protocol of
[GaugeInvShad25], Sec. 3.1.4: the nine-draw axis-averaged pair measurement channel
equals the closed sector form of Eq. (21); it acts diagonally on the sixteen
two-qubit Pauli strings with the coefficients of Eq. (22) (`1` for `II` and `ZZ`,
`1/3` for `IZ`, `ZI` and the four strings with both letters in `{X, Y}`, `0` for the
eight parity-flipping strings); and the estimator built from the Eq. (23) inverse
channel is unbiased for every gauge-invariant (parity-preserving) pair observable,
in expectation over the nine randomizing draws and their Born outcomes. -/
def DualPairsShadowLaw : Prop :=
  (∀ ρ : MSector, dualPairsEnsembleChannel ρ = dualPairsChannel ρ)
  ∧ (∀ i j : Fin 4,
      dualPairsChannel (pairPauliString i j) = pairLetterCoefficient i j • pairPauliString i j)
  ∧ (∀ ρ O : MSector, IsParityPreserving O →
      (1 / 9 : ℂ) • ∑ a, ∑ b,
        Matrix.trace (dualPairsInverse O * pairMeasurementChannel a b ρ)
        = Matrix.trace (O * ρ))

/-- The paper proof module establishes the entire versioned proposition of
Eqs. (21)-(23). -/
theorem dual_pairs_shadow_law_exact : DualPairsShadowLaw :=
  ⟨dual_pairs_channel_eq, fun i j => dual_pairs_channel_pauli_string i j,
    fun ρ O hO => dual_pairs_estimator_unbiased ρ O hO⟩

end Qatlib.Papers.GaugeInvShad25.SourceStatements
