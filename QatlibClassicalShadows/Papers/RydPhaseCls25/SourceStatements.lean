/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.RydPhaseCls25.ShadowModel

/-!
# Exact statement of the per-qubit shadow reconstruction law

Sections II.B and III.A of arXiv:2510.23489v1 turn 500 randomized Pauli-basis
measurements per qubit into a reconstructed density matrix: the per-shot shadow
operators of Eq. (7) are averaged by Eq. (8) into `S`, and Eq. (9) reconstructs
`(S + I)/3`, whose Pauli expectations feed the Eqs. (10)-(13) feature pipeline.  This
module fixes the exact versioned proposition for the ordinary consumer; the
deterministic algebra and the expectation analysis live in
`Qatlib.Papers.RydPhaseCls25.ShadowModel`.

The proposition keeps the source's own scope: a finite observation record of Pauli
axes and outcomes, the uniform-axis Born-outcome measurement model of Eqs. (4)-(6),
and the honest status of the source's `E[rho_hat] = rho` sentence after Eq. (3).
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RydPhaseCls25.ShadowModel

namespace Qatlib.Papers.RydPhaseCls25.SourceStatements

/-- The exact per-qubit classical-shadow reconstruction law of the Rydberg phase
classifier: for every nonempty observation record, the Eq. (9) reconstruction equals
the empirical mean of the observed pure-state projectors and is again a density
operator, the Eq. (10)-(11) Pauli readout of the reconstruction is one third of the
averaged-shadow readout, the expectation of the Eq. (3) estimator is `(rho + I)/3` and
is unbiased only at the maximally mixed state (the `|g>` eigenstate of Eq. (4) is a
counterexample to the source's unbiasedness sentence), and the raw averaged shadow of
Eq. (8) is unbiased for every positive shot count. -/
def ShadowReconstructionLaw : Prop :=
  (∀ (T : ℕ) (_hT : 0 < T) (axis : Fin T → Fin 3) (outcome : Fin T → Bool),
      shadowDensity axis outcome
        = (1 / (T : ℂ)) • ∑ t, PauliProjector (axis t) (outcome t)
      ∧ IsDensityOperator (shadowDensity axis outcome)) ∧
  (∀ (T : ℕ) (_hT : 0 < T) (axis : Fin T → Fin 3) (outcome : Fin T → Bool) (a : Fin 3),
      pauliExpectation a (shadowDensity axis outcome)
        = (1 / 3 : ℝ) * pauliExpectation a (meanShadow axis outcome)) ∧
  (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityOperator ρ →
      expectedShadowDensity ρ = (1 / 3 : ℂ) • (ρ + 1)
      ∧ (expectedShadowDensity ρ = ρ ↔ ρ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
  expectedShadowDensity (PauliProjector 2 true) ≠ PauliProjector 2 true ∧
  (∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ), IsDensityOperator ρ →
      ∀ (T : ℕ) (_hT : 0 < T),
        (1 / (T : ℂ)) • ∑ _t : Fin T, (1 / 3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
          ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a = ρ)

/-- The deterministic reconstruction algebra, the physicality of every reconstruction,
the exact expectation law with its bias characterization, and the unbiasedness of the
raw averaged shadow together establish the entire versioned proposition. -/
theorem shadow_reconstruction_law_exact : ShadowReconstructionLaw :=
  ⟨fun _T hT axis outcome =>
      ⟨shadowDensity_eq_meanProjector hT axis outcome,
        shadowDensity_isDensityOperator hT axis outcome⟩,
    fun _ _ axis outcome a => shadowDensity_pauliExpectation axis outcome a,
    fun ρ hρ =>
      ⟨expectedShadowDensity_eq ρ hρ, expectedShadowDensity_unbiased_iff ρ hρ⟩,
    expectedShadowDensity_ne_pureZ,
    fun ρ hρ T hT => meanShadow_unbiased ρ hρ T hT⟩

end Qatlib.Papers.RydPhaseCls25.SourceStatements
