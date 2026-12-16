/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.FermiShadDyn25.FastCore

/-!
# Exact source statements for the fermionic-adapted shadow paper

[FermiShadDyn25], "Reformulations of correlation functions", Eqs. (9), (12),
(13) and the note after Eq. (13)
([arXiv:2508.03192v2](https://arxiv.org/abs/2508.03192v2)). The statement
records the identities at their fixed paper locators, under the source's
setting: a Hamiltonian `H` (Hermitian), a Pauli string `B` (Hermitian,
`B * B = 1`), and a density matrix `ρ` (Hermitian, unit trace), with the two
outcome branches of nonzero probability.

* Eq. (9): the commutator correlation `tr(ρ[A(t), B])` through the three
  directly measurable rotated states.
* Eq. (12) and Eq. (13): the anti-commutator correlation through the
  conditional output states `ρ₊`, `ρ₋`. The source prints the normalization
  of `ρ±` as division by `C±`; the output states have unit trace under the
  normalization by `C±²` used here, which is the one that makes `C±²` the
  probability of the branch (numerically confirmed against the printed
  denominators; see the module docstring of `FastCore`).
* The note after Eq. (13): the outcome weights `C₊²`, `C₋²` sum to one.

## Main statements

* `FastReformulationIdentities`: the full versioned proposition combining
  Eqs. (9), (12), (13) and the probability note.
* `fast_reformulation_identities_exact`: the paper module establishes the
  entire proposition.

## References

* [Ko et al., 2026][FermiShadDyn25]
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.FermiShadDyn25.SourceStatements

open Qatlib.Papers.FermiShadDyn25.FastCore Qatlib.Foundations.PureStateMath

/-- The reformulation identities of [FermiShadDyn25] at their source locators:
for every Hermitian Hamiltonian `H`, Pauli string `B` (Hermitian with
`B * B = 1`), density matrix `ρ` (Hermitian with unit trace), observable `A`
and time `t`, Eq. (9) expresses the commutator correlation through the three
directly measurable states of the quarter-period rotation circuits, Eq. (12)
and Eq. (13) express the anti-commutator correlation through the conditional
output states `ρ₊` and `ρ₋` (normalized by their nonzero outcome weights
`C₊²`, `C₋²`), and the outcome weights sum to one. -/
def FastReformulationIdentities : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] (H B ρ A : Matrix I I ℂ) (t : ℝ),
    H.IsHermitian → B.IsHermitian → B * B = 1 → ρ.IsHermitian →
    Matrix.trace ρ = 1 → plusWeight B ρ ≠ 0 → minusWeight B ρ ≠ 0 →
    (Matrix.trace (ρ * (heisenbergEvolve H t A * B - B * heisenbergEvolve H t A))
        = -Complex.I * (2 * Matrix.trace (HamiltonianEvolution H t
              * quarterPiRotation B * ρ * quarterPiRotationNeg B
              * HamiltonianEvolution H (-t) * A)
            - Matrix.trace (HamiltonianEvolution H t * ρ
                * HamiltonianEvolution H (-t) * A)
            - Matrix.trace (HamiltonianEvolution H t * B * ρ * B
                * HamiltonianEvolution H (-t) * A)))
    ∧ (Matrix.trace (ρ * (heisenbergEvolve H t A * B + B * heisenbergEvolve H t A))
        = 4 * plusWeight B ρ * Matrix.trace (plusState H B ρ t * A)
          - Matrix.trace (HamiltonianEvolution H t * ρ
              * HamiltonianEvolution H (-t) * A)
          - Matrix.trace (HamiltonianEvolution H t * B * ρ * B
              * HamiltonianEvolution H (-t) * A))
    ∧ (Matrix.trace (ρ * (heisenbergEvolve H t A * B + B * heisenbergEvolve H t A))
        = -4 * minusWeight B ρ * Matrix.trace (minusState H B ρ t * A)
          + Matrix.trace (HamiltonianEvolution H t * ρ
              * HamiltonianEvolution H (-t) * A)
          + Matrix.trace (HamiltonianEvolution H t * B * ρ * B
              * HamiltonianEvolution H (-t) * A))
    ∧ plusWeight B ρ + minusWeight B ρ = 1

set_option maxHeartbeats 2000000 in
/-- The paper proof module establishes the entire versioned proposition:
the reformulation identities of Eqs. (9), (12), (13) and the outcome-weight
note, under the source's hypotheses. The Hermitian hypotheses record the
paper setting; the identities themselves are proved in `FastCore` at their
full algebraic generality. -/
theorem fast_reformulation_identities_exact : FastReformulationIdentities := by
  intro I _instFintype _instDecidableEq H B ρ A t _hH _hBherm hB _hρherm hρ hWp hWm
  exact ⟨commutator_eq_rotation_states H B ρ A t hB,
    anticommutator_eq_plus_state H B ρ A t hWp,
    anticommutator_eq_minus_state H B ρ A t hWm,
    outcome_weights_sum_one B ρ hB hρ⟩

end Qatlib.Papers.FermiShadDyn25.SourceStatements
