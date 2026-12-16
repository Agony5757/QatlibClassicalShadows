/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics

/-! # Local qubit shadow norms for Pauli words

The local reconstruction in Eq. (4) of [the fixed
preprint](https://arxiv.org/abs/2410.13572v2) specializes to the physical product
Pauli record at qubit dimension. Proposition 1's squared norm in Eq. (5) is
then the same second moment at every prepared density state. -/

@[expose] public section

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.MagicShadows25.LocalQubitNorm

/-- The qubit specialization of the local word norm uses the physical Born tape and the
source's product inverse snapshots. The second moment is independent of the input state. -/
def QubitWordLaw : Prop :=
  ∀ (n m : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin n → Option (Fin 3)), tensorPauliWeight w = m →
    (∀ o, tensorPauliValue w o =
      (Matrix.trace (tensorPauliWord n w * tensorPauliSnapshot n o)).re) ∧
    (tensorPauliLaw n ρ hρ).expect (tensorPauliValue w) =
      (Matrix.trace (tensorPauliWord n w * ρ)).re ∧
    (tensorPauliLaw n ρ hρ).expect (fun o => (tensorPauliValue w o) ^ 2) = (3 : ℝ) ^ m

/-- The tensor Pauli Born law gives Eq. (5) at local dimension two for every support size. -/
theorem qubit_word_squared_norm : QubitWordLaw := by
  intro n m ρ hρ w hw
  obtain ⟨score, mean, second, -⟩ := tensor_pauli_word_exact_moments n ρ hρ w
  rw [hw] at second
  exact ⟨score, mean, second⟩

end Qatlib.Papers.MagicShadows25.LocalQubitNorm
