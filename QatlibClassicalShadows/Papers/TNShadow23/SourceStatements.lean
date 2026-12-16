/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics

/-!
# The depth-zero limit of the locally scrambled shadow moments

At depth zero the local measurement is the physical product Pauli law.
Its first and second moments and centered variance apply to an arbitrary
input density operator and Pauli word.
-/

public section

set_option autoImplicit false

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.TNShadow23.SourceStatements

/-- The physical product Pauli law at depth zero gives the exact first and second moments. -/
def DepthZero : Prop :=
  ∀ (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin n → Option (Fin 3)),
    (tensorPauliLaw n ρ hρ).expect (tensorPauliValue w) =
      (Matrix.trace (tensorPauliWord n w * ρ)).re ∧
    (tensorPauliLaw n ρ hρ).expect (fun o => (tensorPauliValue w o) ^ 2) =
      (3 : ℝ) ^ tensorPauliWeight w ∧
    (tensorPauliLaw n ρ hρ).variance (tensorPauliValue w) =
      (3 : ℝ) ^ tensorPauliWeight w - (Matrix.trace (tensorPauliWord n w * ρ)).re ^ 2

/-- At depth zero the unbiasedness, second moment, and centered variance come from the same Born law. -/
theorem depth_zero : DepthZero := fun n ρ hρ w =>
  (tensor_pauli_word_exact_moments n ρ hρ w).2

end Qatlib.Papers.TNShadow23.SourceStatements
