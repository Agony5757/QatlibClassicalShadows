/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments

/-! # Independent-mean confidence budget for locally-biased energies -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.BiasedEnergyBudget

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments
open scoped BigOperators

/-- Independent complete records achieve the paper's `Var / (S ε²)` confidence bound. -/
theorem biased_energy_chebyshev {n m S : ℕ} (beta : Fin n → FinDist (Fin 3))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin m → Fin n → Option (Fin 3)) (c : Fin m → ℝ)
    (h : ∀ j i q, w j i = some q → 0 < (beta i).prob q)
    (hS : 0 < S) (ε : ℝ) (hε : 0 < ε) :
    FinDist.probEvent (L := S) (biasedRecordLaw beta ρ hρ) (fun ω =>
      ε < |FinDist.avg (fun z => biasedEnergyValue beta w c z) ω -
        (Matrix.trace ((∑ j, (c j : ℂ) • tensorPauliWord n (w j)) * ρ)).re|) ≤
      ((∑ j, ∑ l, c j * c l * pairWeight beta (w j) (w l) *
        ((3 : ℝ) ^ unionWeight (w j) (w l) * sparsePauliMoment ρ (w j) (w l))) -
        (Matrix.trace ((∑ j, (c j : ℂ) • tensorPauliWord n (w j)) * ρ)).re ^ 2) /
          (S * ε ^ 2) := by
  have hc := FinDist.chebyshev_avg (biasedRecordLaw beta ρ hρ)
    (biasedEnergyValue beta w c) hS ε hε
  rcases biased_energy_mean_and_variance beta ρ hρ w c h with ⟨hm, hv⟩
  rw [hm, hv] at hc
  exact hc

end Qatlib.Papers.HadfieldShad20.MainResults.BiasedEnergyBudget
