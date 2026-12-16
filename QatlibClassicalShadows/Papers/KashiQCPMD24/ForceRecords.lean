/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics

/-!
# A shared Pauli readout tape for force components at one state

Independent product Pauli settings and Born measurements form one tape for all
Pauli-word force terms of a fixed state. The theorem counts the fresh records
and bounds the simultaneous error at the stated block size.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.KashiQCPMD24.ForceRecords

/-- The finite shared-tape law for Pauli-word force terms at one fixed prepared state. -/
def ForceTapeLaw : Prop :=
  ∀ (n L K nuclei : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (words : Fin (3 * nuclei) → Fin n → Option (Fin 3)) (ε : ℝ)
    (_ : 0 < L) (_ : 0 < K) (_ : 0 < ε)
    (_ : ∀ j, 4 * (3 : ℝ) ^ tensorPauliWeight (words j) ≤ (L : ℝ) * ε ^ 2),
    let p := tensorPauliLaw n ρ hρ
    (∀ ω, tensorPauliFreshResourceCounts n L K ω =
      (K * L, 2 * n * (K * L), n * (K * L), 0)) ∧
    (∑ ω ∈ Finset.univ.filter (fun tape : Fin K → Fin L → (Fin n → Fin 3 × Bool) =>
      ∃ j : Fin (3 * nuclei), ε < |p.medianOfMeans (tensorPauliValue (words j)) tape -
        (Matrix.trace (tensorPauliWord n (words j) * ρ)).re|),
      ∏ k, p.probOf (ω k)) ≤ ((3 * nuclei : ℕ) : ℝ) * 3 ^ (K / 2) / 2 ^ K

/-- All force terms on the same state use the same fresh records; the word-dependent accuracy
budget is checked separately from the physical preparation count. -/
theorem shared_force_tape : ForceTapeLaw := by
  intro n L K nuclei ρ hρ words ε hL hK hε hbudget
  exact ⟨tensorPauliFreshResourceCounts_spec n L K,
    tensor_pauli_many_words_same_record_concentration n L K (3 * nuclei) ρ hρ words ε hL hK hε hbudget⟩

/-- Splitting a fixed snapshot budget into equal blocks leaves the modulus as unused records. -/
theorem complete_group_count (snapshots groups : ℕ) :
    groups * (snapshots / groups) + snapshots % groups = snapshots :=
  by simpa [Nat.add_comm] using Nat.mod_add_div snapshots groups

end Qatlib.Papers.KashiQCPMD24.ForceRecords
