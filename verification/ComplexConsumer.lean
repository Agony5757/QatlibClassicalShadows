module

import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
import QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol

namespace ComplexConsumer

/-- Two Hermitian observables use the same one-qubit paired measurements. -/
theorem two_observables (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (ha : ∀ z, (obs z).IsHermitian)
    {v ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1) (hv : ε ^ 2 ≤ 19 * v)
    (he : ∀ z, (complexCenter (obs z) * complexCenter (obs z)).trace.re ≤ v) :
    let m := medianBlockSize (19 * v) ε
    let r := medianHalfWidth (Fintype.card Bool) δ
    medianFailure (complexPair ρ hρ ht) (fun z => complexScore (obs z))
        (fun z => (ρ * obs z).trace.re) r m ε ≤ δ ∧
      (pairedCopyBudget (Fintype.card Bool) (19 * v) ε δ : ℝ) ≤
        204 * (19 * v / ε ^ 2) * Real.logb 4 (2 * (Fintype.card Bool : ℝ) / δ) :=
  ⟨complex_confidence ρ hρ ht obs ha hε hδ he, paired_budget_rate Fintype.card_pos hε hv hδ hd⟩

end ComplexConsumer
