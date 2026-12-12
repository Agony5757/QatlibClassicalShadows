module

import QatlibClassicalShadows.Papers.EquatStabSh25.UniformDiagonal
import QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
import QatlibClassicalShadows.Papers.EquatStabSh25.TargetOverlap

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Matrix Finset
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.UniformDiagonal
open QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
open QatlibClassicalShadows.Papers.EquatStabSh25.TargetOverlap

namespace ReadoutErrorConsumer

/-- Single-copy complex equatorial simultaneous confidence and halved copy budget
for a family of two-qubit constant-diagonal pure state projectors. -/
theorem two_qubit_uniform_single_copy (ρ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (states : Bool → (Fin 2 → Bool) → ℂ)
    (hmag : ∀ z w, ‖states z w‖ ^ 2 = (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1) (hv : ε ^ 2 ≤ 19 * energy)
    (he : ∀ z, (complexCenter (vecMulVec (states z) (star (states z))) *
      complexCenter (vecMulVec (states z) (star (states z)))).trace.re ≤ energy) :
    let obs := fun z => vecMulVec (states z) (star (states z))
    let m := medianBlockSize (19 * energy) ε
    let r := medianHalfWidth (Fintype.card Bool) δ
    medianFailure (complexLabelLaw ρ hρ ht)
        (fun z => oneScore (obs z) (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹)
        (fun z => (ρ * obs z).trace.re) r m ε ≤ δ ∧
      (medianShotBudget (Fintype.card Bool) (19 * energy) ε δ : ℝ) ≤
        102 * (19 * energy / ε ^ 2) * Real.logb 4 (2 * (Fintype.card Bool : ℝ) / δ) :=
  ⟨one_copy_confidence ρ hρ ht (fun z => vecMulVec (states z) (star (states z)))
      (fun z => (uniform_amplitude_diagonal (states z) (hmag z)).1)
      (fun _ => (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹)
      (fun z => (uniform_amplitude_diagonal (states z) (hmag z)).2.2) hε hδ he,
    one_copy_budget_rate Fintype.card_pos hε hv hδ hd⟩

/-- Single-copy real equatorial simultaneous confidence for constant-diagonal symmetric observables. -/
theorem two_qubit_real_single_copy (ρ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Bool → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ)
    (hsym : ∀ z i j, obs z j i = obs z i j)
    (d : Bool → ℝ) (hd : ∀ z i, obs z i i = d z)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (he : ∀ z, (centered (obs z) * centered (obs z)).trace ≤ energy) :
    let m := medianBlockSize (10 * energy) ε
    let r := medianHalfWidth (Fintype.card Bool) δ
    medianFailure (physicalReadoutLaw ρ hρ ht) (fun z => oneRealScore (obs z) (d z))
      (fun z => (ρ * complexify (obs z)).trace.re) r m ε ≤ δ :=
  one_real_confidence ρ hρ ht obs hsym d hd hε hδ he

/-- On three qubits, flipping two readout bits leaves the GHZ RESPOVM score invariant. -/
theorem ghz_three_qubit_double_flip (s : PhaseCoefficients (Fin 3) → Bool)
    (p q : Fin 3 → Bool) :
    let e : Fin 3 → Bool := ![true, true, false]
    matrixScore (ghzProjector (Fin 3)) (liftPhase (foldPhase s (flipped p e)) true, q) =
      matrixScore (ghzProjector (Fin 3)) (liftPhase (foldPhase s p) true, q) := by
  refine ghz_even_score s p ![true, true, false] q ?_
  have hcard : (univ.filter fun i : Fin 3 => (![true, true, false] : Fin 3 → Bool) i = true).card = 2 := by
    decide
  rw [hcard]
  exact even_two

/-- On three qubits, flipping all readout bits preserves the W-state RESPOVM score of Eq. (23). -/
theorem w_three_qubit_all_flip (s : PhaseCoefficients (Fin 3) → Bool)
    (p q : Fin 3 → Bool) :
    matrixScore (wProjector (Fin 3)) (liftPhase (foldPhase s (flipped p (fun _ => true))) true, q) =
      matrixScore (wProjector (Fin 3)) (liftPhase (foldPhase s p) true, q) := by
  rw [w_flip_score, w_score]
  have hsum :
      (∑ i : Fin 3, (if (true : Bool) then (-1 : ℝ) else 1) *
          Qatlib.Foundations.BooleanFourier.CubeExpansion.boolSign (foldPhase s p (.inl i))) =
        -(∑ i : Fin 3, Qatlib.Foundations.BooleanFourier.CubeExpansion.boolSign (foldPhase s p (.inl i))) := by
    simp [Finset.sum_neg_distrib]
  rw [hsum, neg_sq]

/-- On one qubit with target `(|0⟩ + i|1⟩) / √2`, the projector score disagrees with printed Eq. (21). -/
theorem eq21_counterexample_discrepancy :
    let v := complexPhaseVector plusISeed
    let ρ := vecMulVec v (star v)
    complexReadoutProb ρ plusISeed (fun _ => false) = 1 ∧
      phaseScore ρ plusISeed ≠ Complex.normSq (v ⬝ᵥ complexPhase plusISeed) := by
  have h := plus_i_scores
  refine ⟨h.2.2.1, ?_⟩
  rw [h.2.2.2.1, h.2.2.2.2]
  norm_num

end ReadoutErrorConsumer
