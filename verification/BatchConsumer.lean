module

import QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments
import QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
import QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment
import QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance
import QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
import QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
import QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer
import QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment

namespace BatchConsumer

/-- A common outcome in dimension two already gives the stated centered
variance lower bound when the mean-square condition holds. -/
theorem two_dim_mub_variance (law : FinDist (Fin 6)) (born overlap : Fin 6 → ℝ)
    (prob : ∀ x, law.prob x = born x / 3) (positive : ∀ x, 0 ≤ born x)
    (common : 1 / 4 ≤ (overlap 0) ^ 2 * born 0)
    (meanSq : (law.expect (fun x => 3 * overlap x)) ^ 2 ≤ 1 / 4) :
    1 / 4 ≤ law.variance (fun x => 3 * overlap x) := by
  have result := variance_at_least_linear (d := 2) (w := 1 / 4) law born overlap
    (by norm_num) (by norm_num) (by norm_num; exact prob) positive 0 common
    (by norm_num; exact meanSq)
  norm_num at result ⊢
  exact result

/-- The real-scheme half-trace correction leaves the variance of two
independent marginal scores equal to the sum of their variances. -/
theorem real_scheme_pair_variance (eqLaw compLaw : FinDist Bool)
    (eqScore compScore : Bool → ℝ) (trace : ℝ) :
    (eqLaw.independentPair compLaw).variance (pairedScore eqScore compScore (trace / 2)) =
      eqLaw.variance eqScore + compLaw.variance compScore :=
  paired_score_variance eqLaw compLaw eqScore compScore (trace / 2)

/-- A single fully supported brick gives a positive frame factor. -/
theorem two_wire_frame_positive : 0 < periodicFactor 0 :=
  (periodic_inverse_bounds 0).1

/-- Eq. (10) gives inverse factor five for a single fully supported brick. -/
theorem two_wire_inverse_factor : (periodicFactor 0)⁻¹ = 5 := by
  norm_num [periodicFactor, Qatlib.Papers.BrickShad23.TraceRecurrence.periodicTrace,
    Qatlib.Papers.BrickShad23.TraceRecurrence.periodicAux]

/-- The one-qubit real-phase scheme estimates a single real observable on a complex input. -/
theorem one_qubit_real_confidence
    (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ) (hA : ∀ i j, A j i = A i j)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let m := medianBlockSize (10 * (centered A * centered A).trace) ε
    let r := medianHalfWidth (Fintype.card Unit) δ
    let p := (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ htrace)).independentPair
      (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ htrace))
    medianFailure p (fun _ : Unit => matrixScore A) (fun _ => (ρ * complexify A).trace.re) r m ε ≤ δ :=
  complex_state_confidence ρ hρ htrace (fun _ : Unit => A) (fun _ => hA) hε hδ
    (fun _ => le_rfl)

/-- With one qubit even a complex input yields the same recorded label weights as the phase law. -/
theorem one_qubit_readout_law (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (target : PhaseCoefficients (Fin 1) → Bool) :
    let law := equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)
    (∑ p : Fin 1 → Bool, ∑ seed : PhaseCoefficients (Fin 1) → Bool,
      if foldPhase seed p = target then
        (star (fun z => (readoutAmp seed p z : ℂ)) ⬝ᵥ
          (ρ *ᵥ fun z => (readoutAmp seed p z : ℂ))).re /
          (Fintype.card (PhaseCoefficients (Fin 1) → Bool) : ℝ)
      else 0) = law.prob (liftPhase target false) + law.prob (liftPhase target true) := by
  simp only [readout_prob_complex]
  exact readout_matches_equat (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht) target

/-- The two one-qubit acquisitions give simultaneous confidence for the designated singleton. -/
theorem one_qubit_circuit_confidence
    (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ) (hA : ∀ i j, A j i = A i j)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let m := medianBlockSize (10 * (centered A * centered A).trace) ε
    let r := medianHalfWidth (Fintype.card Unit) δ
    let p := (physicalReadoutLaw ρ hρ htrace).independentPair
      (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ htrace))
    medianFailure p (fun _ : Unit => matrixScore A) (fun _ => (ρ * complexify A).trace.re) r m ε ≤ δ :=
  circuit_confidence ρ hρ htrace (fun _ : Unit => A) (fun _ => hA) hε hδ (fun _ => le_rfl)

/-- On the diagonal, the real third projector moment has the stated word normalization. -/
theorem one_qubit_real_third_diagonal (x : Fin 3 → Fin 1 → Bool) :
    uniformMean (fun s : PhaseCoefficients (Fin 1) → Bool =>
      (∏ i, realPhaseVector (liftPhase s true) (x i)) *
        ∏ i, realPhaseVector (liftPhase s true) (x i)) =
      ((Fintype.card (Fin 1 → Bool) : ℝ) ^ 3)⁻¹ := by
  rw [real_tensor_entry, ite_eq_left ((complex_support_iff x x).mpr rfl).1]

/-- On the diagonal, complex conjugation yields the same normalized third moment. -/
theorem one_qubit_complex_third_diagonal (x : Fin 3 → Fin 1 → Bool) :
    (∑ s : (PhaseCoefficients (Fin 1) → Bool) × (Fin 1 → Bool),
      (∏ k, complexPhaseVector s (x k)) * (∏ k, (starRingEnd ℂ) (complexPhaseVector s (x k)))) /
          (Fintype.card ((PhaseCoefficients (Fin 1) → Bool) × (Fin 1 → Bool)) : ℂ) =
      ((Fintype.card (Fin 1 → Bool) : ℂ) ^ 3)⁻¹ := by
  rw [complex_tensor_entry, ite_eq_left rfl]

/-- The one-qubit ESPOVM label law is read from the evolved matrix diagonals. -/
theorem one_qubit_complex_label_readout
    (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (target : ComplexSeed (Fin 1)) :
    (complexLabelLaw ρ hρ ht).prob target =
      ∑ p : Fin 1 → Bool, ∑ s : ComplexSeed (Fin 1),
        if foldComplex s p = target then
          ((complexCircuit s * ρ * (complexCircuit s)ᴴ) p p).re /
            (Fintype.card (ComplexSeed (Fin 1)) : ℝ)
        else 0 := by
  rw [complex_law_from_circuit]
  simp only [complexReadoutLaw, complex_readout_diagonal]

/-- The real operator moment gives the normalized diagonal on a single qubit. -/
theorem one_qubit_real_operator_diagonal (x : TripleWord (Fin 1)) :
    ((Fintype.card (PhaseCoefficients (Fin 1) → Bool) : ℝ)⁻¹ •
        (∑ s : PhaseCoefficients (Fin 1) → Bool,
          vecMulVec (cubeVector (realPhaseVector (liftPhase s true)))
            (cubeVector (realPhaseVector (liftPhase s true))))) x x =
      ((Fintype.card (Fin 1 → Bool) : ℝ) ^ 3)⁻¹ := by
  rw [real_operator_moment, Matrix.of_apply, ite_eq_left ((complex_support_iff x x).mpr rfl).1]

/-- A single-qubit third tensor projector retains the normalized diagonal entry. -/
theorem one_qubit_complex_operator_diagonal (x : TripleWord (Fin 1)) :
    ((Fintype.card (ComplexSeed (Fin 1)) : ℂ)⁻¹ •
        (∑ s : ComplexSeed (Fin 1),
          vecMulVec (cubeVector (complexPhaseVector s)) (star (cubeVector (complexPhaseVector s))))) x x =
      ((Fintype.card (Fin 1 → Bool) : ℂ) ^ 3)⁻¹ := by
  rw [complex_operator_moment, Matrix.of_apply, ite_eq_left rfl]

#check @paired_median_confidence
#check @paired_variance_centered
#check @QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments.born_score_variance
#check @QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments.mixed_second
#check @QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments.aligned_fidelity_variance
#check @QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer.factor_from_transfer
#check @QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw.weighted_square_mean
#check @QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance.paired_variance_le
#check @QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol.matrix_score_mean
#check @QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol.matrix_variance_le
#check @QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction.normalized_phase_probability
#check @QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction.complex_state_confidence

end BatchConsumer
