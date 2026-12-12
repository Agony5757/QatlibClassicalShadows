module

public import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
import Mathlib.Tactic.Ring

/-! # Two-copy real equatorial circuit confidence

A classical fair bit recovers the lifted equatorial law used in the
moment argument. The score ignores this bit. The other copy supplies
the independent computational-basis outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction

namespace QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Appending an independent fair classical bit gives exactly each lifted seed mass. -/
theorem readout_fair_bit_mass (ρ : Matrix (I → Bool) (I → Bool) ℝ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (s : PhaseTerm I → Bool) :
    (∑ p : I → Bool, ∑ setting : PhaseCoefficients I → Bool,
      if foldPhase setting p = (liftPhaseEquiv I s).2 then
        readoutProb ρ setting p / (Fintype.card (PhaseCoefficients I → Bool) : ℝ) else 0) / 2 =
      (equatLaw ρ hρ ht).prob s := by
  rw [fold_born_mass]
  let target := (liftPhaseEquiv I s).2
  let b := (liftPhaseEquiv I s).1
  have hs : liftPhase target b = s := (liftPhaseEquiv I).symm_apply_apply s
  rw [← hs]
  change quad ρ (phaseBits (liftPhase target true)) / (Fintype.card (PhaseCoefficients I → Bool) : ℝ) / 2 =
    quad ρ (phaseBits (liftPhase target b)) / (Fintype.card (PhaseTerm I → Bool) : ℝ)
  rw [quad_global_sign ρ target b, lifted_card, Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm 2]

/-- The phase-moment score is unchanged by the independent fair classical bit. -/
theorem score_common_sign (A : Matrix (I → Bool) (I → Bool) ℝ)
    (target : PhaseCoefficients I → Bool) (b : Bool) (p : I → Bool) :
    matrixScore A (liftPhase target b, p) = matrixScore A (liftPhase target true, p) := by
  simp only [matrixScore, pairedScore, quad_global_sign]

/-- The measured and folded real readout with a classical fair bit. -/
def physicalReadoutLaw (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) : FinDist (PhaseTerm I → Bool) where
  prob s := (∑ p : I → Bool, ∑ setting : PhaseCoefficients I → Bool,
    if foldPhase setting p = (liftPhaseEquiv I s).2 then
      (star (fun z => (readoutAmp setting p z : ℂ)) ⬝ᵥ
        (ρ *ᵥ fun z => (readoutAmp setting p z : ℂ))).re /
        (Fintype.card (PhaseCoefficients I → Bool) : ℝ) else 0) / 2
  nonneg s := by
    simp only [readout_prob_complex, readout_fair_bit_mass (realPart ρ) (real_part_psd ρ hρ)
      (real_part_trace ρ ht)]
    exact (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).nonneg s
  sum_one := by
    simp only [readout_prob_complex, readout_fair_bit_mass (realPart ρ) (real_part_psd ρ hρ)
      (real_part_trace ρ ht)]
    exact (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).sum_one

/-- The real circuit's fair-bit labeling realizes the law used by the phase moments. -/
theorem physical_readout_eq (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    physicalReadoutLaw ρ hρ ht = equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht) := by
  have h : (physicalReadoutLaw ρ hρ ht).prob =
      (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).prob := by
    funext s
    simp only [physicalReadoutLaw, readout_prob_complex]
    exact readout_fair_bit_mass (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht) s
  revert h
  cases physicalReadoutLaw ρ hρ ht
  cases equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)
  intro h
  cases h
  rfl

/-- The real equatorial readout and a separate computational readout on independent
copies satisfy the simultaneous median error bound for real symmetric observables. -/
theorem circuit_confidence {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℝ) (hsym : ∀ z i j, obs z j i = obs z i j)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (henergy : ∀ z, (centered (obs z) * centered (obs z)).trace ≤ energy) :
    let m := medianBlockSize (10 * energy) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    let p := (physicalReadoutLaw ρ hρ ht).independentPair
      (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht))
    medianFailure p (fun z => matrixScore (obs z)) (fun z => (ρ * complexify (obs z)).trace.re) r m ε ≤ δ := by
  rw [physical_readout_eq]
  exact complex_state_confidence ρ hρ ht obs hsym hε hδ henergy

end QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
