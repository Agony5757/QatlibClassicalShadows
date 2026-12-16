/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.AnalogShadows23.TomographicEnsemble
public import Qatlib.Foundations.Information.Statistics.FiniteStats.BornEstimator.EffectNormalize

/-!
# First moment of the ancilla readout ensemble

For the readout of [McGinley and Fava](https://arxiv.org/abs/2212.02543v2),
equation (2) at order one is the maximally mixed state. This identity holds
for every fixed unitary because the compressed outcomes sum to the identity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.AnalogShadows23

open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open Qatlib.Foundations.FiniteStats.BornEstimator
open scoped BigOperators

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- A nonzero readout outcome defines a normalized state by division by its trace. -/
def tomographicState (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A)
    (h : compressedEffect U seed m ≠ 0) : MState S :=
  normalizedEffect _ ((systemReadout U seed).nonneg m) h

/-- The term of the first moment contributed by an outcome. A zero effect contributes zero. -/
def firstMomentTerm (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) :
    HermitianMat S ℂ :=
  tomographicWeight U seed m • ((compressedEffect U seed m).trace⁻¹ • compressedEffect U seed m)

/-- At a nonzero effect the moment term is the density operator weighted by its Born probability
on the reference input. -/
theorem first_term_born [Nonempty S] (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A)
    (h : compressedEffect U seed m ≠ 0) :
    firstMomentTerm U seed m =
      (((basisPOVM (S × A)).measure
        (evolvedJointState U seed (referenceDensity : MState S))) m : ℝ) •
        (tomographicState U seed m h).M := by
  rw [tomographic_weight_born]
  rfl

/-- Each weighted term recovers its effect divided by the system dimension, including zero
effects. -/
theorem first_term_effect (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) :
    firstMomentTerm U seed m = ((Fintype.card S : ℝ)⁻¹) • compressedEffect U seed m := by
  let E := compressedEffect U seed m
  change (E.trace / (Fintype.card S : ℝ)) • (E.trace⁻¹ • E) = _
  change _ = ((Fintype.card S : ℝ)⁻¹) • E
  by_cases h : E = 0
  · simp [h]
  have htrace : E.trace ≠ 0 := (effect_trace_pos E ((systemReadout U seed).nonneg m) h).ne'
  rw [smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ htrace, one_mul]

/-- Dividing the effect by the reference Born weight, as in the displayed ket normalization
preceding (S2), gives trace equal to the system dimension. -/
theorem weight_scaled_trace (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A)
    (h : compressedEffect U seed m ≠ 0) :
    ((tomographicWeight U seed m)⁻¹ • compressedEffect U seed m).trace =
      (Fintype.card S : ℝ) := by
  let E := compressedEffect U seed m
  have htrace : E.trace ≠ 0 := (effect_trace_pos E ((systemReadout U seed).nonneg m) h).ne'
  rw [HermitianMat.trace_smul]
  change (E.trace / (Fintype.card S : ℝ))⁻¹ * E.trace = _
  rw [inv_div, div_mul_cancel₀ _ htrace]

/-- The first moment of the actual readout ensemble is maximally mixed. -/
theorem first_moment_eq [Nonempty S] (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) :
    (∑ m, firstMomentTerm U seed m) = (referenceDensity : MState S).M := by
  simp_rw [first_term_effect]
  rw [← Finset.smul_sum]
  change ((Fintype.card S : ℝ)⁻¹) • (∑ m, (systemReadout U seed).mats m) = _
  rw [(systemReadout U seed).normalized]
  rfl

end Qatlib.Papers.AnalogShadows23
