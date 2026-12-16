/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.AnalogShadows23.FirstMoment

/-!
# Source statements for analog shadow readout

We record the finite statements for equation (1) and the first moment in
equation (2) of [McGinley and Fava](https://arxiv.org/abs/2212.02543v2).
The first-moment identity holds for every fixed joint unitary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.AnalogShadows23

open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open Qatlib.Foundations.FiniteStats.BornEstimator
open scoped BigOperators ComplexOrder

/-- A fixed unitary and initialized ancilla give a positive complete family of compressed
effects of rank at most one, and the same outcome law as the actual joint measurement. -/
def AncillaReadoutLaw : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A),
    (∑ m, compressedReadout U seed m) = 1 ∧
      ∀ (ρ : MState S) (m : S × A),
        (compressedReadout U seed m).PosSemidef ∧
        (compressedReadout U seed m).rank ≤ 1 ∧
        (((basisPOVM (S × A)).measure (evolvedJointState U seed ρ)) m : ℝ) =
          (((systemReadout U seed).measure ρ) m : ℝ)

/-- The statement of the compressed Born readout follows from the explicit ancilla model. -/
theorem ancilla_readout_law : AncillaReadoutLaw := by
  intro S A instS instA eqS eqA U seed
  exact ⟨compressed_readout_sum U seed, fun ρ m =>
    ⟨compressed_readout_positive U seed m, compressed_readout_rank U seed m,
      ancilla_readout_born U seed ρ m⟩⟩

/-- The first moment from the actual weighted outcome family is the maximally mixed state.
The weights are the joint Born probabilities for the reference input and sum to one. -/
def AnalogFirstMomentLaw : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty S]
    (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A),
    (∑ m, tomographicWeight U seed m) = 1 ∧
    (∀ m : S × A,
      (((basisPOVM (S × A)).measure
        (evolvedJointState U seed (referenceDensity : MState S))) m : ℝ) =
        tomographicWeight U seed m) ∧
    (∑ m, firstMomentTerm U seed m) = (referenceDensity : MState S).M

/-- The first-moment statement follows from the Born weights and completeness of the readout. -/
theorem analog_first_moment_law : AnalogFirstMomentLaw := by
  intro S A instS instA eqS eqA neS U seed
  exact ⟨tomographic_weight_sum U seed, tomographic_weight_born U seed, first_moment_eq U seed⟩

end Qatlib.Papers.AnalogShadows23
