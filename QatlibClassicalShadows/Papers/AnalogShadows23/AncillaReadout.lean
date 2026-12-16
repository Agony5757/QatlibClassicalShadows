/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Naimark.UnitaryReadout

/-!
# Ancilla-assisted computational readout

Equation (1) of [McGinley and Fava](https://arxiv.org/abs/2212.02543v2)
compresses each joint computational-basis projector along the inclusion
of the initialized ancilla and the fixed joint unitary. This gives the
system POVM and its exact physical readout law. The existence of a
suitable design for specific native Hamiltonians is a separate question.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AnalogShadows23

open Matrix
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open scoped BigOperators ComplexOrder RealInnerProductSpace

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Append the ancilla computational basis state indexed by the supplied seed. -/
def ancillaEmbedding (seed : A) : Matrix (S × A) S ℂ :=
  Matrix.of fun x s => if x = (s, seed) then 1 else 0

/-- Appending the fixed initialized ancilla preserves system inner products. -/
theorem ancilla_embedding_gram (seed : A) :
    (ancillaEmbedding (S := S) seed)ᴴ * ancillaEmbedding (S := S) seed = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, ancillaEmbedding, Matrix.of_apply]
  rw [Fintype.sum_eq_single (i, seed)]
  · simp [Matrix.one_apply]
  · intro x hx
    simp [hx]

/-- The fixed unitary acting on a system input with its initialized ancilla. -/
def readoutEmbedding (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) : Matrix (S × A) S ℂ :=
  (U : Matrix (S × A) (S × A) ℂ) * ancillaEmbedding seed

/-- The initialized-and-evolved inclusion is an isometry. -/
theorem readout_embedding_gram (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) :
    (readoutEmbedding U seed)ᴴ * readoutEmbedding U seed = 1 := by
  let Umat : Matrix (S × A) (S × A) ℂ := U
  let J : Matrix (S × A) S ℂ := ancillaEmbedding seed
  have hU : Umatᴴ * Umat = 1 := by
    simpa only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using U.property
  change (Umat * J)ᴴ * (Umat * J) = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Jᴴ * (Umatᴴ * Umat) * J := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one, ancilla_embedding_gram]

/-- The compressed joint outcome projector from equation (1). -/
def compressedReadout (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) :
    Matrix S S ℂ :=
  (readoutEmbedding U seed)ᴴ * ((basisPOVM (S × A)).mats m).mat * readoutEmbedding U seed

/-- Each compressed outcome projector is positive semidefinite. -/
theorem compressed_readout_positive (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) :
    (compressedReadout U seed m).PosSemidef :=
  (HermitianMat.zero_le_iff.mp ((basisPOVM (S × A)).nonneg m)).conjTranspose_mul_mul_same _

/-- Summing all compressed outcomes gives the identity on the original system. -/
theorem compressed_readout_sum (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) :
    (∑ m, compressedReadout U seed m) = 1 := by
  have h : (∑ m, ((basisPOVM (S × A)).mats m).mat) = 1 := by
    rw [← HermitianMat.mat_finset_sum, (basisPOVM (S × A)).normalized, HermitianMat.mat_one]
  simp only [compressedReadout]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, h, Matrix.mul_one, readout_embedding_gram]

/-- A compressed outcome packaged as a Hermitian effect. -/
def compressedEffect (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) :
    HermitianMat S ℂ :=
  ⟨compressedReadout U seed m, (compressed_readout_positive U seed m).isHermitian⟩

/-- The induced readout on the original system is a normalized POVM. -/
def systemReadout (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) : POVM (S × A) S where
  mats := compressedEffect U seed
  nonneg m := HermitianMat.zero_le_iff.mpr (compressed_readout_positive U seed m)
  normalized := by
    apply HermitianMat.ext
    change (∑ m, compressedEffect U seed m).mat = (1 : HermitianMat S ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    exact compressed_readout_sum U seed

/-- The actual joint density operator after adjoining the seed and applying the fixed unitary. -/
def evolvedJointState (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (ρ : MState S) :
    MState (S × A) := by
  let V := readoutEmbedding U seed
  have hρ : ρ.m.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hp : (V * ρ.m * Vᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same V
  let Jstate : HermitianMat (S × A) ℂ := ⟨V * ρ.m * Vᴴ, hp.isHermitian⟩
  refine ⟨Jstate, HermitianMat.zero_le_iff.mpr hp, ?_⟩
  have he : (V * ρ.m * Vᴴ).trace = ρ.m.trace := by
    rw [Matrix.trace_mul_cycle V ρ.m Vᴴ]
    calc
      _ = Matrix.trace ((Vᴴ * V) * ρ.m) := by rw [Matrix.mul_assoc]
      _ = ρ.m.trace := by rw [show Vᴴ * V = 1 from readout_embedding_gram U seed, Matrix.one_mul]
  calc
    Jstate.trace = (V * ρ.m * Vᴴ).trace.re := HermitianMat.trace_eq_re_trace Jstate
    _ = ρ.m.trace.re := congrArg Complex.re he
    _ = 1 := (HermitianMat.trace_eq_re_trace ρ.M).symm.trans ρ.tr

/-- Measuring the evolved joint state agrees with measuring the system POVM
formed by the compression in equation (1). -/
theorem ancilla_readout_born (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A)
    (ρ : MState S) (m : S × A) :
    (((basisPOVM (S × A)).measure (evolvedJointState U seed ρ)) m : ℝ) =
      (((systemReadout U seed).measure ρ) m : ℝ) := by
  let V := readoutEmbedding U seed
  let P := ((basisPOVM (S × A)).mats m).mat
  change ⟪_, _⟫ = ⟪_, _⟫
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  change (Matrix.trace (P * (V * ρ.m * Vᴴ))).re =
    (Matrix.trace ((Vᴴ * P * V) * ρ.m)).re
  simpa only [Matrix.mul_assoc] using congrArg Complex.re (Matrix.trace_mul_comm (P * V * ρ.m) Vᴴ)

end Qatlib.Papers.AnalogShadows23
