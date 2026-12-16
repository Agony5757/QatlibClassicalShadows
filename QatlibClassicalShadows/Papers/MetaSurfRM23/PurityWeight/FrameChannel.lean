/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic

/-!
# The six-port frame channel normalization

[Ren et al., Eq. (B4)](https://arxiv.org/pdf/2308.08755v2#page=11) displays
the unweighted average of projector terms. For a qubit, the physical POVM
effects have twice that coefficient. The maximally mixed state detects
the normalization discrepancy without a design assumption.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.MetaSurfRM23.PurityWeight.FrameChannel

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring

set_option autoImplicit false

/-- The six-projector mean displayed on the left of Eq. (B4). -/
def printedFrame (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 6 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
    (ρ * PauliProjector a b).trace • PauliProjector a b

/-- The maximally mixed state used for the normalization comparison. -/
def mixedInput : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The unweighted six-projector expression produces a trace-one-half matrix on the mixed state. -/
theorem printed_mixed :
    printedFrame mixedInput = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have trace_projector (a : Fin 3) (b : Bool) : (PauliProjector a b).trace = 1 := by
    fin_cases a <;> cases b <;>
      norm_num [PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace,
        Fin.sum_univ_two, Matrix.ofNat_apply, Matrix.smul_apply, Complex.ext_iff]
  have weight (a : Fin 3) (b : Bool) : (mixedInput * PauliProjector a b).trace = 1 / 2 := by
    unfold mixedInput
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_projector]
    simp
  have local_sum (a : Fin 3) :
      (∑ b : Bool, (mixedInput * PauliProjector a b).trace • PauliProjector a b) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp_rw [weight]
    rw [← Finset.smul_sum, pauliProjector_sum]
  unfold printedFrame
  simp_rw [local_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_smul]
  norm_num

/-- The printed left and right sides of Eq. (B4) differ on the maximally mixed input. -/
theorem printed_discrepancy :
    printedFrame mixedInput ≠ (1 / 3 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + mixedInput) := by
  intro eqn
  have entry := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) eqn
  rw [printed_mixed] at entry
  norm_num [mixedInput, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply] at entry

/-- The coefficient of the actual six-port POVM restores the stated channel value on the example. -/
theorem source_normalization :
    (2 : ℂ) • printedFrame mixedInput = (1 / 3 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + mixedInput) := by
  rw [printed_mixed]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mixedInput, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]

/-- The six-port POVM normalization gives the exact linear channel for each qubit matrix. -/
theorem six_port_frame (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ) • printedFrame ρ =
      (1 / 3 : ℂ) • (ρ.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ρ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [printedFrame, Fin.sum_univ_three, Fin.sum_univ_two,
      PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The corrected six-port channel formula on every qubit operator. -/
def NormalizedSixPortFrame : Prop :=
  ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, (2 : ℂ) • printedFrame ρ =
    (1 / 3 : ℂ) • (ρ.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ρ)

/-- The actual six Pauli POVM weights implement the corrected channel formula. -/
theorem normalized_six_port : NormalizedSixPortFrame := six_port_frame

end Qatlib.Papers.MetaSurfRM23.PurityWeight.FrameChannel
