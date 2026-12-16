/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.AnalogShadows23.AncillaReadout
public import Qatlib.Foundations.Information.Statistics.FiniteStats.BornEstimator.HardBornChi
import Qatlib.Foundations.Information.Statistics.FiniteStats.BornEstimator.MeasurementScore
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tomographic ensemble of an ancilla-assisted readout

For the fixed unitary and pure initialized ancilla of
[McGinley and Fava](https://arxiv.org/abs/2212.02543v2), the compressed
basis projector in equation (1) is the outer product of the corresponding
conjugated readout row. The ensemble weights are the actual probabilities on
the maximally mixed input. Zero outcomes have no weight.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AnalogShadows23

open Matrix
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open Qatlib.Foundations.FiniteStats.BornEstimator
open scoped BigOperators ComplexOrder

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- A readout row, conjugated to give the vector of the compressed projector. -/
def outcomeVector (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) : S → ℂ :=
  fun i => star (readoutEmbedding U seed m i)

/-- The compressed effect in equation (1) is the outer product of the conjugated readout row. -/
theorem compressed_readout_outer (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) :
    compressedReadout U seed m =
      Matrix.vecMulVec (outcomeVector U seed m) (readoutEmbedding U seed m) := by
  let V := readoutEmbedding U seed
  let P := ((basisPOVM (S × A)).mats m).mat
  have hproject (i j : S × A) : P i j = if i = m then if j = m then 1 else 0 else 0 := by
    change (MState.pure (_root_.Ket.basis m)).m i j = _
    simp only [MState.pure_apply, _root_.Ket.basis, _root_.Ket.coe_fun_eq]
    by_cases hi : m = i
    · subst i
      by_cases hj : m = j
      · subst j
        simp
      · simp [hj, Ne.symm hj]
    · simp [hi, Ne.symm hi]
  have hrow (i : S × A) (j : S) : (P * V) i j = if i = m then V m j else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [hproject]
    by_cases hi : i = m <;> simp [hi, ite_mul]
  change Vᴴ * P * V = _
  rw [Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply]
  simp_rw [hrow, mul_ite]
  simp [outcomeVector, V]

/-- In particular, every effect has rank at most one. -/
theorem compressed_readout_rank (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) :
    (compressedReadout U seed m).rank ≤ 1 := by
  rw [compressed_readout_outer]
  exact Matrix.rank_vecMulVec_le _ _

/-- The reference weight of an outcome is its effect trace divided by the system dimension. -/
def tomographicWeight (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) (m : S × A) : ℝ :=
  (compressedEffect U seed m).trace / (Fintype.card S : ℝ)

/-- The actual joint readout on a maximally mixed system has the tomographic weights. -/
theorem tomographic_weight_born [Nonempty S] (U : Matrix.unitaryGroup (S × A) ℂ)
    (seed : A) (m : S × A) :
    (((basisPOVM (S × A)).measure (evolvedJointState U seed (referenceDensity : MState S))) m : ℝ) =
      tomographicWeight U seed m := by
  rw [ancilla_readout_born, referenceBorn_probability]
  rfl

/-- The tomographic weights sum to one when the system is nonempty. -/
theorem tomographic_weight_sum [Nonempty S] (U : Matrix.unitaryGroup (S × A) ℂ) (seed : A) :
    (∑ m, tomographicWeight U seed m) = 1 := by
  change (∑ m, ((systemReadout U seed).mats m).trace / (Fintype.card S : ℝ)) = _
  rw [← Finset.sum_div, povm_trace_total, div_self hilbertCard_pos.ne']

end Qatlib.Papers.AnalogShadows23
