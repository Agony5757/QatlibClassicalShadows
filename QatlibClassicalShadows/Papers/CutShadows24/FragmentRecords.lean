/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.Channels.ChannelTheory.ChoiKraus
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliRecords
public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.RegisterMeasurement
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Acquiring Pauli records from fragment Choi states

[CutShadows24], Sections 2 and 3.2. Each quantum input has a retained
reference qubit and a supplied half of a Bell pair. The fragment acts only
on the supplied halves. The output and reference jointly enter the local
Pauli measurement program. The same construction applies to a supplied
trace-preserving channel with unequal input and output widths.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ComplexOrder

namespace Qatlib.Papers.CutShadows24.FragmentRecords

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.ChannelTheory.ChoiKraus
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-- The reference block of the prepared Bell-pair tensor, as a matrix on the input halves. -/
def bellBlock (m : ℕ) (r s : Fin (2 ^ m)) : Operator (2 ^ m) :=
  (↑(((2 : ℝ) ^ m)⁻¹) : ℂ) • Matrix.single r s 1

/-- The block entries are the equal-bit correlations on the retained and supplied halves. -/
theorem bell_block_entries (m : ℕ) (r s i j : Fin (2 ^ m)) :
    bellBlock m r s i j = if r = i ∧ s = j then (↑(((2 : ℝ) ^ m)⁻¹) : ℂ) else 0 := by
  by_cases h : r = i ∧ s = j <;> simp [bellBlock, Matrix.single, h]

/-- The prepared input block is the product of the single Bell-pair density entries. -/
theorem bell_block_tensor (m : ℕ) (r s i j : Fin (2 ^ m)) :
    bellBlock m r s i j = ∏ k : Fin m,
      if (bitVecEquiv m).symm r k = (bitVecEquiv m).symm i k ∧
        (bitVecEquiv m).symm s k = (bitVecEquiv m).symm j k then (2 : ℂ)⁻¹ else 0 := by
  rw [bell_block_entries]
  by_cases h : r = i ∧ s = j
  · rcases h with ⟨rfl, rfl⟩
    simp [Finset.prod_const]
  · have hex : ∃ k : Fin m, ¬ ((bitVecEquiv m).symm r k = (bitVecEquiv m).symm i k ∧
        (bitVecEquiv m).symm s k = (bitVecEquiv m).symm j k) := by
      by_contra ha
      have hall k := not_not.mp (not_exists.mp ha k)
      exact h ⟨(bitVecEquiv m).symm.injective (funext fun k => (hall k).1),
        (bitVecEquiv m).symm.injective (funext fun k => (hall k).2)⟩
    obtain ⟨k, hk⟩ := hex
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)).symm

/-- Send the input halves of the Bell pairs through the fragment while keeping the reference. -/
def fragmentOutput {m n : ℕ} (F : CPTPMap (Fin (2 ^ m)) (Fin (2 ^ n))) :
    Matrix (Fin (2 ^ m) × Fin (2 ^ n)) (Fin (2 ^ m) × Fin (2 ^ n)) ℂ :=
  fun x y => (F.map (bellBlock m x.1 y.1)) x.2 y.2

/-- The joint physical output equals the normalized input-output Choi matrix. -/
theorem fragment_output_eq_choi {m n : ℕ} (F : CPTPMap (Fin (2 ^ m)) (Fin (2 ^ n))) :
    fragmentOutput F = (↑(((2 : ℝ) ^ m)⁻¹) : ℂ) • matrix F.map := by
  ext i j
  simp only [fragmentOutput, bellBlock, matrix, map_smul, Matrix.smul_apply]

/-- Flatten the reference and output wires into the register of the public measurement circuit. -/
def outcomeEquiv (m n : ℕ) : Fin (2 ^ m) × Fin (2 ^ n) ≃ Fin (2 ^ (m + n)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_add]))

/-- The fragment state in the combined register basis used by the Pauli readout program. -/
def fragmentDensity {m n : ℕ} (F : CPTPMap (Fin (2 ^ m)) (Fin (2 ^ n))) :
    Operator (2 ^ (m + n)) :=
  relabelGate (outcomeEquiv m n) (fragmentOutput F)

/-- The actual output prepared by the fragment and its retained reference is a density operator. -/
theorem fragment_density {m n : ℕ} (F : CPTPMap (Fin (2 ^ m)) (Fin (2 ^ n))) :
    IsDensityOperator (fragmentDensity F) := by
  unfold fragmentDensity
  apply relabel_density
  rw [fragment_output_eq_choi]
  have htrace : Matrix.trace (matrix F.map) = (2 : ℂ) ^ m := by
    have hr := (traceRight_eq_one_iff F.map).mpr F.TP
    change PartialTrace (matrix F.map) = 1 at hr
    rw [← trace_partialTrace (matrix F.map), hr, Matrix.trace_one, Fintype.card_fin]
    simp
  refine ⟨((posSemidef_iff F.map).mpr F.cp).smul ?_, ?_⟩
  · exact (RCLike.ofReal_nonneg (K := ℂ) (x := ((2 : ℝ) ^ m)⁻¹)).mpr
      (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
  · rw [Matrix.trace_smul, htrace, smul_eq_mul]
    push_cast
    exact inv_mul_cancel₀ (by positivity)

/-- The joint choice of local Pauli axes and outcome signs on the fragment's Choi state. -/
def fragmentRecords {m n : ℕ} (F : CPTPMap (Fin (2 ^ m)) (Fin (2 ^ n))) :=
  tensorPauliLaw (m + n) (fragmentDensity F) (fragment_density F)

/-- The fragment's observed record has the trace law of the actual Pauli circuit. -/
theorem fragment_record_probability {m n : ℕ}
    (F : CPTPMap (Fin (2 ^ m)) (Fin (2 ^ n))) (o : Fin (m + n) → Fin 3 × Bool) :
    ((fragmentRecords F).prob o : ℂ) =
      Matrix.trace ((tensorPauliKraus (m + n) o)ᴴ * tensorPauliKraus (m + n) o *
        fragmentDensity F) :=
  tensorPauliLaw_complex_mass (m + n) (fragmentDensity F) (fragment_density F) o

/-- Every choice of Pauli axes on reference and output wires has uniform probability mass. -/
theorem fragment_axis_mass {m n : ℕ}
    (F : CPTPMap (Fin (2 ^ m)) (Fin (2 ^ n))) (a : Fin (m + n) → Fin 3) :
    (∑ b : Reg (m + n), (fragmentRecords F).prob (fun i => (a i, b i))) =
      1 / (3 ^ (m + n) : ℝ) :=
  tensorPauliLaw_axis_mass (m + n) (fragmentDensity F) (fragment_density F) a

end Qatlib.Papers.CutShadows24.FragmentRecords
