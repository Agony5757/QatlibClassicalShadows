/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A finite Fock-space truncation witness

A normalized one-mode ket has support on occupations zero and two. The plain
fourth number moment is smaller than the shifted-energy trace norm of its
compression error.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace Qatlib.Papers.CvShadowTom22.EnergyWitness

noncomputable section

/-- A vacuum-dominated one-mode ket supported on occupations zero and two. -/
def stateKet : Fin 3 → ℂ := ![84 / 85, 0, 13 / 85]

/-- The pure density matrix associated to the finite Fock ket. -/
def state : Matrix (Fin 3) (Fin 3) ℂ := Matrix.vecMulVec stateKet (star stateKet)

/-- The projection retaining one-mode occupations zero and one. -/
def cutoff : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, 0]

/-- The fourth power of the unshifted number operator on this finite support. -/
def numberFourth : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 1, 16]

/-- The one-mode energy weight `I + N` for the exponent two. -/
def weight : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 3]

/-- Weight both sides of the difference between the input and its Fock compression. -/
def weightedGap : Matrix (Fin 3) (Fin 3) ℂ :=
  weight * (state - cutoff * state * cutoff) * weight

/-- Swapping the retained and discarded occupied basis labels tests their coherence. -/
def swapMat : Matrix (Fin 3) (Fin 3) ℂ := (Equiv.swap (0 : Fin 3) 2).permMatrix ℂ

/-- The finite Fock input is positive and has unit trace. -/
theorem state_density : state.PosSemidef ∧ state.trace = 1 := by
  constructor
  · exact Matrix.posSemidef_vecMulVec_self_star stateKet
  · norm_num [state, stateKet, Matrix.trace, Matrix.vecMulVec, Fin.sum_univ_three, map_ofNat]

/-- The raw fourth occupation moment is the printed upper bound at cutoff one. -/
theorem number_moment : (numberFourth * state).trace = (2704 / 7225 : ℂ) := by
  norm_num [numberFourth, state, stateKet, Matrix.trace, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec, Fin.sum_univ_three, map_ofNat]

/-- The unitary trace pairing reads twice the retained-to-discarded weighted coherence. -/
theorem swap_trace : (swapMat * weightedGap).trace = (6552 / 7225 : ℂ) := by
  norm_num [swapMat, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Equiv.swap_apply_def,
    PEquiv.toMatrix, weightedGap, weight, cutoff, state, stateKet, Matrix.trace,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec, Fin.sum_univ_three, map_ofNat]

/-- The swap pairing gives a lower bound on the trace norm of the weighted difference. -/
theorem gap_lower : (6552 / 7225 : ℝ) ≤ weightedGap.traceNorm := by
  have hu : swapMat.Isometry := by
    change swapMatᴴ * swapMat = 1
    simp only [swapMat, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one]
  have hb := Matrix.abs_trace_le_traceNorm (swapMat * weightedGap)
  rw [Matrix.traceNorm_isometry_left (by convert! hu using 1), swap_trace] at hb
  have hr := Complex.abs_re_le_norm (6552 / 7225 : ℂ)
  have hre : (6552 / 7225 : ℂ).re = (6552 / 7225 : ℝ) := by norm_num
  rw [hre, abs_of_nonneg (by positivity)] at hr
  exact hr.trans hb

/-- The printed raw-number moment cannot bound this finite Fock truncation at the stated exponent. -/
theorem raw_moment_lt : (numberFourth * state).trace.re < weightedGap.traceNorm := by
  rw [number_moment]
  have hre : (2704 / 7225 : ℂ).re = (2704 / 7225 : ℝ) := by norm_num
  rw [hre]
  exact (by norm_num : (2704 / 7225 : ℝ) < 6552 / 7225).trans_le gap_lower

end
end Qatlib.Papers.CvShadowTom22.EnergyWitness
