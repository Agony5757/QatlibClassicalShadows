/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MUBShadowWC23.UniformChannel
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The second moment in the three qubit bases

[MUBShadowWC23], Appendix B and Section IV, describe the second moment
of a traceless observable. In the three Pauli bases the maximally mixed
qubit and the Z observable give an exact positive second moment. Their
example distinguishes the trace of the square from the squared trace.
-/

namespace Qatlib.Papers.MUBShadowWC23.PauliExample

open UniformChannel
open scoped BigOperators
open Matrix

/-- The three qubit Pauli matrices with the computational basis first. -/
def pauliAxis : Fin 3 → Operator 2 :=
  ![!![1, 0; 0, -1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0]]

/-- The spectral outcome projector is one half of the identity plus the signed Pauli. -/
noncomputable def pauliAtom (basis : Fin 3) (outcome : Fin 2) : Operator 2 :=
  (1 / 2 : ℂ) • (1 + (if outcome = 0 then (1 : ℂ) else -1) • pauliAxis basis)

/-- Each displayed outcome is Hermitian and idempotent on the actual qubit matrix. -/
theorem pauli_atom_projection (basis : Fin 3) (outcome : Fin 2) :
    Matrix.conjTranspose (pauliAtom basis outcome) = pauliAtom basis outcome ∧
      pauliAtom basis outcome * pauliAtom basis outcome = pauliAtom basis outcome := by
  constructor <;> ext i j <;> fin_cases basis <;> fin_cases outcome <;> fin_cases i <;>
    fin_cases j <;> apply Complex.ext <;>
      norm_num [pauliAtom, pauliAxis, Matrix.one_apply, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- The actual Pauli axes supply the three mutually unbiased qubit bases. -/
noncomputable def qubitFrame : MubProjectors 2 where
  atom := pauliAtom
  complete basis := by
    ext i j
    fin_cases basis <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [pauliAtom, pauliAxis, Matrix.one_apply, Fin.sum_univ_succ,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  atomTrace basis outcome := by
    fin_cases basis <;> fin_cases outcome <;>
      apply Complex.ext <;>
      norm_num [pauliAtom, pauliAxis, Matrix.one_apply, Matrix.trace, Fin.sum_univ_succ,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  gram a b j k := by
    fin_cases a <;> fin_cases b <;> fin_cases j <;> fin_cases k <;>
      apply Complex.ext <;>
      norm_num [pauliAtom, pauliAxis, Matrix.one_apply, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_succ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- The input is the maximally mixed qubit. -/
noncomputable def maximallyMixed : Operator 2 := (1 / 2 : ℂ) • 1

/-- The actual inverse-snapshot score of the Z observable. -/
noncomputable def zScore (basis : Fin 3) (outcome : Fin 2) : ℝ :=
  ((pauliAxis 0 * uniformInverse (qubitFrame.atom basis outcome)).trace).re

/-- The actual joint Born mass of a setting and outcome under uniform settings. -/
noncomputable def jointMass (basis : Fin 3) (outcome : Fin 2) : ℝ :=
  ((maximallyMixed * qubitFrame.atom basis outcome).trace).re / 3

/-- Each of the six setting-outcome records has Born mass one sixth. -/
theorem uniform_record_mass (basis : Fin 3) (outcome : Fin 2) :
    jointMass basis outcome = 1 / 6 := by
  fin_cases basis <;> fin_cases outcome <;>
    norm_num [jointMass, maximallyMixed, qubitFrame, pauliAtom, pauliAxis, Matrix.one_apply,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, Complex.add_re, Complex.mul_re,
      Complex.mul_im]

/-- The inverse-snapshot score is three times the signed Z value, and zero on X and Y. -/
theorem qubit_z_score (basis : Fin 3) (outcome : Fin 2) :
    zScore basis outcome = if basis = 0 then (if outcome = 0 then 3 else -3) else 0 := by
  fin_cases basis <;> fin_cases outcome <;>
    norm_num [zScore, uniformInverse, qubitFrame, pauliAtom, pauliAxis, Matrix.one_apply,
      Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
      Finset.filter_singleton, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

/-- The displayed squared-trace bound in Section IV gives zero for a measured moment of three. -/
theorem squared_trace_counterexample :
    (∑ basis, ∑ outcome, jointMass basis outcome * (zScore basis outcome) ^ 2) = 3 ∧
      ((pauliAxis 0).trace.re) ^ 2 = 0 := by
  constructor
  · simp_rw [uniform_record_mass, qubit_z_score]
    norm_num [Fin.sum_univ_succ]
  · norm_num [pauliAxis, Matrix.trace, Fin.sum_univ_succ, Complex.add_re]

/-- Uniform settings and the normalized maximally mixed input give a zero score mean. -/
theorem qubit_z_mean_zero :
    (∑ basis, ∑ outcome, jointMass basis outcome * zScore basis outcome) = 0 := by
  simp_rw [uniform_record_mass, qubit_z_score]
  norm_num [Fin.sum_univ_succ]

/-- The centered variance is three on the six actual finite Born records. -/
theorem qubit_z_variance :
    (∑ basis, ∑ outcome, jointMass basis outcome * (zScore basis outcome) ^ 2) -
      (∑ basis, ∑ outcome, jointMass basis outcome * zScore basis outcome) ^ 2 = 3 := by
  rw [squared_trace_counterexample.1, qubit_z_mean_zero]
  norm_num

end Qatlib.Papers.MUBShadowWC23.PauliExample
