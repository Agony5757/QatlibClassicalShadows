/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.CubeExpansion.WalshExpansion
public import Mathlib.Basic.Complex.BigOperators

/-!
# Inverting the diagonal Pauli table

The computational-basis sign table is the Walsh character table. Dividing the
Pauli scores by the basis size gives its inverse coefficients on finite real
diagonals.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open scoped BigOperators

namespace Qatlib.Papers.RelErrShadLB25.DiagonalPauli

noncomputable section

/-- The size of the computational basis, which normalizes the Pauli table inverse. -/
def dimension (qubits : ℕ) : ℝ := (2 : ℝ) ^ qubits

/-- Evaluate the row of computational-basis signs for a diagonal Pauli mask. -/
def pauliScores {n : ℕ} (diagonal : SignCube (Fin n) → ℝ) (mask : Finset (Fin n)) : ℝ :=
  ∑ x, diagonal x * character mask x

/-- Apply the transpose diagonal Pauli table scaled by the inverse dimension. -/
def reconstruct {n : ℕ} (scores : Finset (Fin n) → ℝ) : SignCube (Fin n) → ℝ :=
  evaluate (fun mask => scores mask / dimension n)

/-- Dividing the unnormalized row score by the basis size gives its Fourier coefficient. -/
theorem score_div_dimension {n : ℕ} (diagonal : SignCube (Fin n) → ℝ) (mask : Finset (Fin n)) :
    pauliScores diagonal mask / dimension n = coefficient diagonal mask := by
  simp [pauliScores, dimension, coefficient, uniformMean, Nat.cast_pow]

/-- The scaled transpose recovers a real computational-basis diagonal. -/
theorem reconstruct_scores {n : ℕ} (diagonal : SignCube (Fin n) → ℝ) (x : SignCube (Fin n)) :
    reconstruct (pauliScores diagonal) x = diagonal x := by
  unfold reconstruct
  rw [show (fun mask => pauliScores diagonal mask / dimension n) = coefficient diagonal from
    funext (score_div_dimension diagonal)]
  exact evaluate_coefficient diagonal x

/-- The Pauli table recovers every input row score after the scaled transpose. -/
theorem scores_reconstruct {n : ℕ} (scores : Finset (Fin n) → ℝ) (mask : Finset (Fin n)) :
    pauliScores (reconstruct scores) mask = scores mask := by
  have h := score_div_dimension (reconstruct scores) mask
  rw [reconstruct, coefficient_evaluate] at h
  have positive : dimension n > 0 := by unfold dimension; positivity
  exact (div_left_inj' positive.ne').mp h

/-- Apply the real Pauli table to both components of a complex diagonal. -/
def complexScores {n : ℕ} (diagonal : SignCube (Fin n) → ℂ) (mask : Finset (Fin n)) : ℂ :=
  ⟨pauliScores (fun x => (diagonal x).re) mask, pauliScores (fun x => (diagonal x).im) mask⟩

/-- The scaled conjugate transpose uses the same real entries on both components. -/
def complexReconstruct {n : ℕ} (scores : Finset (Fin n) → ℂ) (x : SignCube (Fin n)) : ℂ :=
  ⟨reconstruct (fun mask => (scores mask).re) x, reconstruct (fun mask => (scores mask).im) x⟩

/-- The complex forward map multiplies by the actual diagonal Pauli row. -/
theorem complex_scores_apply {n : ℕ} (diagonal : SignCube (Fin n) → ℂ) (mask : Finset (Fin n)) :
    complexScores diagonal mask = ∑ x, diagonal x * (character mask x : ℂ) := by
  apply Complex.ext <;> simp [complexScores, pauliScores, Complex.mul_re, Complex.mul_im]

/-- The scaled conjugate transpose is a left inverse of the complex diagonal table. -/
theorem complex_reconstruct_scores {n : ℕ} (diagonal : SignCube (Fin n) → ℂ) (x : SignCube (Fin n)) :
    complexReconstruct (complexScores diagonal) x = diagonal x := by
  apply Complex.ext <;> simp [complexReconstruct, complexScores, reconstruct_scores]

/-- The scaled conjugate transpose is a right inverse of the complex diagonal table. -/
theorem complex_scores_reconstruct {n : ℕ} (scores : Finset (Fin n) → ℂ) (mask : Finset (Fin n)) :
    complexScores (complexReconstruct scores) mask = scores mask := by
  apply Complex.ext <;> simp [complexReconstruct, complexScores, scores_reconstruct]

end
end Qatlib.Papers.RelErrShadLB25.DiagonalPauli
