/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A moment witness with three nonzero Schmidt coefficients

[RealRandMeas25], Observation 2 and Eqs. (8)–(10).
For the pure qutrit state with relative phases `(1,1,i)`, the normalized
real correlation matrix has three unit singular values. The moments
violate the rank-one budget and are feasible under the rank-two budget.
The three nonzero Schmidt coefficients rule out equality with the
certified lower bound.
-/

@[expose] public section

namespace Qatlib.Papers.RealRandMeas25.SchmidtWitness

open scoped BigOperators Matrix

/-- The relative phases of the three diagonal pure-state coefficients. -/
def phase (i : Fin 3) : ℂ := if i = 2 then Complex.I else 1

/-- All three coefficients are nonzero before normalization. -/
theorem phase_nonzero (i : Fin 3) : phase i ≠ 0 := by
  by_cases h : i = 2 <;> simp [phase, h]

/-- The squared norm of the unnormalized pure phase state is three. -/
theorem phase_norm_sq : (∑ i : Fin 3, Complex.normSq (phase i)) = 3 := by
  norm_num [Fin.sum_univ_three, phase, Complex.normSq_apply]

/-- The phase matrix times its conjugate diagonal inverse is the identity. -/
theorem phase_inverse :
    Matrix.diagonal phase * Matrix.diagonal (fun i => star (phase i)) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = 2 <;> simp [phase, hi]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- An unnormalized real traceless Gell-Mann basis. -/
def realGenerators : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![1, 0, 0; 0, 1, 0; 0, 0, -2]]

/-- The squared Frobenius norms of the five real generators. -/
def rawNormSquares : Fin 5 → ℝ := ![2, 2, 2, 2, 6]

/-- Real-part phase pairings in the expectation of two real generators. -/
def phasePair (i j : Fin 3) : ℝ := (star (phase i) * phase j).re

/-- Pairings vanish for a transition between an unshifted and a shifted coordinate. -/
theorem phase_pair (i j : Fin 3) :
    phasePair i j = if (i = 2 ↔ j = 2) then 1 else 0 := by
  by_cases hi : i = 2 <;> by_cases hj : j = 2 <;>
    simp [phasePair, phase, hi, hj]

/-- Entries of the real correlation matrix before generator normalization. -/
def rawCorrelation (i j : Fin 5) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, phasePair a b * realGenerators i a b * realGenerators j a b

/-- The real-real correlation weights in the normalized generator basis. -/
def realSpectrum : Fin 5 → ℝ := ![1, 0, 0, 1, 1]

/-- The pure phase state gives a diagonal real correlation matrix before rescaling. -/
theorem raw_correlation (i j : Fin 5) :
    rawCorrelation i j = if i = j then rawNormSquares i * realSpectrum i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rawCorrelation, Fin.sum_univ_three, phase_pair,
      realGenerators, rawNormSquares, realSpectrum]

/-- Dividing each generator by its Frobenius norm normalizes the diagonal real correlations. -/
noncomputable def realCorrelation (i j : Fin 5) : ℝ :=
  (Real.sqrt (rawNormSquares i))⁻¹ * (Real.sqrt (rawNormSquares j))⁻¹ * rawCorrelation i j

/-- The physical real correlation matrix has unit singular values on exactly three coordinates. -/
theorem normalized_real_correlation (i j : Fin 5) :
    realCorrelation i j = if i = j then realSpectrum i else 0 := by
  rw [realCorrelation, raw_correlation]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    have hp : 0 < rawNormSquares i := by fin_cases i <;> norm_num [rawNormSquares]
    have hs : 0 < Real.sqrt (rawNormSquares i) := Real.sqrt_pos.2 hp
    have hsq : Real.sqrt (rawNormSquares i) * Real.sqrt (rawNormSquares i) =
        rawNormSquares i := Real.mul_self_sqrt hp.le
    have hc : (Real.sqrt (rawNormSquares i))⁻¹ * (Real.sqrt (rawNormSquares i))⁻¹ *
        rawNormSquares i = 1 := by
      let s := Real.sqrt (rawNormSquares i)
      change s⁻¹ * s⁻¹ * rawNormSquares i = 1
      calc
        _ = s⁻¹ * s⁻¹ * (s * s) := congrArg (fun n => s⁻¹ * s⁻¹ * n) hsq.symm
        _ = 1 := by field_simp [show s ≠ 0 from hs.ne']
    rw [← mul_assoc, hc, one_mul]
  · simp [h]

/-- The rank-one singular-value budget gives a uniform lower gap in the fourth power sum. -/
theorem rank_one_moment_lower {ι : Type} [Fintype ι] (τ : ι → ℝ)
    (hn : ∀ i, 0 ≤ τ i) (hbudget : (∑ i, τ i) ≤ 2) (hsecond : (∑ i, τ i ^ 2) = 3) :
    27 / 4 ≤ ∑ i, τ i ^ 4 := by
  have hthird : 0 ≤ ∑ i, τ i ^ 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hn i) _
  have hleft := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => τ i ^ 2) (f := τ) (g := fun i => τ i ^ 3) Finset.univ
    (fun i _ => hn i) (fun i _ => pow_nonneg (hn i) _)
    (fun i _ => by ring_nf; exact le_rfl)
  have hright := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => τ i ^ 3) (f := fun i => τ i ^ 2) (g := fun i => τ i ^ 4) Finset.univ
    (fun i _ => sq_nonneg _) (fun i _ => pow_nonneg (hn i) _)
    (fun i _ => by ring_nf; exact le_rfl)
  rw [hsecond] at hleft hright
  have hl : (9 / 2 : ℝ) ≤ ∑ i, τ i ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hbudget hthird
    linarith only [hleft, hmul]
  have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (9 / 2 : ℝ)) hl 2
  linarith only [hsq, hright]

/-- The actual spectrum is feasible under the rank-two budget and has both moments equal to three. -/
theorem rank_two_witness :
    (∀ i : Fin 5, 0 ≤ realSpectrum i ∧ realSpectrum i ≤ 2) ∧
      (∑ i : Fin 5, realSpectrum i) ≤ 5 ∧
      (∑ i : Fin 5, realSpectrum i ^ 2) = 3 ∧
      (∑ i : Fin 5, realSpectrum i ^ 4) = 3 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [realSpectrum]
  · norm_num [Fin.sum_univ_succ, realSpectrum]

end Qatlib.Papers.RealRandMeas25.SchmidtWitness
