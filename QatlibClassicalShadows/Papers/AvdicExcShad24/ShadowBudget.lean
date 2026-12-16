/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Basic.Real.Basic

/-!
# Diagonal occupation shadows and their data count

[AvdicExcShad24], Section II and Equation (12), measure the two-orbital
occupations after a common orbital rotation. Each occupation string determines
the diagonal two-body scores simultaneously. The count is for observable
coordinates, with no statistical or optimization convergence hypothesis.

[Versioned source](https://arxiv.org/abs/2408.11025v1)
-/

@[expose] public section
namespace Qatlib.Papers.AvdicExcShad24

open scoped BigOperators

/-- The distinct, unordered pairs of spin orbitals. -/
def orbitalPairs (r : ℕ) : Finset (Finset (Fin r)) :=
  Finset.univ.powersetCard 2

/-- Exactly r choose 2 different unordered diagonal pairs can be read in one orbital setting. -/
theorem orbital_pair_count (r : ℕ) : (orbitalPairs r).card = r.choose 2 := by
  simp [orbitalPairs]

/-- Score one exactly occupied pair from a computational occupation record. -/
def pairScore {r : ℕ} (pair : Finset (Fin r)) (occupation : Fin r → Bool) : ℝ :=
  ∏ i ∈ pair, if occupation i then 1 else 0

/-- All diagonal pairs in the same setting use the same occupation record. -/
def occupationReadout {r : ℕ} (occupation : Fin r → Bool) :
    (orbitalPairs r) → ℝ :=
  fun pair => pairScore pair.val occupation

/-- A pair contributes one precisely when every orbital it contains is present in the record. -/
theorem pair_score_eq_indicator {r : ℕ} (pair : Finset (Fin r))
    (occupation : Fin r → Bool) :
    pairScore pair occupation = if ∀ i ∈ pair, occupation i = true then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ pair, occupation i = true
  · rw [pairScore, ite_eq_left h]
    exact Finset.prod_eq_one fun i hi => by rw [h i hi]; rfl
  · have hn := h
    push Not at h
    obtain ⟨i, hi, ho⟩ := h
    have hz : occupation i = false := Bool.eq_false_of_not_eq_true ho
    rw [pairScore, ite_eq_right hn]
    exact Finset.prod_eq_zero hi (by simp [hz])

/-- The occupation observable realized by scoring outcomes of the common measurement. -/
noncomputable def pairOccupation {r : ℕ} (pair : Finset (Fin r)) :
    Matrix (Fin r → Bool) (Fin r → Bool) ℝ :=
  Matrix.diagonal (pairScore pair)

/-- The diagonal pair observables commute, so their scores need no incompatible basis changes. -/
theorem pair_occupation_commute {r : ℕ} (p q : Finset (Fin r)) :
    Commute (pairOccupation p) (pairOccupation q) := by
  show pairOccupation p * pairOccupation q = pairOccupation q * pairOccupation p
  rw [pairOccupation, pairOccupation, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext b
  exact mul_comm _ _

/-- The exact compact output count is settings times unordered pairs, while a dense 2-RDM
has four independent orbital indices before symmetry is used. -/
theorem shadow_and_dense_counts (settings r : ℕ) :
    Fintype.card (Fin settings × (orbitalPairs r)) = settings * r.choose 2 ∧
    Fintype.card ((Fin r × Fin r) × (Fin r × Fin r)) = r ^ 4 := by
  constructor
  · simp [orbital_pair_count]
  · simp [pow_succ, mul_assoc]

end Qatlib.Papers.AvdicExcShad24
