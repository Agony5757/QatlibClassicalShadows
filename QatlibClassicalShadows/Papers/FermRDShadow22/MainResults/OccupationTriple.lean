/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.FermionAlgebra.CarJordanWigner.OrbitalPairDensity
public import Qatlib.Foundations.Math.Boolean.BooleanEnergy.QuboForms.Hamiltonian
import Mathlib.Tactic.NormNum

/-!
# Three-particle diagonal readout

[Zhao, Rubin and Miyake][ZhaoRubinMiyake2021FermionicShadows],
[fixed preprint](https://arxiv.org/pdf/2010.16094v3), Appendix D.3.a, Eq. (D13).
Three distinct orbitals give a common occupation measurement. The Pauli expansion
contains a known identity term, which contributes a constant to normalized
expectations and requires no additional measurement setting.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Foundations.BooleanEnergy
open Qatlib.Foundations.BooleanEnergy.QuboForms (pauliZ)
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner

namespace Qatlib.Papers.FermRDShadow22.MainResults

variable {n : ℕ}

/-- The source's ordered triple annihilation word followed by its adjoint effect. -/
def tripleOccupation (p q r : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  let A := annihilation r * pairAnnihilation (p,q)
  Aᴴ * A

/-- The adjoint effect has exactly the source's three creation and three annihilation factors. -/
theorem triple_occupation_word (p q r : Fin n) :
    tripleOccupation p q r =
      creation p * creation q * creation r * annihilation r * annihilation q * annihilation p := by
  simp only [tripleOccupation, pairAnnihilation, Matrix.conjTranspose_mul,
    ← creation_eq_conjTranspose, Matrix.mul_assoc]

/-- A number operator commutes with annihilation at every different spin orbital. -/
private theorem number_mul_annihilation (r s : Fin n) (hrs : r ≠ s) :
    numberOp r * annihilation s = annihilation s * numberOp r := by
  have hAA : annihilation r * annihilation s = -(annihilation s * annihilation r) :=
    eq_neg_of_add_eq_zero_left ((g1 n).1 r s).2.1
  have hCA : creation r * annihilation s = -(annihilation s * creation r) :=
    eq_neg_of_add_eq_zero_left (by
      simpa [Ne.symm hrs, add_comm] using ((g1 n).1 s r).1)
  rw [numberOp_eq r]
  calc
    _ = creation r * (annihilation r * annihilation s) := Matrix.mul_assoc ..
    _ = -((creation r * annihilation s) * annihilation r) := by
      rw [hAA, mul_neg, Matrix.mul_assoc]
    _ = _ := by rw [hCA, neg_mul, neg_neg, Matrix.mul_assoc]

/-- The distinct-triple effect is the projection onto occupations of all three modes. -/
theorem triple_occupation_diagonal (p q r : Fin n)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    tripleOccupation p q r =
      Matrix.diagonal (fun x : Reg n ↦ if x p ∧ x q ∧ x r then (1 : ℂ) else 0) := by
  have hcomm : Commute (numberOp r) (pairAnnihilation (p,q)) := by
    change Commute (numberOp r) (annihilation q * annihilation p)
    exact (show Commute (numberOp r) (annihilation q) from
      number_mul_annihilation r q hrq).mul_right (number_mul_annihilation r p hrp)
  have hnumber : numberOp r =
      Matrix.diagonal (fun x : Reg n ↦ if x r then (1 : ℂ) else 0) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      simp [num_apply]
    · simp [num_apply, hxy, Ne.symm hxy]
  let P := pairAnnihilation (p,q)
  calc
    tripleOccupation p q r = Pᴴ * (numberOp r * P) := by
      simp only [tripleOccupation, P, Matrix.conjTranspose_mul, ← creation_eq_conjTranspose,
        numberOp_eq r, Matrix.mul_assoc]
    _ = (Pᴴ * P) * numberOp r := by rw [hcomm.eq, Matrix.mul_assoc]
    _ = _ := by
      dsimp only [P]
      rw [pair_occupation_effect p q hpq, hnumber, Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      cases h₁ : x p <;> cases h₂ : x q <;> cases h₃ : x r <;> simp [*]

/-- The bare right side of the printed Jordan–Wigner expansion in Eq. (D13). -/
noncomputable def printedTripleZ (p q r : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  let Zp := pauliZ p
  let Zq := pauliZ q
  let Zr := pauliZ r
  (1 / 8 : ℂ) • (-Zp - Zq - Zr + Zp * Zq + Zp * Zr + Zq * Zr - Zp * Zq * Zr)

/-- The corrected Jordan–Wigner expression adds the identity divided by eight. -/
theorem triple_occupation_pauli (p q r : Fin n)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    tripleOccupation p q r = printedTripleZ p q r + (1 / 8 : ℂ) • 1 := by
  rw [triple_occupation_diagonal p q r hpq hrp hrq]
  simp only [printedTripleZ, pauliZ, Matrix.diagonal_mul_diagonal]
  apply Matrix.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    cases hp : x p <;> cases hq : x q <;> cases hr : x r <;>
      norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.one_apply, HadamardGram.spin, HadamardGram.bit,
        hp, hq, hr, Pi.mul_apply, smul_eq_mul]
  · norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, hxy, smul_eq_mul]

/-- Occupation of all three modes vanishes on the actual Fock vacuum register. -/
theorem vacuum_triple_occupation :
    tripleOccupation (0 : Fin 3) 1 2 (fun _ ↦ false) (fun _ ↦ false) = 0 := by
  rw [triple_occupation_diagonal 0 1 2 (by decide) (by decide) (by decide)]
  simp

/-- The printed expression assigns minus one eighth to the Fock vacuum. -/
theorem vacuum_printed_triple :
    printedTripleZ (0 : Fin 3) 1 2 (fun _ ↦ false) (fun _ ↦ false) = -(1 / 8 : ℂ) := by
  have h := congrArg (fun M : Matrix (Reg 3) (Reg 3) ℂ ↦ M (fun _ ↦ false) (fun _ ↦ false))
    (triple_occupation_pauli 0 1 2 (by decide) (by decide) (by decide))
  rw [vacuum_triple_occupation, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The missing term gives different eigenvalues on the same normalized occupation ket. -/
theorem printed_triple_counterexample :
    tripleOccupation (0 : Fin 3) 1 2 (fun _ ↦ false) (fun _ ↦ false) ≠
      printedTripleZ (0 : Fin 3) 1 2 (fun _ ↦ false) (fun _ ↦ false) := by
  rw [vacuum_triple_occupation, vacuum_printed_triple]
  norm_num

/-- One computational record supplies the indicator of any distinct occupied triple. -/
theorem triple_measured_from_occupations (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (p q r : Fin n) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    Matrix.trace (tripleOccupation p q r * (U * ρ * Uᴴ)) =
      ∑ x : Reg n, if x p ∧ x q ∧ x r then (U * ρ * Uᴴ) x x else 0 := by
  rw [triple_occupation_diagonal p q r hpq hrp hrq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- On trace-one states the missing identity shifts the printed expectation by one eighth. -/
theorem triple_expectation_offset (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : Matrix.trace ρ = 1)
    (p q r : Fin n) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    Matrix.trace (tripleOccupation p q r * ρ) =
      Matrix.trace (printedTripleZ p q r * ρ) + (1 / 8 : ℂ) := by
  rw [triple_occupation_pauli p q r hpq hrp hrq, add_mul, Matrix.smul_mul, one_mul,
    Matrix.trace_add, Matrix.trace_smul, hρ, smul_eq_mul, mul_one]

end Qatlib.Papers.FermRDShadow22.MainResults
