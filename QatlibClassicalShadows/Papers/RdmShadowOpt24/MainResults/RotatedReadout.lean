/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.FermionAlgebra.CarJordanWigner.OrbitalPairDensity
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum

/-!
# Creation-first indexing and occupied-pair readout

[Anselmetti et al.][AnselmettiEtAl2024RdmShadows], [fixed preprint](https://arxiv.org/pdf/2411.18430v2), Eqs. (3)–(5) and
(18)–(20). The corrected diagonal shadow readout follows from the actual
creation and annihilation operators. A two-mode complex phase distinguishes
the adjoint in this formula from a literal transpose.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner

namespace Qatlib.Papers.RdmShadowOpt24.MainResults

variable {n : ℕ}

/-- The shadow matrix element of Eq. (5), with its ket carrying the creation index. -/
def indexedInverseEntry {I : Type*} [Fintype I] (R E : Matrix I I ℂ)
    (creationPair annihilationPair : I) : ℂ :=
  (R * E * Rᴴ) annihilationPair creationPair

/-- The complex conjugate of the inverse entry exchanges the source labels when the
inverse seed is Hermitian. -/
theorem inverse_entry_conjugate {I : Type*} [Fintype I]
    (R E : Matrix I I ℂ) (hE : Eᴴ = E) (pq rs : I) :
    star (indexedInverseEntry R E pq rs) = indexedInverseEntry R E rs pq := by
  have h : (R * E * Rᴴ)ᴴ = R * E * Rᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE, Matrix.mul_assoc]
  exact congrArg (fun M : Matrix I I ℂ ↦ M pq rs) h

/-- The orbital rotation and subsequent occupied-pair expectation in Eq. (18). -/
def measuredPair (ρ U : Matrix (Reg n) (Reg n) ℂ) (pq : Fin n × Fin n) : ℂ :=
  Matrix.trace (Uᴴ * (pairAnnihilation pq)ᴴ * pairAnnihilation pq * U * ρ)

/-- The measured pair is the corresponding diagonal element of the rotated physical 2-RDM. -/
theorem measured_pair_is_rotated_density (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (pq : Fin n × Fin n) :
    measuredPair ρ U pq = pairDensity (U * ρ * Uᴴ) pq pq := by
  let A := (pairAnnihilation pq)ᴴ
  let B := pairAnnihilation pq
  change Matrix.trace (Uᴴ * A * B * U * ρ) = Matrix.trace (A * B * (U * ρ * Uᴴ))
  calc
    _ = Matrix.trace (Uᴴ * (A * B * U * ρ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((A * B * U * ρ) * Uᴴ) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Summing the Born weights of precisely the occupied configurations gives the rotated
pair readout when the two spin-orbital labels are distinct. -/
theorem measured_pair_from_occupations (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (p q : Fin n) (hpq : p ≠ q) :
    measuredPair ρ U (p,q) =
      ∑ x : Reg n, if x p ∧ x q then (U * ρ * Uᴴ) x x else 0 := by
  rw [measured_pair_is_rotated_density]
  unfold pairDensity
  rw [pair_occupation_effect p q hpq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- A physical Eq. (18) shadow obeys the creation-first diagonal constraint with a
complex adjoint on the right. -/
theorem measured_pair_adjoint (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (u : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (hu : ActsOnCreation U u)
    (pq : Fin n × Fin n) :
    measuredPair ρ U pq =
      (orderedPairRotation u * pairDensity ρ * (orderedPairRotation u)ᴴ) pq pq := by
  rw [measured_pair_is_rotated_density, pair_density_rotate ρ U u hU hu]

/-- For a real orbital rotation the right adjoint agrees with the printed transpose. -/
theorem measured_pair_real_transpose (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (u : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (hu : ActsOnCreation U u)
    (hreal : ∀ p q, star (u p q) = u p q) (pq : Fin n × Fin n) :
    measuredPair ρ U pq =
      (orderedPairRotation u * pairDensity ρ * (orderedPairRotation u)ᵀ) pq pq := by
  have hK : (orderedPairRotation u)ᴴ = (orderedPairRotation u)ᵀ := by
    ext a b
    change star (u b.1 a.1 * u b.2 a.2) = u b.1 a.1 * u b.2 a.2
    rw [star_mul, hreal, hreal, mul_comm]
  rw [measured_pair_adjoint ρ U u hU hu, hK]

/-- The two-mode register with both modes occupied. -/
def fullPair : Reg 2 := fun _ ↦ true

/-- The normalized Fock projector of the doubly occupied two-mode configuration. -/
def fullPairDensity : Matrix (Reg 2) (Reg 2) ℂ :=
  Matrix.diagonal (fun x ↦ if x = fullPair then 1 else 0)

/-- The Fock projector used in the example is positive and has unit trace. -/
theorem full_pair_density_state :
    fullPairDensity.PosSemidef ∧ Matrix.trace fullPairDensity = 1 := by
  constructor
  · unfold fullPairDensity
    refine Matrix.PosSemidef.diagonal ?_
    intro x
    by_cases h : x = fullPair <;> simp [h]
  · simp [fullPairDensity]

/-- A doubly occupied Fock projector gives unit occupation of the distinct ordered pair. -/
theorem full_pair_entry :
    pairDensity fullPairDensity ((0,1) : Fin 2 × Fin 2) (0,1) = 1 := by
  unfold pairDensity
  rw [pair_occupation_effect 0 1 (by decide), Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, fullPairDensity,
    Matrix.diagonal_apply_eq]
  rw [Finset.sum_eq_single fullPair]
  · simp [fullPair]
  · intro x _ hx
    simp [hx]
  · simp

/-- The imaginary orbital phase has unit squared modulus. -/
private theorem conjugate_i_norm : star (Complex.I : ℂ) * Complex.I = 1 := by
  change (starRingEnd ℂ) Complex.I * Complex.I = 1
  rw [Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]

/-- The physical two-body readout survives the allowed one-mode (i) phase. -/
theorem full_pair_phase_measurement :
    measuredPair fullPairDensity (occupationPhase 0 Complex.I) (0,1) = 1 := by
  rw [measured_pair_is_rotated_density,
    pair_density_phase_entry fullPairDensity 0 Complex.I conjugate_i_norm]
  simp [full_pair_entry]

/-- The literal transpose in Eq. (20) gives (-1) on the same Fock state and phase. -/
theorem full_pair_printed_transpose :
    let K := orderedPairRotation (orbitalPhase (0 : Fin 2) Complex.I)
    (K * pairDensity fullPairDensity * Kᵀ) (0,1) (0,1) = -1 := by
  dsimp only
  rw [orbitalPhase, ordered_pair_diagonal, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, full_pair_entry]
  norm_num [Complex.I_mul_I]

/-- The negative printed value contradicts the actual occupied-pair readout. -/
theorem complex_transpose_counterexample :
    let K := orderedPairRotation (orbitalPhase (0 : Fin 2) Complex.I)
    (K * pairDensity fullPairDensity * Kᵀ) (0,1) (0,1) ≠
      measuredPair fullPairDensity (occupationPhase 0 Complex.I) (0,1) := by
  dsimp only
  rw [full_pair_printed_transpose, full_pair_phase_measurement]
  norm_num

end Qatlib.Papers.RdmShadowOpt24.MainResults
