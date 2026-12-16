/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MetaSurfRM23.PurityWeight.FrameChannel
import Mathlib.Tactic

/-!
# Inverting the Gram operator of the octahedron measurement

The actual effects are the six Pauli projectors weighted by one third. The normalized
frame identity gives an explicit two-sided Gram inverse and the inverse snapshot for
each observed outcome. This gives the qubit octahedron case of Eqs. (2)–(3) and
Appendix E Table I. [Fixed preprint](https://arxiv.org/pdf/2205.08990v2#page=2)
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.GenMeasShad22.OctahedronGram

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Papers.MetaSurfRM23.PurityWeight.FrameChannel

set_option autoImplicit false

/-- A matrix acting on the qubit space of the octahedron POVM. -/
abbrev QubitOperator := Matrix (Fin 2) (Fin 2) ℂ

/-- The POVM effect of a particular axis and outcome in the octahedron. -/
def octahedronEffect (a : Fin 3) (b : Bool) : QubitOperator :=
  (1 / 3 : ℂ) • PauliProjector a b

/-- The trace Gram operator of the six effects with physical weight one third. -/
def effectGram (ρ : QubitOperator) : QubitOperator :=
  (1 / 9 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
    (ρ * PauliProjector a b).trace • PauliProjector a b

/-- The explicit inverse of the six-effect Gram operator. -/
def inverseGram (A : QubitOperator) : QubitOperator :=
  (9 : ℂ) • A - (3 * A.trace) • (1 : QubitOperator)

/-- The normalized six-port frame identity gives the stated trace Gram action. -/
theorem gram_formula (ρ : QubitOperator) :
    effectGram ρ = (1 / 9 : ℂ) • (ρ.trace • (1 : QubitOperator) + ρ) := by
  have formula := congrArg (fun A : QubitOperator => (1 / 3 : ℂ) • A) (six_port_frame ρ)
  unfold printedFrame at formula
  simpa only [effectGram, smul_smul, show (1 / 3 : ℂ) * (2 * (1 / 6)) = 1 / 9 by norm_num,
    show (1 / 3 : ℂ) * (1 / 3) = 1 / 9 by norm_num] using formula

/-- The trace Gram solver is a left inverse for every qubit matrix. -/
theorem inverse_gram (ρ : QubitOperator) : inverseGram (effectGram ρ) = ρ := by
  rw [gram_formula]
  unfold inverseGram
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Applying the Gram inverse to one actual effect gives the octahedral Pauli shadow. -/
theorem local_shadow (a : Fin 3) (b : Bool) :
    inverseGram ((1 / 3 : ℂ) • PauliProjector a b) = PauliShadow b a := by
  have tr : (PauliProjector a b).trace = 1 := by
    fin_cases a <;> cases b <;>
      norm_num [PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace,
        Fin.sum_univ_two, Matrix.ofNat_apply, Matrix.smul_apply, Complex.ext_iff]
  unfold inverseGram PauliShadow
  rw [Matrix.trace_smul, tr]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The projector formula for the Gram operator equals the trace pairing with the physical effects. -/
theorem gram_from_ports (ρ : QubitOperator) :
    effectGram ρ = ∑ a : Fin 3, ∑ b : Bool,
      (ρ * octahedronEffect a b).trace • octahedronEffect a b := by
  have weight (a : Fin 3) (b : Bool) :
      (ρ * octahedronEffect a b).trace • octahedronEffect a b =
        (1 / 9 : ℂ) • ((ρ * PauliProjector a b).trace • PauliProjector a b) := by
    simp only [octahedronEffect, Matrix.mul_smul, Matrix.trace_smul, smul_smul]
    congr 1
    ring
  simp_rw [weight]
  simp [effectGram, Finset.smul_sum]

/-- Applying the Gram operator after its explicit inverse recovers the input. -/
theorem gram_inverse (A : QubitOperator) : effectGram (inverseGram A) = A := by
  rw [gram_formula]
  unfold inverseGram
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul]
  ring

/-- The closed contract for the normalized six-effect Gram operator and its snapshots. -/
def OctahedralInverse : Prop :=
  (∀ ρ : QubitOperator,
    (effectGram ρ = ∑ a : Fin 3, ∑ b : Bool,
      (ρ * octahedronEffect a b).trace • octahedronEffect a b) ∧
    inverseGram (effectGram ρ) = ρ ∧ effectGram (inverseGram ρ) = ρ) ∧
  ∀ (a : Fin 3) (b : Bool), inverseGram (octahedronEffect a b) = PauliShadow b a

/-- The least-squares six-port snapshots are the local Pauli shadows of the physical effects. -/
theorem octahedral_inverse : OctahedralInverse :=
  ⟨fun ρ => ⟨gram_from_ports ρ, inverse_gram ρ, gram_inverse ρ⟩, local_shadow⟩

/-- The explicit inverse preserves addition of qubit operators. -/
theorem inverse_gram_add (A B : QubitOperator) :
    inverseGram (A + B) = inverseGram A + inverseGram B := by
  ext i j
  simp only [inverseGram, Matrix.trace_add, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The explicit inverse commutes with a scalar weight. -/
theorem inverse_gram_smul (a : ℂ) (A : QubitOperator) :
    inverseGram (a • A) = a • inverseGram A := by
  ext i j
  simp only [inverseGram, Matrix.trace_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Inversion commutes with the finite sum of weighted effect terms. -/
theorem inverse_gram_sum {ι : Type*} (indices : Finset ι) (A : ι → QubitOperator) :
    inverseGram (∑ i ∈ indices, A i) = ∑ i ∈ indices, inverseGram (A i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [inverseGram]
  | @insert i indices absent ih =>
    simp only [Finset.sum_insert absent, inverse_gram_add, ih]

/-- The six Pauli snapshots average to the input under the actual trace-outcome weights. -/
theorem mean_snapshot (ρ : QubitOperator) :
    (∑ a : Fin 3, ∑ b : Bool,
      (ρ * octahedronEffect a b).trace • PauliShadow b a) = ρ := by
  have reconstruct := inverse_gram ρ
  rw [gram_from_ports, inverse_gram_sum] at reconstruct
  simp_rw [inverse_gram_sum, inverse_gram_smul] at reconstruct
  change (∑ a : Fin 3, ∑ b : Bool,
    (ρ * octahedronEffect a b).trace • inverseGram (octahedronEffect a b)) = ρ at reconstruct
  simpa only [show ∀ a b, inverseGram (octahedronEffect a b) = PauliShadow b a
    from local_shadow] using reconstruct

/-- Pairing each inverse snapshot with an observable gives its trace expectation in mean. -/
theorem mean_observable (ρ X : QubitOperator) :
    (∑ a : Fin 3, ∑ b : Bool, (ρ * octahedronEffect a b).trace *
      ((PauliShadow b a) * X).trace) = (ρ * X).trace := by
  have paired := congrArg (fun A : QubitOperator => (A * X).trace) (mean_snapshot ρ)
  simpa only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      using paired

end Qatlib.Papers.GenMeasShad22.OctahedronGram
