/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.State
import Mathlib.Tactic

/-!
# Two-qubit dilation of a four-outcome rank-one POVM

The zero ancilla places the bra matrix in the two occupied input columns.
Completing that isometry to a unitary preserves the trace probabilities for
the joint computational-basis readout.
See Eqs. (4)–(6) and Appendix A of the [fixed preprint](https://arxiv.org/pdf/2409.05676v1#page=2).
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.ICPOVMOpt24.Dilation

open Matrix
open Qatlib.Foundations.MatrixGeometry.State

set_option autoImplicit false

/-- The ancilla bit precedes the system bit in the joint computational basis. -/
abbrev Readout := Fin 2 × Fin 2

/-- The rows of the isometry are the conjugates of the subnormalized POVM kets. -/
def braMatrix (φ : Readout → Fin 2 → ℂ) : Matrix Readout (Fin 2) ℂ :=
  fun o i => star (φ o i)

/-- The effect associated with one row of the isometry. -/
def rowEffect (V : Matrix Readout (Fin 2) ℂ) (o : Readout) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => star (V o i) * V o j

/-- The zero ancilla fixes the input to the two designated columns. -/
def zeroEmbedding : Matrix Readout (Fin 2) ℂ :=
  fun o i => if o = (0, i) then 1 else 0

/-- A normalized rank-one effect family has an isometric bra matrix. -/
theorem isometry_of_effect_sum (V : Matrix Readout (Fin 2) ℂ)
    (h : ∑ o, rowEffect V o = 1) : Vᴴ * V = 1 := by
  ext i j
  have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rowEffect] using h'

/-- With the ancilla in its zero state, multiplying the dilation keeps just its occupied columns. -/
theorem mul_zeroEmbedding (U : Matrix Readout Readout ℂ) (V : Matrix Readout (Fin 2) ℂ)
    (h : ∀ o j, U o (0, j) = V o j) : U * zeroEmbedding = V := by
  ext o j
  simp [Matrix.mul_apply, zeroEmbedding, mul_ite, h]

/-- The diagonal of the isometric image gives the trace rule for the corresponding effect. -/
theorem diagonal_eq_trace (V : Matrix Readout (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (o : Readout) :
    ((V * ρ) * Vᴴ) o o = (ρ * rowEffect V o).trace := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag_apply,
    rowEffect]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The contract for the occupied columns and physical readout of a four-outcome qubit POVM. -/
def TwoQubitReadout : Prop :=
  ∀ (φ : Readout → Fin 2 → ℂ), (∑ o, rowEffect (braMatrix φ) o = 1) →
    ∃ U : Matrix Readout Readout ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ o j, U o (0, j) = star (φ o j)) ∧
      ∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (o : Readout),
        (U * (zeroEmbedding * ρ * zeroEmbeddingᴴ) * Uᴴ) o o =
          (ρ * rowEffect (braMatrix φ) o).trace

/-- A complete rank-one qubit family has a two-qubit dilation that realizes its Born trace. -/
theorem two_qubit_readout : TwoQubitReadout := by
  intro φ h
  let V := braMatrix φ
  let emb : Fin 2 → Readout := fun j => (0, j)
  have hemb : Function.Injective emb := fun _ _ h => congrArg Prod.snd h
  obtain ⟨U, hUleft, hUright, hcol⟩ :=
    exists_unitary_extend_cols V emb hemb (isometry_of_effect_sum V h)
  refine ⟨U, hUleft, hUright, hcol, fun ρ o => ?_⟩
  have occupied := mul_zeroEmbedding U V hcol
  have compose : U * (zeroEmbedding * ρ * zeroEmbeddingᴴ) * Uᴴ =
      ((U * zeroEmbedding) * ρ) * (U * zeroEmbedding)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [compose, occupied]
  exact diagonal_eq_trace V ρ o

end Qatlib.Papers.ICPOVMOpt24.Dilation
