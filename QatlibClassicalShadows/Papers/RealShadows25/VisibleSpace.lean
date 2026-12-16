/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The finite visible space of real classical shadows

The fixed arXiv:2410.23481v2, physical page 3, gives the finite channel
expression in Eq. (11). Its image is exactly the transpose-symmetric
space. Coordinates indexed by unordered pairs include the diagonal,
so Eq. (15)'s visible space has dimension d(d+1)/2. The computational
and plus/minus bases realize this frame on a single qubit.
-/

@[expose] public section
namespace Qatlib.Papers.RealShadows25.VisibleSpace

open Matrix
open scoped Matrix
set_option autoImplicit false
set_option warningAsError true

/-- The transpose-symmetric operator space specified in Eq. (15). -/
def symSpace (d : ℕ) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {A | A.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := fun ha hb => (IsSymm.add ha hb)
  smul_mem' := fun r _ ha => (IsSymm.smul ha r)

/-- Symmetric coordinates are indexed by unordered pairs, including the diagonal pairs. -/
def symCoordinates (d : ℕ) : symSpace d ≃ₗ[ℂ] (Sym2 (Fin d) → ℂ) where
  toFun A := Sym2.lift ⟨fun i j => A.val i j, fun i j => (IsSymm.apply A.prop j i)⟩
  invFun f := ⟨Matrix.of (fun i j => f s(i, j)), IsSymm.ext (fun i j => by
    change f s(j, i) = f s(i, j)
    rw [Sym2.eq_swap])⟩
  left_inv A := by
    apply Subtype.ext
    exact Matrix.ext (fun _ _ => rfl)
  right_inv f := funext (fun p => Sym2.inductionOn p (fun _ _ => rfl))
  map_add' A B := funext (fun p => Sym2.inductionOn p (fun _ _ => rfl))
  map_smul' r A := funext (fun p => Sym2.inductionOn p (fun _ _ => rfl))

/-- In dimension d, the visible space defined by transpose symmetry has d(d+1)/2 coordinates. -/
theorem visible_finrank (d : ℕ) : Module.finrank ℂ (symSpace d) = d * (d + 1) / 2 := by
  rw [(symCoordinates d).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- For a qubit the actual dimension is three, while the printed numerator gives one. -/
theorem visible_qubit_witness :
    Module.finrank ℂ (symSpace 2) = 3 ∧ (2 * (2 - 1) / 2 : ℕ) = 1 := by
  rw [visible_finrank]
  decide

/-- The finite operator expression on the right side of the source's Eq. (11). -/
noncomputable def orthChannel {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) + 2)⁻¹ • (trace A • (1 : Matrix (Fin d) (Fin d) ℂ) + (A + Aᵀ))

/-- The displayed channel expression only outputs transpose-symmetric matrices. -/
theorem orth_channel_sym {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (orthChannel A).IsSymm :=
  ((isSymm_one.smul (trace A)).add (isSymm_add_transpose_self A)).smul _

/-- Every transpose-symmetric matrix has an explicit preimage for the Eq. (11) expression. -/
theorem orth_channel_preimage {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsSymm) :
    orthChannel ((((d : ℂ) + 2) / 2) • B - (trace B / 2) • (1 : Matrix (Fin d) (Fin d) ℂ)) = B := by
  let C := (((d : ℂ) + 2) / 2) • B - (trace B / 2) • (1 : Matrix (Fin d) (Fin d) ℂ)
  change orthChannel C = B
  have hC : C.IsSymm := (hB.smul _).sub (isSymm_one.smul _)
  have htrace : trace C = trace B := by
    simp only [C, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have hden : (d : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show d + 2 ≠ 0 by omega)
  rw [orthChannel, hC.eq, htrace]
  ext i j
  simp only [C, smul_apply, sub_apply, add_apply, smul_eq_mul]
  field_simp
  ring

/-- The range of the displayed channel is precisely the symmetric space from Eq. (15). -/
theorem orth_channel_range (d : ℕ) :
    Set.range (@orthChannel d) = {B | B.IsSymm} := by
  ext B
  constructor
  · rintro ⟨A, rfl⟩
    exact orth_channel_sym A
  · intro h
    exact ⟨_, orth_channel_preimage B h⟩

/-- Every real rank-one measurement effect is transpose-symmetric. -/
theorem real_effect_sym {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.of fun i j => (v i : ℂ) * (v j : ℂ)).IsSymm :=
  IsSymm.ext (fun i j => mul_comm (v j : ℂ) (v i : ℂ))

/-- A transpose-antisymmetric component contributes zero Born weight to a real effect. -/
theorem skew_trace_zero {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℂ)
    (ha : Aᵀ = -A) (hp : P.IsSymm) : trace (A * P) = 0 := by
  have h : trace (A * P) = -trace (A * P) := by
    calc
      trace (A * P) = trace ((A * P)ᵀ) := (trace_transpose _).symm
      _ = trace (P * -A) := by rw [transpose_mul, hp.eq, ha]
      _ = _ := by rw [mul_neg, trace_neg, trace_mul_comm]
  linear_combination (1 / 2 : ℂ) * h

/-- Computational-basis readout effects for a qubit. -/
def zEffect (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then !![1, 0; 0, 0] else !![0, 0; 0, 1]

/-- Readout effects in the actual plus/minus real basis. -/
noncomputable def xEffect (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then !![1/2, 1/2; 1/2, 1/2] else !![1/2, -(1/2); -(1/2), 1/2]

/-- The measured frame from a uniform choice of the two real qubit bases. -/
noncomputable def qubitFrame (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ∑ b : Fin 2,
    (trace (A * zEffect b) • zEffect b + trace (A * xEffect b) • xEffect b)

/-- For one qubit, the actual real-basis frame gives the entire Eq. (11) channel. -/
theorem qubit_frame_eq (A : Matrix (Fin 2) (Fin 2) ℂ) : qubitFrame A = orthChannel A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitFrame, zEffect, xEffect, orthChannel, trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The range and dimension statements for the operator expression in Eq. (11). -/
def VisibleLaw : Prop :=
  ∀ d : ℕ, Set.range (@orthChannel d) = {B | B.IsSymm} ∧
    Module.finrank ℂ (symSpace d) = d * (d + 1) / 2

/-- Proposition 1's displayed channel has precisely the transpose-symmetric range. -/
theorem visible_law : VisibleLaw := fun d => ⟨orth_channel_range d, visible_finrank d⟩

end Qatlib.Papers.RealShadows25.VisibleSpace
end
