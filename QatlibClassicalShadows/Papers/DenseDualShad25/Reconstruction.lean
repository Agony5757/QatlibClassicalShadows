/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState

/-!
# DDB measurement channel and its reconstruction

Theorem 1 of [Wang, arXiv:2408.16244v6](https://arxiv.org/abs/2408.16244v6)
defines the dense-dual-basis (DDB) measurement channel `M` in Eq. (3) and its
inverse reconstruction channel in Eq. (4). In the printed formula the trace
correction is outside the outer `2d` factor, matching the worked cases in
Eqs. (31)–(33) of the supplemental material. This module proves the two-sided
inverse laws for `reconstruct`. It also considers the alternative bracketing
`traceInsideReconstruct`, with the trace correction inside the `2d` factor,
and proves that this different formula is not an inverse.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
open scoped ComplexOrder

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.DenseDualShad25.Reconstruction

/-- Diagonal part `∑ₖ ρₖₖ Pₖ` in the computational basis. -/
noncomputable def diagPart {d : ℕ} (ρ : Operator d) : Operator d :=
  fun i j => if i = j then ρ i i else 0

/-- The DDB measurement channel in Theorem 1, Eq. (3), of arXiv:2408.16244v6. -/
noncomputable def channel {d : ℕ} (ρ : Operator d) : Operator d :=
  (2 * (d : ℂ))⁻¹ • (ρ + ρ.trace • (1 : Operator d) + ((d : ℂ) - 1) • diagPart ρ)

/-- The reconstruction channel of Theorem 1, Eq. (4), with the trace correction
outside the `2d` factor as required by Eqs. (31)–(33) of the supplemental
material. This is the two-sided inverse of `channel`. -/
noncomputable def reconstruct {d : ℕ} (ρ : Operator d) : Operator d :=
  (2 * (d : ℂ)) • ρ - (2 * ((d : ℂ) - 1)) • diagPart ρ -
    (ρ.trace / d) • (1 : Operator d)

/-- The alternative trace-inside bracketing, which places `tr(ρ)/d` inside the `2d` factor.
This formula is not an inverse of `channel`; see `traceInside_reconstruct_channel_defect`. -/
noncomputable def traceInsideReconstruct {d : ℕ} (ρ : Operator d) : Operator d :=
  (2 * (d : ℂ)) • (ρ - (((d : ℂ) - 1) / d) • diagPart ρ -
    (ρ.trace / d) • (1 : Operator d))

/-- The diagonal part reads off the diagonal entries of an operator. -/
@[simp] theorem diagPart_apply {d : ℕ} (ρ : Operator d) (i j : Fin d) :
    diagPart ρ i j = if i = j then ρ i i else 0 := rfl

/-- The diagonal part of the identity is the identity. -/
@[simp] theorem diagPart_one {d : ℕ} : diagPart (1 : Operator d) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [diagPart, h, Matrix.one_apply]

/-- The diagonal part is additive. -/
@[simp] theorem diagPart_add {d : ℕ} (A B : Operator d) :
    diagPart (A + B) = diagPart A + diagPart B := by
  ext i j
  by_cases h : i = j <;> simp [diagPart, h]

/-- The diagonal part is subtractive. -/
@[simp] theorem diagPart_sub {d : ℕ} (A B : Operator d) :
    diagPart (A - B) = diagPart A - diagPart B := by
  ext i j
  by_cases h : i = j <;> simp [diagPart, h]

/-- The diagonal part commutes with scalar multiplication. -/
@[simp] theorem diagPart_smul {d : ℕ} (a : ℂ) (A : Operator d) :
    diagPart (a • A) = a • diagPart A := by
  ext i j
  by_cases h : i = j <;> simp [diagPart, h]

/-- The diagonal part is idempotent. -/
@[simp] theorem diagPart_idem {d : ℕ} (A : Operator d) :
    diagPart (diagPart A) = diagPart A := by
  ext i j
  by_cases h : i = j <;> simp [diagPart, h]

/-- The trace of the diagonal part is the full trace. -/
@[simp] theorem trace_diagPart {d : ℕ} (A : Operator d) :
    (diagPart A).trace = A.trace := by
  simp [Matrix.trace, diagPart]

/-- The trace of the `d`-dimensional identity is `d`. -/
@[simp] theorem trace_one_op {d : ℕ} : (1 : Operator d).trace = (d : ℂ) := by
  rw [Matrix.trace_one, Fintype.card_fin]

/-- The DDB channel preserves the trace. -/
theorem trace_channel {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    (channel ρ).trace = ρ.trace := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [channel, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    trace_diagPart, smul_eq_mul]
  field_simp [hdC]
  ring

/-- The diagonal part of the DDB channel in terms of the input diagonal and trace. -/
theorem diagPart_channel {d : ℕ} (ρ : Operator d) :
    diagPart (channel ρ) =
      (2 * (d : ℂ))⁻¹ • ((d : ℂ) • diagPart ρ + ρ.trace • (1 : Operator d)) := by
  simp only [channel, diagPart_smul, diagPart_add, diagPart_one, diagPart_idem]
  module

/-- The trace of the alternative trace-inside bracketing reconstruction. -/
theorem trace_traceInside {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    (traceInsideReconstruct ρ).trace = -2 * ((d : ℂ) - 1) * ρ.trace := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [traceInsideReconstruct, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, trace_diagPart, smul_eq_mul]
  field_simp [hdC]
  ring_nf

/-- The diagonal part of the alternative trace-inside bracketing reconstruction. -/
theorem diagPart_traceInside {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    diagPart (traceInsideReconstruct ρ) =
      (2 : ℂ) • diagPart ρ - (2 * ρ.trace) • (1 : Operator d) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [traceInsideReconstruct, diagPart_smul, diagPart_sub, diagPart_one, diagPart_idem]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, diagPart_apply]
  by_cases hij : i = j
  · subst hij
    simp
    field_simp [hdC]
    ring
  · simp [hij]

/-- The alternative trace-inside bracketing fails to invert `channel` on the left by a trace
term: in every positive dimension it returns `ρ - ((2d - 1)/d) tr(ρ) · I`. -/
theorem traceInside_reconstruct_channel_defect {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    traceInsideReconstruct (channel ρ) =
      ρ - (((2 * (d : ℂ) - 1) / d) * ρ.trace) • (1 : Operator d) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht := trace_channel hd ρ
  have hdpart := diagPart_channel (d := d) ρ
  rw [traceInsideReconstruct]
  rw [hdpart, ht]
  rw [channel]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
    field_simp [hdC]
    ring
  · simp [hij]
    field_simp [hdC]

/-- The alternative trace-inside bracketing fails to invert `channel` on the right by the same
trace term. -/
theorem traceInside_channel_reconstruct_defect {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    channel (traceInsideReconstruct ρ) =
      ρ - (((2 * (d : ℂ) - 1) / d) * ρ.trace) • (1 : Operator d) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht := trace_traceInside hd ρ
  have hdpart := diagPart_traceInside hd ρ
  rw [channel]
  rw [ht, hdpart]
  rw [traceInsideReconstruct]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
    field_simp [hdC]
    ring
  · simp [hij]
    field_simp [hdC]

/-- The alternative trace-inside bracketing is not a left inverse of the DDB channel. -/
theorem traceInside_reconstruct_channel_statement_false :
    ¬ (∀ (d : ℕ) (_hd : 0 < d) (ρ : Operator d),
        traceInsideReconstruct (channel ρ) = ρ) := by
  intro h
  have h1 := h 2 (by norm_num) (1 : Operator 2)
  have h2 := traceInside_reconstruct_channel_defect (d := 2) (by norm_num) (1 : Operator 2)
  rw [h1] at h2
  simp at h2
  have h00 := congrFun (congrFun h2 0) 0
  simp at h00
  norm_num at h00

/-- The alternative trace-inside bracketing is not a right inverse of the DDB channel. -/
theorem traceInside_channel_reconstruct_statement_false :
    ¬ (∀ (d : ℕ) (_hd : 0 < d) (ρ : Operator d),
        channel (traceInsideReconstruct ρ) = ρ) := by
  intro h
  have h1 := h 2 (by norm_num) (1 : Operator 2)
  have h2 := traceInside_channel_reconstruct_defect (d := 2) (by norm_num) (1 : Operator 2)
  rw [h1] at h2
  simp at h2
  have h00 := congrFun (congrFun h2 0) 0
  simp at h00
  norm_num at h00

/-- The printed reconstruction is a left inverse of the DDB measurement channel
in every positive dimension. -/
theorem reconstruct_channel {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    reconstruct (channel ρ) = ρ := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht := trace_channel hd ρ
  have hdpart := diagPart_channel (d := d) ρ
  rw [reconstruct]
  rw [hdpart, ht]
  rw [channel]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    diagPart_apply]
  by_cases hij : i = j
  · subst hij
    simp
    field_simp [hdC]
    ring
  · simp [hij]
    field_simp [hdC]

/-- The trace of the printed reconstruction equals the input trace. -/
theorem trace_reconstruct {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    (reconstruct ρ).trace = ρ.trace := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [reconstruct, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, trace_diagPart, smul_eq_mul]
  field_simp [hdC]
  ring

/-- The diagonal part of the printed reconstruction. -/
theorem diagPart_reconstruct {d : ℕ} (ρ : Operator d) :
    diagPart (reconstruct ρ) =
      (2 : ℂ) • diagPart ρ - (ρ.trace / d) • (1 : Operator d) := by
  simp only [reconstruct, diagPart_sub, diagPart_smul, diagPart_one, diagPart_idem]
  module

/-- The printed reconstruction is a right inverse of the DDB measurement channel
in every positive dimension. -/
theorem channel_reconstruct {d : ℕ} (hd : 0 < d) (ρ : Operator d) :
    channel (reconstruct ρ) = ρ := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht := trace_reconstruct hd ρ
  have hdpart := diagPart_reconstruct (d := d) ρ
  rw [channel]
  rw [ht, hdpart]
  rw [reconstruct]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    diagPart_apply]
  by_cases hij : i = j
  · subst hij
    simp
    field_simp [hdC]
    ring
  · simp [hij]
    field_simp [hdC]

end Qatlib.Papers.DenseDualShad25.Reconstruction
