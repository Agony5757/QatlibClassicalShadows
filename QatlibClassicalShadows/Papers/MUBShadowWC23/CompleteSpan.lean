/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MUBShadowWC23.UniformChannel
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Informational completeness of uniform MUB readout

[MUBShadowWC23], Appendix A(a), extends its trace calculation to every input.
A complete MUB family spans the operators because the identity and the
projector differences within each basis form a linearly independent family
of the full matrix-space dimension.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.MUBShadowWC23.UniformChannel

open scoped BigOperators
open Matrix

/-- The identity and one projector difference for each nonterminal outcome of each basis. -/
def frameVectors {n : ℕ} (frame : MubProjectors (n + 1)) :
    Unit ⊕ (Fin (n + 2) × Fin n) → Operator (n + 1)
  | .inl _ => 1
  | .inr (j, k) => frame.atom j k.castSucc - frame.atom j (Fin.last n)

/-- Pairing the nonterminal outcome with a projector difference reads the corresponding
coordinate and vanishes for all other differences. -/
theorem difference_coordinate {n : ℕ} (frame : MubProjectors (n + 1))
    (coordinate x : Fin (n + 2) × Fin n) :
    (frameVectors frame (.inr x) * frame.atom coordinate.1 coordinate.2.castSucc).trace =
      if x = coordinate then 1 else 0 := by
  rcases coordinate with ⟨j, k⟩
  rcases x with ⟨a, b⟩
  simp only [frameVectors, sub_mul, Matrix.trace_sub, frame.gram]
  by_cases same : j = a
  · subst a
    simp [Fin.castSucc_ne_last, eq_comm]
  · have reversed : a ≠ j := Ne.symm same
    simp [same, reversed]

/-- The frame vectors are independent. The trace gives the identity coefficient, and
the remaining coefficient probes are actual outcome trace pairings. -/
theorem frame_vectors_independent {n : ℕ} (frame : MubProjectors (n + 1)) :
    LinearIndependent ℂ (frameVectors frame) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hzero i
  let diff := fun x : Fin (n + 2) × Fin n => frameVectors frame (.inr x)
  have hs : coeff (.inl ()) • (1 : Operator (n + 1)) +
      ∑ x, coeff (.inr x) • diff x = 0 := by
    simpa only [Fintype.sum_sum_type, Fintype.sum_unique, frameVectors, diff] using hzero
  have ht := congrArg Matrix.trace hs
  have hid : coeff (.inl ()) = 0 := by
    have hterm : ∀ x, (diff x).trace = 0 := by
      rintro ⟨j, k⟩
      simp [diff, frameVectors, Matrix.trace_sub, frame.atomTrace]
    simp only [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, hterm, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.trace_zero] at ht
    have hdim : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact (mul_eq_zero.mp ht).resolve_right hdim
  cases i with
  | inl u =>
      cases u
      exact hid
  | inr x =>
      have hreduced : ∑ y, coeff (.inr y) • diff y = 0 := by simpa [hid] using hs
      have hp := congrArg (fun M : Operator (n + 1) =>
        (M * frame.atom x.1 x.2.castSucc).trace) hreduced
      change ((∑ y, coeff (.inr y) • diff y) * frame.atom x.1 x.2.castSucc).trace = _
        at hp
      simp only [Matrix.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
        diff, difference_coordinate, smul_eq_mul, Matrix.zero_mul, Matrix.trace_zero] at hp
      simpa [mul_ite] using hp

/-- The frame vectors span the entire operator space by the dimension formula for matrices. -/
theorem frame_vectors_span {n : ℕ} (frame : MubProjectors (n + 1)) :
    Submodule.span ℂ (Set.range (frameVectors frame)) = ⊤ := by
  apply LinearIndependent.span_eq_top_of_card_eq_finrank (frame_vectors_independent frame)
  simp [Operator, Module.finrank_matrix]
  ring

/-- The unweighted map adds the trace component on the full matrix space. -/
theorem numerator_all {n : ℕ} (frame : MubProjectors (n + 1)) :
    numerator frame = addTrace := by
  have hatom (j : Fin (n + 2)) (k : Fin (n + 1)) :
      numerator frame (frame.atom j k) = addTrace (frame.atom j k) := by
    rw [numerator_atom frame (Nat.succ_pos n)]
    simp [addTrace, frame.atomTrace]
  apply LinearMap.ext_on (frame_vectors_span frame)
  rintro _ ⟨x, rfl⟩
  cases x with
  | inl u =>
      change numerator frame 1 = addTrace 1
      let j : Fin (n + 2) := 0
      calc
        _ = numerator frame (∑ k, frame.atom j k) := by rw [frame.complete]
        _ = addTrace (∑ k, frame.atom j k) := by simp only [map_sum, hatom]
        _ = _ := by rw [frame.complete]
  | inr x =>
      simp only [frameVectors, map_sub, hatom]

/-- The source channel formula and inverse on every complex matrix, under the MUB
overlap and completeness identities, with no supplied spanning coefficients. -/
def CompleteUniformLaw : Prop :=
  ∀ (d : ℕ) (frame : MubProjectors d), 0 < d → ∀ input : Operator d,
    uniformChannel frame input = (1 / ((d : ℂ) + 1)) • (input + input.trace • 1) ∧
    uniformInverse (uniformChannel frame input) = input

/-- Informational completeness supplies the reconstruction identity in (A10) and (A11). -/
theorem complete_uniform_law : CompleteUniformLaw := by
  intro d frame hd input
  cases d with
  | zero => cases (Nat.not_lt_zero _ hd)
  | succ n =>
      have hforward :
          uniformChannel frame input = (1 / (((n + 1 : ℕ) : ℂ) + 1)) •
            (input + input.trace • 1) := by
        unfold uniformChannel
        rw [numerator_all]
        rfl
      refine ⟨hforward, ?_⟩
      have hsize : (((n + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      rw [hforward]
      unfold uniformInverse
      have htrace : ((1 / (((n + 1 : ℕ) : ℂ) + 1)) •
          (input + input.trace • (1 : Operator (n + 1)))).trace = input.trace := by
        rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [smul_eq_mul]
        rw [one_div]
        calc
          _ = (((n + 1 : ℕ) : ℂ) + 1)⁻¹ * ((((n + 1 : ℕ) : ℂ) + 1) * input.trace) := by ring
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hsize, one_mul]
      rw [htrace, smul_smul, mul_one_div_cancel hsize, one_smul, add_sub_cancel_right]

end Qatlib.Papers.MUBShadowWC23.UniformChannel
