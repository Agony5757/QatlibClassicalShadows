/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform shadow reconstruction from mutually unbiased projectors

[MUBShadowWC23], Appendix A, computes the reconstruction channel from
the trace overlaps between projectors in a complete family of bases.
An informative family expresses the input matrix as a finite linear
combination of these projectors. The formula follows by proving the
channel's action on each projector and extending it linearly.
-/

namespace Qatlib.Papers.MUBShadowWC23.UniformChannel

open scoped BigOperators
open Matrix

/-- Complex operators on a finite computational register. -/
abbrev Operator (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The trace identities of a complete family of mutually unbiased bases. -/
structure MubProjectors (d : ℕ) where
  /-- The projective measurement outcomes indexed by basis and outcome. -/
  atom : Fin (d + 1) → Fin d → Operator d
  /-- Each projective basis resolves the identity. -/
  complete : ∀ j, ∑ k, atom j k = 1
  /-- Each basis outcome is a rank-one projector of trace one. -/
  atomTrace : ∀ j k, (atom j k).trace = 1
  /-- Orthogonal outcomes in the same basis and unbiased overlaps between different bases. -/
  gram : ∀ a b j k, (atom a b * atom j k).trace =
    if j = a then (if k = b then 1 else 0) else 1 / (d : ℂ)

/-- One physical trace coefficient multiplied by its recorded projector. -/
def outcomeMap {d : ℕ} (projector : Operator d) : Operator d →ₗ[ℂ] Operator d where
  toFun input := (input * projector).trace • projector
  map_add' left right := by rw [add_mul, trace_add, add_smul]
  map_smul' scalar input := by
    rw [smul_mul_assoc, trace_smul, smul_smul]
    rfl

/-- The unweighted reconstruction contribution of one measured basis. -/
noncomputable def basisMap {d : ℕ} (frame : MubProjectors d) (j : Fin (d + 1)) :
    Operator d →ₗ[ℂ] Operator d := ∑ k, outcomeMap (frame.atom j k)

/-- The unweighted sum over all choices of bases and their Born outcomes. -/
noncomputable def numerator {d : ℕ} (frame : MubProjectors d) : Operator d →ₗ[ℂ] Operator d :=
  ∑ j, basisMap frame j

/-- Basis contributions are the sum of physical trace pairings. -/
theorem basis_map_apply {d : ℕ} (frame : MubProjectors d) (j : Fin (d + 1))
    (input : Operator d) :
    basisMap frame j input = ∑ k, (input * frame.atom j k).trace • frame.atom j k := by
  simp [basisMap, outcomeMap, LinearMap.sum_apply]

/-- Averaging along the same basis preserves the chosen rank-one projector. -/
theorem same_basis_atom {d : ℕ} (frame : MubProjectors d) (a : Fin (d + 1)) (b : Fin d) :
    basisMap frame a (frame.atom a b) = frame.atom a b := by
  rw [basis_map_apply, Finset.sum_eq_single b]
  · simp [frame.gram]
  · intro k _ different
    simp [frame.gram, different]
  · simp

/-- Every other basis contributes the completely mixed matrix on the chosen projector. -/
theorem other_basis_atom {d : ℕ} (frame : MubProjectors d) (a j : Fin (d + 1)) (b : Fin d)
    (different : j ≠ a) :
    basisMap frame j (frame.atom a b) = (1 / (d : ℂ)) • (1 : Operator d) := by
  simp_rw [basis_map_apply, frame.gram, ite_eq_right different, ← Finset.smul_sum, frame.complete]

/-- There are exactly d other bases, whose contributions sum to the identity. -/
theorem numerator_atom {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (a : Fin (d + 1)) (b : Fin d) :
    numerator frame (frame.atom a b) = frame.atom a b + 1 := by
  unfold numerator
  rw [LinearMap.sum_apply, ← Finset.sum_erase_add Finset.univ
    (fun j => basisMap frame j (frame.atom a b)) (Finset.mem_univ a), same_basis_atom]
  have hconst : (∑ j ∈ Finset.univ.erase a, basisMap frame j (frame.atom a b)) = 1 := by
    have hc : (Finset.univ.erase a).card = d := by simp
    have hcast : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    calc
      (∑ j ∈ Finset.univ.erase a, basisMap frame j (frame.atom a b)) =
          ∑ _j ∈ Finset.univ.erase a, (1 / (d : ℂ)) • (1 : Operator d) :=
        Finset.sum_congr rfl fun j hj => other_basis_atom frame a j b (Finset.mem_erase.mp hj).1
      _ = 1 := by
        rw [Finset.sum_const, hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            mul_one_div_cancel hcast, one_smul]
  rw [hconst, add_comm]

/-- The uniform numerator acts as adding the trace to the identity component. -/
def addTrace {d : ℕ} : Operator d →ₗ[ℂ] Operator d where
  toFun input := input + input.trace • (1 : Operator d)
  map_add' left right := by rw [trace_add, add_smul]; abel
  map_smul' scalar input := by
    rw [trace_smul, smul_add, smul_smul]
    rfl

/-- Appendix A's uniform numerator follows on every informationally complete expansion. -/
theorem numerator_expansion {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (input : Operator d) (coeff : Fin (d + 1) → Fin d → ℂ)
    (expansion : input = ∑ j, ∑ k, coeff j k • frame.atom j k) :
    numerator frame input = input + input.trace • 1 := by
  change numerator frame input = addTrace input
  rw [expansion]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [numerator_atom frame hd j k]
  simp [addTrace, frame.atomTrace]

/-- The uniform measurement channel samples each of the d+1 settings equally. -/
noncomputable def uniformChannel {d : ℕ} (frame : MubProjectors d) (input : Operator d) :
    Operator d := (1 / ((d : ℂ) + 1)) • numerator frame input

/-- Eqs. (3) and (A11) multiply by d+1 and subtract the trace times the identity. -/
def uniformInverse {d : ℕ} (outcome : Operator d) : Operator d :=
  ((d : ℂ) + 1) • outcome - outcome.trace • 1

/-- The source inverse recovers any input with an expansion in the measured projectors. -/
theorem invert_uniform {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (input : Operator d) (coeff : Fin (d + 1) → Fin d → ℂ)
    (expansion : input = ∑ j, ∑ k, coeff j k • frame.atom j k) :
    uniformInverse (uniformChannel frame input) = input := by
  have hsize : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [uniformChannel, numerator_expansion frame hd input coeff expansion]
  unfold uniformInverse
  have htrace : ((1 / ((d : ℂ) + 1)) • (input + input.trace • (1 : Operator d))).trace =
      input.trace := by
    rw [trace_smul, trace_add, trace_smul, trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [htrace, smul_smul, mul_one_div_cancel hsize, one_smul, add_sub_cancel_right]

end Qatlib.Papers.MUBShadowWC23.UniformChannel
