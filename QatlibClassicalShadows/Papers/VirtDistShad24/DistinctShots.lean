/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace normalization of distinct-shot tensors

For Eq. (26) in the [fixed preprint](https://arxiv.org/pdf/2402.18829v2#page=6),
the slot-indexed distinct sample tuples are embeddings into the shot indices.
Each term has trace one, including when the snapshots are obtained by the
Clifford inverse of a trace-one measurement projector. Counting the terms
gives the normalizing coefficient and the trace of the printed expression.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.VirtDistShad24.DistinctShots

open Matrix

set_option autoImplicit false
set_option warningAsError true

/-- The local inverse in dimension `d`, including the single-qubit inverse at `d = 2`. -/
def inverseSnapshot {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) + 1) • P - 1

/-- The inverse of a normalized projector has trace one. -/
theorem inverse_snapshot_trace {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : P.trace = 1) : (inverseSnapshot P).trace = 1 := by
  simp [inverseSnapshot, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hP, smul_eq_mul]

/-- Tensor-product entries on the product basis, with one matrix factor per slot. -/
def slotTensor {a d : ℕ} (S : Fin a → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ :=
  fun i j => ∏ k, S k (i k) (j k)

/-- The trace of a tensor product equals the product of the traces of its factors. -/
theorem slot_tensor_trace {a d : ℕ} (S : Fin a → Matrix (Fin d) (Fin d) ℂ) :
    (slotTensor S).trace = ∏ k, (S k).trace := by
  simpa only [slotTensor, Matrix.trace, Matrix.diag_apply] using
    (Fintype.prod_sum (fun (k : Fin a) (j : Fin d) => S k j j)).symm

/-- The correctly normalized ordered coefficient for distinct shots. -/
def orderedWeight (N a : ℕ) : ℂ :=
  ((N - a).factorial : ℂ) / (N.factorial : ℂ)

/-- The factorial coefficient printed in the distinct-shot tensor expression. -/
def printedWeight (N a : ℕ) : ℂ :=
  ((N - a + 1).factorial : ℂ) / (N.factorial : ℂ)

/-- The printed weight is larger by the factor (N-a+1) than the ordered average weight. -/
theorem printed_weight_eq_scaled (N a : ℕ) :
    printedWeight N a = ((N - a + 1 : ℕ) : ℂ) * orderedWeight N a := by
  unfold printedWeight orderedWeight
  rw [Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]

/-- The ordered coefficient multiplied by the number of admissible tuples is one. -/
theorem ordered_weight_counts (N a : ℕ) (h : a ≤ N) :
    orderedWeight N a * (N.descFactorial a : ℂ) = 1 := by
  have hcount : ((N - a).factorial : ℂ) * (N.descFactorial a : ℂ) = (N.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  have hn : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  calc
    _ = (((N - a).factorial : ℂ) * (N.descFactorial a : ℂ)) / (N.factorial : ℂ) := by
      unfold orderedWeight
      ring
    _ = 1 := by rw [hcount, div_self hn]

/-- The operator obtained by weighting all tensor terms with distinct ordered shot indices. -/
def orderedTensorSum {N a d : ℕ} (S : Fin N → Matrix (Fin d) (Fin d) ℂ) (weight : ℂ) :
    Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ :=
  weight • ∑ indices : Fin a ↪ Fin N, slotTensor (fun k => S (indices k))

/-- Distinct ordered samples contribute one trace each, even when their snapshots differ. -/
theorem ordered_tensor_trace {N a d : ℕ} (S : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ i, (S i).trace = 1) (weight : ℂ) :
    (orderedTensorSum (a := a) S weight).trace = weight * (N.descFactorial a : ℂ) := by
  simp [orderedTensorSum, Matrix.trace_smul, Matrix.trace_sum, slot_tensor_trace, hS, smul_eq_mul]

/-- On ordered distinct indices, the normalized tensor has trace one and the printed
tensor has trace (N-a+1). -/
def OrderedNormalization : Prop :=
  ∀ (N a d : ℕ) (S : Fin N → Matrix (Fin d) (Fin d) ℂ),
    a ≤ N → (∀ i, (S i).trace = 1) →
      (orderedTensorSum (a := a) S (orderedWeight N a)).trace = 1 ∧
      (orderedTensorSum (a := a) S (printedWeight N a)).trace = ((N - a + 1 : ℕ) : ℂ)

/-- The exact normalization and the source trace both follow from the count of injections. -/
theorem ordered_normalization : OrderedNormalization := by
  intro N a d S h hS
  constructor
  · rw [ordered_tensor_trace S hS, ordered_weight_counts N a h]
  · rw [ordered_tensor_trace S hS, printed_weight_eq_scaled, mul_assoc,
      ordered_weight_counts N a h, mul_one]

/-- With four shots and two slots, the printed ordered tensor has trace three. -/
theorem printed_four_shots {d : ℕ} (S : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ i, (S i).trace = 1) :
    (orderedTensorSum (a := 2) S (printedWeight 4 2)).trace = 3 := by
  simpa using (ordered_normalization 4 2 d S (by decide) hS).2

/-- If the braces in the source index are read as unordered pairs, the same four-shot
counterexample has trace three halves. Any ordering of each tensor term has trace one. -/
theorem unordered_four_shots {ι : Type} [Fintype ι]
    (T : Finset (Fin 4) → Matrix ι ι ℂ) (hT : ∀ s, (T s).trace = 1) :
    (printedWeight 4 2 • ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, T s).trace =
      3 / 2 := by
  norm_num [Matrix.trace_smul, Matrix.trace_sum, hT, smul_eq_mul, Finset.card_powersetCard,
    printedWeight, Nat.choose, Nat.factorial]

end Qatlib.Papers.VirtDistShad24.DistinctShots
end
