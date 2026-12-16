/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MeasuredPauliShadows
public import Qatlib.Concepts.ManyBody.Networks.MpsAdaptation.MpsTransfer.FermionMatchgateConjugation
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubeSymmetry
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Routed random Pauli readout and adjacent Majorana rotations

[SymAdjShadow24], Sections IV-C and IV-E, apply a product of local
measurement changes followed by a subsystem permutation and record the
computational bit string. The compiler section emits adjacent two-mode
transformations. We verify the permutation's readout semantics and the
Majorana action of supplied adjacent number-preserving gate words.

[Versioned source](https://arxiv.org/abs/2310.03071v3)
-/

@[expose] public section
namespace Qatlib.Papers.SymAdjShadow24

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.MpsAdaptation.MpsTransfer.Fermion
open Qatlib.Concepts.MpsAdaptation.MpsTransfer.FermionExt
open Qatlib.Concepts.MpsAdaptation.MpsTransfer.FermionMatchgateConjugation
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner

/-- The bit string read in the original coordinates by a subsystem permutation. -/
def readoutPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Reg n) where
  toFun x := fun i => x (π i)
  invFun x := fun i => x (π.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Subsystem symmetrization applies the tensor product of chosen local basis changes before
the readout permutation, as in the matrix product in Section IV-C. -/
noncomputable def symmetrizedRotation {n : ℕ} (π : Equiv.Perm (Fin n))
    (axis : Fin n → Fin 3) : Matrix (Reg n) (Reg n) ℂ :=
  (readoutPerm π).permMatrix ℂ * pauliProductDensity (fun i => pauliBasisMatrix (axis i))

/-- The terminal Born weight of a routed outcome is the weight of the corresponding original
bit string, with the same chosen local bases. No product-state hypothesis is needed. -/
theorem routed_born_law {n : ℕ} (π : Equiv.Perm (Fin n)) (axis : Fin n → Fin 3)
    (ψ : Reg n → ℂ) (record : Reg n) :
    ‖(symmetrizedRotation π axis *ᵥ ψ) record‖ ^ 2 =
      ‖(pauliProductDensity (fun i => pauliBasisMatrix (axis i)) *ᵥ ψ)
        (fun i => record (π i))‖ ^ 2 := by
  rw [symmetrizedRotation, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  rfl

/-- The subsystem relabeling retains the number of true outcomes. -/
theorem routed_record_weight {n : ℕ} (π : Equiv.Perm (Fin n)) (record : Reg n) :
    cubeHamming (readoutPerm π record) = cubeHamming record :=
  cube_hamming_permutation record π

/-- A two-mode gate used by an adjacent rotation word carries its wire-distance witness. -/
structure AdjacentRotation (n : ℕ) where
  left : Fin n
  right : Fin n
  adjacent : right.val = left.val + 1
  generator : Matrix (Fin 2) (Fin 2) ℂ
  skew : generatorᴴ = -generator

/-- The emitted adjacent circuit in the library's number-preserving matchgate syntax. -/
def adjacentWord {n : ℕ} (word : List (AdjacentRotation n)) : MatchGateCircuit n :=
  word.map (fun gate => (gate.left, gate.right, gate.generator))

/-- The emitted gates are well formed because their adjacent modes are distinct and each
generator is anti-Hermitian. -/
theorem adjacent_word_well_formed {n : ℕ} (word : List (AdjacentRotation n)) :
    ∀ gate ∈ adjacentWord word, matchGateWellFormed gate := by
  intro gate hg
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hg
  refine ⟨?_, g.skew⟩
  change g.left ≠ g.right
  intro h
  have hval := congrArg Fin.val h
  rw [g.adjacent] at hval
  exact Nat.succ_ne_self _ hval.symm

/-- The adjacent physical circuit acts unitarily and its pullback of every Majorana operator
is exactly the row combination of the accumulated Majorana frame. -/
theorem adjacent_rotation_readout {n : ℕ} (word : List (AdjacentRotation n))
    (a : Fin (2 * n)) :
    matchGateCircuitOp (adjacentWord word) ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
    (matchGateCircuitOp (adjacentWord word))ᴴ * majorana a *
      matchGateCircuitOp (adjacentWord word) =
      majoranaInBasis (frameRotationRun (adjacentWord word)) a := by
  have h := adjacent_word_well_formed word
  exact ⟨matchGateCircuitOp_mem_unitaryGroup _ (fun g hg => (h g hg).2),
    matchGateCircuit_conj_majorana _ h a⟩

end Qatlib.Papers.SymAdjShadow24
