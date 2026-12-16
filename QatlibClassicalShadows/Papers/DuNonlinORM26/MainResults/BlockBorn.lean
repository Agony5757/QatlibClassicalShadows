/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.ProjectiveMoment
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.RotatedBornRecords
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Computational readout in the two eigenspaces of a dichotomic observable

Du et al., arXiv:2505.09206v2, Eqs. (8)–(11) and (B6)–(B10). The input can
have coherences between the two eigenspaces. The estimator retains all shots,
assigns zero weight to cross-block pairs, and measures each block's
unnormalized mass rather than conditioning on a block outcome.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DuNonlinORM26.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Matrix
open scoped BigOperators Matrix ComplexOrder

variable {p q : ℕ} {S : Type}

/-- Matrices in the direct sum of the positive and negative eigenspaces. -/
abbrev BlockOp (p q : ℕ) := Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ

/-- The dichotomic observable in its eigenbasis, with positive block first. -/
def blockSign : BlockOp p q := fromBlocks 1 0 0 (-1)

/-- The signed nonlinear trace of Eq. (9) is the difference of unnormalized compressed
purities, even when either cross-block coherence is present. -/
theorem dichotomic_trace (ρ : BlockOp p q) :
    ((blockSign * (ρ * ρ)).trace : ℂ) =
      (ρ.toBlocks₁₁ * ρ.toBlocks₁₁).trace - (ρ.toBlocks₂₂ * ρ.toBlocks₂₂).trace := by
  have b := fromBlocks_toBlocks ρ
  conv_lhs => rw [← b]
  rw [blockSign, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, add_zero, zero_add]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  change (ρ.toBlocks₁₁ * ρ.toBlocks₁₁).trace + (ρ.toBlocks₁₂ * ρ.toBlocks₂₁).trace -
      ((ρ.toBlocks₂₁ * ρ.toBlocks₁₂).trace + (ρ.toBlocks₂₂ * ρ.toBlocks₂₂).trace) = _
  rw [Matrix.trace_mul_comm ρ.toBlocks₁₂ ρ.toBlocks₂₁]
  simp only [Matrix.trace, Matrix.diag_apply]
  ring

/-- Convert sum-indexed coordinates to the ordinary computational register. -/
def register (ρ : BlockOp p q) : Operator (p + q) := ρ.reindex finSumFinEquiv finSumFinEquiv

/-- The randomized block-diagonal setting applied at every shot. -/
def blockSetting (U : S → Operator p) (V : S → Operator q) (s : S) : BlockOp p q :=
  fromBlocks (U s) 0 0 (V s)

/-- Relabeling the direct sum does not change matrix products. -/
private theorem register_mul (A B : BlockOp p q) : register (A * B) = register A * register B := by
  unfold register
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Relabeling the direct sum commutes with adjoint. -/
private theorem register_adjoint (A : BlockOp p q) : register Aᴴ = (register A)ᴴ := rfl

/-- A direct sum of actual unitaries is an actual unitary on the combined register. -/
theorem register_block_unitary (U : S → Operator p) (V : S → Operator q)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin p) ℂ) (hV : ∀ s, V s ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (s : S) : register (blockSetting U V s) ∈ Matrix.unitaryGroup (Fin (p+q)) ℂ := by
  have h₁ : U s * (U s)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU s)
  have h₂ : V s * (V s)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hV s)
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, ← register_adjoint, ← register_mul, blockSetting,
    fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h₁, h₂, Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv _

/-- The conditional full-register Born law in Protocol 1, in the computational basis. -/
noncomputable def blockBornLaw (U : S → Operator p) (V : S → Operator q)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin p) ℂ) (hV : ∀ s, V s ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (ρ : BlockOp p q) (hρ : IsDensityOperator (register ρ)) (s : S) : FinDist (Fin (p+q)) :=
  rotatedBornLaw (fun t => register (blockSetting U V t)) (register_block_unitary U V hU hV)
    (register ρ) hρ s

/-- Eq. (B9)'s positive-block probability is an entry of the rotated unnormalized compression. -/
theorem block_born_positive (U : S → Operator p) (V : S → Operator q)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin p) ℂ) (hV : ∀ s, V s ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (ρ : BlockOp p q) (hρ : IsDensityOperator (register ρ)) (s : S) (i : Fin p) :
    (blockBornLaw U V hU hV ρ hρ s).prob (finSumFinEquiv (Sum.inl i)) =
      ((U s * ρ.toBlocks₁₁ * (U s)ᴴ) i i).re := by
  rw [blockBornLaw, rotated_born_prob, ← register_adjoint, ← register_mul, ← register_mul]
  change ((blockSetting U V s * ρ * (blockSetting U V s)ᴴ)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))).re = _
  simp only [Equiv.symm_apply_apply]
  conv_lhs => rw [← fromBlocks_toBlocks ρ]
  simp [blockSetting, fromBlocks_multiply, fromBlocks_conjTranspose]

/-- Eq. (B9)'s negative-block probability is the corresponding unnormalized diagonal entry. -/
theorem block_born_negative (U : S → Operator p) (V : S → Operator q)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin p) ℂ) (hV : ∀ s, V s ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (ρ : BlockOp p q) (hρ : IsDensityOperator (register ρ)) (s : S) (i : Fin q) :
    (blockBornLaw U V hU hV ρ hρ s).prob (finSumFinEquiv (Sum.inr i)) =
      ((V s * ρ.toBlocks₂₂ * (V s)ᴴ) i i).re := by
  rw [blockBornLaw, rotated_born_prob, ← register_adjoint, ← register_mul, ← register_mul]
  change ((blockSetting U V s * ρ * (blockSetting U V s)ᴴ)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))).re = _
  simp only [Equiv.symm_apply_apply]
  conv_lhs => rw [← fromBlocks_toBlocks ρ]
  simp [blockSetting, fromBlocks_multiply, fromBlocks_conjTranspose]

/-- The actual dichotomic collision score of Eq. (11). -/
def blockScore : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → ℝ
  | .inl i, .inl j => if i = j then (p : ℝ) else -1
  | .inr i, .inr j => -(if i = j then (q : ℝ) else -1)
  | _, _ => 0

/-- The unnormalized rotated Born entry of a compressed block. -/
noncomputable def blockMass {d : ℕ} (A U : Operator d) (i : Fin d) : ℝ :=
  ((U * A * Uᴴ) i i).re

/-- Weighted probability of a same-block pair, with the dimension-scaled collision score. -/
noncomputable def collisionAt {d : ℕ} (A U : Operator d) : ℝ :=
  ∑ i, ∑ j, blockMass A U i * blockMass A U j * (if i = j then (d : ℝ) else -1)

variable [Fintype S]

/-- The full two-shot Born law of Protocol 1 has exactly the signed difference of
subnormalized collision masses. A cross-block pair has score zero. -/
theorem block_pair_expect (μ : FinDist S) (U : S → Operator p) (V : S → Operator q)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin p) ℂ) (hV : ∀ s, V s ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (ρ : BlockOp p q) (hρ : IsDensityOperator (register ρ)) :
    let P := blockBornLaw U V hU hV ρ hρ
    (sharedSettingPair μ P P).expect
      (fun z => blockScore (finSumFinEquiv.symm z.2.1) (finSumFinEquiv.symm z.2.2)) =
      μ.expect (fun s => collisionAt ρ.toBlocks₁₁ (U s) - collisionAt ρ.toBlocks₂₂ (V s)) := by
  intro P
  rw [shared_setting_pair_expect μ P P (fun _ a b => blockScore (finSumFinEquiv.symm a)
    (finSumFinEquiv.symm b))]
  simp only [FinDist.expect]
  refine Finset.sum_congr rfl fun s _ => congrArg (μ.prob s * ·) ?_
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Finset.mul_sum]
  have row (a : Fin p ⊕ Fin q) :
      (∑ b, (P s).prob (finSumFinEquiv a) * ((P s).prob b *
        blockScore a (finSumFinEquiv.symm b))) =
      ∑ b : Fin p ⊕ Fin q, (P s).prob (finSumFinEquiv a) *
        ((P s).prob (finSumFinEquiv b) * blockScore a b) := by
    rw [← finSumFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
  simp_rw [row]
  simp only [Fintype.sum_sum_type, blockScore, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  simp_rw [show ∀ i, (P s).prob (finSumFinEquiv (Sum.inl i)) =
      blockMass ρ.toBlocks₁₁ (U s) i from block_born_positive U V hU hV ρ hρ s,
    show ∀ i, (P s).prob (finSumFinEquiv (Sum.inr i)) =
      blockMass ρ.toBlocks₂₂ (V s) i from block_born_negative U V hU hV ρ hρ s]
  simp only [collisionAt, ← mul_assoc, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The signed collision kernel preserves the squared total mass term for unnormalized records. -/
private theorem collision_sum {d : ℕ} (x : Fin d → ℂ) :
    (∑ i, ∑ j, x i * x j * (if i = j then (d : ℂ) else -1)) =
      ((d : ℂ) + 1) * ∑ i, (x i)^2 - (∑ i, x i)^2 := by
  have term (i j : Fin d) : x i * x j * (if i = j then (d : ℂ) else -1) =
      (if i = j then ((d : ℂ) + 1) * x i ^ 2 else 0) - x i * x j := by
    by_cases h : i = j
    · subst j
      simp
      ring
    · simp [h]
  simp_rw [term, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- Every block unitary with the source project's finite second moments gives the exact
nonlinear mean for a Hermitian, possibly subnormalized compression. -/
theorem compressed_collision_mean {d : ℕ} (hd : 0 < d) (μ : FinDist S) (U : S → Operator d)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h2 : ∀ i : Fin d, HasProjectiveMoment μ (fun s => ensembleProjector U (s,i)))
    (A : Operator d) (hA : A.IsHermitian) :
    μ.expect (fun s => collisionAt A (U s)) = (A * A).trace.re := by
  let x (s : S) (i : Fin d) := (U s * A * (U s)ᴴ) i i
  have real_mass (s : S) (i : Fin d) : (blockMass A (U s) i : ℂ) = x s i := by
    have h : (U s * A * (U s)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
    apply Complex.ext
    · rfl
    · exact (Complex.conj_eq_iff_im.mp (h.apply i i)).symm
  have mass (s : S) : (∑ i, x s i) = A.trace := by
    change (U s * A * (U s)ᴴ).trace = A.trace
    have hu : (U s)ᴴ * U s = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU s)
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  have proj (s : S) (i : Fin d) : (A * ensembleProjector U (s,i)).trace = x s i := by
    rw [Matrix.trace_mul_comm, rotated_trace_diagonal]
  have moment (i : Fin d) : (∑ s, (μ.prob s : ℂ) * (x s i)^2) =
      (A.trace * A.trace + (A * A).trace) / ((d : ℂ) * ((d : ℂ) + 1)) := by
    simpa only [proj, pow_two, mul_assoc] using
      projective_moment_traces μ (fun s => ensembleProjector U (s,i)) (h2 i) A A
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have μsum : (∑ s, (μ.prob s : ℂ)) = 1 := by exact_mod_cast μ.sum_one
  have hcast (i j : Fin d) : (((if i=j then (d:ℝ) else -1) : ℝ) : ℂ) =
      (if i=j then (d:ℂ) else -1) := by split_ifs <;> simp
  have complex_mean : ((μ.expect (fun s => collisionAt A (U s)) : ℝ) : ℂ) = (A*A).trace := by
    rw [FinDist.expect]
    simp only [collisionAt, Complex.ofReal_sum, Complex.ofReal_mul, hcast, real_mass,
      collision_sum, mass, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, μsum, one_mul]
    have inner : (∑ s, (μ.prob s : ℂ) * ∑ i, (x s i)^2) =
        ∑ i : Fin d, ∑ s, (μ.prob s : ℂ) * (x s i)^2 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have move (s : S) : (μ.prob s : ℂ) * (((d:ℂ)+1) * ∑ i, (x s i)^2) =
        ((d:ℂ)+1) * ((μ.prob s : ℂ) * ∑ i, (x s i)^2) := by ring
    simp_rw [move]
    rw [← Finset.mul_sum, inner]
    simp_rw [moment]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re complex_mean

/-- The true two-shot nonlinear ORM estimator is unbiased at the finite second moment of each
block. A factorized distribution of the two settings is allowed by the marginal assumptions.
No fourth moment or finite-run concentration claim is needed for this identity. -/
theorem block_estimator_unbiased (hp : 0 < p) (hq : 0 < q)
    (μ : FinDist S) (U : S → Operator p) (V : S → Operator q)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin p) ℂ) (hV : ∀ s, V s ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (h2U : ∀ i : Fin p, HasProjectiveMoment μ (fun s => ensembleProjector U (s,i)))
    (h2V : ∀ i : Fin q, HasProjectiveMoment μ (fun s => ensembleProjector V (s,i)))
    (ρ : BlockOp p q) (hρ : IsDensityOperator (register ρ)) :
    let P := blockBornLaw U V hU hV ρ hρ
    (sharedSettingPair μ P P).expect
      (fun z => blockScore (finSumFinEquiv.symm z.2.1) (finSumFinEquiv.symm z.2.2)) =
      (blockSign * (ρ * ρ)).trace.re := by
  have hr : ρ.IsHermitian :=
    (Matrix.isHermitian_reindex_iff finSumFinEquiv).mp hρ.1.isHermitian
  have hA : ρ.toBlocks₁₁.IsHermitian := hr.submatrix Sum.inl
  have hB : ρ.toBlocks₂₂.IsHermitian := hr.submatrix Sum.inr
  dsimp only
  rw [block_pair_expect μ U V hU hV ρ hρ, dichotomic_trace, Complex.sub_re]
  have distribute (f g : S → ℝ) : μ.expect (fun s => f s - g s) = μ.expect f - μ.expect g := by
    simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib]
  rw [distribute, compressed_collision_mean hp μ U hU h2U _ hA,
    compressed_collision_mean hq μ V hV h2V _ hB]

end Qatlib.Papers.DuNonlinORM26.MainResults
