/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# The negative eigenspace of the empirical shadow

Equation (1) of [BayesianShad20] averages the rank-one recorded effects.
Every vector in the kernel of the record analysis matrix is a
minus-one eigenvector of that shadow. Rank-nullity bounds the
dimension of the kernel by the number of records.
-/

namespace Qatlib.Papers.BayesianShad20.ShadowKernel

open Matrix Qatlib.Foundations.PureStateMath
open scoped BigOperators

/-- Each row is the bra of the associated recorded outcome vector. -/
def analysisMatrix {dim shots : ℕ} (records : Fin shots → Fin dim → ℂ) :
    Matrix (Fin shots) (Fin dim) ℂ := fun shot i => star (records shot i)

/-- The analysis Gram matrix is exactly the sum of the observed rank-one effects. -/
theorem gram_eq_effect_sum {dim shots : ℕ} (records : Fin shots → Fin dim → ℂ) :
    (analysisMatrix records)ᴴ * analysisMatrix records =
      ∑ shot, Matrix.vecMulVec (records shot) (star (records shot)) := by
  ext left right
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, analysisMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical inverse-channel estimate in the source's Eq. (1). -/
noncomputable def estimatedDensity {dim shots : ℕ} (records : Fin shots → Fin dim → ℂ) :
    Operator dim :=
  (((dim : ℂ) + 1) / shots) • ((analysisMatrix records)ᴴ * analysisMatrix records) - 1

/-- Each vector orthogonal to all records is an eigenvector with eigenvalue minus one. -/
theorem kernel_minus_one {dim shots : ℕ} (records : Fin shots → Fin dim → ℂ)
    (vector : Fin dim → ℂ) (orthogonal : analysisMatrix records *ᵥ vector = 0) :
    estimatedDensity records *ᵥ vector = -vector := by
  rw [estimatedDensity, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    orthogonal, Matrix.mulVec_zero, smul_zero, Matrix.one_mulVec, zero_sub]

/-- There is a subspace of dimension at least D minus M on which the estimate is minus identity. -/
theorem minus_one_subspace {dim shots : ℕ} (records : Fin shots → Fin dim → ℂ) :
    ∃ subspace : Submodule ℂ (Fin dim → ℂ),
      dim - shots ≤ Module.finrank ℂ subspace ∧
      ∀ vector ∈ subspace, estimatedDensity records *ᵥ vector = -vector := by
  let analysis := Matrix.mulVecLin (analysisMatrix records)
  refine ⟨LinearMap.ker analysis, ?_, ?_⟩
  · have rankNullity := LinearMap.finrank_range_add_finrank_ker analysis
    have rangeBound := (LinearMap.range analysis).finrank_le
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rankNullity rangeBound
    omega
  · intro vector membership
    exact kernel_minus_one records vector (LinearMap.mem_ker.1 membership)

end Qatlib.Papers.BayesianShad20.ShadowKernel
