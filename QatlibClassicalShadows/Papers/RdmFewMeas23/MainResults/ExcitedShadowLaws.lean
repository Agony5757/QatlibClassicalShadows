/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.RdmFewMeas23.MainResults.SettingRecords
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Pair records and variational energy bounds for excited-state shadows

These statements use the observable in Eq. (11), the resulting diagonal
pair correlators, and the feasible-set argument in Section II.B of the
[fixed preprint](https://arxiv.org/abs/2408.11025v1).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.RdmFewMeas23.MainResults

open Matrix Qatlib
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Papers.RdmShadowOpt24.MainResults
open scoped BigOperators Matrix

/-- A computational record supplies all pair occupations, and at a realized orbital
rotation their means are the corresponding diagonals with the adjoint on the right. -/
def RotatedPairRecordLaw : Prop :=
  ∀ (n : ℕ) (ρ : MState (Reg n)) (U : Matrix (Reg n) (Reg n) ℂ)
    (u : Matrix (Fin n) (Fin n) ℂ),
    U * Uᴴ = 1 → ActsOnCreation U u →
    ∀ pq : {pq : Fin n × Fin n // pq.1 ≠ pq.2},
      (∑ x : Reg n, if occupationPairs x pq then (U * ρ.M.mat * Uᴴ) x x else 0) =
        (orderedPairRotation u * pairDensity ρ.M.mat * (orderedPairRotation u)ᴴ) pq.1 pq.1

/-- Transport the actual shared occupation record to the source's corrected diagonal observable. -/
theorem rotated_pair_record_law : RotatedPairRecordLaw := by
  intro n ρ U u hU hu pq
  rw [← congrFun (occupation_pairs_means ρ.M.mat U) pq]
  exact shadow_diagonal_adjoint ρ.M.mat U u hU hu pq.1

/-- The infimum of the objective over valid reduced states satisfying the selected windows. -/
def energyBound {S P X : Type} (settings : Set S) (valid : Set X) (predict : X → S → P → ℝ)
    (observed error : S → P → ℝ) (energy : X → ℝ) : ℝ :=
  sInf (energy '' (ShadowWindows settings predict observed error ∩ valid))

/-- If the given target is feasible even after adding settings, then the resulting lower
energy bound increases and stays below the target energy. -/
def VariationalWindowLaw : Prop :=
  ∀ (S P X : Type) (s t : Set S), s ⊆ t →
    ∀ (valid : Set X) (predict : X → S → P → ℝ) (observed error : S → P → ℝ)
      (energy : X → ℝ) (x : X),
    BddBelow (energy '' valid) → x ∈ valid →
    (∀ i ∈ t, ∀ pair, |predict x i pair - observed i pair| ≤ error i pair) →
      energyBound s valid predict observed error energy ≤ energyBound t valid predict observed error energy ∧
      energyBound t valid predict observed error energy ≤ energy x

/-- The nested-window argument applies to exact zero-width windows and to covered noise bands. -/
theorem variational_window_law : VariationalWindowLaw := by
  intro S P X s t hst valid predict observed error energy x bounded hx fits
  let xs := ShadowWindows s predict observed error ∩ valid
  let xt := ShadowWindows t predict observed error ∩ valid
  have inside : x ∈ xt := true_in_constrained_windows t valid predict observed error x hx fits
  have included : xt ⊆ xs := by
    intro y hy
    exact ⟨shadow_windows_antitone hst predict observed error hy.1, hy.2⟩
  have boundedS : BddBelow (energy '' xs) := bounded.mono (Set.image_mono fun _ hy => hy.2)
  have boundedT : BddBelow (energy '' xt) := boundedS.mono (Set.image_mono included)
  have member : energy x ∈ energy '' xt := ⟨x,inside,rfl⟩
  change sInf (energy '' xs) ≤ sInf (energy '' xt) ∧ sInf (energy '' xt) ≤ energy x
  refine ⟨le_csInf ⟨energy x,member⟩ ?_, csInf_le boundedT member⟩
  intro z hz
  exact csInf_le boundedS ((Set.image_mono included) hz)

end Qatlib.Papers.RdmFewMeas23.MainResults
