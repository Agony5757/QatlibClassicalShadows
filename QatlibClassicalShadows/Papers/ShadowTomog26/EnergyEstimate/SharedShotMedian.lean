/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp

/-!
# Integer copy budget for shared-record median of means

Each block averages a fixed number of independent records. One copy
supplies the same record to every coordinate, so the simultaneous
confidence bound uses a union bound across scores and independence
only across copies. The copy count is the exact product of the block
size and the odd number of blocks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.ShadowTomog26.EnergyEstimate

/-- Each block uses at least one shot, and enough to reduce variance
to at most `ε² / 16`. -/
def medianBlockSize (v ε : ℝ) : ℕ := max 1 ⌈16 * v / ε ^ 2⌉₊

/-- The median is taken over `2 * medianHalfWidth k δ + 1` blocks. -/
def medianHalfWidth (k : ℕ) (δ : ℝ) : ℕ := ⌈Real.logb 4 ((k : ℝ) / δ)⌉₊

/-- Exact number of samples in the shared-record median-of-means run. -/
def medianShotBudget (k : ℕ) (v ε δ : ℝ) : ℕ :=
  (2 * medianHalfWidth k δ + 1) * medianBlockSize v ε

/-- Each block index and within-block index names one independent copy. -/
theorem median_shot_budget_eq_card (k : ℕ) (v ε δ : ℝ) :
    medianShotBudget k v ε δ =
      Fintype.card (Fin (2 * medianHalfWidth k δ + 1) × Fin (medianBlockSize v ε)) := by
  simp [medianShotBudget, Fintype.card_prod]

/-- A rectangular collection of independent blocks from one finite shot law. -/
def sharedShotLaw {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (r m : ℕ) :
    FinDist (Fin (2 * r + 1) → Fin m → X) :=
  blockRecordLaw r m (fun _ _ => p)

/-- The sorted median of the arithmetic block averages of a score. -/
def sharedShotMedian {X : Type} [Fintype X] [DecidableEq X] (f : X → ℝ) (r m : ℕ)
    (record : Fin (2 * r + 1) → Fin m → X) : ℝ :=
  sortedBlockMedian r (weightedBlock r m (fun _ _ => (m : ℝ)⁻¹) (fun _ _ => f) record)

private theorem block_size_pos (v ε : ℝ) : 0 < medianBlockSize v ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private theorem block_size_variance {v ε : ℝ} (hε : 0 < ε) :
    v / (medianBlockSize v ε : ℝ) ≤ ε ^ 2 / 16 := by
  have hN : 0 < (medianBlockSize v ε : ℝ) := by
    exact_mod_cast block_size_pos v ε
  have hceil : 16 * v / ε ^ 2 ≤ (medianBlockSize v ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h := (div_le_iff₀ (pow_pos hε 2)).mp hceil
  apply (div_le_iff₀ hN).mpr
  linarith

private theorem median_union_tail_le {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    (k : ℝ) * ((2 : ℝ) ^ (2 * medianHalfWidth k δ + 1) *
      (1 / 16 : ℝ) ^ (medianHalfWidth k δ + 1)) ≤ δ := by
  let r := medianHalfWidth k δ
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hceil : (k : ℝ) / δ ≤ (4 : ℝ) ^ (r : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (4 : ℝ)) (div_pos hk' hδ)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at hceil
  have hcoef : (2 : ℝ) ^ (2 * r + 1) * (1 / 16 : ℝ) ^ (r + 1) =
      (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ r := by
    rw [pow_succ, pow_mul, pow_succ]
    calc
      _ = (2 * (1 / 16 : ℝ)) * (((2 : ℝ) ^ 2) ^ r * (1 / 16 : ℝ) ^ r) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  change (k : ℝ) * ((2 : ℝ) ^ (2 * r + 1) * (1 / 16 : ℝ) ^ (r + 1)) ≤ δ
  rw [hcoef]
  calc
    _ ≤ (k : ℝ) * (1 / 4 : ℝ) ^ r := by
      gcongr
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    _ = (k : ℝ) / (4 : ℝ) ^ r := by rw [div_pow, one_pow, div_eq_mul_inv (k : ℝ), one_div]
    _ ≤ δ := by
      apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ) ^ r)).mpr
      simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp hceil

set_option backward.isDefEq.respectTransparency false in
/-- One shared shot stream simultaneously estimates a finite nonempty
family of means. The per-score variance upper bound determines shots
per block, and the logarithm of family size over confidence determines
the number of blocks. -/
theorem shared_shot_median_confidence {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] (p : FinDist X) (f : Z → X → ℝ)
    (μ : Z → ℝ) {v ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmean : ∀ z, p.expect (f z) = μ z) (hvariance : ∀ z, p.variance (f z) ≤ v) :
    let m := medianBlockSize v ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter
        (fun record => ∃ z, ε < |sharedShotMedian (f z) r m record - μ z|),
        (sharedShotLaw p r m).prob record) ≤ δ := by
  classical
  let m := medianBlockSize v ε
  let r := medianHalfWidth (Fintype.card Z) δ
  let w : Z → Fin (2 * r + 1) → Fin m → ℝ := fun _ _ _ => (m : ℝ)⁻¹
  let score : Z → Fin (2 * r + 1) → Fin m → X → ℝ := fun z _ _ => f z
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (block_size_pos v ε).ne'
  have hmean' : ∀ z j, ∑ b, w z j b * p.expect (score z j b) = μ z := by
    intro z j
    simp only [w, score, hmean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  have hvar' : ∀ z j, ∑ b, (w z j b) ^ 2 *
      p.expect (fun x => (score z j b x - p.expect (score z j b)) ^ 2) ≤ ε ^ 2 / 16 := by
    intro z j
    change (∑ _ : Fin m, (m : ℝ)⁻¹ ^ 2 * p.variance (f z)) ≤ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (m : ℝ) * ((m : ℝ)⁻¹ ^ 2 * p.variance (f z)) =
        p.variance (f z) / (m : ℝ) := by
      field_simp
    rw [he]
    exact (div_le_div_of_nonneg_right (hvariance z) (Nat.cast_nonneg m)).trans (block_size_variance hε)
  change (∑ record ∈ Finset.univ.filter
      (fun record => ∃ z, ε < |sharedShotMedian (f z) r m record - μ z|),
      (sharedShotLaw p r m).prob record) ≤ δ
  calc
    _ = ∑ ω ∈ Finset.univ.filter
        (fun ω => ∃ z, ε < |sortedBlockMedian r (weightedBlock r m (w z) (score z) ω) - μ z|),
        (blockRecordLaw r m (fun _ _ => p)).prob ω := by
      apply Finset.sum_congr
      · ext ω
        simp [sharedShotMedian, w, score]
      · exact fun _ _ => rfl
    _ ≤ _ := (heterogeneous_same_records_many_observables r m (fun _ _ => p) w score μ ε
      hε hmean' hvar').trans (median_union_tail_le Fintype.card_pos hδ)

end Qatlib.Papers.ShadowTomog26.EnergyEstimate
