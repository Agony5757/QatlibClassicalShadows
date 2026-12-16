/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.SharedSettingRecords
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Variance of a randomly incomplete U-statistic

[ImprovedMoM24](https://arxiv.org/abs/2412.03381v1), §II.D, Eq. (26).
The design consists of independent uniform draws of size-`l` subsets of one
common record. Each subset itself has distinct indices. The statistic is the
arithmetic average of the sampled kernel scores. Its complete version averages
the same kernel over all size-`l` subsets.

The observation law has finite support. The result concerns the U-statistic
average; its use in a median estimator or a cyclic design requires further
arguments.
-/

@[expose] public section

namespace Qatlib.Papers.ImprovedMoM24.MainResults.IncompleteVariance

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The expectation of a function of a retained record and a conditional draw. -/
private theorem joint_expect {S A : Type} [Fintype S] [Fintype A]
    (μ : FinDist S) (p : S → FinDist A) (g : S × A → ℝ) :
    (jointLaw μ p).expect g = μ.expect (fun s => (p s).expect (fun a => g (s, a))) := by
  simp only [FinDist.expect, jointLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- One shared record and independent conditional draws give the total-variance formula
for the average of the draw scores. -/
private theorem conditional_average_variance {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (μ : FinDist S) (p : S → FinDist A) (f : S → A → ℝ)
    {m : ℕ} (hm : 0 < m) :
    (settingShots μ p m).variance (groupAverage f) =
      (jointLaw μ p).variance (fun z => f z.1 z.2) / (m : ℝ) +
        (1 - 1 / (m : ℝ)) * μ.variance (fun s => (p s).expect (f s)) := by
  rw [FinDist.variance_eq_expect_sq_sub, group_mean μ p f hm,
    FinDist.variance_eq_expect_sq_sub, FinDist.variance_eq_expect_sq_sub]
  change (jointLaw μ (fun s => independentSampleLaw (fun _ : Fin m => p s))).expect
      (fun z => (FinDist.avg (f z.1) z.2) ^ 2) -
        (μ.expect (fun s => (p s).expect (f s))) ^ 2 = _
  simp only [joint_expect]
  have second (s : S) :
      (independentSampleLaw (fun _ : Fin m => p s)).expect
          (fun a => (FinDist.avg (f s) a) ^ 2) =
        (p s).expect (fun a => f s a ^ 2) / (m : ℝ) +
          (1 - 1 / (m : ℝ)) * ((p s).expect (f s)) ^ 2 := by
    have h := (independentSampleLaw (fun _ : Fin m => p s)).variance_eq_expect_sq_sub
      (FinDist.avg (f s))
    have mean : (independentSampleLaw (fun _ : Fin m => p s)).expect
        (FinDist.avg (f s)) = (p s).expect (f s) := (p s).expect_avg (f s) hm
    have centered : (independentSampleLaw (fun _ : Fin m => p s)).variance
        (FinDist.avg (f s)) = (p s).variance (f s) / (m : ℝ) := by
      unfold FinDist.variance
      rw [mean]
      exact (p s).expect_avg_sub_sq (f s) hm
    rw [centered, mean, FinDist.variance_eq_expect_sq_sub] at h
    linear_combination -h
  simp_rw [second]
  have split : μ.expect (fun s => (p s).expect (fun a => f s a ^ 2) / (m : ℝ) +
      (1 - 1 / (m : ℝ)) * ((p s).expect (f s)) ^ 2) =
      μ.expect (fun s => (p s).expect (fun a => f s a ^ 2)) / (m : ℝ) +
        (1 - 1 / (m : ℝ)) * μ.expect (fun s => ((p s).expect (f s)) ^ 2) := by
    let a : S → ℝ := fun s => (p s).expect (fun i => f s i ^ 2)
    let b : S → ℝ := fun s => ((p s).expect (f s)) ^ 2
    change μ.expect (fun s => a s / (m : ℝ) + (1 - 1 / (m : ℝ)) * b s) =
      μ.expect a / (m : ℝ) + (1 - 1 / (m : ℝ)) * μ.expect b
    simp only [FinDist.expect, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [split]
  ring

/-- A design coordinate is a subset of the record with exactly `l` distinct indices. -/
abbrev DesignSubset (n l : ℕ) := {t : Finset (Fin n) // t.card = l}

/-- The number of design coordinates is the binomial coefficient. -/
theorem card_designSubset (n l : ℕ) : Fintype.card (DesignSubset n l) = n.choose l := by
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard l)
    (fun t => by simp), Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- One random design coordinate is sampled uniformly from all eligible subsets. -/
noncomputable def uniformSubset {n l : ℕ} (hln : l ≤ n) : FinDist (DesignSubset n l) where
  prob _ := (n.choose l : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    have h : (n.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hln).ne'
    simp [h]

/-- Apply the kernel to the selected data in increasing order of their indices. -/
def subsetScore {X : Type} {n l : ℕ} (ψ : (Fin l → X) → ℝ) (x : Fin n → X)
    (t : DesignSubset n l) : ℝ :=
  ψ (fun i => x (t.1.orderEmbOfFin t.2 i))

/-- The complete U-statistic averages the kernel over every size-`l` subset. -/
noncomputable def completeU {X : Type} {n l : ℕ} (ψ : (Fin l → X) → ℝ)
    (x : Fin n → X) : ℝ :=
  (∑ t : DesignSubset n l, subsetScore ψ x t) / (n.choose l : ℝ)

/-- The conditional mean of a sampled score at a fixed data record is its complete U-statistic. -/
theorem subset_mean {X : Type} {n l : ℕ} (hln : l ≤ n)
    (ψ : (Fin l → X) → ℝ) (x : Fin n → X) :
    (uniformSubset hln).expect (subsetScore ψ x) = completeU ψ x := by
  simp only [FinDist.expect, uniformSubset, completeU, div_eq_mul_inv, ← Finset.mul_sum]
  ring

/-- A finite product of probabilities sums to one even when the coordinate type is
a complement of a design subset. -/
private theorem product_mass_sum {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] (ν : FinDist X) :
    (∑ x : I → X, ∏ i, ν.prob (x i)) = 1 := by
  classical
  have h : (∑ x : I → X, ∏ i, ν.prob (x i)) =
      ∑ x ∈ Fintype.piFinset (fun _ : I => (Finset.univ : Finset X)),
        ∏ i, ν.prob (x i) := Finset.sum_congr rfl (fun _ _ => rfl)
  rw [h, ← Finset.prod_univ_sum]
  simp [ν.sum_one]

/-- The observations at a fixed set of distinct indices still have the length-`l`
independent product law. The unused coordinates sum out. -/
theorem subset_score_expect {X : Type} [Fintype X] [DecidableEq X] {n l : ℕ}
    (ν : FinDist X) (t : DesignSubset n l) (ψ : (Fin l → X) → ℝ) :
    (independentSampleLaw (fun _ : Fin n => ν)).expect (fun x => subsetScore ψ x t) =
      (independentSampleLaw (fun _ : Fin l => ν)).expect ψ := by
  let e := (t.1.orderIsoOfFin t.2).toEquiv
  let split := (Equiv.piEquivPiSubtypeProd (· ∈ t.1) (fun _ => X)).trans
    (Equiv.prodCongr (Equiv.arrowCongr e.symm (Equiv.refl X)) (Equiv.refl _))
  let J := {i : Fin n // i ∈ t.1}
  let : Fintype J := Subtype.fintype (fun i : Fin n => i ∈ t.1)
  let I := {i : Fin n // i ∉ t.1}
  change (∑ x : Fin n → X, (∏ i, ν.prob (x i)) * subsetScore ψ x t) =
    ∑ y : Fin l → X, (∏ j, ν.prob (y j)) * ψ y
  calc
    _ = ∑ z : (Fin l → X) × (I → X),
        ((∏ j, ν.prob (z.1 j)) * ∏ i, ν.prob (z.2 i)) * ψ z.1 := by
      apply Fintype.sum_equiv split
      intro x
      have hprod : (∏ i : J, ν.prob (x i)) = ∏ j : Fin l, ν.prob (x (e j)) :=
        Fintype.prod_equiv (show J ≃ Fin l from e.symm) _ _ (fun i =>
          congrArg (fun j : J => ν.prob (x j)) (e.apply_symm_apply i).symm)
      calc
        _ = ((∏ i : J, ν.prob (x i)) * ∏ i : I, ν.prob (x i)) * subsetScore ψ x t :=
          congrArg (· * subsetScore ψ x t)
            (Fintype.prod_subtype_mul_prod_subtype (· ∈ t.1) (fun i => ν.prob (x i))).symm
        _ = _ := by
          rw [hprod]
          rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      simp_rw [mul_right_comm ((∏ j, ν.prob (y j))) _ (ψ y), ← Finset.mul_sum,
        product_mass_sum ν, mul_one]

/-- Sum over the random design coordinate after using the identical selected-record law for
each fixed subset. -/
private theorem one_score_expect {X : Type} [Fintype X] [DecidableEq X] {n l : ℕ}
    (ν : FinDist X) (hln : l ≤ n) (ψ : (Fin l → X) → ℝ) :
    (jointLaw (independentSampleLaw (fun _ : Fin n => ν))
      (fun _ => uniformSubset hln)).expect (fun z => subsetScore ψ z.1 z.2) =
        (independentSampleLaw (fun _ : Fin l => ν)).expect ψ := by
  rw [joint_expect]
  simp only [FinDist.expect]
  simp_rw [Finset.mul_sum, mul_left_comm
    ((independentSampleLaw (fun _ : Fin n => ν)).prob _) ((uniformSubset hln).prob _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ t : DesignSubset n l, (uniformSubset hln).prob t *
      (independentSampleLaw (fun _ : Fin n => ν)).expect (fun x => subsetScore ψ x t)) =
    (independentSampleLaw (fun _ : Fin l => ν)).expect ψ
  simp_rw [subset_score_expect, ← Finset.sum_mul, (uniformSubset hln).sum_one, one_mul]

/-- Exact variance in Eq. (26) for finite-support observations and a positive number of
independent uniform design draws with replacement, all evaluated on one data record. -/
theorem incomplete_variance {X : Type} [Fintype X] [DecidableEq X] {n l m : ℕ}
    (ν : FinDist X) (hln : l ≤ n) (hm : 0 < m) (ψ : (Fin l → X) → ℝ) :
    (settingShots (independentSampleLaw (fun _ : Fin n => ν))
        (fun _ => uniformSubset hln) m).variance (groupAverage (subsetScore ψ)) =
      (independentSampleLaw (fun _ : Fin l => ν)).variance ψ / (m : ℝ) +
        (1 - 1 / (m : ℝ)) *
          (independentSampleLaw (fun _ : Fin n => ν)).variance (completeU ψ) := by
  rw [conditional_average_variance _ _ _ hm]
  simp_rw [subset_mean hln]
  congr 1
  rw [FinDist.variance_eq_expect_sq_sub, FinDist.variance_eq_expect_sq_sub, one_score_expect]
  have second := one_score_expect ν hln (fun y => ψ y ^ 2)
  change (jointLaw (independentSampleLaw (fun _ : Fin n => ν))
    (fun _ => uniformSubset hln)).expect (fun z => subsetScore ψ z.1 z.2 ^ 2) = _ at second
  rw [second]

/-- The versioned finite-support statement for the with-replacement design variance. -/
def IncompleteVarianceSpec : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (n l m : ℕ)
    (ν : FinDist X) (hln : l ≤ n), 0 < m → ∀ ψ : (Fin l → X) → ℝ,
      (settingShots (independentSampleLaw (fun _ : Fin n => ν))
          (fun _ => uniformSubset hln) m).variance (groupAverage (subsetScore ψ)) =
        (independentSampleLaw (fun _ : Fin l => ν)).variance ψ / (m : ℝ) +
          (1 - 1 / (m : ℝ)) *
            (independentSampleLaw (fun _ : Fin n => ν)).variance (completeU ψ)

/-- The finite-support source target is discharged by the explicit shared-record variance law. -/
theorem proves_incomplete_variance : IncompleteVarianceSpec :=
  fun _ _ _ _ _ _ ν hln hm ψ => incomplete_variance ν hln hm ψ

end Qatlib.Papers.ImprovedMoM24.MainResults.IncompleteVariance
