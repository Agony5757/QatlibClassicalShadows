/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian
import Mathlib.Tactic.Ring

/-!
# Paired equatorial-estimator confidence

[EquatStabSh25], Eq. (12) and Theorem 2(i), use an equatorial outcome and
an independent computational outcome per paired trial. A common stream
of pairs serves every observable. The statistical bound takes the
single-trial mean and variance certificate as inputs.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate

namespace QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence

/-- The two terms of Eq. (12) with the scheme's trace correction. -/
def pairedScore {A B : Type} (equatorial : A → ℝ) (computational : B → ℝ) (correction : ℝ)
    (record : A × B) : ℝ := equatorial record.1 + computational record.2 - correction

section

variable {A B : Type} [Fintype A] [Fintype B]

private theorem expect_mul_pair (p : FinDist A) (q : FinDist B) (f : A → ℝ) (g : B → ℝ) :
    (p.independentPair q).expect (fun x => f x.1 * g x.2) = p.expect f * q.expect g := by
  change (∑ x : A × B, (p.prob x.1 * q.prob x.2) * (f x.1 * g x.2)) = _
  rw [Fintype.sum_prod_type' (fun a b => (p.prob a * q.prob b) * (f a * g b))]
  unfold FinDist.expect
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem expect_constant {X : Type} [Fintype X] (p : FinDist X) (c : ℝ) :
    p.expect (fun _ => c) = c := by
  rw [FinDist.expect, ← Finset.sum_mul, p.sum_one, one_mul]

private theorem expect_first (p : FinDist A) (q : FinDist B) (f : A → ℝ) :
    (p.independentPair q).expect (fun x => f x.1) = p.expect f := by
  simpa only [mul_one, expect_constant] using expect_mul_pair p q f (fun _ => 1)

private theorem expect_second (p : FinDist A) (q : FinDist B) (g : B → ℝ) :
    (p.independentPair q).expect (fun x => g x.2) = q.expect g := by
  simpa only [one_mul, expect_constant] using expect_mul_pair p q (fun _ => 1) g

private theorem expect_centered {X : Type} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    p.expect (fun x => f x - p.expect f) = 0 := by
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, p.sum_one, one_mul, sub_self]

/-- The trace correction shifts the sum of the two marginal score expectations. -/
theorem paired_score_mean (p : FinDist A) (q : FinDist B)
    (f : A → ℝ) (g : B → ℝ) (correction : ℝ) :
    (p.independentPair q).expect (pairedScore f g correction) =
      p.expect f + q.expect g - correction := by
  let law := p.independentPair q
  have split :
      law.expect (pairedScore f g correction) = law.expect (fun x => f x.1) +
        law.expect (fun x => g x.2) - law.expect (fun _ => correction) := by
    simp only [pairedScore, FinDist.expect, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [split, expect_first, expect_second, expect_constant]

/-- Eq. (13): independence removes the covariance of the equatorial and
computational scores, so their variances add. -/
theorem paired_score_variance (p : FinDist A) (q : FinDist B)
    (f : A → ℝ) (g : B → ℝ) (correction : ℝ) :
    (p.independentPair q).variance (pairedScore f g correction) = p.variance f + q.variance g := by
  let f₀ := fun a => f a - p.expect f
  let g₀ := fun b => g b - q.expect g
  have hf : p.expect f₀ = 0 := expect_centered p f
  have hg : q.expect g₀ = 0 := expect_centered q g
  let law := p.independentPair q
  change law.expect (fun x => (pairedScore f g correction x -
    law.expect (pairedScore f g correction)) ^ 2) = _
  rw [paired_score_mean]
  have pointwise (x : A × B) : (pairedScore f g correction x -
      (p.expect f + q.expect g - correction)) ^ 2 =
        f₀ x.1 ^ 2 + g₀ x.2 ^ 2 + 2 * (f₀ x.1 * g₀ x.2) := by
    dsimp [pairedScore, f₀, g₀]
    ring
  simp only [pointwise]
  have split : law.expect (fun x => f₀ x.1 ^ 2 + g₀ x.2 ^ 2 + 2 * (f₀ x.1 * g₀ x.2)) =
      law.expect (fun x => f₀ x.1 ^ 2) + law.expect (fun x => g₀ x.2 ^ 2) +
        2 * law.expect (fun x => f₀ x.1 * g₀ x.2) := by
    simp only [FinDist.expect, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [split, expect_first p q (fun a => f₀ a ^ 2), expect_second p q (fun b => g₀ b ^ 2),
    expect_mul_pair p q f₀ g₀, hf, hg]
  change p.variance f + q.variance g + 2 * (0 * 0) = _
  simp only [mul_zero, add_zero]

/-- Subtracting the scalar trace contribution from a marginal score leaves its variance fixed. -/
theorem variance_sub_const {X : Type} [Fintype X] (p : FinDist X) (f : X → ℝ) (c : ℝ) :
    p.variance (fun x => f x - c) = p.variance f := by
  have hmean : p.expect (fun x => f x - c) = p.expect f - c := by
    simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, p.sum_one, one_mul]
  unfold FinDist.variance
  rw [hmean]
  have centered (x : X) : f x - c - (p.expect f - c) = f x - p.expect f := by ring
  simp only [centered]

/-- Eq. (13) also holds with both marginal scores evaluated on the traceless part. -/
theorem paired_variance_centered (p : FinDist A) (q : FinDist B)
    (f : A → ℝ) (g : B → ℝ) (correction cEq cComp : ℝ) :
    (p.independentPair q).variance (pairedScore f g correction) =
      p.variance (fun a => f a - cEq) + q.variance (fun b => g b - cComp) := by
  rw [paired_score_variance, variance_sub_const, variance_sub_const]

/-- The computational-basis variance is at most the sum of squared diagonal entries. -/
theorem diagonal_variance_le [DecidableEq B] (q : FinDist B) (diagonal : B → ℝ) :
    q.variance diagonal ≤ ∑ b, (diagonal b)^2 := by
  rw [FinDist.variance_eq_expect_sq_sub]
  refine (sub_le_self _ (sq_nonneg _)).trans (Finset.sum_le_sum fun b _ => ?_)
  have hb : q.prob b ≤ 1 := by
    rw [← q.sum_one]
    exact Finset.single_le_sum (fun i _ => q.nonneg i) (Finset.mem_univ b)
  exact mul_le_of_le_one_left (sq_nonneg _) hb

end

/-- Each paired trial uses two fresh copies, one per acquisition. -/
noncomputable def pairedCopyBudget (observables : ℕ) (variance ε δ : ℝ) : ℕ :=
  2 * medianShotBudget observables variance ε δ

/-- The copy budget counts each block, pair index and acquisition in the pair. -/
theorem paired_copy_budget_eq_card (observables : ℕ) (variance ε δ : ℝ) :
    pairedCopyBudget observables variance ε δ =
      Fintype.card (Bool × (Fin (2 * medianHalfWidth observables δ + 1) ×
        Fin (medianBlockSize variance ε))) := by
  simp only [pairedCopyBudget, median_shot_budget_eq_card, Fintype.card_prod, Fintype.card_bool]

/-- The statistical step of Theorem 2(i), for the product of the two measurement
laws. The per-observable unbiasedness and variance certificate justify one
simultaneous failure probability for the shared paired trials. -/
theorem paired_median_confidence {A B Z : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (eqLaw : FinDist A) (compLaw : FinDist B) (eqScore : Z → A → ℝ) (compScore : Z → B → ℝ)
    (correction μ : Z → ℝ) {v ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmean : ∀ z, eqLaw.expect (eqScore z) + compLaw.expect (compScore z) - correction z = μ z)
    (hvariance : ∀ z, eqLaw.variance (eqScore z) + compLaw.variance (compScore z) ≤ v) :
    let m := medianBlockSize v ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (pairedScore (eqScore z) (compScore z) (correction z))
          r m record - μ z|), (sharedShotLaw (eqLaw.independentPair compLaw) r m).prob record) ≤ δ :=
  shared_shot_median_confidence (eqLaw.independentPair compLaw)
    (fun z => pairedScore (eqScore z) (compScore z) (correction z)) μ hε hδ
    (fun z => (paired_score_mean eqLaw compLaw _ _ _).trans (hmean z))
    (fun z => (paired_score_variance eqLaw compLaw _ _ _).le.trans (hvariance z))

end QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
