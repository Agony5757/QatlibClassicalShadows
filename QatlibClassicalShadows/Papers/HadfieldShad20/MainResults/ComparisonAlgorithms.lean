/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.ConditionalGroups
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite comparison estimators and graph coloring

This module formalizes the finite-support calculations in Appendix A of
[HadfieldLoc20], and the greedy `Δ + 1` color guarantee used by the LDF heuristic.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.ComparisonAlgorithms

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped BigOperators

/-- The coefficient norm used by the traceless `ℓ1` sampling algorithm. -/
noncomputable def l1Norm {ι : Type} [Fintype ι] (c : ι → ℝ) : ℝ := ∑ j, |c j|

/-- The sign of a real coefficient, with the nonnegative branch chosen at zero. -/
noncomputable def coeffSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The `ℓ1` distribution on finitely many nonidentity terms. -/
noncomputable def l1Law {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (hc : l1Norm c ≠ 0) : FinDist ι where
  prob j := |c j| / l1Norm c
  nonneg j := div_nonneg (abs_nonneg _) (by
    exact Finset.sum_nonneg fun i _ => abs_nonneg (c i))
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hc

/-- The sampled term's signed and norm-rescaled physical readout. -/
noncomputable def l1Score {ι : Type} [Fintype ι] (c : ι → ℝ) (y : ι → ℝ)
    (j : ι) : ℝ := l1Norm c * coeffSign (c j) * y j

private theorem abs_mul_coeffSign (x : ℝ) : |x| * coeffSign x = x := by
  by_cases h : 0 ≤ x
  · simp [coeffSign, h, abs_of_nonneg h]
  · have hx : x < 0 := lt_of_not_ge h
    simp [coeffSign, h, abs_of_neg hx]

private theorem coeffSign_sq (x : ℝ) : coeffSign x ^ 2 = 1 := by
  by_cases h : 0 ≤ x <;> simp [coeffSign, h]

/-- Appendix A.1, Eq. (27): the finite-support `ℓ1` score is unbiased. -/
theorem l1_mean {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (hc : l1Norm c ≠ 0) (y mu : ι → ℝ)
    (hy : ∀ j, (l1Law c hc).prob j ≠ 0 → y j = mu j) :
    (l1Law c hc).expect (l1Score c y) = ∑ j, c j * mu j := by
  unfold FinDist.expect l1Score
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (l1Law c hc).prob j = 0
  · have hzero : |c j| = 0 := by
      change |c j| / l1Norm c = 0 at hj
      exact (div_eq_zero_iff.mp hj).resolve_right hc
    have hcj : c j = 0 := abs_eq_zero.mp hzero
    change |c j| / l1Norm c * (l1Norm c * coeffSign (c j) * y j) = c j * mu j
    rw [hzero, hcj]
    simp
  · rw [hy j hj]
    change |c j| / l1Norm c * (l1Norm c * coeffSign (c j) * mu j) = c j * mu j
    field_simp [hc]
    rw [abs_mul_coeffSign, mul_comm]

/-- Appendix A.1, Eq. (28): each squared physical readout is one. -/
theorem l1_second_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (hc : l1Norm c ≠ 0) (y : ι → ℝ)
    (hy : ∀ j, y j ^ 2 = 1) :
    (l1Law c hc).expect (fun j => l1Score c y j ^ 2) = l1Norm c ^ 2 := by
  have hs (j : ι) : l1Score c y j ^ 2 = l1Norm c ^ 2 := by
    rw [l1Score, mul_pow, mul_pow, coeffSign_sq, hy]
    ring
  simp_rw [hs]
  unfold FinDist.expect
  rw [← Finset.sum_mul, (l1Law c hc).sum_one, one_mul]

/-- The exact mean and variance of the traceless `ℓ1` estimator. -/
theorem l1_mean_and_variance {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (hc : l1Norm c ≠ 0) (y mu : ι → ℝ)
    (hm : ∀ j, (l1Law c hc).prob j ≠ 0 → y j = mu j)
    (hy : ∀ j, y j ^ 2 = 1) :
    (l1Law c hc).expect (l1Score c y) = ∑ j, c j * mu j ∧
      (l1Law c hc).variance (l1Score c y) = l1Norm c ^ 2 - (∑ j, c j * mu j) ^ 2 := by
  constructor
  · exact l1_mean c hc y mu hm
  · have hv := (l1Law c hc).variance_eq_expect_sq_sub (l1Score c y)
    rw [hv, l1_second_moment c hc y hy, l1_mean c hc y mu hm]

/-- The identity-only limiting case has a deterministic offset and zero coefficient norm. -/
theorem l1_identity_only {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (hc : l1Norm c = 0) (mu : ι → ℝ) : ∑ j, c j * mu j = 0 := by
  have hz (j : ι) : c j = 0 := by
    have hnonneg : 0 ≤ |c j| := abs_nonneg _
    have hle : |c j| ≤ l1Norm c := Finset.single_le_sum
      (fun i _ => abs_nonneg (c i)) (Finset.mem_univ j)
    exact abs_eq_zero.mp (le_antisymm (hc ▸ hle) hnonneg)
  simp [hz]

/-- The maximum degree of a finite simple graph. -/
noncomputable def maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

private theorem greedy_partial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (d : ℕ) (hd : ∀ v, G.degree v ≤ d) :
    ∀ s : Finset V, ∃ color : V → Fin (d + 1),
      ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → color v ≠ color w := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 0, ?_⟩
      intro v hv
      simp at hv
  | @insert x s hx ih =>
      obtain ⟨color, hcolor⟩ := ih
      let used : Finset (Fin (d + 1)) := (G.neighborFinset x).image color
      have hcard : used.card ≤ d := by
        calc
          used.card ≤ (G.neighborFinset x).card := Finset.card_image_le
          _ = G.degree x := G.card_neighborFinset_eq_degree x
          _ ≤ d := hd x
      have hne : used ≠ Finset.univ := by
        intro hu
        have hc := hcard
        rw [hu, Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hex : ∃ k : Fin (d + 1), k ∉ used := by
        by_contra hn
        push Not at hn
        exact hne (Finset.eq_univ_iff_forall.mpr hn)
      obtain ⟨k, hk⟩ := hex
      let next := Function.update color x k
      refine ⟨next, ?_⟩
      intro v hv w hw hadj
      rw [Finset.mem_insert] at hv hw
      rcases hv with hvx | hv
      · rcases hw with hwx | hw
        · subst v
          subst w
          exact (G.loopless.irrefl _ hadj).elim
        · subst v
          have hwx : w ≠ x := (G.ne_of_adj hadj).symm
          have hnextw : next w = color w := by simp [next, hwx]
          have hxx : next x = k := by simp [next]
          rw [hxx, hnextw]
          intro heq
          have hmem : color w ∈ used := by
            apply Finset.mem_image.mpr
            exact ⟨w, (G.mem_neighborFinset x w).mpr hadj, rfl⟩
          rw [← heq] at hmem
          exact hk hmem
      · rcases hw with hwx | hw
        · subst w
          have hvx : v ≠ x := G.ne_of_adj hadj
          have hnextv : next v = color v := by simp [next, hvx]
          have hxx : next x = k := by simp [next]
          rw [hxx, hnextv]
          intro heq
          have hmem : color v ∈ used := by
            apply Finset.mem_image.mpr
            exact ⟨v, (G.mem_neighborFinset x v).mpr hadj.symm, rfl⟩
          rw [heq] at hmem
          exact hk hmem
        · have hnextv : next v = color v := by
            apply Function.update_of_ne
            intro hvx
            subst v
            exact hx hv
          have hnextw : next w = color w := by
            apply Function.update_of_ne
            intro hwx
            subst w
            exact hx hw
          rw [hnextv, hnextw]
          exact hcolor v hv w hw hadj

/-- Every finite graph has a proper coloring with at most `Δ(G) + 1` colors. -/
theorem greedy_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (d : ℕ) (hd : ∀ v, G.degree v ≤ d) :
    G.Colorable (d + 1) := by
  classical
  obtain ⟨color, hcolor⟩ := greedy_partial G d hd Finset.univ
  exact ⟨SimpleGraph.Coloring.mk color fun {_ _} hadj =>
    hcolor _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj⟩

/-- The greedy bound expressed using the actual maximum degree. -/
theorem colorable_maxDegree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] :
    G.Colorable (maxDegree G + 1) := by
  apply greedy_colorable
  intro v
  exact Finset.le_sup (f := fun v : V => G.degree v) (Finset.mem_univ v)

end Qatlib.Papers.HadfieldShad20.MainResults.ComparisonAlgorithms
