/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

@[expose] public section

/-!
# Finite-adversary minimax

[JeronimoShad2026Shadow], Lemma 5.1, replaces a prior-dependent response by a
single strategy. We use separation of the convex loss image from the open set
of vectors strictly below the optimal worst-case loss. The separating functional
has nonnegative coefficients and normalizes to an adversarial distribution.
Both players attain the value. This argument applies to the abstract strategy
set, before specializing it to collective quantum measurements.

* [Dimension-Free Polylogarithmic Quantum Shadow Tomography](https://arxiv.org/abs/2608.06345v3)
-/

set_option autoImplicit false

namespace Qatlib.Papers.JeronimoShad26.MainResults.FiniteMinimax

open Set
open scoped BigOperators

/-- A finite set of continuous affine losses on a nonempty compact convex
strategy set admits a minimax saddle point. Its value is the worst loss of the
optimal strategy and the minimum expected loss against the optimal prior. -/
theorem exists_finite_minimax
    {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I] [Nonempty I]
    {L : Set X} (hL : Convex ℝ L) (hc : IsCompact L) (hne : L.Nonempty)
    (f : I → X →ᵃ[ℝ] ℝ) (hf : ∀ i, ContinuousOn (f i) L) :
    ∃ x ∈ L, ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ y ∈ L, Finset.univ.sup' Finset.univ_nonempty (fun i => f i x) ≤ ∑ i, p i * f i y := by
  classical
  let worst (x : X) := Finset.univ.sup' Finset.univ_nonempty (fun i => f i x)
  obtain ⟨x, hx, hxopt⟩ := hc.exists_isMinOn hne
    (ContinuousOn.finset_sup'_apply Finset.univ_nonempty (fun i _ => hf i) :
      ContinuousOn worst L)
  let m := worst x
  let losses (y : X) (i : I) := f i y
  let low : Set (I → ℝ) := {v | ∀ i, v i < m}
  have hlow : Convex ℝ low := by
    have h : low = Set.univ.pi (fun _ : I => Iio m) := by
      ext v
      simp [low]
    rw [h]
    exact convex_pi (fun _ _ => convex_Iio m)
  have hopen : IsOpen low := by
    have h : low = ⋂ i : I, (fun v : I → ℝ => v i) ⁻¹' Iio m := by
      ext v
      simp [low]
    rw [h]
    exact isOpen_iInter_of_finite (fun i => isOpen_Iio.preimage (continuous_apply i))
  have himage : Convex ℝ (losses '' L) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
    refine ⟨a • y + b • z, hL hy hz ha hb hab, ?_⟩
    funext i
    have ha' : 1 - b = a := by linarith
    simpa [losses, AffineMap.lineMap_apply_module, ha'] using (f i).apply_lineMap y z b
  have hdisj : Disjoint low (losses '' L) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨y, hy, rfl⟩
    have hlt : worst y < m := (Finset.sup'_lt_iff _).2 (fun i _ => h i)
    exact (not_lt_of_ge (hxopt hy)) hlt
  obtain ⟨g, u, hbelow, habove⟩ := geometric_hahn_banach_open hlow hopen himage hdisj
  let w (i : I) := g (Pi.single i 1)
  have hexpand (v : I → ℝ) : g v = ∑ i, w i * v i := by
    have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hv]
    simp [w, map_sum, mul_comm]
  let base : I → ℝ := fun _ => m - 1
  have hb (t : ℝ) (i : I) (ht : 0 ≤ t) : base - t • Pi.single i (1 : ℝ) ∈ low := by
    intro j
    by_cases h : j = i
    · subst j
      simp [base]
      linarith
    · simp [base, h]
  have hw (i : I) : 0 ≤ w i := by
    by_contra! h
    let t := (|u - g base| + 1) / (-w i)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have hmul : t * (-w i) = |u - g base| + 1 :=
      div_mul_cancel₀ _ (by linarith)
    have hlt := hbelow _ (hb t i ht)
    simp only [map_sub, map_smul, smul_eq_mul] at hlt
    change g base - t * w i < u at hlt
    linarith [le_abs_self (u - g base)]
  let mass := ∑ i, w i
  have hm : 0 < mass := by
    have hm0 : 0 ≤ mass := Finset.sum_nonneg (fun i _ => hw i)
    by_contra! hm
    have hall (i : I) : w i = 0 := by
      have hi : w i ≤ mass := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      linarith [hw i]
    let i₀ := Classical.choice ‹Nonempty I›
    have h₁ := hbelow _ (hb 0 i₀ le_rfl)
    have h₂ := habove _ (Set.mem_image_of_mem losses hx)
    rw [hexpand] at h₁ h₂
    simp [hall] at h₁ h₂
    linarith
  refine ⟨x, hx, fun i => w i / mass, fun i => div_nonneg (hw i) hm.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hm.ne']
  · intro y hy
    have hu := habove _ (Set.mem_image_of_mem losses hy)
    have hmu : mass * m ≤ u := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hd := hbelow (fun _ => m - ε / mass)
        (fun _ => sub_lt_self _ (div_pos hε hm))
      rw [hexpand, ← Finset.sum_mul] at hd
      have hcancel : mass * (ε / mass) = ε := by field_simp
      change mass * (m - ε / mass) < u at hd
      linarith
    have hfinal := hmu.trans hu
    rw [hexpand] at hfinal
    simp only [losses] at hfinal
    change m ≤ _
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, le_div_iff₀ hm, mul_comm m]
    exact hfinal

/-- A response to every adversarial distribution with expected loss at most
`q` yields a single strategy whose loss in each coordinate is at most `q`. -/
theorem exists_uniform_response
    {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I] [Nonempty I]
    {L : Set X} (hL : Convex ℝ L) (hc : IsCompact L) (hne : L.Nonempty)
    (f : I → X →ᵃ[ℝ] ℝ) (hf : ∀ i, ContinuousOn (f i) L) {q : ℝ}
    (hresponse : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ y ∈ L, (∑ i, p i * f i y) ≤ q) :
    ∃ x ∈ L, ∀ i, f i x ≤ q := by
  obtain ⟨x, hx, p, hp, hsum, hvalue⟩ := exists_finite_minimax hL hc hne f hf
  obtain ⟨y, hy, hq⟩ := hresponse p hp hsum
  exact ⟨x, hx, fun i =>
    (Finset.le_sup' (fun j => f j x) (Finset.mem_univ i)).trans ((hvalue y hy).trans hq)⟩

end Qatlib.Papers.JeronimoShad26.MainResults.FiniteMinimax
