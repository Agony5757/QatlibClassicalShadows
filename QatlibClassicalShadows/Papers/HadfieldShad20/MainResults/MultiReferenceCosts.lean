/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.ReferenceCosts
import Mathlib.Tactic.Ring

/-!
# Multi-reference products and the cost multisum

Eqs. (22)–(24) of [HadfieldLoc20], using explicit computational-basis
transitions and the normalized locally-biased second-moment factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.MultiReferenceCosts

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments
open Qatlib.Papers.HadfieldShad20.MainResults.ReferenceCosts
open Matrix
open scoped BigOperators ComplexOrder

/-- A computational-basis transition with equal endpoints is a density operator. -/
theorem basisTransition_density (b : Bool) : IsDensityOperator (basisTransition b b) := by
  constructor
  · have hd : 0 ≤ fun i : Fin 2 => if i = basisIndex b then (1 : ℂ) else 0 := by
      intro i
      by_cases h : i = basisIndex b <;> simp [h]
    have hp := Matrix.PosSemidef.diagonal hd
    convert hp using 1
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [basisTransition, basisIndex, Matrix.single, Matrix.diagonal]
  · cases b <;> norm_num [basisTransition, basisIndex, Matrix.single, Matrix.trace_fin_two]

/-- Every computational product reference is a density operator. -/
theorem computationalReference_density {n : ℕ} (b : Fin n → Bool) :
    IsDensityOperator (computationalReference b) := by
  have hp := pauliProductDensity_isDensity (fun i => basisTransition (b i) (b i))
    (fun i => basisTransition_density (b i))
  constructor
  · change ((pauliProductDensity (fun i => basisTransition (b i) (b i))).submatrix
      (bitVecEquiv n).symm (bitVecEquiv n).symm).PosSemidef
    exact (Matrix.posSemidef_submatrix_equiv _).2 hp.1
  · rw [computationalReference, tensorPauliProduct_trace]
    exact Finset.prod_eq_one fun i _ => (basisTransition_density (b i)).2

/-- A tensor product of computational-basis transitions for one pair of reference strings. -/
noncomputable def multiReferenceTransition {n : ℕ} (b c : Fin n → Bool) : Operator (2 ^ n) :=
  tensorPauliProduct n (fun i => basisTransition (b i) (c i))

/-- The β-dependent local factor for a pair of reference strings. -/
noncomputable def multiReferenceWeightedLocal (beta : FinDist (Fin 3)) (b c : Bool)
    (u v : Option (Fin 3)) : ℂ :=
  (pairLocalFactor beta u v : ℂ) *
    (3 : ℂ) ^ (if u.isSome && v.isSome then 2
      else if u.isSome || v.isSome then 1 else 0) *
      Matrix.trace (tensorPauliWordFactor u * tensorPauliWordFactor v * basisTransition b c)

/-- Equal bits give `g`; unequal bits give `h`, including the `±iY` phase. -/
theorem multiReferenceWeightedLocal_eq (beta : FinDist (Fin 3)) (b c : Bool)
    (u v : Option (Fin 3)) :
    multiReferenceWeightedLocal beta b c u v =
      if b = c then (singleReferenceLocal beta b u v : ℂ) else multiReferenceH b u v := by
  by_cases hbc : b = c
  · subst c
    simpa [multiReferenceWeightedLocal] using (singleReferenceLocal_trace beta b u v).symm
  · rw [ite_eq_right hbc, multiReferenceWeightedLocal, multiReferenceH_trace beta b c hbc]

/-- The β-dependent part of one ordered pair in the multi-reference second moment. -/
noncomputable def multiReferenceWeightedMoment {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (b c : Fin n → Bool) (u v : Fin n → Option (Fin 3)) : ℂ :=
  (pairWeight beta u v : ℂ) * (3 : ℂ) ^ momentWeight u v *
    Matrix.trace (tensorPauliWord n u * tensorPauliWord n v * multiReferenceTransition b c)

/-- The global weighted trace is the product of the local `g/h` factors. -/
theorem multiReferenceWeightedMoment_eq {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (b c : Fin n → Bool) (u v : Fin n → Option (Fin 3)) :
    multiReferenceWeightedMoment beta b c u v = ∏ i, multiReferenceWeightedLocal (beta i)
      (b i) (c i) (u i) (v i) := by
  simp only [multiReferenceWeightedMoment, multiReferenceWeightedLocal, pairWeight,
    momentWeight, multiReferenceTransition, tensorPauliWord, ← Finset.prod_pow_eq_pow_sum,
    tensorPauliProduct_mul, tensorPauliProduct_trace, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]

/-- The finite multi-reference cost multisum in Eq. (24), after removing identity-only terms. -/
noncomputable def multiReferenceCost {K n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (lambda : Fin K → ℂ) (bits : Fin K → Fin n → Bool)
    (c : (Fin n → Option (Fin 3)) → ℝ) : ℂ :=
  ∑ k, ∑ l, lambda k * star (lambda l) *
    ∑ u : Fin n → Option (Fin 3), ∑ v : Fin n → Option (Fin 3),
      if (∃ i, (u i).isSome) ∧ (∃ i, (v i).isSome) then
        ((c u * c v : ℝ) : ℂ) * multiReferenceWeightedMoment beta (bits k) (bits l) u v else 0

/-- Eq. (24) rewritten entirely as local `g/h` products. -/
theorem multiReferenceCost_eq {K n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (lambda : Fin K → ℂ) (bits : Fin K → Fin n → Bool)
    (c : (Fin n → Option (Fin 3)) → ℝ) :
    multiReferenceCost beta lambda bits c =
      ∑ k, ∑ l, lambda k * star (lambda l) *
        ∑ u : Fin n → Option (Fin 3), ∑ v : Fin n → Option (Fin 3),
          if (∃ i, (u i).isSome) ∧ (∃ i, (v i).isSome) then
            ((c u * c v : ℝ) : ℂ) * ∏ i, multiReferenceWeightedLocal (beta i)
              (bits k i) (bits l i) (u i) (v i) else 0 := by
  unfold multiReferenceCost
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply congrArg (fun t : ℂ => lambda k * star (lambda l) * t)
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split_ifs
  · rw [multiReferenceWeightedMoment_eq]
  · rfl

end Qatlib.Papers.HadfieldShad20.MainResults.MultiReferenceCosts
