/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.MultiReferenceCosts
import Mathlib.Tactic.Ring

/-!
# Connecting reference costs to actual biased moments

The local cost formulas in [HadfieldLoc20] are identified with the second moment
of the actual biased axis/outcome law, rather than only with an algebraic surrogate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.ReferenceMomentConnection

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments
open Qatlib.Papers.HadfieldShad20.MainResults.ReferenceCosts
open Qatlib.Papers.HadfieldShad20.MainResults.MultiReferenceCosts
open Matrix
open scoped BigOperators

private theorem local_word_mul_compatible (u v : Option (Fin 3))
    (h : ∀ q r, u = some q → v = some r → q = r) :
    tensorPauliWordFactor u * tensorPauliWordFactor v = tensorPauliWordFactor (cancelLocal u v) := by
  cases u with
  | none => cases v <;> simp [tensorPauliWordFactor, cancelLocal]
  | some q =>
    cases v with
    | none => simp [tensorPauliWordFactor, cancelLocal]
    | some r =>
      have hqr := h q r rfl rfl
      subst r
      simp [tensorPauliWordFactor, cancelLocal, pauliMatrix_mul_self]

/-- Compatible Pauli words multiply to their cancellation word. -/
theorem tensorPauliWord_mul_compatible {n : ℕ} (u v : Fin n → Option (Fin 3))
    (h : pauliWordsCompatible u v) :
    tensorPauliWord n u * tensorPauliWord n v = tensorPauliWord n (pauliWordCancel u v) := by
  simp only [tensorPauliWord, tensorPauliProduct_mul]
  apply congrArg (tensorPauliProduct n)
  funext i
  exact local_word_mul_compatible (u i) (v i) (h i)

/-- The actual biased cross moment on a computational reference is the global weighted trace. -/
theorem biased_reference_cross_moment {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (b : Fin n → Bool) (hρ : IsDensityOperator (computationalReference b))
    (u v : Fin n → Option (Fin 3))
    (hu : ∀ i q, u i = some q → 0 < (beta i).prob q)
    (hv : ∀ i q, v i = some q → 0 < (beta i).prob q) :
    (biasedRecordLaw beta (computationalReference b) hρ).expect
        (fun z => biasedPauliValue beta u z * biasedPauliValue beta v z) =
      ((multiReferenceWeightedMoment beta b b u v).re) := by
  rw [biasedPauliValue_cross_moment beta (computationalReference b) hρ u v hu hv]
  by_cases h : pauliWordsCompatible u v
  · have hw := tensorPauliWord_mul_compatible u v h
    change _ = ((pairWeight beta u v : ℂ) * (3 : ℂ) ^ momentWeight u v *
      Matrix.trace (tensorPauliWord n u * tensorPauliWord n v * computationalReference b)).re
    rw [hw]
    simp only [sparsePauliMoment, ite_eq_left h, momentWeight_eq, pow_add,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
    ring
  · have hn := h
    simp only [pauliWordsCompatible, not_forall] at h
    obtain ⟨i, q, r, hqi, hri, hqr⟩ := h
    have hw : pairWeight beta u v = 0 := by
      unfold pairWeight
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [pairLocalFactor, hqi, hri, hqr]
    simp [sparsePauliMoment, hn, multiReferenceWeightedMoment, hw]

/-- Proposition 1's local factors are the actual biased second-moment kernel. -/
theorem biased_reference_cross_moment_eq_local {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (b : Fin n → Bool) (hρ : IsDensityOperator (computationalReference b))
    (u v : Fin n → Option (Fin 3))
    (hu : ∀ i q, u i = some q → 0 < (beta i).prob q)
    (hv : ∀ i q, v i = some q → 0 < (beta i).prob q) :
    (biasedRecordLaw beta (computationalReference b) hρ).expect
        (fun z => biasedPauliValue beta u z * biasedPauliValue beta v z) =
      ∏ i, singleReferenceLocal (beta i) (b i) (u i) (v i) := by
  rw [biased_reference_cross_moment beta b hρ u v hu hv, multiReferenceWeightedMoment_eq]
  have he (i : Fin n) : multiReferenceWeightedLocal (beta i) (b i) (b i) (u i) (v i) =
      (singleReferenceLocal (beta i) (b i) (u i) (v i) : ℂ) := by
    simpa using multiReferenceWeightedLocal_eq (beta i) (b i) (b i) (u i) (v i)
  simp_rw [he]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- The β-dependent second-moment sum over nonidentity pairs is the influential-pair cost. -/
theorem singleReferenceCost_eq_secondMoment {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (b : Fin n → Bool) (hρ : IsDensityOperator (computationalReference b))
    (c : (Fin n → Option (Fin 3)) → ℝ)
    (hu : ∀ i q, (∃ u : Fin n → Option (Fin 3), u i = some q) → 0 < (beta i).prob q)
    (hv : ∀ i q, (∃ v : Fin n → Option (Fin 3), v i = some q) → 0 < (beta i).prob q) :
    singleReferenceCost beta b c =
      ∑ u : Fin n → Option (Fin 3), ∑ v : Fin n → Option (Fin 3),
        if (∃ i, (u i).isSome) ∧ (∃ i, (v i).isSome) then c u * c v *
          (biasedRecordLaw beta (computationalReference b) hρ).expect
            (fun z => biasedPauliValue beta u z * biasedPauliValue beta v z) else 0 := by
  classical
  unfold singleReferenceCost
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hn : (∃ i, (u i).isSome) ∧ (∃ i, (v i).isSome)
  · have hupos : ∀ i q, u i = some q → 0 < (beta i).prob q := by
      intro i q hi
      exact hu i q ⟨u, hi⟩
    have hvpos : ∀ i q, v i = some q → 0 < (beta i).prob q := by
      intro i q hi
      exact hv i q ⟨v, hi⟩
    rw [biased_reference_cross_moment_eq_local beta b hρ u v hupos hvpos]
    by_cases hi : InfluentialPair u v
    · simp [hn, hi]
    · have hz : (∏ i, singleReferenceLocal (beta i) (b i) (u i) (v i)) = 0 := by
        by_contra hne
        exact hi (singleReference_product_influential beta b u v hne)
      simp [hn, hi, hz]
  · have hnc : ¬((∃ i, (u i).isSome) ∧ (∃ i, (v i).isSome) ∧ InfluentialPair u v) := by
      intro hh
      exact hn ⟨hh.1, hh.2.1⟩
    rw [ite_eq_right hnc, ite_eq_right hn]

end Qatlib.Papers.HadfieldShad20.MainResults.ReferenceMomentConnection
