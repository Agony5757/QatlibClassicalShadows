/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.SymbolSwap
import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.ProjectiveMoment

/-!
# Product swap moments

[ElbenRandMeas19], Eqs. (5) and (34). The tensor product of independent single-site signed swap moments is the full swap on the two registers. The global input operators can be entangled across the sites.
-/

@[expose] public section

namespace Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker
set_option autoImplicit false
set_option warningAsError true
variable {I X T : Type} [Fintype I] [Fintype X] [DecidableEq X] [Fintype T]

/-- Product operator in the computational tensor basis on all labelled sites. -/
noncomputable def productOperator (A : I → Matrix X X ℂ) : Matrix (I → X) (I → X) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [Fintype X] in
/-- Independent local signed swaps tensorize into the global swap on an arbitrary register.
Each record includes the setting and both outcomes of a site. -/
theorem product_swap_moment [DecidableEq I]
    (w : I → T → ℂ) (P Q : I → T → Matrix X X ℂ)
    (localSwap : ∀ i a b c d, (∑ t, w i t * P i t a b * Q i t c d) =
      if a=d ∧ c=b then 1 else 0) :
    (∑ z : I → T, (∏ i, w i (z i)) •
      (productOperator (fun i => P i (z i)) ⊗ₖ productOperator (fun i => Q i (z i)))) =
      permMatrix (Prod.swap : (I → X) × (I → X) → (I → X) × (I → X)) := by
  classical
  ext ⟨x,u⟩ ⟨y,v⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,
    productOperator,Matrix.of_apply,permMatrix,Prod.swap_prod_mk,Prod.mk.injEq]
  have term (z : I → T) :
      (∏ i, w i (z i)) * ((∏ i, P i (z i) (x i) (y i))*(∏ i, Q i (z i) (u i) (v i))) =
      ∏ i, w i (z i) * P i (z i) (x i) (y i) * Q i (z i) (u i) (v i) := by
    rw [← mul_assoc,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp_rw [term]
  rw [← Fintype.prod_sum (fun (i : I) (t : T) => w i t * P i t (x i) (y i) * Q i t (u i) (v i))]
  simp_rw [localSwap]
  by_cases h : x=v ∧ u=y
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i, ¬(x i=v i ∧ u i=y i) := by
      by_contra! hc
      exact h ⟨funext (fun i => (hc i).1),funext (fun i => (hc i).2)⟩
    obtain ⟨i,hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Arbitrary two global operators can be contracted against the signed product measurement.
The two inputs may each contain correlations among all sites. -/
theorem product_trace_overlap [DecidableEq I]
    (w : I → T → ℂ) (P Q : I → T → Matrix X X ℂ)
    (localSwap : ∀ i a b c d, (∑ t, w i t * P i t a b * Q i t c d) =
      if a=d ∧ c=b then 1 else 0) (A B : Matrix (I → X) (I → X) ℂ) :
    (∑ z : I → T, (∏ i, w i (z i)) *
        (A * productOperator (fun i => P i (z i))).trace *
        (B * productOperator (fun i => Q i (z i))).trace) = (A*B).trace := by
  have H := congrArg (fun M => ((A ⊗ₖ B)*M).trace) (product_swap_moment w P Q localSwap)
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
    ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,trace_kron_swap] at H
  simpa only [mul_assoc] using H

end Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
