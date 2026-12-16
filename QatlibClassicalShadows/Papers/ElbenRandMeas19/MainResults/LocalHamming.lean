/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.ProductSwap

/-!
# The local Hamming overlap

[ElbenRandMeas19], Eqs. (5) and (34). The local product measurement recovers the Hilbert–Schmidt pairing using the signed Hamming kernel, with independent settings across sites and a common setting for both measurement records at each site.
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
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {d : ℕ}

/-- The number of sites on which two computational outcome strings differ. -/
def mismatchCount (b c : I → Fin d) : ℕ := (Finset.univ.filter (fun i => b i ≠ c i)).card

omit [DecidableEq I] in
/-- Multiplying the single-site score gives the printed Hamming kernel including its sign. -/
theorem hamming_factor (hd : 0 < d) (b c : I → Fin d) :
    (∏ i, symbolScore (b i) (c i)) = (d:ℂ)^(Fintype.card I) / (-(d:ℂ))^(mismatchCount b c) := by
  classical
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have denom : (∏ i, if b i=c i then (1:ℂ) else -d) = (-(d:ℂ))^(mismatchCount b c) := by
    simp [Finset.prod_ite,mismatchCount]
  apply (eq_div_iff (pow_ne_zero _ (neg_ne_zero.mpr hd0))).2
  rw [← denom, ← Finset.prod_mul_distrib]
  have term (i : I) : symbolScore (b i) (c i) * (if b i=c i then (1:ℂ) else -d) = (d:ℂ) := by
    by_cases h : b i = c i <;> simp [symbolScore,h]
  simp [term]

/-- Source local Hamming estimator with independent finite two-design settings, one shared
per-site basis for both records, and an arbitrary pair of global input operators.
For densities the two traces are their Born probabilities for the displayed product effects. -/
theorem local_hamming_overlap (hd : 0 < d) (μ : I → FinDist S) (U : I → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (mom : ∀ i (b : Fin d), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s,b)))
    (A B : Matrix (I → Fin d) (I → Fin d) ℂ) :
    (∑ z : I → S × Fin d × Fin d,
      ((∏ i, ((μ i).prob (z i).1 : ℂ)) *
        ((d:ℂ)^(Fintype.card I) / (-(d:ℂ))^(mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
      (A * productOperator (fun i => ensembleProjector (U i) ((z i).1,(z i).2.1))).trace *
      (B * productOperator (fun i => ensembleProjector (U i) ((z i).1,(z i).2.2))).trace) = (A*B).trace := by
  classical
  let w (i : I) (z : S × Fin d × Fin d) : ℂ := ((μ i).prob z.1 : ℂ) * symbolScore z.2.1 z.2.2
  let P (i : I) (z : S × Fin d × Fin d) := ensembleProjector (U i) (z.1,z.2.1)
  let Q (i : I) (z : S × Fin d × Fin d) := ensembleProjector (U i) (z.1,z.2.2)
  have single (i : I) (a b c e : Fin d) :
      (∑ t : S × Fin d × Fin d, w i t * P i t a b * Q i t c e) =
        if a=e ∧ c=b then 1 else 0 := by
    have H := site_swap_entry hd (μ i) (U i) (hU i) (mom i) a b c e
    simp only [Fintype.sum_prod_type,w,P,Q]
    simpa only [Finset.mul_sum,mul_assoc] using H
  have H := product_trace_overlap w P Q single A B
  have coeff (z : I → S × Fin d × Fin d) : (∏ i,w i (z i)) =
      (∏ i, ((μ i).prob (z i).1 : ℂ)) * ((d:ℂ)^(Fintype.card I) /
      (-(d:ℂ))^(mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2))) := by
    simp only [w,Finset.prod_mul_distrib]
    rw [hamming_factor hd]
  simpa only [coeff,P,Q] using H

end Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
