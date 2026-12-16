/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.ProjectiveMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local measurement scores

[ElbenRandMeas19], Eqs. (5) and (34). The match and mismatch symbol scores average to a single-site operator swap under the fixed projective second moment.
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

/-- The one-site overlap score on a pair of measurement symbols. -/
noncomputable def symbolScore {d : ℕ} (b c : Fin d) : ℂ := if b = c then d else -1

/-- For one fixed measurement setting, separate equal-symbol contractions from the unrestricted sum. -/
theorem symbol_contraction {d : ℕ} (f g : Fin d → ℂ) :
    (∑ b, ∑ c, symbolScore b c * f b * g c) =
      ((d:ℂ)+1)*(∑ b, f b*g b) - (∑ b,f b)*(∑ c,g c) := by
  have term (b c : Fin d) : symbolScore b c * f b*g c =
      (if c=b then ((d:ℂ)+1)*f b*g b else 0) - f b*g c := by
    by_cases h : c=b
    · subst c
      simp [symbolScore]
      ring
    · simp [symbolScore,h,Ne.symm h]
  simp_rw [term]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- A measured basis column has the standard second moment. Distinct outcomes in that
same basis enter via completeness. Averaging the signed pair kernel gives the swap entry. -/
theorem site_swap_entry {S : Type} [Fintype S] {d : ℕ} (hd : 0 < d)
    (μ : FinDist S) (U : S → Operator d) (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (mom : ∀ b : Fin d, HasProjectiveMoment μ (fun s => ensembleProjector U (s,b)))
    (i j k l : Fin d) :
    (∑ s, (μ.prob s:ℂ) * ∑ b, ∑ c, symbolScore b c *
      ensembleProjector U (s,b) i j * ensembleProjector U (s,c) k l) =
      if i=l ∧ k=j then 1 else 0 := by
  classical
  have complete (s : S) (a b : Fin d) : (∑ t, ensembleProjector U (s,t) a b) =
      (1 : Operator d) a b := by
    simpa only [Matrix.sum_apply] using congrArg (fun X : Operator d => X a b)
      (ensembleProjector_sum_axis U hU s)
  let L : ℂ := ((1 : Operator d) i j)*((1 : Operator d) k l)
  let W : ℂ := if i=l ∧ k=j then 1 else 0
  have one_entry : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i,k) (j,l) = L := by
    by_cases hi : i=j <;> by_cases hk : k=l <;> simp [L,Matrix.one_apply,hi,hk]
  have swap_entry : (permMatrix Prod.swap : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i,k) (j,l) = W := by
    simp [W,permMatrix]
  have hb (b : Fin d) : (∑ s, (μ.prob s:ℂ) *
      (ensembleProjector U (s,b) i j * ensembleProjector U (s,b) k l)) =
      ((d:ℂ)*(d+1))⁻¹*(L+W) := by
    have H := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M (i,k) (j,l)) (mom b)
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,
      Matrix.add_apply,one_entry,swap_entry] using H
  have mass : (∑ s, (μ.prob s:ℂ)) = 1 := by exact_mod_cast μ.sum_one
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd1 : (d:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  simp_rw [symbol_contraction,complete]
  change (∑ s, (μ.prob s:ℂ) * (((d:ℂ)+1)*(∑ b,_) - L)) = W
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul]
  have rearr (s : S) :
      (μ.prob s:ℂ) * ((d+1)*(∑ b,ensembleProjector U (s,b) i j*ensembleProjector U (s,b) k l)) =
      (d+1) * (∑ b,(μ.prob s:ℂ) * (ensembleProjector U (s,b) i j*ensembleProjector U (s,b) k l)) := by
    rw [← Finset.mul_sum]
    ring
  simp_rw [rearr]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [hb]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

end Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
