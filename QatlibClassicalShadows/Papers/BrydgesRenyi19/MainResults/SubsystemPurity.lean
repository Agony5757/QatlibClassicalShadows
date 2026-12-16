/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.ProductMeasurement
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.LocalUnitaryDiscard
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PartialTraceCovariance
import Mathlib.Tactic.Ring

/-!
# Subsystem purity from whole-register randomized measurements

[BrydgesElbenJurcevic2019], Eq. (2) and supplementary Eq. (5), use the
Hamming score on a chosen subsystem. Both outcome strings are restrictions
of whole-register Born measurements made on fresh copies at the same local
settings. The finite result uses the sitewise projective second moment,
rather than a continuum model of the random-unitary source.
-/

@[expose] public section

namespace Qatlib.Papers.BrydgesRenyi19.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option warningAsError true

variable {D E d n : ℕ}

/-- The full computational readout after a unitary on the bipartite register, as
the normalized diagonal of its rotated density operator. -/
noncomputable def fullRecordLaw
    (V ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D × Fin E) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) : FinDist (Fin D × Fin E) where
  prob x := ((V * ρ * Vᴴ) x x).re
  nonneg x := (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same V).diag_nonneg).1
  sum_one := by
    have horth : Vᴴ * V = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV)
    have hrot : (V * ρ * Vᴴ).trace = 1 := by
      rw [Matrix.trace_mul_comm (V * ρ) Vᴴ, ← Matrix.mul_assoc, horth, Matrix.one_mul, htrace]
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using congrArg Complex.re hrot

/-- The complement's local rotation disappears when its complete computational
readout is discarded. The retained rotation conjugates the actual reduced state. -/
theorem partial_trace_product_rotation
    (U : Operator D) (V : Operator E) (hV : V ∈ Matrix.unitaryGroup (Fin E) ℂ)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    PartialTrace (TensorGate U V * ρ * (TensorGate U V)ᴴ) = U * PartialTrace ρ * Uᴴ := by
  have hfactor : TensorGate U V = TensorGate U (1 : Operator E) * TensorGate (1 : Operator D) V := by
    rw [tensorGate_mul, Matrix.mul_one, Matrix.one_mul]
  have hsandwich : TensorGate U V * ρ * (TensorGate U V)ᴴ =
      TensorGate U (1 : Operator E) * (TensorGate (1 : Operator D) V * ρ *
        (TensorGate (1 : Operator D) V)ᴴ) * (TensorGate U (1 : Operator E))ᴴ := by
    simp only [hfactor, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hsandwich, partialTrace_tensorLeft_sandwich, partialTrace_conj_tensorRight _ V hV]

/-- Summing over the unretained outcomes in one genuine global Born record gives
the computational probability of the rotated reduced density operator. -/
theorem marginal_probability
    (U : Operator D) (V : Operator E)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin E) ℂ)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (b : Fin D) :
    (∑ a : Fin E, (fullRecordLaw (TensorGate U V) ρ (tensorGate_unitary hU hV)
      hρ htrace).prob (b, a)) = ((U * PartialTrace ρ * Uᴴ) b b).re := by
  change (∑ a : Fin E, ((TensorGate U V * ρ * (TensorGate U V)ᴴ) (b, a) (b, a)).re) = _
  have h := congrArg (fun A : Operator D => (A b b).re) (partial_trace_product_rotation U V hV ρ)
  simpa only [PartialTrace, Complex.re_sum] using h

/-- For a single retained basis at a single setting, the Hamming kernel evaluated
on the kept outcomes of two fresh full-register records uses the products of
the two marginal probabilities. No independence across sites of the input
density is required. -/
private theorem pair_marginal (p : FinDist (Fin D × Fin E)) (f : Fin D → Fin D → ℝ) :
    p.expect (fun x => p.expect (fun y => f x.1 y.1)) =
      ∑ b, ∑ c, (∑ a : Fin E, p.prob (b, a)) * (∑ a : Fin E, p.prob (c, a)) * f b c := by
  simp only [FinDist.expect, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [← Finset.sum_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Brydges et al. Eq. (2) and supplementary Eq. (5) for the actual record
restrictions of two fresh full-register measurements at one shared setting.
Each kept site's basis has the projective second moment, and the kept settings
are sampled independently. The discarded basis may vary with the setting. -/
theorem measured_subsystem_purity {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin D ≃ (Fin n → Fin d)) (hd : 0 < d)
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (mom : ∀ i (b : Fin d), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s, b)))
    (V : (Fin n → S) → Operator E)
    (hV : ∀ u, V u ∈ Matrix.unitaryGroup (Fin E) ℂ)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    let p u := fullRecordLaw (TensorGate (localUnitary e U u) (V u)) ρ
      (tensorGate_unitary (local_unitary_valid e U hU u) (hV u)) hρ htrace
    (sharedSettingPair (independentSampleLaw μ) p p).expect
      (fun t => (d : ℝ)^n *
        (-(d : ℝ))^(-(mismatchCount (e t.2.1.1) (e t.2.2.1) : ℤ))) =
          (PartialTrace ρ * PartialTrace ρ).trace.re := by
  let p u := fullRecordLaw (TensorGate (localUnitary e U u) (V u)) ρ
    (tensorGate_unitary (local_unitary_valid e U hU u) (hV u)) hρ htrace
  let score (b c : Fin D) : ℝ :=
    (d : ℝ)^n * (-(d : ℝ))^(-(mismatchCount (e b) (e c) : ℤ))
  change (sharedSettingPair (independentSampleLaw μ) p p).expect
    (fun t => score t.2.1.1 t.2.2.1) = _
  rw [shared_setting_pair_expect (independentSampleLaw μ) p p (fun _ x y => score x.1 y.1)]
  have hred := isDensityOperator_partialTrace hρ htrace
  refine Eq.trans ?_ (local_diagonal_overlap e hd μ U hU mom _ _ hred hred)
  apply congrArg (independentSampleLaw μ).expect
  funext u
  rw [pair_marginal (p u) score]
  have hm := marginal_probability (localUnitary e U u) (V u)
    (local_unitary_valid e U hU u) (hV u) ρ hρ htrace
  simp only [p, score, hm]

end Qatlib.Papers.BrydgesRenyi19.MainResults
