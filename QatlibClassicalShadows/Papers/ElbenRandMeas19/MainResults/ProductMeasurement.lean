/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.LocalHamming
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.RotatedBornRecords
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
import Mathlib.Tactic.Ring

/-!
# Product-basis Born measurements on the native register

[ElbenRandMeas19], Eqs. (5), (27)–(30), and (34). The site labeling identifies the
physical register with a product basis. One full sample retains the selected local
unitaries and both records. The signed Hamming score recovers the overlap even
when each input has correlations among its sites.
-/

@[expose] public section

namespace Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker Matrix
set_option autoImplicit false
set_option warningAsError true
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {d D : ℕ}

/-- The tensor product of local matrices on a native register with a specified site labeling. -/
noncomputable def registerTensor (e : Fin D ≃ (I → Fin d)) (A : I → Operator d) : Operator D :=
  (productOperator A).submatrix e e

/-- Multiplying local tensor registers acts separately on each site. -/
theorem register_tensor_mul (e : Fin D ≃ (I → Fin d)) (A B : I → Operator d) :
    registerTensor e A * registerTensor e B = registerTensor e (fun i => A i * B i) := by
  classical
  unfold registerTensor
  rw [← Matrix.submatrix_mul _ _ e e e e.bijective]
  congr 1
  ext x y
  simp only [Matrix.mul_apply,productOperator,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (t : Fin d) => A i (x i) t * B i t (y i))).symm

omit [DecidableEq I] in
/-- Adjoint commutes with the tensor registration. -/
theorem register_tensor_adjoint (e : Fin D ≃ (I → Fin d)) (A : I → Operator d) :
    (registerTensor e A)ᴴ = registerTensor e (fun i => (A i)ᴴ) := by
  ext x y
  simp [registerTensor,productOperator,Matrix.conjTranspose_apply]

omit [DecidableEq I] in
/-- Indicators at all sites multiply to the indicator for their conjunction. -/
private theorem all_sites (p : I → Prop) [DecidablePred p] :
    (∏ i, if p i then (1:ℂ) else 0) = if ∀ i,p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [DecidableEq I] in
/-- Tensoring the local identity matrices gives the identity on the entire native register. -/
theorem register_tensor_one (e : Fin D ≃ (I → Fin d)) :
    registerTensor e (fun _ => (1 : Operator d)) = 1 := by
  classical
  ext x y
  simp only [registerTensor,productOperator,Matrix.submatrix_apply,Matrix.of_apply,Matrix.one_apply,all_sites]
  have hh : (∀ i,e x i=e y i) ↔ x=y := ⟨fun h => e.injective (funext h),fun h i => by rw [h]⟩
  simp only [hh]

/-- A word of independent local unitaries is a genuine unitary on the full register. -/
theorem register_tensor_unitary (e : Fin D ≃ (I → Fin d)) (A : I → Operator d)
    (hA : ∀ i, A i ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    registerTensor e A ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,register_tensor_adjoint,register_tensor_mul]
  have h (i : I) : A i*(A i)ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp (hA i))
  simp only [h,register_tensor_one]

omit [DecidableEq I] in
/-- The projector for a complete outcome string is the tensor of its site projectors. -/
theorem register_tensor_projector (e : Fin D ≃ (I → Fin d)) (b : Fin D) :
    registerTensor e (fun i => Projector {(e b) i}) = Projector {b} := by
  classical
  have pr {m : ℕ} (b i j : Fin m) : Projector {b} i j = if i=b ∧ j=b then (1:ℂ) else 0 := by
    by_cases h : i=j
    · subst j
      simp [Projector]
    · simp [Projector,h]
      intro hi hj
      exact h (hi.trans hj.symm)
  ext x y
  simp only [registerTensor,productOperator,Matrix.submatrix_apply,Matrix.of_apply,pr,all_sites]
  have hh : (∀ i,e x i=e b i ∧ e y i=e b i) ↔ x=b ∧ y=b := by
    constructor
    · intro h
      exact ⟨e.injective (funext (fun i => (h i).1)),e.injective (funext (fun i => (h i).2))⟩
    · rintro ⟨rfl,rfl⟩ i
      exact ⟨rfl,rfl⟩
  simp only [hh]

omit [Fintype S] in
/-- The actual backward-rotated basis projector equals the registered tensor of the site effects. -/
theorem product_basis_effect (e : Fin D ≃ (I → Fin d)) (U : I → S → Operator d)
    (u : I → S) (b : Fin D) :
    ensembleProjector (fun v : I → S => registerTensor e (fun i => U i (v i))) (u,b) =
      registerTensor e (fun i => ensembleProjector (U i) (u i,e b i)) := by
  rw [ensembleProjector,register_tensor_adjoint,← register_tensor_projector e b,register_tensor_mul,register_tensor_mul]
  rfl

/-- Trace is invariant under the finite register labels. -/
private theorem trace_labels {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (M : Matrix Y Y ℂ) : (M.submatrix e e).trace = M.trace := e.sum_comp (fun i => M i i)

/-- A native-state expectation of the tensor effect is equal to its trace pairing in site coordinates. -/
theorem register_tensor_trace (e : Fin D ≃ (I → Fin d)) (A : Operator D) (P : I → Operator d) :
    (A.submatrix e.symm e.symm * productOperator P).trace = (registerTensor e P * A).trace := by
  rw [← trace_labels e (A.submatrix e.symm e.symm * productOperator P),
    Matrix.submatrix_mul _ _ e e e e.bijective]
  have inverse : (A.submatrix e.symm e.symm).submatrix e e = A := by ext; simp
  rw [inverse, Matrix.trace_mul_comm]
  rfl

end Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel

namespace Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker Matrix
set_option autoImplicit false
set_option warningAsError true
variable {S : Type} [Fintype S] [DecidableEq S] {n d D : ℕ}

/-- Apply the local setting independently at every site of the labeled native register. -/
noncomputable def localUnitary (e : Fin D ≃ (Fin n → Fin d)) (U : Fin n → S → Operator d)
    (u : Fin n → S) : Operator D := registerTensor e (fun i => U i (u i))

omit [Fintype S] [DecidableEq S] in
/-- The product of the programmed site rotations is unitary for every complete setting. -/
theorem local_unitary_valid (e : Fin D ≃ (Fin n → Fin d)) (U : Fin n → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ) (u : Fin n → S) :
    localUnitary e U u ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  register_tensor_unitary e _ (fun i => hU i (u i))

omit [Fintype S] [DecidableEq S] in
/-- Native Born probability of the entire outcome, including correlations within the input. -/
theorem local_born_trace (e : Fin D ≃ (Fin n → Fin d)) (U : Fin n → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : Operator D) (hρ : IsDensityOperator ρ)
    (u : Fin n → S) (b : Fin n → Fin d) :
    (((rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ u).prob (e.symm b) : ℝ) : ℂ) =
      (ρ.submatrix e.symm e.symm * productOperator (fun i => ensembleProjector (U i) (u i,b i))).trace := by
  rw [register_tensor_trace]
  have H := povmRecordLaw_prob_complex (rotatedBasisPOVM (localUnitary e U)
    (local_unitary_valid e U hU) u) ρ hρ (e.symm b)
  change _ = (ensembleProjector (fun v : Fin n → S => registerTensor e (fun i => U i (v i))) (u,e.symm b) * ρ).trace at H
  rw [product_basis_effect,Equiv.apply_symm_apply] at H
  exact H

/-- Rearrange the retained site records into one native setting and two native readouts. -/
def pairedLabels (e : Fin D ≃ (Fin n → Fin d)) :
    (Fin n → S × Fin d × Fin d) ≃ (Fin n → S) × Fin D × Fin D where
  toFun z := (fun i => (z i).1, e.symm (fun i => (z i).2.1), e.symm (fun i => (z i).2.2))
  invFun t := fun i => (t.1 i,e t.2.1 i,e t.2.2 i)
  left_inv z := by funext i; simp
  right_inv t := by rcases t with ⟨u,b,c⟩; simp

/-- Expectation of the Hamming statistic on the genuine joint law of a shared product basis
and two fresh, possibly different and internally entangled, density operators. -/
theorem measured_hamming_overlap (e : Fin D ≃ (Fin n → Fin d)) (hd : 0 < d)
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (mom : ∀ i (b : Fin d), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s,b)))
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (sharedSettingPair (independentSampleLaw μ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) σ hσ)).expect
      (fun t => (d:ℝ)^n * (-(d:ℝ))^(-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) = (ρ*σ).trace.re := by
  classical
  let p := rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ
  let q := rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) σ hσ
  let law := sharedSettingPair (independentSampleLaw μ) p q
  let score (t : (Fin n → S) × Fin D × Fin D) : ℝ :=
    (d:ℝ)^n * (-(d:ℝ))^(-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))
  change law.expect score = _
  have raws := local_hamming_overlap hd μ U hU mom (ρ.submatrix e.symm e.symm) (σ.submatrix e.symm e.symm)
  have transport : (ρ.submatrix e.symm e.symm * σ.submatrix e.symm e.symm).trace = (ρ*σ).trace := by
    rw [← Matrix.submatrix_mul ρ σ e.symm e.symm e.symm e.symm.bijective, trace_labels]
  rw [transport] at raws
  have expected : (law.expect score : ℂ) = (ρ*σ).trace := by
    rw [← raws]
    change ((∑ t, law.prob t * score t : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum, ← (pairedLabels (S:=S) e).sum_comp]
    apply Finset.sum_congr rfl
    intro z _
    simp only [pairedLabels,Equiv.coe_fn_mk,law,shared_setting_pair_prob,score,independentSampleLaw,
      Equiv.apply_symm_apply,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_natCast,
      Complex.ofReal_inv,Complex.ofReal_neg,Fintype.card_fin, zpow_neg,zpow_natCast,div_eq_mul_inv]
    rw [← local_born_trace e U hU ρ hρ,← local_born_trace e U hU σ hσ]
    dsimp only [p,q]
    ring
  exact congrArg Complex.re expected


/-- The measured diagonal expression from the shared Hamming readout equals the full Hilbert–Schmidt
overlap under independent local settings, including correlated input states. -/
theorem local_diagonal_overlap (e : Fin D ≃ (Fin n → Fin d)) (hd : 0 < d)
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator d)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (mom : ∀ i (b : Fin d), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s,b)))
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    let V := localUnitary e U
    (independentSampleLaw μ).expect (fun u => ∑ b, ∑ c, ((V u*ρ*(V u)ᴴ) b b).re *
      ((V u*σ*(V u)ᴴ) c c).re *
      ((d:ℝ)^n * (-(d:ℝ))^(-(mismatchCount (e b) (e c) : ℤ)))) = (ρ*σ).trace.re :=
  (hamming_score_expect (independentSampleLaw μ) (localUnitary e U) (local_unitary_valid e U hU)
    ρ σ hρ hσ n d e).symm.trans (measured_hamming_overlap e hd μ U hU mom ρ σ hρ hσ)

end Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
