/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.ProjectiveMoment
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.SharedSettingRecords
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.MeasurementStatisticsDefs
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureDefs
import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.FrameBounds.ProjectionBlocks
import Mathlib.Tactic.Positivity

/-!
# The global randomized OTOC protocol in finite dimension

[Vermersch et al., arXiv:1807.09087v2](https://arxiv.org/abs/1807.09087v2),
§II.A, Eqs. (1)–(4), Fig. 1(a). Both arms apply the same forward evolution.
The second arm inserts the perturbation before that evolution. The reference
is freshly prepared for each shot, and the randomizing unitary is drawn once
for the pair. The assumed two-copy state moment is the specialization of the
cited design identity to the pure reference used by the protocol.
-/

@[expose] public section

namespace Qatlib.Papers.VermOTOC18.GlobalProtocol

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MatrixGeometry.FrameBounds
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical ComplexOrder Matrix.Norms.Frobenius

variable {S O : Type} [Fintype S] [Fintype O] {D : ℕ}

/-- The density matrix obtained by applying one coherent matrix to an input. -/
def evolved (U ρ : Operator D) : Operator D := U * ρ * Uᴴ

/-- A unitary produces a normalized density matrix on the same register. -/
theorem evolved_density (U ρ : Operator D) (hU : IsUnitaryMatrix U)
    (hρ : IsDensityOperator ρ) : IsDensityOperator (evolved U ρ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [evolved, Matrix.trace_mul_cycle, hU.1, Matrix.one_mul, hρ.2]

/-- Composition of coherent transformations preserves unitarity. -/
theorem unitary_mul (U V : Operator D) (hU : IsUnitaryMatrix U)
    (hV : IsUnitaryMatrix V) : IsUnitaryMatrix (U * V) := by
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U V, hU.1, Matrix.one_mul, hV.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Uᴴ,
      hV.2, Matrix.one_mul, hU.2]

/-- The measured observable is the sum of outcome scores times their effects. -/
noncomputable def readoutObservable (E : FinitePOVM O D) (score : O → ℝ) : Operator D :=
  ∑ o, (score o : ℂ) • E.effect o

/-- The physical mean of the scored Born outcome equals its observable trace. -/
private theorem born_mean (E : FinitePOVM O D) (score : O → ℝ) (ρ : Operator D)
    (hρ : IsDensityOperator ρ) :
    ((povmRecordLaw E ρ hρ).expect score : ℂ) =
      (readoutObservable E score * ρ).trace := by
  simp only [readoutObservable, Finset.sum_mul, Matrix.trace_sum, FinDist.expect,
    Complex.ofReal_sum, Complex.ofReal_mul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, ← povmRecordLaw_prob_complex E ρ hρ]
  apply Finset.sum_congr rfl
  intro o _
  exact mul_comm _ _

/-- The experiment uses a fresh reference per arm. The scalar outputs use the
same scoring of a common final measurement in both arms. -/
noncomputable def forwardReadout (E : FinitePOVM O D)
    (u : S → Operator D) (hU : ∀ s, IsUnitaryMatrix (u s))
    (ρ : Operator D) (hρ : IsPureDensityOperator ρ)
    (F : Operator D) (hF : IsUnitaryMatrix F) (s : S) : FinDist O :=
  povmRecordLaw E (evolved F (evolved (u s) ρ))
    (evolved_density F _ hF (evolved_density (u s) _ (hU s) hρ.1))

omit [Fintype S] in
/-- A real-scored observable can be evaluated after a physical evolution or
pulled back before that evolution. -/
private theorem forward_mean (E : FinitePOVM O D) (score : O → ℝ)
    (u : S → Operator D) (hU : ∀ s, IsUnitaryMatrix (u s))
    (ρ : Operator D) (hρ : IsPureDensityOperator ρ)
    (F : Operator D) (hF : IsUnitaryMatrix F) (s : S) :
    ((forwardReadout E u hU ρ hρ F hF s).expect score : ℂ) =
      ((Fᴴ * readoutObservable E score * F) * evolved (u s) ρ).trace := by
  rw [forwardReadout, born_mean]
  let W := readoutObservable E score
  let R := evolved (u s) ρ
  have h : W * evolved F R = (W * F * R) * Fᴴ := by
    simp only [evolved, Matrix.mul_assoc]
  change (W * evolved F R).trace = ((Fᴴ * W * F) * R).trace
  rw [h, Matrix.trace_mul_comm (W * F * R) Fᴴ]
  simp only [Matrix.mul_assoc]

/-- Inserting the perturbation before the forward circuit conjugates the
pullback observable by that perturbation. -/
private theorem perturbed_observable (U V W : Operator D) :
    (U * V)ᴴ * W * (U * V) = Vᴴ * (Uᴴ * W * U) * V := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The measured same-setting product is the exact design contraction for the
two physical forward circuits. -/
private theorem measured_product (μ : FinDist S) (E : FinitePOVM O D) (score : O → ℝ)
    (u : S → Operator D) (hU : ∀ s, IsUnitaryMatrix (u s))
    (ρ : Operator D) (hρ : IsPureDensityOperator ρ)
    (design : HasProjectiveMoment μ (fun s => evolved (u s) ρ))
    (F G : Operator D) (hF : IsUnitaryMatrix F) (hG : IsUnitaryMatrix G) :
    let p := forwardReadout E u hU ρ hρ F hF
    let q := forwardReadout E u hU ρ hρ G hG
    let A := Fᴴ * readoutObservable E score * F
    let B := Gᴴ * readoutObservable E score * G
    ((sharedSettingPair μ p q).expect (fun z => score z.2.1 * score z.2.2) : ℂ) =
      (A.trace * B.trace + (A * B).trace) / ((D : ℂ) * ((D : ℂ) + 1)) := by
  dsimp only
  rw [shared_setting_product μ _ _ (fun _ => score) (fun _ => score)]
  change ((∑ s, μ.prob s *
    ((forwardReadout E u hU ρ hρ F hF s).expect score *
      (forwardReadout E u hU ρ hρ G hG s).expect score) : ℝ) : ℂ) = _
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc,
    forward_mean E score u hU ρ hρ F hF, forward_mean E score u hU ρ hρ G hG]
  simpa only [mul_assoc] using projective_moment_traces μ (fun s => evolved (u s) ρ) design
    (Fᴴ * readoutObservable E score * F) (Gᴴ * readoutObservable E score * G)

/-- The real trace of the square of a nonzero Hermitian measurement operator
is positive, so the physical normalization is defined. -/
private theorem trace_sq_pos {W : Operator D} (hW : W.IsHermitian) (hne : W ≠ 0) :
    0 < (W * W).trace.re := by
  have h := frobenius_sq_eq_re_trace_gram W
  rw [hW.eq] at h
  change ‖W‖ ^ 2 = (W * W).trace.re at h
  rw [← h]
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-- Conjugating an observable by a unitary preserves its trace. -/
private theorem trace_pullback (U A : Operator D) (hU : IsUnitaryMatrix U) :
    (Uᴴ * A * U).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, hU.2, Matrix.one_mul]

/-- The two-copy normalization is preserved by the forward evolution. -/
private theorem trace_pullback_sq (U A : Operator D) (hU : IsUnitaryMatrix U) :
    ((Uᴴ * A * U) * (Uᴴ * A * U)).trace = (A * A).trace := by
  have hm : (Uᴴ * A * U) * (Uᴴ * A * U) = Uᴴ * (A * A) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ (A * U), hU.2, Matrix.one_mul]
  rw [hm, trace_pullback U (A * A) hU]

/-- The global protocol's actual Born-pair correlation and reference-arm
normalization have the two trace values in §II.A. Their ratio is the OTOC in
Eq. (1). For projective effects and their eigenvalue scores this specializes
to the stated measurement of the Hermitian observable W. -/
theorem global_born_otoc (μ : FinDist S) (E : FinitePOVM O D) (score : O → ℝ)
    (u : S → Operator D) (hU : ∀ s, IsUnitaryMatrix (u s))
    (ρ : Operator D) (hρ : IsPureDensityOperator ρ)
    (design : HasProjectiveMoment μ (fun s => evolved (u s) ρ))
    (T V : Operator D) (hT : IsUnitaryMatrix T) (hV : IsUnitaryMatrix V)
    (hD : 0 < D)
    (hWh : (readoutObservable E score).IsHermitian)
    (hWt : (readoutObservable E score).trace = 0)
    (hWn : readoutObservable E score ≠ 0) :
    let p := forwardReadout E u hU ρ hρ T hT
    let q := forwardReadout E u hU ρ hρ (T * V) (unitary_mul T V hT hV)
    let W := readoutObservable E score
    let A := Tᴴ * W * T
    let B := Vᴴ * A * V
    let cross := (sharedSettingPair μ p q).expect (fun z => score z.2.1 * score z.2.2)
    let normalizer := (sharedSettingPair μ p p).expect (fun z => score z.2.1 * score z.2.2)
    cross = (A * B).trace.re / ((D : ℝ) * ((D : ℝ) + 1)) ∧
      normalizer = (W * W).trace.re / ((D : ℝ) * ((D : ℝ) + 1)) ∧
      0 < normalizer ∧
      ((cross / normalizer : ℝ) : ℂ) = (A * B).trace / (W * W).trace := by
  dsimp only
  have hA := (trace_pullback T (readoutObservable E score) hT).trans hWt
  have hB := (trace_pullback (T * V) (readoutObservable E score) (unitary_mul T V hT hV)).trans hWt
  have hn := measured_product μ E score u hU ρ hρ design T T hT hT
  have hc := measured_product μ E score u hU ρ hρ design T (T * V) hT (unitary_mul T V hT hV)
  dsimp only at hn hc
  rw [hA, hB, zero_mul, zero_add, perturbed_observable] at hc
  rw [hA, zero_mul, zero_add, trace_pullback_sq T _ hT] at hn
  have real_div (z : ℂ) : (z / ((D : ℂ) * ((D : ℂ) + 1))).re =
      z.re / ((D : ℝ) * ((D : ℝ) + 1)) := by
    have he : (D : ℂ) * ((D : ℂ) + 1) = Complex.ofReal ((D : ℝ) * ((D : ℝ) + 1)) := by
      push_cast
      rfl
    exact (congrArg (fun q : ℂ => (z / q).re) he).trans
      (Complex.div_ofReal_re z ((D : ℝ) * ((D : ℝ) + 1)))
  have hn' := congrArg Complex.re hn
  have hc' := congrArg Complex.re hc
  simp only [real_div, Complex.ofReal_re] at hn' hc'
  have hcast : 0 < (D : ℝ) := by exact_mod_cast hD
  have hdreal : 0 < (D : ℝ) * ((D : ℝ) + 1) := by positivity
  have hd : (D : ℂ) * ((D : ℂ) + 1) ≠ 0 := by
    exact_mod_cast hdreal.ne'
  refine ⟨hc', hn', ?_, ?_⟩
  · rw [hn']
    exact div_pos (trace_sq_pos hWh hWn) hdreal
  · rw [Complex.ofReal_div, hc, hn]
    exact div_div_div_cancel_right₀ hd _ _

end Qatlib.Papers.VermOTOC18.GlobalProtocol
