/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.LocalDualKor26.MainResults.WeightedFrame
import Mathlib.Tactic.FieldSimp

/-!
# Born-weighted dual frame reconstruction

For [InnocentiEtAl2023], Appendix B, equations (B12), (B14) and (B15) of the
[fixed preprint](https://arxiv.org/pdf/2301.13229v3), use the inverse frame weighted by
strictly positive reference Born probabilities. The resulting dual reconstructs every
input state, and its reference-weighted second-moment operator is the inverse frame map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.GenFrameShad23.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open scoped BigOperators InnerProductSpace ComplexOrder

variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The inverse of the finite frame map with strictly positive weights and complete analysis. -/
noncomputable def weightedFrameInverse (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (hc : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) : V ≃ₗ[ℝ] V :=
  (LinearEquiv.ofBijective (frame p e) (frame_bijective p e hp hc)).symm

/-- The dual specified by the inverse frame and the reciprocal reference weight. -/
noncomputable def weightedDual (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (hc : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) (i : I) : V :=
  (p i)⁻¹ • weightedFrameInverse p e hp hc (e i)

/-- Applying the weighted dual to the original analysis coefficients reconstructs every input. -/
theorem weighted_dual_reconstruct (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (hc : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) (x : V) :
    (∑ i, ⟪e i, x⟫_ℝ • weightedDual p e hp hc i) = x := by
  let F := weightedFrameInverse p e hp hc
  calc
    (∑ i, ⟪e i, x⟫_ℝ • weightedDual p e hp hc i) =
        ∑ i, (⟪e i, x⟫_ℝ / p i) • F (e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [weightedDual, smul_smul, div_eq_mul_inv]
    _ = F (frame p e x) := by
      change (∑ i, (⟪e i, x⟫_ℝ / p i) • F (e i)) =
        F (∑ i, (⟪e i, x⟫_ℝ / p i) • e i)
      simp only [map_sum, map_smul]
    _ = x := LinearEquiv.symm_apply_apply
      (LinearEquiv.ofBijective (frame p e) (frame_bijective p e hp hc)) x

/-- Symmetry of the original frame transfers the inverse from the dual coefficient to its
observable argument. -/
theorem weighted_dual_coefficient (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (hc : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) (i : I) (x : V) :
    ⟪weightedDual p e hp hc i, x⟫_ℝ = ⟪e i, weightedFrameInverse p e hp hc x⟫_ℝ / p i := by
  let F := LinearEquiv.ofBijective (frame p e) (frame_bijective p e hp hc)
  have h := frame_symm p e (F.symm (e i)) (F.symm x)
  change ⟪F (F.symm (e i)), F.symm x⟫_ℝ = ⟪F.symm (e i), F (F.symm x)⟫_ℝ at h
  simp only [LinearEquiv.apply_symm_apply] at h
  change ⟪(p i)⁻¹ • F.symm (e i), x⟫_ℝ = ⟪e i, F.symm x⟫_ℝ / p i
  rw [real_inner_smul_left, ← h, div_eq_mul_inv, mul_comm]

/-- The reference-weighted second-moment operator of the dual acts exactly as the frame inverse. -/
theorem weighted_dual_second_moment (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (hc : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) (x : V) :
    (∑ i, p i • (⟪weightedDual p e hp hc i, x⟫_ℝ • weightedDual p e hp hc i)) =
      weightedFrameInverse p e hp hc x := by
  calc
    _ = ∑ i, ⟪e i, weightedFrameInverse p e hp hc x⟫_ℝ • weightedDual p e hp hc i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, weighted_dual_coefficient]
      rw [show p i * (⟪e i, weightedFrameInverse p e hp hc x⟫_ℝ / p i) =
        ⟪e i, weightedFrameInverse p e hp hc x⟫_ℝ by field_simp [(hp i).ne']]
    _ = _ := weighted_dual_reconstruct p e hp hc (weightedFrameInverse p e hp hc x)

/-- With a faithful reference Born law, one explicit dual reconstructs every physical
input and realizes the frame inverse as its weighted second-moment operator. -/
def BornWeightedDualSpec : Prop :=
  ∀ {J : Type} [Fintype J] {d : ℕ} (E : FinitePOVM J d) (σ : Operator d)
    (hσ : IsDensityOperator σ)
    (hp : ∀ i, 0 < (povmRecordLaw E σ hσ).prob i)
    (hc : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0),
    let p := (povmRecordLaw E σ hσ).prob
    let e := effectVector E
    let D := weightedDual p e hp hc
    (∀ (ρ : Operator d) (hρ : IsDensityOperator ρ),
      (∑ i, (povmRecordLaw E ρ hρ).prob i • D i) =
        (⟨ρ, hρ.1.isHermitian⟩ : HermitianMat (Fin d) ℂ)) ∧
    (∀ x, (∑ i, p i • (⟪D i, x⟫_ℝ • D i)) = weightedFrameInverse p e hp hc x)

/-- Equations (B14) and (B15) for the physical outcome law and arbitrary input densities. -/
theorem born_weighted_dual : BornWeightedDualSpec := by
  intro J inst d E σ hσ hp hc
  refine ⟨?_, weighted_dual_second_moment _ _ hp hc⟩
  intro ρ hρ
  let ρH : HermitianMat (Fin d) ℂ := ⟨ρ, hρ.1.isHermitian⟩
  have h (i : J) : ⟪effectVector E i, ρH⟫_ℝ = (povmRecordLaw E ρ hρ).prob i := by
    rw [HermitianMat.inner_eq_re_trace]
    rfl
  have hreconstruct := weighted_dual_reconstruct (povmRecordLaw E σ hσ).prob (effectVector E) hp hc ρH
  simpa only [h] using hreconstruct

end Qatlib.Papers.GenFrameShad23.MainResults
