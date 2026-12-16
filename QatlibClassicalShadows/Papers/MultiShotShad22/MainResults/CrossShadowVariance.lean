/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.MultiShotShadow
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PhyslibStates
import Mathlib.Tactic

/-!
# Attained shadow moments and the grouped variance bound

[ZhouLiuMulti23], equations (4)–(7), [arXiv:2212.11068v2](https://arxiv.org/abs/2212.11068v2).
Use the actual repeated-setting record, with finite setting distribution,
positive group and shot counts, and invertible measurement frame. Compactness gives
attainment over physical states, and a weighted Euclidean vector gives the triangle
inequality. The source’s continuous Haar case requires a separate measure model.
-/

@[expose] public section

namespace Qatlib.Papers.MultiShotShad22.MainResults

open Qatlib Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical BigOperators ComplexOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [Fintype S] {D : ℕ}

/-- The one-outcome second moment in equation (4), defined on all matrices for continuity. -/
noncomputable def gammaOne (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D) : ℝ :=
  μ.expect fun u => ∑ b, ((U u * ρ * (U u)ᴴ) b b).re *
    ensembleStatistic μ U hM O (u, b) ^ 2

/-- The same-setting two-outcome moment in equation (4), factored as one squared fiber mean. -/
noncomputable def gammaTwo (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D) : ℝ :=
  μ.expect fun u => (∑ b, ((U u * ρ * (U u)ᴴ) b b).re *
    ensembleStatistic μ U hM O (u, b)) ^ 2

/-- The squared single-outcome shadow norm is the supremum over physical density inputs. -/
noncomputable def shadowMomentMax (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (O : Operator D) : ℝ :=
  sSup ((gammaOne μ U hM · O) '' {ρ | IsDensityOperator ρ})

/-- The cross-shadow quantity of equation (5) is the square root of the maximal cross moment. -/
noncomputable def crossShadowNorm (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (O : Operator D) : ℝ :=
  Real.sqrt (sSup ((gammaTwo μ U hM · O) '' {ρ | IsDensityOperator ρ}))

/-- The image of the compact mixed-state space is the set of physical density matrices. -/
private theorem density_compact : IsCompact {ρ : Operator D | IsDensityOperator ρ} := by
  have hcompact : IsCompact (Set.range (MState.m (d := Fin D))) :=
    isCompact_range MState.Continuous_Matrix
  convert hcompact using 1
  ext ρ
  constructor
  · intro hρ
    exact ⟨densityMatrixEquivMState (Fin D) ⟨ρ, hρ⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.psd, s.tr'⟩

/-- The single-outcome moment is continuous in the input matrix. -/
private theorem gamma_one_continuous (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (O : Operator D) :
    Continuous (gammaOne μ U hM · O) := by
  unfold gammaOne FinDist.expect
  simp only [Matrix.mul_apply]
  fun_prop

/-- The repeated-setting cross moment is continuous in the input matrix. -/
private theorem gamma_two_continuous (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (O : Operator D) :
    Continuous (gammaTwo μ U hM · O) := by
  unfold gammaTwo FinDist.expect
  simp only [Matrix.mul_apply]
  fun_prop

/-- The cross moment is nonnegative because each conditional mean is squared. -/
private theorem gamma_two_nonneg (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D) :
    0 ≤ gammaTwo μ U hM ρ O := by
  unfold gammaTwo FinDist.expect
  exact Finset.sum_nonneg fun u _ => mul_nonneg (μ.nonneg u) (sq_nonneg _)

/-- A continuous score maximized over actual densities attains its supremum. -/
private theorem compact_maximum (f : Operator D → ℝ) (hf : Continuous f)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    ∃ σ : Operator D, IsDensityOperator σ ∧ f σ = sSup (f '' {A | IsDensityOperator A}) := by
  let K : Set (Operator D) := {A | IsDensityOperator A}
  have hK : IsCompact K := density_compact
  obtain ⟨σ, hσ, hmax⟩ := hK.exists_isMaxOn ⟨ρ, hρ⟩ hf.continuousOn
  have hbound : ∀ x ∈ K, f x ≤ f σ := fun x hx => hmax hx
  have hbounded : BddAbove (f '' K) := by
    refine ⟨f σ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hbound x hx
  have hmem : f σ ∈ f '' K := ⟨σ, hσ, rfl⟩
  refine ⟨σ, hσ, le_antisymm (le_csSup hbounded hmem) ?_⟩
  apply csSup_le ⟨f σ, hmem⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hy
  rw [← hxy]
  exact hbound x hx

/-- The exact cross-shadow expression in equation (5) has a maximizing physical state. -/
theorem cross_shadow_norm_attained (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) :
    ∃ σ : Operator D, IsDensityOperator σ ∧
      crossShadowNorm μ U hM O = Real.sqrt (gammaTwo μ U hM σ O) ∧
      ∀ τ : Operator D, IsDensityOperator τ →
        Real.sqrt (gammaTwo μ U hM τ O) ≤ crossShadowNorm μ U hM O := by
  let K : Set (Operator D) := {A | IsDensityOperator A}
  let f := (gammaTwo μ U hM · O)
  have hcont := gamma_two_continuous μ U hM O
  obtain ⟨σ, hσ, hmax⟩ := compact_maximum f hcont ρ hρ
  have hbound := (density_compact.image hcont : IsCompact (f '' K)).bddAbove
  refine ⟨σ, hσ, ?_, ?_⟩
  · exact congrArg Real.sqrt hmax.symm
  · intro τ hτ
    exact Real.sqrt_le_sqrt (le_csSup hbound ⟨τ, hτ, rfl⟩)

/-- The Euclidean coordinates weight each conditional score mean by the square root of its setting mass. -/
private noncomputable def crossVector (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D) :
    EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun u => Real.sqrt (μ.prob u) *
    ∑ b, ((U u * ρ * (U u)ᴴ) b b).re * ensembleStatistic μ U hM O (u, b)

/-- The Euclidean norm of the weighted score means is the square root of the cross moment. -/
private theorem cross_vector_norm (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D) :
    ‖crossVector μ U hM ρ O‖ = Real.sqrt (gammaTwo μ U hM ρ O) := by
  have hsq : ‖crossVector μ U hM ρ O‖ ^ 2 = gammaTwo μ U hM ρ O := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [crossVector, PiLp.toLp_apply, mul_pow, Real.sq_sqrt (μ.nonneg _),
      gammaTwo, FinDist.expect]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Inverse scores and their weighted conditional means are additive in the observable. -/
private theorem cross_vector_add (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ A B : Operator D) :
    crossVector μ U hM ρ (A + B) = crossVector μ U hM ρ A + crossVector μ U hM ρ B := by
  ext u
  simp only [crossVector, PiLp.toLp_apply, PiLp.add_apply, ensembleStatistic,
    Matrix.add_mul, Matrix.trace_add, Complex.add_re, mul_add, Finset.sum_add_distrib]

/-- Appendix A.1's triangle inequality for the cross-shadow quantity in the finite model. -/
theorem cross_shadow_norm_add_le (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ A B : Operator D)
    (hρ : IsDensityOperator ρ) :
    crossShadowNorm μ U hM (A + B) ≤ crossShadowNorm μ U hM A + crossShadowNorm μ U hM B := by
  obtain ⟨σ, hσ, hmax, _⟩ := cross_shadow_norm_attained μ U hM ρ (A + B) hρ
  obtain ⟨_, _, _, hA⟩ := cross_shadow_norm_attained μ U hM ρ A hρ
  obtain ⟨_, _, _, hB⟩ := cross_shadow_norm_attained μ U hM ρ B hρ
  rw [hmax, ← cross_vector_norm, cross_vector_add]
  apply (norm_add_le _ _).trans
  exact add_le_add ((cross_vector_norm μ U hM σ A).le.trans (hA σ hσ))
    ((cross_vector_norm μ U hM σ B).le.trans (hB σ hσ))

/-- A physical state’s cross moment is bounded by the squared maximal cross-shadow quantity. -/
private theorem gamma_two_le_cross_shadow_norm_sq (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) :
    gammaTwo μ U hM ρ O ≤ crossShadowNorm μ U hM O ^ 2 := by
  have hcont := gamma_two_continuous μ U hM O
  have hbound := (density_compact.image hcont).bddAbove
  have hle := le_csSup hbound (show gammaTwo μ U hM ρ O ∈
      (gammaTwo μ U hM · O) '' {A | IsDensityOperator A} from ⟨ρ, hρ, rfl⟩)
  rw [crossShadowNorm, Real.sq_sqrt ((gamma_two_nonneg μ U hM ρ O).trans hle)]
  exact hle

/-- The actual grouped inverse-score law satisfies the centered equation (6). -/
theorem grouped_variance_eq (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K) :
    let O₀ := O - (O.trace / D) • 1
    (independentSampleLaw (fun _ : Fin M => settingShots μ (rotatedBornLaw U hU ρ hρ) K)).variance
      (FinDist.avg (groupAverage (fun u b => ensembleStatistic μ U hM O (u, b)))) =
      (gammaOne μ U hM ρ O₀ / K +
        (1 - 1 / (K : ℝ)) * gammaTwo μ U hM ρ O₀ -
        (Matrix.trace (O₀ * ρ)).re ^ 2) / M := by
  intro O₀
  rw [shadow_variance_traceless μ U hU hM ρ O hρ hm hk]
  rw [multi_shot_shadow_variance μ U hU hM ρ O₀ hρ hm hk]
  unfold gammaOne gammaTwo
  have square_sum (f : Fin D → ℝ) : (∑ b, f b) ^ 2 = ∑ b, ∑ c, f b * f c := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [inverse_score_diagonal, square_sum]

/-- Theorem 1, equation (7), for the source's actual finite repeated-setting experiment. -/
theorem grouped_variance_le (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K) :
    let O₀ := O - (O.trace / D) • 1
    (independentSampleLaw (fun _ : Fin M => settingShots μ (rotatedBornLaw U hU ρ hρ) K)).variance
      (FinDist.avg (groupAverage (fun u b => ensembleStatistic μ U hM O (u, b)))) ≤
      (shadowMomentMax μ U hM O₀ / K + (1 - 1 / (K : ℝ)) * crossShadowNorm μ U hM O₀ ^ 2) / M := by
  intro O₀
  rw [grouped_variance_eq μ U hU hM ρ O hρ hm hk]
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hcoef : 0 ≤ 1 - 1 / (K : ℝ) := by
    rw [sub_nonneg]
    exact (div_le_one (zero_lt_one.trans_le hk')).mpr hk'
  have hfirst : gammaOne μ U hM ρ O₀ ≤ shadowMomentMax μ U hM O₀ := by
    have hcont := gamma_one_continuous μ U hM O₀
    exact le_csSup (density_compact.image hcont).bddAbove ⟨ρ, hρ, rfl⟩
  have hsecond := gamma_two_le_cross_shadow_norm_sq μ U hM ρ O₀ hρ
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  calc
    _ ≤ gammaOne μ U hM ρ O₀ / K + (1 - 1 / (K : ℝ)) * gammaTwo μ U hM ρ O₀ :=
      sub_le_self _ (sq_nonneg _)
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hfirst (Nat.cast_nonneg K))
      (mul_le_mul_of_nonneg_left hsecond hcoef)

end Qatlib.Papers.MultiShotShad22.MainResults
