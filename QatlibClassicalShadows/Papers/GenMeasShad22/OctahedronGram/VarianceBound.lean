/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.GenMeasShad22.OctahedronGram.MeasuredMoments
public import Qatlib.Foundations.Information.Statistics.FiniteStats.BornEstimator.SecondMoment
import Mathlib.Tactic

/-!
# Variance and repeated sampling for the qubit octahedron

The maximum eigenvalue of the physical second-moment operator bounds the
single-shot variance. Its maximum over a nonempty finite family also controls
simultaneous estimation from the same independent measurement records.
See Eqs. (4)–(5) of the [fixed preprint](https://arxiv.org/pdf/2205.08990v2#page=2).
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.GenMeasShad22.OctahedronGram.VarianceBound

open Matrix
open scoped ComplexOrder
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.FiniteStats.BornEstimator (largestEigenvalue exp_le_largest)
open MeasuredMoments

set_option autoImplicit false

/-- The real squared-score weighting of the effects yields a Hermitian operator. -/
def hermitianMoment (X : QubitOperator) : HermitianMat (Fin 2) ℂ := by
  refine ⟨momentOperator X, ?_⟩
  change (momentOperator X)ᴴ = momentOperator X
  rw [momentOperator, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro o _
  simp only [Matrix.conjTranspose_smul, star_trivial, octahedronEffect,
    pauliProjector_conjTranspose]
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  simp

/-- The mixed-state wrapper of the physical input preserves its trace and positivity. -/
def momentState (ρ : QubitOperator) (hρ : IsDensityOperator ρ) : MState (Fin 2) :=
  ⟨⟨ρ, hρ.1.isHermitian⟩, HermitianMat.zero_le_iff.mpr hρ.1, by
    have tr := congrArg Complex.re (HermitianMat.trace_eq_trace (R := ℝ)
      (⟨ρ, hρ.1.isHermitian⟩ : HermitianMat (Fin 2) ℂ))
    change HermitianMat.trace (⟨ρ, hρ.1.isHermitian⟩ : HermitianMat (Fin 2) ℂ) =
      ρ.trace.re at tr
    exact tr.trans (show ρ.trace.re = 1 from congrArg Complex.re hρ.2)⟩

/-- The qubit snapshot variance is bounded by the maximum eigenvalue of its second moment. -/
theorem variance_le_largest (ρ : QubitOperator) (hρ : IsDensityOperator ρ)
    (X : QubitOperator) :
    (pauliRecordDist ρ hρ).variance (snapshotScore X) ≤ largestEigenvalue (hermitianMoment X) := by
  have tracePair : (momentState ρ hρ).exp_val (hermitianMoment X) =
      (ρ * momentOperator X).trace.re := by
    have h := congrArg Complex.re (HermitianMat.inner_eq_trace_mul (R := ℝ)
      (momentState ρ hρ).M (hermitianMoment X))
    exact h
  rw [score_variance, ← tracePair]
  exact (sub_le_self _ (sq_nonneg _)).trans (exp_le_largest _ _)

/-- For any positive number of independent physical shots the sample mean is unbiased. -/
theorem independent_mean (ρ : QubitOperator) (hρ : IsDensityOperator ρ) (X : QubitOperator)
    (N : ℕ) (hN : 0 < N) :
    (∑ ω : Fin N → Fin 3 × Bool, (pauliRecordDist ρ hρ).probOf ω *
      FinDist.avg (snapshotScore X) ω) = (ρ * X).trace.re := by
  rw [FinDist.expect_avg _ _ hN, score_mean]

/-- Independent measurement records give the maximal-eigenvalue confidence bound. -/
theorem independent_failure (ρ : QubitOperator) (hρ : IsDensityOperator ρ) (X : QubitOperator)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    FinDist.probEvent (L := N) (pauliRecordDist ρ hρ)
      (fun ω => ε < |FinDist.avg (snapshotScore X) ω - (ρ * X).trace.re|) ≤
      largestEigenvalue (hermitianMoment X) / ((N : ℝ) * ε ^ 2) := by
  have h := FinDist.chebyshev_avg (pauliRecordDist ρ hρ) (snapshotScore X) hN ε hε
  rw [score_mean] at h
  exact h.trans (div_le_div_of_nonneg_right (variance_le_largest ρ hρ X) (by positivity))


/-- The qubit shadow norm bound from the largest eigenvalue of the physical moment operator. -/
def shadowNormSq (X : QubitOperator) : ℝ :=
  largestEigenvalue (hermitianMoment X)

/-- The maximum of the qubit shadow norm over a nonempty finite family of observables. -/
def familyBound {m : ℕ} (X : Fin (m + 1) → QubitOperator) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => shadowNormSq (X i)

/-- Every observable in the finite family is bounded by the same maximal shadow norm. -/
theorem shadow_norm_le_family {m : ℕ} (X : Fin (m + 1) → QubitOperator)
    (i : Fin (m + 1)) : shadowNormSq (X i) ≤ familyBound X :=
  Finset.le_sup' (fun j => shadowNormSq (X j)) (Finset.mem_univ i)

/-- The failure probability for any observable in the family is controlled by its size
and the maximal shadow norm, even though all scores use the same record. -/
theorem simultaneous_failure (ρ : QubitOperator) (hρ : IsDensityOperator ρ)
    {m : ℕ} (X : Fin (m + 1) → QubitOperator) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 < ε) :
    FinDist.probEvent (L := N) (pauliRecordDist ρ hρ)
      (fun ω => ∃ i, ε < |FinDist.avg (snapshotScore (X i)) ω - (ρ * X i).trace.re|) ≤
      (m + 1 : ℝ) * (familyBound X / ((N : ℝ) * ε ^ 2)) := by
  let p := pauliRecordDist ρ hρ
  let bad (i : Fin (m + 1)) (ω : Fin N → Fin 3 × Bool) :=
    ε < |FinDist.avg (snapshotScore (X i)) ω - (ρ * X i).trace.re|
  calc
    p.probEvent (fun ω => ∃ i, bad i ω) ≤ ∑ i, p.probEvent (bad i) :=
      FinDist.union_bound p bad
    _ ≤ ∑ _i : Fin (m + 1), familyBound X / ((N : ℝ) * ε ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (independent_failure ρ hρ (X i) N hN ε hε).trans
        (div_le_div_of_nonneg_right (shadow_norm_le_family X i) (by positivity))
    _ = (m + 1 : ℝ) * (familyBound X / ((N : ℝ) * ε ^ 2)) := by
      simp [nsmul_eq_mul]

/-- The variance, repeated-mean and simultaneous-confidence bounds for six-port shadows. -/
def OctahedralSampling : Prop :=
  ∀ (ρ : QubitOperator) (hρ : IsDensityOperator ρ),
    (∀ X : QubitOperator, (pauliRecordDist ρ hρ).variance (snapshotScore X) ≤ shadowNormSq X) ∧
    (∀ (X : QubitOperator) (N : ℕ), 0 < N →
      (∑ ω : Fin N → Fin 3 × Bool, (pauliRecordDist ρ hρ).probOf ω *
        FinDist.avg (snapshotScore X) ω) = (ρ * X).trace.re) ∧
    (∀ (m : ℕ) (X : Fin (m + 1) → QubitOperator) (N : ℕ), 0 < N →
      ∀ ε : ℝ, 0 < ε →
      FinDist.probEvent (L := N) (pauliRecordDist ρ hρ)
        (fun ω => ∃ i, ε < |FinDist.avg (snapshotScore (X i)) ω - (ρ * X i).trace.re|) ≤
        (m + 1 : ℝ) * (familyBound X / ((N : ℝ) * ε ^ 2)))

/-- The six-port Born model obeys the variance and finite-family sampling contract. -/
theorem octahedral_sampling : OctahedralSampling :=
  fun ρ hρ => ⟨variance_le_largest ρ hρ, independent_mean ρ hρ,
    fun _ X N hN ε hε => simultaneous_failure ρ hρ X N hN ε hε⟩

end Qatlib.Papers.GenMeasShad22.OctahedronGram.VarianceBound
