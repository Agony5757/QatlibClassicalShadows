module

public import QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget
public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMixedQuad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unbiased complex ESPOVM scores and finite simultaneous confidence -/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMixedQuad
open QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexRealMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The dimension-scaled complex measurement score before the diagonal and trace corrections. -/
def phaseScore (A : Matrix (I → Bool) (I → Bool) ℂ) (s : ComplexSeed I) : ℝ :=
  (complexQuad A (complexPhase s)).re

/-- The estimator of Eq. (12) on one ESPOVM label and one computational word. -/
def complexScore (A : Matrix (I → Bool) (I → Bool) ℂ) : ComplexSeed I × (I → Bool) → ℝ :=
  pairedScore (phaseScore A) (fun i => (A i i).re) A.trace.re

/-- The two independent acquisitions on the same input density matrix. -/
def complexPair (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :=
  (complexLabelLaw ρ hρ ht).independentPair
    (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht))

private theorem weighted_expect (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (f : ComplexSeed I → ℝ) :
    (complexLabelLaw ρ hρ ht).expect f = uniformMean (fun s => phaseScore ρ s * f s) := by
  rw [FinDist.expect, uniformMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (Fintype.card (I → Bool) : ℝ) * (complexQuad ρ (complexPhaseVector s)).re /
    (Fintype.card (ComplexSeed I) : ℝ) * f s = _
  rw [normalized_quad, phaseScore]
  ring

/-- The complex two-copy estimate is unbiased for arbitrary Hermitian observables. -/
theorem complex_score_mean (ρ A : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hA : A.IsHermitian) :
    (complexPair ρ hρ ht).expect (complexScore A) = (ρ * A).trace.re := by
  rw [complexPair, complexScore, paired_score_mean, weighted_expect]
  simp only [phaseScore, pair_quad ρ A hρ.isHermitian hA, block_pair_mean ρ A hA, ht,
    Complex.one_re, one_mul, FinDist.expect, diagLaw, RealStateReduction.realPart]
  ring

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Remove the scalar part of a Hermitian observable. -/
def complexCenter (A : Matrix J J ℂ) : Matrix J J ℂ :=
  A - ((A.trace.re / (Fintype.card J : ℝ) : ℝ) : ℂ) • (1 : Matrix J J ℂ)

private theorem center_hermitian (A : Matrix J J ℂ) (hA : A.IsHermitian) :
    (complexCenter A).IsHermitian := by
  apply hA.sub
  exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])

private theorem center_trace [Nonempty J] (A : Matrix J J ℂ) :
    (complexCenter A).trace.re = 0 := by
  have hd : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [complexCenter, trace_sub, trace_smul, trace_one, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.natCast_re, div_mul_cancel₀ _ hd, sub_self]

omit [DecidableEq J] in
private theorem diag_bound (A : Matrix J J ℂ) :
    (∑ i, (A i i).re ^ 2) ≤ 2 * frobSq (realBlock A) := by
  rw [real_block_frob, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine Finset.sum_le_sum fun i _ => ?_
  classical
  calc
    _ ≤ Complex.normSq (A i i) := by
      rw [Complex.normSq_apply]
      nlinarith only [sq_nonneg (A i i).im]
    _ ≤ _ := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A i j)) (mem_univ i)

private theorem variance_zero_trace (ρ A : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hA : A.IsHermitian) (hz : A.trace.re = 0) :
    (complexPair ρ hρ ht).variance (complexScore A) ≤ 19 * (A * A).trace.re := by
  have br := real_block_psd ρ hρ
  have bt : (realBlock ρ).trace = 1 := by rw [real_block_trace, ht, Complex.one_re]
  have bs := block_symm A hA
  have hs := quad_mean_sq_le (realBlock ρ) (block_symm ρ hρ.isHermitian)
  have ha := quad_mean_sq_le (realBlock A) bs
  rw [bt] at hs
  rw [real_block_trace, hz, zero_pow (by decide : 2 ≠ 0), zero_add] at ha
  have hb := weighted_cube_bound (quad (realBlock ρ)) (quad (realBlock A)) (quad_degree _)
    (fun x => by simpa [quad_eq_dot] using br.dotProduct_mulVec_nonneg (fun i => boolSign (x i)))
    (frobSq (realBlock A)) (by linarith only [hs, density_frob_le br bt]) ha
  have hq : (complexLabelLaw ρ hρ ht).variance (phaseScore A) ≤
      36 * frobSq (realBlock A) := by
    rw [FinDist.variance_eq_expect_sq_sub]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    rw [weighted_expect]
    exact (square_quad ρ A hρ.isHermitian hA).le.trans hb
  have hd := (diagonal_variance_le
    (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht))
    (fun i => (A i i).re)).trans (diag_bound A)
  rw [complexPair, complexScore, paired_score_variance, ← block_trace_pair, ← frob_eq_trace_sq _ bs]
  linarith only [hq, hd]

private theorem center_score (A : Matrix (I → Bool) (I → Bool) ℂ) :
    complexScore (complexCenter A) = fun x =>
      complexScore A x - A.trace.re / (Fintype.card (I → Bool) : ℝ) := by
  let c := A.trace.re / (Fintype.card (I → Bool) : ℝ)
  have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have shift (s : ComplexSeed I) :
      phaseScore (complexCenter A) s = phaseScore A s - A.trace.re := by
    have h : complexQuad (complexCenter A) (complexPhase s) =
        complexQuad A (complexPhase s) - (c : ℂ) * complexQuad 1 (complexPhase s) := by
      simp only [complexQuad, complexCenter, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, c]
    rw [phaseScore, h, Complex.sub_re, Complex.re_ofReal_mul, phase_one]
    exact congrArg ((complexQuad A (complexPhase s)).re - ·) (div_mul_cancel₀ _ hd)
  funext x
  simp only [complexScore, pairedScore, center_trace, shift]
  simp only [complexCenter, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]
  ring

/-- Complex Eq. (13) with the explicit constant 19 for the centered trace square. -/
theorem complex_variance_le (ρ A : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hA : A.IsHermitian) :
    (complexPair ρ hρ ht).variance (complexScore A) ≤
      19 * (complexCenter A * complexCenter A).trace.re := by
  have h := variance_zero_trace ρ (complexCenter A) hρ ht (center_hermitian A hA) (center_trace A)
  rw [center_score, variance_sub_const] at h
  exact h

/-- Theorem 2(i) for the complex ESPOVM score with two copies per independent pair. -/
theorem complex_confidence {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℂ) (hsym : ∀ z, (obs z).IsHermitian)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (henergy : ∀ z, (complexCenter (obs z) * complexCenter (obs z)).trace.re ≤ energy) :
    let m := medianBlockSize (19 * energy) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    medianFailure (complexPair ρ hρ ht) (fun z => complexScore (obs z))
      (fun z => (ρ * obs z).trace.re) r m ε ≤ δ :=
  shared_shot_median_confidence _ (fun z => complexScore (obs z)) (fun z => (ρ * obs z).trace.re)
    hε hδ (fun z => complex_score_mean ρ (obs z) hρ ht (hsym z))
    (fun z => (complex_variance_le ρ (obs z) hρ ht (hsym z)).trans
      (mul_le_mul_of_nonneg_left (henergy z) (by norm_num)))

variable {Z : Type} [Fintype Z] [Nonempty Z]

/-- Theorem 2(i)'s maximum over the finite family of centered trace squares. -/
def maxEnergy (obs : Z → Matrix (I → Bool) (I → Bool) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun z =>
    (complexCenter (obs z) * complexCenter (obs z)).trace.re

/-- The exact maximum energy bounds both the complex failure probability and the
rounded total number of physical copies, even for a scalar observable family. -/
theorem complex_copy_bound [DecidableEq Z] (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (obs : Z → Matrix (I → Bool) (I → Bool) ℂ)
    (ha : ∀ z, (obs z).IsHermitian) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1) :
    let v := 19 * maxEnergy obs
    let m := medianBlockSize v ε
    let r := medianHalfWidth (Fintype.card Z) δ
    medianFailure (complexPair ρ hρ ht) (fun z => complexScore (obs z))
      (fun z => (ρ * obs z).trace.re) r m ε ≤ δ ∧
    (pairedCopyBudget (Fintype.card Z) v ε δ : ℝ) ≤
      12 * Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ) * (1 + 16 * v / ε ^ 2) := by
  have hmax (z : Z) : (complexCenter (obs z) * complexCenter (obs z)).trace.re ≤ maxEnergy obs :=
    Finset.le_sup' (fun k => (complexCenter (obs k) * complexCenter (obs k)).trace.re) (mem_univ z)
  have he : 0 ≤ maxEnergy obs := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    refine le_trans ?_ (hmax z)
    rw [← block_trace_pair, ← frob_eq_trace_sq _ (block_symm _ (center_hermitian _ (ha z)))]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨complex_confidence ρ hρ ht obs ha hε hδ hmax, paired_budget_le Fintype.card_pos
    (mul_nonneg (by norm_num) he) hδ hd⟩

end QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
