module

public import QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
public import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Matrix readout of the real equatorial protocol

For a real density matrix the Born weight is the sign-vector quadratic.
The second acquisition samples the diagonal of the same state. Their paired
score realizes the real part of Eq. (12) and has the centered variance bound
used in Theorem 2(i) of [EquatStabSh25].
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset Matrix
open scoped Classical
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence

namespace QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
private theorem symm_of_psd {ρ : Matrix J J ℝ} (hρ : ρ.PosSemidef) (i j : J) :
    ρ j i = ρ i j := by
  simpa using hρ.isHermitian.apply i j

omit [Fintype J] [DecidableEq J] in
private theorem entry_sq_le {ρ : Matrix J J ℝ} (hρ : ρ.PosSemidef) (i j : J) :
    (ρ i j) ^ 2 ≤ ρ i i * ρ j j := by
  let index : Fin 2 → J := fun k => if k = 0 then i else j
  have hsmall := hρ.submatrix index
  have poly (t : ℝ) : 0 ≤ ρ i i * (t * t) + (2 * ρ i j) * t + ρ j j := by
    let x : Fin 2 → ℝ := fun k => if k = 0 then t else 1
    have hp := hsmall.dotProduct_mulVec_nonneg x
    simp [x, index, dotProduct, Matrix.mulVec, Fin.sum_univ_two, symm_of_psd hρ i j] at hp
    nlinarith only [hp]
  have hd := discrim_le_zero poly
  unfold discrim at hd
  nlinarith only [hd]

omit [DecidableEq J] in
/-- A real density matrix has squared Frobenius norm at most one. -/
theorem density_frob_le {ρ : Matrix J J ℝ} (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    frobSq ρ ≤ 1 := by
  calc
    frobSq ρ ≤ ∑ i, ∑ j, ρ i i * ρ j j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => entry_sq_le hρ i j
    _ = 1 := by
      simp only [← mul_sum, ← sum_mul]
      change ρ.trace * ρ.trace = 1
      rw [htrace, one_mul]

omit [DecidableEq J] in
private theorem diag_frob_le (A : Matrix J J ℝ) : (∑ i, (A i i) ^ 2) ≤ frobSq A :=
  sum_le_sum fun i _ => single_le_sum (fun j _ => sq_nonneg (A i j)) (mem_univ i)

/-- Removing the uniform part of an observable leaves its traceless part. -/
def centered (A : Matrix J J ℝ) : Matrix J J ℝ :=
  A - (A.trace / (Fintype.card J : ℝ)) • (1 : Matrix J J ℝ)

private theorem centered_trace [Nonempty J] (A : Matrix J J ℝ) : (centered A).trace = 0 := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [centered, trace_sub, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]

private theorem centered_symm (A : Matrix J J ℝ) (hA : ∀ i j, A j i = A i j) (i j : J) :
    centered A j i = centered A i j := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [centered, hij, Ne.symm hij, hA i j]

private theorem quad_sub_scalar (A : Matrix J J ℝ) (c : ℝ) (x : SignCube J) :
    quad (A - c • 1) x = quad A x - c * (Fintype.card J : ℝ) := by
  have term (i j : J) : (A - c • 1) i j * character (pairSupport i j) x =
      A i j * character (pairSupport i j) x - (if i = j then c else 0) := by
    by_cases h : i = j
    · subst j
      simp [pairSupport, character]
    · simp [h]
  simp only [quad, Fintype.sum_prod_type, term, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, mul_comm c]

/-- The computational acquisition is the diagonal Born law. -/
def diagLaw (ρ : Matrix J J ℝ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) : FinDist J where
  prob i := ρ i i
  nonneg _ := hρ.diag_nonneg
  sum_one := htrace

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The real equatorial outcome law of a normalized positive semidefinite state. -/
def equatLaw (ρ : Matrix (I → Bool) (I → Bool) ℝ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    FinDist (SignCube (PhaseTerm I)) :=
  RealPhaseVariance.bornLaw (quad ρ) (quad_degree ρ)
    (fun x => by simpa [quad_eq_dot] using hρ.dotProduct_mulVec_nonneg (fun i => boolSign (x i)))
    ((quad_mean ρ).trans htrace)

/-- Eq. (12) uses the half quadratic score, diagonal readout and half-trace correction. -/
def matrixScore (A : Matrix (I → Bool) (I → Bool) ℝ) : SignCube (PhaseTerm I) × (I → Bool) → ℝ :=
  pairedScore (fun seed => quad A (phaseBits seed) / 2) (fun i => A i i) (A.trace / 2)

/-- Split the trace pairing into its diagonal and off-diagonal parts. -/
theorem trace_split (ρ A : Matrix J J ℝ) (hA : ∀ i j, A j i = A i j) :
    (ρ * A).trace = (∑ i, ρ i i * A i i) + ∑ i, ∑ j, if i = j then 0 else ρ i j * A i j := by
  have entry (i j : J) : ρ i j * A j i =
      (if i = j then ρ i j * A i j else 0) + (if i = j then 0 else ρ i j * A i j) := by
    by_cases h : i = j <;> simp [h, hA]
  calc
    (ρ * A).trace = ∑ i, ∑ j,
        ((if i = j then ρ i j * A i j else 0) + (if i = j then 0 else ρ i j * A i j)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => entry i j
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

private theorem equat_mean (ρ A : Matrix (I → Bool) (I → Bool) ℝ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (equatLaw ρ hρ htrace).expect (fun seed => quad A (phaseBits seed) / 2) =
      uniformMean (fun x => quad ρ x * quad A x) / 2 := by
  have matched : uniformMean (fun seed => quad ρ (phaseBits seed) * quad A (phaseBits seed)) =
      uniformMean (fun x => quad ρ x * quad A x) :=
    phase_sixwise.uniformMean_eq (fun s hs => ((quad_degree ρ).mul (quad_degree A)) s (by omega))
  rw [← matched, uniformMean, Finset.sum_div, Finset.sum_div]
  apply sum_congr rfl
  intro seed _
  change _ / _ * (_ / 2) = _ * _ / _ / 2
  ring

/-- The expectation of the real paired score is the trace pairing with the input state. -/
theorem matrix_score_mean (ρ A : Matrix (I → Bool) (I → Bool) ℝ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (hA : ∀ i j, A j i = A i j) :
    ((equatLaw ρ hρ htrace).independentPair (diagLaw ρ hρ htrace)).expect (matrixScore A) =
      (ρ * A).trace := by
  rw [matrixScore, paired_score_mean, equat_mean, quad_mean_mul ρ A hA, trace_split ρ A hA,
    htrace, one_mul]
  change (_ + 2 * _) / 2 + (∑ i, ρ i i * A i i) - _ / 2 = _
  ring

/-- The real paired variance for a traceless symmetric observable is bounded
by ten times the squared Frobenius norm. -/
theorem matrix_variance_traceless (ρ A : Matrix (I → Bool) (I → Bool) ℝ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (hA : ∀ i j, A j i = A i j)
    (hzero : A.trace = 0) :
    ((equatLaw ρ hρ htrace).independentPair (diagLaw ρ hρ htrace)).variance (matrixScore A) ≤
      10 * frobSq A := by
  have hstate := quad_mean_sq_le ρ (symm_of_psd hρ)
  have hobs := quad_mean_sq_le A hA
  rw [htrace] at hstate
  rw [hzero, zero_pow (by decide : 2 ≠ 0), zero_add] at hobs
  exact RealPhaseVariance.paired_variance_le (quad ρ) (quad A) (quad_degree ρ) (quad_degree A)
    (fun x => by simpa [quad_eq_dot] using hρ.dotProduct_mulVec_nonneg (fun i => boolSign (x i)))
    ((quad_mean ρ).trans htrace) (diagLaw ρ hρ htrace) (fun i => A i i) (A.trace / 2) (frobSq A)
    (by linarith only [hstate, density_frob_le hρ htrace]) hobs (diag_frob_le A)

private theorem center_score (A : Matrix (I → Bool) (I → Bool) ℝ) :
    matrixScore (centered A) =
      fun outcome => matrixScore A outcome - A.trace / (Fintype.card (I → Bool) : ℝ) := by
  have hn : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext outcome
  simp only [matrixScore, pairedScore, centered_trace, zero_div, sub_zero]
  have hquad : quad (centered A) (phaseBits outcome.1) = quad A (phaseBits outcome.1) - A.trace := by
    rw [centered, quad_sub_scalar, div_mul_cancel₀ _ hn]
  rw [hquad]
  simp [centered]
  ring

/-- Eq. (13) bounds the real paired variance by the trace square of the centered observable. -/
theorem matrix_variance_le (ρ A : Matrix (I → Bool) (I → Bool) ℝ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (hA : ∀ i j, A j i = A i j) :
    ((equatLaw ρ hρ htrace).independentPair (diagLaw ρ hρ htrace)).variance (matrixScore A) ≤
      10 * (centered A * centered A).trace := by
  have h := matrix_variance_traceless ρ (centered A) hρ htrace (centered_symm A hA) (centered_trace A)
  rw [center_score, variance_sub_const, frob_eq_trace_sq _ (centered_symm A hA)] at h
  exact h

/-- Failure probability for a shared median run on the actual independent record law. -/
def medianFailure {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (p : FinDist X) (score : Z → X → ℝ) (μ : Z → ℝ) (r m : ℕ) (ε : ℝ) : ℝ :=
  ∑ record ∈ Finset.univ.filter (fun record =>
    ∃ z, ε < |sharedShotMedian (score z) r m record - μ z|), (sharedShotLaw p r m).prob record

/-- The real matrix instance of Theorem 2(i) gives simultaneous confidence
with two copies per pair and a block variance budget of `10 * energy`. -/
theorem matrix_median_confidence {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℝ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℝ) (hsym : ∀ z i j, obs z j i = obs z i j)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (henergy : ∀ z, (centered (obs z) * centered (obs z)).trace ≤ energy) :
    let m := medianBlockSize (10 * energy) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    let p := (equatLaw ρ hρ htrace).independentPair (diagLaw ρ hρ htrace)
    medianFailure p (fun z => matrixScore (obs z)) (fun z => (ρ * obs z).trace) r m ε ≤ δ :=
  shared_shot_median_confidence _ (fun z => matrixScore (obs z)) (fun z => (ρ * obs z).trace)
    hε hδ (fun z => matrix_score_mean ρ (obs z) hρ htrace (hsym z))
    (fun z => (matrix_variance_le ρ (obs z) hρ htrace (hsym z)).trans
      (mul_le_mul_of_nonneg_left (henergy z) (by norm_num)))

end QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
