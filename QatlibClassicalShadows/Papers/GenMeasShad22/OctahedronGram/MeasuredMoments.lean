/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.GenMeasShad22.OctahedronGram
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MeasuredPauliShadows
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic

/-!
# Measured moments of the qubit octahedron snapshot

The six probabilities are those of the Pauli measurement instrument on a density
operator. The snapshot score has the mean and variance immediately preceding Eq. (4) of the
[fixed preprint](https://arxiv.org/pdf/2205.08990v2#page=2).
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.GenMeasShad22.OctahedronGram.MeasuredMoments

open Matrix
open scoped ComplexOrder
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false

/-- The real score of one observed octahedron snapshot for a qubit observable. -/
def snapshotScore (X : QubitOperator) (o : Fin 3 × Bool) : ℝ :=
  (PauliShadow o.2 o.1 * X).trace.re

/-- The physical effects weighted by their squared snapshot scores. -/
def momentOperator (X : QubitOperator) : QubitOperator :=
  ∑ o : Fin 3 × Bool, (snapshotScore X o ^ 2 : ℝ) • octahedronEffect o.1 o.2

/-- The trace of the product of two Hermitian matrices has zero imaginary part. -/
private theorem trace_im_zero {A B : QubitOperator} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star ((A * B).trace) = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    Matrix.trace_mul_comm]

/-- Each physical record probability is the trace pairing with its normalized effect. -/
theorem born_mass (ρ : QubitOperator) (hρ : IsDensityOperator ρ) (o : Fin 3 × Bool) :
    (pauliRecordDist ρ hρ).prob o = (ρ * octahedronEffect o.1 o.2).trace.re := by
  rw [(pauli_record_dist_physical ρ hρ o.1 o.2).1,
    (pauli_record_kraus_and_mass.2 ρ o).2, octahedronEffect, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_mul_comm (PauliProjector o.1 o.2) ρ,
    smul_eq_mul, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  simp [Complex.mul_re]

/-- For a Hermitian observable, the snapshot trace pairing is real. -/
theorem score_trace_real (X : QubitOperator) (hX : X.IsHermitian) (o : Fin 3 × Bool) :
    (PauliShadow o.2 o.1 * X).trace.im = 0 := by
  apply trace_im_zero _ hX
  rw [Matrix.IsHermitian, PauliShadow, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, pauliProjector_conjTranspose, Matrix.conjTranspose_one]
  norm_num

/-- The mean score under the actual Born law is the observable expectation. -/
theorem score_mean (ρ : QubitOperator) (hρ : IsDensityOperator ρ) (X : QubitOperator) :
    (pauliRecordDist ρ hρ).expect (snapshotScore X) = (ρ * X).trace.re := by
  have effectHermitian (a : Fin 3) (b : Bool) : (octahedronEffect a b).IsHermitian := by
    rw [Matrix.IsHermitian, octahedronEffect, Matrix.conjTranspose_smul,
      pauliProjector_conjTranspose,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    simp
  have weightReal (a : Fin 3) (b : Bool) : (ρ * octahedronEffect a b).trace.im = 0 :=
    trace_im_zero hρ.1.isHermitian (effectHermitian a b)
  have traceMean := congrArg Complex.re (mean_observable ρ X)
  simp only [Complex.re_sum, Complex.mul_re, weightReal,
    zero_mul, sub_zero] at traceMean
  simpa only [FinDist.expect, Fintype.sum_prod_type, born_mass, snapshotScore] using traceMean

/-- The raw second moment pairs the density operator with the squared-score effect operator. -/
theorem score_second (ρ : QubitOperator) (hρ : IsDensityOperator ρ) (X : QubitOperator) :
    (pauliRecordDist ρ hρ).expect (fun o => snapshotScore X o ^ 2) =
      (ρ * momentOperator X).trace.re := by
  simp only [FinDist.expect, born_mass, momentOperator, Finset.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_comm]

/-- The actual Born variance is the physical second moment less the square of the mean. -/
theorem score_variance (ρ : QubitOperator) (hρ : IsDensityOperator ρ) (X : QubitOperator) :
    (pauliRecordDist ρ hρ).variance (snapshotScore X) =
      (ρ * momentOperator X).trace.re - (ρ * X).trace.re ^ 2 := by
  rw [FinDist.variance_eq_expect_sq_sub, score_mean, score_second]

/-- The closed contract for the mean, second moment and variance of the qubit snapshot. -/
def OctahedralMoments : Prop :=
  ∀ (ρ : QubitOperator) (hρ : IsDensityOperator ρ) (X : QubitOperator), X.IsHermitian →
    (∀ o : Fin 3 × Bool, (PauliShadow o.2 o.1 * X).trace.im = 0) ∧
    (pauliRecordDist ρ hρ).expect (snapshotScore X) = (ρ * X).trace.re ∧
    (pauliRecordDist ρ hρ).expect (fun o => snapshotScore X o ^ 2) =
      (ρ * momentOperator X).trace.re ∧
    (pauliRecordDist ρ hρ).variance (snapshotScore X) =
      (ρ * momentOperator X).trace.re - (ρ * X).trace.re ^ 2

/-- The qubit instrument and its inverse snapshots satisfy the measured moment contract. -/
theorem octahedral_moments : OctahedralMoments :=
  fun ρ hρ X hX => ⟨score_trace_real X hX, score_mean ρ hρ X, score_second ρ hρ X,
    score_variance ρ hρ X⟩

end Qatlib.Papers.GenMeasShad22.OctahedronGram.MeasuredMoments
