/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.MUBShadowWC23.CompleteSpan
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dimension scaling of the minimal-Clifford shadow score

[MinCliffMUB24], Theorem 1 and Observation 1, use the complete MUB frame.
A uniformly chosen basis contributes the inverse dimension-plus-one
factor in the actual outcome weights. The corresponding centered observable
score contributes the square of dimension plus one. Multiplying the factors
proves the worst-case and maximally mixed estimates.

[Versioned source](https://arxiv.org/abs/2310.18749v2)
-/

@[expose] public section
namespace Qatlib.Papers.MinCliffMUB24

open Matrix
open scoped BigOperators
open Qatlib.Papers.MUBShadowWC23.UniformChannel

/-- The real Born trace of an observable against a specified basis atom. -/
noncomputable def overlap {d : ℕ} (frame : MubProjectors d)
    (A : Operator d) (basis : Fin (d + 1)) (outcome : Fin d) : ℝ :=
  (A * frame.atom basis outcome).trace.re

/-- The real second moment after multiplying each Born mass by the squared inverse score.
The uniform basis mass cancels one factor in the squared inverse score. -/
noncomputable def squaredScore {d : ℕ} (frame : MubProjectors d) (A ρ : Operator d) : ℝ :=
  ((d : ℝ) + 1) * ∑ j, ∑ k, (overlap frame A j k) ^ 2 * overlap frame ρ j k

/-- For two Hermitian matrices the trace of their product is fixed by conjugation. -/
private theorem trace_imaginary_zero {d : ℕ} (A B : Operator d)
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) : (A * B).trace.im = 0 := by
  have hr : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm B A]
  have him := congrArg Complex.im hr
  change -(A * B).trace.im = (A * B).trace.im at him
  linarith

/-- The complete frame identities imply the sum of squared overlaps for every traceless
Hermitian observable, without assuming a supplied expansion of the observable. -/
theorem sum_overlap_sq {n : ℕ} (frame : MubProjectors (n + 1)) (A : Operator (n + 1))
    (hA : Matrix.IsHermitian A) (h0 : A.trace = 0) (atoms : ∀ j k, Matrix.IsHermitian (frame.atom j k)) :
    (∑ j, ∑ k, (overlap frame A j k) ^ 2) = (A * A).trace.re := by
  have hf : numerator frame A = A := by
    rw [numerator_all]
    simp [addTrace, h0]
  have hs : (∑ j, ∑ k, (A * frame.atom j k).trace ^ 2) = (A * A).trace := by
    calc
      _ = (A * numerator frame A).trace := by
        simp only [numerator, LinearMap.sum_apply, basis_map_apply, Matrix.mul_sum,
          Matrix.trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul, pow_two]
      _ = _ := by rw [hf]
  have himag (j : Fin (n + 1 + 1)) (k : Fin (n + 1)) :
      (A * frame.atom j k).trace.im = 0 :=
    trace_imaginary_zero A _ hA (atoms j k)
  have hr := congrArg Complex.re hs
  simpa only [overlap, Complex.re_sum, pow_two, Complex.mul_re, himag, mul_zero,
    sub_zero] using hr

/-- Each Born probability lies below one, so the maximum centered second moment is at most
dimension plus one times the trace of the squared observable. -/
theorem worst_case_second_moment {n : ℕ} (frame : MubProjectors (n + 1))
    (A ρ : Operator (n + 1)) (hA : Matrix.IsHermitian A) (h0 : A.trace = 0)
    (atoms : ∀ j k, Matrix.IsHermitian (frame.atom j k))
    (bornUpper : ∀ j k, overlap frame ρ j k ≤ 1) :
    squaredScore frame A ρ ≤ (((n + 1 : ℕ) : ℝ) + 1) * (A * A).trace.re := by
  rw [squaredScore, ← sum_overlap_sq frame A hA h0 atoms]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_of_le_one_right (sq_nonneg _) (bornUpper j k)

/-- The maximally mixed state has the source dimension-plus-one divided by dimension scaling. -/
theorem mixed_second_moment {n : ℕ} (frame : MubProjectors (n + 1)) (A : Operator (n + 1))
    (hA : Matrix.IsHermitian A) (h0 : A.trace = 0) (atoms : ∀ j k, Matrix.IsHermitian (frame.atom j k)) :
    squaredScore frame A (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • 1) =
      ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) * (A * A).trace.re := by
  have hm (j : Fin (n + 1 + 1)) (k : Fin (n + 1)) :
      overlap frame (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • 1) j k = (((n + 1 : ℕ) : ℝ)⁻¹) := by
    simp only [overlap, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      frame.atomTrace, smul_eq_mul, mul_one, Complex.ofReal_re]
  simp only [squaredScore, hm, ← Finset.sum_mul, sum_overlap_sq frame A hA h0 atoms]
  ring

/-- One outcome supplies the dimension-scaled lower bound used in the centered-score
variance observation, with the squared mean explicitly subtracted. -/
theorem variance_lower_of_outcome {d : ℕ} (frame : MubProjectors d) (A ρ : Operator d)
    (μ : ℝ) (j : Fin (d + 1)) (k : Fin d)
    (bornNonneg : ∀ b x, 0 ≤ overlap frame ρ b x) :
    ((d : ℝ) + 1) * (overlap frame A j k) ^ 2 * overlap frame ρ j k - μ ^ 2 ≤
      squaredScore frame A ρ - μ ^ 2 := by
  apply sub_le_sub_right
  rw [squaredScore, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.single_le_sum (fun x _ => mul_nonneg (sq_nonneg _) (bornNonneg j x))
    (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun b _ =>
        Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (bornNonneg b x))
        (Finset.mem_univ j))

end Qatlib.Papers.MinCliffMUB24
