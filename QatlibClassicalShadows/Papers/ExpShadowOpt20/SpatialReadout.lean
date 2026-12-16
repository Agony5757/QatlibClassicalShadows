/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.ExpShadowOpt20.CountInversion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-! # Affine stabilizer vectors and spatial-mode readout

[ExpShadowOpt20], Appendix A, Equation (A4), generates every amplitude
of a chosen affine stabilizer label. The spatial readout of Section III
tests the corresponding optical mode. Propagation across the telescope
adds the Hermite–Gaussian Gouy phase. Applying the same phases to the
measurement mode cancels them in the single-mode overlap.

[Versioned source](https://arxiv.org/abs/2008.05234v1)
-/

@[expose] public section
namespace Qatlib.Papers.ExpShadowOpt20

open Matrix
open scoped BigOperators

/-- A binary coordinate string in the affine description. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- The affine coordinates of the supported amplitude in Equation (A4). -/
def affinePoint {n k : ℕ} (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (t : Bits n) (x : Bits k) : Bits n :=
  R *ᵥ x + t

/-- The support coordinates do not collide when the sampled matrix has full column rank. -/
theorem affine_point_injective {n k : ℕ} (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (t : Bits n) (hR : Function.Injective R.mulVec) :
    Function.Injective (affinePoint R t) :=
  fun _ _ h => hR (add_right_cancel h)

/-- The quadratic sign and linear imaginary phase attached to a supported amplitude. -/
def stabilizerPhase {k : ℕ} (Q : Matrix (Fin k) (Fin k) (ZMod 2))
    (c x : Bits k) : ℂ :=
  (if dotProduct x (Q *ᵥ x) = 0 then 1 else -1) *
    (if dotProduct c x = 0 then 1 else Complex.I)

/-- The phase never affects the intensity of a supported amplitude. -/
theorem stabilizer_phase_norm {k : ℕ} (Q : Matrix (Fin k) (Fin k) (ZMod 2))
    (c x : Bits k) : ‖stabilizerPhase Q c x‖ = 1 := by
  have hOne : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  unfold stabilizerPhase
  split_ifs <;> simp <;> exact hOne

/-- Explicit output vector from the sampled affine and phase parameters, including zero
amplitudes on basis strings outside the affine support. -/
noncomputable def spatialVector {n k : ℕ} (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (Q : Matrix (Fin k) (Fin k) (ZMod 2)) (c : Bits k) (t basis : Bits n) : ℂ :=
  ∑ x : Bits k, if affinePoint R t x = basis then
    stabilizerPhase Q c x / (Real.sqrt (2 ^ k : ℝ) : ℂ) else 0

/-- A supported component has the exact Eq. (A4) amplitude. -/
theorem spatial_vector_on_support {n k : ℕ} (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : Function.Injective R.mulVec) (Q : Matrix (Fin k) (Fin k) (ZMod 2))
    (c x : Bits k) (t : Bits n) :
    spatialVector R Q c t (affinePoint R t x) =
      stabilizerPhase Q c x / (Real.sqrt (2 ^ k : ℝ) : ℂ) := by
  simp [spatialVector, (affine_point_injective R t hR).eq_iff]

/-- A component outside the affine set has zero amplitude. -/
theorem spatial_vector_off_support {n k : ℕ} (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (Q : Matrix (Fin k) (Fin k) (ZMod 2)) (c : Bits k) (t basis : Bits n)
    (outside : ∀ x, affinePoint R t x ≠ basis) :
    spatialVector R Q c t basis = 0 := by
  simp [spatialVector, outside]

/-- Each occupied basis mode carries exactly one over the affine support size of the Born mass. -/
theorem spatial_vector_weight {n k : ℕ} (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : Function.Injective R.mulVec) (Q : Matrix (Fin k) (Fin k) (ZMod 2))
    (c x : Bits k) (t : Bits n) :
    ‖spatialVector R Q c t (affinePoint R t x)‖ ^ 2 = (2 ^ k : ℝ)⁻¹ := by
  rw [spatial_vector_on_support R hR, Complex.norm_div, stabilizer_phase_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    one_div, inv_pow, Real.sq_sqrt (by positivity)]

/-- The carrier of each Hermite–Gaussian mode picks up its respective propagation phase. -/
noncomputable def gouyPhase {ι : Type*} (order : ι → ℕ) (φ : ℝ) (i : ι) : ℂ :=
  Complex.exp ((φ * ((order i : ℝ) + 1) : ℝ) * Complex.I)

/-- The overlap selected by the spatial projection and the single-mode fiber. -/
noncomputable def spatialOverlap {ι : Type*} [Fintype ι] (tested input : ι → ℂ) : ℂ :=
  ∑ i, star (tested i) * input i

/-- Compensating the tested mode by the same Gouy propagation gives the ideal mode overlap
and therefore the ideal Born detection probability. -/
theorem compensated_overlap {ι : Type*} [Fintype ι] (order : ι → ℕ) (φ : ℝ)
    (tested input : ι → ℂ) :
    spatialOverlap (fun i => gouyPhase order φ i * tested i)
      (fun i => gouyPhase order φ i * input i) = spatialOverlap tested input := by
  unfold spatialOverlap
  apply Finset.sum_congr rfl
  intro i _
  have hg : star (gouyPhase order φ i) * gouyPhase order φ i = 1 := by
    unfold gouyPhase
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  calc
    _ = (star (gouyPhase order φ i) * gouyPhase order φ i) * (star (tested i) * input i) := by
      rw [star_mul]
      ring
    _ = _ := by rw [hg, one_mul]

end Qatlib.Papers.ExpShadowOpt20
