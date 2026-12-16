/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

/-!
# Outcome probabilities in a different unbiased basis

[MUBShadowWC23], Proposition 1, bounds the actual squared overlap for a
sparse state measured in a different member of the complete basis
family. The crossing coefficients have constant squared modulus
1 / d. Finite Cauchy–Schwarz depends only on the support size.
-/

namespace Qatlib.Papers.MUBShadowWC23.SparseOverlap

open scoped BigOperators

/-- The Born probability at a fixed output of the other basis is at most the support ratio. -/
theorem sparse_born_bound {d t : ℕ} (support : Finset (Fin d))
    (amplitude crossing : Fin d → ℂ)
    (normalized : ∑ j ∈ support, ‖amplitude j‖ ^ 2 = 1)
    (unbiased : ∀ j ∈ support, ‖crossing j‖ ^ 2 = 1 / (d : ℝ))
    (sparse : support.card ≤ t) :
    ‖∑ j ∈ support, amplitude j * crossing j‖ ^ 2 ≤ (t : ℝ) / (d : ℝ) := by
  have htriangle : ‖∑ j ∈ support, amplitude j * crossing j‖ ≤
      ∑ j ∈ support, ‖amplitude j‖ * ‖crossing j‖ := by
    simpa only [Complex.norm_mul] using norm_sum_le support (fun j => amplitude j * crossing j)
  have hcross : ∑ j ∈ support, ‖crossing j‖ ^ 2 = (support.card : ℝ) / (d : ℝ) := by
    calc
      _ = ∑ _j ∈ support, 1 / (d : ℝ) := Finset.sum_congr rfl unbiased
      _ = _ := by simp [div_eq_mul_inv]
  have hsize : (support.card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr sparse
  calc
    _ ≤ (∑ j ∈ support, ‖amplitude j‖ * ‖crossing j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    _ ≤ (∑ j ∈ support, ‖amplitude j‖ ^ 2) * ∑ j ∈ support, ‖crossing j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq support (fun j => ‖amplitude j‖) (fun j => ‖crossing j‖)
    _ ≤ _ := by
      rw [normalized, hcross, one_mul]
      exact div_le_div_of_nonneg_right hsize (Nat.cast_nonneg _)

end Qatlib.Papers.MUBShadowWC23.SparseOverlap
