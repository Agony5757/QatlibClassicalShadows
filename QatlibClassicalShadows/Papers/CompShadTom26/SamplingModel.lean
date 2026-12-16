/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp

/-!
# Normalized time subsampling for compressed sensing shadow tomography

Section III D of arXiv:2602.12518v1 uses a row selector scaled by
`sqrt (N / m)`. Unitary synthesis recovers the signal before the row
selector, and the factor cancels the sample count in the squared noise
radius. The error bound here is deterministic conditional on the raw
entrywise guarantee.
-/

public section

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix

namespace Qatlib.Papers.CompShadTom26.SamplingModel

/-- The sampling matrix has a unit entry at the position of each measured time. -/
def rowSelector {m n : ℕ} (sample : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if j = sample i then 1 else 0

/-- The row selector returns exactly the sampled signal coordinates. -/
theorem selector_apply {m n : ℕ} (sample : Fin m → Fin n) (signal : Fin n → ℂ) :
    rowSelector sample *ᵥ signal = signal ∘ sample := by
  funext i
  simp [Matrix.mulVec, dotProduct, rowSelector]

/-- The source uses the real square-root rescaling even for complex Fourier coordinates. -/
noncomputable def samplingScale (n m : ℕ) : ℝ := Real.sqrt ((n : ℝ) / (m : ℝ))

/-- Eqs. (26) and (29): exact unitary synthesis gives the rescaled physical time samples. -/
theorem measurement_model {m n : ℕ} (sample : Fin m → Fin n)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : Fᴴ * F = 1)
    (signal : Fin n → ℂ) (noise : Fin m → ℂ) :
    let R := (samplingScale n m : ℂ) • rowSelector sample
    (R * Fᴴ) *ᵥ (F *ᵥ signal) + noise =
      (samplingScale n m : ℂ) • (signal ∘ sample) + noise := by
  dsimp only
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hF, Matrix.mul_one,
    Matrix.smul_mulVec, selector_apply]

/-- The squared noise radius in Eq. (30) is at most `N * ε²` for every nonempty sample. -/
theorem squared_noise_bound (n m : ℕ) (hm : 0 < m) (ε : ℝ) (raw : Fin m → ℝ)
    (accuracy : ∀ j, |raw j| ≤ ε) :
    (∑ j, (samplingScale n m * raw j) ^ 2) ≤ (n : ℝ) * ε ^ 2 := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hratio : 0 ≤ (n : ℝ) / (m : ℝ) := div_nonneg hn hmpos.le
  have hscale : samplingScale n m ^ 2 = (n : ℝ) / (m : ℝ) := Real.sq_sqrt hratio
  calc
    (∑ j, (samplingScale n m * raw j) ^ 2)
        ≤ ∑ _j : Fin m, ((n : ℝ) / (m : ℝ)) * ε ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_pow, hscale]
      apply mul_le_mul_of_nonneg_left _ hratio
      exact sq_le_sq' (abs_le.mp (accuracy j)).1 (abs_le.mp (accuracy j)).2
    _ = (n : ℝ) * ε ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hmpos.ne']

/-- Eq. (30) gives the exact square-root noise radius used by the recovery problem. -/
theorem noise_radius (n m : ℕ) (hm : 0 < m) (ε : ℝ) (raw : Fin m → ℝ)
    (accuracy : ∀ j, |raw j| ≤ ε) :
    Real.sqrt (∑ j, (samplingScale n m * raw j) ^ 2) ≤ Real.sqrt (n : ℝ) * ε := by
  have εnonneg : 0 ≤ ε := (abs_nonneg (raw ⟨0, hm⟩)).trans (accuracy ⟨0, hm⟩)
  calc
    _ ≤ Real.sqrt ((n : ℝ) * ε ^ 2) :=
      Real.sqrt_le_sqrt (squared_noise_bound n m hm ε raw accuracy)
    _ = Real.sqrt (n : ℝ) * ε := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq εnonneg]

/-- The exact deterministic time samples and the scaled entrywise noise radius. -/
def SubsampleLaw : Prop :=
  (∀ (m n : Nat) (sample : Fin m → Fin n) (F : Matrix (Fin n) (Fin n) ℂ)
    (_hF : Fᴴ * F = 1) (signal : Fin n → ℂ) (noise : Fin m → ℂ),
    let R := (samplingScale n m : ℂ) • rowSelector sample
    (R * Fᴴ) *ᵥ (F *ᵥ signal) + noise =
      (samplingScale n m : ℂ) • (signal ∘ sample) + noise) ∧
  (∀ (n m : Nat) (_hm : 0 < m) (ε : ℝ) (raw : Fin m → ℝ) (_accuracy : ∀ j, |raw j| ≤ ε),
    Real.sqrt (∑ j, (samplingScale n m * raw j) ^ 2) ≤ Real.sqrt (n : ℝ) * ε)

/-- Read the exact selected entries after inverse analysis, with the source's noise scaling. -/
theorem subsample_law : SubsampleLaw :=
  ⟨fun _ _ sample F hF signal noise => measurement_model sample F hF signal noise,
    noise_radius⟩

end Qatlib.Papers.CompShadTom26.SamplingModel
