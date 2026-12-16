/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.CompShadTom26.SamplingModel

/-!
# Exact statement of the scaled time-subsample law

Section III D of arXiv:2602.12518v1, Eqs. (26)–(30), samples a
length-`n` signal only at the measured times, rescales the row
selector by `Real.sqrt (n / m)`, and bounds the rescaled time-domain
noise radius. This module fixes the exact versioned proposition for
the ordinary consumer; the deterministic derivation of both parts
lives in `Qatlib.Papers.CompShadTom26.SamplingModel`.
-/

public section

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix

namespace Qatlib.Papers.CompShadTom26.SourceStatements

open Qatlib.Papers.CompShadTom26.SamplingModel

/-- The exact rescaled measurement equation for nonempty sampled times, and the deterministic rescaled noise radius under a raw entrywise error bound. -/
def SubsampleLaw : Prop :=
  (∀ (m n : ℕ) (sample : Fin m → Fin n) (F : Matrix (Fin n) (Fin n) ℂ)
    (_hF : Fᴴ * F = 1) (signal : Fin n → ℂ) (noise : Fin m → ℂ),
    let R := (samplingScale n m : ℂ) • rowSelector sample
    (R * Fᴴ) *ᵥ (F *ᵥ signal) + noise =
      (samplingScale n m : ℂ) • (signal ∘ sample) + noise) ∧
  (∀ (n m : ℕ) (_hm : 0 < m) (ε : ℝ) (raw : Fin m → ℝ)
    (_accuracy : ∀ j, |raw j| ≤ ε),
    Real.sqrt (∑ j, (samplingScale n m * raw j) ^ 2) ≤ Real.sqrt (n : ℝ) * ε)

/-- The deterministic paper derivation establishes the entire versioned proposition. -/
theorem subsample_law_exact : SubsampleLaw :=
  ⟨fun _ _ sample F hF signal noise => measurement_model sample F hF signal noise, noise_radius⟩

end Qatlib.Papers.CompShadTom26.SourceStatements
