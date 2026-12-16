/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Finite coverage weighting for Hamiltonian estimation

Section III B of [Dutt et al.](https://arxiv.org/abs/2312.07497v1)
defines the setting-dependent weights. With a positive hit probability and
a common conditional sign mean on the hit settings, an inverse-coverage
weighted shot has that mean. This addresses the finite expectation in
equations (11) and (12). The prepared quantum state, basis selection, and
precision and runtime bounds are separate inputs to this calculation.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.DuttCSHORE23

open scoped BigOperators

variable {Basis : Type*} [Fintype Basis]

/-- The total measurement-setting probability of hitting an observable. -/
def hitMass (law : Basis → ℚ) (hit : Basis → Bool) : ℚ :=
  ∑ b, if hit b then law b else 0

/-- The two conditional signs are (+1) and (-1). -/
def signMean (probabilityPlus : ℚ) : ℚ := probabilityPlus - (1 - probabilityPlus)

/-- A non-hit contributes zero. A hit is divided by the probability of hitting. -/
def weightedShot (law : Basis → ℚ) (hit : Basis → Bool) (b : Basis) (sign : ℚ) : ℚ :=
  if hit b then sign / hitMass law hit else 0

/-- The weighted mean preserves a common conditional sign mean on the hit settings. -/
theorem weighted_shot_mean (law : Basis → ℚ) (hit : Basis → Bool) (mean : Basis → ℚ)
    (target : ℚ) (positive : 0 < hitMass law hit)
    (same : ∀ b, hit b = true → mean b = target) :
    (∑ b, law b * weightedShot law hit b (mean b)) = target := by
  calc
    _ = hitMass law hit * (target / hitMass law hit) := by
      unfold hitMass at ⊢
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      cases hb : hit b
      · simp [weightedShot, hb]
      · simp [weightedShot, hb, same b hb, hitMass]
    _ = target := by field_simp [positive.ne']

/-- Applying the weighted expectation to the unit response normalizes it in expectation. -/
theorem expected_hit_weight (law : Basis → ℚ) (hit : Basis → Bool)
    (positive : 0 < hitMass law hit) :
    (∑ b, law b * weightedShot law hit b 1) = 1 :=
  weighted_shot_mean law hit (fun _ => 1) 1 positive (by intros; rfl)

/-- A pair of certain hits shows that the raw weights do not sum to one on each sample. -/
theorem two_certain_hits :
    weightedShot (fun _ : Unit => 1) (fun _ => true) () 1 +
      weightedShot (fun _ : Unit => 1) (fun _ => true) () 1 = 2 := by
  norm_num [weightedShot, hitMass]

/-- Averaging the weighted sign expectations gives the target for any nonempty number of shots. -/
theorem weighted_average_mean {n : ℕ} (positiveCount : n ≠ 0)
    (law : Fin n → Basis → ℚ) (hit : Basis → Bool)
    (mean : Fin n → Basis → ℚ) (target : ℚ)
    (positive : ∀ s, 0 < hitMass (law s) hit)
    (same : ∀ s b, hit b = true → mean s b = target) :
    (∑ s, ∑ b, law s b * weightedShot (law s) hit b (mean s b)) / (n : ℚ) = target := by
  simp_rw [weighted_shot_mean (law _) hit (mean _) target (positive _) (same _)]
  simp [show (n : ℚ) ≠ 0 by exact_mod_cast positiveCount]

end Qatlib.Papers.DuttCSHORE23
