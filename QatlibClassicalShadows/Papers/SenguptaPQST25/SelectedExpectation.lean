/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.SenguptaPQST25.SelectedSettings
public import QatlibClassicalShadows.Papers.SenguptaPQST25.SignedEffect
import Mathlib.Tactic.NormNum

/-!
# The Pauli expectation from the selected two-qubit Born records

For traceless Pauli words in the selected active orders, each setting family
has one hit. The rescaled actual Born readout therefore recovers the
corresponding Pauli trace.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SenguptaPQST25.SelectedSettings
open Qatlib.Papers.SenguptaPQST25.SignedEffect

namespace Qatlib.Papers.SenguptaPQST25.SelectedExpectation

/-- The ordered factors of a two-wire Pauli word. -/
def pairWord (w : Option (Fin 3) × Option (Fin 3)) : Fin 2 → Option (Fin 3) :=
  ![w.1, w.2]

private theorem local_match (w : Option (Fin 3)) (a : Fin 3) :
    matchWeight a w = if w.isNone || w == some a then 1 else 0 := by
  cases w with
  | none => rfl
  | some p =>
      by_cases h : a = p
      · subst p
        simp [matchWeight]
      · simp [matchWeight, h, Ne.symm h]

/-- The product of the physical local hit weights equals the finite setting test. -/
theorem pair_match (w : Option (Fin 3) × Option (Fin 3)) (a : Fin 3 × Fin 3) :
    (∏ i : Fin 2, matchWeight (settingAxes a i) (pairWord w i)) =
      if compatible w a then 1 else 0 := by
  rw [Fin.prod_univ_two]
  change matchWeight a.1 w.1 * matchWeight a.2 w.2 = _
  rw [local_match, local_match]
  unfold compatible
  cases (w.1.isNone || w.1 == some a.1) <;>
    cases (w.2.isNone || w.2 == some a.2) <;> simp

/-- The average uses the uniform five-setting probability and rescales the signed
readout by the five-setting inverse gain. Born masses use the unweighted product effects. -/
noncomputable def recordedMean (settings : Fin 5 → Fin 3 × Fin 3)
    (w : Option (Fin 3) × Option (Fin 3)) (ρ : Operator 4) : ℂ :=
  5 * ∑ s : Fin 5, (1 / 5 : ℂ) * ∑ b : Reg 2,
    (∏ i : Fin 2, signScore (settingAxes (settings s) i) (b i) (pairWord w i)) *
    Matrix.trace (tensorPauliProduct 2
      (fun i => PauliProjector (settingAxes (settings s) i) (b i)) * ρ)

/-- Each hit contributes its true Pauli expectation to the rescaled mean. -/
theorem recorded_mean_eq (settings : Fin 5 → Fin 3 × Fin 3)
    (w : Option (Fin 3) × Option (Fin 3)) (ρ : Operator 4) :
    recordedMean settings w ρ =
      (compatibleCount settings w : ℂ) * Matrix.trace (tensorPauliWord 2 (pairWord w) * ρ) := by
  unfold recordedMean
  simp_rw [conditional_trace, pair_match]
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  norm_num
  rw [← Finset.sum_filter]
  simp [compatibleCount, nsmul_eq_mul]

/-- For both of the two-qubit families, each of the designated traceless Pauli expectations is
recovered exactly by the rescaled physical readout. -/
def PartialTraceLaw : Prop :=
  ∀ (w : Option (Fin 3) × Option (Fin 3)) (ρ : Operator 4),
    (w ≠ (none, none) → (activeOrder w = 0 ∨ activeOrder w = 2) →
       recordedMean diagonalPairSettings w ρ = Matrix.trace (tensorPauliWord 2 (pairWord w) * ρ)) ∧
    (activeOrder w = 1 →
       recordedMean singleActiveSettings w ρ = Matrix.trace (tensorPauliWord 2 (pairWord w) * ρ))

/-- The finite source law follows by applying the corresponding unique-hit result. -/
theorem physical_partial_trace : PartialTraceLaw := by
  intro w ρ
  constructor
  · intro hnon hord
    rw [recorded_mean_eq, diagonal_pair_unique w hnon hord, Nat.cast_one, one_mul]
  · intro hord
    rw [recorded_mean_eq, single_active_unique w hord, Nat.cast_one, one_mul]

end Qatlib.Papers.SenguptaPQST25.SelectedExpectation
