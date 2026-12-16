/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
import Mathlib.Tactic.Module

/-!
# Conditional Pauli effects for partial shadow tomography

Summing each physical projector against its signed local record reads the
compatible Pauli factor. The product construction computes the conditional
trace for a tensor word.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.SenguptaPQST25.SignedEffect

/-- The local score for the specified Pauli factor on one fixed basis and sign. -/
def signScore (a : Fin 3) (b : Bool) : Option (Fin 3) → ℂ
  | none => 1
  | some p => if a = p then (if b then 1 else -1) else 0

/-- An identity factor matches every local setting. -/
def matchWeight (a : Fin 3) : Option (Fin 3) → ℂ
  | none => 1
  | some p => if a = p then 1 else 0

/-- Summing the signed one-wire measured effects gives the matched Pauli factor. -/
theorem signed_factor (a : Fin 3) (w : Option (Fin 3)) :
    (∑ b : Bool, signScore a b w • PauliProjector a b) =
      matchWeight a w • tensorPauliWordFactor w := by
  rcases w with _ | w
  · simpa only [signScore, matchWeight, tensorPauliWordFactor, one_smul] using pauliProjector_sum a
  · by_cases h : a = w
    · subst w
      simp only [signScore, matchWeight, tensorPauliWordFactor]
      rw [sum_bool]
      simp only [Bool.false_eq_true, ite_false, ite_true, neg_smul, one_smul]
      rw [PauliProjector, PauliProjector]
      simp only [ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul]
      module
    · simp [signScore, matchWeight, h]

/-- Summing the weighted joint projectors from the physical product setting gives the
specified Pauli word multiplied by the product of the local hit indicators. -/
theorem signed_product (n : ℕ) (a : Fin n → Fin 3) (w : Fin n → Option (Fin 3)) :
    (∑ b : Reg n, (∏ i, signScore (a i) (b i) (w i)) •
      tensorPauliProduct n (fun i => PauliProjector (a i) (b i))) =
      (∏ i, matchWeight (a i) (w i)) • tensorPauliWord n w := by
  simp_rw [← tensorPauliProduct_smul]
  rw [tensorPauliProduct_sum (n := n)
    (fun i b => signScore (a i) b (w i) • PauliProjector (a i) b)]
  simp_rw [signed_factor, tensorPauliProduct_smul]
  rfl

/-- The conditional mean from the unweighted projectors is the same hit multiplier
times the true trace of the Pauli word. Each projector is the corresponding
unweighted rank-one effect of the physical local basis program. -/
theorem conditional_trace (n : ℕ) (a : Fin n → Fin 3) (w : Fin n → Option (Fin 3))
    (ρ : Operator (2 ^ n)) :
    (∑ b : Reg n, (∏ i, signScore (a i) (b i) (w i)) *
      Matrix.trace (tensorPauliProduct n (fun i => PauliProjector (a i) (b i)) * ρ)) =
      (∏ i, matchWeight (a i) (w i)) * Matrix.trace (tensorPauliWord n w * ρ) := by
  calc
    _ = Matrix.trace ((∑ b : Reg n, (∏ i, signScore (a i) (b i) (w i)) •
          tensorPauliProduct n (fun i => PauliProjector (a i) (b i))) * ρ) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.smul_mul, Matrix.trace_smul]
      rfl
    _ = _ := by rw [signed_product, Matrix.smul_mul, Matrix.trace_smul]; rfl

end Qatlib.Papers.SenguptaPQST25.SignedEffect
