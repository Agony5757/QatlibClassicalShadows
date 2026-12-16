/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.PauliShadowStatistics
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowVariance.ShadowPurityConsumers
import Mathlib.Tactic

/-!
# The one-batch confidence boundary

[HelsenWalter2023], p. 2, immediately before Lemma 1, specifies
`K = ⌈8 log(1/δ)⌉` for every confidence parameter in (0,1).
For N = R = K = 1 a maximally mixed qubit and the observable X+Y+Z
violate the displayed radius when δ = exp(-1/64).
-/

@[expose] public section
namespace Qatlib.Papers.ThriftyShadow22.MainResults
open Qatlib Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowVariance
open scoped Classical BigOperators

/-- The physical one-shot Pauli record has mean zero, variance nine, and
absolute error three for every outcome. The source's confidence radius
therefore has failure mass one at an admissible one-batch parameter. -/
theorem one_batch_confidence_counterexample :
    let δ := Real.exp (-1/64)
    let ρ : Operator 2 := (1/2:ℂ) • 1
    let p := pauliRecordDist ρ tensorPurityMixedDensity
    let f := pauliSnapshotValue 0 (fun _ => 1)
    let θ := (Matrix.trace (pauliObservable 0 (fun _ => 1) * ρ)).re
    let V := p.variance f
    0 < δ ∧ δ < 1 ∧ ⌈8 * Real.log (1/δ)⌉₊ = 1 ∧ θ = 0 ∧ V = 9 ∧
      (independentSampleLaw (fun _ : Fin 1 => p)).probEvent (fun ω : Fin 1 → Fin 1 → (Fin 3 × Bool) =>
        Real.sqrt (32*V*Real.log (1/δ)/(1:ℝ)) < |p.medianOfMeans f ω - θ|) = 1 := by
  intro δ ρ p f θ V
  have hl : Real.log (1/δ) = 1/64 := by norm_num [δ, Real.log_inv]
  have ht : θ = 0 := by
    simp [θ, ρ, Matrix.trace_smul, pauliObservable_trace]
  have hm : p.expect f = θ := (pauli_shadow_mean_second_moment ρ tensorPurityMixedDensity 0 (fun _ => 1)).2.1
  have ha (o : Fin 3 × Bool) : |f o| = 3 := by
    dsimp [f, pauliSnapshotValue]
    cases o.2 <;> norm_num
  have hs (o : Fin 3 × Bool) : (f o)^2 = 9 := by nlinarith [sq_abs (f o), ha o]
  have hv : V = 9 := by
    simp only [V, FinDist.variance_eq_expect_sq_sub, hs, p.expect_const, hm, ht]
    norm_num
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), ?_, ht, hv, ?_⟩
  · rw [hl, Nat.ceil_eq_iff (by decide : (1:ℕ) ≠ 0)]
    norm_num
  · let q := independentSampleLaw (fun _ : Fin 1 => p)
    have bound : Real.sqrt (32*V*Real.log (1/δ)/(1:ℝ)) < 3 := by
      rw [hv, hl, Real.sqrt_lt' (by norm_num : (0:ℝ)<3)]
      norm_num
    have allbad (ω : Fin 1 → Fin 1 → (Fin 3 × Bool)) :
        Real.sqrt (32*V*Real.log (1/δ)/(1:ℝ)) < |p.medianOfMeans f ω-θ| := by
      have one : p.medianOfMeans f ω = f (ω 0 0) := by
        simp [FinDist.medianOfMeans, FinDist.avg, List.ofFn_succ]
      rw [one, ht, sub_zero, ha]
      exact bound
    change q.probEvent _ = 1
    unfold FinDist.probEvent
    rw [Finset.filter_true_of_mem (fun ω _ => allbad ω)]
    exact q.sum_probOf 1

end Qatlib.Papers.ThriftyShadow22.MainResults
