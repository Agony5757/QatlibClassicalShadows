/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BiasedEstShad24.MainResults.Shrinkage
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowVariance.SparsePauliCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Quadratic Bloch coordinate risk with one physical Pauli snapshot

The three coordinates use the same one-qubit Pauli Born outcome.
The squared coordinate loss adds the marginal second moments; no
independence between the coordinates of a snapshot is required.
-/

@[expose] public section

namespace Qatlib.Papers.BiasedEstShad24.MainResults

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

set_option autoImplicit false
set_option warningAsError true

/-- For a genuine one-qubit shot, half the sum of the coordinate losses
is the quadratic in the shrunken Bloch radius from Statement 2. -/
theorem bloch_coordinate_risk (ρ : Operator (2 ^ 1)) (hρ : IsDensityOperator ρ)
    (t : ℝ) :
    let w := fun (a : Fin 3) (_ : Fin 1) => some a
    let r := fun a : Fin 3 => (Matrix.trace (tensorPauliWord 1 (w a) * ρ)).re
    let radiusSq := ∑ a, r a ^ 2
    (∑ a, shadowMeanLoss (tensorPauliLaw 1 ρ hρ) (tensorPauliValue (w a)) 1 (1 - t)) / 2 =
      (radiusSq + 9 * t ^ 2) / 2 - t * radiusSq := by
  intro w r radiusSq
  have h (a : Fin 3) :
      shadowMeanLoss (tensorPauliLaw 1 ρ hρ) (tensorPauliValue (w a)) 1 (1 - t) =
        (1 - t) ^ 2 * r a ^ 2 + t ^ 2 * (3 - r a ^ 2) := by
    have hw : tensorPauliWeight (w a) = 1 := by simp [w, tensorPauliWeight]
    rw [pauli_shadow_mean_loss 1 ρ hρ (w a) Nat.one_pos (1 - t), hw]
    simp only [Nat.cast_one, pow_one, div_one]
    unfold r
    ring
  simp_rw [h]
  unfold radiusSq
  simp only [Fin.sum_univ_three]
  ring

/-- Completing the Bloch risk square gives the minimizer at one ninth of
the squared radius, including the zero-radius endpoint. -/
theorem bloch_quadratic_minimizer (radiusSq t : ℝ) :
    (radiusSq + 9 * t ^ 2) / 2 - t * radiusSq =
      radiusSq * (9 - radiusSq) / 18 + (9 / 2) * (t - radiusSq / 9) ^ 2 := by
  ring

/-- A traceless Hermitian qubit operator has squared Hilbert–Schmidt
norm equal to half the sum of its three squared Pauli coordinates. -/
theorem qubit_trace_sq_eq_pauli_coordinates (A : Operator 2) (hA : A.IsHermitian)
    (htrace : A.trace = 0) :
    (A * A).trace.re =
      (∑ a : Fin 3, (Matrix.trace (pauliMatrix a * A)).re ^ 2) / 2 := by
  have hc (i j : Fin 2) : star (A j i) = A i j :=
    congrArg (fun B : Operator 2 => B i j) hA.eq
  have h00im : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (hc 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h10 : A 1 0 = star (A 0 1) := (hc 1 0).symm
  have h11 : A 1 1 = -A 0 0 := by
    simp only [Matrix.trace, Fin.sum_univ_two] at htrace
    apply (eq_neg_iff_add_eq_zero).2
    rwa [add_comm]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mul_apply, pauliMatrix, pauliX, pauliY, pauliZ]
  simp [h10, h11, Complex.add_re, Complex.mul_re, h00im]
  ring

/-- In dimension two the physical tensor register and the sole local factor coincide. -/
theorem tensor_pauli_product_single (F : Fin 1 → Operator 2) :
    tensorPauliProduct 1 F = F 0 := by
  have idx (i : Fin 2) : boolEquivFin2 ((bitVecEquiv 1).symm i 0) = i := by
    fin_cases i <;> decide
  ext i j
  simp [tensorPauliProduct, BornBridge.relabelGate, pauliProductDensity, idx]

/-- A one-qubit inverse Pauli snapshot is Hermitian and has trace one. -/
theorem single_pauli_shadow_hermitian_trace (o : Fin 1 → Fin 3 × Bool) :
    (tensorPauliSnapshot 1 o).IsHermitian ∧ (tensorPauliSnapshot 1 o).trace = 1 := by
  rw [tensorPauliSnapshot, tensor_pauli_product_single]
  obtain ⟨axis, bit⟩ := o 0
  change (PauliShadow bit axis).IsHermitian ∧ (PauliShadow bit axis).trace = 1
  unfold PauliShadow
  rw [← ofNat_smul_eq_nsmul ℂ 3]
  constructor
  · ext i j
    fin_cases axis <;> cases bit <;> fin_cases i <;> fin_cases j <;>
      simp [PauliProjector, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]
  · fin_cases axis <;> cases bit <;>
      simp [PauliProjector, pauliX, pauliY, pauliZ, Matrix.trace_fin_two] <;>
      norm_num

/-- Shrink the traceless part of the one-qubit inverse snapshot by the real factor t. -/
noncomputable def shrunkenQubitSnapshot (t : ℝ) (o : Fin 1 → Fin 3 × Bool) : Operator 2 :=
  (t : ℂ) • tensorPauliSnapshot 1 o + (((1 - t) / 2 : ℝ) : ℂ) • (1 : Operator 2)

/-- A shrunken physical inverse snapshot remains Hermitian and trace one. -/
theorem shrunken_qubit_snapshot_hermitian_trace (t : ℝ) (o : Fin 1 → Fin 3 × Bool) :
    (shrunkenQubitSnapshot t o).IsHermitian ∧ (shrunkenQubitSnapshot t o).trace = 1 := by
  have h := single_pauli_shadow_hermitian_trace o
  have ht : IsSelfAdjoint (t : ℂ) := by simp [IsSelfAdjoint]
  have hs : IsSelfAdjoint (((1 - t) / 2 : ℝ) : ℂ) := by simp [IsSelfAdjoint]
  refine ⟨(h.1.smul ht).add (Matrix.isHermitian_one.smul hs), ?_⟩
  simp [shrunkenQubitSnapshot, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, h.2]

/-- The physical Pauli coordinate of the modified inverse is scaled by t. -/
theorem shrunken_qubit_snapshot_coordinate (t : ℝ)
    (o : Fin 1 → Fin 3 × Bool) (a : Fin 3) :
    (pauliMatrix a * shrunkenQubitSnapshot t o).trace.re =
      t * tensorPauliValue (fun _ : Fin 1 => some a) o := by
  have hw : tensorPauliWord 1 (fun _ : Fin 1 => some a) = pauliMatrix a := by
    rw [tensorPauliWord, tensor_pauli_product_single]
    rfl
  have hp := tensorPauliValue_trace 1 (fun _ : Fin 1 => some a) o
  rw [hw] at hp
  have htrace : (pauliMatrix a).trace = 0 := by
    fin_cases a <;> simp [pauliX, pauliY, pauliZ, Matrix.trace_fin_two]
  rw [shrunkenQubitSnapshot, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hp, htrace]
  simp [smul_eq_mul, Complex.mul_re]

/-- The affine snapshot is the inverse-projector formula of Statement 1. -/
theorem shrunken_qubit_snapshot_formula (t : ℝ) (o : Fin 1 → Fin 3 × Bool) :
    shrunkenQubitSnapshot t o =
      (3 * (t : ℂ)) • PauliProjector (o 0).1 (o 0).2 +
        ((1 - 3 * (t : ℂ)) / 2) • (1 : Operator 2) := by
  rw [shrunkenQubitSnapshot, tensorPauliSnapshot, tensor_pauli_product_single, PauliShadow,
    ← ofNat_smul_eq_nsmul ℂ 3]
  push_cast
  module

/-- For one physical Pauli shot, the true trace-square state loss of the
modified inverse has the quadratic Bloch-radius value of Statement 2. -/
theorem shrunken_qubit_hilbert_schmidt_risk (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) (t : ℝ) :
    let w := fun (a : Fin 3) (_ : Fin 1) => some a
    let r := fun a : Fin 3 => (Matrix.trace (tensorPauliWord 1 (w a) * ρ)).re
    let radiusSq := ∑ a, r a ^ 2
    (independentSampleLaw (fun _ : Fin 1 => tensorPauliLaw 1 ρ hρ)).expect
      (fun ω => let Δ := shrunkenQubitSnapshot t (ω 0) - ρ
                (Δ * Δ).trace.re) =
      (radiusSq + 9 * t ^ 2) / 2 - t * radiusSq := by
  intro w r radiusSq
  let q := independentSampleLaw (fun _ : Fin 1 => tensorPauliLaw 1 ρ hρ)
  let score := fun (a : Fin 3) (ω : Fin 1 → (Fin 1 → Fin 3 × Bool)) =>
    (t * FinDist.avg (tensorPauliValue (w a)) ω - r a) ^ 2
  have hw (a : Fin 3) : tensorPauliWord 1 (w a) = pauliMatrix a := by
    rw [tensorPauliWord, tensor_pauli_product_single]
    rfl
  have point (ω : Fin 1 → (Fin 1 → Fin 3 × Bool)) :
      let Δ := shrunkenQubitSnapshot t (ω 0) - ρ
      (Δ * Δ).trace.re = (∑ a, score a ω) / 2 := by
    let Δ := shrunkenQubitSnapshot t (ω 0) - ρ
    change (Δ * Δ).trace.re = _
    have hs := shrunken_qubit_snapshot_hermitian_trace t (ω 0)
    have hherm : Δ.IsHermitian := hs.1.sub hρ.1.isHermitian
    have htrace : Δ.trace = 0 := by simp [Δ, Matrix.trace_sub, hs.2, hρ.2]
    rw [qubit_trace_sq_eq_pauli_coordinates Δ hherm htrace]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    unfold Δ score r
    rw [hw a, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      shrunken_qubit_snapshot_coordinate]
    simp [FinDist.avg, w]
  calc
    _ = q.expect (fun ω => (∑ a, score a ω) / 2) := by
      exact congrArg q.expect (funext point)
    _ = (∑ a, q.expect (score a)) / 2 := by
      simp only [FinDist.expect, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      have hs (a : Fin 3) : q.expect (score a) =
          shadowMeanLoss (tensorPauliLaw 1 ρ hρ) (tensorPauliValue (w a)) 1 (1 - t) := by
        change q.expect (score a) = q.expect _
        congr 1
        funext ω
        have hr : (tensorPauliLaw 1 ρ hρ).expect (tensorPauliValue (w a)) = r a :=
          (tensor_pauli_word_exact_moments 1 ρ hρ (w a)).2.1
        rw [hr]
        unfold score
        ring
      simp_rw [hs]
      exact bloch_coordinate_risk ρ hρ t

/-- The quadratic minimizer is an allowed shrink factor for every physical qubit. -/
theorem bloch_minimizer_mem_unit_interval (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    let r := fun a : Fin 3 => (Matrix.trace (tensorPauliWord 1 (fun _ : Fin 1 => some a) * ρ)).re
    (∑ a, r a ^ 2) / 9 ∈ Set.Icc (0 : ℝ) 1 := by
  intro r
  refine ⟨div_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg (r a)) (by norm_num), ?_⟩
  apply (div_le_one (by norm_num : (0 : ℝ) < 9)).2
  have hcoord (a : Fin 3) : r a ^ 2 ≤ 1 := by
    have h : |r a| ≤ 1 := sparsePauliWord_expectation_abs_le_one 1 ρ hρ (fun _ => some a)
    have hi := mul_le_mul h h (abs_nonneg (r a)) zero_le_one
    simpa [← pow_two, sq_abs] using hi
  calc
    _ ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun a _ => hcoord a
    _ ≤ 9 := by norm_num

end Qatlib.Papers.BiasedEstShad24.MainResults
