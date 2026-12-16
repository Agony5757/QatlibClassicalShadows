/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.PauliShadowStatistics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The quartic Pauli-norm shot budget for one fragment

[ChenSaleemPerlin2024], Theorem 4.1 and equations (24)–(25), give a per-fragment
median-of-means budget in the [fixed May 2024 revision](https://arxiv.org/pdf/2212.00761v3).
For the single-fragment case discussed in §4.2 there are no link degrees of freedom
or higher-order errors from multiplying fragment estimates. The inverse Pauli shadow,
Born law, and block median are the ones from the shared interfaces.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.CutShadows24.MainResults

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-- The real coefficient of the Pauli Z observable in the one-fragment example. -/
noncomputable def zCoefficient : ℝ := Real.sqrt (1 / 544)

/-- The requested additive tolerance in the one-fragment example. -/
noncomputable def shotTolerance : ℝ := zCoefficient / 2

/-- The requested failure tolerance that makes the printed group count five. -/
noncomputable def shotFailureTolerance : ℝ := 2 * Real.exp (-(5 / 2))

/-- The physical input to the one-fragment shadow experiment, the zero-basis pure state. -/
noncomputable def zeroBasisDensity : Operator 2 := outerProduct (Ket (0 : Fin 2))

/-- The physical input to the shadow experiment is positive semidefinite and trace one. -/
theorem zero_basis_density : IsDensityOperator zeroBasisDensity :=
  isDensityOperator_outerProduct (normalized_ket 0)

/-- The only nonzero Pauli coefficient is on the Z axis. -/
noncomputable def scaledZCoefficients (x : ℝ) (axis : Fin 3) : ℝ :=
  if axis = 2 then x else 0

/-- The nonzero one-qubit observable used in the example. -/
noncomputable def scaledZObservable : Operator 2 :=
  pauliObservable 0 (scaledZCoefficients zCoefficient)

/-- The source Pauli-string norm, including its dimension normalization. -/
noncomputable def normalizedPauliNorm (n : ℕ) (O : Operator (2 ^ n)) : ℝ :=
  Real.sqrt ((Matrix.trace (Oᴴ * O)).re / 2 ^ n)

/-- Equation (25), group count, using the natural logarithm. -/
noncomputable def printedGroupCount (fragments quantumDegree : ℕ) (δ : ℝ) : ℝ :=
  2 * Real.log (2 * fragments * 4 ^ quantumDegree / δ)

/-- Equation (25), size of each group. -/
noncomputable def printedBlockSize (fragments degree edges : ℕ) (ε norm : ℝ) : ℝ :=
  34 * fragments / ε ^ 2 * 4 ^ (degree + 2 * edges) * norm ^ 4

/-- The actual inverse-shadow median used with five independent groups of one shot each. -/
noncomputable def oneShotMedian (ω : Fin 5 → Fin 1 → Fin 3 × Bool) : ℝ :=
  (pauliRecordDist zeroBasisDensity zero_basis_density).medianOfMeans
    (pauliSnapshotValue 0 (scaledZCoefficients zCoefficient)) ω

/-- The success probability under the product of the physical Pauli-record laws. -/
noncomputable def oneShotSuccessMass : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Fin 5 → Fin 1 → Fin 3 × Bool =>
    |oneShotMedian ω - (Matrix.trace (scaledZObservable * zeroBasisDensity)).re| ≤ shotTolerance),
    ∏ j, (pauliRecordDist zeroBasisDensity zero_basis_density).probOf (ω j)

private theorem z_coefficient_pos : 0 < zCoefficient :=
  Real.sqrt_pos.2 (by norm_num)

private theorem z_coefficient_sq : zCoefficient ^ 2 = 1 / 544 :=
  Real.sq_sqrt (by norm_num)

private theorem scaled_z_eq (x : ℝ) :
    pauliObservable 0 (scaledZCoefficients x) = (x : ℂ) • pauliMatrix 2 := by
  simp only [pauliObservable, Complex.ofReal_zero, zero_smul, zero_add, scaledZCoefficients,
    apply_ite Complex.ofReal, ite_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The observable is Hermitian and its normalized Pauli-string norm is its Z coefficient. -/
theorem scaled_z_normalization :
    scaledZObservableᴴ = scaledZObservable ∧
      normalizedPauliNorm 1 scaledZObservable = zCoefficient := by
  have h : scaledZObservableᴴ = scaledZObservable := by
    rw [scaledZObservable, scaled_z_eq, Matrix.conjTranspose_smul, pauliMatrix_conjTranspose]
    simp
  refine ⟨h, ?_⟩
  have htrace : (Matrix.trace (scaledZObservable * scaledZObservable)).re =
      zCoefficient * (zCoefficient * 2) := by
    rw [scaledZObservable, scaled_z_eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, trace_pauliMatrix_mul, ite_eq_left rfl]
    norm_num [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [normalizedPauliNorm, h, htrace, pow_one]
  rw [show zCoefficient * (zCoefficient * 2) / 2 = zCoefficient ^ 2 by ring]
  exact Real.sqrt_sq (le_of_lt z_coefficient_pos)

/-- The inverse-shadow trace is the shared Pauli snapshot value for each physical record. -/
theorem scaled_z_shadow_trace (o : Fin 3 × Bool) :
    (Matrix.trace (scaledZObservable * PauliShadow o.2 o.1)).re =
      pauliSnapshotValue 0 (scaledZCoefficients zCoefficient) o := by
  rcases o with ⟨axis, bit⟩
  rw [scaledZObservable, trace_observable_shadow, Complex.ofReal_re]

/-- The true expectation of the example is its positive Pauli Z coefficient. -/
theorem scaled_z_expectation :
    (Matrix.trace (scaledZObservable * zeroBasisDensity)).re = zCoefficient := by
  rw [scaledZObservable, scaled_z_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    pauliMatrix_two, trace_pauliZ_mul]
  simp [zeroBasisDensity, outerProduct, Qatlib.Foundations.PureStateMath.Ket]

/-- For one fragment, no cut edges and one circuit output, both error parameters are allowed by
Theorem 4.1, and equation (25) gives exactly one shot per group and five groups. -/
theorem printed_budget_one_shot_five_groups :
    0 < shotTolerance ∧ shotTolerance < 1 ∧
    0 < shotFailureTolerance ∧ shotFailureTolerance < 1 ∧
    printedBlockSize 1 1 0 shotTolerance (normalizedPauliNorm 1 scaledZObservable) = 1 ∧
    printedGroupCount 1 0 shotFailureTolerance = 5 := by
  refine ⟨div_pos z_coefficient_pos (by norm_num), ?_,
    by unfold shotFailureTolerance; positivity,
    ?_, ?_, ?_⟩
  · unfold shotTolerance
    nlinarith [z_coefficient_pos, z_coefficient_sq]
  · have hexp : 2 < Real.exp (5 / 2) := by
      linarith [Real.add_one_lt_exp (x := 5 / 2) (by norm_num)]
    unfold shotFailureTolerance
    rw [Real.exp_neg]
    have h : 0 < Real.exp (5 / 2) := Real.exp_pos _
    calc
      2 * (Real.exp (5 / 2))⁻¹ = 2 / Real.exp (5 / 2) := (div_eq_mul_inv (2 : ℝ) _).symm
      _ < 1 := (div_lt_one h).2 hexp
  · rw [scaled_z_normalization.2]
    have hhalf : (zCoefficient / 2) ^ 2 = zCoefficient ^ 2 / 4 := by ring
    have hfour : zCoefficient ^ 4 = (zCoefficient ^ 2) ^ 2 := by ring
    norm_num [printedBlockSize, shotTolerance, hhalf, hfour, z_coefficient_sq]
  · unfold printedGroupCount shotFailureTolerance
    norm_num only [Nat.cast_one, mul_one, pow_zero]
    rw [show (2 : ℝ) / (2 * Real.exp (-(5 / 2))) = Real.exp (5 / 2) by
      rw [Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos (5 / 2))]]
    rw [Real.log_exp]
    norm_num

/-- Ceiling rounding of the printed real counts preserves the one-shot, five-group schedule. -/
theorem printed_budget_ceil :
    Nat.ceil (printedBlockSize 1 1 0 shotTolerance (normalizedPauliNorm 1 scaledZObservable)) = 1 ∧
    Nat.ceil (printedGroupCount 1 0 shotFailureTolerance) = 5 := by
  rw [printed_budget_one_shot_five_groups.2.2.2.2.1,
    printed_budget_one_shot_five_groups.2.2.2.2.2]
  norm_num

private theorem snapshot_misses_tolerance (o : Fin 3 × Bool) :
    shotTolerance < |pauliSnapshotValue 0 (scaledZCoefficients zCoefficient) o - zCoefficient| := by
  have hz := z_coefficient_pos
  unfold shotTolerance
  rcases o with ⟨axis, sign⟩
  by_cases ha : axis = 2
  · cases sign
    · have h : pauliSnapshotValue 0 (scaledZCoefficients zCoefficient) (axis, false) =
          -3 * zCoefficient := by norm_num [pauliSnapshotValue, scaledZCoefficients, ha]
      rw [h, abs_of_neg (by linarith)]
      linarith
    · have h : pauliSnapshotValue 0 (scaledZCoefficients zCoefficient) (axis, true) =
          3 * zCoefficient := by norm_num [pauliSnapshotValue, scaledZCoefficients, ha]
      rw [h, abs_of_nonneg (by linarith)]
      linarith
  · have h : pauliSnapshotValue 0 (scaledZCoefficients zCoefficient) (axis, sign) = 0 := by
      simp [pauliSnapshotValue, scaledZCoefficients, ha]
    rw [h, abs_of_neg (by linarith)]
    linarith

/-- Every possible sequence of physical records fails the requested tolerance. The odd median
selects a member of the sample, and each group consists of a single inverse-shadow shot. -/
theorem one_shot_median_misses_tolerance (ω : Fin 5 → Fin 1 → Fin 3 × Bool) :
    shotTolerance <
      |oneShotMedian ω - (Matrix.trace (scaledZObservable * zeroBasisDensity)).re| := by
  rw [scaled_z_expectation]
  let xs := List.ofFn (fun j => avg (pauliSnapshotValue 0 (scaledZCoefficients zCoefficient)) (ω j))
  let sorted := xs.mergeSort (· ≤ ·)
  have hp : sorted.Perm xs := List.mergeSort_perm _ _
  have hlen : sorted.length = 5 := hp.length_eq.trans (by simp [xs])
  have hi : 2 < sorted.length := by omega
  change shotTolerance < |sorted.getD 2 0 - zCoefficient|
  rw [List.getD_eq_getElem _ _ hi]
  have hx : sorted[2] ∈ xs := hp.mem_iff.mp (List.getElem_mem hi)
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx
  rw [← hj]
  simpa [avg, Fin.sum_univ_one] using snapshot_misses_tolerance (ω j 0)

/-- For the physical input and the exact integral budget from equation (25), the source
median-of-means succeeds with probability zero, strictly below its promised confidence. -/
theorem quartic_budget_counterexample :
    oneShotSuccessMass = 0 ∧ oneShotSuccessMass < 1 - shotFailureTolerance := by
  have hempty : (Finset.univ.filter (fun ω : Fin 5 → Fin 1 → Fin 3 × Bool =>
      |oneShotMedian ω - (Matrix.trace (scaledZObservable * zeroBasisDensity)).re| ≤
        shotTolerance)) = ∅ := by
    classical
    refine Finset.eq_empty_iff_forall_notMem.mpr fun ω hω => ?_
    exact (not_le_of_gt (one_shot_median_misses_tolerance ω)) (Finset.mem_filter.mp hω).2
  have hzero : oneShotSuccessMass = 0 := by
    rw [oneShotSuccessMass, hempty, Finset.sum_empty]
  exact ⟨hzero, by rw [hzero]; exact sub_pos.mpr printed_budget_one_shot_five_groups.2.2.2.1⟩

end Qatlib.Papers.CutShadows24.MainResults
