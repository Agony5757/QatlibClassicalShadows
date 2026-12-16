/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Linear inversion from counted projections

[Struchalin et al., §II, Eqs. (2)–(3)](https://arxiv.org/pdf/2008.05234v1#page=2).
The total number of detections is the sum of the counts for the chosen
projections. The deterministic linear inversion is defined for a positive
total, independently of the stochastic model for those counts.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.ExpShadowOpt20.CountInversion

open Matrix
open scoped BigOperators

set_option autoImplicit false

/-- Convert the count for one projection to its frequency among all detections. -/
def frequency {P : ℕ} (count : Fin P → ℕ) (i : Fin P) : ℂ :=
  (count i : ℂ) / ((∑ j, count j : ℕ) : ℂ)

/-- For a nonempty detection record the projection frequencies have total weight one. -/
theorem sum_frequency {P : ℕ} (count : Fin P → ℕ) (positive : 0 < ∑ j, count j) :
    ∑ i, frequency count i = 1 := by
  have nz : (((∑ j, count j : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt positive
  unfold frequency
  rw [← Finset.sum_div, ← Nat.cast_sum, div_self nz]

/-- The rank-one effect associated with the vector passed by a projection setting. -/
def projector {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec ψ (fun i => star (ψ i))

/-- A normalized projection vector has an effect of unit trace. -/
theorem projector_trace {d : ℕ} (ψ : Fin d → ℂ)
    (normalized : ∑ i, ψ i * star (ψ i) = 1) : (projector ψ).trace = 1 := by
  simpa [projector, Matrix.trace, Matrix.vecMulVec_apply] using normalized

/-- Equation (2) with the observed frequencies and the chosen projection vectors. -/
def estimate {d P : ℕ} (count : Fin P → ℕ) (ψ : Fin P → Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) + 1) • (∑ i, frequency count i • projector (ψ i)) - 1

/-- The counted estimate has trace one when the projection vectors are normalized. -/
theorem estimate_trace {d P : ℕ} (count : Fin P → ℕ) (ψ : Fin P → Fin d → ℂ)
    (positive : 0 < ∑ j, count j)
    (normalized : ∀ i, ∑ j, ψ i j * star (ψ i j) = 1) :
    (estimate count ψ).trace = 1 := by
  unfold estimate
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_one]
  simp only [Matrix.trace_smul, projector_trace _ (normalized _), smul_eq_mul,
    mul_one, sum_frequency count positive, Fintype.card_fin]
  ring

/-- In equation (3) the trace prediction is the weighted sum of projected scores
with the identity contribution subtracted. -/
theorem prediction_eq {d P : ℕ} (count : Fin P → ℕ) (ψ : Fin P → Fin d → ℂ)
    (O : Matrix (Fin d) (Fin d) ℂ) :
    (O * estimate count ψ).trace =
      ((d : ℂ) + 1) * (∑ i, frequency count i * (O * projector (ψ i)).trace) -
        O.trace := by
  simp only [estimate, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]

/-- The finite detection-frequency predictions of Eqs. (2)–(3), including the
trace constraint for normalized projection vectors. -/
def CountedPredictions : Prop :=
  ∀ {d P : ℕ} (count : Fin P → ℕ) (ψ : Fin P → Fin d → ℂ),
    (0 < ∑ j, count j) →
    (∀ i, ∑ j, ψ i j * star (ψ i j) = 1) →
    (estimate count ψ).trace = 1 ∧
      ∀ O : Matrix (Fin d) (Fin d) ℂ,
        (O * estimate count ψ).trace =
          ((d : ℂ) + 1) * (∑ i, frequency count i * (O * projector (ψ i)).trace) -
            O.trace

/-- The same counted estimate is trace one and has the printed linear score for
every tested observable. -/
theorem counted_predictions : CountedPredictions := by
  intro d P count ψ positive normalized
  exact ⟨estimate_trace count ψ positive normalized, prediction_eq count ψ⟩

end Qatlib.Papers.ExpShadowOpt20.CountInversion
