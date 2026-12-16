/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic

/-!
# Mixed-state readout in shadow subspace expansion

A finite real linear combination of expansion operators gives the matrix used
in Boyd, Koczor and Cai (arXiv:2406.11533v1, Sec. II A, pp. 2–3). The exact
ratio computes the expectation in the normalized expanded state. It applies
when the overlap denominator is nonzero.
-/

public section

open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BoydSSE24.MixedReadout

variable {d k : Type*} [Fintype d] [DecidableEq d] [Fintype k]

/-- The expansion operator Γ for the real weights used in Section II A. -/
noncomputable def expansion (G : k → Matrix d d ℂ) (w : k → ℝ) : Matrix d d ℂ :=
  ∑ i, (w i : ℂ) • G i

/-- The entries of the observable matrix, including H in Eq. (4). -/
noncomputable def obsEntry (ρ O : Matrix d d ℂ) (G : k → Matrix d d ℂ) (i j : k) : ℂ :=
  (G i * O * G j * ρ).trace

/-- The overlap entries obtained by substituting the identity in Eq. (5). -/
noncomputable def overlapEntry (ρ : Matrix d d ℂ) (G : k → Matrix d d ℂ) (i j : k) : ℂ :=
  obsEntry ρ 1 G i j

/-- The exact finite weighted sum of the expansion matrix entries. -/
noncomputable def weighted (w : k → ℝ) (M : k → k → ℂ) : ℂ :=
  ∑ i, ∑ j, (w i : ℂ) * M i j * (w j : ℂ)

/-- The paper's mixed-state expansion, normalized by the original trace denominator. -/
noncomputable def expandedState (ρ Γ : Matrix d d ℂ) : Matrix d d ℂ :=
  (Γ * Γ * ρ).trace⁻¹ • (Γ * ρ * Γ)

omit [DecidableEq d] in
/-- Cyclicity converts the unnormalized physical readout to the finite sum of Eq. (4). -/
theorem trace_weighted (ρ O : Matrix d d ℂ) (G : k → Matrix d d ℂ) (w : k → ℝ) :
    (O * (expansion G w * ρ * expansion G w)).trace = weighted w (obsEntry ρ O G) := by
  let Γ := expansion G w
  change (O * (Γ * ρ * Γ)).trace = _
  calc
    (O * (Γ * ρ * Γ)).trace = (Γ * O * Γ * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (O * (Γ * ρ)) Γ]
      simp only [Matrix.mul_assoc]
    _ = weighted w (obsEntry ρ O G) := by
      simp only [Γ, expansion, weighted, obsEntry, Matrix.sum_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ac_rfl

/-- The overlap quadratic form is exactly the normalizing trace of the paper. -/
theorem trace_overlap (ρ : Matrix d d ℂ) (G : k → Matrix d d ℂ) (w : k → ℝ) :
    (expansion G w * expansion G w * ρ).trace = weighted w (overlapEntry ρ G) := by
  unfold overlapEntry
  rw [← trace_weighted (O := 1) ρ G w]
  rw [Matrix.one_mul, Matrix.trace_mul_comm (expansion G w * ρ) (expansion G w)]
  simp only [Matrix.mul_assoc]

omit [DecidableEq d] in
/-- Nonzero overlap gives trace one for the normalized expanded state. -/
theorem expanded_trace (ρ Γ : Matrix d d ℂ) (h : (Γ * Γ * ρ).trace ≠ 0) :
    (expandedState ρ Γ).trace = 1 := by
  rw [expandedState, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (Γ * ρ) Γ, ← Matrix.mul_assoc]
  simp [h]

/-- The actual mixed-state expectation is the observable quotient used after Eq. (5). -/
theorem readout_ratio (ρ O : Matrix d d ℂ) (G : k → Matrix d d ℂ) (w : k → ℝ) :
    (O * expandedState ρ (expansion G w)).trace =
      weighted w (obsEntry ρ O G) / weighted w (overlapEntry ρ G) := by
  rw [expandedState, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_weighted, trace_overlap, div_eq_mul_inv]
  exact mul_comm _ _

/-- Using only the identity expansion preserves every trace-one input state. -/
theorem identity_readout (ρ : Matrix d d ℂ) (h : ρ.trace = 1) :
    expandedState ρ 1 = ρ := by
  simp [expandedState, h]

/-- Section II A's normalized mixed-state expectation at nonzero overlap. -/
def MixedTarget : Prop :=
  ∀ {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    (ρ O : Matrix d d ℂ) (G : k → Matrix d d ℂ) (w : k → ℝ),
    weighted w (overlapEntry ρ G) ≠ 0 →
    (expandedState ρ (expansion G w)).trace = 1 ∧
    (O * expandedState ρ (expansion G w)).trace =
      weighted w (obsEntry ρ O G) / weighted w (overlapEntry ρ G)

/-- The normalized expansion has trace one and its expectation has the source's quotient. -/
theorem mixed_readout : MixedTarget := by
  intro d k _ _ _ ρ O G w nonzero
  refine ⟨expanded_trace ρ (expansion G w) ?_, readout_ratio ρ O G w⟩
  rwa [trace_overlap]

end Qatlib.Papers.BoydSSE24.MixedReadout
