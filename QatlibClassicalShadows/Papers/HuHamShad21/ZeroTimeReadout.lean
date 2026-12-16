/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Zero-time records in Hamiltonian-driven shadow tomography

At zero evolution time the Hamiltonian evolution of Eq. (5) is the identity, so the
computational-basis Born record sees only the diagonal of the density operator. This
is the short-time limit displayed in Eq. (9) of [HuHamShad21]
([arXiv:2102.10132v2](https://arxiv.org/abs/2102.10132v2)), and the surrounding text
observes that the resulting measurement channel is not invertible at `t = 0`.

This module records the zero-time Born record and proves that no single decoder can
invert it on all one-qubit density operators: two pure states with the same
computational diagonal but opposite off-diagonal phase are indistinguishable by the
record.

## Main statements

* `ZeroTimeLaw`: for every one-qubit Hamiltonian there is no decoder from the
  zero-time record back to all density operators.
* `zero_time_no_inverse`: the paper module establishes the law.

## References

* [Hu, You, 2021][HuHamShad21]
-/

@[expose] public section

set_option autoImplicit false
open scoped Matrix ComplexOrder

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

namespace Qatlib.Papers.HuHamShad21.ZeroTimeReadout

/-- The conditional computational-basis Born record after Hamiltonian evolution. -/
noncomputable def record {d : ℕ} (H : Operator d) (t : ℝ) (ρ : Operator d) :
    Fin d → ℝ :=
  fun i => ((HamiltonianEvolution H t * ρ * (HamiltonianEvolution H t)ᴴ) i i).re

/-- At time zero the Hamiltonian evolution is the identity, so the record is the real
computational diagonal of the density operator. -/
theorem time_zero_diagonal {d : ℕ} (H ρ : Operator d) :
    record H 0 ρ = fun i => (ρ i i).re := by
  funext i
  simp only [record, hamiltonianEvolution_zero]
  simp

/-- A one-qubit pure density with equal computational probabilities and a chosen real
phase; the phase is visible only in the off-diagonal entry. -/
noncomputable def phaseDensity (sign : Bool) : Operator 2 :=
  let v : Fin 2 → ℂ := ![1, if sign then 1 else -1]
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec v (star v)

/-- Both phase choices are positive semidefinite and have unit trace. -/
theorem phase_density (sign : Bool) : IsDensityOperator (phaseDensity sign) := by
  constructor
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul
      (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  · cases sign <;>
      norm_num [phaseDensity, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.vecMulVec, Matrix.smul_apply]

/-- The two phase choices are distinguished by the off-diagonal entry. -/
theorem phase_ne : phaseDensity true ≠ phaseDensity false := by
  intro h
  have hentry := congrArg (fun A : Operator 2 => A 0 1) h
  norm_num [phaseDensity, Matrix.vecMulVec, Matrix.smul_apply] at hentry

/-- Eq. (5) at zero evolution time admits no single inverse on all one-qubit density
operators: the computational record discards the off-diagonal phase information. -/
def ZeroTimeLaw : Prop :=
  ∀ H : Operator 2, ¬ ∃ decode : (Fin 2 → ℝ) → Operator 2,
    ∀ ρ : Operator 2, IsDensityOperator ρ → decode (record H 0 ρ) = ρ

/-- At time zero these distinct density operators give identical Born records. -/
theorem phase_record_same (H : Operator 2) :
    record H 0 (phaseDensity true) = record H 0 (phaseDensity false) := by
  rw [time_zero_diagonal, time_zero_diagonal]
  funext i
  fin_cases i <;> norm_num [phaseDensity, Matrix.vecMulVec, Matrix.smul_apply]

/-- The zero-time Hamiltonian-driven shadow record is not tomographically invertible. -/
theorem zero_time_no_inverse : ZeroTimeLaw := by
  intro H
  rintro ⟨decode, h⟩
  exact phase_ne ((h _ (phase_density true)).symm.trans
    ((congrArg decode (phase_record_same H)).trans (h _ (phase_density false))))

end Qatlib.Papers.HuHamShad21.ZeroTimeReadout
