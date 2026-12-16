/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic

/-!
# The printed same-setting purity weight

[Ren et al., Eq. (21)](https://arxiv.org/pdf/2308.08755v2#page=9).
The one-qubit maximally mixed state tests the positive Hamming exponent
using the six actual Pauli effects in Fig. 1.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.MetaSurfRM23.PurityWeight

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring

set_option autoImplicit false

/-- The maximally mixed qubit state. -/
def mixed : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The paper's six-port Born law on the maximally mixed input. -/
def joint (a : Fin 3) (b : Bool) : ℝ :=
  (mixed * ((1 / 3 : ℂ) • PauliProjector a b)).trace.re

/-- Every one of the physical Pauli effects has probability one sixth. -/
theorem joint_value (a : Fin 3) (b : Bool) : joint a b = 1 / 6 := by
  have tr : (PauliProjector a b).trace = 1 := by
    fin_cases a <;> cases b <;>
      norm_num [PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace,
        Fin.sum_univ_two, Matrix.ofNat_apply, Matrix.smul_apply, Complex.ext_iff]
  unfold joint mixed
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, tr]
  norm_num [Complex.div_re, Complex.mul_re]

/-- The same-setting two-record score with the printed Hamming factor. -/
def settingScore (weight : ℕ → ℝ) (p : Bool → ℝ) : ℝ :=
  2 * ∑ b : Bool, ∑ c : Bool, weight (if b = c then 0 else 1) * p b * p c

/-- The printed score is negative for every actual setting, even with conditional
normalization of each string probability. -/
theorem no_norm_fix (a : Fin 3) :
    settingScore (fun j => (-2 : ℝ) ^ j) (joint a) = -(1 / 9) ∧
    settingScore (fun j => (-2 : ℝ) ^ j) (fun b => 3 * joint a b) = -1 := by
  simp [settingScore, joint_value]
  norm_num

/-- The inverse Hamming exponent applied to the conditional score yields one half,
which is the genuine purity of the state. -/
theorem corrected :
    (mixed * mixed).trace.re = (1 / 2 : ℝ) ∧
      ∀ a : Fin 3,
        settingScore (fun j => ((-2 : ℝ)⁻¹) ^ j) (fun b => 3 * joint a b) =
          (mixed * mixed).trace.re := by
  have tr : (mixed * mixed).trace.re = (1 / 2 : ℝ) := by
    unfold mixed
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one]
    norm_num [Complex.div_re, Complex.mul_re, Fintype.card_fin]
  refine ⟨tr, fun a => ?_⟩
  rw [tr]
  simp [settingScore, joint_value]
  norm_num

end Qatlib.Papers.MetaSurfRM23.PurityWeight
