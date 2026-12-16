/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
import Mathlib.Tactic.Module

/-!
# Per-qubit classical-shadow reconstruction for Rydberg phase classification

arXiv:2510.23489v1, Sections II.B and III.A, classifies Z2/Z3 Rydberg order from 500
randomized Pauli-basis measurements per 51-atom chain state.  Each shot observes one
of the six Pauli eigenstates of Eqs. (4)-(6); the per-shot shadow operator of Eq. (7)
is `Qatlib.Concepts.ChannelTheory.Stinespring.PauliShadow`, the per-qubit averaged
shadow of Eq. (8) is `meanShadow`, and the density reconstruction `rho_hat = (S + I)/3`
of Eq. (9) is `shadowDensity`.

This module derives the exact finite-dimensional content of that pipeline: the
reconstruction equals the empirical mean of the observed eigenstate projectors and is
always a density operator; the Eq. (10)-(11) Pauli readout of the reconstruction is
exactly one third of the averaged-shadow readout; the expectation of the Eq. (3)
per-shot reconstruction under the uniform-axis Born-outcome measurement model is
`(rho + I)/3`, so the source's sentence `E[rho_hat] = rho` after Eq. (3) holds only at
the maximally mixed state (the `|g>` eigenstate of Eq. (4) is an explicit
counterexample), while the raw averaged shadow of Eq. (8) is the unbiased estimator
for every positive shot count.

## Main statements

* `shadowDensity_eq_meanProjector`: Eq. (9) reconstructs the mean observed projector.
* `shadowDensity_isDensityOperator`: every reconstruction lands in the state space.
* `shadowDensity_pauliExpectation`: the Eq. (10)-(11) readout scales by one third.
* `expectedShadowDensity_eq`: the exact biased expectation `(rho + I)/3`.
* `expectedShadowDensity_unbiased_iff` and `expectedShadowDensity_ne_pureZ`: the
  source's unbiasedness sentence fails off the maximally mixed state.
* `meanShadow_unbiased`: the raw averaged shadow is unbiased for every shot count.

## References

* [Ahuja et al., 2025, arXiv:2510.23489](https://arxiv.org/abs/2510.23489)
* [Huang et al., 2020][HuangKuengPreskill2020]
-/

public section

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath
open scoped ComplexOrder

namespace Qatlib.Papers.RydPhaseCls25.ShadowModel

/-! ### Pauli outcome projectors are pure density operators -/

/-- Every Pauli matrix of the X, Y, Z measurement axes has trace zero. -/
theorem pauliMatrix_trace_zero (a : Fin 3) : Matrix.trace (pauliMatrix a) = 0 := by
  fin_cases a <;>
    simp [pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace_fin_two]

/-- Every Pauli matrix squares to the identity. -/
theorem pauliMatrix_mul_self (a : Fin 3) : pauliMatrix a * pauliMatrix a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The outcome projector of a Pauli axis equals its conjugate transpose. -/
theorem pauliProjector_conjTranspose (a : Fin 3) (b : Bool) :
    (PauliProjector a b)ᴴ = PauliProjector a b := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num [Complex.ofReal_div]
  unfold PauliProjector
  rw [hhalf]
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.add_apply, Complex.conj_I] <;>
    field_simp

/-- The outcome projector of a Pauli axis is idempotent, so it projects onto a pure state. -/
theorem pauliProjector_mul_self (a : Fin 3) (b : Bool) :
    PauliProjector a b * PauliProjector a b = PauliProjector a b := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_two] <;>
    ring_nf <;> field_simp <;> norm_num [Complex.I_sq]

/-- The outcome projector of a Pauli axis is positive semidefinite: it is Hermitian and
idempotent, hence its own Gram factor. -/
theorem pauliProjector_posSemidef (a : Fin 3) (b : Bool) : (PauliProjector a b).PosSemidef := by
  have key : PauliProjector a b = (PauliProjector a b)ᴴ * PauliProjector a b := by
    calc PauliProjector a b = PauliProjector a b * PauliProjector a b :=
          (pauliProjector_mul_self a b).symm
      _ = (PauliProjector a b)ᴴ * PauliProjector a b :=
          (congrArg (· * PauliProjector a b) (pauliProjector_conjTranspose a b)).symm
  rw [key]
  exact Matrix.posSemidef_conjTranspose_mul_self (PauliProjector a b)

/-- The outcome projector of a Pauli axis has trace one. -/
theorem pauliProjector_trace (a : Fin 3) (b : Bool) :
    Matrix.trace (PauliProjector a b) = 1 := by
  rw [PauliProjector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, pauliMatrix_trace_zero, mul_zero, add_zero, Matrix.trace_one]
  norm_num [Fintype.card_fin]

/-- Each observed Pauli eigenstate of Eqs. (4)-(6) is a pure density operator. -/
theorem pauliProjector_isDensityOperator (a : Fin 3) (b : Bool) :
    IsDensityOperator (PauliProjector a b) :=
  ⟨pauliProjector_posSemidef a b, pauliProjector_trace a b⟩

/-! ### The averaged shadow and the density reconstruction -/

/-- Eq. (8): the averaged single-qubit shadow over `T` shots with observed Pauli axes
and outcomes. -/
noncomputable def meanShadow {T : ℕ} (axis : Fin T → Fin 3) (outcome : Fin T → Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (T : ℂ)) • ∑ t, PauliShadow (outcome t) (axis t)

/-- Eq. (9): the source's density reconstruction `(S + I)/3` from the averaged shadow. -/
noncomputable def shadowDensity {T : ℕ} (axis : Fin T → Fin 3) (outcome : Fin T → Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 3 : ℂ) • (meanShadow axis outcome + 1)

/-- For a positive shot count, the Eq. (9) reconstruction is exactly the empirical mean
of the observed pure-state projectors, the form in which Eq. (3) averages `(sigma_t + I)/3`
per shot. -/
theorem shadowDensity_eq_meanProjector {T : ℕ} (hT : 0 < T) (axis : Fin T → Fin 3)
    (outcome : Fin T → Bool) :
    shadowDensity axis outcome
      = (1 / (T : ℂ)) • ∑ t, PauliProjector (axis t) (outcome t) := by
  have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hsumone : (1 / (T : ℂ)) • ∑ t : Fin T, (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext i j
    rw [Matrix.smul_apply, Matrix.sum_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.one_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    all_goals field_simp
  have hterm : ∀ t : Fin T, (1 / (T : ℂ)) • (PauliShadow (outcome t) (axis t))
      = (3 / (T : ℂ)) • PauliProjector (axis t) (outcome t)
        - (1 / (T : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro t
    rw [PauliShadow]
    module
  have hmean : meanShadow axis outcome
      = (3 / (T : ℂ)) • ∑ t, PauliProjector (axis t) (outcome t) - 1 := by
    rw [meanShadow, Finset.smul_sum]
    simp only [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hsumone]
  rw [shadowDensity, hmean]
  module

/-- The Eq. (9) reconstruction of any nonempty observation record is again a density
operator: the pipeline always returns a physical single-qubit state. -/
theorem shadowDensity_isDensityOperator {T : ℕ} (hT : 0 < T) (axis : Fin T → Fin 3)
    (outcome : Fin T → Bool) : IsDensityOperator (shadowDensity axis outcome) := by
  have hnn : (0 : ℂ) ≤ (1 / (T : ℂ)) := by positivity
  have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [shadowDensity_eq_meanProjector hT, Finset.smul_sum]
  refine ⟨Matrix.posSemidef_sum Finset.univ fun t _ =>
    (pauliProjector_posSemidef (axis t) (outcome t)).smul hnn, ?_⟩
  have hterm : ∀ t : Fin T,
      Matrix.trace ((1 / (T : ℂ)) • PauliProjector (axis t) (outcome t))
        = 1 / (T : ℂ) := fun t => by
    rw [Matrix.trace_smul, smul_eq_mul, pauliProjector_trace, mul_one]
  rw [Matrix.trace_sum]
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The Eq. (10)-(11) Pauli expectation readout of the Eq. (9) reconstruction is exactly
one third of the readout of the raw averaged shadow, because the Pauli matrices are
traceless. -/
theorem shadowDensity_pauliExpectation {T : ℕ} (axis : Fin T → Fin 3)
    (outcome : Fin T → Bool) (a : Fin 3) :
    pauliExpectation a (shadowDensity axis outcome)
      = (1 / 3 : ℝ) * pauliExpectation a (meanShadow axis outcome) := by
  have hcomplex : Matrix.trace (pauliMatrix a * shadowDensity axis outcome)
      = (1 / 3 : ℂ) * Matrix.trace (pauliMatrix a * meanShadow axis outcome) := by
    rw [shadowDensity, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.mul_one, pauliMatrix_trace_zero, add_zero]
  calc pauliExpectation a (shadowDensity axis outcome)
      = (Matrix.trace (pauliMatrix a * shadowDensity axis outcome)).re := rfl
    _ = ((1 / 3 : ℂ) * Matrix.trace (pauliMatrix a * meanShadow axis outcome)).re := by
        rw [hcomplex]
    _ = (1 / 3 : ℝ) * (Matrix.trace (pauliMatrix a * meanShadow axis outcome)).re := by
        rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) from by
              rw [Complex.ofReal_div]; norm_num,
          Complex.mul_re]
        simp

/-! ### The exact expectation of the Eq. (3) estimator -/

/-- The total Born weight of the six Pauli outcomes against a trace-one state is three,
one per axis; each axis's two outcome projectors sum to the identity. -/
theorem pauliBorn_total (ρ : Matrix (Fin 2) (Fin 2) ℂ) (htr : Matrix.trace ρ = 1) :
    ∑ a : Fin 3, ∑ b : Bool, ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) = 3 := by
  have haxis : ∀ a : Fin 3, ∑ b : Bool, ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ)
      = 1 := by
    intro a
    rw [sum_bool, ← Complex.ofReal_add, ← Complex.add_re, ← Matrix.trace_add,
      ← Matrix.add_mul,
      show PauliProjector a false + PauliProjector a true = 1 from by
        rw [← sum_bool]; exact pauliProjector_sum a,
      Matrix.one_mul, htr]
    norm_num
  simp only [haxis]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The expectation, over the uniformly random Pauli axis and the Born-distributed
outcome, of the source's per-shot reconstruction `(sigma_t + I)/3` from Eq. (3),
written as the finite weighted sum over the six outcomes. -/
noncomputable def expectedShadowDensity (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, ∑ b : Bool, (1 / 3 : ℂ) • (((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) •
    ((1 / 3 : ℂ) • (PauliShadow b a + 1)))

/-- The exact expectation of the Eq. (3) estimator: `(rho + I)/3`, a strict contraction
towards the maximally mixed state. -/
theorem expectedShadowDensity_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityOperator ρ) :
    expectedShadowDensity ρ = (1 / 3 : ℂ) • (ρ + 1) := by
  have hterm : ∀ a : Fin 3, ∀ b : Bool,
      (1 / 3 : ℂ) • (((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) •
          ((1 / 3 : ℂ) • (PauliShadow b a + 1)))
      = (1 / 9 : ℂ) • (((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) •
          (PauliShadow b a + 1)) := by
    intro a b
    module
  have hconst : ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [← Finset.sum_smul, pauliBorn_total ρ hρ.2]
  have hsplit : ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • (PauliShadow b a + 1)
      = (∑ a : Fin 3, ∑ b : Bool,
          ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a)
        + (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [hconst]
  have hS : ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a = (3 : ℂ) • ρ := by
    have h := pauliShadow_unbiased ρ hρ
    calc ∑ a : Fin 3, ∑ b : Bool,
          ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a
        = (3 : ℂ) • ((1 / 3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
            ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a) := by
          rw [smul_smul, show (3 : ℂ) * (1 / 3 : ℂ) = 1 by norm_num, one_smul]
      _ = (3 : ℂ) • ρ := by rw [h]
  have hpull : expectedShadowDensity ρ
      = (1 / 9 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
          ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • (PauliShadow b a + 1) := by
    unfold expectedShadowDensity
    simp only [hterm, Finset.smul_sum]
  rw [hpull, hsplit, hS]
  module

/-- The Eq. (3) estimator is unbiased exactly at the maximally mixed state.  The source
asserts `E[rho_hat] = rho` after Eq. (3); that equality forces `rho = I/2`. -/
theorem expectedShadowDensity_unbiased_iff (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : IsDensityOperator ρ) :
    expectedShadowDensity ρ = ρ
      ↔ ρ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [expectedShadowDensity_eq ρ hρ]
  constructor
  · intro h
    have h3 : ρ + 1 = (3 : ℂ) • ρ := by
      have h3' := congrArg ((3 : ℂ) • ·) h
      rw [smul_smul, show (3 : ℂ) * (1 / 3 : ℂ) = 1 by norm_num, one_smul] at h3'
      exact h3'
    have h2 : (2 : ℂ) • ρ = 1 := by
      calc (2 : ℂ) • ρ = (3 : ℂ) • ρ - ρ := by module
        _ = (ρ + 1) - ρ := by rw [h3]
        _ = 1 := by module
    calc ρ = (1 / 2 : ℂ) • ((2 : ℂ) • ρ) := by
          rw [smul_smul, show (1 / 2 : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
      _ = (1 / 2 : ℂ) • 1 := by rw [h2]
  · intro h
    rw [h]
    module

/-- The ground state `|g> = |0>` of Eq. (4), a pure Z-axis eigenstate, refutes the
source's `E[rho_hat] = rho` sentence: its reconstruction expectation is
`diag(2/3, 1/3)`, not `diag(1, 0)`. -/
theorem expectedShadowDensity_ne_pureZ :
    expectedShadowDensity (PauliProjector 2 true) ≠ PauliProjector 2 true := by
  intro h
  have hEq : (1 / 3 : ℂ) • (PauliProjector 2 true + 1) = PauliProjector 2 true :=
    (expectedShadowDensity_eq (PauliProjector 2 true)
      (pauliProjector_isDensityOperator 2 true)).symm.trans h
  have e00 := congrFun (congrFun hEq 0) 0
  simp only [Matrix.smul_apply, Matrix.add_apply, PauliProjector, pauliMatrix_two, pauliZ,
    Matrix.one_apply, smul_eq_mul] at e00
  norm_num at e00

/-! ### The unbiased estimator -/

/-- The raw averaged shadow of Eq. (8) is unbiased for every positive shot count: by
linearity each shot contributes the single-snapshot expectation, which
`Qatlib.Concepts.ChannelTheory.Stinespring.pauliShadow_unbiased` identifies with the
input state. -/
theorem meanShadow_unbiased (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityOperator ρ)
    (T : ℕ) (hT : 0 < T) :
    (1 / (T : ℂ)) • ∑ _t : Fin T, (1 / 3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a = ρ := by
  have hsingle : ∀ t : Fin T, (1 / 3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a = ρ :=
    fun _ => pauliShadow_unbiased ρ hρ
  have hsum : ∑ t : Fin T, (1 / 3 : ℂ) • ∑ a : Fin 3, ∑ b : Bool,
      ((Matrix.trace (PauliProjector a b * ρ)).re : ℂ) • PauliShadow b a = ∑ t : Fin T, ρ :=
    Finset.sum_congr rfl fun t _ => hsingle t
  rw [hsum]
  ext i j
  rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  field_simp

end Qatlib.Papers.RydPhaseCls25.ShadowModel
