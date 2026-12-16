/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fermionic-adapted shadow reformulations of dynamical correlation functions

[FermiShadDyn25], RESULTS, Eqs. (8)–(13) and the probability note after Eq. (13)
([arXiv:2508.03192v2](https://arxiv.org/abs/2508.03192v2)). The
Fermionic-Adapted Shadow Tomography (FAST) protocols estimate the dynamical
correlation functions `C(A, B, t) = tr(ρ[A(t), B])` and `tr(ρ{A(t), B})`, with
`A(t) = e^{iHt} A e^{-iHt}`, by reformulating them into directly measurable
trace expressions; these identities are the paper's first technical contribution.
This module proves them at their finite-dimensional matrix content:

* Eq. (8): the commutator correlation through the `(I ± iB)/2` factors;
* Eq. (9): the commutator correlation through the quarter-period rotation
  states `e^{±i(π/4)B}` of an involutory `B` (a Pauli string has `B² = I`);
* Eqs. (10), (11): the anti-commutator correlations through the `(I ± B)/2`
  filters;
* Eqs. (12), (13): the anti-commutator correlations through the normalized
  conditional output states `ρ±`;
* the outcome-weight identity `C₊² + C₋² = 1` of the note after Eq. (13).

The source states the identities for a Pauli string `B` (Hermitian, `B² = I`)
and a Hermitian Hamiltonian `H`; the statements below carry only the hypotheses
the algebra needs. Eq. (12) and Eq. (13) are formalized with `ρ±` normalized by
the outcome weight `C±²`: this is the normalization under which the output
states have unit trace and are the conditional states of the measurement
circuits (the printed denominators `C±` leave `tr(ρ±) = C±`).

## Main statements

* `commutator_eq_quarter_factors`: Eq. (8).
* `commutator_eq_rotation_states`: Eq. (9).
* `anticommutator_eq_plus_filter` and `anticommutator_eq_minus_filter`:
  Eqs. (10) and (11).
* `anticommutator_eq_plus_state` and `anticommutator_eq_minus_state`:
  Eqs. (12) and (13).
* `outcome_weights_sum_one`: the note `C₊² + C₋² = 1`.

## References

* [Ko et al., 2026][FermiShadDyn25]
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath

open scoped Nat

namespace Qatlib.Papers.FermiShadDyn25.FastCore

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### The quarter-period rotation of an involutory matrix -/

/-- An involutory matrix has alternating powers: `B ^ n` is the identity
whenever `n` is even and `B` itself whenever `n` is odd. -/
theorem involution_pow {B : Matrix I I ℂ} (hB : B * B = 1) (n : ℕ) :
    B ^ n = if n % 2 = 0 then (1 : Matrix I I ℂ) else B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega), one_mul]
    · rw [ite_eq_right h, ite_eq_left (by omega), hB]

/-- Scaling commutes with matrix powers: `(z • B) ^ n = z ^ n • B ^ n`. -/
theorem smul_matrix_pow (z : ℂ) (B : Matrix I I ℂ) (n : ℕ) :
    (z • B) ^ n = z ^ n • B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The even terms of the exponential series of a rotated involution: the term
of index `2 k` is the corresponding cosine-series coefficient times the
identity matrix. -/
private theorem expTerm_even_eq (θ : ℝ) {B : Matrix I I ℂ} (hB : B * B = 1) (k : ℕ) :
    ((2 * k)!⁻¹ : ℂ) • ((Complex.I * (θ : ℂ)) • B) ^ (2 * k)
      = ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k) / (2 * k)!) • (1 : Matrix I I ℂ) := by
  rw [smul_matrix_pow, involution_pow hB, ite_eq_left (by omega), smul_smul]
  congr 1
  rw [mul_pow, pow_mul, Complex.I_sq, div_eq_mul_inv]
  ring

/-- The odd terms of the exponential series of a rotated involution: the term
of index `2 k + 1` is the corresponding sine-series coefficient, with its
factor `i`, times `B`. -/
private theorem expTerm_odd_eq (θ : ℝ) {B : Matrix I I ℂ} (hB : B * B = 1) (k : ℕ) :
    ((2 * k + 1)!⁻¹ : ℂ) • ((Complex.I * (θ : ℂ)) • B) ^ (2 * k + 1)
      = (Complex.I * ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k + 1) / (2 * k + 1)!)) • B := by
  rw [smul_matrix_pow, involution_pow hB, ite_eq_right (by omega), smul_smul]
  congr 1
  rw [mul_pow, pow_succ, pow_mul, Complex.I_sq, div_eq_mul_inv]
  ring

/-- Euler's identity for a rotated involution: for a matrix `B` with `B * B = 1`
and a real angle `θ`, the matrix exponential `exp ((iθ) B)` expands to
`cos θ • 1 + i sin θ • B`. -/
theorem exp_I_smul_involution (θ : ℝ) {B : Matrix I I ℂ} (hB : B * B = 1) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • B)
      = Complex.cos (θ : ℂ) • (1 : Matrix I I ℂ)
        + (Complex.I * Complex.sin (θ : ℂ)) • B := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine HasSum.tsum_eq (HasSum.even_add_odd ?_ ?_)
  · convert (Complex.hasSum_cos (θ : ℂ)).smul_const (1 : Matrix I I ℂ) using 1
    ext k : 1
    exact expTerm_even_eq θ hB k
  · convert ((Complex.hasSum_sin (θ : ℂ)).mul_left Complex.I).smul_const B using 1
    ext k : 1
    exact expTerm_odd_eq θ hB k

/-- The quarter-period phase rotation `e^{i(π/4)B}` of Eq. (9): the matrix
exponential of `(iπ/4)B`. -/
noncomputable def quarterPiRotation (B : Matrix I I ℂ) : Matrix I I ℂ :=
  NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • B)

/-- The reversed quarter-period phase rotation `e^{-i(π/4)B}` of Eq. (9). -/
noncomputable def quarterPiRotationNeg (B : Matrix I I ℂ) : Matrix I I ℂ :=
  NormedSpace.exp ((Complex.I * ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ)) • B)

/-- Closed form of the quarter-period rotation of an involution: `e^{i(π/4)B}`
is the explicit rotation matrix `(√2/2)(I + iB)`. -/
theorem quarterPiRotation_eq {B : Matrix I I ℂ} (hB : B * B = 1) :
    quarterPiRotation B = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ)
      + (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • B := by
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [quarterPiRotation, exp_I_smul_involution (Real.pi / 4) hB, hcos, hsin]

/-- Closed form of the reversed quarter-period rotation of an involution:
`e^{-i(π/4)B}` is `(√2/2)(I - iB)`. -/
theorem quarterPiRotationNeg_eq {B : Matrix I I ℂ} (hB : B * B = 1) :
    quarterPiRotationNeg B = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ)
      - (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • B := by
  have hcos : Complex.cos ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four]
  have hsin : Complex.sin ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ)
      = -((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four, Complex.ofReal_neg]
  rw [quarterPiRotationNeg, exp_I_smul_involution (-(Real.pi / 4)) hB, hcos, hsin,
    mul_neg, neg_smul, sub_eq_add_neg]

/-- The quarter-period rotation of a Hermitian involution is unitary, so the
rotated states of Eq. (9) are again density matrices. -/
theorem quarterPiRotation_unitary {B : Matrix I I ℂ} (hBherm : B.IsHermitian) :
    quarterPiRotation B ∈ Matrix.unitaryGroup I ℂ := by
  apply exp_unitary_of_skewHermitian
  rw [Matrix.conjTranspose_smul, hBherm.eq, ← neg_smul]
  congr 1
  simp only [RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul]

/-- Sandwich expansion for the factors of Eq. (8): conjugating any matrix `M`
between `1 - iB` and `1 + iB` yields `M + i[M, B] + BMB`. -/
theorem one_sub_I_mul (B M : Matrix I I ℂ) :
    (1 - Complex.I • B) * M * (1 + Complex.I • B)
      = M + Complex.I • (M * B) - Complex.I • (B * M) + B * M * B := by
  simp only [Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.neg_mul, neg_neg, smul_smul, smul_add,
    neg_smul, smul_neg, Complex.I_mul_I, one_smul,
    sub_eq_add_neg, add_assoc]
  abel

/-- The quarter-rotation sandwich at the heart of Eq. (9): conjugating any
matrix `M` between `e^{-i(π/4)B}` and `e^{i(π/4)B}` yields half the sum of
`M`, the scaled commutator `i[M, B]`, and `B M B`. -/
theorem quarterRotation_sandwich {B : Matrix I I ℂ} (hB : B * B = 1)
    (M : Matrix I I ℂ) :
    quarterPiRotationNeg B * M * quarterPiRotation B
      = (2 : ℂ)⁻¹ • (M + Complex.I • (M * B - B * M) + B * M * B) := by
  have hcc : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)
      = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [← Complex.ofReal_mul, h2]
    push_cast
    norm_num
  have hE : quarterPiRotation B
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ((1 : Matrix I I ℂ) + Complex.I • B) := by
    rw [quarterPiRotation_eq hB, smul_add, smul_smul,
      mul_comm Complex.I ((Real.sqrt 2 / 2 : ℝ) : ℂ)]
  have hE' : quarterPiRotationNeg B
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ((1 : Matrix I I ℂ) - Complex.I • B) := by
    rw [quarterPiRotationNeg_eq hB, smul_sub, smul_smul,
      mul_comm Complex.I ((Real.sqrt 2 / 2 : ℝ) : ℂ)]
  rw [hE', hE, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hcc,
    one_sub_I_mul B M]
  congr 1
  simp only [smul_sub]
  abel

/-! ### Heisenberg-picture observable and trace rotations -/

/-- The Heisenberg-picture observable `A(t) = e^{iHt} A e^{-iHt}` of Eq. (1),
built from the `e^{-iHt}` evolution of `Qatlib.Foundations.PureStateMath`. -/
noncomputable def heisenbergEvolve (H : Matrix I I ℂ) (t : ℝ) (A : Matrix I I ℂ) :
    Matrix I I ℂ := HamiltonianEvolution H (-t) * A * HamiltonianEvolution H t

omit [DecidableEq I] in
/-- Trace rotation for the evolved state: the trace of `U ρ V A` equals the
trace of `ρ A(t)` with `A(t) = V A U`. -/
private theorem trace_evolved_plain (U V ρ A : Matrix I I ℂ) :
    Matrix.trace (U * ρ * V * A) = Matrix.trace (ρ * (V * A * U)) := by
  have h1 : U * ρ * V * A = U * (ρ * V * A) := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : ρ * V * A * U = ρ * (V * A * U) := by simp only [Matrix.mul_assoc]
  rw [h2]

omit [DecidableEq I] in
/-- Trace rotation for the rotated state of Eq. (9): the trace of
`U E ρ F V A` equals the trace of `ρ (F A(t) E)` with `A(t) = V A U`. -/
private theorem trace_evolved_rotation (U V E F ρ A : Matrix I I ℂ) :
    Matrix.trace (U * E * ρ * F * V * A) = Matrix.trace (ρ * (F * (V * A * U) * E)) := by
  have h1 : U * E * ρ * F * V * A = (U * E) * (ρ * F * V * A) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : (ρ * F * V * A) * (U * E) = ρ * (F * (V * A * U) * E) := by
    simp only [Matrix.mul_assoc]
  rw [h2]

omit [DecidableEq I] in
/-- Trace rotation for the controlled-`B` state of Eqs. (9), (12), (13): the
trace of `U B ρ B V A` equals the trace of `ρ B A(t) B` with `A(t) = V A U`. -/
private theorem trace_evolved_conjugated (U V B ρ A : Matrix I I ℂ) :
    Matrix.trace (U * B * ρ * B * V * A) = Matrix.trace (ρ * B * (V * A * U) * B) := by
  have h1 : U * B * ρ * B * V * A = (U * B) * (ρ * B * V * A) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : (ρ * B * V * A) * (U * B) = ρ * B * (V * A * U) * B := by
    simp only [Matrix.mul_assoc]
  rw [h2]

/-! ### The reformulation identities, Eqs. (8)–(13) -/

omit [DecidableEq I] in
/-- Cyclic trace rotation for the controlled-`B` term of Eqs. (8)–(13): the
trace of `ρ B M B` equals the trace of `B ρ B M`. -/
private theorem trace_cyclic_BMB (B ρ M : Matrix I I ℂ) :
    Matrix.trace (ρ * (B * M * B)) = Matrix.trace (B * ρ * B * M) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

/-- Eq. (8): the commutator correlation `tr(ρ[A(t), B])` equals `-i` times the
bracket `4 tr(((I+iB)/2) ρ ((I-iB)/2) A(t)) - tr(ρA(t)) - tr(BρBA(t))`, so it is
determined by three directly measurable traces. Stated for an arbitrary `B`;
the source states it for a Pauli string, where the printed factor `B†` equals
`B`. -/
theorem commutator_eq_quarter_factors (B ρ M : Matrix I I ℂ) :
    Matrix.trace (ρ * (M * B - B * M))
      = -Complex.I * (4 * Matrix.trace ((2 : ℂ)⁻¹ • (1 + Complex.I • B) * ρ
            * (2 : ℂ)⁻¹ • (1 - Complex.I • B) * M)
          - Matrix.trace (ρ * M) - Matrix.trace (B * ρ * B * M)) := by
  have hsmul : (2 : ℂ)⁻¹ • (1 + Complex.I • B) * ρ * (2 : ℂ)⁻¹ • (1 - Complex.I • B) * M
      = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)
          • ((1 + Complex.I • B) * ρ * (1 - Complex.I • B) * M) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hrot : Matrix.trace ((1 + Complex.I • B) * ρ * (1 - Complex.I • B) * M)
      = Matrix.trace (ρ * ((1 - Complex.I • B) * M * (1 + Complex.I • B))) := by
    have h1 : (1 + Complex.I • B) * ρ * (1 - Complex.I • B) * M
        = (1 + Complex.I • B) * (ρ * ((1 - Complex.I • B) * M)) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : (ρ * ((1 - Complex.I • B) * M)) * (1 + Complex.I • B)
        = ρ * ((1 - Complex.I • B) * M * (1 + Complex.I • B)) := by
      simp only [Matrix.mul_assoc]
    rw [h2]
  rw [hsmul, Matrix.trace_smul, smul_eq_mul, hrot, one_sub_I_mul B M]
  rw [← mul_assoc, show 4 * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) = 1 from by norm_num, one_mul]
  simp only [Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    mul_add, mul_sub, neg_mul]
  rw [trace_cyclic_BMB B ρ M]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Eq. (9): for an involutory `B` (a Pauli string), the commutator correlation
`tr(ρ[A(t), B])` equals `-i` times the bracket
`2 tr(e^{-iHt} e^{i(π/4)B} ρ e^{-i(π/4)B} e^{iHt} A) - tr(e^{-iHt} ρ e^{iHt} A)
- tr(e^{-iHt} BρB e^{iHt} A)`, expressing it through three directly measurable
states. -/
theorem commutator_eq_rotation_states (H B ρ A : Matrix I I ℂ) (t : ℝ)
    (hB : B * B = 1) :
    Matrix.trace (ρ * (heisenbergEvolve H t A * B - B * heisenbergEvolve H t A))
      = -Complex.I * (2 * Matrix.trace (HamiltonianEvolution H t * quarterPiRotation B * ρ
            * quarterPiRotationNeg B * HamiltonianEvolution H (-t) * A)
          - Matrix.trace (HamiltonianEvolution H t * ρ * HamiltonianEvolution H (-t) * A)
          - Matrix.trace (HamiltonianEvolution H t * B * ρ * B
              * HamiltonianEvolution H (-t) * A)) := by
  have hT1 : Matrix.trace (HamiltonianEvolution H t * quarterPiRotation B * ρ
        * quarterPiRotationNeg B * HamiltonianEvolution H (-t) * A)
      = Matrix.trace (ρ * (quarterPiRotationNeg B * heisenbergEvolve H t A
          * quarterPiRotation B)) :=
    trace_evolved_rotation _ _ _ _ _ _
  have hT2 : Matrix.trace (HamiltonianEvolution H t * ρ * HamiltonianEvolution H (-t) * A)
      = Matrix.trace (ρ * heisenbergEvolve H t A) :=
    trace_evolved_plain _ _ _ _
  have hT3 : Matrix.trace (HamiltonianEvolution H t * B * ρ * B
        * HamiltonianEvolution H (-t) * A)
      = Matrix.trace (ρ * B * heisenbergEvolve H t A * B) :=
    trace_evolved_conjugated _ _ _ _ _
  rw [hT1, hT2, hT3, quarterRotation_sandwich hB, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  simp only [Matrix.mul_smul, smul_sub,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    mul_add, mul_sub, neg_mul, Matrix.mul_assoc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Filter expansion core of Eqs. (10) and (12): four times the `(I+B)/2`-
filtered trace of `M` expands to the anti-commutator correlation plus the two
directly measurable terms. -/
theorem trace_filter_plus_expand (B ρ M : Matrix I I ℂ) :
    4 * Matrix.trace ((2 : ℂ)⁻¹ • (1 + B) * ρ * (2 : ℂ)⁻¹ • (1 + B) * M)
      = Matrix.trace (ρ * M) + Matrix.trace (ρ * (M * B + B * M))
        + Matrix.trace (B * ρ * B * M) := by
  have hsmul : (2 : ℂ)⁻¹ • (1 + B) * ρ * (2 : ℂ)⁻¹ • (1 + B) * M
      = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 + B) * ρ * (1 + B) * M) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hrot : Matrix.trace ((1 + B) * ρ * (1 + B) * M)
      = Matrix.trace (ρ * ((1 + B) * M * (1 + B))) := by
    have h1 : (1 + B) * ρ * (1 + B) * M = (1 + B) * (ρ * ((1 + B) * M)) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : (ρ * ((1 + B) * M)) * (1 + B) = ρ * ((1 + B) * M * (1 + B)) := by
      simp only [Matrix.mul_assoc]
    rw [h2]
  rw [hsmul, Matrix.trace_smul, smul_eq_mul, hrot]
  rw [← mul_assoc, show 4 * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) = 1 from by norm_num, one_mul]
  have hexp : (1 + B) * M * (1 + B) = M + B * M + M * B + B * M * B := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, one_mul]
    abel
  rw [hexp]
  simp only [Matrix.mul_add, Matrix.trace_add]
  rw [trace_cyclic_BMB B ρ M]
  ring

/-- Filter expansion core of Eqs. (11) and (13): four times the `(I-B)/2`-
filtered trace of `M` expands to the two directly measurable terms minus the
anti-commutator correlation. -/
theorem trace_filter_minus_expand (B ρ M : Matrix I I ℂ) :
    4 * Matrix.trace ((2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B) * M)
      = Matrix.trace (ρ * M) - Matrix.trace (ρ * (M * B + B * M))
        + Matrix.trace (B * ρ * B * M) := by
  have hsmul : (2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B) * M
      = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 - B) * ρ * (1 - B) * M) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hrot : Matrix.trace ((1 - B) * ρ * (1 - B) * M)
      = Matrix.trace (ρ * ((1 - B) * M * (1 - B))) := by
    have h1 : (1 - B) * ρ * (1 - B) * M = (1 - B) * (ρ * ((1 - B) * M)) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : (ρ * ((1 - B) * M)) * (1 - B) = ρ * ((1 - B) * M * (1 - B)) := by
      simp only [Matrix.mul_assoc]
    rw [h2]
  rw [hsmul, Matrix.trace_smul, smul_eq_mul, hrot]
  rw [← mul_assoc, show 4 * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) = 1 from by norm_num, one_mul]
  have hexp : (1 - B) * M * (1 - B) = M - M * B - B * M + B * M * B := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, one_mul]
    abel
  rw [hexp]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
  rw [trace_cyclic_BMB B ρ M]
  ring

/-- Eq. (10): the anti-commutator correlation `tr(ρ{A(t), B})` equals four
times the `(I+B)/2`-filtered trace minus the two directly measurable terms. -/
theorem anticommutator_eq_plus_filter (B ρ M : Matrix I I ℂ) :
    Matrix.trace (ρ * (M * B + B * M))
      = 4 * Matrix.trace ((2 : ℂ)⁻¹ • (1 + B) * ρ * (2 : ℂ)⁻¹ • (1 + B) * M)
        - Matrix.trace (ρ * M) - Matrix.trace (B * ρ * B * M) := by
  rw [trace_filter_plus_expand B ρ M]
  ring

/-- Eq. (11): the anti-commutator correlation `tr(ρ{A(t), B})` equals the two
directly measurable terms minus four times the `(I-B)/2`-filtered trace. -/
theorem anticommutator_eq_minus_filter (B ρ M : Matrix I I ℂ) :
    Matrix.trace (ρ * (M * B + B * M))
      = -4 * Matrix.trace ((2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B) * M)
        + Matrix.trace (ρ * M) + Matrix.trace (B * ρ * B * M) := by
  rw [show -4 * Matrix.trace ((2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B) * M)
      = -(4 * Matrix.trace ((2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B) * M)) from by
      ring, trace_filter_minus_expand B ρ M]
  ring

/-- The outcome weight `C₊² = tr(((I+B)/2) ρ ((I+B)/2))` of Eq. (12): the
probability of the `ρ₊` branch of the measurement circuits. -/
noncomputable def plusWeight (B ρ : Matrix I I ℂ) : ℂ :=
  Matrix.trace ((2 : ℂ)⁻¹ • (1 + B) * ρ * (2 : ℂ)⁻¹ • (1 + B))

/-- The outcome weight `C₋² = tr(((I-B)/2) ρ ((I-B)/2))` of Eq. (13). -/
noncomputable def minusWeight (B ρ : Matrix I I ℂ) : ℂ :=
  Matrix.trace ((2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B))

/-- The conditional output state `ρ₊` of Eq. (12): the `(I+B)/2`-filter of `ρ`,
evolved to the measurement time and normalized by the outcome weight `C₊²`. -/
noncomputable def plusState (H B ρ : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  (plusWeight B ρ)⁻¹ • (HamiltonianEvolution H t * (2 : ℂ)⁻¹ • (1 + B) * ρ
    * (2 : ℂ)⁻¹ • (1 + B) * HamiltonianEvolution H (-t))

/-- The conditional output state `ρ₋` of Eq. (13): the `(I-B)/2`-filter of `ρ`,
evolved to the measurement time and normalized by the outcome weight `C₋²`. -/
noncomputable def minusState (H B ρ : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  (minusWeight B ρ)⁻¹ • (HamiltonianEvolution H t * (2 : ℂ)⁻¹ • (1 - B) * ρ
    * (2 : ℂ)⁻¹ • (1 - B) * HamiltonianEvolution H (-t))

/-- Eq. (12): the anti-commutator correlation `tr(ρ{A(t), B})` equals
`4 C₊² tr(ρ₊ A) - tr(e^{-iHt} ρ e^{iHt} A) - tr(e^{-iHt} BρB e^{iHt} A)` through
the conditional output state `ρ₊`, in the branch where `C₊² ≠ 0`. -/
theorem anticommutator_eq_plus_state (H B ρ A : Matrix I I ℂ) (t : ℝ)
    (hW : plusWeight B ρ ≠ 0) :
    Matrix.trace (ρ * (heisenbergEvolve H t A * B + B * heisenbergEvolve H t A))
      = 4 * plusWeight B ρ * Matrix.trace (plusState H B ρ t * A)
        - Matrix.trace (HamiltonianEvolution H t * ρ * HamiltonianEvolution H (-t) * A)
        - Matrix.trace (HamiltonianEvolution H t * B * ρ * B
            * HamiltonianEvolution H (-t) * A) := by
  have hT2 : Matrix.trace (HamiltonianEvolution H t * ρ * HamiltonianEvolution H (-t) * A)
      = Matrix.trace (ρ * heisenbergEvolve H t A) :=
    trace_evolved_plain _ _ _ _
  have hT3 : Matrix.trace (HamiltonianEvolution H t * B * ρ * B
        * HamiltonianEvolution H (-t) * A)
      = Matrix.trace (B * ρ * B * heisenbergEvolve H t A) := by
    have h := trace_evolved_conjugated (HamiltonianEvolution H t)
      (HamiltonianEvolution H (-t)) B ρ A
    rw [h]
    have hb : Matrix.trace (ρ * B * (HamiltonianEvolution H (-t) * A
          * HamiltonianEvolution H t) * B)
        = Matrix.trace (ρ * (B * heisenbergEvolve H t A * B)) := by
      simp only [Matrix.mul_assoc, heisenbergEvolve]
    rw [hb]
    exact trace_cyclic_BMB B ρ (heisenbergEvolve H t A)
  rw [hT2, hT3]
  have hcancel : ∀ X : ℂ, plusWeight B ρ * ((plusWeight B ρ)⁻¹ * X) = X := by
    intro X
    rw [← mul_assoc, mul_inv_cancel₀ hW, one_mul]
  simp only [plusState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [mul_assoc, hcancel]
  have hrot : Matrix.trace (HamiltonianEvolution H t * (2 : ℂ)⁻¹ • (1 + B) * ρ
      * (2 : ℂ)⁻¹ • (1 + B) * HamiltonianEvolution H (-t) * A)
      = Matrix.trace ((2 : ℂ)⁻¹ • (1 + B) * ρ * (2 : ℂ)⁻¹ • (1 + B)
          * heisenbergEvolve H t A) := by
    have h1 : HamiltonianEvolution H t * (2 : ℂ)⁻¹ • (1 + B) * ρ
        * (2 : ℂ)⁻¹ • (1 + B) * HamiltonianEvolution H (-t) * A
        = (HamiltonianEvolution H t) * ((2 : ℂ)⁻¹ • (1 + B) * ρ
            * (2 : ℂ)⁻¹ • (1 + B) * HamiltonianEvolution H (-t) * A) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : ((2 : ℂ)⁻¹ • (1 + B) * ρ * (2 : ℂ)⁻¹ • (1 + B)
        * HamiltonianEvolution H (-t) * A) * HamiltonianEvolution H t
        = (2 : ℂ)⁻¹ • (1 + B) * ρ * (2 : ℂ)⁻¹ • (1 + B)
          * heisenbergEvolve H t A := by
      simp only [Matrix.mul_assoc, heisenbergEvolve]
    rw [h2]
  rw [hrot, trace_filter_plus_expand B ρ (heisenbergEvolve H t A)]
  ring

/-- Eq. (13): the anti-commutator correlation `tr(ρ{A(t), B})` equals
`-4 C₋² tr(ρ₋ A) + tr(e^{-iHt} ρ e^{iHt} A) + tr(e^{-iHt} BρB e^{iHt} A)` through
the conditional output state `ρ₋`, in the branch where `C₋² ≠ 0`. -/
theorem anticommutator_eq_minus_state (H B ρ A : Matrix I I ℂ) (t : ℝ)
    (hW : minusWeight B ρ ≠ 0) :
    Matrix.trace (ρ * (heisenbergEvolve H t A * B + B * heisenbergEvolve H t A))
      = -4 * minusWeight B ρ * Matrix.trace (minusState H B ρ t * A)
        + Matrix.trace (HamiltonianEvolution H t * ρ * HamiltonianEvolution H (-t) * A)
        + Matrix.trace (HamiltonianEvolution H t * B * ρ * B
            * HamiltonianEvolution H (-t) * A) := by
  have hT2 : Matrix.trace (HamiltonianEvolution H t * ρ * HamiltonianEvolution H (-t) * A)
      = Matrix.trace (ρ * heisenbergEvolve H t A) :=
    trace_evolved_plain _ _ _ _
  have hT3 : Matrix.trace (HamiltonianEvolution H t * B * ρ * B
        * HamiltonianEvolution H (-t) * A)
      = Matrix.trace (B * ρ * B * heisenbergEvolve H t A) := by
    have h := trace_evolved_conjugated (HamiltonianEvolution H t)
      (HamiltonianEvolution H (-t)) B ρ A
    rw [h]
    have hb : Matrix.trace (ρ * B * (HamiltonianEvolution H (-t) * A
          * HamiltonianEvolution H t) * B)
        = Matrix.trace (ρ * (B * heisenbergEvolve H t A * B)) := by
      simp only [Matrix.mul_assoc, heisenbergEvolve]
    rw [hb]
    exact trace_cyclic_BMB B ρ (heisenbergEvolve H t A)
  rw [hT2, hT3]
  have hcancelm : ∀ X : ℂ, -4 * minusWeight B ρ * ((minusWeight B ρ)⁻¹ * X)
      = -(4 * X) := by
    intro X
    have hinner : minusWeight B ρ * ((minusWeight B ρ)⁻¹ * X) = X := by
      rw [← mul_assoc, mul_inv_cancel₀ hW, one_mul]
    rw [mul_assoc, ← neg_mul, hinner]
  simp only [minusState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hcancelm]
  have hrot : Matrix.trace (HamiltonianEvolution H t * (2 : ℂ)⁻¹ • (1 - B) * ρ
      * (2 : ℂ)⁻¹ • (1 - B) * HamiltonianEvolution H (-t) * A)
      = Matrix.trace ((2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B)
          * heisenbergEvolve H t A) := by
    have h1 : HamiltonianEvolution H t * (2 : ℂ)⁻¹ • (1 - B) * ρ
        * (2 : ℂ)⁻¹ • (1 - B) * HamiltonianEvolution H (-t) * A
        = (HamiltonianEvolution H t) * ((2 : ℂ)⁻¹ • (1 - B) * ρ
            * (2 : ℂ)⁻¹ • (1 - B) * HamiltonianEvolution H (-t) * A) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : ((2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B)
        * HamiltonianEvolution H (-t) * A) * HamiltonianEvolution H t
        = (2 : ℂ)⁻¹ • (1 - B) * ρ * (2 : ℂ)⁻¹ • (1 - B)
          * heisenbergEvolve H t A := by
      simp only [Matrix.mul_assoc, heisenbergEvolve]
    rw [h2]
  rw [hrot, trace_filter_minus_expand B ρ (heisenbergEvolve H t A)]
  ring

/-- The probability note after Eq. (13): for an involutory `B` and a
unit-trace `ρ`, the two outcome weights sum to one, so they are the
probabilities of the two branches of the measurement circuits. -/
theorem outcome_weights_sum_one (B ρ : Matrix I I ℂ) (hB : B * B = 1)
    (hρ : Matrix.trace ρ = 1) :
    plusWeight B ρ + minusWeight B ρ = 1 := by
  have hfilter : ∀ P : Matrix I I ℂ, P * P = P →
      Matrix.trace (P * ρ * P) = Matrix.trace (ρ * P) := by
    intro P hPP
    have h1 : Matrix.trace (P * ρ * P) = Matrix.trace (ρ * P * P) := by
      have h : P * ρ * P = P * (ρ * P) := by simp only [Matrix.mul_assoc]
      rw [h, Matrix.trace_mul_comm]
    rw [h1, Matrix.mul_assoc, hPP]
  have hPPp : ((2 : ℂ)⁻¹ • (1 + B)) * ((2 : ℂ)⁻¹ • (1 + B))
      = (2 : ℂ)⁻¹ • (1 + B) := by
    have hsmul : ((2 : ℂ)⁻¹ • (1 + B)) * ((2 : ℂ)⁻¹ • (1 + B))
        = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 + B) * (1 + B)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsq : (1 + B) * (1 + B) = (2 : ℂ) • ((1 : Matrix I I ℂ) + B) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, one_mul, hB]
      rw [two_smul]
      abel
    rw [hsmul, hsq, smul_smul,
      show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ from by norm_num]
  have hPPm : ((2 : ℂ)⁻¹ • (1 - B)) * ((2 : ℂ)⁻¹ • (1 - B))
      = (2 : ℂ)⁻¹ • (1 - B) := by
    have hsmul : ((2 : ℂ)⁻¹ • (1 - B)) * ((2 : ℂ)⁻¹ • (1 - B))
        = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 - B) * (1 - B)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsq : (1 - B) * (1 - B) = (2 : ℂ) • ((1 : Matrix I I ℂ) - B) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, one_mul, hB]
      rw [two_smul]
      abel
    rw [hsmul, hsq, smul_smul,
      show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ from by norm_num]
  have hsum : (2 : ℂ)⁻¹ • (1 + B) + (2 : ℂ)⁻¹ • (1 - B) = (1 : Matrix I I ℂ) := by
    rw [← smul_add]
    have hadd : (1 + B) + (1 - B) = (2 : ℂ) • (1 : Matrix I I ℂ) := by
      rw [two_smul]
      abel
    rw [hadd, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  simp only [plusWeight, minusWeight]
  rw [hfilter _ hPPp, hfilter _ hPPm, ← Matrix.trace_add,
    ← Matrix.mul_add, hsum, Matrix.mul_one]
  exact hρ

end Qatlib.Papers.FermiShadDyn25.FastCore
