/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Tomographic completeness of random-XZ measurements on real pure states

This module formalizes Section III Theorem 1 and Appendix D.2 Lemma 5 of
[TensorXZ25] (`arXiv:2406.00193v4`) for an arbitrary number of qubits `n : ℕ`.

A random-XZ measurement basis `a : XZBasis n` independently selects on each
qubit either the computational `Z` basis (`false`, identity gate `I`) or the
Hadamard `X` basis (`true`, Hadamard gate `H`). We prove:

1. Circuit-level orthogonality and probability conservation of the `n`-qubit
   random-XZ rotation layer (`xzProb_sum_eq_norm_sq`, `xzJointProb_sum_eq_one`).
2. Exact expectation formula for the Appendix D.2 observable `O` (Eq. (D3))
   expressed directly as a linear functional of one XZ measurement basis,
   establishing both the `d = 1` identity `⟨ψ|O|ψ⟩ = (1/2) (c_{b⁰} + c_{b¹})²`
   (refuting the missing `1/2` factor in the prose of PDF p. 39, `e006`) and
   the `d > 1` identity `⟨ψ|O|ψ⟩ = c_{b⁰} c_{b¹}`.
3. Full inductive Lemma 5 (`lemma5_real_xz_unique_up_to_sign`): two `n`-qubit
   real state vectors with identical random-XZ outcome probabilities agree up
   to a global sign (`c = d ∨ c = -d`).
4. Full Theorem 1 (`theorem1_random_xz_tomographically_complete`): random-XZ
   measurements are tomographically complete on real pure states (`|ψ⟩⟨ψ| ≠ |ϕ⟩⟨ϕ|`
   implies `∃ a b, xzProb a ψ b ≠ xzProb a ϕ b`).

## References

* [Teng, Samajdar, Van Kirk, Wilde, Sachdev, Eisert, Sweke and Najafi, 2025][TensorXZ25]
  ([arXiv:2406.00193v4](https://arxiv.org/abs/2406.00193v4))
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.TensorXZ25.RandomXZCompleteness

/-- Computational-basis bitstrings on `n` qubits. -/
abbrev Bitstring (n : ℕ) := Fin n → Bool

/-- Per-qubit measurement basis choice: `false` denotes `Z` (`I`), `true` denotes `X` (`H`). -/
abbrev XZBasis (n : ℕ) := Fin n → Bool

/-- Single-qubit `Z`/`X` basis-rotation matrix entry `⟨out | U_a | inp⟩`. -/
noncomputable def xzGate (a out inp : Bool) : ℝ :=
  if a then
    (if out && inp then -1 else 1) / Real.sqrt 2
  else
    if out = inp then 1 else 0

/-- Single-qubit `Z`/`X` basis-rotation `2 × 2` matrix. -/
noncomputable def xzGateMatrix (a : Bool) : Matrix Bool Bool ℝ :=
  Matrix.of (fun out inp => xzGate a out inp)

/-- `n`-qubit tensor-product basis-rotation amplitude `⟨b | U_a | ψ⟩`. -/
noncomputable def xzAmp {n : ℕ} (a : XZBasis n) (ψ : Bitstring n → ℝ) (b : Bitstring n) : ℝ :=
  ∑ x : Bitstring n, (∏ i : Fin n, xzGate (a i) (b i) (x i)) * ψ x

/-- `n`-qubit Born-rule outcome probability `|⟨b | U_a | ψ⟩|²` for a real state vector `ψ`. -/
noncomputable def xzProb {n : ℕ} (a : XZBasis n) (ψ : Bitstring n → ℝ) (b : Bitstring n) : ℝ :=
  (xzAmp a ψ b) ^ 2

/-- Joint sampling probability `D[(U_a, b), ψ] = (1 / 2^n) |⟨b | U_a | ψ⟩|²`
for a uniform choice of `a ∈ {Z, X}^n`. -/
noncomputable def xzJointProb {n : ℕ} (ψ : Bitstring n → ℝ) (a : XZBasis n) (b : Bitstring n) : ℝ :=
  (1 / (2 : ℝ) ^ n) * xzProb a ψ b

/-- Squared Euclidean norm `∑_b c_b²` of a real state vector. -/
def realNormSq {n : ℕ} (ψ : Bitstring n → ℝ) : ℝ :=
  ∑ b : Bitstring n, (ψ b) ^ 2

/-- Real pure-state density matrix `|ψ⟩⟨ψ|` in the computational basis. -/
def realOuterProd {n : ℕ} (ψ : Bitstring n → ℝ) : Matrix (Bitstring n) (Bitstring n) ℝ :=
  Matrix.of (fun x y => ψ x * ψ y)

/-- Hamming distance between two `n`-bit strings. -/
def hammingDist {n : ℕ} (b₀ b₁ : Bitstring n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => b₀ i ≠ b₁ i)).card

/-- All-`Z` measurement basis (`I^{⊗ n}`). -/
def allZBasis (n : ℕ) : XZBasis n := fun _ => false

/-- Conditioning slice of an `(n + 1)`-qubit real vector onto qubit `0` having bit `bit`. -/
def sliceZero {n : ℕ} (ψ : Bitstring (n + 1) → ℝ) (bit : Bool) : Bitstring n → ℝ :=
  fun b' => ψ (Fin.cons bit b')

/-- Single-qubit orthogonality of the `Z` and `X` rotation gates: `∑_b U_{b,x} U_{b,y} = δ_{x,y}`. -/
theorem xzGate_orthog (a x y : Bool) :
    ∑ b : Bool, xzGate a b x * xzGate a b y = if x = y then 1 else 0 := by
  have hinv : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases a <;> cases x <;> cases y <;>
    simp [xzGate] <;> ring_nf <;> linarith [hinv]

/-- Single-qubit symmetry of `xzGate a`. -/
theorem xzGate_symm (a out inp : Bool) : xzGate a out inp = xzGate a inp out := by
  cases a <;> cases out <;> cases inp <;> simp [xzGate]

/-- Matrix orthogonality `(U_a)ᵀ U_a = I` for each single-qubit `Z`/`X` gate. -/
theorem xzGateMatrix_transpose_mul_self (a : Bool) :
    (xzGateMatrix a).transpose * xzGateMatrix a = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, xzGateMatrix, Matrix.of_apply,
    Matrix.one_apply]
  exact xzGate_orthog a x y

/-- Cardinality of the random-XZ unitary ensemble `|U_XZ| = 2^n`. -/
theorem card_xzBasis (n : ℕ) : Fintype.card (XZBasis n) = 2 ^ n := by
  simp [XZBasis]

/-- `n`-qubit single-qubit product orthogonality:
`∑_b (∏_i U_{b_i, x_i}) (∏_i U_{b_i, y_i}) = δ_{x, y}`. -/
theorem xzProd_orthog {n : ℕ} (a : XZBasis n) (x y : Bitstring n) :
    ∑ b : Bitstring n,
        (∏ i : Fin n, xzGate (a i) (b i) (x i)) * (∏ i : Fin n, xzGate (a i) (b i) (y i)) =
      if x = y then 1 else 0 := by
  have hmul : ∀ b : Bitstring n,
      (∏ i : Fin n, xzGate (a i) (b i) (x i)) * (∏ i : Fin n, xzGate (a i) (b i) (y i)) =
        ∏ i : Fin n, (xzGate (a i) (b i) (x i) * xzGate (a i) (b i) (y i)) :=
    fun b => (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    xzGate (a i) b (x i) * xzGate (a i) b (y i))]
  simp_rw [xzGate_orthog]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Probability conservation of the `n`-qubit random-XZ measurement circuit:
for every basis choice `a`, `∑_b |⟨b | U_a | ψ⟩|² = ∑_x ψ_x²`. -/
theorem xzProb_sum_eq_norm_sq {n : ℕ} (a : XZBasis n) (ψ : Bitstring n → ℝ) :
    ∑ b : Bitstring n, xzProb a ψ b = realNormSq ψ := by
  unfold xzProb xzAmp realNormSq
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ x : Bitstring n, ∑ y : Bitstring n,
      (∑ b : Bitstring n,
        (∏ i : Fin n, xzGate (a i) (b i) (x i)) * (∏ i : Fin n, xzGate (a i) (b i) (y i))) *
        (ψ x * ψ y)
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp_rw [xzProd_orthog]
    apply Finset.sum_congr rfl
    intro x _
    simp

/-- The joint distribution `D[(U_a, b), ψ] = 2^{-n} |⟨b | U_a | ψ⟩|²` is normalized
for every unit-norm real pure state `ψ`. -/
theorem xzJointProb_sum_eq_one {n : ℕ} (ψ : Bitstring n → ℝ) (hnorm : realNormSq ψ = 1) :
    ∑ a : XZBasis n, ∑ b : Bitstring n, xzJointProb ψ a b = 1 := by
  unfold xzJointProb
  have hinner : ∀ a : XZBasis n, ∑ b : Bitstring n, (1 / (2 : ℝ) ^ n) * xzProb a ψ b =
      1 / (2 : ℝ) ^ n := by
    intro a
    rw [← Finset.mul_sum, xzProb_sum_eq_norm_sq, hnorm, mul_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, card_xzBasis, nsmul_eq_mul]
  have hpos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  push_cast
  field_simp [hpos]

/-- Measuring all qubits in the `Z` basis yields the computational-basis amplitudes directly. -/
theorem xzAmp_allZ {n : ℕ} (ψ : Bitstring n → ℝ) (b : Bitstring n) :
    xzAmp (allZBasis n) ψ b = ψ b := by
  unfold xzAmp allZBasis
  trans ∑ x : Bitstring n, (if x = b then ψ x else 0)
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hxb : x = b
    · subst hxb; simp [xzGate]
    · simp only [hxb, ↓reduceIte]
      have hex : ∃ i : Fin n, b i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hxb (funext fun i => (hall i).symm)
      rcases hex with ⟨i, hi⟩
      have hp : ∏ j : Fin n, xzGate false (b j) (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [xzGate, hi])
      rw [hp, zero_mul]
  · simp

/-- Measuring all qubits in the `Z` basis recovers all squared amplitudes `c_b²`. -/
theorem xzProb_allZ {n : ℕ} (ψ : Bitstring n → ℝ) (b : Bitstring n) :
    xzProb (allZBasis n) ψ b = (ψ b) ^ 2 := by
  rw [xzProb, xzAmp_allZ]

/-- Measuring qubit `0` in the `Z` basis and the remaining `n` qubits in basis `a'`
yields the `n`-qubit XZ amplitude of the post-selected slice `sliceZero ψ bit`. -/
theorem xzAmp_cons_Z {n : ℕ} (a' : XZBasis n) (ψ : Bitstring (n + 1) → ℝ)
    (bit : Bool) (b' : Bitstring n) :
    xzAmp (Fin.cons false a') ψ (Fin.cons bit b') = xzAmp a' (sliceZero ψ bit) b' := by
  unfold xzAmp sliceZero
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.sum_bool]
  cases bit <;> simp [xzGate, Fin.consEquiv]

/-- Measuring qubit `0` in `Z` yields the exact XZ outcome probabilities of each `n`-qubit slice. -/
theorem xzProb_cons_Z {n : ℕ} (a' : XZBasis n) (ψ : Bitstring (n + 1) → ℝ)
    (bit : Bool) (b' : Bitstring n) :
    xzProb (Fin.cons false a') ψ (Fin.cons bit b') = xzProb a' (sliceZero ψ bit) b' := by
  rw [xzProb, xzAmp_cons_Z, xzProb]

/-- Basis choice `a_O` for the Appendix D.2 observable `O` (Eq. (D3)) connecting `b₀` and `b₁`:
qubit `0` is measured in `X`, every matching qubit `b₀ i = b₁ i` in `Z`, and every other differing
qubit in `X`. -/
def obsBasis {n : ℕ} (b₀ b₁ : Bitstring (n + 1)) : XZBasis (n + 1) :=
  fun i => if i = 0 then true else decide (b₀ i ≠ b₁ i)

/-- Post-processing weight on bitstring `b` realizing `O = |+⟩⟨+|₀ ⊗ P_S ⊗ X_{D'}`
from outcomes in basis `obsBasis b₀ b₁`. -/
def obsWeight {n : ℕ} (b₀ b₁ : Bitstring (n + 1)) (b : Bitstring (n + 1)) : ℝ :=
  ∏ i : Fin (n + 1),
    if i = 0 then
      if b 0 = false then 1 else 0
    else if b₀ i = b₁ i then
      if b i = b₀ i then 1 else 0
    else
      if b i then -1 else 1

/-- Expectation value `⟨ψ | O | ψ⟩` of the Appendix D.2 observable `O` (Eq. (D3)),
expressed directly as a linear combination of the single-basis outcome probabilities
`xzProb (obsBasis b₀ b₁) ψ`. -/
noncomputable def obsExpectation {n : ℕ} (b₀ b₁ : Bitstring (n + 1))
    (ψ : Bitstring (n + 1) → ℝ) : ℝ :=
  ∑ b : Bitstring (n + 1), obsWeight b₀ b₁ b * xzProb (obsBasis b₀ b₁) ψ b

/-- Single-qubit factor identity for `|+⟩⟨+|` on qubit `0`. -/
private lemma single_qubit_plus_factor (x y : Bool) :
    ∑ b : Bool, (if b = false then (1 : ℝ) else 0) * (xzGate true b x * xzGate true b y) =
      1 / 2 := by
  have hinv : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases x <;> cases y <;> simp [xzGate] <;> ring_nf <;> linarith [hinv]

/-- Single-qubit factor identity for `|t⟩⟨t|` on a matching qubit (`Z` basis). -/
private lemma single_qubit_proj_factor (t x y : Bool) :
    ∑ b : Bool, (if b = t then (1 : ℝ) else 0) * (xzGate false b x * xzGate false b y) =
      if x = t ∧ y = t then 1 else 0 := by
  cases t <;> cases x <;> cases y <;> simp [xzGate]

/-- Single-qubit factor identity for Pauli `X` on a differing qubit (`X` basis). -/
private lemma single_qubit_pauliX_factor (x y : Bool) :
    ∑ b : Bool, (if b then (-1 : ℝ) else 1) * (xzGate true b x * xzGate true b y) =
      if x ≠ y then 1 else 0 := by
  have hinv : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases x <;> cases y <;> simp [xzGate] <;> ring_nf <;> linarith [hinv]

/-- Exact matrix-element expansion of the Appendix D.2 observable `O` (Eq. (D3)):
`⟨ψ | O | ψ⟩ = (1/2) ∑_{x,y} [∀ i ≠ 0, (b₀ i = b₁ i → x i = b₀ i ∧ y i = b₀ i) ∧
(b₀ i ≠ b₁ i → x i ≠ y i)] ψ x ψ y`. -/
theorem obsExpectation_eq_sum {n : ℕ} (b₀ b₁ : Bitstring (n + 1))
    (ψ : Bitstring (n + 1) → ℝ) :
    obsExpectation b₀ b₁ ψ =
      (1 / 2) * ∑ x : Bitstring (n + 1), ∑ y : Bitstring (n + 1),
        (∏ i : Fin n,
          if b₀ i.succ = b₁ i.succ then
            if x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
          else
            if x i.succ ≠ y i.succ then 1 else 0) * (ψ x * ψ y) := by
  unfold obsExpectation xzProb xzAmp obsWeight
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ x : Bitstring (n + 1), ∑ b : Bitstring (n + 1), ∑ y : Bitstring (n + 1),
        (∏ i : Fin (n + 1),
            if i = 0 then if b 0 = false then (1 : ℝ) else 0
            else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
            else if b i then -1 else 1) *
          ((∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (x i)) * ψ x *
            ((∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (y i)) * ψ y)) =
      ∑ x : Bitstring (n + 1), ∑ y : Bitstring (n + 1),
        (∑ b : Bitstring (n + 1),
          ∏ i : Fin (n + 1),
            ((if i = 0 then if b 0 = false then (1 : ℝ) else 0
              else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
              else if b i then -1 else 1) *
              (xzGate (obsBasis b₀ b₁ i) (b i) (x i) *
                xzGate (obsBasis b₀ b₁ i) (b i) (y i)))) * (ψ x * ψ y) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    have hprod :
        (∏ i : Fin (n + 1),
            if i = 0 then if b 0 = false then (1 : ℝ) else 0
            else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
            else if b i then -1 else 1) *
          ((∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (x i)) *
            (∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (y i))) =
        ∏ i : Fin (n + 1),
          ((if i = 0 then if b 0 = false then (1 : ℝ) else 0
            else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
            else if b i then -1 else 1) *
            (xzGate (obsBasis b₀ b₁ i) (b i) (x i) *
              xzGate (obsBasis b₀ b₁ i) (b i) (y i))) := by
      simp_rw [← Finset.prod_mul_distrib]
    calc
      (∏ i : Fin (n + 1),
          if i = 0 then if b 0 = false then (1 : ℝ) else 0
          else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
          else if b i then -1 else 1) *
        ((∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (x i)) * ψ x *
          ((∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (y i)) * ψ y))
          = ((∏ i : Fin (n + 1),
              if i = 0 then if b 0 = false then (1 : ℝ) else 0
              else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
              else if b i then -1 else 1) *
            ((∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (x i)) *
              (∏ i : Fin (n + 1), xzGate (obsBasis b₀ b₁ i) (b i) (y i)))) * (ψ x * ψ y) := by
        ring
      _ = _ := by rw [hprod]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hfactor :
      (∑ b : Bitstring (n + 1),
        ∏ i : Fin (n + 1),
          ((if i = 0 then if b 0 = false then (1 : ℝ) else 0
            else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
            else if b i then -1 else 1) *
            (xzGate (obsBasis b₀ b₁ i) (b i) (x i) *
              xzGate (obsBasis b₀ b₁ i) (b i) (y i)))) =
      (1 / 2) *
        ∏ i : Fin n,
          if b₀ i.succ = b₁ i.succ then
            if x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
          else
            if x i.succ ≠ y i.succ then 1 else 0 := by
    have hsplit :
        (∑ b : Bitstring (n + 1),
          ∏ i : Fin (n + 1),
            ((if i = 0 then if b 0 = false then (1 : ℝ) else 0
              else if b₀ i = b₁ i then if b i = b₀ i then 1 else 0
              else if b i then -1 else 1) *
              (xzGate (obsBasis b₀ b₁ i) (b i) (x i) *
                xzGate (obsBasis b₀ b₁ i) (b i) (y i)))) =
        ∏ i : Fin (n + 1),
          ∑ bi : Bool,
            ((if i = 0 then if bi = false then (1 : ℝ) else 0
              else if b₀ i = b₁ i then if bi = b₀ i then 1 else 0
              else if bi then -1 else 1) *
              (xzGate (obsBasis b₀ b₁ i) bi (x i) *
                xzGate (obsBasis b₀ b₁ i) bi (y i))) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    rw [hsplit, Fin.prod_univ_succ]
    congr 1
    · simp only [↓reduceIte, obsBasis]
      exact single_qubit_plus_factor (x 0) (y 0)
    · apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.succ_ne_zero, ↓reduceIte, obsBasis]
      by_cases heq : b₀ i.succ = b₁ i.succ
      · simp only [heq, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
        exact single_qubit_proj_factor (b₁ i.succ) (x i.succ) (y i.succ)
      · simp only [heq, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
        exact single_qubit_pauliX_factor (x i.succ) (y i.succ)
  rw [hfactor]
  ring

/-- Key support lemma (Eq. (D4) of Appendix D.2): if `(b₀, b₁)` minimizes Hamming distance among
all pairs with `b₀ 0 = false`, `b₁ 0 = true`, `ψ b₀ ≠ 0`, `ψ b₁ ≠ 0`, then any bitstring `x`
with `ψ x ≠ 0` that matches `b₀` and `b₁` on all coordinates where `b₀ i = b₁ i` must equal
either `b₀` or `b₁`. -/
theorem eq_b0_or_b1_of_min_hamming {n : ℕ} (ψ : Bitstring (n + 1) → ℝ)
    (b₀ b₁ : Bitstring (n + 1))
    (hb0_zero : b₀ 0 = false) (hb1_zero : b₁ 0 = true)
    (hb0_nz : ψ b₀ ≠ 0) (hb1_nz : ψ b₁ ≠ 0)
    (hmin : ∀ u v : Bitstring (n + 1),
      u 0 = false → v 0 = true → ψ u ≠ 0 → ψ v ≠ 0 →
      hammingDist b₀ b₁ ≤ hammingDist u v)
    (x : Bitstring (n + 1)) (hx_nz : ψ x ≠ 0)
    (hmatch : ∀ i : Fin n, b₀ i.succ = b₁ i.succ → x i.succ = b₀ i.succ) :
    x = b₀ ∨ x = b₁ := by
  by_cases hx0 : x 0 = false
  · left
    by_contra hne
    have hdiff_ex : ∃ j : Fin n, x j.succ ≠ b₀ j.succ := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      refine Fin.cases ?_ hall i
      rw [hx0, hb0_zero]
    rcases hdiff_ex with ⟨j, hj⟩
    have hlt : hammingDist x b₁ < hammingDist b₀ b₁ := by
      unfold hammingDist
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j.succ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro heq
          exact hj (hmatch j heq)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          have hne01 : b₀ j.succ ≠ b₁ j.succ := fun heq => hj (hmatch j heq)
          cases hx : x j.succ <;> cases hb0 : b₀ j.succ <;> cases hb1 : b₁ j.succ <;>
            simp_all
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine Fin.cases ?_ (fun k => ?_) i hi
        · simp [hb0_zero, hb1_zero]
        · intro hk heq
          apply hk
          rw [hmatch k heq, heq]
    exact absurd (hmin x b₁ hx0 hb1_zero hx_nz hb1_nz) (not_le.mpr hlt)
  · right
    have hx1 : x 0 = true := by cases h : x 0 <;> simp_all
    by_contra hne
    have hdiff_ex : ∃ j : Fin n, x j.succ ≠ b₁ j.succ := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      refine Fin.cases ?_ hall i
      rw [hx1, hb1_zero]
    rcases hdiff_ex with ⟨j, hj⟩
    have hlt : hammingDist b₀ x < hammingDist b₀ b₁ := by
      unfold hammingDist
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j.succ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro heq
          have := hmatch j heq
          rw [heq] at this
          exact hj this
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          have hne01 : b₀ j.succ ≠ b₁ j.succ := by
            intro heq
            have := hmatch j heq
            rw [heq] at this
            exact hj this
          cases hx : x j.succ <;> cases hb0 : b₀ j.succ <;> cases hb1 : b₁ j.succ <;>
            simp_all
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine Fin.cases ?_ (fun k => ?_) i hi
        · simp [hb0_zero, hb1_zero]
        · intro hk heq
          exact hk (hmatch k heq).symm
    exact absurd (hmin b₀ x hb0_zero hx1 hb0_nz hx_nz) (not_le.mpr hlt)

/-- Exact Appendix D.2 expectation value when `d(b₀, b₁) = 1`:
`⟨ψ | O | ψ⟩ = (1/2) (ψ b₀ + ψ b₁)²`. -/
theorem obsExpectation_dist_one {n : ℕ} (ψ : Bitstring (n + 1) → ℝ)
    (b₀ b₁ : Bitstring (n + 1))
    (hb0_zero : b₀ 0 = false) (hb1_zero : b₁ 0 = true)
    (hall_eq : ∀ i : Fin n, b₀ i.succ = b₁ i.succ) :
    obsExpectation b₀ b₁ ψ = (1 / 2) * (ψ b₀ + ψ b₁) ^ 2 := by
  rw [obsExpectation_eq_sum]
  have hbne : b₀ ≠ b₁ := by
    intro h
    have := congrArg (fun f => f 0) h
    rw [hb0_zero, hb1_zero] at this
    exact Bool.false_ne_true this
  have hprod : ∀ x y : Bitstring (n + 1),
      (∏ i : Fin n,
        if b₀ i.succ = b₁ i.succ then
          if x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
        else
          if x i.succ ≠ y i.succ then 1 else 0) =
      if (x = b₀ ∨ x = b₁) ∧ (y = b₀ ∨ y = b₁) then 1 else 0 := by
    intro x y
    have hiff : (∀ i : Fin n, x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ) ↔
        (x = b₀ ∨ x = b₁) ∧ (y = b₀ ∨ y = b₁) := by
      constructor
      · intro h
        constructor
        · cases hx : x 0
          · left; funext i; refine Fin.cases ?_ (fun k => (h k).1) i; rw [hx, hb0_zero]
          · right; funext i; refine Fin.cases ?_ (fun k => ?_) i
            · rw [hx, hb1_zero]
            · rw [(h k).1, hall_eq k]
        · cases hy : y 0
          · left; funext i; refine Fin.cases ?_ (fun k => (h k).2) i; rw [hy, hb0_zero]
          · right; funext i; refine Fin.cases ?_ (fun k => ?_) i
            · rw [hy, hb1_zero]
            · rw [(h k).2, hall_eq k]
      · rintro ⟨hx | hx, hy | hy⟩ i <;> subst hx <;> subst hy <;> simp [hall_eq]
    by_cases hc : (x = b₀ ∨ x = b₁) ∧ (y = b₀ ∨ y = b₁)
    · rw [ite_eq_left hc]
      apply Finset.prod_eq_one
      intro i _
      rw [ite_eq_left (hall_eq i), ite_eq_left (hiff.mpr hc i)]
    · rw [ite_eq_right hc]
      have hnex : ∃ i : Fin n, ¬(x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ) := by
        by_contra hall
        push Not at hall
        exact hc (hiff.mp hall)
      rcases hnex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_left (hall_eq i), ite_eq_right hi])
  simp_rw [hprod]
  have hsum :
      ∑ x : Bitstring (n + 1), ∑ y : Bitstring (n + 1),
        (if (x = b₀ ∨ x = b₁) ∧ (y = b₀ ∨ y = b₁) then (1 : ℝ) else 0) * (ψ x * ψ y) =
      (ψ b₀ + ψ b₁) ^ 2 := by
    have hinner : ∀ x : Bitstring (n + 1),
        ∑ y : Bitstring (n + 1),
          (if (x = b₀ ∨ x = b₁) ∧ (y = b₀ ∨ y = b₁) then (1 : ℝ) else 0) * (ψ x * ψ y) =
        if x = b₀ ∨ x = b₁ then ψ x * (ψ b₀ + ψ b₁) else 0 := by
      intro x
      by_cases hx : x = b₀ ∨ x = b₁
      · rw [ite_eq_left hx]
        trans ∑ y ∈ ({b₀, b₁} : Finset (Bitstring (n + 1))), ψ x * ψ y
        · rw [← Finset.sum_subset (Finset.subset_univ ({b₀, b₁} : Finset _))]
          · apply Finset.sum_congr rfl
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [ite_eq_left ⟨hx, hy⟩, one_mul]
          · intro y _ hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [ite_eq_right (fun h => hy h.2), zero_mul]
        · rw [Finset.sum_pair hbne]; ring
      · rw [ite_eq_right hx]
        apply Finset.sum_eq_zero
        intro y _
        rw [ite_eq_right (fun h => hx h.1), zero_mul]
    simp_rw [hinner]
    trans ∑ x ∈ ({b₀, b₁} : Finset (Bitstring (n + 1))), ψ x * (ψ b₀ + ψ b₁)
    · rw [← Finset.sum_subset (Finset.subset_univ ({b₀, b₁} : Finset _))]
      · apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [ite_eq_left hx]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [ite_eq_right hx]
    · rw [Finset.sum_pair hbne]; ring
  rw [hsum]

/-- Exact Appendix D.2 expectation value when `d(b₀, b₁) > 1` for a minimum-Hamming pair:
`⟨ψ | O | ψ⟩ = ψ b₀ * ψ b₁`. -/
theorem obsExpectation_dist_gt_one {n : ℕ} (ψ : Bitstring (n + 1) → ℝ)
    (b₀ b₁ : Bitstring (n + 1))
    (hb0_zero : b₀ 0 = false) (hb1_zero : b₁ 0 = true)
    (hb0_nz : ψ b₀ ≠ 0) (hb1_nz : ψ b₁ ≠ 0)
    (hmin : ∀ u v : Bitstring (n + 1),
      u 0 = false → v 0 = true → ψ u ≠ 0 → ψ v ≠ 0 →
      hammingDist b₀ b₁ ≤ hammingDist u v)
    (hdiff : ∃ j : Fin n, b₀ j.succ ≠ b₁ j.succ) :
    obsExpectation b₀ b₁ ψ = ψ b₀ * ψ b₁ := by
  rw [obsExpectation_eq_sum]
  have hbne : b₀ ≠ b₁ := by
    intro h
    have := congrArg (fun f => f 0) h
    rw [hb0_zero, hb1_zero] at this
    exact Bool.false_ne_true this
  have hterm : ∀ x y : Bitstring (n + 1),
      (∏ i : Fin n,
        if b₀ i.succ = b₁ i.succ then
          if x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
        else
          if x i.succ ≠ y i.succ then 1 else 0) * (ψ x * ψ y) =
      if (x = b₀ ∧ y = b₁) ∨ (x = b₁ ∧ y = b₀) then ψ b₀ * ψ b₁ else 0 := by
    intro x y
    by_cases hpair : (x = b₀ ∧ y = b₁) ∨ (x = b₁ ∧ y = b₀)
    · simp only [hpair, ↓reduceIte]
      have hp1 :
          (∏ i : Fin n,
            if b₀ i.succ = b₁ i.succ then
              if x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
            else
              if x i.succ ≠ y i.succ then 1 else 0) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
          by_cases heq : b₀ i.succ = b₁ i.succ
          · simp [heq]
          · simp [heq]
        · rw [hx, hy]
          by_cases heq : b₀ i.succ = b₁ i.succ
          · simp [heq]
          · simp [heq, Ne.symm heq]
      rw [hp1, one_mul]
      rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
      · rw [hx, hy]; ring
    · simp only [hpair, ↓reduceIte]
      by_cases hnz : ψ x ≠ 0 ∧ ψ y ≠ 0
      · by_cases hmx : ∀ i : Fin n, b₀ i.succ = b₁ i.succ → x i.succ = b₀ i.succ
        · by_cases hmy : ∀ i : Fin n, b₀ i.succ = b₁ i.succ → y i.succ = b₀ i.succ
          · have hx := eq_b0_or_b1_of_min_hamming ψ b₀ b₁ hb0_zero hb1_zero hb0_nz hb1_nz hmin x hnz.1 hmx
            have hy := eq_b0_or_b1_of_min_hamming ψ b₀ b₁ hb0_zero hb1_zero hb0_nz hb1_nz hmin y hnz.2 hmy
            rcases hdiff with ⟨j, hj⟩
            have hxy_eq : x = y := by
              rcases hx with hx | hx <;> rcases hy with hy | hy
              · rw [hx, hy]
              · exact absurd (Or.inl ⟨hx, hy⟩) hpair
              · exact absurd (Or.inr ⟨hx, hy⟩) hpair
              · rw [hx, hy]
            rw [hxy_eq]
            have hp0 : (∏ i : Fin n,
                if b₀ i.succ = b₁ i.succ then
                  if y i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
                else
                  if y i.succ ≠ y i.succ then 1 else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
            rw [hp0, zero_mul]
          · push Not at hmy
            rcases hmy with ⟨j, heq, hne⟩
            have hp0 : (∏ i : Fin n,
                if b₀ i.succ = b₁ i.succ then
                  if x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
                else
                  if x i.succ ≠ y i.succ then 1 else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j)
                (by rw [heq] at hne; simp [heq, hne])
            rw [hp0, zero_mul]
        · push Not at hmx
          rcases hmx with ⟨j, heq, hne⟩
          have hp0 : (∏ i : Fin n,
              if b₀ i.succ = b₁ i.succ then
                if x i.succ = b₀ i.succ ∧ y i.succ = b₀ i.succ then (1 : ℝ) else 0
              else
                if x i.succ ≠ y i.succ then 1 else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j)
              (by rw [heq] at hne; simp [heq, hne])
          rw [hp0, zero_mul]
      · have hzero : ψ x * ψ y = 0 := by
          by_cases hx : ψ x = 0
          · simp [hx]
          · have hy : ψ y = 0 := by
              by_contra hy; exact hnz ⟨hx, hy⟩
            simp [hy]
        rw [hzero, mul_zero]
  simp_rw [hterm]
  have hinner : ∀ x : Bitstring (n + 1),
      ∑ y : Bitstring (n + 1),
        (if (x = b₀ ∧ y = b₁) ∨ (x = b₁ ∧ y = b₀) then ψ b₀ * ψ b₁ else 0) =
      if x = b₀ ∨ x = b₁ then ψ b₀ * ψ b₁ else 0 := by
    intro x
    by_cases hx0 : x = b₀
    · rw [hx0]
      simp only [true_or, ↓reduceIte]
      trans ∑ y : Bitstring (n + 1), if y = b₁ then ψ b₀ * ψ b₁ else 0
      · apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y = b₁
        · rw [hy]; simp
        · simp [hy, hbne]
      · simp
    · by_cases hx1 : x = b₁
      · rw [hx1]
        simp only [or_true, ↓reduceIte]
        trans ∑ y : Bitstring (n + 1), if y = b₀ then ψ b₀ * ψ b₁ else 0
        · apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y = b₀
          · rw [hy]; simp
          · simp [hy, Ne.symm hbne]
        · simp
      · have hnot : ¬(x = b₀ ∨ x = b₁) := not_or.mpr ⟨hx0, hx1⟩
        simp only [hnot, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro y _
        have hnot2 : ¬((x = b₀ ∧ y = b₁) ∨ (x = b₁ ∧ y = b₀)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hx0 h
          · exact hx1 h
        simp [hnot2]
  simp_rw [hinner]
  trans (1 / 2) * ∑ x ∈ ({b₀, b₁} : Finset (Bitstring (n + 1))), ψ b₀ * ψ b₁
  · congr 1
    rw [← Finset.sum_subset (Finset.subset_univ ({b₀, b₁} : Finset _))]
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp [hx]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp [hx]
  · rw [Finset.sum_pair hbne]; ring

/-- Erratum `e006` (Appendix D.2, PDF p. 39, `d(b₀, b₁) = 1` prose):
the prose states `⟨ψ|O|ψ⟩ = |c_{b₀} + c_{b₁}|²`, omitting the factor `1/2` from
`O_k = |+⟩⟨+|`. On the 1-qubit state `|+⟩ = (|0⟩ + |1⟩)/√2` (`d(0, 1) = 1`),
`⟨+|O|+⟩ = 1 = (1/2) (c_0 + c_1)² ≠ 2 = (c_0 + c_1)²`. -/
theorem erratum_e006_d1_expectation_half_factor :
    let ψ : Bitstring 1 → ℝ := fun _ => 1 / Real.sqrt 2
    let b₀ : Bitstring 1 := fun _ => false
    let b₁ : Bitstring 1 := fun _ => true
    hammingDist b₀ b₁ = 1 ∧
      obsExpectation b₀ b₁ ψ = 1 ∧
      obsExpectation b₀ b₁ ψ = (1 / 2) * (ψ b₀ + ψ b₁) ^ 2 ∧
      obsExpectation b₀ b₁ ψ ≠ (ψ b₀ + ψ b₁) ^ 2 := by
  intro ψ b₀ b₁
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_sq : (ψ b₀ + ψ b₁) ^ 2 = 2 := by
    change (1 / Real.sqrt 2 + 1 / Real.sqrt 2) ^ 2 = 2
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hpos]
    nlinarith [hsq]
  have hexp : obsExpectation b₀ b₁ ψ = (1 / 2) * (ψ b₀ + ψ b₁) ^ 2 :=
    obsExpectation_dist_one ψ b₀ b₁ rfl rfl (fun i => Fin.elim0 i)
  refine ⟨?_, ?_, hexp, ?_⟩
  · unfold hammingDist
    have hfilt : (Finset.univ.filter (fun i : Fin 1 => b₀ i ≠ b₁ i)) = Finset.univ := by
      ext i; fin_cases i; simp [b₀, b₁]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · rw [hexp, hsum_sq]; norm_num
  · rw [hexp, hsum_sq]; norm_num

/-- **Appendix D.2, Lemma 5 (full `n`-qubit induction)**:
for every `n : ℕ` and any two `n`-qubit real state vectors `c, d : Bitstring n → ℝ`,
identical random-XZ measurement probabilities determine the vector up to a global sign. -/
theorem lemma5_real_xz_unique_up_to_sign :
    ∀ (n : ℕ) (c d : Bitstring n → ℝ),
      (∀ (a : XZBasis n) (b : Bitstring n), xzProb a c b = xzProb a d b) →
      c = d ∨ c = -d := by
  intro n
  induction n with
  | zero =>
    intro c d hprob
    have hsq : (c Fin.elim0) ^ 2 = (d Fin.elim0) ^ 2 := by
      simpa [xzProb_allZ] using hprob (allZBasis 0) Fin.elim0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left; funext x; rw [Subsingleton.elim x Fin.elim0]; exact h
    · right; funext x; rw [Subsingleton.elim x Fin.elim0]; exact h
  | succ n ih =>
    intro c d hprob
    have hsq_all : ∀ x : Bitstring (n + 1), (c x) ^ 2 = (d x) ^ 2 := fun x => by
      simpa [xzProb_allZ] using hprob (allZBasis (n + 1)) x
    have hnz_iff : ∀ x : Bitstring (n + 1), c x ≠ 0 ↔ d x ≠ 0 := fun x => by
      constructor <;> intro h h0
      · apply h; have := hsq_all x; rw [h0] at this; nlinarith
      · apply h; have := hsq_all x; rw [h0] at this; nlinarith
    have hslice : ∀ bit : Bool, sliceZero c bit = sliceZero d bit ∨
        sliceZero c bit = -sliceZero d bit := fun bit => by
      apply ih (sliceZero c bit) (sliceZero d bit)
      intro a' b'
      simpa [xzProb_cons_Z] using hprob (Fin.cons false a') (Fin.cons bit b')
    rcases hslice false with h0 | h0 <;> rcases hslice true with h1 | h1
    · left
      funext x
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [hx]
      cases hbit : x 0
      · exact congrFun h0 (Fin.tail x)
      · exact congrFun h1 (Fin.tail x)
    · -- slice 0 agrees, slice 1 is negated: either one slice vanishes or cross observable forces contradiction
      by_cases h0_zero : ∀ b' : Bitstring n, c (Fin.cons false b') = 0
      · right
        funext x
        have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        rw [hx]
        cases hbit : x 0
        · have hc0 := h0_zero (Fin.tail x)
          have hd0 : d (Fin.cons false (Fin.tail x)) = 0 := by
            have := congrFun h0 (Fin.tail x)
            simpa [sliceZero, hc0] using this.symm
          simp [hc0, hd0]
        · exact congrFun h1 (Fin.tail x)
      · by_cases h1_zero : ∀ b' : Bitstring n, c (Fin.cons true b') = 0
        · left
          funext x
          have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
          rw [hx]
          cases hbit : x 0
          · exact congrFun h0 (Fin.tail x)
          · have hc1 := h1_zero (Fin.tail x)
            have hd1 : d (Fin.cons true (Fin.tail x)) = 0 := by
              have := congrFun h1 (Fin.tail x)
              simpa [sliceZero, hc1] using this.symm
            simp [hc1, hd1]
        · exfalso
          push Not at h0_zero h1_zero
          rcases h0_zero with ⟨u₀, hu₀⟩
          rcases h1_zero with ⟨v₀, hv₀⟩
          let pairs : Finset (Bitstring (n + 1) × Bitstring (n + 1)) :=
            Finset.univ.filter (fun p =>
              p.1 0 = false ∧ p.2 0 = true ∧ c p.1 ≠ 0 ∧ c p.2 ≠ 0)
          have hne : pairs.Nonempty := ⟨(Fin.cons false u₀, Fin.cons true v₀), by
            simp [pairs, hu₀, hv₀]⟩
          obtain ⟨⟨b₀, b₁⟩, hmem, hmin_raw⟩ :=
            pairs.exists_min_image (fun p => hammingDist p.1 p.2) hne
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨hb0_zero, hb1_zero, hb0_nz, hb1_nz⟩
          have hmin_c : ∀ u v : Bitstring (n + 1),
              u 0 = false → v 0 = true → c u ≠ 0 → c v ≠ 0 →
              hammingDist b₀ b₁ ≤ hammingDist u v := fun u v hu hv hcu hcv =>
            hmin_raw (u, v) (by simp [pairs, hu, hv, hcu, hcv])
          have hmin_d : ∀ u v : Bitstring (n + 1),
              u 0 = false → v 0 = true → d u ≠ 0 → d v ≠ 0 →
              hammingDist b₀ b₁ ≤ hammingDist u v := fun u v hu hv hdu hdv =>
            hmin_c u v hu hv ((hnz_iff u).mpr hdu) ((hnz_iff v).mpr hdv)
          have hobs_eq : obsExpectation b₀ b₁ c = obsExpectation b₀ b₁ d := by
            unfold obsExpectation
            apply Finset.sum_congr rfl
            intro b _
            rw [hprob]
          have hcb0 : c b₀ = d b₀ := by
            have := congrFun h0 (Fin.tail b₀)
            have hb0_eq : Fin.cons false (Fin.tail b₀) = b₀ := by
              rw [← hb0_zero, Fin.cons_self_tail]
            simpa [sliceZero, hb0_eq] using this
          have hcb1 : c b₁ = -d b₁ := by
            have := congrFun h1 (Fin.tail b₁)
            have hb1_eq : Fin.cons true (Fin.tail b₁) = b₁ := by
              rw [← hb1_zero, Fin.cons_self_tail]
            simpa [sliceZero, hb1_eq] using this
          have hprod_eq : c b₀ * c b₁ = d b₀ * d b₁ := by
            by_cases hall_eq : ∀ i : Fin n, b₀ i.succ = b₁ i.succ
            · rw [obsExpectation_dist_one c b₀ b₁ hb0_zero hb1_zero hall_eq,
                obsExpectation_dist_one d b₀ b₁ hb0_zero hb1_zero hall_eq] at hobs_eq
              nlinarith [hsq_all b₀, hsq_all b₁]
            · push Not at hall_eq
              rw [obsExpectation_dist_gt_one c b₀ b₁ hb0_zero hb1_zero hb0_nz hb1_nz hmin_c hall_eq,
                obsExpectation_dist_gt_one d b₀ b₁ hb0_zero hb1_zero
                  ((hnz_iff b₀).mp hb0_nz) ((hnz_iff b₁).mp hb1_nz) hmin_d hall_eq] at hobs_eq
              exact hobs_eq
          have hprod_zero : d b₀ * d b₁ = 0 := by
            rw [hcb0, hcb1] at hprod_eq
            linarith
          rcases mul_eq_zero.mp hprod_zero with hd0 | hd1
          · exact (hnz_iff b₀).mp hb0_nz hd0
          · exact (hnz_iff b₁).mp hb1_nz hd1
    · -- slice 0 is negated, slice 1 agrees: symmetric by swapping `d` with `-d`
      by_cases h0_zero : ∀ b' : Bitstring n, c (Fin.cons false b') = 0
      · left
        funext x
        have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        rw [hx]
        cases hbit : x 0
        · have hc0 := h0_zero (Fin.tail x)
          have hd0 : d (Fin.cons false (Fin.tail x)) = 0 := by
            have := congrFun h0 (Fin.tail x)
            simpa [sliceZero, hc0] using this.symm
          simp [hc0, hd0]
        · exact congrFun h1 (Fin.tail x)
      · by_cases h1_zero : ∀ b' : Bitstring n, c (Fin.cons true b') = 0
        · right
          funext x
          have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
          rw [hx]
          cases hbit : x 0
          · exact congrFun h0 (Fin.tail x)
          · have hc1 := h1_zero (Fin.tail x)
            have hd1 : d (Fin.cons true (Fin.tail x)) = 0 := by
              have := congrFun h1 (Fin.tail x)
              simpa [sliceZero, hc1] using this.symm
            simp [hc1, hd1]
        · exfalso
          push Not at h0_zero h1_zero
          rcases h0_zero with ⟨u₀, hu₀⟩
          rcases h1_zero with ⟨v₀, hv₀⟩
          let pairs : Finset (Bitstring (n + 1) × Bitstring (n + 1)) :=
            Finset.univ.filter (fun p =>
              p.1 0 = false ∧ p.2 0 = true ∧ c p.1 ≠ 0 ∧ c p.2 ≠ 0)
          have hne : pairs.Nonempty := ⟨(Fin.cons false u₀, Fin.cons true v₀), by
            simp [pairs, hu₀, hv₀]⟩
          obtain ⟨⟨b₀, b₁⟩, hmem, hmin_raw⟩ :=
            pairs.exists_min_image (fun p => hammingDist p.1 p.2) hne
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨hb0_zero, hb1_zero, hb0_nz, hb1_nz⟩
          have hmin_c : ∀ u v : Bitstring (n + 1),
              u 0 = false → v 0 = true → c u ≠ 0 → c v ≠ 0 →
              hammingDist b₀ b₁ ≤ hammingDist u v := fun u v hu hv hcu hcv =>
            hmin_raw (u, v) (by simp [pairs, hu, hv, hcu, hcv])
          have hmin_d : ∀ u v : Bitstring (n + 1),
              u 0 = false → v 0 = true → d u ≠ 0 → d v ≠ 0 →
              hammingDist b₀ b₁ ≤ hammingDist u v := fun u v hu hv hdu hdv =>
            hmin_c u v hu hv ((hnz_iff u).mpr hdu) ((hnz_iff v).mpr hdv)
          have hobs_eq : obsExpectation b₀ b₁ c = obsExpectation b₀ b₁ d := by
            unfold obsExpectation
            apply Finset.sum_congr rfl
            intro b _
            rw [hprob]
          have hcb0 : c b₀ = -d b₀ := by
            have := congrFun h0 (Fin.tail b₀)
            have hb0_eq : Fin.cons false (Fin.tail b₀) = b₀ := by
              rw [← hb0_zero, Fin.cons_self_tail]
            simpa [sliceZero, hb0_eq] using this
          have hcb1 : c b₁ = d b₁ := by
            have := congrFun h1 (Fin.tail b₁)
            have hb1_eq : Fin.cons true (Fin.tail b₁) = b₁ := by
              rw [← hb1_zero, Fin.cons_self_tail]
            simpa [sliceZero, hb1_eq] using this
          have hprod_eq : c b₀ * c b₁ = d b₀ * d b₁ := by
            by_cases hall_eq : ∀ i : Fin n, b₀ i.succ = b₁ i.succ
            · rw [obsExpectation_dist_one c b₀ b₁ hb0_zero hb1_zero hall_eq,
                obsExpectation_dist_one d b₀ b₁ hb0_zero hb1_zero hall_eq] at hobs_eq
              nlinarith [hsq_all b₀, hsq_all b₁]
            · push Not at hall_eq
              rw [obsExpectation_dist_gt_one c b₀ b₁ hb0_zero hb1_zero hb0_nz hb1_nz hmin_c hall_eq,
                obsExpectation_dist_gt_one d b₀ b₁ hb0_zero hb1_zero
                  ((hnz_iff b₀).mp hb0_nz) ((hnz_iff b₁).mp hb1_nz) hmin_d hall_eq] at hobs_eq
              exact hobs_eq
          have hprod_zero : d b₀ * d b₁ = 0 := by
            rw [hcb0, hcb1] at hprod_eq
            linarith
          rcases mul_eq_zero.mp hprod_zero with hd0 | hd1
          · exact (hnz_iff b₀).mp hb0_nz hd0
          · exact (hnz_iff b₁).mp hb1_nz hd1
    · right
      funext x
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [hx]
      cases hbit : x 0
      · exact congrFun h0 (Fin.tail x)
      · exact congrFun h1 (Fin.tail x)

/-- Equality of real pure-state density matrices `|ψ⟩⟨ψ| = |ϕ⟩⟨ϕ|` is equivalent to
equality of state vectors up to a global sign. -/
theorem realOuterProd_eq_iff {n : ℕ} (ψ ϕ : Bitstring n → ℝ) :
    realOuterProd ψ = realOuterProd ϕ ↔ ψ = ϕ ∨ ψ = -ϕ := by
  constructor
  · intro h
    by_cases hzero : ∀ x : Bitstring n, ψ x = 0
    · left
      funext x
      have hxx : ψ x * ψ x = ϕ x * ϕ x := by
        simpa [realOuterProd] using congrArg (fun M => M x x) h
      rw [hzero x] at hxx
      have hfx : ϕ x = 0 := by nlinarith
      rw [hzero x, hfx]
    · push Not at hzero
      rcases hzero with ⟨x₀, hx₀⟩
      have hsq : ψ x₀ ^ 2 = ϕ x₀ ^ 2 := by
        have := congrArg (fun M => M x₀ x₀) h
        simpa [realOuterProd, sq] using this
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hs | hs
      · left
        funext x
        have hxy : ψ x₀ * ψ x = ϕ x₀ * ϕ x := by
          simpa [realOuterProd] using congrArg (fun M => M x₀ x) h
        rw [hs] at hxy
        have hfx₀ : ϕ x₀ ≠ 0 := by rw [← hs]; exact hx₀
        exact mul_left_cancel₀ hfx₀ hxy
      · right
        funext x
        have hxy : ψ x₀ * ψ x = ϕ x₀ * ϕ x := by
          simpa [realOuterProd] using congrArg (fun M => M x₀ x) h
        rw [hs] at hxy
        have hfx₀ : ϕ x₀ ≠ 0 := by
          intro h0; apply hx₀; rw [hs, h0, neg_zero]
        have hneg : ϕ x₀ * ψ x = ϕ x₀ * (-ϕ x) := by linarith
        exact mul_left_cancel₀ hfx₀ hneg
  · rintro (rfl | rfl)
    · rfl
    · ext x y; simp [realOuterProd]

/-- **Section III / Appendix D.2, Theorem 1 (Tomographic completeness of random-XZ
measurements on real pure states)**: for any two distinct `n`-qubit real pure states
`|ψ⟩⟨ψ| ≠ |ϕ⟩⟨ϕ|`, there exist a basis choice `a ∈ {Z, X}^n` and an outcome bitstring `b`
whose Born-rule outcome probabilities differ (`xzProb a ψ b ≠ xzProb a ϕ b`). -/
theorem theorem1_random_xz_tomographically_complete {n : ℕ}
    (ψ ϕ : Bitstring n → ℝ) (hne : realOuterProd ψ ≠ realOuterProd ϕ) :
    ∃ (a : XZBasis n) (b : Bitstring n), xzProb a ψ b ≠ xzProb a ϕ b := by
  by_contra hall
  push Not at hall
  exact hne ((realOuterProd_eq_iff ψ ϕ).mpr (lemma5_real_xz_unique_up_to_sign n ψ ϕ hall))

/-- Equivalent characterization of Theorem 1 via joint random-XZ distributions:
two real pure states define the same density matrix iff their joint random-XZ
sampling distributions `D[(U_a, b), ·]` coincide. -/
theorem theorem1_joint_dist_identifies_real_pure_state {n : ℕ} (ψ ϕ : Bitstring n → ℝ) :
    realOuterProd ψ = realOuterProd ϕ ↔
      ∀ (a : XZBasis n) (b : Bitstring n), xzJointProb ψ a b = xzJointProb ϕ a b := by
  constructor
  · intro h a b
    rcases (realOuterProd_eq_iff ψ ϕ).mp h with rfl | rfl
    · rfl
    · unfold xzJointProb xzProb xzAmp
      have hneg : ∀ x : Bitstring n,
          (∏ i : Fin n, xzGate (a i) (b i) (x i)) * (-ϕ) x =
            -((∏ i : Fin n, xzGate (a i) (b i) (x i)) * ϕ x) := fun x => by
        simp [Pi.neg_apply]
      simp_rw [hneg, Finset.sum_neg_distrib, neg_sq]
  · intro h
    have hprob : ∀ a b, xzProb a ψ b = xzProb a ϕ b := by
      intro a b
      have h1 := h a b
      unfold xzJointProb at h1
      have hpos : (1 / (2 : ℝ) ^ n) ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos h1
    exact (realOuterProd_eq_iff ψ ϕ).mpr (lemma5_real_xz_unique_up_to_sign n ψ ϕ hprob)

end Qatlib.Papers.TensorXZ25.RandomXZCompleteness
