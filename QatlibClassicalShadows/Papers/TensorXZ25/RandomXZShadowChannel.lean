/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibClassicalShadows.Papers.TensorXZ25.RandomXZCompleteness

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Random-XZ classical shadow channel, visible space, and shadow norm

This module formalizes Appendix C (Proposition 2, Corollary 3, Corollary 4,
and Eqs. (C3), (C6), (C9)–(C13)) of [TensorXZ25] (`arXiv:2406.00193v4`) for
an arbitrary number of qubits `n : ℕ`.

We establish:

1. Exact Hilbert–Schmidt orthonormality and completeness of the `n`-qubit
   normalized Pauli basis (`nNormPauliMat_trace_mul`, `nPauli_expansion`).
2. **Proposition 2** (`proposition2_channelXZ_eigen`, `proposition2_channelXZ_spectral`,
   `channelXZ1_eq_C11`, `channelXZ1Pinv_eq_C3`, `proposition2_snapshot_unbiased`):
   the random-XZ measurement channel `M_XZ` is diagonal in the Pauli basis with
   eigenvalues `2^{-k(P)}` on `Pauli_{I,X,Z}(n)` and `0` on strings containing `Y`,
   factorizes into single-site channels `M_XZ^{(1)}`, and its Moore–Penrose
   pseudoinverse produces the single-shot classical shadow
   `ρ̂₁ = ⊗_i (2 U^{a_i†} |b_i⟩⟨b_i| U^{a_i} - I/2)` unbiasedly recovering the
   projected state `ρ_XZ`.
3. **Corollary 4** (`corollary4_visible_space_eq_span`, `corollary4_invisible_space_eq_span`,
   `corollary4_visible_invisible_orthog`): `VisibleSpace(U_XZ) = range M_XZ` is
   spanned by `Pauli_{I,X,Z}(n)` and is Hilbert–Schmidt orthogonal to
   `InvisibleSpace(U_XZ) = ker M_XZ`.
4. **Corollary 3 & Erratum `e005`** (`corollary3_shadow_second_moment_unnormalized`,
   `corollary3_shadow_second_moment_hs_normalized`, `corollary3_non_xz_invisible`,
   `erratum_e005_hs_normalized_shadow_norm_counterexample`): the exact random-XZ
   shadow norm squared is `2^{k(P)}` for *unnormalized* Pauli strings
   `σ ∈ {I, X, Z}^{⊗ n}` (`σ² = I`), whereas for the *Hilbert–Schmidt normalized*
   Pauli strings `P = σ / 2^{n/2}` (`tr(P P†) = 1`) explicitly specified in
   Corollary 3 Eq. (C9), the exact shadow norm squared is `2^{k(P) - n}` (refuting
   Eq. (C9) already at `n = 1`, `P = X / √2`, where `‖P‖²_shadow = 1 ≠ 2`).

## References

* [Teng, Samajdar, Van Kirk, Wilde, Sachdev, Eisert, Sweke and Najafi, 2025][TensorXZ25]
  ([arXiv:2406.00193v4](https://arxiv.org/abs/2406.00193v4))
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

namespace Qatlib.Papers.TensorXZ25.RandomXZShadowChannel

open Matrix
open Qatlib.Papers.TensorXZ25.RandomXZCompleteness

/-- Single-qubit Pauli labels `I, X, Y, Z`. -/
inductive Pauli1 : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := by
    intro p
    cases p <;> simp

/-- `n`-qubit Pauli strings. -/
abbrev PauliStr (n : ℕ) := Fin n → Pauli1

/-- Predicate selecting `Pauli_{I,X,Z}(n)`: Pauli strings with no single-site `Y`. -/
def isXZPauli {n : ℕ} (P : PauliStr n) : Prop :=
  ∀ i : Fin n, P i ≠ Pauli1.Y

instance {n : ℕ} : DecidablePred (@isXZPauli n) :=
  fun _ => Fintype.decidableForallFintype

/-- Locality (weight) `k(P)`: number of non-identity single-site factors in `P`. -/
def pauliWeight {n : ℕ} (P : PauliStr n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => P i ≠ Pauli1.I)).card

/-- Standard `2 × 2` unnormalized complex Pauli matrices (`σ² = I`, `Tr(σ²) = 2`). -/
def pauliMat : Pauli1 → Matrix Bool Bool ℂ
  | .I => Matrix.of fun r c => if r = c then 1 else 0
  | .X => Matrix.of fun r c => if r ≠ c then 1 else 0
  | .Y => Matrix.of fun r c =>
      if r = false ∧ c = true then -Complex.I
      else if r = true ∧ c = false then Complex.I
      else 0
  | .Z => Matrix.of fun r c =>
      if r = false ∧ c = false then 1
      else if r = true ∧ c = true then -1
      else 0

/-- Hilbert–Schmidt normalized single-qubit Pauli matrices (`Tr(P P†) = 1`). -/
noncomputable def normPauli1 (p : Pauli1) : Matrix Bool Bool ℂ :=
  ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • pauliMat p

/-- Single-qubit `Z`/`X` measurement rank-1 projector `U_a† |b⟩⟨b| U_a`. -/
noncomputable def xzProj1 (a b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun r c => ((xzGate a b r : ℝ) : ℂ) * ((xzGate a b c : ℝ) : ℂ)

/-- Tensor-product `n`-qubit matrix formed from `n` single-qubit `2 × 2` matrices. -/
def kronMat {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  Matrix.of fun r c => ∏ i : Fin n, M i (r i) (c i)

/-- Unnormalized `n`-qubit Pauli string matrix `σ_P ∈ {I, X, Y, Z}^{⊗ n}` (`Tr(σ_P²) = 2^n`). -/
def nPauliMat {n : ℕ} (P : PauliStr n) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  kronMat (fun i => pauliMat (P i))

/-- Hilbert–Schmidt normalized `n`-qubit Pauli string matrix `P = σ_P / 2^{n/2}` (`Tr(P P†) = 1`). -/
noncomputable def nNormPauliMat {n : ℕ} (P : PauliStr n) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  kronMat (fun i => normPauli1 (P i))

/-- `n`-qubit random-XZ measurement projector `U_a† |b⟩⟨b| U_a`. -/
noncomputable def nXZProj {n : ℕ} (a : XZBasis n) (b : Bitstring n) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  kronMat (fun i => xzProj1 (a i) (b i))

/-- Single-qubit random-XZ measurement channel `M_XZ^{(1)}(B)`. -/
noncomputable def channelXZ1 (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool, Matrix.trace (xzProj1 a b * B) • xzProj1 a b

/-- Single-qubit Moore–Penrose pseudoinverse `M_XZ^{-1(1)}(B)` from Eq. (C13). -/
noncomputable def channelXZ1Pinv (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  Matrix.trace (B * pauliMat .X) • pauliMat .X +
    Matrix.trace (B * pauliMat .Z) • pauliMat .Z +
    (1 / 2 : ℂ) • (Matrix.trace B • pauliMat .I)

/-- Single-qubit orthogonal projection onto `VisibleSpace(U_XZ^{(1)}) = span{I, X, Z}`. -/
noncomputable def projXZ1 (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (Matrix.trace (B * pauliMat .X) • pauliMat .X +
    Matrix.trace (B * pauliMat .Z) • pauliMat .Z +
    Matrix.trace B • pauliMat .I)

/-- Single-qubit classical shadow snapshot `2 U_a† |b⟩⟨b| U_a - I/2` (Eq. (C3)). -/
noncomputable def snapshot1 (a b : Bool) : Matrix Bool Bool ℂ :=
  (2 : ℂ) • xzProj1 a b - (1 / 2 : ℂ) • pauliMat .I

/-- `n`-qubit random-XZ classical shadow measurement channel `M_XZ(A)`. -/
noncomputable def channelXZ {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  (1 / (2 : ℂ) ^ n) • ∑ a : XZBasis n, ∑ b : Bitstring n,
    Matrix.trace (nXZProj a b * A) • nXZProj a b

/-- `n`-qubit single-shot classical shadow snapshot
`ρ̂₁(a, b) = ⊗_{i=1}^n (2 U^{a_i†} |b_i⟩⟨b_i| U^{a_i} - I/2)` (Eq. (C3)). -/
noncomputable def nSnapshot {n : ℕ} (a : XZBasis n) (b : Bitstring n) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  kronMat (fun i => snapshot1 (a i) (b i))

/-- `n`-qubit projected operator `ρ_XZ = ∑_{P ∈ Pauli_{I,X,Z}(n)} Tr(P ρ) P` (Eq. (C10)). -/
noncomputable def projXZ {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  ∑ P : PauliStr n, if isXZPauli P then
    Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P
  else 0

/-- `n`-qubit Moore–Penrose pseudoinverse `M_XZ^{-1}` acting via the Pauli spectrum. -/
noncomputable def channelXZPinv {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  ∑ P : PauliStr n, if isXZPauli P then
    ((2 : ℂ) ^ (pauliWeight P)) • Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P
  else 0

/-- Random-XZ classical shadow second moment (upper bound on estimator variance) for
estimating `Tr(ρ O)` from single-shot shadows `nSnapshot a b`:
`E_{a ~ U_XZ} ∑_b Tr(U_a† |b⟩⟨b| U_a ρ) (Tr(ρ̂₁(a, b) O))²`. -/
noncomputable def shadowSecondMoment {n : ℕ}
    (ρ O : Matrix (Bitstring n) (Bitstring n) ℂ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ a : XZBasis n, ∑ b : Bitstring n,
    (Matrix.trace (nXZProj a b * ρ)).re * ((Matrix.trace (nSnapshot a b * O)).re) ^ 2

private lemma sqrt2_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt2_pow_four_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
  calc
    ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
    _ = 4 := by rw [sqrt2_sq_complex]; norm_num

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMat_conjTranspose (p : Pauli1) : (pauliMat p)ᴴ = pauliMat p := by
  ext r c
  cases p <;> cases r <;> cases c <;> simp [pauliMat, Matrix.conjTranspose_apply]

/-- Single-qubit Pauli Hilbert–Schmidt orthogonality: `Tr(σ_p σ_q) = 2 δ_{p,q}`. -/
theorem pauliMat_trace_mul (p q : Pauli1) :
    Matrix.trace (pauliMat p * pauliMat q) = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliMat]
  all_goals norm_num

/-- Single-qubit normalized Pauli Hilbert–Schmidt orthonormality: `Tr(P_p P_q) = δ_{p,q}`. -/
theorem normPauli1_trace_mul (p q : Pauli1) :
    Matrix.trace (normPauli1 p * normPauli1 q) = if p = q then 1 else 0 := by
  unfold normPauli1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, pauliMat_trace_mul]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq_complex
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  split_ifs
  · field_simp [hne]; linear_combination -hsq
  · simp

/-- Single-qubit normalized Pauli completeness: every `2 × 2` complex matrix expands in `normPauli1`. -/
theorem pauli1_expansion (B : Matrix Bool Bool ℂ) :
    B = ∑ p : Pauli1, Matrix.trace (B * normPauli1 p) • normPauli1 p := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq_complex
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsum : ∀ f : Pauli1 → ℂ,
      (∑ p : Pauli1, f p) = f .I + f .X + f .Y + f .Z := by
    intro f
    change (Finset.sum ({.I, .X, .Y, .Z} : Finset Pauli1) f) = _
    simp [add_assoc]
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hsum]
  cases r <;> cases c <;>
    simp only [normPauli1, pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_bool,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ne_eq, not_true_eq_false,
      not_false_eq_true, and_self, and_false, false_and, mul_zero, mul_one, mul_neg,
      add_zero, zero_add] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp_all [Complex.I_sq] <;>
    ring_nf

/-- Trace of the product of two single-qubit projectors and Pauli matrices. -/
theorem xzProj1_trace_pauli (a b : Bool) (p : Pauli1) :
    Matrix.trace (xzProj1 a b * pauliMat p) =
      match p with
      | .I => 1
      | .X => if a then (if b then -1 else 1) else 0
      | .Y => 0
      | .Z => if a then 0 else (if b then -1 else 1) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq_complex
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  cases a <;> cases b <;> cases p <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
      xzProj1, xzGate, pauliMat] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp_all

/-- Single-qubit projectors form a resolution of the identity for each basis `a ∈ {Z, X}`. -/
theorem xzProj1_sum_eq_one (a : Bool) :
    ∑ b : Bool, xzProj1 a b = pauliMat .I := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq_complex
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  ext r c
  cases a <;> cases r <;> cases c <;>
    simp [Matrix.sum_apply, xzProj1, xzGate, pauliMat] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp_all

/-- Single-qubit projector expansion in `{I, X, Z}`. -/
theorem xzProj1_eq_pauli (a b : Bool) :
    xzProj1 a b =
      (1 / 2 : ℂ) • (pauliMat .I +
        (if b then (-1 : ℂ) else 1) • (if a then pauliMat .X else pauliMat .Z)) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq_complex
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  ext r c
  cases a <;> cases b <;> cases r <;> cases c <;>
    simp [xzProj1, xzGate, pauliMat] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp_all

/-- Single-qubit random-XZ channel eigenvalue equation:
`M_XZ^{(1)}(σ_p) = λ_p σ_p` with `λ_I = 1`, `λ_X = λ_Z = 1/2`, `λ_Y = 0`. -/
theorem channelXZ1_pauli (p : Pauli1) :
    channelXZ1 (pauliMat p) =
      (match p with
      | .I => (1 : ℂ)
      | .X => 1 / 2
      | .Y => 0
      | .Z => 1 / 2) • pauliMat p := by
  unfold channelXZ1
  simp_rw [xzProj1_trace_pauli, xzProj1_eq_pauli]
  cases p <;>
    (ext r c; cases r <;> cases c <;>
      simp [pauliMat] <;> ring)

/-- Appendix C.2 Eq. (C11): explicit closed form of the single-site random-XZ channel
`M_XZ^{(1)}(B) = (1/4) (Tr(BX) X + Tr(BZ) Z) + (1/2) Tr(B) I`. -/
theorem channelXZ1_eq_C11 (B : Matrix Bool Bool ℂ) :
    channelXZ1 B =
      (1 / 4 : ℂ) • (Matrix.trace (B * pauliMat .X) • pauliMat .X +
        Matrix.trace (B * pauliMat .Z) • pauliMat .Z) +
      (1 / 2 : ℂ) • (Matrix.trace B • pauliMat .I) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq_complex
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  ext r c
  cases r <;> cases c <;>
    simp [channelXZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      xzProj1, xzGate, pauliMat] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp_all [sqrt2_pow_four_complex] <;>
    ring_nf

/-- Appendix C.1 Eq. (C3) & Appendix C.2 Eq. (C13): applying the single-qubit Moore–Penrose
pseudoinverse `M_XZ^{-1(1)}` to a single-qubit XZ measurement projector yields
`2 U_a† |b⟩⟨b| U_a - I / 2`. -/
theorem channelXZ1Pinv_xzProj1_eq_snapshot1 (a b : Bool) :
    channelXZ1Pinv (xzProj1 a b) = snapshot1 a b := by
  unfold channelXZ1Pinv snapshot1
  rw [xzProj1_trace_pauli, xzProj1_trace_pauli]
  have htr : Matrix.trace (xzProj1 a b) = 1 := by
    have h1 := xzProj1_trace_pauli a b .I
    have hmul : xzProj1 a b * pauliMat .I = xzProj1 a b := by
      ext r c; cases r <;> cases c <;> simp [Matrix.mul_apply, pauliMat]
    simpa [hmul] using h1
  rw [htr, xzProj1_eq_pauli]
  cases a <;> cases b <;>
    (ext r c; cases r <;> cases c <;> simp [pauliMat] <;> ring)

/-- Single-qubit Moore–Penrose pseudoinverse identities:
`M_XZ^{(1)} ∘ M_XZ^{-1(1)} = projXZ1` and `M_XZ^{-1(1)} ∘ M_XZ^{(1)} = projXZ1`. -/
theorem channelXZ1_pinv_identities (B : Matrix Bool Bool ℂ) :
    channelXZ1 (channelXZ1Pinv B) = projXZ1 B ∧
      channelXZ1Pinv (channelXZ1 B) = projXZ1 B ∧
      channelXZ1 (channelXZ1Pinv (channelXZ1 B)) = channelXZ1 B ∧
      channelXZ1Pinv (channelXZ1 (channelXZ1Pinv B)) = channelXZ1Pinv B := by
  have htr : ∀ M : Matrix Bool Bool ℂ, Matrix.trace (M * pauliMat .I) = Matrix.trace M := by
    intro M
    have : M * pauliMat .I = M := by
      ext r c; cases r <;> cases c <;> simp [Matrix.mul_apply, pauliMat]
    rw [this]
  have h1 : channelXZ1 (channelXZ1Pinv B) = projXZ1 B := by
    rw [channelXZ1_eq_C11]
    ext r c
    cases r <;> cases c <;>
      simp [channelXZ1Pinv, projXZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        pauliMat] <;> ring
  have h2 : channelXZ1Pinv (channelXZ1 B) = projXZ1 B := by
    rw [channelXZ1_eq_C11]
    ext r c
    cases r <;> cases c <;>
      simp [channelXZ1Pinv, projXZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        pauliMat] <;> ring
  have h3 : channelXZ1 (projXZ1 B) = channelXZ1 B := by
    rw [channelXZ1_eq_C11, channelXZ1_eq_C11]
    ext r c
    cases r <;> cases c <;>
      simp [projXZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        pauliMat] <;> ring
  have h4 : channelXZ1Pinv (projXZ1 B) = channelXZ1Pinv B := by
    ext r c
    cases r <;> cases c <;>
      simp [channelXZ1Pinv, projXZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        pauliMat] <;> ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, h3]
  · rw [h1, h4]

/-- Trace of the product of two `n`-qubit tensor-product matrices factorizes over sites. -/
theorem trace_kronMat_mul {n : ℕ} (M N : Fin n → Matrix Bool Bool ℂ) :
    Matrix.trace (kronMat M * kronMat N) = ∏ i : Fin n, Matrix.trace (M i * N i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronMat, Matrix.of_apply]
  have hinner : ∀ x : Bitstring n,
      ∑ y : Bitstring n, (∏ i : Fin n, M i (x i) (y i)) * (∏ i : Fin n, N i (y i) (x i)) =
        ∏ i : Fin n, ∑ yi : Bool, M i (x i) yi * N i yi (x i) := by
    intro x
    have hmul : ∀ y : Bitstring n,
        (∏ i : Fin n, M i (x i) (y i)) * (∏ i : Fin n, N i (y i) (x i)) =
          ∏ i : Fin n, (M i (x i) (y i) * N i (y i) (x i)) :=
      fun y => (Finset.prod_mul_distrib).symm
    simp_rw [hmul]
    exact (Fintype.prod_sum (fun (i : Fin n) (yi : Bool) => M i (x i) yi * N i yi (x i))).symm
  simp_rw [hinner]
  exact (Fintype.prod_sum (fun (i : Fin n) (xi : Bool) =>
    ∑ yi : Bool, M i xi yi * N i yi xi)).symm

/-- `n`-qubit normalized Pauli matrices are Hermitian. -/
theorem nNormPauliMat_conjTranspose {n : ℕ} (P : PauliStr n) :
    (nNormPauliMat P)ᴴ = nNormPauliMat P := by
  ext r c
  simp only [Matrix.conjTranspose_apply, nNormPauliMat, kronMat, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h1 : (normPauli1 (P i))ᴴ = normPauli1 (P i) := by
    unfold normPauli1
    rw [Matrix.conjTranspose_smul, pauliMat_conjTranspose]
    congr 1
    simp
  simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M (r i) (c i)) h1

/-- Relation between Hilbert–Schmidt normalized and unnormalized `n`-qubit Pauli matrices:
`nNormPauliMat P = (1 / (√2)^n) • nPauliMat P`. -/
theorem nNormPauliMat_eq_smul {n : ℕ} (P : PauliStr n) :
    nNormPauliMat P = ((1 : ℂ) / ((Real.sqrt 2 : ℂ) ^ n)) • nPauliMat P := by
  ext r c
  simp only [nNormPauliMat, nPauliMat, kronMat, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, normPauli1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]

/-- Exact Hilbert–Schmidt orthonormality of `n`-qubit normalized Pauli strings:
`Tr(P Q) = δ_{P, Q}`. -/
theorem nNormPauliMat_trace_mul {n : ℕ} (P Q : PauliStr n) :
    Matrix.trace (nNormPauliMat P * nNormPauliMat Q) = if P = Q then 1 else 0 := by
  unfold nNormPauliMat
  rw [trace_kronMat_mul]
  simp_rw [normPauli1_trace_mul]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · rw [ite_eq_right hPQ]
    have hex : ∃ i : Fin n, P i ≠ Q i := by
      by_contra hall
      push Not at hall
      exact hPQ (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Completeness of the `n`-qubit Hilbert–Schmidt normalized Pauli basis:
every `2^n × 2^n` complex matrix expands as `A = ∑_P Tr(A P) P`. -/
theorem nPauli_expansion {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    A = ∑ P : PauliStr n, Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, nNormPauliMat, kronMat, Matrix.of_apply]
  trans ∑ x : Bitstring n, ∑ y : Bitstring n, A x y *
      ∑ P : PauliStr n, (∏ i : Fin n, normPauli1 (P i) (y i) (x i)) *
        (∏ i : Fin n, normPauli1 (P i) (r i) (c i))
  · have hdelta : ∀ x y : Bitstring n,
        (∑ P : PauliStr n, (∏ i : Fin n, normPauli1 (P i) (y i) (x i)) *
            (∏ i : Fin n, normPauli1 (P i) (r i) (c i))) =
          if x = r ∧ y = c then 1 else 0 := by
      intro x y
      have hmul : ∀ P : PauliStr n,
          (∏ i : Fin n, normPauli1 (P i) (y i) (x i)) *
            (∏ i : Fin n, normPauli1 (P i) (r i) (c i)) =
            ∏ i : Fin n, (normPauli1 (P i) (y i) (x i) * normPauli1 (P i) (r i) (c i)) :=
        fun P => (Finset.prod_mul_distrib).symm
      simp_rw [hmul]
      rw [← Fintype.prod_sum (fun (i : Fin n) (p : Pauli1) =>
        normPauli1 p (y i) (x i) * normPauli1 p (r i) (c i))]
      have h1 : ∀ a b u v : Bool,
          (∑ p : Pauli1, normPauli1 p b a * normPauli1 p u v) =
            if a = u ∧ b = v then 1 else 0 := by
        intro a b u v
        let E : Matrix Bool Bool ℂ := Matrix.of fun s t => if s = a ∧ t = b then 1 else 0
        have hexp := congrArg (fun M => M u v) (pauli1_expansion E)
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, E, Matrix.of_apply] at hexp
        have htr : ∀ p : Pauli1,
            (∑ s : Bool, ∑ t : Bool, (if s = a ∧ t = b then (1 : ℂ) else 0) * normPauli1 p t s) =
              normPauli1 p b a := by
          intro p
          cases a <;> cases b <;> simp
        simp_rw [htr] at hexp
        have hswap : (if u = a ∧ v = b then (1 : ℂ) else 0) = if a = u ∧ b = v then 1 else 0 := by
          by_cases h : a = u ∧ b = v
          · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
        rw [← hswap, ← hexp]
      simp_rw [h1]
      by_cases hxy : x = r ∧ y = c
      · rcases hxy with ⟨rfl, rfl⟩; simp
      · rw [ite_eq_right hxy]
        have hex : ∃ i : Fin n, ¬(x i = r i ∧ y i = c i) := by
          by_contra hall
          push Not at hall
          exact hxy ⟨funext (fun i => (hall i).1), funext (fun i => (hall i).2)⟩
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    simp_rw [hdelta]
    have hinner : ∀ x : Bitstring n,
        ∑ y : Bitstring n, A x y * (if x = r ∧ y = c then (1 : ℂ) else 0) =
          if x = r then A r c else 0 := by
      intro x
      by_cases hx : x = r
      · subst hx; simp
      · simp [hx]
    simp_rw [hinner]
    simp
  · symm
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    ring

/-- The random-XZ measurement channel `channelXZ` acts linearly on matrices. -/
theorem channelXZ_add {n : ℕ} (A B : Matrix (Bitstring n) (Bitstring n) ℂ) :
    channelXZ (A + B) = channelXZ A + channelXZ B := by
  unfold channelXZ
  simp_rw [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib, smul_add]

theorem channelXZ_smul {n : ℕ} (c : ℂ) (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    channelXZ (c • A) = c • channelXZ A := by
  ext r c'
  simp only [channelXZ, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.mul_smul, Matrix.trace_smul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem channelXZ_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Bitstring n) (Bitstring n) ℂ) :
    channelXZ (∑ i ∈ s, f i) = ∑ i ∈ s, channelXZ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [channelXZ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, channelXZ_add, ih, Finset.sum_insert ha]

/-- **Appendix C.2, Proposition 2 (eigenoperators and eigenvalues of `M_XZ`)**:
every `n`-qubit Pauli string `σ_P` is an eigenoperator of `M_XZ` with eigenvalue
`2^{-k(P)}` if `P ∈ Pauli_{I,X,Z}(n)` and `0` if `P` contains any `Y`. -/
theorem proposition2_channelXZ_eigen_unnormalized {n : ℕ} (P : PauliStr n) :
    channelXZ (nPauliMat P) =
      (if isXZPauli P then (1 / (2 : ℂ) ^ (pauliWeight P)) else 0) • nPauliMat P := by
  ext r c
  unfold channelXZ nPauliMat
  have htrace : ∀ (a : XZBasis n) (b : Bitstring n),
      Matrix.trace (kronMat (fun i => xzProj1 (a i) (b i)) * kronMat (fun i => pauliMat (P i))) =
        ∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * pauliMat (P i)) := by
    intro a b
    exact trace_kronMat_mul _ _
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, nXZProj, htrace]
  simp only [kronMat, Matrix.of_apply]
  have hfactor :
      (∑ a : XZBasis n, ∑ b : Bitstring n,
        (∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * pauliMat (P i))) *
          (∏ i : Fin n, xzProj1 (a i) (b i) (r i) (c i))) =
      ∏ i : Fin n, (∑ ai : Bool, ∑ bi : Bool,
        Matrix.trace (xzProj1 ai bi * pauliMat (P i)) * xzProj1 ai bi (r i) (c i)) := by
    have hinner : ∀ a : XZBasis n,
        ∑ b : Bitstring n,
          (∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * pauliMat (P i))) *
            (∏ i : Fin n, xzProj1 (a i) (b i) (r i) (c i)) =
          ∏ i : Fin n, ∑ bi : Bool,
            Matrix.trace (xzProj1 (a i) bi * pauliMat (P i)) * xzProj1 (a i) bi (r i) (c i) := by
      intro a
      have hmul : ∀ b : Bitstring n,
          (∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * pauliMat (P i))) *
            (∏ i : Fin n, xzProj1 (a i) (b i) (r i) (c i)) =
            ∏ i : Fin n, (Matrix.trace (xzProj1 (a i) (b i) * pauliMat (P i)) *
              xzProj1 (a i) (b i) (r i) (c i)) :=
        fun b => (Finset.prod_mul_distrib).symm
      simp_rw [hmul]
      exact (Fintype.prod_sum (fun (i : Fin n) (bi : Bool) =>
        Matrix.trace (xzProj1 (a i) bi * pauliMat (P i)) * xzProj1 (a i) bi (r i) (c i))).symm
    simp_rw [hinner]
    exact (Fintype.prod_sum (fun (i : Fin n) (ai : Bool) =>
      ∑ bi : Bool,
        Matrix.trace (xzProj1 ai bi * pauliMat (P i)) * xzProj1 ai bi (r i) (c i))).symm
  rw [hfactor]
  have h1 : ∀ i : Fin n,
      (∑ ai : Bool, ∑ bi : Bool,
        Matrix.trace (xzProj1 ai bi * pauliMat (P i)) * xzProj1 ai bi (r i) (c i)) =
      (2 : ℂ) * ((match P i with
        | .I => (1 : ℂ)
        | .X => 1 / 2
        | .Y => 0
        | .Z => 1 / 2) * pauliMat (P i) (r i) (c i)) := by
    intro i
    have hc := congrArg (fun M => M (r i) (c i)) (channelXZ1_pauli (P i))
    simp only [channelXZ1, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hc
    calc
      _ = 2 * ((1 / 2 : ℂ) * ∑ ai : Bool, ∑ bi : Bool,
          Matrix.trace (xzProj1 ai bi * pauliMat (P i)) * xzProj1 ai bi (r i) (c i)) := by ring
      _ = _ := congrArg (fun z : ℂ => (2 : ℂ) * z) hc
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hcancel : (1 / (2 : ℂ) ^ n) * ((2 : ℂ) ^ n *
      ((∏ i : Fin n, match P i with
        | .I => (1 : ℂ)
        | .X => 1 / 2
        | .Y => 0
        | .Z => 1 / 2) * ∏ i : Fin n, pauliMat (P i) (r i) (c i))) =
      (∏ i : Fin n, match P i with
        | .I => (1 : ℂ)
        | .X => 1 / 2
        | .Y => 0
        | .Z => 1 / 2) * ∏ i : Fin n, pauliMat (P i) (r i) (c i) := by
    field_simp [hpow2]
  rw [hcancel]
  congr 1
  by_cases hxz : isXZPauli P
  · rw [ite_eq_left hxz]
    have hmatch : ∀ i : Fin n,
        (match P i with
        | .I => (1 : ℂ)
        | .X => 1 / 2
        | .Y => 0
        | .Z => 1 / 2) = if P i ≠ Pauli1.I then (1 / 2 : ℂ) else 1 := by
      intro i
      have hneY := hxz i
      cases hpi : P i <;> simp_all
    simp_rw [hmatch]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, one_div_pow]
    rfl
  · rw [ite_eq_right hxz]
    unfold isXZPauli at hxz
    push Not at hxz
    rcases hxz with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Appendix C.2, Proposition 2 (normalized Pauli eigenoperators)**:
`M_XZ(P) = (2^{-k(P)} if P ∈ Pauli_{I,X,Z}(n) else 0) • P` for Hilbert–Schmidt normalized `P`. -/
theorem proposition2_channelXZ_eigen {n : ℕ} (P : PauliStr n) :
    channelXZ (nNormPauliMat P) =
      (if isXZPauli P then (1 / (2 : ℂ) ^ (pauliWeight P)) else 0) • nNormPauliMat P := by
  rw [nNormPauliMat_eq_smul, channelXZ_smul, proposition2_channelXZ_eigen_unnormalized, smul_comm]

private theorem channelXZ_spectral_term {n : ℕ}
    (A : Matrix (Bitstring n) (Bitstring n) ℂ) (P : PauliStr n) :
    channelXZ (Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P) =
      if isXZPauli P then
        (1 / (2 : ℂ) ^ (pauliWeight P)) • Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P
      else 0 := by
  rw [channelXZ_smul, proposition2_channelXZ_eigen]
  by_cases hxz : isXZPauli P
  · simp only [ite_eq_left hxz]
    exact smul_comm (Matrix.trace (A * nNormPauliMat P))
      (1 / (2 : ℂ) ^ (pauliWeight P)) (nNormPauliMat P)
  · simp only [ite_eq_right hxz, smul_zero, zero_smul]

private theorem channelXZ_pauli_expand {n : ℕ}
    (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    channelXZ A = ∑ P : PauliStr n,
      channelXZ (Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P) := by
  conv_lhs => rw [nPauli_expansion A]
  exact channelXZ_sum Finset.univ _

/-- **Appendix C.2, Proposition 2, Eq. (C6)**:
exact spectral expansion of the `n`-qubit random-XZ measurement channel:
`M_XZ(A) = ∑_{P ∈ Pauli_{I,X,Z}(n)} 2^{-k(P)} Tr(A P) P`. -/
theorem proposition2_channelXZ_spectral {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    channelXZ A = ∑ P : PauliStr n,
      (if isXZPauli P then
        (1 / (2 : ℂ) ^ (pauliWeight P)) * Matrix.trace (A * nNormPauliMat P) else 0) •
        nNormPauliMat P := by
  rw [channelXZ_pauli_expand A]
  apply Finset.sum_congr rfl
  intro P _
  rw [channelXZ_spectral_term A P]
  by_cases hxz : isXZPauli P
  · simp only [ite_eq_left hxz, smul_smul]
  · simp only [ite_eq_right hxz, zero_smul]

/-- **Appendix C.1 Eq. (C3) & Appendix C.2 Eq. (C10)**:
in expectation over random-XZ measurements on a state `ρ`, the single-shot classical shadow
`ρ̂₁(a, b) = ⊗_i (2 U^{a_i†} |b_i⟩⟨b_i| U^{a_i} - I/2)` unbiasedly recovers the
projected density matrix `ρ_XZ = ∑_{P ∈ Pauli_{I,X,Z}(n)} Tr(ρ P) P`. -/
theorem proposition2_snapshot_unbiased {n : ℕ} (ρ : Matrix (Bitstring n) (Bitstring n) ℂ) :
    (1 / (2 : ℂ) ^ n) • ∑ a : XZBasis n, ∑ b : Bitstring n,
        Matrix.trace (nXZProj a b * ρ) • nSnapshot a b = projXZ ρ := by
  have hlin : ∀ P : PauliStr n,
      (1 / (2 : ℂ) ^ n) • ∑ a : XZBasis n, ∑ b : Bitstring n,
          Matrix.trace (nXZProj a b * nNormPauliMat P) • nSnapshot a b =
        if isXZPauli P then nNormPauliMat P else 0 := by
    intro P
    ext r c
    have htrace : ∀ (a : XZBasis n) (b : Bitstring n),
        Matrix.trace (kronMat (fun i => xzProj1 (a i) (b i)) *
          kronMat (fun i => normPauli1 (P i))) =
          ∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * normPauli1 (P i)) := by
      intro a b
      exact trace_kronMat_mul _ _
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, nXZProj, nNormPauliMat,
      nSnapshot, htrace]
    simp only [kronMat, Matrix.of_apply]
    have hfactor :
        (∑ a : XZBasis n, ∑ b : Bitstring n,
          (∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * normPauli1 (P i))) *
            (∏ i : Fin n, snapshot1 (a i) (b i) (r i) (c i))) =
        ∏ i : Fin n, (∑ ai : Bool, ∑ bi : Bool,
          Matrix.trace (xzProj1 ai bi * normPauli1 (P i)) * snapshot1 ai bi (r i) (c i)) := by
      have hinner : ∀ a : XZBasis n,
          ∑ b : Bitstring n,
            (∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * normPauli1 (P i))) *
              (∏ i : Fin n, snapshot1 (a i) (b i) (r i) (c i)) =
            ∏ i : Fin n, ∑ bi : Bool,
              Matrix.trace (xzProj1 (a i) bi * normPauli1 (P i)) *
                snapshot1 (a i) bi (r i) (c i) := by
        intro a
        have hmul : ∀ b : Bitstring n,
            (∏ i : Fin n, Matrix.trace (xzProj1 (a i) (b i) * normPauli1 (P i))) *
              (∏ i : Fin n, snapshot1 (a i) (b i) (r i) (c i)) =
              ∏ i : Fin n, (Matrix.trace (xzProj1 (a i) (b i) * normPauli1 (P i)) *
                snapshot1 (a i) (b i) (r i) (c i)) :=
          fun b => (Finset.prod_mul_distrib).symm
        simp_rw [hmul]
        exact (Fintype.prod_sum (fun (i : Fin n) (bi : Bool) =>
          Matrix.trace (xzProj1 (a i) bi * normPauli1 (P i)) *
            snapshot1 (a i) bi (r i) (c i))).symm
      simp_rw [hinner]
      exact (Fintype.prod_sum (fun (i : Fin n) (ai : Bool) =>
        ∑ bi : Bool,
          Matrix.trace (xzProj1 ai bi * normPauli1 (P i)) *
            snapshot1 ai bi (r i) (c i))).symm
    rw [hfactor]
    have h1 : ∀ i : Fin n,
        (∑ ai : Bool, ∑ bi : Bool,
          Matrix.trace (xzProj1 ai bi * normPauli1 (P i)) * snapshot1 ai bi (r i) (c i)) =
        (2 : ℂ) * (if P i ≠ Pauli1.Y then normPauli1 (P i) (r i) (c i) else 0) := by
      intro i
      have hsnap : ∀ ai bi : Bool,
          snapshot1 ai bi = (if bi then (-1 : ℂ) else 1) •
            (if ai then pauliMat .X else pauliMat .Z) + (1 / 2 : ℂ) • pauliMat .I := by
        intro ai bi
        unfold snapshot1
        rw [xzProj1_eq_pauli]
        ext s t; cases ai <;> cases bi <;> cases s <;> cases t <;> simp [pauliMat] <;> ring
      have htr : ∀ ai bi : Bool,
          Matrix.trace (xzProj1 ai bi * normPauli1 (P i)) =
            ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * Matrix.trace (xzProj1 ai bi * pauliMat (P i)) := by
        intro ai bi
        unfold normPauli1
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp_rw [htr, hsnap, xzProj1_trace_pauli]
      cases hpi : P i <;>
        (cases hr : r i <;> cases hc : c i <;>
          simp [normPauli1, pauliMat] <;> ring)
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hcancel : (1 / (2 : ℂ) ^ n) * ((2 : ℂ) ^ n *
        ∏ i : Fin n, if P i ≠ Pauli1.Y then normPauli1 (P i) (r i) (c i) else 0) =
        ∏ i : Fin n, if P i ≠ Pauli1.Y then normPauli1 (P i) (r i) (c i) else 0 := by
      field_simp [hpow2]
    rw [hcancel]
    by_cases hxz : isXZPauli P
    · rw [ite_eq_left hxz]
      apply Finset.prod_congr rfl
      intro i _
      rw [ite_eq_left (hxz i)]
    · rw [ite_eq_right hxz]
      unfold isXZPauli at hxz
      push Not at hxz
      rcases hxz with ⟨i, hi⟩
      rw [Matrix.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  let L : Matrix (Bitstring n) (Bitstring n) ℂ → Matrix (Bitstring n) (Bitstring n) ℂ :=
    fun A => (1 / (2 : ℂ) ^ n) • ∑ a : XZBasis n, ∑ b : Bitstring n,
      Matrix.trace (nXZProj a b * A) • nSnapshot a b
  have hL_add (A B : Matrix (Bitstring n) (Bitstring n) ℂ) : L (A + B) = L A + L B := by
    simp only [L, Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib, smul_add]
  have hL_smul (c : ℂ) (A : Matrix (Bitstring n) (Bitstring n) ℂ) : L (c • A) = c • L A := by
    ext r c'
    simp only [L, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.mul_smul, Matrix.trace_smul]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  have hL_sum (s : Finset (PauliStr n))
      (f : PauliStr n → Matrix (Bitstring n) (Bitstring n) ℂ) : L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
    classical
    induction s using Finset.induction with
    | empty => simp [L]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]
  change L ρ = projXZ ρ
  have hL_def : L = fun A => (1 / (2 : ℂ) ^ n) • ∑ a : XZBasis n, ∑ b : Bitstring n,
    Matrix.trace (nXZProj a b * A) • nSnapshot a b := rfl
  clear_value L
  conv_lhs => rw [nPauli_expansion ρ]
  have hsum : L (∑ P : PauliStr n, Matrix.trace (ρ * nNormPauliMat P) • nNormPauliMat P) =
      ∑ P : PauliStr n, L (Matrix.trace (ρ * nNormPauliMat P) • nNormPauliMat P) :=
    hL_sum Finset.univ (fun P : PauliStr n => Matrix.trace (ρ * nNormPauliMat P) • nNormPauliMat P)
  rw [hsum]
  unfold projXZ
  apply Finset.sum_congr rfl
  intro P _
  rw [hL_smul (Matrix.trace (ρ * nNormPauliMat P)) (nNormPauliMat P)]
  simp only [hL_def]
  rw [hlin P]
  split_ifs <;> simp

/-- `channelXZPinv` is the exact Moore–Penrose pseudoinverse of `channelXZ` with
`channelXZ ∘ channelXZPinv = projXZ` and `channelXZPinv ∘ channelXZ = projXZ`. -/
theorem channelXZ_pinv_eq_projXZ {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    channelXZ (channelXZPinv A) = projXZ A ∧
      channelXZPinv (channelXZ A) = projXZ A := by
  have htr_proj : ∀ (f : PauliStr n → ℂ) (Q : PauliStr n),
      Matrix.trace ((∑ P : PauliStr n, f P • nNormPauliMat P) * nNormPauliMat Q) = f Q := by
    intro f Q
    rw [Finset.sum_mul, Matrix.trace_sum]
    trans ∑ P : PauliStr n, if P = Q then f P else 0
    · apply Finset.sum_congr rfl
      intro P _
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, nNormPauliMat_trace_mul]
      split_ifs <;> simp
    · simp
  constructor
  · unfold channelXZPinv projXZ
    rw [channelXZ_sum]
    apply Finset.sum_congr rfl
    intro P _
    split_ifs
    · rw [channelXZ_smul, channelXZ_smul, proposition2_channelXZ_eigen, ite_eq_left (by assumption),
        smul_comm (Matrix.trace (A * nNormPauliMat P)), smul_smul, smul_smul]
      have hpow : (2 : ℂ) ^ (pauliWeight P) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hmul1 : (2 : ℂ) ^ pauliWeight P * (1 / (2 : ℂ) ^ pauliWeight P) = 1 := by
        field_simp [hpow]
      rw [hmul1, one_mul]
    · simp [channelXZ]
  · unfold channelXZPinv projXZ
    rw [proposition2_channelXZ_spectral A]
    have hcoeff : ∀ Q : PauliStr n,
        Matrix.trace ((∑ P : PauliStr n,
          (if isXZPauli P then
            (1 / (2 : ℂ) ^ (pauliWeight P)) * Matrix.trace (A * nNormPauliMat P) else 0) •
            nNormPauliMat P) * nNormPauliMat Q) =
        if isXZPauli Q then
          (1 / (2 : ℂ) ^ (pauliWeight Q)) * Matrix.trace (A * nNormPauliMat Q) else 0 :=
      fun Q => htr_proj _ Q
    apply Finset.sum_congr rfl
    intro Q _
    rw [hcoeff Q]
    split_ifs
    · rw [smul_smul]
      have hpow : (2 : ℂ) ^ (pauliWeight Q) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hmul1 : (2 : ℂ) ^ pauliWeight Q * (1 / (2 : ℂ) ^ pauliWeight Q) = 1 := by
        field_simp [hpow]
      rw [← mul_assoc, hmul1, one_mul]
    · rfl

/-- `VisibleSpace(U_XZ)` defined as the span of `Pauli_{I,X,Z}(n)`. -/
noncomputable def visibleSpace (n : ℕ) : Submodule ℂ (Matrix (Bitstring n) (Bitstring n) ℂ) :=
  Submodule.span ℂ {M | ∃ P : PauliStr n, isXZPauli P ∧ M = nNormPauliMat P}

/-- `InvisibleSpace(U_XZ)` defined as the span of Pauli strings containing at least one `Y`. -/
noncomputable def invisibleSpace (n : ℕ) : Submodule ℂ (Matrix (Bitstring n) (Bitstring n) ℂ) :=
  Submodule.span ℂ {M | ∃ P : PauliStr n, ¬ isXZPauli P ∧ M = nNormPauliMat P}

private lemma projXZ_eq_self_of_visible {n : ℕ} {M : Matrix (Bitstring n) (Bitstring n) ℂ}
    (hM : M ∈ visibleSpace n) : projXZ M = M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨P, hxz, rfl⟩
    unfold projXZ
    trans ∑ Q : PauliStr n, if Q = P then nNormPauliMat P else 0
    · apply Finset.sum_congr rfl
      intro Q _
      rw [nNormPauliMat_trace_mul]
      by_cases hQP : Q = P
      · subst hQP; simp [hxz]
      · have hPQ : P ≠ Q := Ne.symm hQP
        simp [hQP, hPQ]
    · simp
  · simp [projXZ]
  · intro X Y _ _ ihX ihY
    have hadd : projXZ (X + Y) = projXZ X + projXZ Y := by
      unfold projXZ
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro P _
      split_ifs
      · rw [Matrix.add_mul, Matrix.trace_add, add_smul]
      · simp
    rw [hadd, ihX, ihY]
  · intro c X _ ihX
    have hsmul : projXZ (c • X) = c • projXZ X := by
      unfold projXZ
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro P _
      split_ifs
      · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_smul]
      · simp
    rw [hsmul, ihX]

/-- **Appendix C.2, Corollary 4 (Visible space = image of `M_XZ` = span of `Pauli_{I,X,Z}(n)`)**:
an operator `A` lies in the image of `M_XZ` iff `A ∈ VisibleSpace(U_XZ)` iff `projXZ A = A`. -/
theorem corollary4_visible_space_iff {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    (∃ B, channelXZ B = A) ↔ A ∈ visibleSpace n := by
  constructor
  · rintro ⟨B, rfl⟩
    rw [proposition2_channelXZ_spectral B]
    refine Submodule.sum_mem _ (fun P _ => ?_)
    split_ifs with hxz
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, hxz, rfl⟩)
    · simp
  · intro hA
    refine ⟨channelXZPinv A, ?_⟩
    exact (channelXZ_pinv_eq_projXZ A).1.trans (projXZ_eq_self_of_visible hA)

/-- **Appendix C.2, Corollary 4 (Invisible space = kernel of `M_XZ` = span of `Y`-strings)**. -/
theorem corollary4_invisible_space_iff {n : ℕ} (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    channelXZ A = 0 ↔ A ∈ invisibleSpace n := by
  constructor
  · intro hA
    have hproj0 : projXZ A = 0 := by
      rw [← (channelXZ_pinv_eq_projXZ A).2, hA]
      simp [channelXZPinv]
    have hdecomp : A = ∑ P : PauliStr n,
        if ¬ isXZPauli P then Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P else 0 := by
      conv_lhs => rw [nPauli_expansion A]
      have hsplit : (∑ P : PauliStr n, Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P) =
          projXZ A + ∑ P : PauliStr n,
            if ¬ isXZPauli P then Matrix.trace (A * nNormPauliMat P) • nNormPauliMat P else 0 := by
        unfold projXZ
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro P _
        split_ifs <;> simp
      rw [hsplit, hproj0, zero_add]
    rw [hdecomp]
    refine Submodule.sum_mem _ (fun P _ => ?_)
    by_cases hnot : ¬ isXZPauli P
    · rw [ite_eq_left hnot]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, hnot, rfl⟩)
    · rw [ite_eq_right hnot]
      exact Submodule.zero_mem _
  · intro hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨P, hnot, rfl⟩
      rw [proposition2_channelXZ_eigen, ite_eq_right hnot, zero_smul]
    · simp [channelXZ]
    · intro X Y _ _ ihX ihY
      rw [channelXZ_add, ihX, ihY, add_zero]
    · intro c X _ ihX
      rw [channelXZ_smul, ihX, smul_zero]

/-- **Appendix C.1 Eq. (C2) & Corollary 4**: every operator decomposes orthogonally into
`VisibleSpace(U_XZ) ⊕ InvisibleSpace(U_XZ)` with `Tr(V * W) = 0` for all visible `V` and
invisible `W`. -/
theorem corollary4_visible_invisible_decomposition {n : ℕ}
    (A : Matrix (Bitstring n) (Bitstring n) ℂ) :
    projXZ A ∈ visibleSpace n ∧
      (A - projXZ A) ∈ invisibleSpace n ∧
      Matrix.trace (projXZ A * (A - projXZ A)) = 0 := by
  have hvis : projXZ A ∈ visibleSpace n :=
    (corollary4_visible_space_iff (projXZ A)).mp ⟨channelXZPinv A, (channelXZ_pinv_eq_projXZ A).1⟩
  have hker : channelXZ (A - projXZ A) = 0 := by
    have hsub : A - projXZ A = A + (-1 : ℂ) • projXZ A := by
      rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub, channelXZ_add, channelXZ_smul]
    have hch : channelXZ (projXZ A) = channelXZ A := by
      rw [← (channelXZ_pinv_eq_projXZ A).2]
      exact (channelXZ_pinv_eq_projXZ (channelXZ A)).1.trans
        (projXZ_eq_self_of_visible ((corollary4_visible_space_iff (channelXZ A)).mp ⟨A, rfl⟩))
    rw [hch, neg_one_smul, add_neg_cancel]
  have hinv : (A - projXZ A) ∈ invisibleSpace n :=
    (corollary4_invisible_space_iff (A - projXZ A)).mp hker
  have horth : ∀ V ∈ visibleSpace n, ∀ W ∈ invisibleSpace n, Matrix.trace (V * W) = 0 := by
    intro V hV W hW
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hV
    · rintro _ ⟨P, hP, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hW
      · rintro _ ⟨Q, hQ, rfl⟩
        rw [nNormPauliMat_trace_mul, ite_eq_right (fun h => hQ (by simpa [h] using hP))]
      · simp
      · intro X Y _ _ ihX ihY
        rw [Matrix.mul_add, Matrix.trace_add, ihX, ihY, add_zero]
      · intro c X _ ihX
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ihX, mul_zero]
    · simp
    · intro X Y _ _ ihX ihY
      rw [Matrix.add_mul, Matrix.trace_add, ihX, ihY, add_zero]
    · intro c X _ ihX
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ihX, mul_zero]
  exact ⟨hvis, hinv, horth _ hvis _ hinv⟩

/-- Single-qubit trace `Tr((2 U_a† |b⟩⟨b| U_a - I/2) * σ_p)`. -/
theorem snapshot1_trace_pauli (a b : Bool) (p : Pauli1) :
    Matrix.trace (snapshot1 a b * pauliMat p) =
      match p with
      | .I => 1
      | .X => if a then (if b then -2 else 2) else 0
      | .Y => 0
      | .Z => if a then 0 else (if b then -2 else 2) := by
  unfold snapshot1
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, xzProj1_trace_pauli, pauliMat_trace_mul]
  cases a <;> cases b <;> cases p <;> norm_num

/-- **Appendix C.2, Corollary 3 (repaired for unnormalized Pauli strings)**:
for every `P ∈ Pauli_{I,X,Z}(n)` and every unit-trace state `ρ` (`(Tr ρ).re = 1`),
the exact random-XZ classical shadow second moment of the unnormalized Pauli string
`σ_P` (`σ_P² = I`) is state-independently equal to `2^{k(P)}`. -/
theorem corollary3_shadow_second_moment_unnormalized {n : ℕ}
    (ρ : Matrix (Bitstring n) (Bitstring n) ℂ) (hTr : (Matrix.trace ρ).re = 1)
    (P : PauliStr n) (hxz : isXZPauli P) :
    shadowSecondMoment ρ (nPauliMat P) = (2 : ℝ) ^ (pauliWeight P) := by
  unfold shadowSecondMoment
  have hsnap_sq : ∀ (a : XZBasis n) (b : Bitstring n),
      ((Matrix.trace (nSnapshot a b * nPauliMat P)).re) ^ 2 =
        if ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
          (4 : ℝ) ^ (pauliWeight P)
        else 0 := by
    intro a b
    unfold nSnapshot nPauliMat
    rw [trace_kronMat_mul]
    simp_rw [snapshot1_trace_pauli]
    have hreal : ∀ i : Fin n,
        ∃ r : ℝ, (match P i with
          | .I => (1 : ℂ)
          | .X => if a i then (if b i then -2 else 2) else 0
          | .Y => 0
          | .Z => if a i then 0 else (if b i then -2 else 2)) = (r : ℂ) ∧
          r ^ 2 = if (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
            (if P i ≠ .I then (4 : ℝ) else 1) else 0 := by
      intro i
      have hneY := hxz i
      cases hpi : P i
      · exact ⟨1, by simp, by simp⟩
      · cases hai : a i
        · exact ⟨0, by simp, by simp⟩
        · cases hbi : b i
          · exact ⟨2, by simp, by norm_num⟩
          · exact ⟨-2, by simp, by norm_num⟩
      · exact absurd hpi hneY
      · cases hai : a i
        · cases hbi : b i
          · exact ⟨2, by simp, by norm_num⟩
          · exact ⟨-2, by simp, by norm_num⟩
        · exact ⟨0, by simp, by simp⟩
    choose r hr_eq hr_sq using hreal
    have hprod : (∏ i : Fin n, (match P i with
        | .I => (1 : ℂ)
        | .X => if a i then (if b i then -2 else 2) else 0
        | .Y => 0
        | .Z => if a i then 0 else (if b i then -2 else 2))) =
        ((∏ i : Fin n, r i : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      exact hr_eq i
    have hprod_re : (∏ i : Fin n, (match P i with
        | .I => (1 : ℂ)
        | .X => if a i then (if b i then -2 else 2) else 0
        | .Y => 0
        | .Z => if a i then 0 else (if b i then -2 else 2))).re = ∏ i : Fin n, r i :=
      congrArg Complex.re hprod
    refine (congrArg (fun x : ℝ => x ^ 2) hprod_re).trans ?_
    simp_rw [← Finset.prod_pow, hr_sq]
    by_cases hmatch : ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false)
    · rw [ite_eq_left hmatch]
      have hprod : (∏ i : Fin n,
          if (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
            if P i ≠ .I then (4 : ℝ) else 1
          else 0) =
          ∏ i : Fin n, if P i ≠ .I then (4 : ℝ) else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        rw [ite_eq_left (hmatch i)]
      rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    · rw [ite_eq_right hmatch]
      simp only [not_forall] at hmatch
      rcases hmatch with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_right]
      intro hgood
      exact hi hgood
  simp_rw [hsnap_sq]
  have hsum_b : ∀ a : XZBasis n,
      (∑ b : Bitstring n, (Matrix.trace (nXZProj a b * ρ)).re) = 1 := by
    intro a
    have hres : ∑ b : Bitstring n, nXZProj a b = 1 := by
      ext r c
      simp only [Matrix.sum_apply, nXZProj, kronMat, Matrix.of_apply, Matrix.one_apply]
      rw [← Fintype.prod_sum (fun (i : Fin n) (bi : Bool) => xzProj1 (a i) bi (r i) (c i))]
      have h1 : ∀ i : Fin n, (∑ bi : Bool, xzProj1 (a i) bi (r i) (c i)) =
          if r i = c i then 1 else 0 := by
        intro i
        have := congrArg (fun M => M (r i) (c i)) (xzProj1_sum_eq_one (a i))
        simpa [Matrix.sum_apply, pauliMat] using this
      simp_rw [h1]
      by_cases hrc : r = c
      · subst hrc; simp
      · rw [ite_eq_right hrc]
        have hex : ∃ i : Fin n, r i ≠ c i := by
          by_contra hall; push Not at hall; exact hrc (funext hall)
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have htr_sum : ∑ b : Bitstring n, Matrix.trace (nXZProj a b * ρ) = Matrix.trace ρ := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hres, Matrix.one_mul]
    rw [← Complex.re_sum, htr_sum, hTr]
  have hcollapse :
      (∑ a : XZBasis n, ∑ b : Bitstring n,
        (Matrix.trace (nXZProj a b * ρ)).re *
          (if ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
            (4 : ℝ) ^ (pauliWeight P) else 0)) =
      ∑ a : XZBasis n,
        (if ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
          (4 : ℝ) ^ (pauliWeight P) else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, hsum_b a, one_mul]
  rw [hcollapse]
  -- Count matching bases: each non-identity site is forced (1 choice), each identity site has 2 choices.
  have hcount :
      (∑ a : XZBasis n,
        (if ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
          (1 : ℝ) else 0)) =
      ∏ i : Fin n, (if P i ≠ .I then (1 : ℝ) else 2) := by
    have hprod_ind : ∀ a : XZBasis n,
        (if ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
          (1 : ℝ) else 0) =
        ∏ i : Fin n, if (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then (1 : ℝ) else 0 := by
      intro a
      by_cases h : ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false)
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one (fun i _ => ite_eq_left (h i))).symm
      · rw [ite_eq_right h]
        simp only [not_forall] at h
        rcases h with ⟨i, hi⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [ite_eq_right]
        intro hg
        exact hi hg
    simp_rw [hprod_ind]
    rw [← Fintype.prod_sum (fun (i : Fin n) (ai : Bool) =>
      if (P i = .X → ai = true) ∧ (P i = .Z → ai = false) then (1 : ℝ) else 0)]
    apply Finset.prod_congr rfl
    intro i _
    have hneY := hxz i
    cases hpi : P i <;> simp_all
  have hsum_val :
      (∑ a : XZBasis n,
        if ∀ i : Fin n, (P i = .X → a i = true) ∧ (P i = .Z → a i = false) then
          (4 : ℝ) ^ (pauliWeight P) else 0) =
      (∏ i : Fin n, (if P i ≠ .I then (1 : ℝ) else 2)) * (4 : ℝ) ^ (pauliWeight P) := by
    rw [← hcount, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  rw [hsum_val]
  have hprod_eval :
      (∏ i : Fin n, (if P i ≠ .I then (1 : ℝ) else 2)) * (2 : ℝ) ^ (pauliWeight P) =
        (2 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ (pauliWeight P) = ∏ i : Fin n, if P i ≠ .I then (2 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    rw [h1, ← Finset.prod_mul_distrib]
    have h2 : ∀ i : Fin n,
        (if P i ≠ .I then (1 : ℝ) else 2) * (if P i ≠ .I then (2 : ℝ) else 1) = 2 := by
      intro i; split_ifs <;> norm_num
    simp_rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfour : (4 : ℝ) ^ (pauliWeight P) = (2 : ℝ) ^ (pauliWeight P) * (2 : ℝ) ^ (pauliWeight P) := by
    rw [← mul_pow]; norm_num
  have hpow2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hfour]
  calc
    (1 / (2 : ℝ) ^ n) * ((∏ i : Fin n, if P i ≠ .I then (1 : ℝ) else 2) *
        ((2 : ℝ) ^ pauliWeight P * (2 : ℝ) ^ pauliWeight P))
      = (1 / (2 : ℝ) ^ n) * (((∏ i : Fin n, if P i ≠ .I then (1 : ℝ) else 2) *
          (2 : ℝ) ^ pauliWeight P) * (2 : ℝ) ^ pauliWeight P) := by ring
    _ = (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (2 : ℝ) ^ pauliWeight P) := by rw [hprod_eval]
    _ = (2 : ℝ) ^ pauliWeight P := by field_simp [hpow2]

/-- **Appendix C.2, Corollary 3 (repaired for Hilbert–Schmidt normalized Pauli strings)**:
for `P = σ_P / 2^{n/2}` (`Tr(P P†) = 1`) with `P ∈ Pauli_{I,X,Z}(n)`, the exact
random-XZ shadow norm squared is `2^{k(P)} / 2^n = 2^{k(P) - n}` (not `2^{k(P)}`). -/
theorem corollary3_shadow_second_moment_hs_normalized {n : ℕ}
    (ρ : Matrix (Bitstring n) (Bitstring n) ℂ) (hTr : (Matrix.trace ρ).re = 1)
    (P : PauliStr n) (hxz : isXZPauli P) :
    shadowSecondMoment ρ (nNormPauliMat P) = (2 : ℝ) ^ (pauliWeight P) / (2 : ℝ) ^ n := by
  have hscale : shadowSecondMoment ρ (nNormPauliMat P) =
      (1 / (2 : ℝ) ^ n) * shadowSecondMoment ρ (nPauliMat P) := by
    unfold shadowSecondMoment
    rw [nNormPauliMat_eq_smul]
    have hcoeff : ∀ (a : XZBasis n) (b : Bitstring n),
        ((Matrix.trace (nSnapshot a b *
          (((1 : ℂ) / ((Real.sqrt 2 : ℂ) ^ n)) • nPauliMat P))).re) ^ 2 =
        (1 / (2 : ℝ) ^ n) * ((Matrix.trace (nSnapshot a b * nPauliMat P)).re) ^ 2 := by
      intro a b
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hreal : ((1 : ℂ) / ((Real.sqrt 2 : ℂ) ^ n)) = ((1 / (Real.sqrt 2) ^ n : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_pow, one_div_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]
    simp_rw [hcoeff]
    rw [← mul_assoc, mul_comm (1 / (2 : ℝ) ^ n) (1 / (2 : ℝ) ^ n), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hscale, corollary3_shadow_second_moment_unnormalized ρ hTr P hxz]
  ring

/-- Non-XZ Pauli strings (`P ∉ Pauli_{I,X,Z}(n)`) are completely invisible to random-XZ
measurements: `M_XZ(σ_P) = 0` and every snapshot expectation `Tr(U_a†|b⟩⟨b|U_a σ_P) = 0`. -/
theorem corollary3_non_xz_invisible {n : ℕ} (P : PauliStr n) (hnot : ¬ isXZPauli P) :
    channelXZ (nPauliMat P) = 0 ∧
      ∀ (a : XZBasis n) (b : Bitstring n), Matrix.trace (nXZProj a b * nPauliMat P) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [proposition2_channelXZ_eigen_unnormalized, ite_eq_right hnot, zero_smul]
  · intro a b
    unfold nXZProj nPauliMat
    rw [trace_kronMat_mul]
    unfold isXZPauli at hnot
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [xzProj1_trace_pauli, hi]

/-- **Erratum `e005` (Appendix C.2, Corollary 3, Eq. (C9), PDF p. 35)**:
Corollary 3 explicitly requires Hilbert–Schmidt normalization `Tr(P P†) = 1` yet claims
`‖P‖²_shadow = 2^{k(P)}`. Already for `n = 1` and `P = X / √2` (`Tr(P P†) = 1`, `k(P) = 1`),
the exact shadow second moment is `1 = 2^{1 - 1}` for every unit-trace state `ρ`, contradicting
Eq. (C9)'s value `2^1 = 2`. -/
theorem erratum_e005_hs_normalized_shadow_norm_counterexample
    (ρ : Matrix (Bitstring 1) (Bitstring 1) ℂ) (hTr : (Matrix.trace ρ).re = 1) :
    let P : PauliStr 1 := fun _ => Pauli1.X
    isXZPauli P ∧
      pauliWeight P = 1 ∧
      Matrix.trace (nNormPauliMat P * (nNormPauliMat P)ᴴ) = 1 ∧
      shadowSecondMoment ρ (nNormPauliMat P) = 1 ∧
      shadowSecondMoment ρ (nNormPauliMat P) ≠ (2 : ℝ) ^ (pauliWeight P) := by
  intro P
  have hxz : isXZPauli P := by intro i; simp [P]
  have hwt : pauliWeight P = 1 := by
    unfold pauliWeight
    have hfilt : (Finset.univ.filter (fun i : Fin 1 => P i ≠ Pauli1.I)) = Finset.univ := by
      ext i; simp [P]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hnorm : Matrix.trace (nNormPauliMat P * (nNormPauliMat P)ᴴ) = 1 := by
    rw [nNormPauliMat_conjTranspose, nNormPauliMat_trace_mul, ite_eq_left rfl]
  have hval : shadowSecondMoment ρ (nNormPauliMat P) = 1 := by
    rw [corollary3_shadow_second_moment_hs_normalized ρ hTr P hxz, hwt]
    norm_num
  refine ⟨hxz, hwt, hnorm, hval, ?_⟩
  rw [hval, hwt]
  norm_num

end Qatlib.Papers.TensorXZ25.RandomXZShadowChannel
