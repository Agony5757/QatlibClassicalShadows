/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMoments
public import QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix
public import QatlibClassicalShadows.Papers.MinCliffMUB24.SettingMinimum
public import QatlibClassicalShadows.Papers.MUBShadowWC23.CompleteSpan
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Minimal Clifford measurements, Pauli stabilizer twirl, and complete channel

Formalizes [MinCliffMUB24], §II.A Eqs. (1)–(4), §III Task 1, Lemma 1, Propositions 1–2,
Appendix A Eqs. (A1)–(A6), and Appendix B.1–B.2 / Observation 2:
1. Hermitian `n`-qubit Pauli basis `pauliOp x z` (with `pauliOp 0 m = zPauli m`), orthogonality,
   and full operator expansion on `Matrix (Word n) (Word n) ℂ`.
2. **Lemma 1 (Eqs. (A1)–(A4))**: Every unitary `U` induces the computational-basis dephasing
   channel `dephasingChannel U ρ = (1 / 2^n) • ∑ m, Tr(ρ U† Z_m U) • (U† Z_m U)`, depending only
   on the phase-free stabilizer group `{± U† Z_m U}`.
3. **Proposition 1 & Task 1 (Eq. (A6))**: Any finite ensemble `E` of Clifford unitaries (mapping
   every `Z_m` to a signed Pauli `± P(x, z)`) whose uniform dephasing average reproduces the full
   Clifford channel `(1 / (2^n + 1)) • (ρ + Tr(ρ) • 1)` satisfies the exact Pauli-response identity
   and therefore has cardinality `|E| ≥ 2^n + 1` (invoking
   `Qatlib.Papers.MinCliffMUB24.SettingMinimum.pauli_response_minimum`).
4. **Proposition 2, Observation 2 & Unified `2^n + 1` Sampler**: Each finite-field S/CZ/H circuit
   `circuit (mask b k v)` is unitary (`circuit_unitary`) and conjugates `Z_m` to `s • pauliOp m (row D m)`
   with `s^2 = 1` (Eq. (8)); combining the separate Z-basis setting `none` with the `2^n` field
   labels `some v` partitions all `4^n - 1` non-identity Paulis into `2^n + 1` disjoint classes of
   size `2^n - 1`, attains the minimum `2^n + 1`, and reproduces the exact full Clifford channel
   and inverse shadow map `uniformInverse` on every operator.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix
open Module
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MinCliffMUB24.SettingMinimum
open Qatlib.Papers.MUBShadowWC23.UniformChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
open QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout
open QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram
open QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel

/-! ## Section 1: Hermitian `n`-qubit Pauli operators and `Z_m` basis -/

private theorem zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private theorem two_pow_ne_zero (n : ℕ) : (2 : ℂ) ^ n ≠ 0 :=
  pow_ne_zero n (by norm_num)

private theorem word_add_self {n : ℕ} (x : Word n) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

private theorem word_eq_add_iff {n : ℕ} (a b x : Word n) : b = a + x ↔ a = b + x := by
  constructor <;> rintro rfl <;> simp [add_assoc, word_add_self]

private theorem sGate_sq (c : ZMod 2) : sGate c * sGate c = sign c := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [sGate, sign]

private theorem star_sGate_mul_sign (c : ZMod 2) : star (sGate c) * sign c = sGate c := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [sGate, sign]

private theorem star_sGate_sq (c : ZMod 2) : star (sGate c) * star (sGate c) = sign c := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [sGate, sign]

private theorem star_sGate_mul_self (c : ZMod 2) : star (sGate c) * sGate c = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [sGate, sign]

private theorem prod_sign_eq_sign_sum {n : ℕ} (f : Fin n → ZMod 2) :
    (∏ i : Fin n, sign (f i)) = sign (∑ i : Fin n, f i) := by
  classical
  have h : ∀ s : Finset (Fin n), (∏ i ∈ s, sign (f i)) = sign (∑ i ∈ s, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert i s hi ih => simp [hi, ih, sign.map_add_eq_mul]
  exact h Finset.univ

/-- Diagonal computational-basis Pauli string `Z_m = ∑_b (-1)^{m·b} |b⟩⟨b|` (Appendix A Eq. (A1)). -/
def zPauli {n : ℕ} (m : Word n) : Matrix (Word n) (Word n) ℂ :=
  Matrix.diagonal (walsh m)

/-- Hermitian, involutive `n`-qubit Pauli operator labeled by binary `(x, z)` vectors
(matching `I, Z, X, -Y` per qubit with `pauliOp 0 m = zPauli m`). -/
def pauliOp {n : ℕ} (x z : Word n) : Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun a b =>
    if b = a + x then (∏ i : Fin n, sGate (x i * z i)) * walsh z a else 0

theorem pauliOp_zero_left {n : ℕ} (z : Word n) : pauliOp 0 z = zPauli z := by
  ext a b
  simp only [pauliOp, zPauli, Matrix.of_apply, Matrix.diagonal_apply, Pi.zero_apply, zero_mul,
    sGate, ↓reduceIte, Finset.prod_const_one, one_mul, add_zero]
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

theorem pauliOp_zero_zero (n : ℕ) : pauliOp (0 : Word n) 0 = 1 := by
  rw [pauliOp_zero_left]
  ext a b
  simp only [zPauli, Matrix.diagonal_apply, Matrix.one_apply, walsh, dot, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, AddChar.map_zero_eq_one]

theorem pauliOp_hermitian {n : ℕ} (x z : Word n) : (pauliOp x z)ᴴ = pauliOp x z := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, Matrix.of_apply]
  by_cases h : b = a + x
  · have h' : a = b + x := (word_eq_add_iff a b x).mp h
    rw [ite_eq_left h', ite_eq_left h, star_mul', star_prod, walsh_star, h, walsh_add]
    have hph : (∏ i : Fin n, star (sGate (x i * z i))) * walsh z x =
        ∏ i : Fin n, sGate (x i * z i) := by
      rw [walsh, dot, ← prod_sign_eq_sign_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_comm (z i) (x i), star_sGate_mul_sign]
    calc
      (∏ i : Fin n, star (sGate (x i * z i))) * (walsh z a * walsh z x)
          = ((∏ i : Fin n, star (sGate (x i * z i))) * walsh z x) * walsh z a := by ring
      _ = (∏ i : Fin n, sGate (x i * z i)) * walsh z a := by rw [hph]
  · have h' : a ≠ b + x := fun hc => h ((word_eq_add_iff a b x).mpr hc)
    simp [h, h']

theorem pauliOp_sq {n : ℕ} (x z : Word n) : pauliOp x z * pauliOp x z = 1 := by
  ext a c
  simp only [Matrix.mul_apply, pauliOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (a + x)]
  · rw [ite_eq_left rfl]
    by_cases h : a = c
    · subst h
      have hax : a = a + x + x := by simp [add_assoc, word_add_self]
      rw [ite_eq_left hax, ite_eq_left rfl, walsh_add]
      have hsq : (∏ i : Fin n, sGate (x i * z i)) * (∏ i : Fin n, sGate (x i * z i)) =
          walsh z x := by
        rw [← Finset.prod_mul_distrib, walsh, dot, ← prod_sign_eq_sign_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [sGate_sq, mul_comm]
      calc
        (∏ i : Fin n, sGate (x i * z i)) * walsh z a *
            ((∏ i : Fin n, sGate (x i * z i)) * (walsh z a * walsh z x))
            = ((∏ i : Fin n, sGate (x i * z i)) * (∏ i : Fin n, sGate (x i * z i))) *
                (walsh z a * walsh z a) * walsh z x := by ring
        _ = walsh z x * 1 * walsh z x := by rw [hsq, walsh_sq]
        _ = 1 := by rw [mul_one, walsh_sq]
    · have hne : c ≠ a + x + x := by
        intro hc
        apply h
        simpa [add_assoc, word_add_self] using hc.symm
      rw [ite_eq_right hne, ite_eq_right h, mul_zero]
  · intro b _ hb
    rw [ite_eq_right hb, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem pauliOp_trace_mul {n : ℕ} (x z x' z' : Word n) :
    (pauliOp x z * pauliOp x' z').trace =
      if x = x' ∧ z = z' then (2 : ℂ) ^ n else 0 := by
  by_cases h : x = x' ∧ z = z'
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, pauliOp_sq, Matrix.trace_one, Fintype.card_pi]
    simp
  · rw [ite_eq_right h]
    by_cases hx : x = x'
    · subst hx
      have hz : z ≠ z' := fun hzz => h ⟨rfl, hzz⟩
      have hne : z + z' ≠ 0 := by
        intro h0
        apply hz
        have h1 : z + z' + z' = z' := by rw [h0, zero_add]
        simpa [add_assoc, word_add_self] using h1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliOp, Matrix.of_apply]
      have hterm (a : Word n) :
          (∑ b : Word n,
            (if b = a + x then (∏ i : Fin n, sGate (x i * z i)) * walsh z a else 0) *
            (if a = b + x then (∏ i : Fin n, sGate (x i * z' i)) * walsh z' b else 0)) =
          ((∏ i : Fin n, sGate (x i * z i)) * (∏ i : Fin n, sGate (x i * z' i)) * walsh z' x) *
            walsh (z + z') a := by
        rw [Finset.sum_eq_single (a + x)]
        · have hax : a = a + x + x := by simp [add_assoc, word_add_self]
          rw [ite_eq_left rfl, ite_eq_left hax, walsh_add]
          have hpair : walsh z a * walsh z' a = walsh (z + z') a := by
            rw [walsh_comm z, walsh_comm z', ← walsh_add, walsh_comm]
          calc
            (∏ i : Fin n, sGate (x i * z i)) * walsh z a *
                ((∏ i : Fin n, sGate (x i * z' i)) * (walsh z' a * walsh z' x))
                = ((∏ i : Fin n, sGate (x i * z i)) * (∏ i : Fin n, sGate (x i * z' i)) *
                    walsh z' x) * (walsh z a * walsh z' a) := by ring
            _ = _ := by rw [hpair]
        · intro b _ hb; rw [ite_eq_right hb, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hterm]
      rw [← Finset.mul_sum, walsh_sum, ite_eq_right hne, mul_zero]
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliOp, Matrix.of_apply]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = a + x
      · subst hb
        have hne : a ≠ a + x + x' := by
          intro heq
          apply hx
          have h1 : x + x' = 0 := by
            calc
              x + x' = (a + a) + (x + x') := by rw [word_add_self, zero_add]
              _ = (a + x + x') + a := by abel
              _ = a + a := by rw [← heq]
              _ = 0 := word_add_self a
          have h2 : x + x' + x' = x' := by rw [h1, zero_add]
          simpa [add_assoc, word_add_self] using h2
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hb, zero_mul]

theorem pauliOp_trace {n : ℕ} (x z : Word n) :
    (pauliOp x z).trace = if x = 0 ∧ z = 0 then (2 : ℂ) ^ n else 0 := by
  have h := pauliOp_trace_mul x z 0 0
  rw [pauliOp_zero_zero, Matrix.mul_one] at h
  exact h

/-- Complete `n`-qubit Pauli operator expansion on `Matrix (Word n) (Word n) ℂ`. -/
theorem pauliOp_expansion {n : ℕ} (A : Matrix (Word n) (Word n) ℂ) :
    A = ((1 / (2 : ℂ) ^ n)) • ∑ x : Word n, ∑ z : Word n,
      (pauliOp x z * A).trace • pauliOp x z := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (a + b)]
  · have htr (z : Word n) :
        (pauliOp (a + b) z * A).trace =
          ∑ d : Word n, star (pauliOp (a + b) z d (d + (a + b))) * A d (d + (a + b)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single (d + (a + b))]
      · have hh := congrFun (congrFun (pauliOp_hermitian (a + b) z) (d + (a + b))) d
        simp only [Matrix.conjTranspose_apply] at hh
        rw [← hh]
      · intro c _ hc
        have hne : d ≠ c + (a + b) := by
          intro h
          apply hc
          calc
            c = c + ((a + b) + (a + b)) := by rw [word_add_self, add_zero]
            _ = (c + (a + b)) + (a + b) := by rw [← add_assoc]
            _ = d + (a + b) := by rw [← h]
        simp only [pauliOp, Matrix.of_apply, ite_eq_right hne, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [htr, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (d : Word n) :
        (∑ z : Word n,
          star (pauliOp (a + b) z d (d + (a + b))) * A d (d + (a + b)) *
            pauliOp (a + b) z a b) =
        A d (d + (a + b)) * (if d = a then (2 : ℂ) ^ n else 0) := by
      have hab : b = a + (a + b) := by rw [← add_assoc, word_add_self, zero_add]
      have hterm (z : Word n) :
          star (pauliOp (a + b) z d (d + (a + b))) * A d (d + (a + b)) *
            pauliOp (a + b) z a b =
          A d (d + (a + b)) * walsh (d + a) z := by
        have hp1 : pauliOp (a + b) z d (d + (a + b)) =
            (∏ i : Fin n, sGate ((a + b) i * z i)) * walsh z d := by
          unfold pauliOp; rw [Matrix.of_apply, ite_eq_left rfl]
        have hp2 : pauliOp (a + b) z a b =
            (∏ i : Fin n, sGate ((a + b) i * z i)) * walsh z a := by
          unfold pauliOp; rw [Matrix.of_apply, ite_eq_left hab]
        rw [hp1, hp2, star_mul', star_prod, walsh_star]
        have hprod : (∏ i : Fin n, star (sGate ((a + b) i * z i))) *
            (∏ i : Fin n, sGate ((a + b) i * z i)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ => star_sGate_mul_self _
        have hpair : walsh z d * walsh z a = walsh (d + a) z := by
          rw [← walsh_add, walsh_comm]
        calc
          (∏ i : Fin n, star (sGate ((a + b) i * z i))) * walsh z d * A d (d + (a + b)) *
              ((∏ i : Fin n, sGate ((a + b) i * z i)) * walsh z a)
              = A d (d + (a + b)) *
                  ((∏ i : Fin n, star (sGate ((a + b) i * z i))) *
                    (∏ i : Fin n, sGate ((a + b) i * z i))) *
                  (walsh z d * walsh z a) := by ring
          _ = A d (d + (a + b)) * walsh (d + a) z := by rw [hprod, mul_one, hpair]
      simp_rw [hterm]
      rw [← Finset.mul_sum, walsh_sum]
      have hiff : d + a = 0 ↔ d = a := by
        constructor
        · intro h0
          have h1 : d + a + a = a := by rw [h0, zero_add]
          simpa [add_assoc, word_add_self] using h1
        · rintro rfl; exact word_add_self d
      simp [hiff]
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · have hab : a + (a + b) = b := by rw [← add_assoc, word_add_self, zero_add]
      have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
      rw [ite_eq_left rfl, hab]
      field_simp [h2]
    · intro d _ hd; rw [ite_eq_right hd, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx
    refine Finset.sum_eq_zero fun z _ => ?_
    have hne : b ≠ a + x := by
      intro hb
      apply hx
      have h1 : a + b = x := by rw [hb, ← add_assoc, word_add_self, zero_add]
      exact h1.symm
    simp [pauliOp, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ## Section 2: Lemma 1 (Eqs. (A1)–(A4)) — Dephasing channel as Pauli stabilizer twirl -/

/-- Appendix A Eq. (A2): computational-basis projector expanded in the diagonal `Z_m` basis. -/
theorem compProj_eq_zPauli_sum {n : ℕ} (b : Word n) :
    Matrix.single b b (1 : ℂ) =
      ((1 / (2 : ℂ) ^ n)) • ∑ m : Word n, walsh b m • zPauli m := by
  ext x y
  simp only [Matrix.single, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, zPauli,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hsum : (∑ m : Word n, walsh b m * walsh m x) = if b = x then (2 : ℂ) ^ n else 0 := by
      have hpair (m : Word n) : walsh b m * walsh m x = walsh (b + x) m := by
        rw [walsh_comm m x, walsh_comm b m, walsh_comm x m, ← walsh_add, walsh_comm]
      simp_rw [hpair]
      rw [walsh_sum]
      have hiff : b + x = 0 ↔ b = x := by
        constructor
        · intro h0
          have h1 : b + x + x = x := by rw [h0, zero_add]
          simpa [add_assoc, word_add_self] using h1
        · rintro rfl; exact word_add_self b
      simp [hiff]
    rw [hsum]
    by_cases hbx : x = b
    · subst hbx
      have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
      simp [h2]
    · have hne : b ≠ x := Ne.symm hbx
      simp [hne]
  · simp only [ite_eq_right hxy, Finset.sum_const_zero, mul_zero]
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hxy (h1.symm.trans h2)

/-- Appendix A Eq. (A3): rotated measurement projector `Φ_{U,b} = U† |b⟩⟨b| U` expanded in the
stabilizer group `S_m = U† Z_m U`. -/
theorem cliffordProj_eq_stabilizer_sum {n : ℕ} (U : Matrix (Word n) (Word n) ℂ) (b : Word n) :
    Uᴴ * Matrix.single b b (1 : ℂ) * U =
      ((1 / (2 : ℂ) ^ n)) • ∑ m : Word n, walsh b m • (Uᴴ * zPauli m * U) := by
  rw [compProj_eq_zPauli_sum b, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Measurement dephasing channel `M(ρ | U) = ∑_b Tr(ρ U† |b⟩⟨b| U) · U† |b⟩⟨b| U` for a single
unitary setting `U` (Eq. (1) / Appendix A Eq. (A4)). -/
def dephasingChannel {n : ℕ} (U : Matrix (Word n) (Word n) ℂ)
    (ρ : Matrix (Word n) (Word n) ℂ) : Matrix (Word n) (Word n) ℂ :=
  ∑ b : Word n, (ρ * (Uᴴ * Matrix.single b b (1 : ℂ) * U)).trace •
    (Uᴴ * Matrix.single b b (1 : ℂ) * U)

/-- Lemma 1 (Appendix A Eq. (A4)): for EVERY `n`-qubit matrix `U`, the projective dephasing channel
`M(ρ | U)` equals the Pauli stabilizer twirl `2^{-n} ∑_m Tr(ρ S_m) S_m` where `S_m = U† Z_m U`. -/
theorem dephasingChannel_eq_stabilizer_twirl {n : ℕ} (U ρ : Matrix (Word n) (Word n) ℂ) :
    dephasingChannel U ρ =
      ((1 / (2 : ℂ) ^ n)) • ∑ m : Word n,
        (ρ * (Uᴴ * zPauli m * U)).trace • (Uᴴ * zPauli m * U) := by
  unfold dephasingChannel
  simp_rw [cliffordProj_eq_stabilizer_sum U]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul,
    smul_smul, Finset.smul_sum]
  have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
  ext a c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hreord :
      (∑ b : Word n,
        ∑ m : Word n,
          (∑ x : Word n, 1 / (2 : ℂ) ^ n * walsh b x * (ρ * (Uᴴ * zPauli x * U)).trace) *
            (1 / (2 : ℂ) ^ n * walsh b m) * (Uᴴ * zPauli m * U) a c) =
      (1 / (2 : ℂ) ^ n) * (1 / (2 : ℂ) ^ n) *
        ∑ m : Word n, ∑ x : Word n,
          ((ρ * (Uᴴ * zPauli x * U)).trace * (Uᴴ * zPauli m * U) a c) *
            (∑ b : Word n, walsh (x + m) b) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    have hpair : walsh b x * walsh b m = walsh (x + m) b := by
      rw [← walsh_add, walsh_comm]
    calc
      1 / (2 : ℂ) ^ n * walsh b x * (ρ * (Uᴴ * zPauli x * U)).trace *
          (1 / (2 : ℂ) ^ n * walsh b m) * (Uᴴ * zPauli m * U) a c
          = 1 / (2 : ℂ) ^ n * (1 / (2 : ℂ) ^ n) *
              ((ρ * (Uᴴ * zPauli x * U)).trace * (Uᴴ * zPauli m * U) a c *
                (walsh b x * walsh b m)) := by ring
      _ = 1 / (2 : ℂ) ^ n * (1 / (2 : ℂ) ^ n) *
              ((ρ * (Uᴴ * zPauli x * U)).trace * (Uᴴ * zPauli m * U) a c *
                walsh (x + m) b) := by rw [hpair]
  rw [hreord]
  have hinner (m : Word n) :
      (∑ x : Word n,
        (ρ * (Uᴴ * zPauli x * U)).trace * (Uᴴ * zPauli m * U) a c *
          ∑ b : Word n, walsh (x + m) b) =
      (2 : ℂ) ^ n * ((ρ * (Uᴴ * zPauli m * U)).trace * (Uᴴ * zPauli m * U) a c) := by
    simp_rw [walsh_sum]
    rw [Finset.sum_eq_single m]
    · rw [ite_eq_left (word_add_self m)]; ring
    · intro x _ hx
      have hne : x + m ≠ 0 := by
        intro h0
        apply hx
        have h1 : x + m + m = m := by rw [h0, zero_add]
        simpa [add_assoc, word_add_self] using h1
      rw [ite_eq_right hne, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner, ← Finset.mul_sum, mul_assoc]
  rw [← Finset.mul_sum]
  field_simp [h2]

/-- Phase-invariance corollary of Lemma 1 (§III p. 3): two unitaries generating the same
phase-free stabilizer set `{± U† Z_m U}` induce the identical measurement dephasing channel. -/
theorem dephasingChannel_eq_of_stabilizer_equiv {n : ℕ}
    (U V : Matrix (Word n) (Word n) ℂ)
    (π : Word n ≃ Word n) (s : Word n → ℂ) (hs : ∀ m, s m ^ 2 = 1)
    (hconj : ∀ m, Vᴴ * zPauli (π m) * V = s m • (Uᴴ * zPauli m * U))
    (ρ : Matrix (Word n) (Word n) ℂ) :
    dephasingChannel V ρ = dephasingChannel U ρ := by
  rw [dephasingChannel_eq_stabilizer_twirl V ρ, dephasingChannel_eq_stabilizer_twirl U ρ]
  refine congrArg (((1 / (2 : ℂ) ^ n)) • ·) ?_
  symm
  refine Fintype.sum_equiv π _ _ fun m => ?_
  rw [hconj m, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
  have hsq : s m * (ρ * (Uᴴ * zPauli m * U)).trace * s m = (ρ * (Uᴴ * zPauli m * U)).trace := by
    calc
      s m * (ρ * (Uᴴ * zPauli m * U)).trace * s m
          = s m ^ 2 * (ρ * (Uᴴ * zPauli m * U)).trace := by ring
      _ = (ρ * (Uᴴ * zPauli m * U)).trace := by rw [hs m, one_mul]
  rw [hsq]

/-! ## Section 3: Proposition 1 & Task 1 — Lower bound `|E| ≥ 2^n + 1` via `SettingMinimum` -/

/-- A Clifford measurement setting on `n` qubits: a unitary `U` whose Heisenberg action maps every
computational `Z_m` string to a signed Hermitian Pauli operator `s m • pauliOp (xU m) (zU m)`. -/
structure CliffordSetting (n : ℕ) where
  unitary : Matrix (Word n) (Word n) ℂ
  isUnitary : unitaryᴴ * unitary = 1
  xLab : Word n → Word n
  zLab : Word n → Word n
  signPhase : Word n → ℂ
  signPhase_sq : ∀ m, signPhase m ^ 2 = 1
  heisenberg : ∀ m, unitaryᴴ * zPauli m * unitary = signPhase m • pauliOp (xLab m) (zLab m)

/-- Bijection between `(Word n × Word n)` and upstream `SettingMinimum.PauliWord n = Fin n → Fin 4`. -/
def pauliLabelEquiv (n : ℕ) : (Word n × Word n) ≃ PauliWord n where
  toFun p i :=
    match (p.1 i).val, (p.2 i).val with
    | 0, 0 => 0
    | 0, _ => 1
    | _, 0 => 2
    | _, _ => 3
  invFun w :=
    (fun i => if (w i).val = 2 ∨ (w i).val = 3 then 1 else 0,
     fun i => if (w i).val = 1 ∨ (w i).val = 3 then 1 else 0)
  left_inv := by
    rintro ⟨x, z⟩
    ext i
    · rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (z i) with hz | hz <;>
        simp [hx, hz]
    · rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (z i) with hz | hz <;>
        simp [hx, hz]
  right_inv := by
    intro w
    funext i
    have h4 : ∀ c : Fin 4,
        (match (if c.val = 2 ∨ c.val = 3 then (1 : ZMod 2) else 0).val,
               (if c.val = 1 ∨ c.val = 3 then (1 : ZMod 2) else 0).val with
         | 0, 0 => (0 : Fin 4)
         | 0, _ => 1
         | _, 0 => 2
         | _, _ => 3) = c := by decide
    exact h4 (w i)

theorem pauliLabelEquiv_zero (n : ℕ) : pauliLabelEquiv n (0, 0) = identityWord n := by
  funext i
  simp [pauliLabelEquiv, identityWord]

/-- The finite set of non-identity phase-free Pauli labels stabilized by a Clifford setting `S`. -/
def visiblePaulis {n : ℕ} (S : CliffordSetting n) : Finset (PauliWord n) :=
  (Finset.univ.erase (0 : Word n)).image (fun m => pauliLabelEquiv n (S.xLab m, S.zLab m))

theorem cliffordSetting_label_injective {n : ℕ} (S : CliffordSetting n) :
    Function.Injective (fun m => (S.xLab m, S.zLab m)) := by
  intro m1 m2 h
  by_contra hne
  have hL : ((S.signPhase m1 • pauliOp (S.xLab m1) (S.zLab m1)) *
      (S.signPhase m2 • pauliOp (S.xLab m2) (S.zLab m2))).trace =
      (S.signPhase m1 * S.signPhase m2) * (2 : ℂ) ^ n := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, pauliOp_trace_mul]
    have hp : S.xLab m1 = S.xLab m2 ∧ S.zLab m1 = S.zLab m2 := Prod.mk.inj h
    rw [ite_eq_left hp]
    ring
  have hR : ((S.unitaryᴴ * zPauli m1 * S.unitary) *
      (S.unitaryᴴ * zPauli m2 * S.unitary)).trace = 0 := by
    have hmul : (S.unitaryᴴ * zPauli m1 * S.unitary) * (S.unitaryᴴ * zPauli m2 * S.unitary) =
        S.unitaryᴴ * (zPauli m1 * zPauli m2) * S.unitary := by
      calc
        (S.unitaryᴴ * zPauli m1 * S.unitary) * (S.unitaryᴴ * zPauli m2 * S.unitary)
            = S.unitaryᴴ * zPauli m1 * (S.unitary * S.unitaryᴴ) * zPauli m2 * S.unitary := by
          simp only [Matrix.mul_assoc]
        _ = S.unitaryᴴ * (zPauli m1 * zPauli m2) * S.unitary := by
          rw [mul_eq_one_comm.mp S.isUnitary, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp S.isUnitary,
      Matrix.one_mul, ← pauliOp_zero_left m1, ← pauliOp_zero_left m2, pauliOp_trace_mul,
      ite_eq_right (by intro ⟨_, hm⟩; exact hne hm)]
  rw [S.heisenberg m1, S.heisenberg m2, hL] at hR
  have hzero : (S.signPhase m1 * S.signPhase m2) * (2 : ℂ) ^ n = 0 := hR
  have hs1 : S.signPhase m1 ≠ 0 := by
    intro hz; have := S.signPhase_sq m1; rw [hz] at this; norm_num at this
  have hs2 : S.signPhase m2 ≠ 0 := by
    intro hz; have := S.signPhase_sq m2; rw [hz] at this; norm_num at this
  have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
  exact absurd hzero (mul_ne_zero (mul_ne_zero hs1 hs2) h2)

theorem cliffordSetting_zero_label {n : ℕ} (S : CliffordSetting n) :
    S.xLab 0 = 0 ∧ S.zLab 0 = 0 := by
  have hz0 : zPauli (0 : Word n) = 1 := by
    rw [← pauliOp_zero_left, pauliOp_zero_zero]
  have h0 := S.heisenberg 0
  rw [hz0, Matrix.mul_one, S.isUnitary] at h0
  have htr := congrArg Matrix.trace h0
  rw [Matrix.trace_one, Matrix.trace_smul, pauliOp_trace, Fintype.card_pi, smul_eq_mul] at htr
  by_contra hne
  rw [ite_eq_right hne, mul_zero] at htr
  simp only [Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ,
    Nat.cast_pow, Nat.cast_ofNat] at htr
  exact absurd htr (two_pow_ne_zero n)

theorem visiblePaulis_card_le {n : ℕ} (S : CliffordSetting n) :
    (visiblePaulis S).card ≤ 2 ^ n - 1 := by
  unfold visiblePaulis
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
  simp

/-- Action of a single Clifford setting's dephasing channel on a non-identity Hermitian Pauli:
eigenvalue `1` if the Pauli is stabilized by `S` (i.e. in `visiblePaulis S`), and `0` otherwise. -/
theorem dephasingChannel_pauliOp {n : ℕ} (S : CliffordSetting n)
    (x z : Word n) (hne : (x, z) ≠ (0, 0)) :
    dephasingChannel S.unitary (pauliOp x z) =
      (if pauliLabelEquiv n (x, z) ∈ visiblePaulis S then (1 : ℂ) else 0) • pauliOp x z := by
  rw [dephasingChannel_eq_stabilizer_twirl]
  simp_rw [S.heisenberg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul,
    pauliOp_trace_mul]
  have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
  by_cases hmem : pauliLabelEquiv n (x, z) ∈ visiblePaulis S
  · rw [ite_eq_left hmem]
    unfold visiblePaulis at hmem
    rcases Finset.mem_image.mp hmem with ⟨m₀, _, hm₀⟩
    have hlab : (S.xLab m₀, S.zLab m₀) = (x, z) := (pauliLabelEquiv n).injective hm₀
    have hx0 : S.xLab m₀ = x := (Prod.mk.inj hlab).1
    have hz0 : S.zLab m₀ = z := (Prod.mk.inj hlab).2
    rw [Finset.sum_eq_single m₀]
    · rw [hx0, hz0, ite_eq_left ⟨rfl, rfl⟩, smul_smul]
      have hc : (1 / (2 : ℂ) ^ n) * (S.signPhase m₀ * (2 : ℂ) ^ n * S.signPhase m₀) = 1 := by
        calc
          (1 / (2 : ℂ) ^ n) * (S.signPhase m₀ * (2 : ℂ) ^ n * S.signPhase m₀)
              = (S.signPhase m₀ ^ 2) * ((2 : ℂ) ^ n / (2 : ℂ) ^ n) := by ring
          _ = 1 := by rw [S.signPhase_sq m₀, div_self h2, one_mul]
      rw [hc]
    · intro m _ hm
      have hne_lab : ¬ (x = S.xLab m ∧ z = S.zLab m) := by
        intro ⟨h1, h2'⟩
        apply hm
        exact cliffordSetting_label_injective S
          (Prod.ext (h1.symm.trans hx0.symm) (h2'.symm.trans hz0.symm))
      rw [ite_eq_right hne_lab, mul_zero, zero_mul, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hmem]
    have hsum0 : (∑ m : Word n,
        (S.signPhase m * (if x = S.xLab m ∧ z = S.zLab m then (2 : ℂ) ^ n else 0) *
          S.signPhase m) • pauliOp (S.xLab m) (S.zLab m)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne_lab : ¬ (x = S.xLab m ∧ z = S.zLab m) := by
        intro ⟨h1, h2'⟩
        by_cases hm0 : m = 0
        · subst hm0
          have hz0 := cliffordSetting_zero_label S
          exact hne (Prod.ext (h1.trans hz0.1) (h2'.trans hz0.2))
        · apply hmem
          unfold visiblePaulis
          exact Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩,
            by rw [h1, h2']⟩
      rw [ite_eq_right hne_lab, mul_zero, zero_mul, zero_smul]
    rw [hsum0, smul_zero, zero_smul]

/-- Proposition 1 & Task 1 (Appendix A Eq. (A6)): if a nonempty finite ensemble `E` of Clifford
measurement settings reproduces the full Clifford depolarizing channel
`(1 / (2^n + 1)) • (ρ + Tr(ρ) • 1)` uniformly across all operators `ρ`, then:
1. every non-identity Pauli label satisfies the exact Eq. (A6) response count
   `(2^n + 1) * |{S ∈ E : P ∈ visiblePaulis S}| = |E|`, and
2. `2^n + 1 ≤ |E|` (via upstream `Qatlib.Papers.MinCliffMUB24.SettingMinimum.pauli_response_minimum`). -/
theorem minimal_clifford_cardinality_lower_bound {n : ℕ} {Setting : Type} [DecidableEq Setting]
    (hn : 0 < n) (E : Finset Setting) (hE : E.Nonempty) (U : Setting → CliffordSetting n)
    (hchan : ∀ ρ : Matrix (Word n) (Word n) ℂ,
      ((1 / (E.card : ℂ)) • ∑ s ∈ E, dephasingChannel (U s).unitary ρ) =
        ((1 / ((2 : ℂ) ^ n + 1)) • (ρ + ρ.trace • (1 : Matrix (Word n) (Word n) ℂ)))) :
    (∀ P : PauliWord n, P ≠ identityWord n →
      (2 ^ n + 1) * (E.filter (fun s => P ∈ visiblePaulis (U s))).card = E.card) ∧
    2 ^ n + 1 ≤ E.card := by
  have hresp : ∀ P : PauliWord n, P ≠ identityWord n →
      (2 ^ n + 1) * (E.filter (fun s => P ∈ visiblePaulis (U s))).card = E.card := by
    intro P hP
    let xz := (pauliLabelEquiv n).symm P
    have hxz : pauliLabelEquiv n xz = P := (pauliLabelEquiv n).apply_symm_apply P
    have hne : xz ≠ (0, 0) := by
      intro h0
      apply hP
      rw [← hxz, h0, pauliLabelEquiv_zero]
    have htr0 : (pauliOp xz.1 xz.2).trace = 0 := by
      rw [pauliOp_trace, ite_eq_right (fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2))]
    have hc := hchan (pauliOp xz.1 xz.2)
    rw [htr0, zero_smul, add_zero] at hc
    have hL : (∑ s ∈ E, dephasingChannel (U s).unitary (pauliOp xz.1 xz.2)) =
        (((E.filter (fun s => P ∈ visiblePaulis (U s))).card : ℂ)) • pauliOp xz.1 xz.2 := by
      have hterm (s : Setting) :
          dephasingChannel (U s).unitary (pauliOp xz.1 xz.2) =
            (if P ∈ visiblePaulis (U s) then (1 : ℂ) else 0) • pauliOp xz.1 xz.2 := by
        simpa [hxz] using dephasingChannel_pauliOp (U s) xz.1 xz.2 hne
      simp_rw [hterm, ← Finset.sum_smul]
      congr 1
      rw [Finset.sum_boole]
    rw [hL, smul_smul] at hc
    have hpair := congrArg (fun M => (pauliOp xz.1 xz.2 * M).trace) hc
    simp only [Matrix.mul_smul, Matrix.trace_smul, pauliOp_sq, Matrix.trace_one, Fintype.card_pi,
      Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, smul_eq_mul] at hpair
    have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
    have hscalar :
        (1 / (E.card : ℂ)) * ((E.filter (fun s => P ∈ visiblePaulis (U s))).card : ℂ) =
          1 / ((2 : ℂ) ^ n + 1) :=
      mul_right_cancel₀ h2 hpair
    have hE0 : (E.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
    have hD0 : (2 : ℂ) ^ n + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 ^ n))
    have hcross :
        (((2 ^ n + 1) * (E.filter (fun s => P ∈ visiblePaulis (U s))).card : ℕ) : ℂ) =
          (E.card : ℂ) := by
      push_cast
      field_simp [hE0, hD0] at hscalar
      linear_combination hscalar
    exact Nat.cast_injective hcross
  refine ⟨hresp, pauli_response_minimum n hn E hE (fun s => visiblePaulis (U s))
    (fun s _ => visiblePaulis_card_le (U s)) hresp⟩

/-! ## Section 4: Proposition 2, Observation 2, and Unified `2^n + 1` Finite-Field Sampler -/

/-- Each S/CZ/H measurement circuit `circuit D` is unitary (`(circuit D)ᴴ * circuit D = 1`). -/
theorem circuit_unitary {n : ℕ} (D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (circuit D)ᴴ * circuit D = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hsum : (∑ b : Word n, star (circuit D b x) * circuit D b y) =
      (∑ b : Word n, effect D b) x y := by
    simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun b _ => circuit_effect D b x y
  rw [hsum, effect_complete]

/-- Exact Heisenberg stabilizer action of the synthesized S/CZ/H circuit `circuit D` on `Z_m`
(Proposition 2 Eq. (8) & Appendix B.2): for every symmetric binary tableau `D` and every `m`,
`(circuit D)ᴴ * Z_m * circuit D = s • pauliOp m (row D m)` with a real sign `s` (`s^2 = 1`). -/
theorem circuit_heisenberg_zPauli {n : ℕ} (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : ∀ i j, D i j = D j i) (m : Word n) :
    let s : ℂ := phase D m * star (∏ i : Fin n, sGate (m i * row D m i))
    s ^ 2 = 1 ∧ (circuit D)ᴴ * zPauli m * circuit D = s • pauliOp m (row D m) := by
  dsimp only
  have hdiag_dot : dot m (row D m) = ∑ i : Fin n, D i i * m i := by
    unfold dot row
    simp_rw [Finset.mul_sum]
    have hsplit (i : Fin n) :
        (∑ j : Fin n, m i * (m j * D j i)) =
          D i i * m i + ∑ j : Fin n, if j = i then 0 else m i * m j * D j i := by
      have hm2 : m i * (m i * D i i) = D i i * m i := by
        rcases zmod2_cases (m i) with h | h <;> simp [h]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hm2]
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hoff : (∑ i : Fin n, ∑ j : Fin n, if j = i then (0 : ZMod 2) else m i * m j * D j i) = 0 := by
      have hsym : ∀ i j : Fin n,
          (if j = i then (0 : ZMod 2) else m i * m j * D j i) =
            (if i = j then (0 : ZMod 2) else m j * m i * D i j) := by
        intro i j
        by_cases h : j = i
        · subst h; simp
        · have h' : i ≠ j := Ne.symm h
          rw [ite_eq_right h, ite_eq_right h', hs j i]
          ring
      have hlt : ∀ i j : Fin n,
          (if j = i then (0 : ZMod 2) else m i * m j * D j i) =
            (if i < j then m i * m j * D j i else 0) +
            (if j < i then m i * m j * D j i else 0) := by
        intro i j
        rcases lt_trichotomy i j with h | h | h
        · simp [h, h.ne', h.not_gt]
        · subst h; simp
        · simp [h, h.ne, h.not_gt]
      simp_rw [hlt, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then m i * m j * D j i else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j then m i * m j * D j i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i < j
        · rw [ite_eq_left h, ite_eq_left h, hs i j]; ring
        · rw [ite_eq_right h, ite_eq_right h]
      rw [hswap]
      exact CharTwo.add_self_eq_zero _
    rw [hoff, add_zero]
  have hsq : (phase D m * star (∏ i : Fin n, sGate (m i * row D m i))) ^ 2 = 1 := by
    rw [pow_two]
    have hph2 : phase D m * phase D m = sign (∑ i : Fin n, D i i * m i) := by
      unfold phase
      have hsgn : sign (upper D m m) * sign (upper D m m) = 1 := by
        rcases zmod2_cases (upper D m m) with h | h <;> norm_num [sign, h]
      calc
        (∏ i, sGate (D i i * m i)) * sign (upper D m m) *
            ((∏ i, sGate (D i i * m i)) * sign (upper D m m))
            = ((∏ i, sGate (D i i * m i)) * (∏ i, sGate (D i i * m i))) *
                (sign (upper D m m) * sign (upper D m m)) := by ring
        _ = (∏ i, sign (D i i * m i)) * 1 := by
          rw [← Finset.prod_mul_distrib, hsgn]
          congr 1
          exact Finset.prod_congr rfl fun i _ => sGate_sq _
        _ = sign (∑ i, D i i * m i) := by rw [mul_one, prod_sign_eq_sign_sum]
    have hst2 : star (∏ i : Fin n, sGate (m i * row D m i)) *
        star (∏ i : Fin n, sGate (m i * row D m i)) = sign (dot m (row D m)) := by
      rw [star_prod, ← Finset.prod_mul_distrib, dot, ← prod_sign_eq_sign_sum]
      exact Finset.prod_congr rfl fun i _ => star_sGate_sq _
    calc
      phase D m * star (∏ i : Fin n, sGate (m i * row D m i)) *
          (phase D m * star (∏ i : Fin n, sGate (m i * row D m i)))
          = (phase D m * phase D m) *
              (star (∏ i : Fin n, sGate (m i * row D m i)) *
                star (∏ i : Fin n, sGate (m i * row D m i))) := by ring
      _ = sign (∑ i : Fin n, D i i * m i) * sign (∑ i : Fin n, D i i * m i) := by
        rw [hph2, hst2, hdiag_dot]
      _ = 1 := by
        rcases zmod2_cases (∑ i : Fin n, D i i * m i) with h | h <;> norm_num [sign, h]
  refine ⟨hsq, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, zPauli, Matrix.diagonal_apply,
    Matrix.smul_apply, pauliOp, Matrix.of_apply, smul_eq_mul]
  have hinner (c : Word n) :
      (∑ x : Word n, star (circuit D x a) * (if x = c then walsh m x else 0)) * circuit D c b =
      star (circuit D c a) * walsh m c * circuit D c b := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hterm (c : Word n) :
      star (circuit D c a) * walsh m c * circuit D c b =
      (star (phase D a) * phase D b / (2 : ℂ) ^ n) * walsh (a + b + m) c := by
    simp only [circuit_entry, amplitude, star_div₀, star_pow, star_mul', Complex.star_def,
      Complex.conj_ofReal, walsh_star]
    have hpow : (Real.sqrt 2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) ^ n = (2 : ℂ) ^ n := by
      rw [← mul_pow, hsqrt]
    have hwal : walsh c a * walsh m c * walsh c b = walsh (a + b + m) c := by
      rw [walsh_comm m c, ← walsh_add, ← walsh_add, walsh_comm,
        show a + m + b = a + b + m by abel]
    calc
      star (phase D a) * walsh c a / (Real.sqrt 2 : ℂ) ^ n * walsh m c *
          (phase D b * walsh c b / (Real.sqrt 2 : ℂ) ^ n)
          = (star (phase D a) * phase D b / ((Real.sqrt 2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) ^ n)) *
              (walsh c a * walsh m c * walsh c b) := by ring
      _ = (star (phase D a) * phase D b / (2 : ℂ) ^ n) * walsh (a + b + m) c := by
        rw [hpow, hwal]
  simp_rw [hterm, ← Finset.mul_sum, walsh_sum]
  have hiff : a + b + m = 0 ↔ b = a + m := by
    constructor
    · intro h0
      have h1 : a + b + m + (a + m) = a + m := by rw [h0, zero_add]
      have h2 : a + b + m + (a + m) = b := by
        calc
          a + b + m + (a + m) = (a + a) + b + (m + m) := by abel
          _ = b := by simp [word_add_self]
      exact h2.symm.trans h1
    · rintro rfl
      calc
        a + (a + m) + m = (a + a) + (m + m) := by abel
        _ = 0 := by simp [word_add_self]
  by_cases hb : b = a + m
  · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb, hb]
    have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
    rw [div_mul_cancel₀ _ h2, phase_add D hs a m]
    have hph : star (phase D a) * (phase D a * phase D m * sign (dot (row D a) m)) =
        phase D m * walsh (row D m) a := by
      have hsym_dot : dot (row D a) m = dot (row D m) a := by
        unfold dot row
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hs i j]; ring
      calc
        star (phase D a) * (phase D a * phase D m * sign (dot (row D a) m))
            = (star (phase D a) * phase D a) * phase D m * sign (dot (row D m) a) := by
          rw [hsym_dot]; ring
        _ = phase D m * walsh (row D m) a := by rw [phase_unit, one_mul]; rfl
    rw [hph]
    have hprod1 : star (∏ i : Fin n, sGate (m i * row D m i)) *
        (∏ i : Fin n, sGate (m i * row D m i)) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => star_sGate_mul_self _
    calc
      phase D m * walsh (row D m) a
          = phase D m * (star (∏ i : Fin n, sGate (m i * row D m i)) *
              (∏ i : Fin n, sGate (m i * row D m i))) * walsh (row D m) a := by
        rw [hprod1, mul_one]
      _ = phase D m * star (∏ i : Fin n, sGate (m i * row D m i)) *
            ((∏ i : Fin n, sGate (m i * row D m i)) * walsh (row D m) a) := by ring
  · rw [ite_eq_right (fun h => hb (hiff.mp h)), ite_eq_right hb, mul_zero, mul_zero]

/-- Explicit `CliffordSetting` for each setting `s : Option K` of the finite-field MUB ensemble
(`none` = computational Z-basis `1`, `some v` = synthesized S/CZ/H circuit `circuit (mask b k v)`). -/
def fieldCliffordSetting {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (s : Option K) : CliffordSetting n :=
  match s with
  | none =>
    { unitary := 1
      isUnitary := by simp
      xLab := fun _ => 0
      zLab := fun m => m
      signPhase := fun _ => 1
      signPhase_sq := fun _ => by norm_num
      heisenberg := fun m => by simp [pauliOp_zero_left] }
  | some v =>
    { unitary := circuit (mask b k v)
      isUnitary := circuit_unitary (mask b k v)
      xLab := fun m => m
      zLab := fun m => row (mask b k v) m
      signPhase := fun m => phase (mask b k v) m *
        star (∏ i : Fin n, sGate (m i * row (mask b k v) m i))
      signPhase_sq := fun m => (circuit_heisenberg_zPauli (mask b k v)
        (fun i j => mask_symmetric b k i j v) m).1
      heisenberg := fun m => (circuit_heisenberg_zPauli (mask b k v)
        (fun i j => mask_symmetric b k i j v) m).2 }

/-- Observation 2 & Proposition 2 (Appendix B.2): every non-identity `n`-qubit Pauli label
`P ≠ I` belongs to `visiblePaulis (fieldCliffordSetting b k s)` for a UNIQUE setting `s : Option K`
(disjoint union of `2^n + 1` commuting classes covering all `4^n - 1` non-identity Paulis). -/
theorem fieldClifford_unique_setting {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (P : PauliWord n) (hP : P ≠ identityWord n) :
    ∃! s : Option K, P ∈ visiblePaulis (fieldCliffordSetting b k s) := by
  let xz := (pauliLabelEquiv n).symm P
  have hxz : pauliLabelEquiv n xz = P := (pauliLabelEquiv n).apply_symm_apply P
  have hne : xz ≠ (0, 0) := by
    intro h0; apply hP; rw [← hxz, h0, pauliLabelEquiv_zero]
  by_cases hx : xz.1 = 0
  · have hz : xz.2 ≠ 0 := fun h0 => hne (Prod.ext hx h0)
    refine ⟨none, ?_, ?_⟩
    · unfold visiblePaulis fieldCliffordSetting
      refine Finset.mem_image.mpr ⟨xz.2, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩, ?_⟩
      change pauliLabelEquiv n (0, xz.2) = P
      rw [← hx]
      exact hxz
    · intro s hs
      cases s with
      | none => rfl
      | some v =>
        unfold visiblePaulis fieldCliffordSetting at hs
        rcases Finset.mem_image.mp hs with ⟨m, hm, heq⟩
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        have hpair : (m, row (mask b k v) m) = xz := (pauliLabelEquiv n).injective (heq.trans hxz.symm)
        have hmx : m = xz.1 := (Prod.mk.inj hpair).1
        exact absurd (hmx.trans hx) hm0
  · obtain ⟨v, hv, hv_uniq⟩ := unique_setting b k xz.1 xz.2 hx
    refine ⟨some v, ?_, ?_⟩
    · unfold visiblePaulis fieldCliffordSetting
      refine Finset.mem_image.mpr ⟨xz.1, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
      have hrow : row (mask b k v) xz.1 = xz.2 := hv
      simpa [hrow] using hxz
    · intro s hs
      cases s with
      | none =>
        unfold visiblePaulis fieldCliffordSetting at hs
        rcases Finset.mem_image.mp hs with ⟨m, _, heq⟩
        have hpair : (0, m) = xz := (pauliLabelEquiv n).injective (heq.trans hxz.symm)
        exact absurd (Prod.mk.inj hpair).1.symm hx
      | some w =>
        congr 1
        unfold visiblePaulis fieldCliffordSetting at hs
        rcases Finset.mem_image.mp hs with ⟨m, _, heq⟩
        have hpair : (m, row (mask b k w) m) = xz := (pauliLabelEquiv n).injective (heq.trans hxz.symm)
        have hmx : m = xz.1 := (Prod.mk.inj hpair).1
        have hmz : row (mask b k w) m = xz.2 := (Prod.mk.inj hpair).2
        subst hmx
        exact hv_uniq w hmz

/-- Cardinality of the complete finite-field MUB setting set equals the lower bound `2^n + 1`. -/
theorem fieldClifford_card {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) :
    Fintype.card (Option K) = 2 ^ n + 1 := by
  have hk : Fintype.card K = 2 ^ n := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_pi]
    simp
  simp [Fintype.card_option, hk]

/-- Proposition 2 (Appendix B.2 & §II.A Eqs. (1)–(4)): the uniform dephasing channel over the
`2^n + 1` concrete finite-field MUB circuits (`1` and `circuit (mask b k v)`) equals the exact
full Clifford depolarizing channel `(2^n + 1)⁻¹ (ρ + Tr(ρ) I)` on every `2^n × 2^n` matrix `ρ`,
and the shadow inverse map `((2^n + 1) • · - Tr(·) • 1)` recovers `ρ` exactly. -/
theorem fieldClifford_uniform_channel {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (ρ : Matrix (Word n) (Word n) ℂ) :
    let chan := ((1 / ((2 : ℂ) ^ n + 1))) •
      ∑ s : Option K, dephasingChannel (fieldCliffordSetting b k s).unitary ρ
    chan = ((1 / ((2 : ℂ) ^ n + 1))) • (ρ + ρ.trace • (1 : Matrix (Word n) (Word n) ℂ)) ∧
      ((2 : ℂ) ^ n + 1) • chan - chan.trace • (1 : Matrix (Word n) (Word n) ℂ) = ρ := by
  dsimp only
  have hlin_sum (s : Option K) (x z : Word n) :
      dephasingChannel (fieldCliffordSetting b k s).unitary (pauliOp x z) =
        if (x, z) = (0, 0) then 1
        else (if pauliLabelEquiv n (x, z) ∈ visiblePaulis (fieldCliffordSetting b k s)
              then (1 : ℂ) else 0) • pauliOp x z := by
    by_cases h0 : (x, z) = (0, 0)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      rw [ite_eq_left rfl, pauliOp_zero_zero, dephasingChannel]
      have heff (c : Word n) :
          ((1 : Matrix (Word n) (Word n) ℂ) *
            ((fieldCliffordSetting b k s).unitaryᴴ * Matrix.single c c 1 *
              (fieldCliffordSetting b k s).unitary)).trace = 1 := by
        rw [Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          mul_eq_one_comm.mp (fieldCliffordSetting b k s).isUnitary, Matrix.one_mul,
          Matrix.trace_single_eq_same]
      simp_rw [heff, one_smul, ← Matrix.sum_mul, ← Matrix.mul_sum]
      have hsum1 : (∑ c : Word n, Matrix.single c c (1 : ℂ)) = 1 := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
        by_cases hpq : p = q
        · subst hpq
          rw [Finset.sum_eq_single p] <;> simp
        · refine (Finset.sum_eq_zero fun c _ => ?_).trans (ite_eq_right hpq).symm
          rw [ite_eq_right]
          rintro ⟨h1, h2⟩
          exact hpq (h1.symm.trans h2)
      rw [hsum1, Matrix.mul_one, (fieldCliffordSetting b k s).isUnitary]
    · rw [ite_eq_right h0]
      exact dephasingChannel_pauliOp (fieldCliffordSetting b k s) x z h0
  have hsum_pauli (x z : Word n) :
      (∑ s : Option K, dephasingChannel (fieldCliffordSetting b k s).unitary (pauliOp x z)) =
        pauliOp x z + (pauliOp x z).trace • (1 : Matrix (Word n) (Word n) ℂ) := by
    simp_rw [hlin_sum]
    by_cases h0 : (x, z) = (0, 0)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, fieldClifford_card b,
        ← Nat.cast_smul_eq_nsmul ℂ, pauliOp_zero_zero, Matrix.trace_one, Fintype.card_pi,
        Fintype.card_fin, ZMod.card, Finset.prod_const]
      push_cast
      rw [add_smul, one_smul, add_comm]
    · simp_rw [ite_eq_right h0]
      have htr0 : (pauliOp x z).trace = 0 := by
        rw [pauliOp_trace, ite_eq_right (fun ⟨h1, h2⟩ => h0 (Prod.ext h1 h2))]
      rw [htr0, zero_smul, add_zero]
      have hPne : pauliLabelEquiv n (x, z) ≠ identityWord n := by
        intro h
        apply h0
        exact (pauliLabelEquiv n).injective (h.trans (pauliLabelEquiv_zero n).symm)
      obtain ⟨s₀, hs₀, hs₀_uniq⟩ := fieldClifford_unique_setting b k (pauliLabelEquiv n (x, z)) hPne
      rw [Finset.sum_eq_single s₀]
      · rw [ite_eq_left hs₀, one_smul]
      · intro s _ hs
        have hnot : pauliLabelEquiv n (x, z) ∉ visiblePaulis (fieldCliffordSetting b k s) :=
          fun hmem => hs (hs₀_uniq s hmem)
        rw [ite_eq_right hnot, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlin_deph (s : Option K) (A : Matrix (Word n) (Word n) ℂ) :
      dephasingChannel (fieldCliffordSetting b k s).unitary A =
        ((1 / (2 : ℂ) ^ n)) • ∑ x : Word n, ∑ z : Word n,
          (pauliOp x z * A).trace •
            dephasingChannel (fieldCliffordSetting b k s).unitary (pauliOp x z) := by
    conv_lhs => rw [pauliOp_expansion A]
    unfold dephasingChannel
    simp only [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Finset.sum_smul, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    ring_nf
  have hchan_eq :
      (∑ s : Option K, dephasingChannel (fieldCliffordSetting b k s).unitary ρ) =
        ρ + ρ.trace • (1 : Matrix (Word n) (Word n) ℂ) := by
    calc
      (∑ s : Option K, dephasingChannel (fieldCliffordSetting b k s).unitary ρ)
          = ∑ s : Option K, ((1 / (2 : ℂ) ^ n)) • ∑ x : Word n, ∑ z : Word n,
              (pauliOp x z * ρ).trace •
                dephasingChannel (fieldCliffordSetting b k s).unitary (pauliOp x z) :=
        Finset.sum_congr rfl fun s _ => hlin_deph s ρ
      _ = ((1 / (2 : ℂ) ^ n)) • ∑ x : Word n, ∑ z : Word n,
            (pauliOp x z * ρ).trace •
              ∑ s : Option K,
                dephasingChannel (fieldCliffordSetting b k s).unitary (pauliOp x z) := by
        rw [← Finset.smul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.smul_sum]
      _ = ((1 / (2 : ℂ) ^ n)) • ∑ x : Word n, ∑ z : Word n,
            (pauliOp x z * ρ).trace •
              (pauliOp x z + (pauliOp x z).trace • (1 : Matrix (Word n) (Word n) ℂ)) := by
        simp_rw [hsum_pauli]
      _ = ρ + ρ.trace • (1 : Matrix (Word n) (Word n) ℂ) := by
        simp_rw [smul_add, Finset.sum_add_distrib, smul_add]
        have h1 : ((1 / (2 : ℂ) ^ n)) • ∑ x : Word n, ∑ z : Word n,
            (pauliOp x z * ρ).trace • pauliOp x z = ρ := (pauliOp_expansion ρ).symm
        have h2 : ((1 / (2 : ℂ) ^ n)) • ∑ x : Word n, ∑ z : Word n,
            (pauliOp x z * ρ).trace • ((pauliOp x z).trace • (1 : Matrix (Word n) (Word n) ℂ)) =
            ρ.trace • (1 : Matrix (Word n) (Word n) ℂ) := by
          rw [Finset.sum_eq_single (0 : Word n)]
          · rw [Finset.sum_eq_single (0 : Word n)]
            · rw [pauliOp_trace, ite_eq_left ⟨rfl, rfl⟩, pauliOp_zero_zero, Matrix.one_mul,
                smul_smul, smul_smul]
              have hd : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
              congr 1
              field_simp [hd]
            · intro z _ hz
              rw [pauliOp_trace, ite_eq_right (by intro ⟨_, h⟩; exact hz h), zero_smul, smul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx
            refine Finset.sum_eq_zero fun z _ => ?_
            rw [pauliOp_trace, ite_eq_right (by intro ⟨h, _⟩; exact hx h), zero_smul, smul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [h1, h2]
  refine ⟨by rw [hchan_eq], ?_⟩
  rw [hchan_eq]
  have hd : (2 : ℂ) ^ n + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 ^ n))
  have htr : (((1 / ((2 : ℂ) ^ n + 1))) • (ρ + ρ.trace • (1 : Matrix (Word n) (Word n) ℂ))).trace =
      ρ.trace := by
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi]
    simp only [Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, smul_eq_mul]
    field_simp [hd]
    ring
  rw [htr, smul_smul, mul_one_div_cancel hd, one_smul, add_sub_cancel_right]

/-- Unified `2^n + 1` setting sampler `FinDist (Option K)` covering BOTH the separate computational
Z-basis setting (`none`, probability `1 / (2^n + 1)`) and the `2^n` finite-field S/CZ/H settings
(`some v`, probability `1 / (2^n + 1)` each), resolving the conditional `n`-bit sampler split of
§IV Eq. (11). -/
def uniformSettingDist {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) : FinDist (Option K) where
  prob _ := 1 / ((2 : ℝ) ^ n + 1)
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, fieldClifford_card b, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (by positivity)

/-- Decomposition of the unified `2^n + 1` sampler into its Z-basis branch (`1 / (2^n + 1)`) and
its non-Z `n`-bit finite-field branch (`2^n / (2^n + 1)`). -/
theorem uniformSettingDist_branches {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) :
    (uniformSettingDist b).prob none = 1 / ((2 : ℝ) ^ n + 1) ∧
      (∑ v : K, (uniformSettingDist b).prob (some v)) = (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1) := by
  refine ⟨rfl, ?_⟩
  have hk : Fintype.card K = 2 ^ n := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_pi]
    simp
  simp only [uniformSettingDist, Finset.sum_const, Finset.card_univ, hk, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  ring

end QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel
