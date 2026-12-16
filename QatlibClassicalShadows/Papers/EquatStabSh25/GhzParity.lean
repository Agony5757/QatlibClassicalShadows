/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Terminal parity in the equatorial GHZ estimator

Equation (22) of [EquatStabSh25] depends on the parity of the terminal
bits of the equatorial copy. The computational record belongs to a
separate copy. We keep it fixed and compute exactly how a terminal
XOR error changes the first contribution.
-/

namespace Qatlib.Papers.EquatStabSh25.GhzParity

open scoped BigOperators

/-- The final computational bits have one entry per measured wire. -/
abbrev Word (wires : ℕ) := Fin wires → Bool

/-- The numerical encoding of a binary measurement bit. -/
def bit (outcome : Bool) : ℕ := if outcome then 1 else 0

/-- The number of terminal ones in the physical record. -/
def hammingWeight {wires : ℕ} (bits : Word wires) : ℕ := ∑ i, bit (bits i)

/-- The parity factor in the source's equatorial phase. -/
def signWord {wires : ℕ} (bits : Word wires) : ℝ := (-1 : ℝ) ^ hammingWeight bits

/-- The corrupted terminal record flips exactly the wires selected by the error. -/
def flipped {wires : ℕ} (bits errorBits : Word wires) : Word wires :=
  fun i => Bool.xor (bits i) (errorBits i)

/-- The sign of the corrupted record factors into the record and error signs. -/
theorem sign_flipped {wires : ℕ} (bits errorBits : Word wires) :
    signWord (flipped bits errorBits) = signWord bits * signWord errorBits := by
  simp only [signWord, hammingWeight, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : bits i <;> cases he : errorBits i <;> norm_num [bit, flipped, hi, he, Bool.xor]

/-- The terminal sign is positive when the Hamming weight is even. -/
theorem sign_even {wires : ℕ} (bits : Word wires) (h : Even (hammingWeight bits)) :
    signWord bits = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [signWord, hk, ← two_mul, pow_mul]
  norm_num

/-- The terminal sign is negative when the Hamming weight is odd. -/
theorem sign_odd {wires : ℕ} (bits : Word wires) (h : Odd (hammingWeight bits)) :
    signWord bits = -1 := by
  obtain ⟨k, hk⟩ := h
  rw [signWord, hk, pow_add, pow_mul]
  norm_num

/-- A parity phase always has unit square. -/
theorem sign_sq {wires : ℕ} (bits : Word wires) : signWord bits ^ 2 = 1 := by
  rw [signWord, ← pow_mul, Nat.mul_comm (hammingWeight bits), pow_mul]
  norm_num

/-- The binary dot-product parity is the Hamming parity on the selected support. -/
def masked {wires : ℕ} (support bits : Word wires) : Word wires :=
  fun wire => support wire && bits wire

/-- The terminal XOR update commutes with restricting to the Fourier support. -/
theorem masked_flip {wires : ℕ} (support terminal errorBits : Word wires) :
    masked support (flipped terminal errorBits) =
      flipped (masked support terminal) (masked support errorBits) := by
  funext wire
  cases hs : support wire <;> cases hp : terminal wire <;> cases he : errorBits wire <;>
    simp [masked, flipped, hs, hp, he]

/-- The exact Eq. (21) sign factor is preserved if the error annihilates its support. -/
theorem support_phase_preserved {wires : ℕ} (support terminal errorBits : Word wires)
    (orthogonal : Even (hammingWeight (masked support errorBits))) :
    signWord (masked support (flipped terminal errorBits)) = signWord (masked support terminal) := by
  rw [masked_flip, sign_flipped, sign_even (masked support errorBits) orthogonal, mul_one]

/-- The equatorial part of Eq. (22), with the actual selected upper-triangular edge count. -/
noncomputable def ghzEquatorial {wires : ℕ} (diagonal terminal : Word wires) (edges : ℕ) : ℝ :=
  (1 + signWord diagonal * signWord terminal * (-1 : ℝ)^edges)^2 / 4

/-- The second copy contributes one half on either of the two computational GHZ words. -/
noncomputable def ghzComputational {wires : ℕ} (record : Word wires) : ℝ :=
  if (∀ i, record i = false) ∨ (∀ i, record i = true) then 1 / 2 else 0

/-- The source's two-copy GHZ score includes the fixed subtraction of one half. -/
noncomputable def ghzScore {wires : ℕ} (diagonal terminal record : Word wires) (edges : ℕ) : ℝ :=
  ghzEquatorial diagonal terminal edges + ghzComputational record - 1 / 2

/-- Even terminal errors preserve the actual GHZ score with the second record held fixed. -/
theorem ghz_even_error {wires : ℕ} (diagonal terminal record errorBits : Word wires)
    (edges : ℕ) (h : Even (hammingWeight errorBits)) :
    ghzScore diagonal (flipped terminal errorBits) record edges =
      ghzScore diagonal terminal record edges := by
  simp [ghzScore, ghzEquatorial, sign_flipped, sign_even errorBits h]

/-- With odd terminal parity the two possible equatorial terms are complementary. -/
theorem ghz_odd_error {wires : ℕ} (diagonal terminal errorBits : Word wires)
    (edges : ℕ) (h : Odd (hammingWeight errorBits)) :
    ghzEquatorial diagonal (flipped terminal errorBits) edges +
      ghzEquatorial diagonal terminal edges = 1 := by
  have edges_sq : ((-1 : ℝ)^edges)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm edges, pow_mul]
    norm_num
  have phase_sq :
      (signWord diagonal * signWord terminal * (-1 : ℝ)^edges)^2 = 1 := by
    rw [mul_pow, mul_pow, sign_sq, sign_sq, edges_sq, one_mul, one_mul]
  unfold ghzEquatorial
  rw [sign_flipped, sign_odd errorBits h]
  nlinarith only [phase_sq]

end Qatlib.Papers.EquatStabSh25.GhzParity
