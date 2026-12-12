module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Normalized circuit matrix and measurement effects

In Algorithm 1, the final simultaneous H layer has one two-by-two Hadamard
entry per wire. Multiplication on the right by the S/CZ diagonal produces
the readout in the computational basis and its reported rank-one effect.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
open QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout
open QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix

variable {n : ℕ}

/-- Tensor product of one normalized single-qubit Hadamard per wire. -/
def hadamards (n : ℕ) : Matrix (Word n) (Word n) ℂ := fun b x =>
  ∏ i, sign (b i * x i) / (Real.sqrt 2 : ℂ)

/-- The matrix for the chronological order S, CZ, and then the all-wire H layer. -/
def circuit (D : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Word n) (Word n) ℂ :=
  hadamards n * diagonal (phase D)

/-- The circuit entry is the tableau phase times its Walsh sign with the exact normalization. -/
theorem circuit_entry (D : Matrix (Fin n) (Fin n) (ZMod 2)) (b x : Word n) :
    circuit D b x = amplitude D b x / (Real.sqrt 2 : ℂ)^n := by
  have expand (s : Finset (Fin n)) :
      (∏ i ∈ s, sign (b i*x i)) = sign (∑ i ∈ s, b i*x i) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert i s h ih => simp [h, ih, sign.map_add_eq_mul]
  rw [circuit, mul_diagonal]
  simp only [hadamards, Finset.prod_div_distrib, expand, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, amplitude, walsh, dot]
  ring

/-- The projector from the concrete circuit row equals the normalized physical effect. -/
theorem circuit_effect (D : Matrix (Fin n) (Fin n) (ZMod 2)) (b x y : Word n) :
    star (circuit D b x) * circuit D b y = effect D b x y := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  simp only [circuit_entry, star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, effect]
  rw [div_mul_div_comm, ← mul_pow, hs]

/-- A diagonal Pauli sign only XORs the recorded Walsh outcome, with the wire order fixed. -/
theorem relabel_output (D : Matrix (Fin n) (Fin n) (ZMod 2)) (p b x : Word n) :
    circuit D b x * walsh p x = circuit D (b+p) x := by
  have pair : walsh (b+p) x = walsh b x * walsh p x := by
    rw [walsh_comm (b+p), walsh_add, walsh_comm x b, walsh_comm x p]
  simp only [circuit_entry, amplitude, pair]
  ring

end QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix
