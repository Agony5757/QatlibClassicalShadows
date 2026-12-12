module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Walsh readout of the binary Clifford circuit

The entries of the final tensor Hadamard are Walsh signs divided by the
square root of the dimension. The diagonal gates act before this readout.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout

variable {n : ℕ}

/-- Walsh sign indexed by the outcome and the computational input. -/
def walsh (b x : Word n) : ℂ := sign (dot b x)

/-- The binary Fourier matrix is symmetric in outcome and input. -/
theorem walsh_comm (b x : Word n) : walsh b x = walsh x b := by
  simp only [walsh, dot, mul_comm]

/-- Each output row is a character of the computational register. -/
theorem walsh_add (b x y : Word n) : walsh b (x+y) = walsh b x * walsh b y := by
  simp only [walsh, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, sign.map_add_eq_mul]

/-- Walsh factors are real signs in the complex measurement matrix. -/
theorem walsh_star (b x : Word n) : star (walsh b x) = walsh b x := by
  by_cases h : dot b x = 0 <;> simp [walsh, sign, h]

/-- Each Walsh sign squares to one. -/
theorem walsh_sq (b x : Word n) : walsh b x * walsh b x = 1 := by
  by_cases h : dot b x = 0 <;> simp [walsh, sign, h]

/-- The Walsh sum distinguishes the zero binary word by character orthogonality. -/
theorem walsh_sum (b : Word n) :
    (∑ x, walsh b x) = if b = 0 then (2 : ℂ)^n else 0 := by
  classical
  by_cases hb : b = 0
  · subst b
    simp [walsh, dot, sign, Fintype.card_pi]
  · rw [ite_eq_right hb]
    let χ : AddChar (Word n) ℂ := {
      toFun := walsh b
      map_zero_eq_one' := by simp [walsh, dot, sign]
      map_add_eq_mul' := walsh_add b }
    change (∑ x, χ x) = 0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    apply AddChar.ne_zero_iff.mpr
    refine ⟨Pi.single i 1, ?_⟩
    change sign (dot b (Pi.single i 1)) ≠ 1
    have dot_single : dot b (Pi.single i 1) = b i := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [Pi.single_eq_of_ne h]
      · simp
    rw [dot_single]
    change b i ≠ 0 at hi
    norm_num [sign, hi]

/-- Entry of the circuit matrix before its common Hadamard normalization. -/
def amplitude (D : Matrix (Fin n) (Fin n) (ZMod 2)) (b x : Word n) : ℂ :=
  phase D x * walsh b x

/-- Each measurement row has unit-modulus unnormalized entries. -/
theorem amplitude_unit (D : Matrix (Fin n) (Fin n) (ZMod 2)) (b x : Word n) :
    star (amplitude D b x) * amplitude D b x = 1 := by
  simp only [amplitude, star_mul', walsh_star]
  calc
    _ = (star (phase D x) * phase D x) * (walsh b x * walsh b x) := by ring
    _ = 1 := by rw [phase_unit, walsh_sq, mul_one]

/-- Translating a basis word gives the Walsh character of its binary tableau row. -/
theorem amplitude_shift (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : ∀ i j, D i j = D j i) (b h x : Word n) :
    amplitude D b (h+x) = amplitude D b h * amplitude D b x * walsh (row D h) x := by
  simp only [amplitude, phase_add D hs, walsh_add]
  unfold walsh
  ring

end QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout
