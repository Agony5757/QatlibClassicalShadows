module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Trace overlaps of the measured Clifford effects

Translate one index of a trace contraction by a binary displacement.
The inner Walsh sum vanishes unless the two tableaus agree on that displacement.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
open QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram

variable {n : ℕ}

/-- The dimension of the n-wire computational basis, as a complex scalar. -/
abbrev dim (n : ℕ) : ℂ := (2:ℂ)^n

/-- Rank-one effect for measuring the given output of the S/CZ/H circuit. -/
def effect (D : Matrix (Fin n) (Fin n) (ZMod 2)) (b : Word n) :
    Matrix (Word n) (Word n) ℂ := fun x y =>
  star (amplitude D b x) * amplitude D b y / dim n

private theorem walsh_pair (a b x : Word n) :
    walsh a x * walsh b x = walsh (a+b) x := by
  rw [walsh_comm a, walsh_comm b, ← walsh_add, walsh_comm]

private theorem word_double (b : Word n) : b+b=0 :=
  funext fun i => CharTwo.add_self_eq_zero (b i)

private theorem binary_sum_zero (a b : Word n) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    calc
      a = a+(b+b) := by rw [word_double, add_zero]
      _ = b := by rw [← add_assoc, h, zero_add]
  · rintro rfl
    exact word_double a

/-- Summing the outcomes gives the identity, using Walsh orthogonality. -/
theorem effect_complete (D : Matrix (Fin n) (Fin n) (ZMod 2)) : (∑ b, effect D b) = 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply, effect, amplitude, star_mul', walsh_star]
  have term (b : Word n) :
      star (phase D x) * walsh b x * (phase D y * walsh b y) / dim n =
        (star (phase D x) * phase D y / dim n) * walsh (x+y) b := by
    rw [← walsh_pair, walsh_comm x, walsh_comm y]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, walsh_sum, Matrix.one_apply]
  by_cases h : x=y
  · subst y
    rw [ite_eq_left (word_double _), ite_eq_left rfl, phase_unit]
    simp [dim]
  · simp [binary_sum_zero, h]

/-- The trace of each physical rank-one effect is one. -/
theorem effect_trace (D : Matrix (Fin n) (Fin n) (ZMod 2)) (b : Word n) :
    (effect D b).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, effect, amplitude_unit, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp [Word, dim, Fintype.card_pi]

/-- Physical effects from the circuit are Hermitian. -/
theorem effect_hermitian (D : Matrix (Fin n) (Fin n) (ZMod 2)) (b : Word n) :
    (effect D b).conjTranspose = effect D b := by
  ext x y
  simp [Matrix.conjTranspose_apply, effect, dim, mul_comm]

private theorem shifted_entry (D E : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : ∀ i j, D i j = D j i) (he : ∀ i j, E i j = E j i)
    (b c h x : Word n) :
    effect D b x (h+x) * effect E c (h+x) x =
      (amplitude D b h * star (amplitude E c h) / (dim n)^2) *
      walsh (row D h + row E h) x := by
  rw [← walsh_pair]
  simp only [effect, amplitude_shift _ hd, amplitude_shift _ he, star_mul', walsh_star]
  calc
    _ = (star (amplitude D b x) * amplitude D b x) * (star (amplitude E c x) * amplitude E c x) *
        (amplitude D b h * star (amplitude E c h) / (dim n)^2) *
        (walsh (row D h) x * walsh (row E h) x) := by ring
    _ = _ := by rw [amplitude_unit, amplitude_unit, one_mul, one_mul]

private theorem gram_sum (D E : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : ∀ i j, D i j = D j i) (he : ∀ i j, E i j = E j i) (b c : Word n) :
    (effect D b * effect E c).trace =
      ∑ h, (amplitude D b h * star (amplitude E c h) / (dim n)^2) *
        (if row D h = row E h then dim n else 0) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  calc
    _ = ∑ x : Word n, ∑ h : Word n, effect D b x (h+x) * effect E c (h+x) x := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [shifted_entry D E hd he, ← Finset.mul_sum, walsh_sum, binary_sum_zero, dim]

/-- Distinct outcomes of a single S/CZ/H measurement have zero trace overlap. -/
theorem same_gram (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : ∀ i j, D i j = D j i) (b c : Word n) :
    (effect D b * effect D c).trace = if b=c then 1 else 0 := by
  rw [gram_sum D D hs hs]
  have each (h : Word n) : amplitude D b h * star (amplitude D c h) =
      walsh (b+c) h := by
    simp only [amplitude, star_mul', walsh_star]
    calc
      _ = (star (phase D h) * phase D h) * (walsh b h * walsh c h) := by ring
      _ = _ := by rw [phase_unit, one_mul, walsh_pair]
  simp only [each, ite_true, div_eq_mul_inv, ← Finset.sum_mul, walsh_sum, binary_sum_zero]
  split <;> simp [dim, pow_two]

/-- Two symmetric tableaus with disjoint nonzero rows give unbiased measurements. -/
theorem different_gram (D E : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : ∀ i j, D i j = D j i) (he : ∀ i j, E i j = E j i)
    (disjoint : ∀ h : Word n, h ≠ 0 → row D h ≠ row E h) (b c : Word n) :
    (effect D b * effect E c).trace = 1 / dim n := by
  rw [gram_sum D E hd he, Finset.sum_eq_single 0]
  · have zeroRow (M : Matrix (Fin n) (Fin n) (ZMod 2)) : row M 0 = 0 := by
      funext i
      simp [row]
    simp [zeroRow, amplitude, phase, upper, sGate, walsh, dot, sign, dim, pow_two]
  · intro h _ hh
    simp [disjoint h hh]
  · simp

end QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram
