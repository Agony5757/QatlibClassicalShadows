module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Binary phase circuits for minimal Clifford shadows

In Algorithm 1 of [MinCliffMUB24], diagonal bits select S gates and each
strictly upper triangular bit selects one CZ gate. A computational word
acquires their product before the last Walsh-Hadamard layer.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases

/-- Computational words, including the binary labels of Walsh outcomes. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The nontrivial binary sign character used by CZ and Hadamard gates. -/
def sign : AddChar (ZMod 2) ℂ where
  toFun b := if b = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have bits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bits x with rfl | rfl <;> rcases bits y with rfl | rfl <;> norm_num
    decide

private theorem sign_sum {I : Type*} (s : Finset I) (f : I → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih => simp [hi, sign.map_add_eq_mul, ih]

/-- The action of the single-qubit S gate on a selected basis bit. -/
def sGate (b : ZMod 2) : ℂ := if b = 0 then 1 else Complex.I

private theorem sGate_add (a b : ZMod 2) :
    sGate (a + b) = sGate a * sGate b * sign (a*b) := by
  have bits : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;> norm_num [sGate, sign]
  intro impossible
  exact (impossible (by decide)).elim

variable {n : ℕ}

/-- Unnormalized binary dot product in the computational basis. -/
def dot (x y : Word n) : ZMod 2 := ∑ i, x i * y i

/-- The output Z-label produced by the binary tableau acting on an X-word. -/
def row (D : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Word n) : Word n :=
  fun j => ∑ i, x i * D i j

/-- The CZ part of the circuit reads each unordered edge exactly once. -/
def upper (D : Matrix (Fin n) (Fin n) (ZMod 2)) (x y : Word n) : ZMod 2 :=
  ∑ i, ∑ j, if i < j then D i j * x i * y j else 0

/-- Eigenvalue of the physical S and CZ layer on a computational word. -/
def phase (D : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Word n) : ℂ :=
  (∏ i, sGate (D i i * x i)) * sign (upper D x x)

private theorem upper_add (D : Matrix (Fin n) (Fin n) (ZMod 2)) (x y : Word n) :
    upper D (x+y) (x+y) = upper D x x + upper D y y + (upper D x y + upper D y x) := by
  simp only [upper, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> ring

private theorem split_dot (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : ∀ i j, D i j = D j i) (x y : Word n) :
    dot (row D x) y = (∑ i, D i i*x i*y i) + (upper D x y + upper D y x) := by
  unfold dot row upper
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j : Fin n =>
    if i < j then D i j * y i * x j else 0)]
  have diag (i : Fin n) : D i i * x i * y i =
      ∑ j, if j = i then D i j*x i*y j else 0 := by simp
  simp_rw [diag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne', h.not_gt, mul_comm]
  · subst j
    simp [mul_comm]
  · simp [h, h.ne, h.not_gt, ← hs i j, mul_comm, mul_left_comm]

/-- The derivative of the circuit phase is the character of the synthesized
tableau row. Diagonal S entries supply the carry at equal wire indices. -/
theorem phase_add (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : ∀ i j, D i j = D j i) (x y : Word n) :
    phase D (x+y) = phase D x * phase D y * sign (dot (row D x) y) := by
  have square (i : Fin n) : D i i * x i * (D i i * y i) = D i i * x i * y i := by
    have bits : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases bits (D i i) with h|h <;> simp [h]
  simp only [phase, Pi.add_apply, mul_add, sGate_add, square, Finset.prod_mul_distrib,
    upper_add, split_dot D hs, sign.map_add_eq_mul, sign_sum]
  ring

/-- The phase gates are unitary on each computational word. -/
theorem phase_unit (D : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Word n) :
    star (phase D x) * phase D x = 1 := by
  have hu (b : ZMod 2) : star (sGate b) * sGate b = 1 := by
    by_cases h : b = 0
    · rw [sGate, ite_eq_left h]
      simp
    · rw [sGate, ite_eq_right h]
      change Complex.conj Complex.I * Complex.I = 1
      simp
  have hc (b : ZMod 2) : star (sign b) * sign b = 1 := by
    by_cases h : b = 0 <;> simp [sign, h]
  simp only [phase, star_mul', star_prod]
  rw [show (∏ i, star (sGate (D i i * x i))) * star (sign (upper D x x)) *
        ((∏ i, sGate (D i i * x i)) * sign (upper D x x)) =
      ((∏ i, star (sGate (D i i * x i))) * ∏ i, sGate (D i i * x i)) *
      (star (sign (upper D x x)) * sign (upper D x x)) by ring,
    ← Finset.prod_mul_distrib, hc]
  simp only [hu, Finset.prod_const_one, mul_one]

end QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
