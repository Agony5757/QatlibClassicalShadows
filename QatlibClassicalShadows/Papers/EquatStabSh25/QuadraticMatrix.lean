module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.KwiseMoments.MomentMatching
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real matrix quadratics on the sign cube

The unnormalized sign vector gives the quadratic forms in the real
equatorial Born weight and score of [EquatStabSh25]. Their uniform inner
product consists of the trace product and the off-diagonal matrix pairing.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset
open scoped Matrix
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments

namespace QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The odd support of a product of two sign coordinates. -/
def pairSupport (i j : I) : Finset I := if i = j then ∅ else {i, j}

omit [Fintype I] in
private theorem pair_character (i j : I) (x : SignCube I) :
    character (pairSupport i j) x = boolSign (x i) * boolSign (x j) := by
  by_cases h : i = j
  · subst j
    cases x i <;> simp [pairSupport, character, boolSign]
  · simp [pairSupport, character, h, prod_insert]

/-- The unnormalized quadratic form of a real matrix on sign vectors. -/
def quad (A : Matrix I I ℝ) (x : SignCube I) : ℝ :=
  ∑ p : I × I, A p.1 p.2 * character (pairSupport p.1 p.2) x

/-- In matrix notation the quadratic is the expectation in the unnormalized sign vector. -/
theorem quad_eq_dot (A : Matrix I I ℝ) (x : SignCube I) :
    quad A x = (fun i => boolSign (x i)) ⬝ᵥ (A *ᵥ fun i => boolSign (x i)) := by
  simp only [quad, Fintype.sum_prod_type, pair_character, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem quad_coeff (A : Matrix I I ℝ) (s : Finset I) :
    coefficient (quad A) s =
      ∑ i, ∑ j, if pairSupport i j = s then A i j else 0 := by
  simp only [coefficient, quad, Finset.sum_mul, mul_assoc]
  rw [uniformMean_sum_mul, Fintype.sum_prod_type]
  simp only [character_orthogonality, mul_ite, mul_one, mul_zero]

/-- The sign-vector quadratic has Fourier degree at most two. -/
theorem quad_degree (A : Matrix I I ℝ) : DegreeAtMost (quad A) 2 := by
  intro s hs
  rw [quad_coeff]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right ?_
  intro h
  subst s
  by_cases hij : i = j <;> simp [pairSupport, hij] at hs

/-- Uniformly averaging the form reads its trace. -/
theorem quad_mean (A : Matrix I I ℝ) : uniformMean (quad A) = A.trace := by
  rw [← coefficient_empty, quad_coeff]
  simp [pairSupport, Matrix.trace]

omit [Fintype I] in
private theorem pair_eq_iff {i j a b : I} (h : i ≠ j) :
    pairSupport a b = pairSupport i j ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  by_cases hab : a = b
  · subst b
    constructor
    · intro he
      simp [pairSupport, h] at he
      have hi := mem_insert_self i ({j} : Finset I)
      rw [← he] at hi
      exact (notMem_empty i hi).elim
    · rintro (⟨hai, haj⟩ | ⟨haj, hai⟩) <;> exact (h (hai.symm.trans haj)).elim
  rw [pairSupport, pairSupport, ite_eq_right hab, ite_eq_right h]
  constructor
  · intro he
    have ha : a ∈ ({i, j} : Finset I) := he ▸ mem_insert_self a {b}
    have hb : b ∈ ({i, j} : Finset I) := he ▸ mem_insert_of_mem (mem_singleton_self b)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext t
      simp [or_comm]

private theorem quad_coeff_pair (B : Matrix I I ℝ) {i j : I} (hij : i ≠ j) :
    coefficient (quad B) (pairSupport i j) = B i j + B j i := by
  rw [quad_coeff]
  have entry (a b : I) : (if pairSupport a b = pairSupport i j then B a b else 0) =
      (if a = i ∧ b = j then B a b else 0) + (if a = j ∧ b = i then B a b else 0) := by
    by_cases h₁ : a = i ∧ b = j
    · have h₂ : ¬(a = j ∧ b = i) := fun h => hij (h₁.1.symm.trans h.1)
      have hs : pairSupport a b = pairSupport i j := (pair_eq_iff hij).mpr (Or.inl h₁)
      rw [ite_eq_left hs, ite_eq_left h₁, ite_eq_right h₂, add_zero]
    · simp only [pair_eq_iff hij, h₁, false_or, ite_false, zero_add]
  simp only [entry, sum_add_distrib, ite_and, sum_ite_irrel, sum_ite_eq', mem_univ, ite_true,
    sum_const_zero]

/-- For a symmetric second matrix, the sign-cube pairing contains the trace
product and twice the entrywise off-diagonal pairing. -/
theorem quad_mean_mul (A B : Matrix I I ℝ) (hB : ∀ i j, B j i = B i j) :
    uniformMean (fun x => quad A x * quad B x) = A.trace * B.trace +
      2 * ∑ i, ∑ j, if i = j then 0 else A i j * B i j := by
  have expand : uniformMean (fun x => quad A x * quad B x) =
      ∑ i, ∑ j, A i j * coefficient (quad B) (pairSupport i j) := by
    calc
      _ = uniformMean (fun x => ∑ p : I × I,
          A p.1 p.2 * (quad B x * character (pairSupport p.1 p.2) x)) := by
        congr 1
        funext x
        rw [quad, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [uniformMean_sum_mul, Fintype.sum_prod_type]; rfl
  have entry (i j : I) : A i j * coefficient (quad B) (pairSupport i j) =
      (if i = j then A i j * B.trace else 0) + 2 * (if i = j then 0 else A i j * B i j) := by
    by_cases hij : i = j
    · subst j
      simp [pairSupport, quad_mean]
    · simp [hij, quad_coeff_pair, hB]
      ring
  simp only [expand, entry, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true,
    Matrix.trace, Matrix.diag_apply]
  rw [sum_mul]

/-- Squared Frobenius norm, expressed as the sum of squared real entries. -/
def frobSq (A : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

omit [DecidableEq I] in
/-- The paired trace of a real Hermitian matrix is its Frobenius energy. -/
theorem frob_eq_trace_sq (A : Matrix I I ℝ) (hA : ∀ i j, A j i = A i j) :
    frobSq A = (A * A).trace := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, hA, pow_two]

/-- The uniform square energy is bounded by the trace squared and twice the Frobenius energy. -/
theorem quad_mean_sq_le (A : Matrix I I ℝ) (hA : ∀ i j, A j i = A i j) :
    uniformMean (fun x => (quad A x) ^ 2) ≤ A.trace ^ 2 + 2 * frobSq A := by
  simp only [pow_two, quad_mean_mul A A hA, frobSq]
  gcongr with i _ j _
  split
  · exact mul_self_nonneg _
  · rfl

end QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
