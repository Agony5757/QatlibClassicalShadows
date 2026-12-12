module

public import QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
public import QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real blocks for complex Hermitian quadratics -/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix

open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ComplexRealMatrix

variable {J : Type} [Fintype J]

/-- The real block matrix for the complex quadratic, with the normalization of two independent signs. -/
def realBlock (A : Matrix J J ℂ) : Matrix (Bool × J) (Bool × J) ℝ :=
  fun i j => (match i.1, j.1 with
    | false, false => (A i.2 j.2).re
    | false, true => -(A i.2 j.2).im
    | true, false => (A i.2 j.2).im
    | true, true => (A i.2 j.2).re) / 2

/-- Identify a real pair of coordinate vectors with a complex coordinate vector. -/
def complexVector (v : Bool × J → ℝ) : J → ℂ := fun j => ⟨v (false, j), v (true, j)⟩

private theorem sum_re {X : Type} (s : Finset X) (f : X → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re :=
  map_sum Complex.reAddGroupHom f s

/-- The real block quadratic is half the real part of the complex quadratic. -/
theorem block_quadratic (A : Matrix J J ℂ) (v : Bool × J → ℝ) :
    v ⬝ᵥ (realBlock A *ᵥ v) =
      (star (complexVector v) ⬝ᵥ (A *ᵥ complexVector v)).re / 2 := by
  have hexpand (i j : J) :
      v (false, i) * ((((A i j).re / 2) * v (false, j)) +
          ((-(A i j).im / 2) * v (true, j))) +
        v (true, i) * ((((A i j).im / 2) * v (false, j)) +
          (((A i j).re / 2) * v (true, j))) =
      (star (complexVector v i) * (A i j * complexVector v j)).re / 2 := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, complexVector]
    ring
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    Fintype.sum_prod_type, Fintype.sum_bool, realBlock, ← Finset.sum_add_distrib, sum_re, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hexpand i j]
  ring

omit [Fintype J] in
/-- A Hermitian observable gives a symmetric real block. -/
theorem block_symm (A : Matrix J J ℂ) (hA : A.IsHermitian) (i j : Bool × J) :
    realBlock A j i = realBlock A i j := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  have hr := congrArg Complex.re (hA.apply i j)
  have hi := congrArg Complex.im (hA.apply i j)
  simp only [Complex.star_def, Complex.conj_re] at hr
  simp only [Complex.star_def, Complex.conj_im] at hi
  cases b <;> cases c <;> simp [realBlock, hr, hi]
  linarith

/-- The block construction maps complex positive semidefinite matrices to real ones. -/
theorem real_block_psd (ρ : Matrix J J ℂ) (hρ : ρ.PosSemidef) : (realBlock ρ).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.IsHermitian.ext fun i j => by simpa using block_symm ρ hρ.isHermitian i j
  · intro v
    rw [star_trivial, block_quadratic]
    exact div_nonneg (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg (complexVector v))).1
      (by positivity)

/-- The real block contains both real coordinate copies and preserves the real trace. -/
theorem real_block_trace (A : Matrix J J ℂ) : (realBlock A).trace = A.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool, realBlock,
    ← Finset.sum_add_distrib, sum_re]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The half-scaled real block has half the original squared Frobenius norm. -/
theorem real_block_frob (A : Matrix J J ℂ) :
    frobSq (realBlock A) = (∑ i, ∑ j, Complex.normSq (A i j)) / 2 := by
  simp only [frobSq, Fintype.sum_prod_type, Fintype.sum_bool, realBlock,
    ← Finset.sum_add_distrib, Finset.sum_div, Complex.normSq_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open Qatlib.Foundations.BooleanFourier.CubeExpansion

variable [DecidableEq J]

omit [DecidableEq J] in
/-- The scaled real trace pairing gives half the real part of the complex pairing. -/
theorem block_trace_pair (ρ A : Matrix J J ℂ) :
    2 * (realBlock ρ * realBlock A).trace = (ρ * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, realBlock, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum, sum_re, Complex.mul_re]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The full complex phase score needs exactly one computational diagonal correction. -/
theorem block_pair_mean (ρ A : Matrix J J ℂ) (hA : A.IsHermitian) :
    uniformMean (fun x => quad (realBlock ρ) x * quad (realBlock A) x) =
      ρ.trace.re * A.trace.re + (ρ * A).trace.re - ∑ i, (ρ i i).re * (A i i).re := by
  rw [quad_mean_mul _ _ (block_symm A hA), real_block_trace, real_block_trace,
    ← block_trace_pair, RealMatrixProtocol.trace_split _ _ (block_symm A hA)]
  have diag : 2 * (∑ i, realBlock ρ i i * realBlock A i i) =
      ∑ i, (ρ i i).re * (A i i).re := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, realBlock, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← diag]
  ring

end QatlibClassicalShadows.Papers.EquatStabSh25.ComplexRealMatrix
