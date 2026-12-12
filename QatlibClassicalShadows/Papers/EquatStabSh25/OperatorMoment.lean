module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment

/-! # Equatorial third projector operators

The computational product basis identifies the tensor cubes of the real
and complex projectors with matrices indexed by triples of bit words.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Matrix
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment

set_option autoImplicit false

namespace QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment

variable {I : Type} [Fintype I] [LinearOrder I]

/-- A computational-basis index for the three-copy register. -/
abbrev TripleWord (I : Type) := Fin 3 → I → Bool

/-- The tensor cube of a phase vector in the computational product basis. -/
def cubeVector {R : Type} [CommMonoid R] (v : (I → Bool) → R) : TripleWord I → R :=
  fun x => ∏ k, v (x k)

/-- The real ensemble's average third tensor projector, expressed as a matrix. -/
theorem real_operator_moment :
    (Fintype.card (PhaseCoefficients I → Bool) : ℝ)⁻¹ •
        (∑ s : PhaseCoefficients I → Bool,
          vecMulVec (cubeVector (realPhaseVector (liftPhase s true)))
            (cubeVector (realPhaseVector (liftPhase s true)))) =
      Matrix.of (fun x y : TripleWord I =>
        if oddWords (Fin.append x y) = ∅ then ((Fintype.card (I → Bool) : ℝ) ^ 3)⁻¹ else 0) := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, Matrix.of_apply,
    cubeVector]
  rw [mul_comm, ← div_eq_mul_inv]
  exact real_tensor_entry x y

/-- The complex ensemble's average third tensor projector, expressed as a matrix. -/
theorem complex_operator_moment :
    (Fintype.card ((PhaseCoefficients I → Bool) × (I → Bool)) : ℂ)⁻¹ •
        (∑ s : (PhaseCoefficients I → Bool) × (I → Bool),
          vecMulVec (cubeVector (complexPhaseVector s)) (star (cubeVector (complexPhaseVector s)))) =
      Matrix.of (fun x y : TripleWord I =>
        if wordCount x = wordCount y then ((Fintype.card (I → Bool) : ℂ) ^ 3)⁻¹ else 0) := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, Matrix.of_apply,
    Pi.star_apply, cubeVector, Complex.star_def, map_prod]
  rw [mul_comm, ← div_eq_mul_inv]
  exact complex_tensor_entry x y

end QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment
