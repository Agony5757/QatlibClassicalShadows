module

public import QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Complex input states in the real equatorial scheme

The RESPOVM vectors and its admissible observables are real. Passing to the
entrywise real part preserves the Born weights and the intended expectation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix
open scoped Classical ComplexOrder
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open Qatlib.Foundations.BooleanFourier.CubeExpansion

namespace QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction

variable {J : Type} [Fintype J]

/-- Entrywise real part of a complex operator. -/
def realPart (ρ : Matrix J J ℂ) : Matrix J J ℝ := fun i j => (ρ i j).re

/-- The complex matrix of a real observable in the same basis. -/
def complexify (A : Matrix J J ℝ) : Matrix J J ℂ := fun i j => (A i j : ℂ)

/-- A real-vector quadratic reads only the real part of a complex matrix. -/
theorem real_vector_quadratic (ρ : Matrix J J ℂ) (x : J → ℝ) :
    (star (fun i => (x i : ℂ)) ⬝ᵥ (ρ *ᵥ fun i => (x i : ℂ))).re =
      x ⬝ᵥ (realPart ρ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, realPart]
  change Complex.reAddGroupHom _ = _
  simp only [map_sum, Complex.coe_reAddGroupHom, Complex.re_ofReal_mul, Complex.re_mul_ofReal]

/-- The real part of a positive semidefinite state is positive semidefinite over the reals. -/
theorem real_part_psd (ρ : Matrix J J ℂ) (hρ : ρ.PosSemidef) : (realPart ρ).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star ((ρ j i).re) = (ρ i j).re
    simpa only [star_trivial, Complex.star_def, Complex.conj_re] using
      congrArg Complex.re (hρ.isHermitian.apply i j)
  · intro x
    simpa only [star_trivial, real_vector_quadratic] using
      (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg (fun i => (x i : ℂ)))).1

/-- Trace normalization of the input state survives the real-part reduction. -/
theorem real_part_trace (ρ : Matrix J J ℂ) (htrace : ρ.trace = 1) : (realPart ρ).trace = 1 := by
  have h := congrArg Complex.reAddGroupHom htrace
  simpa only [Matrix.trace, Matrix.diag_apply, map_sum, Complex.coe_reAddGroupHom,
    Complex.one_re, realPart] using h

/-- The real part of the physical trace expectation equals the real matrix trace pairing. -/
theorem real_trace_pairing (ρ : Matrix J J ℂ) (A : Matrix J J ℝ) :
    (ρ * complexify A).trace.re = (realPart ρ * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, complexify, realPart]
  change Complex.reAddGroupHom _ = _
  simp only [map_sum, Complex.coe_reAddGroupHom, Complex.re_mul_ofReal]

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The normalized real equatorial vector associated with a phase seed. -/
def realPhaseVector (seed : SignCube (PhaseTerm I)) : (I → Bool) → ℝ :=
  (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ • fun z => boolSign (phaseBits seed z)

private theorem inv_sqrt_square_mul {d : ℝ} (hd : 0 < d) :
    (Real.sqrt d)⁻¹ * ((Real.sqrt d)⁻¹ * d) = 1 := by
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']

/-- The real phase vectors have unit squared Euclidean norm. -/
theorem real_phase_vector_unit (seed : SignCube (PhaseTerm I)) :
    realPhaseVector seed ⬝ᵥ realPhaseVector seed = 1 := by
  let x := fun z => boolSign (phaseBits seed z)
  have hx : x ⬝ᵥ x = (Fintype.card (I → Bool) : ℝ) := by
    calc
      _ = ∑ _ : I → Bool, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        change boolSign (phaseBits seed z) * boolSign (phaseBits seed z) = 1
        cases phaseBits seed z <;> norm_num [boolSign]
      _ = _ := by simp
  rw [realPhaseVector, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, show
    (fun z => boolSign (phaseBits seed z)) ⬝ᵥ (fun z => boolSign (phaseBits seed z)) = _ from hx]
  exact inv_sqrt_square_mul (by exact_mod_cast Fintype.card_pos)

/-- The real phase seed law for a complex input has the physical complex Born weight
of the unnormalized real sign vector, divided by the number of seeds. -/
theorem real_equat_probability (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (seed : SignCube (PhaseTerm I)) :
    (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ htrace)).prob seed =
      let x := fun z => boolSign (phaseBits seed z)
      (star (fun z => (x z : ℂ)) ⬝ᵥ (ρ *ᵥ fun z => (x z : ℂ))).re /
        (Fintype.card (SignCube (PhaseTerm I)) : ℝ) := by
  dsimp only [equatLaw, RealPhaseVariance.bornLaw]
  rw [quad_eq_dot, real_vector_quadratic]

/-- The normalized vector gives the source Born weight with dimension divided by seed count. -/
theorem normalized_phase_probability (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (seed : SignCube (PhaseTerm I)) :
    (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ htrace)).prob seed =
      (Fintype.card (I → Bool) : ℝ) *
        (star (fun z => (realPhaseVector seed z : ℂ)) ⬝ᵥ
          (ρ *ᵥ fun z => (realPhaseVector seed z : ℂ))).re /
        (Fintype.card (SignCube (PhaseTerm I)) : ℝ) := by
  let x := fun z => boolSign (phaseBits seed z)
  let d : ℝ := Fintype.card (I → Bool)
  let c := (Real.sqrt d)⁻¹
  have hd : 0 < (Fintype.card (I → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hscale : c * (c * d) = 1 := inv_sqrt_square_mul hd
  have hquad : d * (realPhaseVector seed ⬝ᵥ (realPart ρ *ᵥ realPhaseVector seed)) =
      x ⬝ᵥ (realPart ρ *ᵥ x) := by
    change d * ((c • x) ⬝ᵥ (realPart ρ *ᵥ (c • x))) = _
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      _ = (c * (c * d)) * (x ⬝ᵥ (realPart ρ *ᵥ x)) := by ring
      _ = _ := by rw [hscale, one_mul]
  rw [real_equat_probability ρ hρ htrace seed]
  dsimp only
  rw [real_vector_quadratic, real_vector_quadratic, hquad]

/-- The real estimator holds for complex density matrices and real symmetric observables. -/
theorem complex_state_confidence {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (obs : Z → Matrix (I → Bool) (I → Bool) ℝ) (hsym : ∀ z i j, obs z j i = obs z i j)
    {energy ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (henergy : ∀ z, (centered (obs z) * centered (obs z)).trace ≤ energy) :
    let m := medianBlockSize (10 * energy) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    let p := (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ htrace)).independentPair
      (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ htrace))
    medianFailure p (fun z => matrixScore (obs z)) (fun z => (ρ * complexify (obs z)).trace.re) r m ε ≤ δ := by
  simpa only [real_trace_pairing] using matrix_median_confidence (realPart ρ) (real_part_psd ρ hρ)
    (real_part_trace ρ htrace) obs hsym hε hδ henergy

end QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
