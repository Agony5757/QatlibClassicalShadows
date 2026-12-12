module

public import QatlibClassicalShadows.Papers.EquatStabSh25.IndependentRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring complex phase moments to the sign cube -/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMixedQuad

open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.IndependentRoots
open QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexRealMatrix

variable {I : Type} [Fintype I] [LinearOrder I]

private theorem hermitian_quad_real {J : Type} [Fintype J] (A : Matrix J J ℂ)
    (hA : A.IsHermitian) (v : J → ℂ) : ((complexQuad A v).re : ℂ) = complexQuad A v := by
  have hs : star (complexQuad A v) = complexQuad A v := hA.star_dotProduct_mulVec_comm v v
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at hi
    norm_num
    linarith

private theorem quad_transfer (A : Fin 3 → Matrix (I → Bool) (I → Bool) ℂ) :
    (∑ s : (PhaseCoefficients I → Bool) × (I → Bool), ∏ k, complexQuad (A k) (complexPhase s)) /
      (Fintype.card ((PhaseCoefficients I → Bool) × (I → Bool)) : ℂ) =
      (∑ r : (I → Bool) → Fin 4, ∏ k, complexQuad (A k) (fun w => root (r w))) /
        (Fintype.card ((I → Bool) → Fin 4) : ℂ) := by
  rw [contract_three, contract_three]
  simp only [tripleEntry, complex_phase_entry, independent_triple_entry]

/-- The degree-three uniform equatorial moment of Hermitian forms is a real sign-cube moment. -/
theorem mixed_quad_blocks (A : Fin 3 → Matrix (I → Bool) (I → Bool) ℂ)
    (hA : ∀ k, (A k).IsHermitian) :
    uniformMean (fun s : (PhaseCoefficients I → Bool) × (I → Bool) =>
      ∏ k, (complexQuad (A k) (complexPhase s)).re) =
    uniformMean (fun x : SignCube (Bool × (I → Bool)) => ∏ k, quad (realBlock (A k)) x) := by
  have hr := quad_transfer A
  have hs {T : Type} [Fintype T] (φ : T → (I → Bool) → ℂ) :
      (uniformMean (fun t => ∏ k, (complexQuad (A k) (φ t)).re) : ℂ) =
        (∑ t, ∏ k, complexQuad (A k) (φ t)) / (Fintype.card T : ℂ) := by
    simp only [uniformMean, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_prod,
      Complex.ofReal_natCast, hermitian_quad_real _ (hA _)]
  refine Complex.ofReal_injective ?_
  rw [hs complexPhase, hr]
  let e := rootsOnSigns (I → Bool)
  have he := e.sum_comp (fun r => ∏ k, complexQuad (A k) (fun w => root (r w)))
  rw [← he, ← Fintype.card_congr e, ← hs]
  simp only [e, root_block_quadratic]

/-- The physical dimension times the normalized projector pairing is the phase quadratic. -/
theorem normalized_quad (A : Matrix (I → Bool) (I → Bool) ℂ)
    (s : (PhaseCoefficients I → Bool) × (I → Bool)) :
    (Fintype.card (I → Bool) : ℝ) * (complexQuad A (complexPhaseVector s)).re =
      (complexQuad A (complexPhase s)).re := by
  let d : ℝ := Fintype.card (I → Bool)
  let c : ℝ := (Real.sqrt d)⁻¹
  have hd : 0 < d := by unfold d; exact_mod_cast Fintype.card_pos
  have hv : complexPhaseVector s = (c : ℂ) • complexPhase s := by
    funext i
    simp [complexPhaseVector, div_eq_mul_inv, c, d, mul_comm]
  have hc : d * (c * c) = 1 := by
    rw [← pow_two, show c = (Real.sqrt d)⁻¹ from rfl, inv_pow, Real.sq_sqrt hd.le,
      mul_inv_cancel₀ hd.ne']
  rw [hv]
  simp only [complexQuad, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
  rw [← mul_assoc c, ← mul_assoc, hc, one_mul]

/-- The unnormalized phase has squared norm equal to the Hilbert-space dimension. -/
theorem phase_one (s : (PhaseCoefficients I → Bool) × (I → Bool)) :
    (complexQuad 1 (complexPhase s)).re = (Fintype.card (I → Bool) : ℝ) := by
  rw [← normalized_quad]
  have hv : complexQuad 1 (complexPhaseVector s) = 1 := by
    simp only [complexQuad, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, complex_phase_unit,
      Complex.ofReal_one]
  rw [hv, Complex.one_re, mul_one]

private theorem block_one {J : Type} [Fintype J] [DecidableEq J] (x : SignCube (Bool × J)) :
    quad (realBlock (1 : Matrix J J ℂ)) x = (Fintype.card J : ℝ) := by
  rw [← root_block_quadratic]
  have h (k : Fin 4) : ‖root k‖ = 1 := by simp [root, Complex.norm_I]
  simp only [complexQuad, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_mul', h, Complex.ofReal_one, one_pow, sum_const, card_univ, nsmul_eq_mul,
    mul_one, Complex.natCast_re]

private theorem three_quad (A B C : Matrix (I → Bool) (I → Bool) ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian) :
    uniformMean (fun s => (complexQuad A (complexPhase s)).re *
      (complexQuad B (complexPhase s)).re * (complexQuad C (complexPhase s)).re) =
    uniformMean (fun x => quad (realBlock A) x * quad (realBlock B) x * quad (realBlock C) x) := by
  let M : Fin 3 → Matrix (I → Bool) (I → Bool) ℂ := ![A, B, C]
  have hM : ∀ k, (M k).IsHermitian := by
    intro k
    fin_cases k
    · exact ha
    · exact hb
    · exact hc
  have h := mixed_quad_blocks M hM
  simp only [Fin.prod_univ_three] at h
  exact h

/-- The two-form mixed moment follows by contracting the last copy with identity. -/
theorem pair_quad (ρ A : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    uniformMean (fun s => (complexQuad ρ (complexPhase s)).re * (complexQuad A (complexPhase s)).re) =
      uniformMean (fun x => quad (realBlock ρ) x * quad (realBlock A) x) := by
  have h := three_quad ρ A 1 hρ hA Matrix.isHermitian_one
  have scale {X : Type} [Fintype X] (f : X → ℝ) (d : ℝ) :
      uniformMean (fun x => f x * d) = uniformMean f * d := by
    rw [uniformMean, uniformMean, ← Finset.sum_mul]
    ring
  simp only [phase_one, block_one, scale] at h
  exact mul_right_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := I → Bool) :
    (Fintype.card (I → Bool) : ℝ) ≠ 0) h

/-- The state-weighted second moment is transferred to the real sign cube exactly. -/
theorem square_quad (ρ A : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    uniformMean (fun s => (complexQuad ρ (complexPhase s)).re * (complexQuad A (complexPhase s)).re ^ 2) =
      uniformMean (fun x => quad (realBlock ρ) x * quad (realBlock A) x ^ 2) := by
  simpa only [pow_two, mul_assoc] using three_quad ρ A A hρ hA hA

end QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMixedQuad
