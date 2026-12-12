module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
public import QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Target projector overlap, Eq. (21) conjugation check and counterexample

In [EquatStabSh25], §V Eq. (21), the equatorial fidelity estimator for a pure
target `O = |ψ⟩⟨ψ|` is defined by `2^n ⟨ϕ_A^eq | ψ⟩ ⟨ψ | ϕ_A^eq⟩`. Expanding
this projector definition pairs conjugated target coefficients `c_j*` with the
positive equatorial phase `i^(x_j^T A x_j)` (equivalently unconjugated `c_j`
with the conjugated phase `i^(-x_j^T A x_j)`). The printed Eq. (21) omits both
conjugations; it agrees whenever the target amplitudes or the equatorial setting
are real, and fails on the one-qubit complex target `(|0⟩ + i|1⟩) / √2` with no
readout error.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped ComplexOrder
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMixedQuad
open QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence

namespace QatlibClassicalShadows.Papers.EquatStabSh25.TargetOverlap

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The projector definition of Eq. (21) pairs conjugated target amplitudes against the
positive equatorial phase `complexPhase s`. -/
theorem projector_score (v : (I → Bool) → ℂ) (s : ComplexSeed I) :
    phaseScore (vecMulVec v (star v)) s = Complex.normSq (star v ⬝ᵥ complexPhase s) := by
  have h (w : (I → Bool) → ℂ) :
      vecMulVec v (star v) *ᵥ w = (star v ⬝ᵥ w) • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [phaseScore, complexQuad, h, dotProduct_smul, smul_eq_mul,
    Matrix.star_dotProduct (complexPhase s) v, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Equivalently, unconjugated target amplitudes pair with the conjugated equatorial phase. -/
theorem conjugate_phase_score (v : (I → Bool) → ℂ) (s : ComplexSeed I) :
    phaseScore (vecMulVec v (star v)) s = Complex.normSq (v ⬝ᵥ star (complexPhase s)) := by
  rw [projector_score, ← Complex.normSq_conj, ← Complex.star_def, Matrix.star_dotProduct,
    star_star, dotProduct_comm]

/-- The unconjugated positive-phase form of printed Eq. (21) agrees for real target amplitudes. -/
theorem real_target_score (v : (I → Bool) → ℂ) (hv : star v = v) (s : ComplexSeed I) :
    phaseScore (vecMulVec v (star v)) s = Complex.normSq (v ⬝ᵥ complexPhase s) := by
  rw [projector_score, hv]

/-- The unconjugated positive-phase form also agrees for any complex target when the
equatorial setting has zero low bits (real equatorial phases). -/
theorem real_setting_target_score (v : (I → Bool) → ℂ) (s : ComplexSeed I)
    (hs : s.2 = fun _ => false) :
    phaseScore (vecMulVec v (star v)) s = Complex.normSq (v ⬝ᵥ complexPhase s) := by
  rw [conjugate_phase_score]
  have hreal : star (complexPhase s) = complexPhase s := by
    funext w
    simp [complexPhase, hs]
  rw [hreal]

/-- A readout bit-flip error orthogonal modulo two to every support word of `v`
preserves the full complex paired fidelity estimator for `|v⟩⟨v|`. -/
theorem target_score_flip (v : (I → Bool) → ℂ) (s : ComplexSeed I) (p e q : I → Bool)
    (he : ∀ z, v z ≠ 0 → Even (overlap e z).card) :
    complexScore (vecMulVec v (star v)) (foldComplex s (flipped p e), q) =
      complexScore (vecMulVec v (star v)) (foldComplex s p, q) := by
  have h (t : ComplexSeed I) :
      phaseScore (vecMulVec v (star v)) t = (Fintype.card (I → Bool) : ℝ) *
        Complex.normSq (star v ⬝ᵥ complexPhaseVector t) := by
    let w := complexPhaseVector t
    have hm : vecMulVec v (star v) *ᵥ w = (star v ⬝ᵥ w) • v := by
      funext i
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [phaseScore, ← normalized_quad, complexQuad, hm, dotProduct_smul, smul_eq_mul,
      Matrix.star_dotProduct (complexPhaseVector t) v, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
  simp only [complexScore, pairedScore, h, support_overlap s p e v he]

/-- One-qubit complex equatorial label with diagonal residue `1 mod 4`, giving `(|0⟩ + i|1⟩) / √2`. -/
def plusISeed : ComplexSeed (Fin 1) := (fun _ => true, fun _ => true)

private theorem plusI_word (w : Fin 1 → Bool) :
    complexPhase plusISeed w = if w 0 then Complex.I else 1 := by
  simp [complexPhase, plusISeed, RealPhaseLaw.phaseSign, RealPhaseReadout.liftPhase,
    Qatlib.Foundations.BooleanFourier.CubeExpansion.character,
    Qatlib.Foundations.BooleanFourier.CubeExpansion.boolSign, RealPhaseLaw.enabled]

private theorem unit_inner (s : ComplexSeed I) :
    star (complexPhaseVector s) ⬝ᵥ complexPhaseVector s = 1 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, complex_phase_unit, Complex.ofReal_one]

/-- On the normalized one-qubit state `(|0⟩ + i|1⟩) / √2` with no readout flip,
the outcome `p = 0` occurs with probability one and the projector score is `2`,
whereas printed Eq. (21) with unconjugated `c_j` and positive phase gives `0`. -/
theorem plus_i_scores :
    let v := complexPhaseVector plusISeed
    let ρ := vecMulVec v (star v)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      complexReadoutProb ρ plusISeed (fun _ => false) = 1 ∧
      phaseScore ρ plusISeed = 2 ∧ Complex.normSq (v ⬝ᵥ complexPhase plusISeed) = 0 := by
  let v := complexPhaseVector plusISeed
  have hv : star v ⬝ᵥ v = 1 := unit_inner _
  have hquad : complexQuad (vecMulVec v (star v)) v = 1 := by
    rw [complexQuad, vecMulVec_mulVec, hv]
    simpa using hv
  have hz : complexReadoutKet plusISeed (fun _ => false) = v := by
    funext z
    simp [complexReadoutKet, v, Qatlib.Foundations.BooleanFourier.CubeExpansion.character]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_vecMulVec, dotProduct_comm, unit_inner]
  · rw [complexReadoutProb, hz]
    exact congrArg Complex.re hquad
  · rw [phaseScore, ← normalized_quad]
    change (Fintype.card (Fin 1 → Bool) : ℝ) * (complexQuad (vecMulVec v (star v)) v).re = 2
    rw [hquad]
    norm_num [Fintype.card_fun]
  · let eqv : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ => b
        invFun := fun w => w 0
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun i => congrArg w (Subsingleton.elim 0 i) }
    rw [dotProduct, ← eqv.sum_comp]
    simp only [Fintype.sum_bool, complexPhaseVector, plusI_word, eqv, Equiv.coe_fn_mk, ite_true,
      Bool.false_eq_true, ite_false]
    rw [div_mul_eq_mul_div, Complex.I_mul_I]
    simp only [Complex.normSq_eq_zero, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      pow_one, Nat.cast_ofNat, mul_one, one_div]
    ring

end QatlibClassicalShadows.Papers.EquatStabSh25.TargetOverlap
