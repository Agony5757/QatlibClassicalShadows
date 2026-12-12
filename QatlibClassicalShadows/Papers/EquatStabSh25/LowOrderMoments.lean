module

public import QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment
public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # First and second equatorial moments, POVMs and joint inverse channels

[EquatStabSh25], Appendix A Lemma 2 Eqs. (A1)–(A15) and §III Eqs. (6)–(11),
derive the first and second uniform projector moments of the complex and real
equatorial ensembles, prove POVM completeness, and establish exact operator
reconstruction `M⁻¹(M(ρ)) = ρ` (complex) and transpose-even reconstruction
`M_real⁻¹(M_real(ρ)) = (ρ + ρᵀ) / 2` (real).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators Classical
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment

namespace QatlibClassicalShadows.Papers.EquatStabSh25.LowOrderMoments

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Two-copy computational basis index. -/
abbrev PairWord (I : Type) := (I → Bool) × (I → Bool)

/-- Tensor square of a state vector in the two-copy computational basis. -/
def sqVector {R : Type} [Mul R] (v : (I → Bool) → R) : PairWord I → R :=
  fun p => v p.1 * v p.2

/-- Two-copy SWAP operator `∑ |xy⟩⟨yx|` over `ℂ`. -/
def complexSwapOp (I : Type) : Matrix (PairWord I) (PairWord I) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Coincident-coordinate projector `∑ |xx⟩⟨xx|` over `ℂ`. -/
def complexDiagPairOp (I : Type) : Matrix (PairWord I) (PairWord I) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1 then 1 else 0

/-- Two-copy SWAP operator `∑ |xy⟩⟨yx|` over `ℝ`. -/
def realSwapOp (I : Type) : Matrix (PairWord I) (PairWord I) ℝ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Unnormalized maximally-entangled pairing `∑ |xx⟩⟨yy|` over `ℝ`. -/
def realBellPairOp (I : Type) : Matrix (PairWord I) (PairWord I) ℝ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- Coincident-coordinate projector `∑ |xx⟩⟨xx|` over `ℝ`. -/
def realDiagPairOp (I : Type) : Matrix (PairWord I) (PairWord I) ℝ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1 then 1 else 0

private def zeroWord (I : Type) : I → Bool := fun _ => false

private theorem real_phase_zero (s : PhaseCoefficients I → Bool) :
    phaseSign (liftPhase s true) (zeroWord I) = 1 := by
  simp [phaseSign, liftPhase, character, Finset.prod_filter, Fintype.prod_sum_type,
    enabled, boolSign, zeroWord]

private theorem complex_phase_zero (s : ComplexSeed I) :
    complexPhase s (zeroWord I) = 1 := by
  simp [complexPhase, real_phase_zero, zeroWord]

private theorem complex_vec_zero (s : ComplexSeed I) :
    complexPhaseVector s (zeroWord I) = (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ := by
  rw [complexPhaseVector, complex_phase_zero, one_div]

private theorem real_vec_zero (s : PhaseCoefficients I → Bool) :
    realPhaseVector (liftPhase s true) (zeroWord I) =
      (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ := by
  simp [realPhaseVector, sign_bits, real_phase_zero]

private theorem card_words_pos_real : (0 : ℝ) < (Fintype.card (I → Bool) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := I → Bool)

private theorem card_words_ne_zero_complex : (Fintype.card (I → Bool) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr card_words_pos_real.ne'

private theorem sqrt_mul_sqrt_complex :
    (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
      (starRingEnd ℂ) (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ =
      (Fintype.card (I → Bool) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt card_words_pos_real.le, Complex.ofReal_natCast]

omit [LinearOrder I] in
private theorem wordCount_pair_iff (a b c d z : I → Bool) :
    wordCount ![a, b, z] = wordCount ![c, d, z] ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have eval (u v w t : I → Bool) :
      wordCount ![u, v, w] t =
        (if u = t then 1 else 0) + (if v = t then 1 else 0) + (if w = t then 1 else 0) := by
    rw [wordCount, Finset.card_filter, Fin.sum_univ_three]
    rfl
  constructor
  · intro h
    have hcount (t : I → Bool) :
        (if a = t then 1 else 0) + (if b = t then 1 else 0) =
          (if c = t then 1 else 0) + (if d = t then 1 else 0) := by
      have ht := congrFun h t
      rw [eval, eval] at ht
      omega
    by_cases hac : a = c
    · subst hac
      left
      refine ⟨rfl, ?_⟩
      have hb := hcount b
      have hd := hcount d
      by_cases hbd : b = d
      · exact hbd
      · by_cases hab : a = b
        · subst hab
          have : (if a = d then 1 else 0) + (if a = d then 1 else 0) =
              (if a = d then 1 else 0) + (if d = d then 1 else 0) := hd
          simp [hbd] at this
        · simp [hab, Ne.symm hbd] at hb
    · by_cases had : a = d
      · subst had
        right
        refine ⟨rfl, ?_⟩
        have hb := hcount b
        have hc := hcount c
        by_cases hbc : b = c
        · exact hbc
        · by_cases hab : a = b
          · subst hab
            have : (if a = c then 1 else 0) + (if a = c then 1 else 0) =
                (if c = c then 1 else 0) + (if a = c then 1 else 0) := hc
            simp [hbc] at this
          · simp [hab, Ne.symm hbc] at hb
      · have ha := hcount a
        have hca : c ≠ a := Ne.symm hac
        have hda : d ≠ a := Ne.symm had
        simp [hca, hda] at ha
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · funext t
      rw [eval, eval]
      omega

omit [LinearOrder I] in
private theorem wordCount_single_iff (a c z : I → Bool) :
    wordCount ![a, z, z] = wordCount ![c, z, z] ↔ a = c := by
  have h := wordCount_pair_iff (I := I) a z c z z
  constructor
  · intro heq
    rcases h.mp heq with ⟨hac, _⟩ | ⟨rfl, rfl⟩
    · exact hac
    · rfl
  · rintro rfl
    rfl

private theorem oddWords_pair_iff (a b c d z : I → Bool) :
    oddWords (Fin.append ![a, b, z] ![c, d, z]) = ∅ ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d) := by
  have hcard (t : I → Bool) :
      (univ.filter fun k : Fin 6 => Fin.append ![a, b, z] ![c, d, z] k = t).card =
        (if a = t then 1 else 0) + (if b = t then 1 else 0) + (if c = t then 1 else 0) +
          (if d = t then 1 else 0) + 2 * (if z = t then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_six]
    change (if a = t then 1 else 0) + (if b = t then 1 else 0) + (if z = t then 1 else 0) +
      (if c = t then 1 else 0) + (if d = t then 1 else 0) + (if z = t then 1 else 0) = _
    omega
  have heven :
      oddWords (Fin.append ![a, b, z] ![c, d, z]) = ∅ ↔
        ∀ t : I → Bool, Even ((if a = t then 1 else 0) + (if b = t then 1 else 0) +
          (if c = t then 1 else 0) + (if d = t then 1 else 0)) := by
    simp only [oddWords, Finset.filter_eq_empty_iff, mem_univ, forall_const, hcard]
    refine forall_congr' fun t => ?_
    rw [not_not, Nat.even_add, iff_true_intro (even_two_mul _), iff_true]
  rw [heven]
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      right; right
      refine ⟨rfl, ?_⟩
      by_cases hcd : c = d
      · exact hcd
      · rcases h c with ⟨k, hk⟩
        have hdc : d ≠ c := Ne.symm hcd
        by_cases hac : a = c
        · subst hac; simp [hdc] at hk; omega
        · simp [hac, hdc] at hk; omega
    · by_cases hac : a = c
      · subst hac
        left
        refine ⟨rfl, ?_⟩
        by_cases hbd : b = d
        · exact hbd
        · rcases h b with ⟨k, hk⟩
          have hdb : d ≠ b := Ne.symm hbd
          simp [hab, hdb] at hk
          omega
      · by_cases had : a = d
        · subst had
          right; left
          refine ⟨rfl, ?_⟩
          by_cases hbc : b = c
          · exact hbc
          · rcases h b with ⟨k, hk⟩
            have hcb : c ≠ b := Ne.symm hbc
            simp [hab, hcb] at hk
            omega
        · rcases h a with ⟨k, hk⟩
          have hba : b ≠ a := Ne.symm hab
          have hca : c ≠ a := Ne.symm hac
          have hda : d ≠ a := Ne.symm had
          simp [hba, hca, hda] at hk
          omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t
    · refine ⟨(if a = t then 1 else 0) + (if b = t then 1 else 0), by omega⟩
    · refine ⟨(if a = t then 1 else 0) + (if b = t then 1 else 0), by omega⟩
    · refine ⟨(if a = t then 1 else 0) + (if c = t then 1 else 0), by omega⟩

private theorem oddWords_single_iff (a c z : I → Bool) :
    oddWords (Fin.append ![a, z, z] ![c, z, z]) = ∅ ↔ a = c := by
  have h := oddWords_pair_iff (I := I) a z c z z
  constructor
  · intro heq
    rcases h.mp heq with ⟨hac, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hac
    · rfl
    · rfl
  · rintro rfl
    exact h.mpr (Or.inl ⟨rfl, rfl⟩)

/-- Appendix A, Lemma 2(i) Eq. (A1): the uniform complex equatorial first moment is `I / 2ⁿ`. -/
theorem complex_first_moment :
    (Fintype.card (ComplexSeed I) : ℂ)⁻¹ •
        (∑ s : ComplexSeed I, vecMulVec (complexPhaseVector s) (star (complexPhaseVector s))) =
      ((Fintype.card (I → Bool) : ℂ)⁻¹) • (1 : Matrix (I → Bool) (I → Bool) ℂ) := by
  ext a c
  have h3 := complex_tensor_entry (I := I) ![a, zeroWord I, zeroWord I] ![c, zeroWord I, zeroWord I]
  simp only [wordCount_single_iff] at h3
  have hterm (s : ComplexSeed I) :
      (∏ k : Fin 3, complexPhaseVector s (![a, zeroWord I, zeroWord I] k)) *
          (∏ k : Fin 3, (starRingEnd ℂ) (complexPhaseVector s (![c, zeroWord I, zeroWord I] k))) =
        (complexPhaseVector s a * (starRingEnd ℂ) (complexPhaseVector s c)) *
          ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, complex_vec_zero]
    calc
      _ = (complexPhaseVector s a * (starRingEnd ℂ) (complexPhaseVector s c)) *
          (((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
              (starRingEnd ℂ) (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
              (starRingEnd ℂ) (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹)) := by ring
      _ = _ := by rw [sqrt_mul_sqrt_complex, ← mul_inv, ← pow_two]
  simp only [hterm, ← Finset.sum_mul] at h3
  have hd2 : ((Fintype.card (I → Bool) : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 card_words_ne_zero_complex
  have hscaled := congrArg (fun t : ℂ => t * (Fintype.card (I → Bool) : ℂ) ^ 2) h3
  simp only [div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ hd2, mul_one] at hscaled
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, smul_eq_mul, Matrix.one_apply]
  rw [mul_comm, ← div_eq_mul_inv, hscaled]
  by_cases hac : a = c
  · subst hac
    simp only [ite_true]
    field_simp [card_words_ne_zero_complex]
  · simp [hac]

/-- The scaled complex equatorial projectors sum to the identity (ESPOVM completeness). -/
theorem complex_povm_sum_one :
    ∑ s : ComplexSeed I,
      ((Fintype.card (I → Bool) : ℂ) / (Fintype.card (ComplexSeed I) : ℂ)) •
        vecMulVec (complexPhaseVector s) (star (complexPhaseVector s)) = 1 := by
  rw [← Finset.smul_sum, div_eq_mul_inv, mul_smul, complex_first_moment, smul_smul,
    mul_inv_cancel₀ card_words_ne_zero_complex, one_smul]

/-- Appendix A, Lemma 2(i) Eq. (A1): the uniform real equatorial first moment is `I / 2ⁿ`. -/
theorem real_first_moment :
    (Fintype.card (PhaseCoefficients I → Bool) : ℝ)⁻¹ •
        (∑ s : PhaseCoefficients I → Bool,
          vecMulVec (realPhaseVector (liftPhase s true)) (realPhaseVector (liftPhase s true))) =
      ((Fintype.card (I → Bool) : ℝ)⁻¹) • (1 : Matrix (I → Bool) (I → Bool) ℝ) := by
  ext a c
  have h3 := real_tensor_entry (I := I) ![a, zeroWord I, zeroWord I] ![c, zeroWord I, zeroWord I]
  simp only [oddWords_single_iff] at h3
  have hsq : (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ *
      (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ = (Fintype.card (I → Bool) : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt card_words_pos_real.le]
  have hterm (s : PhaseCoefficients I → Bool) :
      (∏ k : Fin 3, realPhaseVector (liftPhase s true) (![a, zeroWord I, zeroWord I] k)) *
          (∏ k : Fin 3, realPhaseVector (liftPhase s true) (![c, zeroWord I, zeroWord I] k)) =
        (realPhaseVector (liftPhase s true) a * realPhaseVector (liftPhase s true) c) *
          ((Fintype.card (I → Bool) : ℝ) ^ 2)⁻¹ := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, real_vec_zero]
    calc
      _ = (realPhaseVector (liftPhase s true) a * realPhaseVector (liftPhase s true) c) *
          (((Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ *
              (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹) *
            ((Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ *
              (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹)) := by ring
      _ = _ := by rw [hsq, ← mul_inv, ← pow_two]
  simp only [uniformMean, hterm, ← Finset.sum_mul] at h3
  have hd2 : ((Fintype.card (I → Bool) : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 card_words_pos_real.ne'
  have hscaled := congrArg (fun t : ℝ => t * (Fintype.card (I → Bool) : ℝ) ^ 2) h3
  simp only [div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ hd2, mul_one] at hscaled
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, Matrix.one_apply]
  rw [mul_comm, ← div_eq_mul_inv, hscaled]
  by_cases hac : a = c
  · subst hac
    simp only [ite_true]
    field_simp [card_words_pos_real.ne']
  · simp [hac]

/-- The scaled real equatorial projectors sum to the identity (RESPOVM completeness). -/
theorem real_povm_sum_one :
    ∑ s : PhaseCoefficients I → Bool,
      ((Fintype.card (I → Bool) : ℝ) / (Fintype.card (PhaseCoefficients I → Bool) : ℝ)) •
        vecMulVec (realPhaseVector (liftPhase s true)) (realPhaseVector (liftPhase s true)) = 1 := by
  rw [← Finset.smul_sum, div_eq_mul_inv, mul_smul, real_first_moment, smul_smul,
    mul_inv_cancel₀ card_words_pos_real.ne', one_smul]

/-- Appendix A, Lemma 2(ii) Eq. (A2): the uniform complex equatorial second moment is
`(I + SWAP - ∑ |xx⟩⟨xx|) / 4ⁿ`. -/
theorem complex_second_moment :
    (Fintype.card (ComplexSeed I) : ℂ)⁻¹ •
        (∑ s : ComplexSeed I,
          vecMulVec (sqVector (complexPhaseVector s)) (star (sqVector (complexPhaseVector s)))) =
      ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ •
        ((1 : Matrix (PairWord I) (PairWord I) ℂ) + complexSwapOp I - complexDiagPairOp I) := by
  ext p q
  have h3 := complex_tensor_entry (I := I) ![p.1, p.2, zeroWord I] ![q.1, q.2, zeroWord I]
  simp only [wordCount_pair_iff] at h3
  have hterm (s : ComplexSeed I) :
      (∏ k : Fin 3, complexPhaseVector s (![p.1, p.2, zeroWord I] k)) *
          (∏ k : Fin 3, (starRingEnd ℂ) (complexPhaseVector s (![q.1, q.2, zeroWord I] k))) =
        (sqVector (complexPhaseVector s) p * (starRingEnd ℂ) (sqVector (complexPhaseVector s) q)) *
          (Fintype.card (I → Bool) : ℂ)⁻¹ := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, complex_vec_zero, sqVector, map_mul]
    calc
      _ = (complexPhaseVector s p.1 * complexPhaseVector s p.2 *
            ((starRingEnd ℂ) (complexPhaseVector s q.1) *
              (starRingEnd ℂ) (complexPhaseVector s q.2))) *
          ((Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ) (Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℂ)⁻¹) := by ring
      _ = _ := by rw [sqrt_mul_sqrt_complex]
  simp only [hterm, ← Finset.sum_mul] at h3
  have hscaled := congrArg (fun t : ℂ => t * (Fintype.card (I → Bool) : ℂ)) h3
  simp only [div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ card_words_ne_zero_complex,
    mul_one] at hscaled
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    complexSwapOp, complexDiagPairOp, Matrix.of_apply]
  rw [mul_comm, ← div_eq_mul_inv, hscaled]
  have hcube : ((Fintype.card (I → Bool) : ℂ) ^ 3)⁻¹ * (Fintype.card (I → Bool) : ℂ) =
      ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ := by
    field_simp [card_words_ne_zero_complex]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  by_cases h1 : p1 = q1 ∧ p2 = q2
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases h2 : p1 = p2
    · subst h2
      simp only [or_self, and_self, ite_true, hcube]
      ring
    · simp only [and_self, true_or, ite_true, h2, Ne.symm h2, false_and, ite_false, hcube]
      ring
  · by_cases h2 : p1 = q2 ∧ p2 = q1
    · rcases h2 with ⟨rfl, rfl⟩
      have hne : p1 ≠ p2 := fun heq => h1 ⟨heq, heq.symm⟩
      have hne_pair : (p1, p2) ≠ (p2, p1) := fun hp => hne (congrArg Prod.fst hp)
      simp only [hne, Ne.symm hne, hne_pair, and_self, or_true, ite_true, ite_false, hcube]
      ring
    · have hne_pair : (p1, p2) ≠ (q1, q2) := fun hp =>
        h1 ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      have hnot_diag : ¬ (p1 = p2 ∧ q1 = q2 ∧ p1 = q1) := fun ⟨a, b, c⟩ =>
        h1 ⟨c, a.symm.trans (c.trans b)⟩
      simp only [h1, h2, hne_pair, hnot_diag, or_self, ite_false]
      ring

/-- Appendix A, Lemma 2(iii) Eq. (A3): the uniform real equatorial second moment is
`(I + SWAP + ∑ |xx⟩⟨yy| - 2 ∑ |xx⟩⟨xx|) / 4ⁿ`. -/
theorem real_second_moment :
    (Fintype.card (PhaseCoefficients I → Bool) : ℝ)⁻¹ •
        (∑ s : PhaseCoefficients I → Bool,
          vecMulVec (sqVector (realPhaseVector (liftPhase s true)))
            (sqVector (realPhaseVector (liftPhase s true)))) =
      ((Fintype.card (I → Bool) : ℝ) ^ 2)⁻¹ •
        ((1 : Matrix (PairWord I) (PairWord I) ℝ) + realSwapOp I + realBellPairOp I -
          (2 : ℝ) • realDiagPairOp I) := by
  ext p q
  have h3 := real_tensor_entry (I := I) ![p.1, p.2, zeroWord I] ![q.1, q.2, zeroWord I]
  simp only [oddWords_pair_iff] at h3
  have hsq : (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ *
      (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ = (Fintype.card (I → Bool) : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt card_words_pos_real.le]
  have hterm (s : PhaseCoefficients I → Bool) :
      (∏ k : Fin 3, realPhaseVector (liftPhase s true) (![p.1, p.2, zeroWord I] k)) *
          (∏ k : Fin 3, realPhaseVector (liftPhase s true) (![q.1, q.2, zeroWord I] k)) =
        (sqVector (realPhaseVector (liftPhase s true)) p *
            sqVector (realPhaseVector (liftPhase s true)) q) *
          (Fintype.card (I → Bool) : ℝ)⁻¹ := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, real_vec_zero, sqVector]
    calc
      _ = (realPhaseVector (liftPhase s true) p.1 * realPhaseVector (liftPhase s true) p.2 *
            (realPhaseVector (liftPhase s true) q.1 * realPhaseVector (liftPhase s true) q.2)) *
          ((Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹ *
            (Real.sqrt (Fintype.card (I → Bool) : ℝ))⁻¹) := by ring
      _ = _ := by rw [hsq]
  simp only [uniformMean, hterm, ← Finset.sum_mul] at h3
  have hscaled := congrArg (fun t : ℝ => t * (Fintype.card (I → Bool) : ℝ)) h3
  simp only [div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ card_words_pos_real.ne',
    mul_one] at hscaled
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, realSwapOp, realBellPairOp,
    realDiagPairOp, Matrix.of_apply]
  rw [mul_comm, ← div_eq_mul_inv, hscaled]
  have hcube : ((Fintype.card (I → Bool) : ℝ) ^ 3)⁻¹ * (Fintype.card (I → Bool) : ℝ) =
      ((Fintype.card (I → Bool) : ℝ) ^ 2)⁻¹ := by
    field_simp [card_words_pos_real.ne']
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  by_cases h1 : p1 = q1 ∧ p2 = q2
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases h2 : p1 = p2
    · subst h2
      simp only [and_self, or_self, ite_true, hcube]
      ring
    · simp only [and_self, true_or, h2, Ne.symm h2, false_and, ite_true, ite_false, hcube]
      ring
  · by_cases h2 : p1 = q2 ∧ p2 = q1
    · rcases h2 with ⟨rfl, rfl⟩
      have hne : p1 ≠ p2 := fun heq => h1 ⟨heq, heq.symm⟩
      have hne_pair : (p1, p2) ≠ (p2, p1) := fun hp => hne (congrArg Prod.fst hp)
      simp only [hne, Ne.symm hne, hne_pair, and_self, true_or, or_true, ite_true, ite_false,
        hcube]
      ring
    · by_cases h3 : p1 = p2 ∧ q1 = q2
      · rcases h3 with ⟨rfl, rfl⟩
        have hne : p1 ≠ q1 := fun heq => h1 ⟨heq, heq⟩
        have hne_pair : (p1, p1) ≠ (q1, q1) := fun hp => hne (congrArg Prod.fst hp)
        simp only [hne, hne_pair, and_self, or_true, and_false, ite_true, ite_false, hcube]
        ring
      · have hne_pair : (p1, p2) ≠ (q1, q2) := fun hp =>
          h1 ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        have hnot_diag : ¬ (p1 = p2 ∧ q1 = q2 ∧ p1 = q1) := fun ⟨a, b, _⟩ => h3 ⟨a, b⟩
        simp only [h1, h2, h3, hne_pair, hnot_diag, or_self, ite_false]
        ring

/-- Complex equatorial measurement channel (first component of Eq. (10)). -/
def complexEquatChannel (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  ∑ s : ComplexSeed I,
    (((Fintype.card (I → Bool) : ℂ) / (Fintype.card (ComplexSeed I) : ℂ)) *
      (star (complexPhaseVector s) ⬝ᵥ (ρ *ᵥ complexPhaseVector s))) •
        vecMulVec (complexPhaseVector s) (star (complexPhaseVector s))

/-- Computational-basis measurement channel (second component of Eq. (10)). -/
def compBasisChannel (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  Matrix.diagonal (fun x => ρ x x)

/-- Real equatorial measurement channel acting on a complex operator. -/
def realEquatChannel (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  ∑ s : PhaseCoefficients I → Bool,
    (((Fintype.card (I → Bool) : ℂ) / (Fintype.card (PhaseCoefficients I → Bool) : ℂ)) *
      (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
        (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ)))) •
        vecMulVec (fun z => (realPhaseVector (liftPhase s true) z : ℂ))
          (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))

/-- Inverted complex channel map `M⁻¹(O₁, O₂) = 2ⁿ O₁ + O₂ - tr(O₂) I` of Eq. (11). -/
def complexInverseChannel (O₁ O₂ : Matrix (I → Bool) (I → Bool) ℂ) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  (Fintype.card (I → Bool) : ℂ) • O₁ + O₂ - O₂.trace • (1 : Matrix (I → Bool) (I → Bool) ℂ)

/-- Inverted real channel map `M_real⁻¹(O₁, O₂) = 2ⁿ⁻¹ O₁ + O₂ - (tr(O₂)/2) I` of Eq. (11). -/
def realInverseChannel (O₁ O₂ : Matrix (I → Bool) (I → Bool) ℂ) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  ((Fintype.card (I → Bool) : ℂ) / 2) • O₁ + O₂ -
    (O₂.trace / 2) • (1 : Matrix (I → Bool) (I → Bool) ℂ)

private theorem complex_channel_entry (ρ : Matrix (I → Bool) (I → Bool) ℂ) (x y : I → Bool) :
    complexEquatChannel ρ x y =
      ((Fintype.card (I → Bool) : ℂ)⁻¹) *
        (ρ x y + (if x = y then ρ.trace - ρ x x else 0)) := by
  have h2 (a b : I → Bool) :
      ((Fintype.card (ComplexSeed I) : ℂ)⁻¹ *
        ∑ s : ComplexSeed I,
          complexPhaseVector s a * complexPhaseVector s x *
            ((starRingEnd ℂ) (complexPhaseVector s b) *
              (starRingEnd ℂ) (complexPhaseVector s y))) =
        ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ *
          ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
            (if a = y ∧ x = b then 1 else 0) -
            if a = x ∧ b = y ∧ a = b then 1 else 0) := by
    have hc := congrArg (fun M : Matrix (PairWord I) (PairWord I) ℂ => M (a, x) (b, y))
      (complex_second_moment (I := I))
    simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
      Complex.star_def, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      complexSwapOp, complexDiagPairOp, Matrix.of_apply, sqVector, map_mul] at hc
    convert hc using 4
    by_cases h : a = y ∧ x = b <;> simp [h]
  have hexpand :
      complexEquatChannel ρ x y =
        (Fintype.card (I → Bool) : ℂ) * ∑ b : I → Bool, ∑ a : I → Bool,
          ρ b a * ((Fintype.card (ComplexSeed I) : ℂ)⁻¹ *
            ∑ s : ComplexSeed I,
              complexPhaseVector s a * complexPhaseVector s x *
                ((starRingEnd ℂ) (complexPhaseVector s b) *
                  (starRingEnd ℂ) (complexPhaseVector s y))) := by
    simp only [complexEquatChannel, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, Complex.star_def, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Finset.sum_mul, div_eq_mul_inv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hexpand]
  have hsub :
      (∑ b : I → Bool, ∑ a : I → Bool,
          ρ b a * ((Fintype.card (ComplexSeed I) : ℂ)⁻¹ *
            ∑ s : ComplexSeed I,
              complexPhaseVector s a * complexPhaseVector s x *
                ((starRingEnd ℂ) (complexPhaseVector s b) *
                  (starRingEnd ℂ) (complexPhaseVector s y)))) =
        ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ *
          ∑ b : I → Bool, ∑ a : I → Bool,
            ρ b a * ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
              (if a = y ∧ x = b then 1 else 0) -
              if a = x ∧ b = y ∧ a = b then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2 a b]
    ring
  rw [hsub]
  have hinner :
      (∑ b : I → Bool, ∑ a : I → Bool,
        ρ b a * ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
          (if a = y ∧ x = b then 1 else 0) -
          if a = x ∧ b = y ∧ a = b then 1 else 0)) =
        ρ x y + (if x = y then ρ.trace - ρ x x else 0) := by
    have split (b a : I → Bool) :
        ρ b a * ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
            (if a = y ∧ x = b then 1 else 0) -
            if a = x ∧ b = y ∧ a = b then 1 else 0) =
          (if x = y then (if b = a then ρ b a else 0) else 0) +
            (if b = x then (if a = y then ρ b a else 0) else 0) -
            if x = y then (if b = x then (if a = x then ρ b a else 0) else 0) else 0 := by
      by_cases hxy : x = y
      · subst hxy
        by_cases hba : b = a
        · subst hba
          by_cases hbx : b = x
          · subst hbx; simp
          · simp [hbx, Ne.symm hbx]
        · by_cases hbx : b = x
          · subst hbx; simp [hba, Ne.symm hba]
          · by_cases hax : a = x
            · subst hax; simp [hba, Ne.symm hba]
            · simp [hba, Ne.symm hba, hbx, hax]
      · by_cases hpair : b = x ∧ a = y
        · rcases hpair with ⟨rfl, rfl⟩
          simp [hxy, Ne.symm hxy]
        · have hnot1 : (a, x) ≠ (b, y) := fun h => hxy (congrArg Prod.snd h)
          have hnot2 : ¬ (a = y ∧ x = b) := fun ⟨h1, h2⟩ => hpair ⟨h2.symm, h1⟩
          have hnot3 : ¬ (a = x ∧ b = y ∧ a = b) := fun ⟨h1, h2, h3⟩ => hxy (h1.symm.trans (h3.trans h2))
          by_cases hbx : b = x
          · subst hbx
            have hay : a ≠ y := fun h => hpair ⟨rfl, h⟩
            simp [hxy, hay, hnot1]
          · simp [hxy, hbx, hnot1, hnot2, hnot3]
    simp_rw [split, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    by_cases hxy : x = y
    · subst hxy
      simp [Matrix.trace, Matrix.diag_apply]
    · simp [hxy]
  rw [hinner, ← mul_assoc]
  have hscale : (Fintype.card (I → Bool) : ℂ) * ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ =
      (Fintype.card (I → Bool) : ℂ)⁻¹ := by
    field_simp [card_words_ne_zero_complex]
  rw [hscale]

/-- Eqs. (10)–(11) & (A15): the complex equatorial and computational channels invert
exactly on every operator `ρ`. -/
theorem complex_channel_inverse (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    complexInverseChannel (complexEquatChannel ρ) (compBasisChannel ρ) = ρ := by
  ext x y
  simp only [complexInverseChannel, compBasisChannel, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply,
    complex_channel_entry]
  have htr : (Matrix.diagonal fun z => ρ z z).trace = ρ.trace := by
    simp [Matrix.trace, Matrix.diag_apply]
  rw [htr, ← mul_assoc, mul_inv_cancel₀ card_words_ne_zero_complex, one_mul]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

/-- Eq. (11) trace-one form: for `tr(ρ) = 1`, `2ⁿ M₁(ρ) + M₂(ρ) - I = ρ`. -/
theorem complex_channel_inverse_trace_one (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (ht : ρ.trace = 1) :
    (Fintype.card (I → Bool) : ℂ) • complexEquatChannel ρ + compBasisChannel ρ - 1 = ρ := by
  have h := complex_channel_inverse ρ
  have htr : (compBasisChannel ρ).trace = 1 := by
    simpa [compBasisChannel, Matrix.trace, Matrix.diag_apply] using ht
  simpa [complexInverseChannel, htr] using h

/-- Eq. (6) & (A11): exact complex equatorial expectation identity for arbitrary operators `ρ, O`. -/
theorem complex_expectation_identity (ρ O : Matrix (I → Bool) (I → Bool) ℂ) :
    (∑ s : ComplexSeed I,
        ((Fintype.card (I → Bool) : ℂ) ^ 2 / (Fintype.card (ComplexSeed I) : ℂ)) *
          (star (complexPhaseVector s) ⬝ᵥ (ρ *ᵥ complexPhaseVector s)) *
          (star (complexPhaseVector s) ⬝ᵥ (O *ᵥ complexPhaseVector s))) +
      (∑ x : I → Bool, ρ x x * O x x) - ρ.trace * O.trace = (ρ * O).trace := by
  have hinv := congrArg (fun M => (M * O).trace) (complex_channel_inverse ρ)
  have htr : (compBasisChannel ρ).trace = ρ.trace := by
    simp [compBasisChannel, Matrix.trace, Matrix.diag_apply]
  have h1 : (complexEquatChannel ρ * O).trace =
      ∑ s : ComplexSeed I,
        ((Fintype.card (I → Bool) : ℂ) / (Fintype.card (ComplexSeed I) : ℂ)) *
          (star (complexPhaseVector s) ⬝ᵥ (ρ *ᵥ complexPhaseVector s)) *
          (star (complexPhaseVector s) ⬝ᵥ (O *ᵥ complexPhaseVector s)) := by
    simp only [complexEquatChannel, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : (compBasisChannel ρ * O).trace = ∑ x : I → Bool, ρ x x * O x x := by
    simp [compBasisChannel, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  simp only [complexInverseChannel, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    trace_sub, trace_add, trace_smul, smul_eq_mul, htr, h1, h2, Finset.mul_sum] at hinv
  rw [← hinv]
  congr 2
  refine Finset.sum_congr rfl fun s _ => by ring

private theorem real_channel_entry (ρ : Matrix (I → Bool) (I → Bool) ℂ) (x y : I → Bool) :
    realEquatChannel ρ x y =
      ((Fintype.card (I → Bool) : ℂ)⁻¹) *
        (ρ x y + ρ y x + (if x = y then ρ.trace - 2 * ρ x x else 0)) := by
  have h2 (a b : I → Bool) :
      ((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ *
        ∑ s : PhaseCoefficients I → Bool,
          ((realPhaseVector (liftPhase s true) a : ℂ) * (realPhaseVector (liftPhase s true) x : ℂ)) *
            ((realPhaseVector (liftPhase s true) b : ℂ) * (realPhaseVector (liftPhase s true) y : ℂ))) =
        ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ *
          ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
            (if a = y ∧ x = b then 1 else 0) +
            (if a = x ∧ b = y then 1 else 0) -
            2 * if a = x ∧ b = y ∧ a = b then 1 else 0) := by
    have hr := congrArg (fun M : Matrix (PairWord I) (PairWord I) ℝ => (M (a, x) (b, y) : ℂ))
      (real_second_moment (I := I))
    simpa only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, realSwapOp, realBellPairOp,
      realDiagPairOp, Matrix.of_apply, sqVector, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_ofNat, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one,
      Complex.ofReal_zero] using hr
  have hexpand :
      realEquatChannel ρ x y =
        (Fintype.card (I → Bool) : ℂ) * ∑ b : I → Bool, ∑ a : I → Bool,
          ρ b a * ((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ *
            ∑ s : PhaseCoefficients I → Bool,
              ((realPhaseVector (liftPhase s true) a : ℂ) *
                  (realPhaseVector (liftPhase s true) x : ℂ)) *
                ((realPhaseVector (liftPhase s true) b : ℂ) *
                  (realPhaseVector (liftPhase s true) y : ℂ))) := by
    simp only [realEquatChannel, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hexpand]
  have hsub :
      (∑ b : I → Bool, ∑ a : I → Bool,
          ρ b a * ((Fintype.card (PhaseCoefficients I → Bool) : ℂ)⁻¹ *
            ∑ s : PhaseCoefficients I → Bool,
              ((realPhaseVector (liftPhase s true) a : ℂ) *
                  (realPhaseVector (liftPhase s true) x : ℂ)) *
                ((realPhaseVector (liftPhase s true) b : ℂ) *
                  (realPhaseVector (liftPhase s true) y : ℂ)))) =
        ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ *
          ∑ b : I → Bool, ∑ a : I → Bool,
            ρ b a * ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
              (if a = y ∧ x = b then 1 else 0) +
              (if a = x ∧ b = y then 1 else 0) -
              2 * if a = x ∧ b = y ∧ a = b then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2 a b]
    ring
  rw [hsub]
  have hinner :
      (∑ b : I → Bool, ∑ a : I → Bool,
        ρ b a * ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
          (if a = y ∧ x = b then 1 else 0) +
          (if a = x ∧ b = y then 1 else 0) -
          2 * if a = x ∧ b = y ∧ a = b then 1 else 0)) =
        ρ x y + ρ y x + (if x = y then ρ.trace - 2 * ρ x x else 0) := by
    have split (b a : I → Bool) :
        ρ b a * ((if (a, x) = (b, y) then (1 : ℂ) else 0) +
            (if a = y ∧ x = b then 1 else 0) +
            (if a = x ∧ b = y then 1 else 0) -
            2 * if a = x ∧ b = y ∧ a = b then 1 else 0) =
          (if x = y then (if b = a then ρ b a else 0) else 0) +
            (if b = x then (if a = y then ρ b a else 0) else 0) +
            (if b = y then (if a = x then ρ b a else 0) else 0) -
            if x = y then (if b = x then (if a = x then 2 * ρ b a else 0) else 0) else 0 := by
      by_cases hxy : x = y
      · subst hxy
        by_cases hba : b = a
        · subst hba
          by_cases hbx : b = x
          · subst hbx; simp; ring
          · simp [hbx, Ne.symm hbx]
        · by_cases hbx : b = x
          · subst hbx; simp [hba, Ne.symm hba]
          · by_cases hax : a = x
            · subst hax; simp [hba, Ne.symm hba]
            · simp [hba, Ne.symm hba, hbx, hax]
      · have hnot1 : (a, x) ≠ (b, y) := fun h => hxy (congrArg Prod.snd h)
        by_cases hbx : b = x
        · subst hbx
          by_cases hay : a = y
          · subst hay; simp [hxy, hnot1]
          · simp [hxy, hay, hnot1]
        · by_cases hby : b = y
          · subst hby
            by_cases hax : a = x
            · subst hax; simp [hxy, hbx, hnot1]
            · simp [hxy, hbx, hax, hnot1]
          · simp [hxy, hbx, Ne.symm hbx, hby, hnot1]
    simp_rw [split, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    by_cases hxy : x = y
    · subst hxy
      simp [Matrix.trace, Matrix.diag_apply]
      ring
    · simp [hxy]
  rw [hinner, ← mul_assoc]
  have hscale : (Fintype.card (I → Bool) : ℂ) * ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ =
      (Fintype.card (I → Bool) : ℂ)⁻¹ := by
    field_simp [card_words_ne_zero_complex]
  rw [hscale]

/-- Eqs. (10)–(11) & Appendix A: on any complex operator `ρ`, the inverted real
equatorial + computational channel reconstructs the exact transpose-even part `(ρ + ρᵀ) / 2`. -/
theorem real_channel_transpose_even (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    realInverseChannel (realEquatChannel ρ) (compBasisChannel ρ) = (1 / 2 : ℂ) • (ρ + ρᵀ) := by
  ext x y
  simp only [realInverseChannel, compBasisChannel, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply,
    Matrix.transpose_apply, real_channel_entry]
  have htr : (Matrix.diagonal fun z => ρ z z).trace = ρ.trace := by
    simp [Matrix.trace, Matrix.diag_apply]
  have hcancel : ((Fintype.card (I → Bool) : ℂ) / 2) * (Fintype.card (I → Bool) : ℂ)⁻¹ = 1 / 2 := by
    field_simp [card_words_ne_zero_complex]
  rw [htr, ← mul_assoc, hcancel]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    ring
  · simp only [hxy, ite_false]
    ring

/-- For a Hermitian input `ρ`, the real scheme reconstructs its entrywise real part. -/
theorem real_channel_hermitian_real_part (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hρ : ρ.IsHermitian) :
    realInverseChannel (realEquatChannel ρ) (compBasisChannel ρ) =
      complexify (RealStateReduction.realPart ρ) := by
  rw [real_channel_transpose_even]
  ext x y
  have hxy : ρ y x = (starRingEnd ℂ) (ρ x y) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hρ y) x).symm
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
    complexify, RealStateReduction.realPart, hxy]
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- For any transpose-symmetric operator `ρᵀ = ρ`, the real scheme gives exact reconstruction. -/
theorem real_channel_inverse_symm (ρ : Matrix (I → Bool) (I → Bool) ℂ) (hsym : ρᵀ = ρ) :
    realInverseChannel (realEquatChannel ρ) (compBasisChannel ρ) = ρ := by
  rw [real_channel_transpose_even, hsym]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Eq. (7) & (A14): exact RESPOVM expectation identity for any transpose-symmetric observable `O`. -/
theorem real_expectation_identity (ρ O : Matrix (I → Bool) (I → Bool) ℂ) (hO : Oᵀ = O) :
    (∑ s : PhaseCoefficients I → Bool,
        ((Fintype.card (I → Bool) : ℂ) ^ 2 / (2 * (Fintype.card (PhaseCoefficients I → Bool) : ℂ))) *
          (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
            (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) *
          (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
            (O *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ)))) +
      (∑ x : I → Bool, ρ x x * O x x) - (ρ.trace * O.trace) / 2 = (ρ * O).trace := by
  have hinv := congrArg (fun M => (M * O).trace) (real_channel_transpose_even ρ)
  have hsym_tr : (((1 / 2 : ℂ) • (ρ + ρᵀ)) * O).trace = (ρ * O).trace := by
    have ht : (ρᵀ * O).trace = (ρ * O).trace := by
      have h1 := Matrix.trace_transpose (ρᵀ * O)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hO, Matrix.trace_mul_comm] at h1
      exact h1.symm
    simp only [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul, ht]
    ring
  rw [hsym_tr] at hinv
  have htr : (compBasisChannel ρ).trace = ρ.trace := by
    simp [compBasisChannel, Matrix.trace, Matrix.diag_apply]
  have h1 : (realEquatChannel ρ * O).trace =
      ∑ s : PhaseCoefficients I → Bool,
        ((Fintype.card (I → Bool) : ℂ) / (Fintype.card (PhaseCoefficients I → Bool) : ℂ)) *
          (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
            (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) *
          (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
            (O *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) := by
    simp only [realEquatChannel, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : (compBasisChannel ρ * O).trace = ∑ x : I → Bool, ρ x x * O x x := by
    simp [compBasisChannel, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  simp only [realInverseChannel, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    trace_sub, trace_add, trace_smul, smul_eq_mul, htr, h1, h2, Finset.mul_sum] at hinv
  rw [← hinv]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  · ring

end QatlibClassicalShadows.Papers.EquatStabSh25.LowOrderMoments
