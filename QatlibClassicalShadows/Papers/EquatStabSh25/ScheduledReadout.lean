module

public import QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Distinct equatorial projectors and scheduled Born readout

The amplitude at zero removes global phase ambiguity. Singleton and pair
words determine all coefficient bits in the circuit. The resulting projectors
therefore have the cardinalities in Eqs. (3) and (4).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset
open QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment

variable {n : ℕ}

private def singletonWord (i : Fin n) : Fin n → Bool := fun j => decide (j = i)
private def pairWord (e : Edge n) : Fin n → Bool := fun j => decide (j = e.val.1 ∨ j = e.val.2)

private theorem singleton_phase (s : ComplexSeed (Fin n)) (i : Fin n) :
    (starRingEnd ℂ) (complexPhase s (singletonWord i)) =
      localPhase (s.1 (.inl i)) (s.2 i) true := by
  rw [complex_schedule_phase, cz_schedule_product]
  have h (e : Edge n) : czSign e (singletonWord i) = 1 := by
    have hn : ¬ (e.val.1 = i ∧ e.val.2 = i) :=
      fun he => e.property.ne (he.1.trans he.2.symm)
    simp [czSign, singletonWord, hn]
  simp only [h, ite_self, prod_const_one, Complex.ofReal_one, mul_one]
  rw [Finset.prod_eq_single i]
  · simp [singletonWord]
  · intro j _ hj
    simp [singletonWord, hj, localPhase]
  · simp

private theorem pair_edge_sign (e f : Edge n) :
    czSign f (pairWord e) = if f = e then -1 else 1 := by
  have he : (f.val.1 = e.val.1 ∨ f.val.1 = e.val.2) ∧
      (f.val.2 = e.val.1 ∨ f.val.2 = e.val.2) ↔ f = e := by
    constructor
    · rintro ⟨h | h, k | k⟩
      · exact False.elim (f.property.ne (h.trans k.symm))
      · exact Subtype.ext (Prod.ext h k)
      · have hu := f.property
        rw [h, k] at hu
        exact False.elim (e.property.not_ge hu.le)
      · exact False.elim (f.property.ne (h.trans k.symm))
    · rintro rfl
      simp
  simp [czSign, pairWord, he]

private theorem pair_schedule (s : ComplexSeed (Fin n)) (e : Edge n) :
    (starRingEnd ℂ) (complexPhase s (pairWord e)) =
      (∏ i, localPhase (s.1 (.inl i)) (s.2 i) (pairWord e i)) *
        (boolSign (s.1 (.inr e)) : ℂ) := by
  rw [complex_schedule_phase, cz_schedule_product, Finset.prod_eq_single e]
  · simp only [pair_edge_sign, ite_true]
    cases s.1 (.inr e) <;> simp [boolSign]
  · intro f _ hf
    simp [pair_edge_sign, hf]
  · simp

private theorem local_inj (a b c d : Bool)
    (he : localPhase a b true = localPhase c d true) : a = c ∧ b = d := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [localPhase] at hr
  all_goals norm_num [localPhase] at hi
  all_goals simp

/-- Single-wire and two-wire words recover every programmed phase coefficient. -/
theorem complex_phase_injective :
    Function.Injective (complexPhase (I := Fin n)) := by
  intro s t h
  have hp (w) := congrArg (starRingEnd ℂ) (congrFun h w)
  have diagonal (i : Fin n) : s.1 (.inl i) = t.1 (.inl i) ∧ s.2 i = t.2 i := by
    apply local_inj
    simpa only [singleton_phase] using hp (singletonWord i)
  refine Prod.ext (funext ?_) (funext fun i => (diagonal i).2)
  rintro (i | e)
  · exact (diagonal i).1
  · have hpair := hp (pairWord e)
    simp only [pair_schedule, fun i => (diagonal i).1, fun i => (diagonal i).2] at hpair
    have hn : (∏ i, localPhase (t.1 (.inl i)) (t.2 i) (pairWord e i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      simp only [localPhase]
      split_ifs <;> simp [Complex.I_ne_zero]
    have hs := mul_left_cancel₀ hn hpair
    change s.1 (.inr e) = t.1 (.inr e)
    generalize s.1 (.inr e) = a at hs ⊢
    generalize t.1 (.inr e) = b at hs ⊢
    cases a <;> cases b <;> norm_num [boolSign] at hs
    all_goals rfl

end QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open Matrix

variable {n : ℕ}

/-- Real coefficients are exactly the complex settings with zero low diagonal bits. -/
def realSetting (s : PhaseCoefficients (Fin n) → Bool) : ComplexSeed (Fin n) :=
  (s, fun _ => false)

/-- No Y-basis measurement occurs when all low diagonal bits vanish. -/
theorem real_row_x (s : PhaseCoefficients (Fin n) → Bool) (i : Fin n) (p : Bool) :
    localRow (s (.inl i)) false p ᵥ* measuredPauli (s (.inl i)) false =
      (if p then (-1 : ℂ) else 1) • localRow (s (.inl i)) false p :=
  local_pauli_readout _ _ _

/-- With no low phases the scheduled complex ket is the real protocol ket. -/
theorem real_setting_vector (s : PhaseCoefficients (Fin n) → Bool) (w : Fin n → Bool) :
    complexPhaseVector (realSetting s) w = (realPhaseVector (liftPhase s true) w : ℂ) := by
  simp [complexPhaseVector, complexPhase, realPhaseVector, realSetting, sign_bits, div_eq_mul_inv,
    mul_comm]

/-- The computational all-zero entry fixes the otherwise arbitrary global phase. -/
private theorem phase_zero (s : ComplexSeed (Fin n)) :
    complexPhase s (fun _ => false) = 1 := by
  simp [complexPhase, phase_from_cz_schedule, czSign]

/-- The normalized projector uniquely determines all programmed coefficients. -/
theorem complex_projector_injective :
    Function.Injective (fun s : ComplexSeed (Fin n) =>
      vecMulVec (complexPhaseVector s) (star (complexPhaseVector s))) := by
  intro s t he
  apply complex_phase_injective
  funext z
  have h := congrArg (fun A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => A z (fun _ => false)) he
  have hd : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : (Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  simp only [vecMulVec_apply, Pi.star_apply, complexPhaseVector, phase_zero, Complex.star_def,
    map_div₀, map_one, Complex.conj_ofReal] at h
  exact (div_left_inj' hn).mp (mul_right_cancel₀ (one_div_ne_zero hn) h)

/-- The physical real projectors also distinguish their binary settings. -/
theorem real_projector_injective :
    Function.Injective (fun s : PhaseCoefficients (Fin n) → Bool =>
      vecMulVec (realPhaseVector (liftPhase s true)) (realPhaseVector (liftPhase s true))) := by
  intro s t he
  have h : realSetting s = realSetting t := by
    apply complex_projector_injective
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ => M i j) he
    simp only [vecMulVec_apply] at hij
    simp only [vecMulVec_apply, Pi.star_apply, real_setting_vector, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, hij]
  exact congrArg Prod.fst h

/-- Exact cardinality of the distinct normalized complex projectors in Eq. (3). -/
theorem complex_projector_count (n : ℕ) :
    Nat.card (Set.range fun s : ComplexSeed (Fin n) =>
      vecMulVec (complexPhaseVector s) (star (complexPhaseVector s))) =
      2 ^ (n + n.choose 2 + n) := by
  rw [Nat.card_congr (Equiv.ofInjective _ complex_projector_injective).symm,
    Nat.card_eq_fintype_card, complex_seed_count]

/-- Exact cardinality of the distinct normalized real projectors in Eq. (4). -/
theorem real_projector_count (n : ℕ) :
    Nat.card (Set.range fun s : PhaseCoefficients (Fin n) → Bool =>
      vecMulVec (realPhaseVector (liftPhase s true)) (realPhaseVector (liftPhase s true))) =
      2 ^ (n + n.choose 2) := by
  rw [Nat.card_congr (Equiv.ofInjective _ real_projector_injective).symm,
    Nat.card_eq_fintype_card, real_seed_count]

end QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The matrix of the selected CZ rounds followed by the programmed Pauli measurements. -/
def scheduleMatrix (s : ComplexSeed (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun p z =>
    (∏ i, localRow (s.1 (.inl i)) (s.2 i) (p i) (z i)) *
      ((∏ r, ∏ e ∈ roundEdges s.1 r, czSign e z : ℝ) : ℂ) /
        (Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℂ)

/-- The local Pauli rows after the CZ rounds implement the ideal readout matrix. -/
theorem schedule_matrix_eq (s : ComplexSeed (Fin n)) :
    scheduleMatrix s = complexCircuit s := by
  ext p z
  exact (complex_row_schedule s p z).symm

/-- The terminal word on the scheduled real setting reads the original RESPOVM amplitude. -/
theorem real_scheduled_row (s : PhaseCoefficients (Fin n) → Bool) (p z : Fin n → Bool) :
    scheduleMatrix (realSetting s) p z = (readoutAmp s p z : ℂ) := by
  rw [schedule_matrix_eq]
  apply (starRingEnd ℂ).injective
  rw [complex_circuit_row, complexReadoutKet, real_setting_vector, Complex.conj_ofReal]
  simp [QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction.realPhaseVector, readoutAmp,
    sign_bits, div_eq_mul_inv]
  ring

/-- The recorded ESPOVM label law comes from this explicit CZ and local Pauli implementation. -/
theorem scheduled_born_law (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (target : ComplexSeed (Fin n)) :
    (complexLabelLaw ρ hρ ht).prob target =
      ∑ p : Fin n → Bool, ∑ s : ComplexSeed (Fin n),
        if foldComplex s p = target then ((scheduleMatrix s * ρ * (scheduleMatrix s)ᴴ) p p).re /
          (Fintype.card (ComplexSeed (Fin n)) : ℝ) else 0 := by
  rw [complex_law_from_circuit]
  simp only [complexReadoutLaw, complex_readout_diagonal, schedule_matrix_eq]


open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol

/-- The zero-low-bit scheduled circuit gives the real readout probability on a complex input. -/
theorem real_scheduled_diagonal (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (s : PhaseCoefficients (Fin n) → Bool) (p : Fin n → Bool) :
    ((scheduleMatrix (realSetting s) * ρ * (scheduleMatrix (realSetting s))ᴴ) p p).re =
      readoutProb (RealStateReduction.realPart ρ) s p := by
  have hk : complexReadoutKet (realSetting s) p = fun z => (readoutAmp s p z : ℂ) := by
    funext z
    rw [← complex_circuit_row, ← schedule_matrix_eq, real_scheduled_row, Complex.conj_ofReal]
  rw [schedule_matrix_eq, ← complex_readout_diagonal, complexReadoutProb, hk, readout_prob_complex]

/-- Summing the scheduled real circuit probabilities gives the physical real label mass. -/
theorem real_scheduled_born (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (target : PhaseCoefficients (Fin n) → Bool) :
    let law := equatLaw (RealStateReduction.realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)
    (∑ p : Fin n → Bool, ∑ s : PhaseCoefficients (Fin n) → Bool,
      if foldPhase s p = target then
        ((scheduleMatrix (realSetting s) * ρ * (scheduleMatrix (realSetting s))ᴴ) p p).re /
          (Fintype.card (PhaseCoefficients (Fin n) → Bool) : ℝ) else 0) =
      law.prob (liftPhase target false) + law.prob (liftPhase target true) := by
  simp only [real_scheduled_diagonal]
  exact readout_matches_equat _ (real_part_psd ρ hρ) (real_part_trace ρ ht) target

/-- Only occupied rounds contribute to the all-to-all two-wire depth. -/
theorem occupied_depth_le (s : PhaseCoefficients (Fin n) → Bool) :
    (univ.filter fun r => (roundEdges s r).Nonempty).card ≤ n := by
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

end QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout
