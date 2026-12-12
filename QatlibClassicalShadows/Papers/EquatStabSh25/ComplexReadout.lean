module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
import Mathlib.Tactic.Ring

/-! # Complex circuit readout

For Algorithm 1, adding twice a terminal bit to a diagonal residue
toggles its high bit. The corresponding Walsh sign converts the circuit
row to the normalized phase vector. Summing the circuit outcomes of a
uniformly chosen setting gives the complex equatorial label law.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The sign coefficients and the low bit of each modulo-four diagonal residue. -/
abbrev ComplexSeed (I : Type) [LT I] := (PhaseCoefficients I → Bool) × (I → Bool)

/-- A terminal word adds twice its bits to the modulo-four diagonal. -/
def foldComplex (s : ComplexSeed I) (p : I → Bool) : ComplexSeed I :=
  (foldPhase s.1 p, s.2)

omit [Fintype I] in
private theorem fold_complex_twice (s : ComplexSeed I) (p : I → Bool) :
    foldComplex (foldComplex s p) p = s := by
  simp [foldComplex, fold_phase_twice]

/-- The effective complex measurement ket for a selected circuit and terminal word. -/
def complexReadoutKet (s : ComplexSeed I) (p w : I → Bool) : ℂ :=
  (character (univ.filter fun i => p i = true) (fun i => !(w i)) : ℂ) *
    complexPhaseVector s w

private theorem factor_high_phase (h : PhaseCoefficients I → Bool) (p w : I → Bool) :
    phaseSign (liftPhase (foldPhase h p) true) w =
      character (univ.filter fun i => p i = true) (fun i => !(w i)) *
        phaseSign (liftPhase h true) w := by
  have heq := readout_amplitude h p w
  have hcard : 0 < (Fintype.card (I → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn := (Real.sqrt_pos.mpr hcard).ne'
  have hscaled := congrArg (fun r : ℝ => r * Real.sqrt (Fintype.card (I → Bool) : ℝ)) heq
  simpa only [readoutAmp, div_mul_cancel₀ _ hn, eq_comm] using hscaled

/-- The circuit ket has the phase amplitudes of the recorded complex coefficient label. -/
theorem complex_readout_fold (s : ComplexSeed I) (p w : I → Bool) :
    complexReadoutKet s p w = complexPhaseVector (foldComplex s p) w := by
  simp only [complexReadoutKet, complexPhaseVector, complexPhase, foldComplex, factor_high_phase,
    Complex.ofReal_mul, div_eq_mul_inv]
  ac_rfl

/-- The complex conditional readout probability is the effective ket's Born weight. -/
def complexReadoutProb (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (s : ComplexSeed I) (p : I → Bool) : ℝ :=
  (star (complexReadoutKet s p) ⬝ᵥ (ρ *ᵥ complexReadoutKet s p)).re

/-- Uniform settings followed by the terminal basis measurement have the stated ESPOVM label mass. -/
theorem complex_fold_born_mass (ρ : Matrix (I → Bool) (I → Bool) ℂ) (target : ComplexSeed I) :
    (∑ p : I → Bool, ∑ s : ComplexSeed I,
      if foldComplex s p = target then
        complexReadoutProb ρ s p / (Fintype.card (ComplexSeed I) : ℝ) else 0) =
      (Fintype.card (I → Bool) : ℝ) *
        (star (complexPhaseVector target) ⬝ᵥ (ρ *ᵥ complexPhaseVector target)).re /
          (Fintype.card (ComplexSeed I) : ℝ) := by
  have hfold (p : I → Bool) (s : ComplexSeed I) :
      foldComplex s p = target ↔ s = foldComplex target p := by
    constructor
    · intro h
      rw [← h, fold_complex_twice]
    · rintro rfl
      exact fold_complex_twice _ _
  have hprob (s : ComplexSeed I) (p : I → Bool) :
      complexReadoutProb ρ s p =
        (star (complexPhaseVector (foldComplex s p)) ⬝ᵥ
          (ρ *ᵥ complexPhaseVector (foldComplex s p))).re := by
    rw [complexReadoutProb, show complexReadoutKet s p = complexPhaseVector (foldComplex s p)
      from funext (complex_readout_fold s p)]
  simp only [hfold, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hprob, fold_complex_twice,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring


private def lowPhase (b w : I → Bool) : ℂ :=
  ∏ i, Complex.I ^ (if b i && w i then (1 : ℤ) else 0)

omit [LinearOrder I] in
private theorem low_phase_mul_star (b w : I → Bool) : star (lowPhase b w) * lowPhase b w = 1 := by
  simp only [lowPhase, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  cases b i <;> cases w i <;> simp [Complex.conj_I, Complex.I_mul_I]

private theorem ket_factors (s : ComplexSeed I) (p w : I → Bool) :
    complexReadoutKet s p w = (readoutAmp s.1 p w : ℂ) * lowPhase s.2 w := by
  simp only [complexReadoutKet, complexPhaseVector, complexPhase, readoutAmp, lowPhase,
    Complex.ofReal_div, Complex.ofReal_mul]
  ring

private def lowState (ρ : Matrix (I → Bool) (I → Bool) ℂ) (b : I → Bool) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  fun z w => star (lowPhase b z) * ρ z w * lowPhase b w

private theorem low_state_trace (ρ : Matrix (I → Bool) (I → Bool) ℂ) (b : I → Bool) :
    (lowState ρ b).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, lowState]
  refine Finset.sum_congr rfl fun w _ => ?_
  calc
    _ = (star (lowPhase b w) * lowPhase b w) * ρ w w := by ring
    _ = _ := by rw [low_phase_mul_star, one_mul]

private theorem complex_readout_eq_real (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (s : ComplexSeed I) (p : I → Bool) :
    complexReadoutProb ρ s p = readoutProb (realPart (lowState ρ s.2)) s.1 p := by
  have h :
      star (complexReadoutKet s p) ⬝ᵥ (ρ *ᵥ complexReadoutKet s p) =
        star (fun w => (readoutAmp s.1 p w : ℂ)) ⬝ᵥ
          (lowState ρ s.2 *ᵥ fun w => (readoutAmp s.1 p w : ℂ)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, ket_factors,
      star_mul, lowState]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
  rw [complexReadoutProb, h, real_vector_quadratic, readoutProb]

/-- For each fixed setting the sum of all complex readout weights is the real input trace. -/
theorem complex_readout_sum (ρ : Matrix (I → Bool) (I → Bool) ℂ) (s : ComplexSeed I) :
    (∑ p, complexReadoutProb ρ s p) = ρ.trace.re := by
  simp only [complex_readout_eq_real, readout_sum]
  rw [← low_state_trace ρ s.2]
  change (∑ w, (lowState ρ s.2 w w).re) =
    Complex.reAddGroupHom (∑ w, lowState ρ s.2 w w)
  rw [map_sum]
  rfl

/-- On a density matrix each complex setting defines a finite conditional probability law. -/
def complexReadoutLaw (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (s : ComplexSeed I) : FinDist (I → Bool) where
  prob := complexReadoutProb ρ s
  nonneg p := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg (complexReadoutKet s p))).1
  sum_one := by rw [complex_readout_sum, ht, Complex.one_re]



/-- The complex phase layer acts first, followed by the Hadamard transform. -/
def complexCircuit (s : ComplexSeed I) : Matrix (I → Bool) (I → Bool) ℂ :=
  (Matrix.of fun p w =>
    ((character (Finset.univ.filter fun i => p i = true) (fun i => !(w i)) /
      Real.sqrt (Fintype.card (I → Bool) : ℝ) : ℝ) : ℂ)) *
      Matrix.diagonal (fun z => (starRingEnd ℂ) (complexPhase s z))

/-- Conjugating a circuit row gives the measurement ket at that computational output. -/
theorem complex_circuit_row (s : ComplexSeed I) (p w : I → Bool) :
    (starRingEnd ℂ) (complexCircuit s p w) = complexReadoutKet s p w := by
  simp only [complexCircuit, Matrix.mul_diagonal, Matrix.of_apply, map_mul, Complex.conj_ofReal,
    Complex.conj_conj, complexReadoutKet, complexPhaseVector, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv, map_inv₀]
  ac_rfl

/-- The complex conditional law reads the diagonal of the evolved state. -/
theorem complex_readout_diagonal (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (s : ComplexSeed I) (p : I → Bool) :
    complexReadoutProb ρ s p = ((complexCircuit s * ρ * (complexCircuit s)ᴴ) p p).re := by
  apply congrArg Complex.re
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    ← complex_circuit_row, Complex.star_def, Complex.conj_conj, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A normalized density matrix gives a normalized ESPOVM law on the recorded labels. -/
def complexLabelLaw (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) : FinDist (ComplexSeed I) where
  prob target := (Fintype.card (I → Bool) : ℝ) *
    (star (complexPhaseVector target) ⬝ᵥ (ρ *ᵥ complexPhaseVector target)).re /
      (Fintype.card (ComplexSeed I) : ℝ)
  nonneg target := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg (complexPhaseVector target))).1)
    (Nat.cast_nonneg _)
  sum_one := by
    simp only [← complex_fold_born_mass]
    rw [Finset.sum_comm]
    have fiber (p : I → Bool) :
        (∑ target : ComplexSeed I, ∑ s : ComplexSeed I,
          if foldComplex s p = target then
            complexReadoutProb ρ s p / (Fintype.card (ComplexSeed I) : ℝ) else 0) =
          ∑ s : ComplexSeed I, complexReadoutProb ρ s p / (Fintype.card (ComplexSeed I) : ℝ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [fiber]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_div, complex_readout_sum, ht, Complex.one_re, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero (α := ComplexSeed I))

/-- The normalized recorded-label law is the sum of exactly those circuit outcomes
whose folded coefficients equal the requested label. -/
theorem complex_law_from_circuit (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (target : ComplexSeed I) :
    (complexLabelLaw ρ hρ ht).prob target =
      ∑ p : I → Bool, ∑ s : ComplexSeed I,
        if foldComplex s p = target then
          (complexReadoutLaw ρ hρ ht s).prob p / (Fintype.card (ComplexSeed I) : ℝ) else 0 :=
  (complex_fold_born_mass ρ target).symm

end QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
