module

public import QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real equatorial circuit readout

In the real branch of Algorithm 1, the diagonal phase layer precedes the
Hadamard layer and a computational-basis measurement. The measurement
word toggles exactly the indicated linear coefficients. Applying the
paper's label map to the joint distribution gives the real equatorial
Born law. The additional overall sign used in the moment proof cancels.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset
open Matrix
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout

set_option autoImplicit false

/-- The physical linear and strictly upper-triangular coefficients.
A Boolean assignment uses `true` for a zero coefficient and `false` for a one coefficient. -/
abbrev PhaseCoefficients (I : Type) [LT I] := I ⊕ {p : I × I // p.1 < p.2}

/-- Attach the common sign bit used in the sign-moment argument. -/
def liftPhase {I : Type} [LT I] (seed : PhaseCoefficients I → Bool) (b : Bool) :
    PhaseTerm I → Bool := Sum.elim (fun _ => b) seed

/-- The independently sampled common sign multiplies every phase amplitude by the same sign. -/
theorem phase_global_sign {I : Type} [Fintype I] [LinearOrder I] (seed : PhaseCoefficients I → Bool)
    (b : Bool) (z : I → Bool) :
    phaseSign (liftPhase seed b) z = boolSign b * phaseSign (liftPhase seed true) z := by
  simp only [phaseSign, character, Finset.prod_filter, Fintype.prod_sum_type]
  cases b
  · simp [liftPhase, enabled, boolSign]
    rfl
  · simp [liftPhase, enabled, boolSign]

/-- The real projector entries are invariant under the lifted common sign. -/
theorem phase_global_pair {I : Type} [Fintype I] [LinearOrder I] (seed : PhaseCoefficients I → Bool)
    (b : Bool) (x y : I → Bool) :
    phaseSign (liftPhase seed b) x * phaseSign (liftPhase seed b) y =
      phaseSign (liftPhase seed true) x * phaseSign (liftPhase seed true) y := by
  rw [phase_global_sign seed b x, phase_global_sign seed b y]
  cases b <;> simp [boolSign]

/-- The lifted seed consists of exactly one common bit and the original coefficients. -/
def liftPhaseEquiv (I : Type) [LT I] : (PhaseTerm I → Bool) ≃ Bool × (PhaseCoefficients I → Bool) where
  toFun s := (s (.inl ()), fun x => s (.inr x))
  invFun p := liftPhase p.2 p.1
  left_inv s := by funext x; cases x <;> simp [liftPhase]
  right_inv p := rfl

/-- The lifted seed space has exactly twice the number of physical coefficient labels. -/
theorem lifted_card (I : Type) [Fintype I] [LinearOrder I] :
    Fintype.card (PhaseTerm I → Bool) = 2 * Fintype.card (PhaseCoefficients I → Bool) := by
  rw [Fintype.card_congr (liftPhaseEquiv I), Fintype.card_prod, Fintype.card_bool]

private theorem phase_bits_sign {I : Type} [Fintype I] [LinearOrder I]
    (seed : SignCube (PhaseTerm I)) (z : I → Bool) :
    boolSign (phaseBits seed z) = phaseSign seed z := by
  have hs : phaseSign seed z ^ 2 = 1 := by
    rw [phaseSign, character, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun p _ => by cases seed p <;> norm_num [boolSign]
  rcases sq_eq_one_iff.mp hs with h | h <;> norm_num [phaseBits, boolSign, h]

/-- A real phase quadratic depends only on the original coefficient label. -/
theorem quad_global_sign {I : Type} [Fintype I] [LinearOrder I]
    (ρ : Matrix (I → Bool) (I → Bool) ℝ) (seed : PhaseCoefficients I → Bool) (b : Bool) :
    quad ρ (phaseBits (liftPhase seed b)) = quad ρ (phaseBits (liftPhase seed true)) := by
  simp only [quad_eq_dot, dotProduct, Matrix.mulVec, Finset.mul_sum, phase_bits_sign]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ρ i j * (phaseSign (liftPhase seed b) i * phaseSign (liftPhase seed b) j) := by ring
    _ = ρ i j * (phaseSign (liftPhase seed true) i * phaseSign (liftPhase seed true) j) := by
      rw [phase_global_pair]
    _ = _ := by ring

/-- Marginalizing the two common signs recovers the real label probability. -/
theorem quotient_born_mass {I : Type} [Fintype I] [LinearOrder I]
    (ρ : Matrix (I → Bool) (I → Bool) ℝ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (seed : PhaseCoefficients I → Bool) :
    (equatLaw ρ hρ ht).prob (liftPhase seed false) + (equatLaw ρ hρ ht).prob (liftPhase seed true) =
      quad ρ (phaseBits (liftPhase seed true)) / (Fintype.card (PhaseCoefficients I → Bool) : ℝ) := by
  change quad ρ (phaseBits (liftPhase seed false)) / (Fintype.card (PhaseTerm I → Bool) : ℝ) +
    quad ρ (phaseBits (liftPhase seed true)) / (Fintype.card (PhaseTerm I → Bool) : ℝ) = _
  rw [quad_global_sign, lifted_card, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

section

variable {I : Type} [LinearOrder I]

/-- Algorithm 1 toggles the linear bits selected by the readout word. -/
def foldPhase (seed : PhaseCoefficients I → Bool) (p : I → Bool) :
    PhaseCoefficients I → Bool
  | .inl i => if p i then !(seed (.inl i)) else seed (.inl i)
  | .inr q => seed (.inr q)

/-- For a fixed readout word, toggling is its own inverse. -/
theorem fold_phase_twice (seed : PhaseCoefficients I → Bool) (p : I → Bool) :
    foldPhase (foldPhase seed p) p = seed := by
  funext t
  cases t with
  | inl i => cases hp : p i <;> simp [foldPhase, hp]
  | inr q => rfl

variable [Fintype I]

private def readoutSupport (p : I → Bool) : Finset I :=
  univ.filter fun i => p i = true

private theorem fold_phase_sign (seed : PhaseCoefficients I → Bool) (p z : I → Bool) :
    phaseSign (liftPhase (foldPhase seed p) true) z =
      character (readoutSupport p) (fun i => !(z i)) *
        phaseSign (liftPhase seed true) z := by
  have layer (s : PhaseCoefficients I → Bool) :
      phaseSign (liftPhase s true) z =
        (∏ i, if z i = true then boolSign (s (.inl i)) else 1) *
          ∏ q : {q : I × I // q.1 < q.2},
            if (z q.val.1 && z q.val.2) = true then boolSign (s (.inr q)) else 1 := by
    simp only [phaseSign, character, Finset.prod_filter, Fintype.prod_sum_type]
    simp [liftPhase, enabled, boolSign]
    rfl
  have linear :
      (∏ i, if z i = true then boolSign (foldPhase seed p (.inl i)) else 1) =
        character (readoutSupport p) (fun i => !(z i)) *
          ∏ i, if z i = true then boolSign (seed (.inl i)) else 1 := by
    rw [character, readoutSupport, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hp : p i <;> cases hz : z i <;> cases hs : seed (.inl i) <;>
      norm_num [foldPhase, boolSign, hp, hz, hs]
  rw [layer, layer, linear, mul_assoc]
  rfl

private theorem readout_orthog (x y : I → Bool) :
    (∑ p : I → Bool, character (readoutSupport p) (fun i => !(x i)) *
      character (readoutSupport p) (fun i => !(y i))) =
        if x = y then (Fintype.card (I → Bool) : ℝ) else 0 := by
  classical
  let e : (I → Bool) ≃ Finset I :=
    { toFun := readoutSupport
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun p => funext fun i => by cases h : p i <;> simp [readoutSupport, h]
      right_inv := fun s => by ext i; simp [readoutSupport] }
  calc
    _ = ∑ s : Finset I, character s (fun i => !(x i)) * character s (fun i => !(y i)) :=
      e.sum_comp (fun s => character s (fun i => !(x i)) * character s (fun i => !(y i)))
    _ = _ := by
      rw [sum_character_mul]
      have heq : (fun i => !(x i)) = (fun i => !(y i)) ↔ x = y := by
        constructor
        · intro h
          funext i
          have hi := congrFun h i
          simpa using hi
        · exact congrArg fun (z : I → Bool) i => !(z i)
      simp only [heq]

/-- The real circuit matrix, with a diagonal phase layer applied before the Hadamards. -/
def readoutAmp (seed : PhaseCoefficients I → Bool) (p z : I → Bool) : ℝ :=
  character (univ.filter fun i => p i = true) (fun i => !(z i)) *
    phaseSign (liftPhase seed true) z / Real.sqrt (Fintype.card (I → Bool) : ℝ)

/-- The circuit row is the normalized real equatorial vector for the recorded label. -/
theorem readout_amplitude (seed : PhaseCoefficients I → Bool) (p z : I → Bool) :
    readoutAmp seed p z =
      phaseSign (liftPhase (foldPhase seed p) true) z / Real.sqrt (Fintype.card (I → Bool) : ℝ) := by
  rw [readoutAmp, fold_phase_sign]
  rfl

/-- The real conditional probability is the quadratic in a row of the circuit matrix. -/
def readoutProb (ρ : Matrix (I → Bool) (I → Bool) ℝ)
    (seed : PhaseCoefficients I → Bool) (p : I → Bool) : ℝ :=
  readoutAmp seed p ⬝ᵥ (ρ *ᵥ readoutAmp seed p)

private theorem words_pos : 0 < (Fintype.card (I → Bool) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := I → Bool)

/-- The conditional probability is the equatorial quadratic divided by the word count. -/
theorem readout_prob_fold (ρ : Matrix (I → Bool) (I → Bool) ℝ)
    (seed : PhaseCoefficients I → Bool) (p : I → Bool) :
    readoutProb ρ seed p =
      quad ρ (phaseBits (liftPhase (foldPhase seed p) true)) / (Fintype.card (I → Bool) : ℝ) := by
  have hroot : Real.sqrt (Fintype.card (I → Bool) : ℝ) ^ 2 = (Fintype.card (I → Bool) : ℝ) :=
    Real.sq_sqrt (le_of_lt words_pos)
  simp only [readoutProb, quad_eq_dot, dotProduct, Matrix.mulVec, Finset.mul_sum, readout_amplitude,
    phase_bits_sign, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  calc
    _ = (phaseSign (liftPhase (foldPhase seed p) true) x *
        (ρ x y * phaseSign (liftPhase (foldPhase seed p) true) y)) /
        Real.sqrt (Fintype.card (I → Bool) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hroot]

/-- Taking the real part of the complex Born quadratic gives the same conditional probability. -/
theorem readout_prob_complex (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (seed : PhaseCoefficients I → Bool) (p : I → Bool) :
    (star (fun z => (readoutAmp seed p z : ℂ)) ⬝ᵥ
      (ρ *ᵥ fun z => (readoutAmp seed p z : ℂ))).re = readoutProb (realPart ρ) seed p :=
  real_vector_quadratic ρ (readoutAmp seed p)

private theorem phase_sign_sq (seed : PhaseTerm I → Bool) (z : I → Bool) :
    phaseSign seed z ^ 2 = 1 := by
  rw [← phase_bits_sign]
  cases phaseBits seed z <;> norm_num [boolSign]

private theorem sum_fold_signs (seed : PhaseCoefficients I → Bool) (x y : I → Bool) :
    (∑ p : I → Bool, phaseSign (liftPhase (foldPhase seed p) true) x *
      phaseSign (liftPhase (foldPhase seed p) true) y) =
      if x = y then (Fintype.card (I → Bool) : ℝ) else 0 := by
  simp only [fold_phase_sign]
  have commute (p : I → Bool) :=
    mul_mul_mul_comm (character (readoutSupport p) (fun i => !(x i)))
      (phaseSign (liftPhase seed true) x) (character (readoutSupport p) (fun i => !(y i)))
      (phaseSign (liftPhase seed true) y)
  simp only [commute]
  rw [← Finset.sum_mul, readout_orthog]
  by_cases h : x = y
  · subst y
    simp [← sq, phase_sign_sq]
  · simp [h]

/-- For each fixed circuit setting, summing over the readout words gives the input trace. -/
theorem readout_sum (ρ : Matrix (I → Bool) (I → Bool) ℝ)
    (seed : PhaseCoefficients I → Bool) :
    (∑ p, readoutProb ρ seed p) = ρ.trace := by
  simp only [readout_prob_fold, ← Finset.sum_div, quad_eq_dot, dotProduct, Matrix.mulVec,
    Finset.mul_sum, phase_bits_sign]
  rw [Finset.sum_comm]
  have h (x : I → Bool) : (∑ p, ∑ y, phaseSign (liftPhase (foldPhase seed p) true) x *
      (ρ x y * phaseSign (liftPhase (foldPhase seed p) true) y)) =
      ρ x x * (Fintype.card (I → Bool) : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm _ (ρ x _), ← Finset.mul_sum, sum_fold_signs, mul_ite, mul_zero]
    simp
  simp only [h, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
  field_simp [ne_of_gt (words_pos (I := I))]

/-- The conditional circuit law for a real positive semidefinite trace-one state. -/
def readoutLaw (ρ : Matrix (I → Bool) (I → Bool) ℝ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (seed : PhaseCoefficients I → Bool) : FinDist (I → Bool) where
  prob := readoutProb ρ seed
  nonneg := fun p => by
    simpa only [readoutProb, star_trivial] using hρ.dotProduct_mulVec_nonneg (readoutAmp seed p)
  sum_one := (readout_sum ρ seed).trans ht

/-- Marginalizing the uniformly selected settings and the conditional readout gives the
Born weight of the recorded real equatorial label. -/
theorem fold_born_mass (ρ : Matrix (I → Bool) (I → Bool) ℝ)
    (target : PhaseCoefficients I → Bool) :
    (∑ p : I → Bool, ∑ seed : PhaseCoefficients I → Bool,
      if foldPhase seed p = target then
        readoutProb ρ seed p / (Fintype.card (PhaseCoefficients I → Bool) : ℝ) else 0) =
      quad ρ (phaseBits (liftPhase target true)) / (Fintype.card (PhaseCoefficients I → Bool) : ℝ) := by
  have fold_eq (p : I → Bool) (seed : PhaseCoefficients I → Bool) :
      foldPhase seed p = target ↔ seed = foldPhase target p := by
    constructor
    · intro h
      rw [← h, fold_phase_twice]
    · rintro rfl
      exact fold_phase_twice _ _
  simp only [fold_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, readout_prob_fold,
    fold_phase_twice, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt (words_pos (I := I))]

/-- Real circuit sampling and forgetting the auxiliary common sign give the same label law. -/
theorem readout_matches_equat (ρ : Matrix (I → Bool) (I → Bool) ℝ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (target : PhaseCoefficients I → Bool) :
    (∑ p : I → Bool, ∑ seed : PhaseCoefficients I → Bool,
      if foldPhase seed p = target then
        (readoutLaw ρ hρ ht seed).prob p / (Fintype.card (PhaseCoefficients I → Bool) : ℝ) else 0) =
      (equatLaw ρ hρ ht).prob (liftPhase target false) +
        (equatLaw ρ hρ ht).prob (liftPhase target true) := by
  rw [quotient_born_mass]
  exact fold_born_mass ρ target

end

end QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
