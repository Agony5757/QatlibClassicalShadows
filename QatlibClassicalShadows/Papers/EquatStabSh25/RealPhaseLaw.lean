module

public import QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParity
public import Qatlib.Foundations.Math.Boolean.BooleanFourier.KwiseMoments.MomentMatching
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

/-! # Real equatorial phases and their low-order sign moments

A random bit chooses each linear and quadratic coefficient. An additional global
sign represents the same equatorial projector. After canceling the repeated words,
a product with at most six factors has a nontrivial Walsh character on the coefficients
unless every configuration word occurs an even number of times.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParity

namespace QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw

/-- Independent constant, linear, and strictly upper-triangular quadratic coefficients. -/
abbrev PhaseTerm (I : Type) [LT I] := Unit ⊕ (I ⊕ {p : I × I // p.1 < p.2})

/-- Whether the coefficient contributes to the phase of the given word. -/
def enabled {I : Type} [LT I] (z : I → Bool) : PhaseTerm I → Bool
  | .inl _ => true
  | .inr (.inl i) => z i
  | .inr (.inr p) => z p.val.1 && z p.val.2

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The phase sign of a configuration word for the given assignment of coefficients. -/
def phaseSign (seed : SignCube (PhaseTerm I)) (z : I → Bool) : ℝ :=
  character (univ.filter fun t => enabled z t = true) seed

private def oddTerms (S : Finset (I → Bool)) : Finset (PhaseTerm I) :=
  univ.filter fun t => ¬ Even (S.filter fun z => enabled z t = true).card

private theorem sign_pow (b : Bool) (n : ℕ) : boolSign b ^ n =
    if Even n then 1 else boolSign b := by
  cases b <;> simp [boolSign, neg_one_pow_eq_ite]

private theorem prod_phase (S : Finset (I → Bool)) (seed : SignCube (PhaseTerm I)) :
    (∏ z ∈ S, phaseSign seed z) = character (oddTerms S) seed := by
  simp only [phaseSign, oddTerms, character, prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun t _ => ?_
  rw [prod_ite, prod_const, prod_const_one, mul_one, sign_pow]
  by_cases h : Even (S.filter fun z => enabled z t = true).card <;> simp [h]

private theorem empty_of_empty_terms (S : Finset (I → Bool)) (hsize : S.card ≤ 6)
    (hempty : oddTerms S = ∅) : S = ∅ := by
  have even_test (t : PhaseTerm I) : Even (S.filter fun z => enabled z t = true).card := by
    by_contra h
    have ht : t ∈ oddTerms S := mem_filter.mpr ⟨mem_univ t, h⟩
    simp [hempty] at ht
  have hS : Even S.card := by simpa [enabled] using even_test (.inl ())
  have hbit (i : I) : Even (S.filter fun z => z i = true).card :=
    even_test (.inr (.inl i))
  refine small_odd_support_empty S hsize hS hbit fun i j => ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · simpa [enabled, Bool.and_eq_true] using even_test (.inr (.inr ⟨(i, j), hij⟩))
  · subst j
    simpa only [and_self] using hbit i
  · simpa [enabled, Bool.and_eq_true, and_comm] using even_test (.inr (.inr ⟨(j, i), hij⟩))

/-- Distinct nonempty word products of order at most six have zero mean over real phases. -/
theorem phase_product_mean (S : Finset (I → Bool)) (hsize : S.card ≤ 6) :
    uniformMean (fun seed => ∏ z ∈ S, phaseSign seed z) = if S = ∅ then 1 else 0 := by
  simp only [prod_phase, uniformMean_character]
  by_cases h : S = ∅
  · subst S
    simp [oddTerms]
  · have ht : oddTerms S ≠ ∅ := fun he => h (empty_of_empty_terms S hsize he)
    rw [ite_eq_right ht, ite_eq_right h]

private theorem phase_pow (seed : SignCube (PhaseTerm I)) (z : I → Bool) (n : ℕ) :
    phaseSign seed z ^ n = if Even n then 1 else phaseSign seed z := by
  rw [phaseSign, character, ← prod_pow]
  by_cases h : Even n <;> simp [sign_pow, h]

/-- Configuration words with odd multiplicity in a tuple of phase factors. -/
def oddWords {n : ℕ} (word : Fin n → I → Bool) : Finset (I → Bool) :=
  univ.filter fun z => ¬ Even ((univ : Finset (Fin n)).filter fun i => word i = z).card

private theorem odd_words_card {n : ℕ} (word : Fin n → I → Bool) : (oddWords word).card ≤ n := by
  have support : oddWords word ⊆ univ.image word := by
    intro z hz
    by_contra h
    have hempty : ((univ : Finset (Fin n)).filter fun i => word i = z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact h (mem_image.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩)
    simp [oddWords, hempty] at hz
  exact (card_le_card support).trans (by simpa using card_image_le (s := univ) (f := word))

/-- The real equatorial sign product in Eq. (18) has mean one exactly for even
multiplicities, before the uniform vector-amplitude normalization. -/
theorem tuple_phase_mean {n : ℕ} (word : Fin n → I → Bool) (hn : n ≤ 6) :
    uniformMean (fun seed => ∏ i, phaseSign seed (word i)) =
      if oddWords word = ∅ then 1 else 0 := by
  have product (seed : SignCube (PhaseTerm I)) :
      (∏ i, phaseSign seed (word i)) = ∏ z ∈ oddWords word, phaseSign seed z := by
    rw [← Finset.prod_fiberwise' univ word (phaseSign seed)]
    simp only [prod_const, phase_pow, oddWords, prod_filter]
    apply prod_congr rfl
    intro z _
    by_cases h : Even ((univ : Finset (Fin n)).filter fun i => word i = z).card <;> simp [h]
  simp_rw [product]
  exact phase_product_mean (oddWords word) ((odd_words_card word).trans hn)

/-- The sign assignment on all words induced by the coefficient seed. -/
def phaseBits (seed : SignCube (PhaseTerm I)) : SignCube (I → Bool) := fun z => by
  classical
  exact decide (phaseSign seed z = 1)

/-- The sign of the induced bit is the original phase sign. -/
theorem sign_bits (seed : SignCube (PhaseTerm I)) (z : I → Bool) :
    boolSign (phaseBits seed z) = phaseSign seed z := by
  have hs := phase_pow seed z 2
  rw [ite_eq_left (show Even (2 : ℕ) by decide)] at hs
  rcases sq_eq_one_iff.mp hs with h | h <;> norm_num [phaseBits, boolSign, h]

/-- Real equatorial phases with a common random sign are six-wise independent. -/
theorem phase_sixwise : KWiseIndependent (phaseBits (I := I)) 6 := by
  apply (kWiseIndependent_iff_character _ _).mpr
  intro S hS hne
  simpa only [character, sign_bits, ite_eq_right hne] using phase_product_mean S hS

/-- The state-weighted square of a quadratic score has exactly its uniform cube mean. -/
theorem weighted_square_mean (state score : SignCube (I → Bool) → ℝ)
    (hstate : DegreeAtMost state 2) (hscore : DegreeAtMost score 2) :
    uniformMean (fun seed => state (phaseBits seed) * score (phaseBits seed) ^ 2) =
      uniformMean (fun x => state x * score x ^ 2) :=
  phase_sixwise.uniformMean_eq (hstate.mul (hscore.pow 2))

end QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
