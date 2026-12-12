module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Terminal readout bit-flips, support orthogonality, GHZ and W scores

In [EquatStabSh25], §V Eqs. (21)–(23), adding a bit-flip error string `e` to
the terminal computational readout `p` multiplies each computational-basis
amplitude at word `z` by `(-1) ^ (e · z)`. Any observable supported on words
with even binary overlap with `e` retains its exact per-sample equatorial score.
For GHZ this yields invariance under even Hamming-weight flips (Eq. (22)); for
the W state all CZ phases cancel from the weight-1 support (Eq. (23)).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment

namespace QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The subset of wires where the bit-flip error and computational word are both one. -/
def overlap (e z : I → Bool) : Finset I := univ.filter fun i => e i && z i

/-- A terminal bit-flip pattern shifts the readout word by pointwise XOR. -/
def flipped (p e : I → Bool) : I → Bool := fun i => xor (p i) (e i)

omit [Fintype I] in
private theorem fold_flip (s : PhaseCoefficients I → Bool) (p e : I → Bool) :
    foldPhase s (flipped p e) = foldPhase (foldPhase s p) e := by
  funext a
  cases a with
  | inr => rfl
  | inl i => cases hp : p i <;> cases he : e i <;> simp [flipped, foldPhase, hp, he]

omit [LinearOrder I] in
private theorem error_character (e z : I → Bool) :
    character (univ.filter fun i => e i = true) (fun i => !(z i)) =
      (-1 : ℝ) ^ (overlap e z).card := by
  rw [← Finset.prod_const]
  simp only [character, overlap, Finset.prod_filter]
  exact Finset.prod_congr rfl fun i _ => by cases e i <;> cases z i <;> simp [boolSign]

/-- Adding a terminal bit-flip error `e` multiplies the folded complex equatorial
amplitude at word `z` by `(-1) ^ |overlap e z|`. -/
theorem flip_amplitude (s : ComplexSeed I) (p e z : I → Bool) :
    complexPhaseVector (foldComplex s (flipped p e)) z =
      ((-1 : ℂ) ^ (overlap e z).card) * complexPhaseVector (foldComplex s p) z := by
  have h : foldComplex s (flipped p e) = foldComplex (foldComplex s p) e := by
    simp only [foldComplex, fold_flip]
  rw [h, ← complex_readout_fold, complexReadoutKet, error_character]
  simp

/-- Adding a terminal bit-flip error `e` multiplies the folded real equatorial sign
at word `z` by `(-1) ^ |overlap e z|`. -/
theorem flip_real_phase (s : PhaseCoefficients I → Bool) (p e z : I → Bool) :
    phaseSign (liftPhase (foldPhase s (flipped p e)) true) z =
      (-1 : ℝ) ^ (overlap e z).card * phaseSign (liftPhase (foldPhase s p) true) z := by
  rw [fold_flip]
  have h := readout_amplitude (foldPhase s p) e z
  rw [readoutAmp, error_character] at h
  have hd : 0 < (Fintype.card (I → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hscaled := congrArg (fun r : ℝ => r * Real.sqrt (Fintype.card (I → Bool) : ℝ)) h
  have hn := (Real.sqrt_pos.mpr hd).ne'
  simpa only [div_mul_cancel₀ _ hn, eq_comm] using hscaled

/-- On a complex target supported on words orthogonal to `e` modulo two, the
equatorial inner product is unchanged by the readout flip `e`. -/
theorem support_overlap (s : ComplexSeed I) (p e : I → Bool) (v : (I → Bool) → ℂ)
    (he : ∀ z, v z ≠ 0 → Even (overlap e z).card) :
    star v ⬝ᵥ complexPhaseVector (foldComplex s (flipped p e)) =
      star v ⬝ᵥ complexPhaseVector (foldComplex s p) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : v z = 0
  · simp [hz]
  · rw [flip_amplitude, (he z hz).neg_one_pow, one_mul]

/-- The RESPOVM paired score is unchanged if every nonzero matrix entry has row and
column words orthogonal to the terminal bit-flip error `e` modulo two. -/
theorem support_real_score (s : PhaseCoefficients I → Bool) (p e q : I → Bool)
    (A : Matrix (I → Bool) (I → Bool) ℝ)
    (he : ∀ z w, A z w ≠ 0 → Even (overlap e z).card ∧ Even (overlap e w).card) :
    matrixScore A (liftPhase (foldPhase s (flipped p e)) true, q) =
      matrixScore A (liftPhase (foldPhase s p) true, q) := by
  have hquad : quad A (phaseBits (liftPhase (foldPhase s (flipped p e)) true)) =
      quad A (phaseBits (liftPhase (foldPhase s p) true)) := by
    simp only [quad_eq_dot, dotProduct, Matrix.mulVec, Finset.mul_sum, sign_bits]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases hz : A z w = 0
    · simp [hz]
    · rw [flip_real_phase s p e z, flip_real_phase s p e w,
        (he z w hz).1.neg_one_pow, (he z w hz).2.neg_one_pow, one_mul, one_mul]
  simp only [matrixScore, PairedConfidence.pairedScore, hquad]

/-- The GHZ projector `|GHZ_n⟩⟨GHZ_n|` in the computational basis for a nonempty register. -/
def ghzProjector (I : Type) [Fintype I] [LinearOrder I] :
    Matrix (I → Bool) (I → Bool) ℝ :=
  Matrix.of fun z w => if (z = (fun _ => false) ∨ z = (fun _ => true)) ∧
    (w = (fun _ => false) ∨ w = (fun _ => true)) then 1 / 2 else 0

/-- Eq. (22): any even-weight readout error preserves the GHZ fidelity estimate
when the second copy's computational outcome is fixed. -/
theorem ghz_even_score [Nonempty I] (s : PhaseCoefficients I → Bool) (p e q : I → Bool)
    (he : Even (univ.filter fun i => e i = true).card) :
    matrixScore (ghzProjector I) (liftPhase (foldPhase s (flipped p e)) true, q) =
      matrixScore (ghzProjector I) (liftPhase (foldPhase s p) true, q) := by
  apply support_real_score
  intro z w h
  have aux (v : I → Bool) (hv : v = (fun _ => false) ∨ v = (fun _ => true)) :
      Even (overlap e v).card := by
    rcases hv with rfl | rfl
    · simp [overlap]
    · simpa [overlap] using he
  simp only [ghzProjector, Matrix.of_apply] at h
  split at h
  · rename_i hs
    exact ⟨aux z hs.1, aux w hs.2⟩
  · exact False.elim (h rfl)

omit [Fintype I] [LinearOrder I] in
private theorem endpoint_ne [Nonempty I] :
    (fun _ : I => false) ≠ (fun _ => true) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  exact Bool.false_ne_true (congrFun h i)

private theorem endpoints_sum [Nonempty I] (f : (I → Bool) → ℝ) :
    (∑ z, if z = (fun _ => false) ∨ z = (fun _ => true) then f z else 0) =
      f (fun _ => false) + f (fun _ => true) := by
  let a := fun _ : I => false
  let b := fun _ : I => true
  have h (z : I → Bool) : (if z = a ∨ z = b then f z else 0) =
      (if z = a then f z else 0) + if z = b then f z else 0 := by
    by_cases ha : z = a
    · subst z
      simp [show a ≠ b from endpoint_ne]
    · simp [ha]
  change (∑ z, if z = a ∨ z = b then f z else 0) = f a + f b
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]

/-- The two constant words carry total probability one in the GHZ target projector. -/
theorem ghz_trace [Nonempty I] : (ghzProjector I).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, ghzProjector, Matrix.of_apply, and_self]
  rw [endpoints_sum (fun _ => 1 / 2)]
  norm_num

private theorem ghz_quad [Nonempty I] (x : (I → Bool) → Bool) :
    quad (ghzProjector I) x =
      (boolSign (x (fun _ => false)) + boolSign (x (fun _ => true))) ^ 2 / 2 := by
  let u := fun z => boolSign (x z)
  let inSupport (z : I → Bool) := z = (fun _ => false) ∨ z = (fun _ => true)
  have inner (z : I → Bool) : (ghzProjector I *ᵥ u) z =
      if inSupport z then (u (fun _ => false) + u (fun _ => true)) / 2 else 0 := by
    by_cases hz : inSupport z
    · simp only [Matrix.mulVec, dotProduct, ghzProjector, Matrix.of_apply, inSupport] at *
      simp only [hz, true_and, ite_true, ite_mul, zero_mul]
      rw [endpoints_sum (fun w => 1 / 2 * u w)]
      ring
    · simp only [Matrix.mulVec, dotProduct, ghzProjector, Matrix.of_apply, inSupport] at *
      simp [hz]
  rw [quad_eq_dot]
  change u ⬝ᵥ (ghzProjector I *ᵥ u) = _
  simp only [dotProduct, inner, inSupport, mul_ite, mul_zero]
  rw [endpoints_sum]
  unfold u
  ring

/-- The all-ones real phase factors explicitly into the folded linear signs and the
upper-triangular pair signs appearing in the exponent of Eq. (22). -/
theorem ghz_all_ones_phase (s : PhaseCoefficients I → Bool) (p : I → Bool) :
    phaseSign (liftPhase (foldPhase s p) true) (fun _ => true) =
      (∏ i : I, boolSign (foldPhase s p (.inl i))) *
        ∏ q : {q : I × I // q.1 < q.2}, boolSign (s (.inr q)) := by
  simp only [phaseSign, character, Finset.prod_filter, Fintype.prod_sum_type, liftPhase,
    Sum.elim_inl, Sum.elim_inr, enabled, Bool.and_self, ite_true, Finset.prod_const,
    Finset.card_univ, Fintype.card_unique, one_pow, one_mul, boolSign, foldPhase]
  congr 1

/-- Eq. (22) expressed using the folded phase at the all-ones word. -/
theorem ghz_score [Nonempty I] (s : PhaseCoefficients I → Bool) (p q : I → Bool) :
    matrixScore (ghzProjector I) (liftPhase (foldPhase s p) true, q) =
      (1 + phaseSign (liftPhase (foldPhase s p) true) (fun _ => true)) ^ 2 / 4 +
        ghzProjector I q q - 1 / 2 := by
  have hz : phaseSign (liftPhase (foldPhase s p) true) (fun _ => false) = 1 := by
    simp [phaseSign, liftPhase, character, Finset.prod_filter, Fintype.prod_sum_type, enabled, boolSign]
  simp only [matrixScore, PairedConfidence.pairedScore, ghz_quad, sign_bits, hz, ghz_trace]
  ring

/-- The weight-one basis word with a single one at wire `i`. -/
def oneHotWord [DecidableEq I] (i : I) : I → Bool := fun j => decide (j = i)

/-- The W-state projector `|W_n⟩⟨W_n|` in the computational basis for a nonempty register. -/
def wProjector (I : Type) [Fintype I] [DecidableEq I] :
    Matrix (I → Bool) (I → Bool) ℝ :=
  Matrix.of fun z w =>
    if (univ.filter fun i => z i = true).card = 1 ∧ (univ.filter fun i => w i = true).card = 1
    then 1 / (Fintype.card I : ℝ) else 0

private theorem oneHot_filter (i : I) :
    (univ.filter fun j : I => oneHotWord i j = true) = {i} := by
  ext j
  simp [oneHotWord]

omit [Fintype I] in
private theorem oneHot_injective : Function.Injective (oneHotWord (I := I)) := by
  intro i j h
  have := congrFun h i
  simpa [oneHotWord] using this

private theorem weight_one_sum (f : (I → Bool) → ℝ) :
    (∑ z : I → Bool, if (univ.filter fun i => z i = true).card = 1 then f z else 0) =
      ∑ i : I, f (oneHotWord i) := by
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => oneHotWord i)
    (fun i _ => Finset.mem_filter.mpr ⟨mem_univ _, by rw [oneHot_filter]; simp⟩)
    (fun _ _ _ _ h => oneHot_injective h) ?_ (fun _ _ => rfl)
  intro z hz
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hz).2
  refine ⟨i, mem_univ _, funext fun j => ?_⟩
  have hj : z j = true ↔ j = i := by
    simpa using Finset.ext_iff.mp hi j
  by_cases hji : j = i
  · rw [oneHotWord, decide_eq_true hji, hj.mpr hji]
  · rw [oneHotWord, decide_eq_false hji]
    exact (Bool.eq_false_iff.mpr fun h => hji (hj.mp h)).symm

/-- The W-state projector has trace one on any nonempty register. -/
theorem w_trace [Nonempty I] : (wProjector I).trace = 1 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply, wProjector, Matrix.of_apply, and_self]
  rw [weight_one_sum (fun _ => 1 / (Fintype.card I : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ hcard

/-- On any weight-one word, all CZ pair terms vanish and only the wire's folded linear sign remains. -/
theorem phase_oneHot (s : PhaseCoefficients I → Bool) (p : I → Bool) (i : I) :
    phaseSign (liftPhase (foldPhase s p) true) (oneHotWord i) =
      boolSign (foldPhase s p (.inl i)) := by
  simp only [phaseSign, character, Finset.prod_filter, Fintype.prod_sum_type]
  simp only [liftPhase, Sum.elim_inl, Sum.elim_inr, enabled, oneHotWord, Bool.and_eq_true,
    decide_eq_true_eq, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_unique,
    pow_one]
  have hpair :
      (∏ q : {q : I × I // q.1 < q.2},
        if q.val.1 = i ∧ q.val.2 = i then boolSign (foldPhase s p (.inr q)) else 1) = 1 := by
    refine Finset.prod_eq_one fun q _ => ?_
    have hn : ¬ (q.val.1 = i ∧ q.val.2 = i) := fun h => q.property.ne (h.1.trans h.2.symm)
    simp [hn]
  rw [hpair, mul_one, Finset.prod_eq_single i]
  · simp [boolSign]
  · intro j _ hj
    simp [hj]
  · simp

private theorem w_quad (x : (I → Bool) → Bool) :
    quad (wProjector I) x =
      (∑ i : I, boolSign (x (oneHotWord i))) ^ 2 / (Fintype.card I : ℝ) := by
  let u := fun z => boolSign (x z)
  let wt1 (z : I → Bool) := (univ.filter fun i => z i = true).card = 1
  have inner (z : I → Bool) : (wProjector I *ᵥ u) z =
      if wt1 z then (∑ i : I, u (oneHotWord i)) / (Fintype.card I : ℝ) else 0 := by
    by_cases hz : wt1 z
    · simp only [Matrix.mulVec, dotProduct, wProjector, Matrix.of_apply, wt1] at *
      simp only [hz, true_and, ite_true, ite_mul, zero_mul]
      rw [weight_one_sum (fun w => 1 / (Fintype.card I : ℝ) * u w), ← Finset.mul_sum]
      ring
    · simp only [Matrix.mulVec, dotProduct, wProjector, Matrix.of_apply, wt1] at *
      simp [hz]
  rw [quad_eq_dot]
  change u ⬝ᵥ (wProjector I *ᵥ u) = _
  simp only [dotProduct, inner, wt1, mul_ite, mul_zero]
  rw [weight_one_sum, ← Finset.sum_mul]
  unfold u
  ring

/-- Eq. (23): the RESPOVM W-state fidelity estimator depends only on the folded
linear signs `a_i ⊕ p_i` and the computational readout `q`, with all CZ signs absent. -/
theorem w_score [Nonempty I] (s : PhaseCoefficients I → Bool) (p q : I → Bool) :
    matrixScore (wProjector I) (liftPhase (foldPhase s p) true, q) =
      (∑ i : I, boolSign (foldPhase s p (.inl i))) ^ 2 / (2 * (Fintype.card I : ℝ)) +
        wProjector I q q - 1 / 2 := by
  simp only [matrixScore, PairedConfidence.pairedScore, w_quad, sign_bits, phase_oneHot, w_trace]
  ring

/-- A terminal bit-flip error `e` multiplies each wire's linear sign in Eq. (23) by
`(-1) ^ (e i)` while leaving the fixed second-copy readout unchanged. -/
theorem w_flip_score [Nonempty I] (s : PhaseCoefficients I → Bool) (p e q : I → Bool) :
    matrixScore (wProjector I) (liftPhase (foldPhase s (flipped p e)) true, q) =
      (∑ i : I, (if e i then (-1 : ℝ) else 1) * boolSign (foldPhase s p (.inl i))) ^ 2 /
        (2 * (Fintype.card I : ℝ)) + wProjector I q q - 1 / 2 := by
  have hsum :
      (∑ i : I, boolSign (foldPhase s (flipped p e) (.inl i))) =
        ∑ i : I, (if e i then (-1 : ℝ) else 1) * boolSign (foldPhase s p (.inl i)) :=
    Finset.sum_congr rfl fun i _ => by
      cases hpi : p i <;> cases hei : e i <;> cases hsi : s (.inl i) <;>
        simp [flipped, foldPhase, boolSign, hpi, hei, hsi]
  rw [w_score, hsum]

end QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
