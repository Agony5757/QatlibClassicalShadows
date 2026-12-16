module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments
public import QatlibClassicalShadows.Papers.MUBShadowWC23.CompleteSpan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Born-law moments of a complete MUB measurement

The trace pairing with the complete MUB reconstruction map supplies the quadratic
identity in Theorem 1 of [MinCliffMUB24]. A finite setting-outcome law supplies
the exact first and second moments used in Eq. (C7).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MUBShadowWC23.UniformChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments

/-- A uniformly selected setting and its recorded projective outcome. -/
abbrev Outcome (d : ℕ) := Fin (d + 1) × Fin d

/-- The real trace overlap of an input with one of the measured effects. -/
def overlap {d : ℕ} (frame : MubProjectors d) (input : Operator d) (x : Outcome d) : ℝ :=
  (input * frame.atom x.1 x.2).trace.re

private theorem pairing_real {d : ℕ} (A B : Operator d)
    (hA : Aᴴ = A) (hB : Bᴴ = B) : ((A * B).trace.re : ℂ) = (A * B).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    hA, hB, Matrix.trace_mul_comm]

private theorem sum_overlap {d : ℕ} (frame : MubProjectors d) (input : Operator d)
    (j : Fin (d + 1)) : (∑ k : Fin d, overlap frame input (j, k)) = input.trace.re := by
  have hs : (∑ k : Fin d, (input * frame.atom j k).trace) = input.trace := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, frame.complete, mul_one]
  have hr := congrArg Complex.reAddGroupHom hs
  rw [map_sum] at hr
  exact hr

/-- Born weights of a trace-one input give a normalized uniform setting-outcome law. -/
def bornLaw {d : ℕ} (frame : MubProjectors d) (state : Operator d)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) : FinDist (Outcome d) where
  prob x := overlap frame state x / ((d : ℝ) + 1)
  nonneg x := div_nonneg (hborn x) (by positivity)
  sum_one := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [sum_overlap, htrace, Complex.one_re]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)

private theorem born_le_one {d : ℕ} (frame : MubProjectors d) (state : Operator d)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) (x : Outcome d) :
    overlap frame state x ≤ 1 := by
  calc
    _ ≤ ∑ k : Fin d, overlap frame state (x.1, k) :=
      Finset.single_le_sum (fun k _ => hborn (x.1, k)) (Finset.mem_univ x.2)
    _ = 1 := by rw [sum_overlap, htrace, Complex.one_re]

private theorem sum_pairings {d : ℕ} (frame : MubProjectors d) (A B : Operator d)
    (hA : Aᴴ = A) (hB : Bᴴ = B) (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k) :
    (∑ x : Outcome d, overlap frame B x * overlap frame A x) =
      (A * numerator frame B).trace.re := by
  have hs : (A * numerator frame B).trace =
      ∑ j, ∑ k, (B * frame.atom j k).trace * (A * frame.atom j k).trace := by
    simp only [numerator, LinearMap.sum_apply, basis_map_apply, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hr := congrArg Complex.reAddGroupHom hs
  rw [Fintype.sum_prod_type]
  simp only [map_sum, Complex.coe_reAddGroupHom] at hr
  rw [hr]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h := congrArg₂ (fun b a : ℂ => (b * a).re)
    (pairing_real B _ hB (effects j k)) (pairing_real A _ hA (effects j k))
  simpa only [overlap, Complex.re_ofReal_mul, Complex.ofReal_re] using h

private theorem numerator_eq {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (input : Operator d) : numerator frame input = input + input.trace • 1 := by
  cases d with
  | zero => exact (Nat.not_lt_zero 0 hd).elim
  | succ n =>
      rw [numerator_all]
      rfl

/-- Contracting the uniform reconstruction identity gives the MUB square-overlap sum. -/
theorem square_overlap {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (A : Operator d) (hA : Aᴴ = A) (traceless : A.trace = 0) :
    (∑ x : Outcome d, (overlap frame A x) ^ 2) = (A * A).trace.re := by
  simp only [pow_two]
  rw [sum_pairings frame A A hA hA effects, numerator_eq frame hd A,
    traceless, zero_smul, add_zero]

/-- The centered-observable inverse-channel score is unbiased for the actual trace pairing. -/
theorem born_score_mean {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (A state : Operator d) (hA : Aᴴ = A) (hstate : stateᴴ = state) (traceless : A.trace = 0)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) :
    (bornLaw frame state htrace hborn).expect (fun x => ((d : ℝ) + 1) * overlap frame A x) =
      (A * state).trace.re := by
  have hcount : (d : ℝ) + 1 ≠ 0 := by positivity
  change (∑ x, (overlap frame state x / ((d : ℝ) + 1)) *
    (((d : ℝ) + 1) * overlap frame A x)) = _
  calc
    _ = ∑ x, overlap frame state x * overlap frame A x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp
    _ = _ := by
      rw [sum_pairings frame A state hA hstate effects, numerator_eq frame hd state, htrace,
        one_smul, mul_add, mul_one, Matrix.trace_add, traceless, add_zero]

/-- Subtracting the squared mean from Eq. (C7) gives the uniform MUB centered variance. -/
theorem born_score_variance {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (A state : Operator d) (hA : Aᴴ = A) (hstate : stateᴴ = state) (traceless : A.trace = 0)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) :
    (bornLaw frame state htrace hborn).variance (fun x => ((d : ℝ) + 1) * overlap frame A x) =
      ((d : ℝ) + 1) * ∑ x, (overlap frame A x) ^ 2 * overlap frame state x -
        ((A * state).trace.re) ^ 2 := by
  rw [FinDist.variance_eq_expect_sq_sub, born_score_mean frame hd effects A state hA hstate
    traceless htrace hborn, uniform_second_moment _ (overlap frame state) (overlap frame A)
      (by exact_mod_cast hd) (fun _ => rfl)]

/-- Theorem 1's uniform bound holds for the exact Born-law second moment of each state. -/
theorem born_second_le {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (A state : Operator d) (hA : Aᴴ = A) (traceless : A.trace = 0)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) :
    (bornLaw frame state htrace hborn).expect (fun x => (((d : ℝ) + 1) * overlap frame A x) ^ 2) ≤
      ((d : ℝ) + 1) * (A * A).trace.re := by
  rw [uniform_second_moment _ (overlap frame state) (overlap frame A)
    (by exact_mod_cast hd) (fun _ => rfl), ← square_overlap frame hd effects A hA traceless]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun x _ =>
    mul_le_of_le_one_right (sq_nonneg _) (born_le_one frame state htrace hborn x)

/-- The trace-one scalar identity on the measured register. -/
def mixedState (d : ℕ) : Operator d := (1 / (d : ℂ)) • (1 : Operator d)

/-- The scalar identity has trace one in positive dimension. -/
theorem mixed_trace {d : ℕ} (hd : 0 < d) : (mixedState d).trace = 1 := by
  have hcount : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [mixedState, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  change (1 / (d : ℂ)) * (d : ℂ) = 1
  field_simp

/-- Every rank-one outcome of each MUB has Born weight `1 / d` in the mixed state. -/
theorem mixed_overlap {d : ℕ} (frame : MubProjectors d) (x : Outcome d) :
    overlap frame (mixedState d) x = 1 / (d : ℝ) := by
  rw [overlap, mixedState, smul_mul_assoc, one_mul, Matrix.trace_smul, frame.atomTrace]
  change ((1 / (d : ℂ)) * 1).re = _
  rw [mul_one]
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using
    Complex.ofReal_re (1 / (d : ℝ))

/-- Theorem 1's locally scrambled moment is the exact moment of the maximally mixed input. -/
theorem mixed_second {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (A : Operator d) (hA : Aᴴ = A) (traceless : A.trace = 0) :
    (bornLaw frame (mixedState d) (mixed_trace hd)
      (fun x => by rw [mixed_overlap]; positivity)).expect
        (fun x => (((d : ℝ) + 1) * overlap frame A x) ^ 2) =
      ((d : ℝ) + 1) / (d : ℝ) * (A * A).trace.re := by
  have hprob (x : Outcome d) :
      (bornLaw frame (mixedState d) (mixed_trace hd)
        (fun y => by rw [mixed_overlap]; positivity)).prob x =
        (1 / (d : ℝ)) / ((d : ℝ) + 1) := by
    change overlap frame (mixedState d) x / ((d : ℝ) + 1) = _
    rw [mixed_overlap]
  rw [uniform_second_moment _ (fun _ => 1 / (d : ℝ)) (overlap frame A)
    (by exact_mod_cast hd) hprob, ← Finset.sum_mul, square_overlap frame hd effects A hA
    traceless]
  ring

/-- Traceless fidelity observable obtained from a measured projector. -/
def centeredAtom {d : ℕ} (frame : MubProjectors d) (target : Outcome d) : Operator d :=
  frame.atom target.1 target.2 - mixedState d

private theorem atom_overlap {d : ℕ} (frame : MubProjectors d) (target x : Outcome d) :
    overlap frame (frame.atom target.1 target.2) x =
      if x.1 = target.1 then (if x.2 = target.2 then 1 else 0) else 1 / (d : ℝ) := by
  rw [overlap, frame.gram]
  by_cases hsetting : x.1 = target.1
  · by_cases houtcome : x.2 = target.2 <;> simp [hsetting, houtcome]
  · simp only [ite_eq_right hsetting]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using
      Complex.ofReal_re (1 / (d : ℝ))

/-- The Born law when the prepared state is one of the measured outcomes. -/
def atomLaw {d : ℕ} (frame : MubProjectors d) (target : Outcome d) : FinDist (Outcome d) :=
  bornLaw frame (frame.atom target.1 target.2) (frame.atomTrace target.1 target.2) fun x => by
    rw [atom_overlap]
    split
    · split <;> positivity
    · positivity

private theorem centered_atom_overlap {d : ℕ} (frame : MubProjectors d) (target x : Outcome d) :
    overlap frame (centeredAtom frame target) x =
      overlap frame (frame.atom target.1 target.2) x - 1 / (d : ℝ) := by
  have hm := mixed_overlap frame x
  unfold overlap at hm ⊢
  rw [centeredAtom, sub_mul, Matrix.trace_sub, Complex.sub_re, hm]

private theorem atom_moment_sum {d : ℕ} (frame : MubProjectors d) (target : Outcome d)
    (n : ℕ) (hn : 0 < n) :
    (∑ x, (overlap frame (centeredAtom frame target) x) ^ n *
      overlap frame (frame.atom target.1 target.2) x) = (1 - 1 / (d : ℝ)) ^ n := by
  have contribution (x : Outcome d) :
      (overlap frame (centeredAtom frame target) x) ^ n *
        overlap frame (frame.atom target.1 target.2) x =
      if x = target then (1 - 1 / (d : ℝ)) ^ n else 0 := by
    by_cases hx : x = target
    · subst x
      simp [centered_atom_overlap, atom_overlap]
    · by_cases hs : x.1 = target.1
      · have ho : x.2 ≠ target.2 := fun h => hx (Prod.ext hs h)
        simp [centered_atom_overlap, atom_overlap, hx, hs, ho]
      · simp [centered_atom_overlap, atom_overlap, hx, hs, hn.ne']
  simp_rw [contribution]
  simp

/-- The aligned fidelity experiment in Observation 1 has exact variance
`d * (1 − 1/d)^2`, giving a witness of linear growth in the dimension. -/
theorem aligned_fidelity_variance {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (target : Outcome d) :
    (atomLaw frame target).variance
      (fun x => ((d : ℝ) + 1) * overlap frame (centeredAtom frame target) x) =
        (d : ℝ) * (1 - 1 / (d : ℝ)) ^ 2 := by
  let born := overlap frame (frame.atom target.1 target.2)
  let observe := overlap frame (centeredAtom frame target)
  let law := atomLaw frame target
  have hprob (x : Outcome d) : law.prob x = born x / ((d : ℝ) + 1) := rfl
  have hcount : (d : ℝ) + 1 ≠ 0 := by positivity
  have hmean : law.expect (fun x => ((d : ℝ) + 1) * observe x) = 1 - 1 / (d : ℝ) := by
    unfold FinDist.expect
    simp only [hprob]
    have each (x : Outcome d) : born x / ((d : ℝ) + 1) * (((d : ℝ) + 1) * observe x) =
        observe x * born x := by field_simp
    simp_rw [each]
    simpa only [pow_one] using atom_moment_sum frame target 1 (by decide)
  change law.variance (fun x => ((d : ℝ) + 1) * observe x) = _
  rw [FinDist.variance_eq_expect_sq_sub, hmean,
    uniform_second_moment law born observe (by exact_mod_cast hd) hprob]
  change ((d : ℝ) + 1) * (∑ x, (overlap frame (centeredAtom frame target) x) ^ 2 *
    overlap frame (frame.atom target.1 target.2) x) - (1 - 1 / (d : ℝ)) ^ 2 = _
  rw [atom_moment_sum frame target 2 (by decide)]
  ring

end QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
