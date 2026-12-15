module

public import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
public import QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
public import Qatlib.Foundations.Math.Boolean.BooleanFourier.Hypercontract.FourthMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moment of a real equatorial score

The phase-law identity transfers the Born-weighted squared score in Eq. (17) to
the uniform sign cube. For quadratic forms, Cauchy–Schwarz and the degree-two
fourth-moment bound give a dimension-independent estimate from their square
energies. The score is halved, as in the real scheme in Eq. (12).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open Qatlib.Foundations.BooleanFourier.Hypercontract
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence

namespace QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance

variable {I : Type} [Fintype I] [LinearOrder I]

/-- A nonnegative trace-normalized quadratic weight defines the real equatorial Born law. -/
def bornLaw (state : SignCube (I → Bool) → ℝ) (hdeg : DegreeAtMost state 2)
    (hpos : ∀ x, 0 ≤ state x) (htrace : uniformMean state = 1) :
    FinDist (SignCube (PhaseTerm I)) where
  prob seed := state (phaseBits seed) / (Fintype.card (SignCube (PhaseTerm I)) : ℝ)
  nonneg seed := div_nonneg (hpos _) (by positivity)
  sum_one := by
    rw [← Finset.sum_div]
    exact (phase_sixwise.uniformMean_eq (fun s hs => hdeg s (by omega))).trans htrace

/-- Born reweighting and the real score factor give one quarter of the cube mixed moment. -/
theorem born_second_moment (state score : SignCube (I → Bool) → ℝ)
    (hdeg : DegreeAtMost state 2) (hscore : DegreeAtMost score 2)
    (hpos : ∀ x, 0 ≤ state x) (htrace : uniformMean state = 1) :
    (bornLaw state hdeg hpos htrace).expect (fun seed => (score (phaseBits seed) / 2) ^ 2) =
      (1 / 4 : ℝ) * uniformMean (fun x => state x * score x ^ 2) := by
  rw [← weighted_square_mean state score hdeg hscore, uniformMean, ← mul_div_assoc,
    Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro seed _
  change _ / _ * (_ / 2) ^ 2 = (1 / 4 : ℝ) * (_ * _ ^ 2) / _
  ring

private theorem mean_nonnegative {X : Type} [Fintype X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ uniformMean f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

private theorem mean_cs {X : Type} [Fintype X] (f g : X → ℝ) :
    uniformMean (fun x => f x * g x) ^ 2 ≤
      uniformMean (fun x => (f x) ^ 2) * uniformMean (fun x => (g x) ^ 2) := by
  simp only [uniformMean, div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)

/-- Cauchy–Schwarz and the degree-two fourth-moment inequality control a
state-weighted score on an arbitrary finite sign cube. -/
theorem weighted_cube_bound {J : Type} [Fintype J] [DecidableEq J]
    (state score : SignCube J → ℝ) (hscore : DegreeAtMost score 2)
    (hpos : ∀ x, 0 ≤ state x) (energy : ℝ)
    (hstateSq : uniformMean (fun x => (state x) ^ 2) ≤ 3)
    (hscoreSq : uniformMean (fun x => (score x) ^ 2) ≤ 2 * energy) :
    uniformMean (fun x => state x * score x ^ 2) ≤ 36 * energy := by
  have hscoreNN := mean_nonnegative (fun x => (score x) ^ 2) (fun _ => sq_nonneg _)
  have henergy : 0 ≤ energy := by linarith only [hscoreNN, hscoreSq]
  have hfourth := fourthMoment_le score hscore
  norm_num at hfourth
  have hfourthLe : uniformMean (fun x => (score x) ^ 4) ≤ 81 * (2 * energy) ^ 2 :=
    hfourth.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hscoreNN hscoreSq 2) (by norm_num))
  have hfourthNN := mean_nonnegative (fun x => (score x) ^ 4) (fun _ => by positivity)
  have hcs := mean_cs state (fun x => (score x) ^ 2)
  simp only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] at hcs
  apply (sq_le_sq₀ (mean_nonnegative _ (fun x => mul_nonneg (hpos x) (sq_nonneg _)))
    (by positivity)).mp
  calc
    _ ≤ 3 * (81 * (2 * energy) ^ 2) :=
      hcs.trans (mul_le_mul hstateSq hfourthLe hfourthNN (by norm_num))
    _ ≤ (36 * energy) ^ 2 := by nlinarith only [sq_nonneg energy]

/-- The real equatorial contribution has variance at most nine times the energy
when the state and centered score have the indicated uniform square energies. -/
theorem born_variance_le (state score : SignCube (I → Bool) → ℝ)
    (hdeg : DegreeAtMost state 2) (hscore : DegreeAtMost score 2)
    (hpos : ∀ x, 0 ≤ state x) (htrace : uniformMean state = 1)
    (energy : ℝ) (hstateSq : uniformMean (fun x => (state x) ^ 2) ≤ 3)
    (hscoreSq : uniformMean (fun x => (score x) ^ 2) ≤ 2 * energy) :
    (bornLaw state hdeg hpos htrace).variance (fun seed => score (phaseBits seed) / 2) ≤
      9 * energy := by
  have hmoment := weighted_cube_bound state score hscore hpos energy hstateSq hscoreSq
  rw [FinDist.variance_eq_expect_sq_sub, born_second_moment state score hdeg hscore hpos htrace]
  have hscaled := mul_le_mul_of_nonneg_left hmoment (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  linarith only [hscaled, sq_nonneg ((bornLaw state hdeg hpos htrace).expect
    (fun seed => score (phaseBits seed) / 2))]

/-- Independent computational readout adds at most one shared energy unit to the
real equatorial variance bound. -/
theorem paired_variance_le {B : Type} [Fintype B] [DecidableEq B]
    (state score : SignCube (I → Bool) → ℝ)
    (hdeg : DegreeAtMost state 2) (hscore : DegreeAtMost score 2)
    (hpos : ∀ x, 0 ≤ state x) (htrace : uniformMean state = 1)
    (comp : FinDist B) (diagonal : B → ℝ) (correction energy : ℝ)
    (hstateSq : uniformMean (fun x => (state x) ^ 2) ≤ 3)
    (hscoreSq : uniformMean (fun x => (score x) ^ 2) ≤ 2 * energy)
    (hdiagSq : (∑ b, (diagonal b) ^ 2) ≤ energy) :
    ((bornLaw state hdeg hpos htrace).independentPair comp).variance
        (pairedScore (fun seed => score (phaseBits seed) / 2) diagonal correction) ≤
      10 * energy := by
  rw [paired_score_variance]
  have heq := born_variance_le state score hdeg hscore hpos htrace energy hstateSq hscoreSq
  have hcomp := (diagonal_variance_le comp diagonal).trans hdiagSq
  linarith only [heq, hcomp]

end QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance
