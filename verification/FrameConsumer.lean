module

import QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer
import QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance
import QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
import Mathlib.Tactic.NormNum

open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer

example (k : ℕ) : 0 < (transfer ^ (k + 1)).trace / (300 : ℝ) ^ (k + 1) := by
  rw [factor_from_transfer]
  exact (periodic_inverse_bounds k).1

open Qatlib.Papers.MUBShadowWC23.UniformChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments

example (frame : MubProjectors 2) (x : Outcome 2) :
    (atomLaw frame x).variance (fun y => 3 * overlap frame (centeredAtom frame x) y) = 1 / 2 := by
  have result := aligned_fidelity_variance frame (by decide) x
  norm_num at result ⊢
  exact result

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance

example {I : Type} [Fintype I] [LinearOrder I]
    (state score : SignCube (I → Bool) → ℝ)
    (hs : DegreeAtMost state 2) (hg : DegreeAtMost score 2)
    (hp : ∀ x, 0 ≤ state x) (ht : uniformMean state = 1)
    (law : FinDist Bool) (diag : Bool → ℝ) (offset : ℝ)
    (s2 : uniformMean (fun x => state x ^ 2) ≤ 3)
    (g2 : uniformMean (fun x => score x ^ 2) ≤ 2)
    (d2 : (∑ b, diag b ^ 2) ≤ 1) :
    ((QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance.bornLaw state hs hp ht).independentPair law).variance
      (pairedScore (fun seed => score (phaseBits seed) / 2) diag offset) ≤ 10 := by
  simpa only [mul_one] using paired_variance_le state score hs hg hp ht law diag offset 1
    s2 (by simpa only [mul_one] using g2) d2
