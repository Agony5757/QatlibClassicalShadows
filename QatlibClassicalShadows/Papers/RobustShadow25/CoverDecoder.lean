/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.CryptoDisting99.Equivalence.Proposition1.HelstromAchievability
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Finite-net decoding from simultaneous Helstrom estimates

[RobustShadow25], Lemma 2.7 and Theorem 7.2, Eqs. (26) and (28)–(34).
The finite decoder minimizes a maximum residual using the outcome-zero
probabilities of pairwise Helstrom measurements. The state net and the
simultaneous estimates are inputs. Net cardinality and sample guarantees
are separate obligations.

The same binary total variation identity checks the direct Pauli readout
constant in the proof of Theorem 5.6.
-/

@[expose] public section

namespace Qatlib.Papers.RobustShadow25.CoverDecoder

open scoped BigOperators
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.CryptoDisting99.Equivalence

variable {D : ℕ} {I : Type}

/-- On two outcomes, total variation is the absolute difference at outcome zero. -/
lemma two_outcome_tv (p q : FinDist (Fin 2)) : tv p q = |p.prob 0 - q.prob 0| := by
  have hp := p.sum_one
  have hq := q.sum_one
  rw [Fin.sum_univ_two] at hp hq
  have h : p.prob 1 - q.prob 1 = -(p.prob 0 - q.prob 0) := by linarith
  unfold tv
  rw [Fin.sum_univ_two, h, abs_neg]
  ring

/-- The binary readout law with prescribed probability at outcome zero. -/
noncomputable def binaryReadout (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : FinDist (Fin 2) where
  prob := fun i => if i = 0 then p else 1 - p
  nonneg := by
    intro i
    split
    · exact hp
    · exact sub_nonneg.mpr hp'
  sum_one := by
    rw [Fin.sum_univ_two]
    simp

/-- The equal-index Bernoulli laws printed in Theorem 5.6's proof give total variation
`3ε/2`. The biased probability lies in the unit interval for `0 ≤ ε ≤ 1/3`. -/
theorem matched_readout_tv (ε : ℝ) (hε : 0 ≤ ε) (hmax : ε ≤ 1 / 3) :
    tv (binaryReadout ((1 + 3 * ε) / 2) (by linarith) (by linarith))
      (binaryReadout (1 / 2) (by linarith) (by linarith)) = 3 * ε / 2 := by
  rw [two_outcome_tv]
  change |(1 + 3 * ε) / 2 - 1 / 2| = _
  have hnon : 0 ≤ (1 + 3 * ε) / 2 - (1 / 2 : ℝ) := by linarith
  rw [abs_of_nonneg hnon]
  ring

/-- At `ε = 1/6` the matched Pauli readout has distance one quarter and
does not have the printed distance one half. -/
theorem matched_readout_counterexample :
    tv (binaryReadout (3 / 4) (by linarith) (by linarith))
        (binaryReadout (1 / 2) (by linarith) (by linarith)) = 1 / 4 ∧
      tv (binaryReadout (3 / 4) (by linarith) (by linarith))
        (binaryReadout (1 / 2) (by linarith) (by linarith)) ≠ 1 / 2 := by
  have h : tv (binaryReadout (3 / 4) (by linarith) (by linarith))
      (binaryReadout (1 / 2) (by linarith) (by linarith)) = 1 / 4 := by
    rw [two_outcome_tv]
    change |(3 / 4 : ℝ) - 1 / 2| = _
    have hnon : 0 ≤ (3 / 4 : ℝ) - 1 / 2 := by linarith
    rw [abs_of_nonneg hnon]
    ring
  exact ⟨h, fun he => by linarith⟩

/-- The outcome-zero probability for a two-outcome measurement. -/
noncomputable def accepted (E : FinitePOVM (Fin 2) D) (ρ : Operator D)
    (hρ : IsDensityOperator ρ) : ℝ :=
  (povmRecordLaw E ρ hρ).prob 0

/-- A binary acceptance probability is 1-Lipschitz in trace distance. -/
lemma accepted_sub_le (E : FinitePOVM (Fin 2) D) (ρ σ : Operator D)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    |accepted E ρ hρ - accepted E σ hσ| ≤ traceDistance ρ σ := by
  have h := FinitePOVMTraceDistance.measured_tv_le E ρ σ hρ hσ
  rw [two_outcome_tv] at h
  exact h

/-- Chooses a separating binary POVM for each ordered pair in the finite net. -/
noncomputable def separatingPOVM (net : I → Operator D)
    (hnet : ∀ i, IsDensityOperator (net i)) (i j : I) : FinitePOVM (Fin 2) D :=
  Classical.choose (helstrom_recordLaw_tv (net i) (net j) (hnet i) (hnet j))

/-- Each pairwise acceptance gap equals the trace distance of the two candidate states. -/
lemma separatingPOVM_gap (net : I → Operator D) (hnet : ∀ i, IsDensityOperator (net i))
    (i j : I) :
    |accepted (separatingPOVM net hnet i j) (net i) (hnet i) -
      accepted (separatingPOVM net hnet i j) (net j) (hnet j)| =
      traceDistance (net i) (net j) := by
  have h := Classical.choose_spec (helstrom_recordLaw_tv (net i) (net j) (hnet i) (hnet j))
  unfold classicalKolmogorov at h
  rw [two_outcome_tv] at h
  exact h

variable [Fintype I] [Nonempty I]

/-- The maximum residual for one candidate, using the second index as in Eq. (28). -/
noncomputable def coverScore (net : I → Operator D) (hnet : ∀ i, IsDensityOperator (net i))
    (estimate : I → I → ℝ) (j : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => |accepted (separatingPOVM net hnet i j) (net j) (hnet j) - estimate i j|)

/-- Every minimizer of the finite residual has trace error at most three times the covering
radius plus twice the simultaneous acceptance error. -/
theorem cover_decoder_bound (net : I → Operator D) (hnet : ∀ i, IsDensityOperator (net i))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (estimate : I → I → ℝ)
    (k l : I) (radius accuracy : ℝ)
    (hcover : traceDistance ρ (net k) ≤ radius)
    (haccuracy : ∀ i j,
      |accepted (separatingPOVM net hnet i j) ρ hρ - estimate i j| ≤ accuracy)
    (hmin : ∀ j, coverScore net hnet estimate l ≤ coverScore net hnet estimate j) :
    traceDistance ρ (net l) ≤ 3 * radius + 2 * accuracy := by
  have near (i j : I) :
      |accepted (separatingPOVM net hnet i j) (net k) (hnet k) - estimate i j| ≤
        radius + accuracy := by
    have hlip := accepted_sub_le (separatingPOVM net hnet i j) ρ (net k) hρ (hnet k)
    have hr := haccuracy i j
    calc
      _ ≤ |accepted (separatingPOVM net hnet i j) (net k) (hnet k) -
            accepted (separatingPOVM net hnet i j) ρ hρ| +
          |accepted (separatingPOVM net hnet i j) ρ hρ - estimate i j| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [abs_sub_comm (accepted (separatingPOVM net hnet i j) (net k) (hnet k))]
        linarith
  have hnear : coverScore net hnet estimate k ≤ radius + accuracy := by
    unfold coverScore
    exact Finset.sup'_le _ _ (fun i _ => near i k)
  have hres :
      |accepted (separatingPOVM net hnet k l) (net l) (hnet l) - estimate k l| ≤
        coverScore net hnet estimate l := by
    unfold coverScore
    exact Finset.le_sup'
      (fun i => |accepted (separatingPOVM net hnet i l) (net l) (hnet l) - estimate i l|)
      (Finset.mem_univ k)
  have hpair : traceDistance (net k) (net l) ≤ 2 * (radius + accuracy) := by
    rw [← separatingPOVM_gap net hnet k l]
    have hc := near k l
    have hm := (hmin k).trans hnear
    have ht := abs_sub_le
      (accepted (separatingPOVM net hnet k l) (net k) (hnet k)) (estimate k l)
      (accepted (separatingPOVM net hnet k l) (net l) (hnet l))
    rw [abs_sub_comm (estimate k l)] at ht
    linarith
  have htriangle : traceDistance ρ (net l) ≤ traceDistance ρ (net k) + traceDistance (net k) (net l) := by
    unfold traceDistance
    have h := Matrix.traceNorm_add_le (ρ - net k) (net k - net l)
    rw [sub_add_sub_cancel] at h
    linarith
  linarith

/-- A finite nonempty net admits a residual minimizer with the Eq. (34) error guarantee. -/
theorem exists_cover_decoder (net : I → Operator D) (hnet : ∀ i, IsDensityOperator (net i))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (estimate : I → I → ℝ)
    (k : I) (ε : ℝ) (hcover : traceDistance ρ (net k) ≤ ε / 5)
    (haccuracy : ∀ i j,
      |accepted (separatingPOVM net hnet i j) ρ hρ - estimate i j| ≤ ε / 5) :
    ∃ l, (∀ j, coverScore net hnet estimate l ≤ coverScore net hnet estimate j) ∧
      traceDistance ρ (net l) ≤ ε := by
  classical
  obtain ⟨l, -, hl⟩ := Finset.exists_min_image Finset.univ (coverScore net hnet estimate)
    Finset.univ_nonempty
  have hmin j := hl j (Finset.mem_univ j)
  have h := cover_decoder_bound net hnet ρ hρ estimate k l (ε / 5) (ε / 5)
    hcover haccuracy hmin
  refine ⟨l, hmin, ?_⟩
  linarith

end Qatlib.Papers.RobustShadow25.CoverDecoder
