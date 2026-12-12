module

import QatlibQuantumShadowsC03Batch01.Papers.MinCliffMUB24.ShadowMoments
import QatlibQuantumShadowsC03Batch01.Papers.EquatStabSh25.PairedConfidence
import QatlibQuantumShadowsC03Batch01.Papers.BrickShad23.PeriodicBounds
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibQuantumShadowsC03Batch01.Papers.MinCliffMUB24.ShadowMoments
open QatlibQuantumShadowsC03Batch01.Papers.EquatStabSh25.PairedConfidence
open QatlibQuantumShadowsC03Batch01.Papers.BrickShad23.PeriodicBounds

namespace BatchConsumer

/-- A common outcome in dimension two already gives the stated centered
variance lower bound when the mean-square condition holds. -/
theorem two_dim_mub_variance (law : FinDist (Fin 6)) (born overlap : Fin 6 → ℝ)
    (prob : ∀ x, law.prob x = born x / 3) (positive : ∀ x, 0 ≤ born x)
    (common : 1 / 4 ≤ (overlap 0) ^ 2 * born 0)
    (meanSq : (law.expect (fun x => 3 * overlap x)) ^ 2 ≤ 1 / 4) :
    1 / 4 ≤ law.variance (fun x => 3 * overlap x) := by
  have result := variance_at_least_linear (d := 2) (w := 1 / 4) law born overlap
    (by norm_num) (by norm_num) (by norm_num; exact prob) positive 0 common
    (by norm_num; exact meanSq)
  norm_num at result ⊢
  exact result

/-- The real-scheme half-trace correction leaves the variance of two
independent marginal scores equal to the sum of their variances. -/
theorem real_scheme_pair_variance (eqLaw compLaw : FinDist Bool)
    (eqScore compScore : Bool → ℝ) (trace : ℝ) :
    (eqLaw.independentPair compLaw).variance (pairedScore eqScore compScore (trace / 2)) =
      eqLaw.variance eqScore + compLaw.variance compScore :=
  paired_score_variance eqLaw compLaw eqScore compScore (trace / 2)

/-- A single fully supported brick gives a positive frame factor. -/
theorem two_wire_frame_positive : 0 < periodicFactor 0 :=
  (periodic_inverse_bounds 0).1

/-- Eq. (10) gives inverse factor five for a single fully supported brick. -/
theorem two_wire_inverse_factor : (periodicFactor 0)⁻¹ = 5 := by
  norm_num [periodicFactor, Qatlib.Papers.BrickShad23.TraceRecurrence.periodicTrace,
    Qatlib.Papers.BrickShad23.TraceRecurrence.periodicAux]

#check @paired_median_confidence

end BatchConsumer
