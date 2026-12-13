module

import Qatlib.Papers.SketchTomo26.ObservableError
import Qatlib.Papers.SketchTomo26.SourceStatements
import QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
import QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation
import QatlibClassicalShadows.Papers.SketchTomo26.LocalPerturbationAndGlobalBound
import QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix
open Filter Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.SketchTomo26.ObservableError
open Qatlib.Papers.SketchTomo26.SourceStatements
open QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
open QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation
open QatlibClassicalShadows.Papers.SketchTomo26.LocalPerturbationAndGlobalBound
open QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound

namespace SketchTomoConsumer

/-! ## 1. Direct Reuse of Locked Upstream Qatlib `SketchTomo26` -/

/-- Direct consumer invocation of locked upstream `ObservableErrorBound` and the relative-Frobenius
observable prediction bound (`c001`). -/
theorem consumer_upstream_observable_error_and_rel {d : ℕ} (O ρt ρ : Operator d)
    (hO : O.IsHermitian) {ε : ℝ} (hε : frobNorm (ρt - ρ) ≤ ε * frobNorm ρ) :
    ObservableErrorBound ∧
    ‖Matrix.trace (O * (ρt - ρ))‖ ≤
      ε * frobNorm O * frobNorm ρ :=
  ⟨upstream_observable_error_bridge, (observable_error_from_relative_frob O ρt ρ hO hε).2⟩

/-! ## 2. Pauli Parseval Isometry, Erratum `e001` Witness & Universal TT Rank -/

/-- Concrete 1-qubit erratum `e001` witness (`σ(1/2)` has strictly nonzero imaginary entry
`-√(1/2)/2`, refuting real computational-basis TT cores in Appendix F Definition 4) together with
universal TT membership (Lemma 4) and Born-rule matching on `(σ, ω)`. -/
theorem consumer_erratum_e001_and_tt_membership :
    (sigmaState (1 / 2 : ℝ) 0 1).im ≠ 0 ∧
    InTTClass 1 2 1 (sigmaState (1 / 2 : ℝ)) ∧
    (∀ (b : Fin 3) (s : Bool),
      (singleQubitPauliLawSigma (1 / 2 : ℝ) (by norm_num) (by norm_num)).prob (b, s) =
        (1 / 3 : ℝ) * ((1 + (if s then -1 else 1) *
          (Real.sqrt 2 * (hsInner (normPauli b.succ) (sigmaState (1 / 2 : ℝ))).re)) / 2)) := by
  have hpure := sigmaState_isPureDensityOperator (γ := 1 / 2) (by norm_num) (by norm_num)
  have htt := lemma_4_tt_universal_rank_bound (m := 1) le_rfl hpure.1.1
  rw [hpure.2] at htt
  exact ⟨(sigmaState_nonreal_entry (γ := 1 / 2) (by norm_num)).1, by simpa using htt,
    (singleQubitPauliLaw_matches_born (γ := 1 / 2) (by norm_num) (by norm_num)).1⟩

/-! ## 3. Minimax Lower Bound (Proposition 6 / Proposition 2) & Asymptotic Scaling Gap -/

/-- Concrete 8-qubit (`m = 1`, `n = 8`, `B = 8`, `r = 2`) instantiation of Proposition 6
minimax lower bound (`c002`), plus Section 2.2 asymptotic scaling of Proposition 1 (`O(n² log n / ε²)`)
and its `Θ(n log n)` gap relative to Proposition 2 (`Ω(n / ε²)`). -/
theorem consumer_minimax_and_asymptotics
    (Θ_hat : (Fin 8 → Fin (8 * 1) → Fin 3 × Bool) → Operator (2 ^ (8 * 1))) :
    (let γ : ℝ := 1 / (1600 * (8 : ℝ))
     ∃ (τ : Fin (8 * 1) → Bool) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1),
       InTTClass (8 * 1) 2 1 (packingState (8 * 1) γ τ) ∧
       (1 / 40 : ℝ) * Real.sqrt (((8 * 1 : ℕ) : ℝ) / (12800 * (8 : ℝ))) ≤
         (shadowDatasetLaw (8 * 1) 8 hγ0 hγ1 τ).expect
           (fun D => frobNorm (Θ_hat D - packingState (8 * 1) γ τ))) ∧
    Tendsto
      (fun n : ℕ =>
        (2 * Real.log (12 * (n : ℝ) * (2 : ℝ) ^ 2 / (1 / 10 : ℝ)) *
            prop5BlockBudget n 1 2 1 1 1 1 1 (1 / 10 : ℝ)) /
          ((n : ℝ) ^ 2 * Real.log (n : ℝ) / (1 / 10 : ℝ) ^ 2))
      atTop (nhds (2 * (128 * (1 : ℝ) ^ (2 * 1) * (1 : ℝ) ^ 2 * cSConst 1 1 *
        (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 4)))) ∧
    Tendsto
      (fun n : ℕ =>
        ((2 * Real.log (12 * (n : ℝ) * (2 : ℝ) ^ 2 / (1 / 10 : ℝ)) *
            prop5BlockBudget n 1 2 1 1 1 1 1 (1 / 10 : ℝ)) /
          prop2LowerBudget n (1 / 10 : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds (40960000 * (128 * (1 : ℝ) ^ (2 * 1) * (1 : ℝ) ^ 2 * cSConst 1 1 *
        (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 4)))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact proposition_6_minimax_lower_bound (m := 1) (B := 8) (r := 2)
      le_rfl (by omega) le_rfl Θ_hat
  · exact proposition_1_total_sample_asymptotic (L := 1) (r_max := 2) (D1 := 1)
      (by omega) (D2 := 1) (c_G := 1) (c_F := 1) (c_Z := 1) (ε := 1 / 10) (δ := 1 / 10)
      (by norm_num) (by norm_num)
  · exact proposition_1_vs_2_asymptotic_gap (L := 1) (r_max := 2) (D1 := 1)
      (by omega) (D2 := 1) (c_G := 1) (c_F := 1) (c_Z := 1) (ε := 1 / 10) (δ := 1 / 10)
      (by norm_num) (by norm_num)

#check @upstream_observable_error_bridge
#check @observable_error_from_relative_frob
#check @normPauli_isHermitian
#check @normPauli_hsInner
#check @normPauli_entry_completeness
#check @pauliBasis_isHermitian
#check @pauliBasis_hsInner
#check @pauliExpand_frobNormSq
#check @pauliExpand_sub_frobNorm
#check @pauliExpand_pauliCoeff_of_hermitian
#check @frobNormSq_eq_sum_pauliCoeff_sq
#check @sketch_linear_system_eq6
#check @sketch_bond_factorization_eq7
#check @sketch_assumption3_eqD26
#check @shadow_norm_Z_eqD22
#check @shadow_norm_B_eqD23
#check @sketch_observable_count_le
#check @medianOfMeans_simultaneous_confidence
#check @proposition_3_sketch_estimation
#check @leastSquares_orthogonal_residual
#check @lemma_1_perturbed_least_squares
#check @proposition_4_local_deterministic_eqD24
#check @proposition_4_calibration_eqD25
#check @eqD36_matrix_relative_perturbation
#check @lemma_2_telescoping_recurrence
#check @lemma_2_tt_perturbation_stability
#check @frobenius_coin_partition
#check @eqD43_chain_frobNorm_le
#check @eqD44_binomial_perturbation_bound
#check @eqD41_merged_block_bound
#check @proposition_5_global_sketch_tomography
#check @pure_state_relative_to_absolute_frob
#check @proposition_1_total_sample_asymptotic
#check @ComplexTT.concat_eval
#check @lemma_3_tt_tensor_product
#check @lemma_4_unfolding_rank_bound
#check @ComplexTT.ofOperator_eval
#check @lemma_4_tt_universal_rank_bound
#check @productDensity_inTTClass
#check @card_hammingSphere_eq_choose
#check @card_hammingBall_eq_sum_choose
#check @theorem_8_varshamov_gilbert
#check @log_sum_ineq
#check @bernoulliKL_le_kl
#check @bernoulliKL_avg_le
#check @bernoulliKL_ge_sq_sub
#check @fano_core_bernoulliKL
#check @fano_standard_lower
#check @theorem_7_fano_method
#check @fano_eqF70_one_twentieth
#check @sigmaState_omegaState_eqF58
#check @sigmaState_nonreal_entry
#check @sigmaState_isPureDensityOperator
#check @omegaState_isPureDensityOperator
#check @hsInner_sigma_omega
#check @packingState_inTTClass
#check @packingState_frobNormSq_sub
#check @packingState_separation_eqF65
#check @singleQubitPauliLaw_matches_born
#check @bernoulliKL_eqF68
#check @kl_singleQubitPauli_sigma_omega
#check @kl_shadowDatasetLaw_eqF69
#check @finDist_markov
#check @nearestNeighbor_reduction_eqF72
#check @proposition_6_minimax_lower_bound
#check @proposition_2_sample_complexity_lower_bound
#check @proposition_1_vs_2_asymptotic_gap

end SketchTomoConsumer
