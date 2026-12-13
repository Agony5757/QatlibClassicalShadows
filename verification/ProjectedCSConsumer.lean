module

import Qatlib.Papers.ProjectedCS25.ProjectionError
import Qatlib.Papers.ProjectedCS25.SourceStatements
import QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
import QatlibClassicalShadows.Papers.ProjectedCS25.RestrictedNetConcentration
import QatlibClassicalShadows.Papers.ProjectedCS25.StructuredProjectionsAndMPO
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix
open Filter Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ProjectedCS25.ProjectionError
open Qatlib.Papers.ProjectedCS25.SourceStatements
open QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
open QatlibClassicalShadows.Papers.ProjectedCS25.RestrictedNetConcentration
open QatlibClassicalShadows.Papers.ProjectedCS25.StructuredProjectionsAndMPO

namespace ProjectedCSConsumer

/-! ## 1. Direct Reuse of Locked Upstream Qatlib `ProjectedCS25` -/

/-- Direct consumer invocation of locked upstream `ProjectionTwiceLaw`. -/
theorem consumer_upstream_projection_twice_law : ProjectionTwiceLaw :=
  upstream_projection_twice_bridge

/-! ## 2. Exact Classical-Shadow Frobenius MSE (Eqs. (1)–(5), (A1)) -/

/-- Concrete 2-qubit (`d = 4`) exact Eq. (4) Frobenius MSE and Eq. (5) large-`n` convergence to `1`. -/
theorem consumer_cs_mse_and_asymptotic {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (v : Ω → Fin 4 → ℂ) (hv : ∀ o, IsUnitKet (v o))
    (ρ : Operator 4) (hunbiased : ∑ o, p.prob o • csSnapshot 4 (v o) = ρ)
    (M : ℕ) (hM : 0 < M) :
    (∑ z : Fin M → Ω, p.probOf z * frobNormSq (csEstimator (fun o => csSnapshot 4 (v o)) z - ρ)) =
      ((4 : ℝ) ^ 2 + (2 : ℝ) ^ 2 - 1 - frobNormSq ρ) / (M : ℝ) ∧
    Tendsto
      (fun n : ℕ =>
        ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - (1 : ℝ)) / (4 : ℝ) ^ n)
      atTop (nhds 1) := by
  refine ⟨?_, ?_⟩
  · have h := cs_estimator_mse_n_qubit (n := 2) p v ρ hv hunbiased hM
    simpa using h
  · exact cs_estimator_mse_asymptotic_eq5 (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)

/-! ## 3. Nonconvex Eq. (B2) Counterexample (Erratum `e001`) & Ambient Eq. (9) Boundary -/

/-- Direct consumer verification of the 2-state nonconvex counterexample refuting factor-1 Eq. (B2),
together with the orthogonal-noise witness separating ambient Eq. (9) from restricted-norm Eq. (10). -/
theorem consumer_erratum_e001_and_eq9_boundary :
    (∃ (X : Set (Operator 2)) (A ρ₀ ρ₁ : Operator 2),
      ρ₀ ∈ X ∧ ρ₁ ∈ X ∧
      (∀ Y ∈ X, frobNorm (ρ₁ - A) ≤ frobNorm (Y - A)) ∧
      restrictedFrobNorm (normalizedDiffSet X) (A - ρ₀) < frobNorm (ρ₁ - ρ₀)) ∧
    (∃ (X : Set (Operator 4)) (A ρ₀ ρ₁ : Operator 4),
      ρ₀ ∈ X ∧ ρ₁ ∈ X ∧
      (∀ Y ∈ X, frobNorm (ρ₀ - A) ≤ frobNorm (Y - A)) ∧
      frobNorm (ρ₁ - A) ≤ Real.sqrt 2 * frobNorm (ρ₀ - A) ∧
      restrictedFrobNorm (normalizedDiffSet X) (A - ρ₀) = 0 ∧
      frobNorm (ρ₁ - ρ₀) = Real.sqrt 2) := by
  constructor
  · exact ⟨_, _, _, _, nonconvex_eqB2_factor_one_counterexample⟩
  · exact ⟨_, _, _, _, ambient_eq9_orthogonal_noise_boundary⟩

/-! ## 4. Lemma 2 Matrix Chain Telescoping, Lemma 3 MPO Covering & Tables I–II Asymptotics -/

/-- Concrete 3-site rectangular matrix chain telescoping (`r = [1, 2, 3, 1]`, Eq. (E2))
and Tables I–II asymptotic copy-complexity dominance (`n² D² log n ≪ n³ D² log n`,
`n² D² log n ≪ 2^n r ≪ 4^n`). -/
theorem consumer_lemma2_and_tables_asymptotics
    (A B : ∀ k : ℕ, Matrix (Fin ([1, 2, 3, 1].getD k 1)) (Fin ([1, 2, 3, 1].getD (k + 1) 1)) ℂ) :
    rectChainProd (fun k => [1, 2, 3, 1].getD k 1) A 3 -
        rectChainProd (fun k => [1, 2, 3, 1].getD k 1) B 3 =
      ∑ k : Fin 3, rectTelescopeTerm (fun k => [1, 2, 3, 1].getD k 1) A B 3 k ∧
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) ^ 2 * (4 : ℝ) ^ 2 * Real.log (n : ℝ) / (1 / 10 : ℝ) ^ 2) /
          ((n : ℝ) ^ 3 * (4 : ℝ) ^ 2 * Real.log (n : ℝ) / (1 / 10 : ℝ) ^ 2))
      atTop (nhds 0) ∧
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) ^ 2 * (4 : ℝ) ^ 2 * Real.log (n : ℝ)) / ((2 : ℝ) ^ n * (2 : ℝ)))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ n * (2 : ℝ)) / (4 : ℝ) ^ n) atTop (nhds 0) := by
  refine ⟨lemma_2_matrix_chain_telescoping _ A B 3, ?_, ?_, ?_⟩
  · simpa using mpopcs_beats_haar_qst_asymptotic (D := 4) (by decide) (ζ := 1 / 10) (by norm_num)
  · simpa using mpopcs_exponentially_beats_lrpcs_asymptotic 4 (r := 2) (by decide)
  · simpa using lrpcs_exponentially_beats_simplex_asymptotic 2

#check @frobNormSq_density_bounds
#check @born_prob_eq1
#check @unitary_rankOneProj_complete
#check @csSnapshot_trace_of_unit
#check @csSnapshot_frobNormSq_of_unit
#check @csEstimator_unbiased
#check @cs_single_shot_mse
#check @cs_estimator_mse_eq4
#check @cs_estimator_mse_n_qubit
#check @cs_estimator_mse_asymptotic_eq5
#check @cs_full_state_chebyshev_copies
#check @upstream_projection_twice_bridge
#check @convex_frobProjection_variational
#check @convex_projection_restricted_le
#check @general_projection_restricted_le
#check @nonconvex_eqB2_factor_one_counterexample
#check @eps_net_restricted_norm_le
#check @half_net_restricted_norm_le
#check @lemma_1_bernstein_moment_tail
#check @cs_inner_rewrite_eqB6
#check @frobNorm_D_le_two
#check @sym_binomial_moment_bound
#check @eqB7_moment_constant
#check @cs_scalar_bernstein_eqB8
#check @net_max_tail_eqB9
#check @restricted_frobNorm_concentration
#check @theorem_1_pcs_recovery
#check @theorem_1_pcs_sample_complexity
#check @theorem_2_approx_pcs_recovery
#check @ambient_eq9_orthogonal_noise_boundary
#check @simplexSet_convex
#check @simplex_projection_nonexpansive
#check @hermitian_schattenOne_eq_sum_abs_eigenvalues
#check @hermitian_rank_eq_nonzero_eig_card
#check @schattenOne_le_sqrt_rank_mul_frobNorm
#check @schattenOne_le_sqrt_dim_mul_frobNorm
#check @schattenOne_sub_le_sqrt_two_rank_mul_frobNorm
#check @corollary_1_simplex_pcs_recovery
#check @corollary_1_simplex_trace_copies
#check @hermSpectralTruncate_isHermitian
#check @hermSpectralTruncate_rank_le
#check @lrpcs_two_step_restricted_bound
#check @eqC4_covering_log_bound
#check @theorem_3_lrpcs_recovery
#check @theorem_3_lrpcs_frob_copies
#check @theorem_3_lrpcs_trace_copies
#check @lemma_2_matrix_chain_telescoping
#check @lemma_2_square_chain_telescoping
#check @mpoOperator_frobNorm_le
#check @mpo_perturbation_bound
#check @lemma_3_mpo_covering_number
#check @traceOneSet_convex
#check @mpopcs_two_step_restricted_bound
#check @eqD5_mpo_covering_log_bound
#check @theorem_4_mpopcs_recovery
#check @theorem_4_mpopcs_copies
#check @optimal_mpopcs_copies
#check @mpopcs_beats_haar_qst_asymptotic
#check @optimal_mpopcs_beats_approx_mpopcs_asymptotic
#check @lrpcs_exponentially_beats_simplex_asymptotic
#check @mpopcs_exponentially_beats_lrpcs_asymptotic

end ProjectedCSConsumer
