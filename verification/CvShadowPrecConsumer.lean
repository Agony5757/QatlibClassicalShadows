module

import Qatlib.Papers.CvShadowPrec22.TensorMoments
import QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
import QatlibClassicalShadows.Papers.CvShadowPrec22.PNRAndParityShadows
import QatlibClassicalShadows.Papers.CvShadowPrec22.MultimodeAndLocalBounds
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator
open Filter Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.CvShadowPrec22.TensorMoments
open QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
open QatlibClassicalShadows.Papers.CvShadowPrec22.PNRAndParityShadows
open QatlibClassicalShadows.Papers.CvShadowPrec22.MultimodeAndLocalBounds

namespace CvShadowPrecConsumer

/-! ## 1. Direct Reuse of Upstream Qatlib `TensorMoments` -/

/-- Direct consumer invocation of locked upstream `TensorMoments.tensor_moment_law`. -/
theorem consumer_upstream_tensor_moment_law : TensorMomentLaw :=
  tensor_moment_law

/-! ## 2. Matrix Bernstein, Lemma II.1, Quadratures & Theorem III.1 Homodyne Bounds -/

/-- Concrete 4-photon Fock-space quadrature Hermiticity and truncated CCR boundary check. -/
theorem consumer_fock_quadrature_and_ccr (θ : ℝ) :
    (quadratureOp 4 θ).IsHermitian ∧
    (fockLower 4 * fockRaise 4 - fockRaise 4 * fockLower 4) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    (fockLower 4 * fockRaise 4 - fockRaise 4 * fockLower 4) ⟨3, by decide⟩ ⟨3, by decide⟩ = -3 := by
  refine ⟨quadratureOp_isHermitian 4 θ, ?_, ?_⟩
  · have h0 := truncated_ccr 4 ⟨0, by decide⟩ ⟨0, by decide⟩
    norm_num at h0
    exact h0
  · have h3 := truncated_ccr 4 ⟨3, by decide⟩ ⟨3, by decide⟩
    norm_num at h3
    exact h3

/-- Homodyne Theorem III.1 concrete instantiation at `N = 8, C₁ = 1, ε = 1/10, δ = 1/10`. -/
theorem consumer_homodyne_theorem_III_1 {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator 8) (ρ : Operator 8)
    (hS : ∀ o, (S o).IsHermitian) (hunbiased : ∑ o, p.prob o • S o = ρ)
    (hρ : ‖ρ‖ ≤ 1)
    (hAGG : ∀ o, ‖S o‖ ^ 2 ≤ (8 : ℝ) ^ ((7 : ℝ) / 3))
    (T : ℕ) (hT_pos : 0 < T)
    (hT : homodyneSampleBudgetPrinted 8 1 (1 / 10) (1 / 10) ≤ (T : ℝ)) :
    (9 / 10 : ℝ) ≤ p.probEvent (fun z : Fin T → Ω => ‖shadowAverage S z - ρ‖ ≤ 1 / 10) := by
  have h := theorem_III_1_homodyne_printed (N := 8) (by decide) p S ρ hS hunbiased hρ
    (C₁ := 1) (ε := 1 / 10) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa using hAGG) T hT_pos hT
  norm_num at h
  exact h

/-- Asymptotic `O(N^(13/3) log N)` homodyne scaling check. -/
theorem consumer_homodyne_asymptotics :
    Tendsto
      (fun N : ℕ =>
        homodyneSampleBudgetEq16 N 1 (1 / 10) (1 / 10) /
          ((N : ℝ) ^ ((13 : ℝ) / 3) * Real.log (N : ℝ)))
      atTop (nhds 200) := by
  have h := theorem_III_1_asymptotic_scaling (C₁ := 1) (ε := 1 / 10) (δ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ## 3. PNR/Parity `O(N⁴ log N)`, `r ≠ 0` Exponential Divergence & Heterodyne Singularity -/

/-- Photon-parity `r = 0` disk-area `A = 4 π N` sample bound and asymptotic dominance over
homodyne `N^(13/3) log N`. -/
theorem consumer_pnr_parity_and_divergence {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (nOf : Ω → Fin 4) (UOf : Ω → Operator 4) (ρ_trunc : Operator 4)
    (hU : ∀ o, UOf o ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (hunbiased : ∑ o, p.prob o • pnrSnapshot 4 0 (4 * Real.pi * 4) (nOf o) (UOf o) = ρ_trunc)
    (hρ : ‖ρ_trunc‖ ≤ 1)
    (T : ℕ) (hT_pos : 0 < T)
    (hT : 512 * (4 : ℝ) ^ 4 / (Real.pi ^ 2 * (1 / 10 : ℝ) ^ 2) *
        (Real.log (2 * (4 : ℝ)) + Real.log (1 / (1 / 10 : ℝ))) ≤ (T : ℝ)) :
    (9 / 10 : ℝ) ≤ p.probEvent (fun z : Fin T → Ω =>
      ‖shadowAverage (fun o => pnrSnapshot 4 0 (4 * Real.pi * 4) (nOf o) (UOf o)) z - ρ_trunc‖ ≤
        1 / 10) ∧
    Tendsto
      (fun N : ℕ =>
        pnrSampleBudgetEqA5 N (4 * Real.pi) 0 (1 / 10) (1 / 10) /
          homodyneSampleBudgetPrinted N 1 (1 / 10) (1 / 10))
      atTop (nhds 0) ∧
    Tendsto
      (fun N : ℕ => (N : ℝ) ^ 10 / ((1 + |(1 / 2 : ℝ)|) / (1 - |(1 / 2 : ℝ)|)) ^ (2 * N))
      atTop (nhds 0) := by
  have h1 := pnr_parity_disk_area_bound (N := 4) (by decide) p
    (ε := 1 / 10) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nOf UOf ρ_trunc hU (by simpa using hunbiased) hρ T hT_pos hT
  norm_num at h1
  refine ⟨by simpa using h1, ?_, ?_⟩
  · exact pnr_beats_homodyne_asymptotically (a := 4 * Real.pi) (C₁ := 1)
      (ε := 1 / 10) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact pnr_exponential_divergence_nonzero_r (r := 1 / 2) (by norm_num) (by norm_num) 10

/-! ## 4. Multimode Theorem IV.1, Corollaries IV.1.1 & IV.1.2, and Erratum `e001` -/

/-- Direct consumer invocation of the machine-checked Erratum `e001` counterexample to
printed Eq. (34) (linear `‖O‖₁`) together with its algebraic exponent gap. -/
theorem consumer_erratum_e001_and_gap :
    (let ρ : Operator 2 := (1 / 2 : ℝ) • (1 : Operator 2)
     let O : Operator 2 := scaledPauliZ 200
     let ν₁ : ℝ := Real.sqrt (1 / 2)
     let T : ℕ :=
       Nat.ceil (printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200))
         ν₁ (1 / 2) (1 / 8))
     printedEq34Budget 1 2 1 (hermitianTraceNorm O (scaledPauliZ_isHermitian 200))
         ν₁ (1 / 2) (1 / 8) ≤ (T : ℝ) ∧
       fairCoinDist.probEvent (fun z : Fin T → Bool =>
         ‖Matrix.trace (O * (shadowAverage qubitBasisSnap z - ρ))‖ ≤ 1 / 2) < 7 / 8) ∧
    (let T_lit := printedEq34Budget 1 2 1 400 (Real.sqrt (1 / 2)) (1 / 2) (1 / 8)
     let B_log := (1 : ℝ) * Real.log (2 * (2 : ℝ)) + Real.log ((1 : ℝ) / (1 / 8))
     T_lit * ((1 / 2 : ℝ) / 400) ^ 2 /
       (2 * (2 : ℝ) ^ (2 * 1) *
         ((Real.sqrt (1 / 2)) ^ (2 * 1) + (1 / 2) * (1 / 2) / (3 * (2 : ℝ) ^ 1 * 400))) ≤
         B_log / 400 ∧
       B_log / 400 < B_log) := by
  have hce := erratum_e001_eq34_counterexample
  have hgap := erratum_e001_eq34_exponent_gap (k := 1) (N := 2) (L := 1) (by decide) (by decide)
    (L₁ := 400) (ν₁ := Real.sqrt (1 / 2)) (R := 1 / 2) (ε := 1 / 2) (δ := 1 / 8)
    (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨hce.2.2.2.2.2.2.1, ?_⟩, ?_⟩
  · have hlt := hce.2.2.2.2.2.2.2
    norm_num at hlt
    exact hlt
  · simpa using hgap

#check @exp_le_bernstein_scalar
#check @exp_le_bernstein_matrix
#check @matrix_bernstein_tail
#check @centered_second_moment_le_uncentered
#check @opNorm_le_hermitianTraceNorm
#check @hermitianTraceNorm_le_dim_mul_opNorm
#check @lemma_II_1_opNorm_sharp
#check @lemma_II_1_traceNorm
#check @lemma_II_1_printed
#check @homodyneSnapshot_isHermitian
#check @theorem_III_1_eq16_traceNorm
#check @theorem_III_1_homodyne_printed
#check @theorem_III_1_asymptotic_scaling
#check @pnrDualParam_involutive
#check @pnrEigenvalue_product_bound
#check @truncatedTOp_zero_opNorm
#check @pnr_range_bound_eqA2
#check @pnr_variance_bound_eqA4
#check @pnr_general_traceNorm_sample_bound
#check @pnr_general_eqA5_printed
#check @pnr_parity_eq24_printed
#check @pnr_parity_asymptotic_N4_logN
#check @pnr_beats_homodyne_asymptotically
#check @pnr_exponential_divergence_nonzero_r
#check @heterodyne_endpoint_divergence
#check @truncation_and_statistical_triangle
#check @productMatrix_opNorm_le
#check @reindex_opNorm_eq
#check @multimode_shadow_unbiased
#check @multimode_second_moment_bound
#check @separable_expansion_weight_one
#check @theorem_IV_1_multimode
#check @subsetReducedState_unit_trace
#check @multimodeBornDist_marginal_eq
#check @corollary_IV_1_1_fixed_subset
#check @corollary_IV_1_1_all_k_local
#check @matrix_holder_trace_le
#check @corollary_IV_1_2_repaired
#check @rademacher_sum_paley_zygmund
#check @erratum_e001_eq34_exponent_gap
#check @erratum_e001_eq34_counterexample

end CvShadowPrecConsumer
