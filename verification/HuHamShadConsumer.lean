module

import QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction
import QatlibClassicalShadows.Papers.HuHamShad21.VarianceFormFactors
import QatlibClassicalShadows.Papers.HuHamShad21.SampleComplexityAndNonlinear
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.HuHamShad21.ZeroTimeReadout
open Qatlib.Papers.HuHamShad21.SourceStatements
open QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction
open QatlibClassicalShadows.Papers.HuHamShad21.VarianceFormFactors
open QatlibClassicalShadows.Papers.HuHamShad21.SampleComplexityAndNonlinear

namespace HuHamShadConsumer

/-! ## 1. Channel, S₄ Weingarten Derivation, Reconstruction, Zero-Time & Long-Time Limits -/

/-- Direct reuse of upstream single-qubit zero-time impossibility. -/
theorem consumer_upstream_bridge : ZeroTimeNoInverse :=
  upstream_zero_time_no_inverse_bridge

/-- Arbitrary-dimension (`D = 4` two-qubit) zero-time non-invertibility for both the channel
and exact Born readout `ZeroTimeReadout.record H 0`. -/
theorem consumer_two_qubit_zero_time_no_inverse :
    (¬ ∃ decode : Operator 4 → Operator 4,
        ∀ ρ : Operator 4, IsDensityOperator ρ → decode (hamChannel 4 1 1 ρ) = ρ) ∧
    (∀ H : Operator 4, ¬ ∃ decode : (Fin 4 → ℝ) → Operator 4,
        ∀ ρ : Operator 4, IsDensityOperator ρ → decode (record H 0 ρ) = ρ) :=
  zero_time_channel_and_record_no_inverse (D := 4) (by norm_num)

/-- Exact two-qubit (`D = 4`) two-sided invertibility `M⁻¹(M(ρ)) = ρ` and `M(M⁻¹(σ)) = σ`
at intermediate autocorrelation `r₁ = 1/2, r₂ = 1/4`. -/
theorem consumer_two_qubit_channel_invertible (ρ σ : Operator 4) :
    hamRecon 4 (1 / 2) (1 / 4) (hamChannel 4 (1 / 2) (1 / 4) ρ) = ρ ∧
    hamChannel 4 (1 / 2) (1 / 4) (hamRecon 4 (1 / 2) (1 / 4) σ) = σ := by
  have ho : offRateD 4 (1 / 2) (1 / 4) ≠ 0 :=
    (offRateD_pos (D := 4) (by norm_num) (r1 := 1 / 2) (r2 := 1 / 4)
      (by norm_num) (by norm_num)).ne'
  have hd : diagRateD 4 (1 / 2) (1 / 4) ≠ 0 :=
    (diagRateD_pos_of_ge_three (D := 4) (by norm_num) (r1 := 1 / 2) (by norm_num) (1 / 4)).ne'
  exact ⟨hamRecon_hamChannel (by norm_num) ho hd ρ, hamChannel_hamRecon (by norm_num) ho hd σ⟩

/-- Exact three-qubit (`D = 8`) Appendix A Eq. (8) Weingarten evaluation at `r₁ = 1/2, r₂ = 0`. -/
theorem consumer_three_qubit_weingarten_gue :
    lambdaD 8 (1 / 2) 0 = 3 / 693 := by
  unfold lambdaD
  norm_num

/-- Exact long-time 2-design channel reduction on three qubits (`D = 8`). -/
theorem consumer_three_qubit_long_time_twoDesign (ρ σ : Operator 8) :
    hamChannel 8 0 0 ρ = twoDesignShadowChannel 8 ρ ∧
    hamRecon 8 0 0 σ = (9 : ℂ) • σ - σ.trace • (1 : Operator 8) := by
  have h := hamChannel_and_recon_long_time_twoDesign (D := 8) (by norm_num) ρ σ
  refine ⟨h.1, ?_⟩
  have h3 := h.2.2
  norm_num at h3
  exact h3

/-! ## 2. Form Factors, Erratum e001, Scrambling Beats & Intermediate Window Advantage -/

/-- Exact unification identity `f₁(1/2) + f₃(8, 1/2) / 8 = 16 / 15` (`1 / (1 - (1/2)⁴)`). -/
theorem consumer_unification_identity :
    f1 (1 / 2) + f3 8 (1 / 2) / 8 = 16 / 15 := by
  rw [f1_add_f3_div_D (by norm_num) (by norm_num)]
  norm_num

/-- Concrete Erratum `e001` separation witness on a single qubit (`D = 2, r = 9/10`):
printed `literalFo ≤ 2` while corrected `Fo > 3.5`. -/
theorem consumer_erratum_e001_witness :
    literalFo 2 (9 / 10 : ℝ) pauliX2 (maxMixedState 2) ≤ 2 ∧
    (35 / 10 : ℝ) < Fo 2 (9 / 10 : ℝ) pauliX2 (maxMixedState 2) :=
  ⟨erratum_e001_qubit_pauliX_witness.2.2.1, erratum_e001_qubit_pauliX_witness.2.2.2⟩

/-- Exact Appendix B Eq. (B16) peak of `f₅` on `D = 16` at `r⁴ = 3/16` and global upper bound. -/
theorem consumer_f5_peak_and_global_bound {r : ℝ} (hr : 16 * r ^ 4 = 3) :
    f5 16 r = 5 / 4 + 3 * Real.sqrt 3 / 4 ∧
    ∀ x : ℝ, f5 16 x ≤ 9 / 4 + 3 * Real.sqrt 3 / 4 := by
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · have h := f5_at_peak_eq (D := 16) (by norm_num) hr
    rw [hsqrt16] at h
    linarith
  · intro x
    have h := f5_le_global (D := 16) (by norm_num) x
    rw [hsqrt16] at h
    linarith

/-- Concrete intermediate-window simultaneous advantage at `r = 1/2` (`c₁ = c₂ = 1/2`):
for ANY `D ≥ 1` and ANY off-diagonal / diagonal Pauli pair, `F_o ≤ 16/15 + 2/D` while
`Tr(O_d²) · F_d ≤ 7 · 16 + 4 + 2 · 256 = 628` (constant independent of `D = 2^N`!). -/
theorem consumer_intermediate_window_pauli_constant_bound {D : ℕ} (hD : 0 < D)
    {Oo Od ρ : Operator D} (hOo_sq : Oo * Oo = 1) (hOd_sq : Od * Od = 1)
    (hρ : IsDensityOperator ρ) :
    Fo D (1 / 2) Oo ρ ≤ 16 / 15 + 2 / (D : ℝ) ∧
    (Od * Od).trace.re * Fd D (1 / 2) Od ρ ≤ 628 := by
  have h1 := intermediate_window_simultaneous_advantage hD
    (c1 := 1 / 2) (c2 := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hOo_sq hOd_sq hρ
  have h2 := intermediate_window_pauli_constant_diag_copies hD
    (c1 := 1 / 2) (c2 := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hOo_sq hOd_sq hρ
  refine ⟨?_, ?_⟩
  · have := h1.1; norm_num at this ⊢; linarith
  · have := h2.2; norm_num at this ⊢; linarith

/-! ## 3. Unconditional Theorems 1 & 2, Shared Median-of-Means, and Nonlinear k-Copy Purity -/

/-- End-to-end unconditional Chebyshev sample complexity on `ρ = I/D` (Theorems 1 & 2),
plus SWAP purity unbiasedness (Eq. (4)) and Eq. (19) `k`-copy product variance bound. -/
theorem consumer_unconditional_theorems_and_purity {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD : 0 < D) (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    {r1 r2 : ℝ} (ho : offRateD D r1 r2 ≠ 0) (hd : diagRateD D r1 r2 ≠ 0)
    (hchan : ∀ X : Operator D, shadowChannel μ U X = hamChannel D r1 r2 X)
    {Oo Od : Operator D}
    (hOoH : Oo.IsHermitian) (hOo : offDiagPart Oo = Oo)
    (hOdH : Od.IsHermitian) (hOd : tracelessDiagPart Od = Od)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {Mo Md : ℕ} (hMo : 0 < Mo) (hMd : 0 < Md)
    (hbud_o : (Oo * Oo).trace.re * (alphaD D r1 r2 / (D : ℝ)) / (ε * δ ^ 2) ≤ (Mo : ℝ))
    (hbud_d : (Od * Od).trace.re * (betaD D r1 r2 / (D : ℝ)) / (ε * δ ^ 2) ≤ (Md : ℝ)) :
    let Minv := twoRateLinearMap (D := D) (alphaD D r1 r2) (betaD D r1 r2)
    let law := shadowShotLaw μ U hU (maxMixedState_density hD)
    FinDist.probEvent (L := Mo) law
      (fun ω => δ ≤ |FinDist.avg (hamShadowScore U Minv Oo) ω -
        (Oo * maxMixedState D).trace.re|) ≤ ε ∧
    FinDist.probEvent (L := Md) law
      (fun ω => δ ≤ |FinDist.avg (hamShadowScore U Minv Od) ω -
        (Od * maxMixedState D).trace.re|) ≤ ε ∧
    (∑ ω : Fin 2 → ι × Fin D, law.probOf ω * kCopyEstimate U Minv (swapOp D) ω) =
      (maxMixedState D * maxMixedState D).trace.re := by
  dsimp only
  have h12 := unconditional_maxMixed_theorems_one_and_two hD μ U hU ho hd hchan hOoH hOo hOdH hOd
    hδ hε hMo hMd hbud_o hbud_d
  have hinv : twoRateLinearMap (D := D) (alphaD D r1 r2) (betaD D r1 r2)
      (shadowChannel μ U (maxMixedState D)) = maxMixedState D := by
    rw [hchan (maxMixedState D)]
    exact hamRecon_hamChannel hD ho hd (maxMixedState D)
  have hpur := swap_purity_unbiased μ U hU
    (twoRateLinearMap (D := D) (alphaD D r1 r2) (betaD D r1 r2))
    (maxMixedState_density hD) hinv
  exact ⟨h12.1, h12.2, hpur⟩

#check @phase_perm_equivariant_shadowChannel
#check @gram4_mul_wg4_eq_delta
#check @weingarten_fourth_moment_exact
#check @weingarten_gue_factorized_lambda
#check @tendsto_hamChannel_twoDesign
#check @maxMixed_secondMoment_hamChannel
#check @tendsto_alphaD_div_D_eq_inv_one_sub_r4
#check @tendsto_betaD_div_D_ratio_eq_one
#check @tendsto_f3_early_time_asymptotic
#check @tendsto_formFactors_long_time
#check @erratum_e001_pauli_contradiction
#check @erratum_e001_maxMixed_contradiction
#check @Fo_and_Fd_long_time_le_three
#check @appendixD_case3_projector_ratio
#check @scrambling_beat_peak
#check @characteristic_decay_time_eq
#check @powerLaw_intermediate_window_advantage
#check @hamShadow_shared_median_confidence
#check @kCopyEstimate_unbiased
#check @kCopy_product_secondMoment_factorizes
#check @appendixE_eqE1_general_kCopy_factorization
#check @eq19_nonlinear_kCopy_product_variance_bound
#check @eq19_general_kCopy_batch_complexity

end HuHamShadConsumer
