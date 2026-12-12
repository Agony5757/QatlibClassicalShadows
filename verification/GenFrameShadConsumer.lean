module

import QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
import QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
import QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
import Mathlib.Tactic.NormNum

open scoped BigOperators Classical InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples

-- 1. Hermitian orthonormal basis, finrank d², Appendix A/B/G superoperator trace & Loewner optimality.
example (d : ℕ) : Module.finrank ℝ (HermitianMat (Fin d) ℂ) = d ^ 2 :=
  finrank_hermitianMat d

example {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace) :
    canonFrame E (idHerm d) = (d : ℝ) • idHerm d ∧
    canonFrame E = (d : ℝ) • projId d + tracelessCanonFrame E := by
  have h := canonFrame_orthogonal_decomposition hd E htr
  exact ⟨h.1, h.2.1⟩

example {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : I → ℝ) (e : I → V) (hp : ∀ i, 0 < p i)
    (hic : ∀ x : V, (∀ i, ⟪e i, x⟫_ℝ = 0) → x = 0) (ρ O : V)
    (D : I → V) (hD : IsDualFrame e D) :
    ⟪O, mseMap p (weightedDual p e hp hic) ρ O⟫_ℝ ≤ ⟪O, mseMap p D ρ O⟫_ℝ :=
  (mseMap_optimal_loewner p e hp hic ρ).2.1 D hD O

-- 2. Appendix C repaired scalar-observable duality, Erratum e001, and Appendix H.3 toy IC-POVM.
example {J : Type} [Fintype J] {d : ℕ}
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (O : HermitianMat (Fin d) ℂ) (hO : O ≠ 0) (ohat : J → ℝ)
    (hunb : ∀ (ρ : Operator d) (hρ : IsDensityOperator ρ),
      (povmRecordLaw E ρ hρ).expect ohat = (O.mat * ρ).trace.re) :
    ∃ D : J → HermitianMat (Fin d) ℂ, IsDualFrame (effectVector E) D ∧ ∀ i, ohat i = ⟪O, D i⟫_ℝ :=
  scalar_unbiased_exists_dual_of_ne_zero E htr hic O hO ohat hunb

example :
    (∀ A : HermitianMat (Fin 1) ℂ, (∀ i, ⟪effectVector splitScalarPOVM i, A⟫_ℝ = 0) → A = 0) ∧
    ¬ (∃ G : Bool → HermitianMat (Fin 1) ℂ,
        ∀ i, zeroObservableScore i = ⟪G i, (0 : HermitianMat (Fin 1) ℂ)⟫_ℝ) := by
  have h := scalar_zero_observable_erratum_e001
  exact ⟨h.1, h.2.2.2⟩

example :
    (toyEffect 0 * toyDual 0).trace = 1 ∧
    (pauli1 (true, false) * toyDual 0).trace = 5 := by
  have h := appendixH_toy_icpovm_verification
  exact ⟨by simpa using h.2.1 0 0, h.2.2.1.1⟩

-- 3. Appendix D: Choi/2-design biconditional, tight rank-1 closed form, general POVM bounds & MSE lower bound.
example :
    IsWeighted3Design qubitMUBRankOneDecomp ∧
    IsWeighted2Design qubitMUBRankOneDecomp ∧
    IsTightCanonFrame qubitMUBPOVM := by
  have h := qubitMUB_isWeighted3Design_and_tight
  exact ⟨h.1, weighted3Design_isWeighted2Design qubitMUBRankOneDecomp h.1, h.2.1⟩

example {J : Type} [Fintype J] {d : ℕ} (hd : 2 ≤ d)
    (E : FinitePOVM J d) (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin d) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0) :
    (d : ℝ) ^ 2 + (d : ℝ) - 1 ≤
      LinearMap.trace ℝ (HermitianMat (Fin d) ℂ)
        (weightedFrameInverse (fun i => (effectVector E i).trace / (d : ℝ)) (effectVector E)
          (fun i => div_pos (htr i) (by exact_mod_cast (by omega : 0 < d))) hic).toLinearMap :=
  (canonFrame_inv_trace_lower_bound hd E htr hic).2.2.2.2

example {J : Type} [Fintype J] (E : FinitePOVM J 2)
    (htr : ∀ i, 0 < (effectVector E i).trace)
    (hic : ∀ x : HermitianMat (Fin 2) ℂ, (∀ i, ⟪effectVector E i, x⟫_ℝ = 0) → x = 0)
    (D : J → HermitianMat (Fin 2) ℂ) (hD : IsDualFrame (effectVector E) D)
    (ρ : HermitianMat (Fin 2) ℂ) (hρ_tr : ρ.trace = 1) :
    (2 : ℝ) ^ 2 + 2 - 1 - ‖ρ‖ ^ 2 ≤
      ∑ g : Clifford1, clifford1Dist.prob g *
        stateMSE (fun i => ⟪effectVector E i, conjHerm (clifford1Op g) ρ⟫_ℝ) D
          (conjHerm (clifford1Op g) ρ) :=
  (isospectral_stateMSE_lower_bound (by norm_num) E htr hic D hD
    clifford1Dist clifford1Op clifford1_isUnitary2Design ρ hρ_tr).2.2

-- 4. §IV & Appendices E-F: moment bound λ₁ ≤ λ₁*, tight rank-1 exact scaling, doubly-averaged ratio.
example {m : ℕ} (hm : 2 ≤ m) (lam : Fin m → ℝ) (k0 : Fin m) (hmin : ∀ k, lam k0 ≤ lam k) :
    let a : ℝ := ∑ k, lam k
    let b : ℝ := ∑ k, lam k ^ 2
    lam k0 ≤ a / (m : ℝ) -
      Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * b - a ^ 2)) / ((m : ℝ) * ((m : ℝ) - 1)) :=
  (min_eigenvalue_upper_bound_moments hm lam k0 hmin).2

example (ρ O : HermitianMat (Fin 2) ℂ) (hρ_tr : ρ.trace = 1) (hO_tr : O.trace = 1)
    (hO_n : ‖O‖ ^ 2 = 1) (hPlo : 1 / 2 ≤ ‖ρ‖ ^ 2) (hPhi : ‖ρ‖ ^ 2 ≤ 1) :
    let htight := qubitMUB_isWeighted3Design_and_tight.2.1
    let hic := (tightRankOne_canonical_closed_form (by norm_num) qubitMUBRankOneDecomp htight).1
    let p_can : Fin 6 → ℝ := fun i => (effectVector qubitMUBPOVM i).trace / 2
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (qubitMUBRankOneDecomp.effect_trace_pos i) (by norm_num)
    let D_can := weightedDual p_can (effectVector qubitMUBPOVM) hp hic
    let varP := ∑ g : Clifford1, clifford1Dist.prob g *
      obsVariance qubitMUBPOVM D_can (conjHerm (clifford1Op g) ρ) O
    2 / 3 ≤ varP ∧ varP ≤ 1 :=
  ((tightRankOne_isospectral_obs_variance (by norm_num) qubitMUBRankOneDecomp
    qubitMUB_isWeighted3Design_and_tight.2.1 clifford1Dist clifford1Op clifford1_isUnitary2Design
    ρ O hρ_tr).2.1 hO_tr hO_n).2 hPlo hPhi

-- 5. §V & §VI: Covariant Clifford-24 HKP equivalence, 3-design worst-case variance ≤ 3 Tr(O²),
--    and dimension-independent simultaneous multi-observable fresh-copy complexity.
example :
    canonFrame (covariantPOVM clifford1Dist clifford1Op clifford1Op_unitary) =
      (2 : ℝ) • hkpChannel clifford1Dist clifford1Op ∧
    IsWeighted3Design (covariantRankOneDecomp clifford1Dist clifford1Op clifford1Op_unitary
      (fun _ => by norm_num [clifford1Dist])) :=
  ⟨covariant_canonFrame_eq_smul_hkpChannel (by norm_num) clifford1Dist clifford1Op
    clifford1Op_unitary (fun _ => by norm_num [clifford1Dist]),
   clifford1_covariant_isWeighted3Design⟩

example (ρ : Operator 2) (hρ : IsDensityOperator ρ) (O : HermitianMat (Fin 2) ℂ)
    (hO_tr : O.trace = 0) :
    let h3 := qubitMUB_isWeighted3Design_and_tight.1
    let h2d := weighted3Design_isWeighted2Design qubitMUBRankOneDecomp h3
    let htight := (tightRankOne_iff_weighted2Design (by norm_num) qubitMUBRankOneDecomp).mpr h2d
    let hic := (tightRankOne_canonical_closed_form (by norm_num) qubitMUBRankOneDecomp htight).1
    let p_can : Fin 6 → ℝ := fun i => (effectVector qubitMUBPOVM i).trace / 2
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (qubitMUBRankOneDecomp.effect_trace_pos i) (by norm_num)
    let D_can := weightedDual p_can (effectVector qubitMUBPOVM) hp hic
    obsVariance qubitMUBPOVM D_can (densityHerm ρ hρ) O ≤ 3 * ‖O‖ ^ 2 :=
  (weighted3Design_worst_case_variance_bound (by norm_num) qubitMUBRankOneDecomp
    qubitMUB_isWeighted3Design_and_tight.1 hρ O hO_tr).2

example {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Operator 2) (hρ : IsDensityOperator ρ)
    (Os : Z → HermitianMat (Fin 2) ℂ) (hO_tr : ∀ z, (Os z).trace = 0)
    {B ε δ : ℝ} (hB : ∀ z, ‖Os z‖ ^ 2 ≤ B) (hε : 0 < ε) (hδ : 0 < δ) :
    let h3 := qubitMUB_isWeighted3Design_and_tight.1
    let h2d := weighted3Design_isWeighted2Design qubitMUBRankOneDecomp h3
    let htight := (tightRankOne_iff_weighted2Design (by norm_num) qubitMUBRankOneDecomp).mpr h2d
    let hic := (tightRankOne_canonical_closed_form (by norm_num) qubitMUBRankOneDecomp htight).1
    let p_can : Fin 6 → ℝ := fun i => (effectVector qubitMUBPOVM i).trace / 2
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (qubitMUBRankOneDecomp.effect_trace_pos i) (by norm_num)
    let D_can := weightedDual p_can (effectVector qubitMUBPOVM) hp hic
    let m := medianBlockSize (3 * B) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (fun i => ⟪Os z, D_can i⟫_ℝ) r m record -
          ⟪Os z, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw qubitMUBPOVM ρ hρ) r m).prob record) ≤ δ :=
  weighted3Design_dim_independent_sample_complexity (by norm_num) qubitMUBRankOneDecomp
    qubitMUB_isWeighted3Design_and_tight.1 hρ Os hO_tr hB hε hδ

example (M : ℕ) :
    covariantAncillas = 0 ∧ qubitMUBOutcomes = 2 * qubitMUBSettings ∧
    clifford1CovariantOutcomes = Fintype.card (Clifford1 × Fin 2) := by
  have h := covariant_resource_ledger M (le_refl (1 : ℝ)) (ε := 1) (δ := 1)
  exact ⟨h.1, h.2.1, h.2.2.2.2.1⟩
