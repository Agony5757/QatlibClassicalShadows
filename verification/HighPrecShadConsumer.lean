module

import QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows
import QatlibClassicalShadows.Papers.HighPrecShad24.SplittingAndMainTheorem
import QatlibClassicalShadows.Papers.HighPrecShad24.RandomProjectionReduction
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows
open QatlibClassicalShadows.Papers.HighPrecShad24.SplittingAndMainTheorem
open QatlibClassicalShadows.Papers.HighPrecShad24.RandomProjectionReduction

namespace HighPrecShadConsumer

/-! ## 1. Balanced shadows layer: Claim B.1 (Clifford instance), Keyl's estimator, Algorithm 1,
the C.6 constant audit and the `O(1/ε²)` copy bound (`arXiv:2407.13874v1`, Appendices B–C). -/

/-- Consumer invocation of the balanced-state layer on the single-qubit Clifford instance,
a three-level Keyl estimator of 4 copies, and Algorithm 1 on `d = 10` (Claim B.1, Lemma B.4,
Algorithm 1, Theorem C.6). -/
theorem consumer_balanced_layer (X Y : Operator 2) (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hYtr : Y.trace = 0) (lam : Fin 3 → ℕ) (hsum : ∑ i, lam i = 4) {U : Operator 3}
    (hU : Uᴴ * U = 1) (D : Fin 5 → Operator 10) (htr : ∀ j, (D j).trace = 1) {ε : ℝ}
    (hε : 0 < ε) (hε_hi : ε ≤ 1 / (10 : ℝ) ^ 12) {m : ℕ}
    (hm_le : (m : ℝ) ≤ (10 ^ 7 : ℝ) / (ε ^ 2 * (10 : ℝ) ^ 2) + 1) :
    clifford1Dist.expect (fun g => (hsInnerRe ((clifford1Op g)ᴴ * Y * clifford1Op g) X) ^ 2) =
        (1 / 3) * (frobNormSq X - X.trace.re ^ 2 / 2) * frobNormSq Y ∧
      (keylEstimator 4 lam U)ᴴ = keylEstimator 4 lam U ∧ (keylEstimator 4 lam U).trace = 1 ∧
      (alg1Estimator 1 (1 / 100) D).trace = 0 ∧
      ((m * 1 : ℕ) : ℝ) ≤ (100001 : ℝ) / ε ^ 2 :=
  ⟨claim_B1_clifford1_instance hX hY hYtr,
    (keylEstimator_properties (by norm_num) lam hsum hU).1,
    (keylEstimator_properties (by norm_num) lam hsum hU).2.1,
    alg1Estimator_trace_zero (by norm_num) (by norm_num) 1 (1 / 100) D htr,
    theorem_C6_total_copies_O_inv_eps_sq (by norm_num) hε hε_hi (by norm_num) hm_le⟩

/-- Consumer restatement of the machine-checked audit of the explicit constants in the proof of
Theorem C.6 (p. 13–15): the tracked variance constant is `8·4·16 = 512`, which exceeds the
budget `1/10` at `t = d²/100` under the printed threshold `‖E‖_F ≤ √ε/d²` (`512/1000 > 1/10`)
but fits under the threshold `√ε/d^5` delivered by Theorem D.6 (`512/10000 < 9/100`), together
with the two Chebyshev threshold comparisons for `m = 10^7/(ε²d²)` (Theorem C.6). -/
theorem consumer_erratum_C6_constant_audit :
    (8 : ℝ) * 4 * 16 = 512 ∧
    (512 : ℝ) / 1000 > (1 / 10 : ℝ) ∧
    (512 : ℝ) / 10000 < (9 / 100 : ℝ) ∧
    (16 : ℝ) * (10 : ℝ) ^ 10 * ((10 : ℝ) ^ 2 / 100) ^ 3 * (1 / (10 : ℝ) ^ 2) ^ 4 > 1 / (100 * 10) ∧
    (16 : ℝ) * (10 : ℝ) ^ 10 * ((10 : ℝ) ^ 2 / 100) ^ 3 * (1 / (10 : ℝ) ^ 5) ^ 4 < 1 / (10000 * 10) :=
  erratum_C6_explicit_constant_audit

/-! ## 2. Splitting layer: the displayed `2 × 2` instance, Claim D.3, Claim D.4 and
Theorem D.6 (Appendix D, p. 15–17). -/

/-- Consumer invocation of the splitting layer on the displayed `Split_{2,1}` instance:
Definition D.1 (`splitDim = 6`, the `6 × 6` matrix on p. 15), Claim D.3 (norm, duality),
Claim D.4 (Kraus decomposition and trace preservation), Theorem D.6 error decomposition. -/
theorem consumer_splitting_layer (a11 a12 a21 a22 : ℂ) (M N : Operator 2) {ε : ℝ}
    (O ρ ρ' : Operator 2) (Ê : Matrix (SplitIndex 2 b21) (SplitIndex 2 b21) ℂ)
    (hbal : |hsInnerReIdx (dsplitOp b21 O)
        (rebalancedState b21 (recenteredSigma b21 6 ρ') ρ -
          Complex.ofReal (1 / (6 : ℝ)) • (1 : Matrix (SplitIndex 2 b21) (SplitIndex 2 b21) ℂ)) -
        hsInnerReIdx (dsplitOp b21 O) Ê| ≤ 4 * ε * frobNorm O) :
    splitDim b21 = 6 ∧
      (∀ i j : Fin 6, splitOp b21 (m21 a11 a12 a21 a22) (enum21 i) (enum21 j) =
        split21Expected a11 a12 a21 a22 i j) ∧
      frobNormSqIdx (splitOp b21 M) ≤ frobNormSq M ∧
      hsInnerIdx (splitOp b21 M) (dsplitOp b21 N) = hsInner M N ∧
      splitOp b21 M =
        ∑ t : Fin 2 → Bool, krausSplit b21 (by intro j; fin_cases j <;> simp [b21]) t * M *
          (krausSplit b21 (by intro j; fin_cases j <;> simp [b21]) t)ᴴ ∧
      (∑ t : Fin 2 → Bool,
        (krausSplit b21 (by intro j; fin_cases j <;> simp [b21]) t)ᴴ *
          krausSplit b21 (by intro j; fin_cases j <;> simp [b21]) t) = 1 ∧
      |hsInnerRe O ρ - d6Estimate b21 O ρ' Ê| ≤ 16 * ε * frobNorm O ∧
      hsInnerRe O ρ - d6Estimate b21 O ρ' Ê =
        4 * (hsInnerReIdx (dsplitOp b21 O)
              (rebalancedState b21 (recenteredSigma b21 6 ρ') ρ -
                Complex.ofReal (1 / (6 : ℝ)) • (1 : Matrix (SplitIndex 2 b21) (SplitIndex 2 b21) ℂ)) -
            hsInnerReIdx (dsplitOp b21 O) Ê) :=
  ⟨by norm_num [splitDim, b21], splitOp_two_by_two a11 a12 a21 a22,
    claim_D3_split_frobNormSq_le b21 M, claim_D3_dual_pairing b21 M N,
    claim_D4_split_eq_sum_kraus b21 (by intro j; fin_cases j <;> simp [b21]) M,
    krausSplit_tp b21 (by intro j; fin_cases j <;> simp [b21]),
    theorem_D6_error_decomposition b21 6 ρ ρ' O ε Ê hbal,
    theorem_D6_estimate_identity b21 6 ρ ρ' O Ê⟩

/-! ## 3. Theorem 2.1: median amplification, resource bounds and asymptotic comparisons. -/

/-- Consumer invocation of Theorem 2.1 on the `Split_{2,1}` instance: the median of
`c ≥ 8 log(1/δ)` repetitions of `τ = ⟨O, ρ'⟩ + 4⟨DSplit(O), Ê⟩` deviates from `⟨O, ρ⟩` by
`16 ε ‖O‖_F` with probability at most `δ`. -/
theorem consumer_theorem_2_1 {Ω : Type} [Fintype Ω] [DecidableEq Ω] {c : ℕ} (hc0 : 0 < c)
    (ρ ρ' O : Operator 2) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hcount : 8 * Real.log (1 / δ) ≤ c) (p : FinDist Ω)
    (Ehat : Ω → Matrix (SplitIndex 2 b21) (SplitIndex 2 b21) ℂ)
    (hrep : ∑ ω ∈ Finset.univ.filter (fun ω =>
        (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b21 O) / Real.sqrt 6 ≤
          |hsInnerReIdx (dsplitOp b21 O)
              (rebalancedState b21 (recenteredSigma b21 6 ρ') ρ -
                Complex.ofReal (1 / (6 : ℝ)) • (1 : Matrix (SplitIndex 2 b21) (SplitIndex 2 b21) ℂ)) -
            hsInnerReIdx (dsplitOp b21 O) (Ehat ω)|),
        p.prob ω ≤ 1 / 10) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
        16 * ε * frobNorm O <
          |medianRepetition p (fun x => d6Estimate b21 O ρ' (Ehat x)) ω - hsInnerRe O ρ|),
      p.probOf ω) ≤ δ :=
  theorem_2_1_high_precision_shadows (k := 6) b21 (by norm_num [splitDim, b21]) (by norm_num) hc0
    ρ ρ' O hε hδ hcount p Ehat hrep

/-- Consumer invocation of Theorem 2.1 multi-observable union bound, total copy budget, Theorem D.6
storage bound, and the asymptotic comparisons against prior shadow tomography and classical shadows
(`arXiv:2407.13874v1`, pp. 3–6, 16). -/
theorem consumer_theorem_2_1_resources_and_asymptotics {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {c r m t : ℕ} (hc0 : 0 < c) (hr : 0 < r) (ρ ρ' : Operator 2) (O : Fin r → Operator 2)
    {ε δ : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ 1 / (10 : ℝ) ^ 12) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcount_r : 8 * Real.log (r / δ) ≤ c) (hclo : (c : ℝ) ≤ 8 * Real.log (1 / δ) + 1)
    (ht_eq : (t : ℝ) = (10 : ℝ) ^ 2 / 100)
    (hm_le : (m : ℝ) ≤ 10 ^ 7 / (ε ^ 2 * (10 : ℝ) ^ 2) + 1)
    (p : FinDist Ω) (Ehat : Ω → Matrix (SplitIndex 2 b21) (SplitIndex 2 b21) ℂ)
    (hrep : ∀ i, ∑ ω ∈ Finset.univ.filter (fun ω =>
        (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b21 (O i)) / Real.sqrt 6 ≤
          |hsInnerReIdx (dsplitOp b21 (O i))
              (rebalancedState b21 (recenteredSigma b21 6 ρ') ρ -
                Complex.ofReal (1 / (6 : ℝ)) • (1 : Matrix (SplitIndex 2 b21) (SplitIndex 2 b21) ℂ)) -
            hsInnerReIdx (dsplitOp b21 (O i)) (Ehat ω)|),
        p.prob ω ≤ 1 / 10) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
        ∃ i, 16 * ε * frobNorm (O i) <
          |medianRepetition p (fun x => d6Estimate b21 (O i) ρ' (Ehat x)) ω - hsInnerRe (O i) ρ|),
      p.probOf ω) ≤ δ ∧
      ((c * (m * t) : ℕ) : ℝ) ≤ (8 * Real.log (1 / δ) + 1) * 100001 / ε ^ 2 ∧
      (c : ℝ) * (6 : ℝ) ^ 2 + (2 : ℝ) ^ 2 + 2 ≤ 146 * (Real.log (1 / δ) + 1) * (2 : ℝ) ^ 2 ∧
      Filter.Tendsto (fun x : ℝ =>
        (Real.log 4 ^ 2 * Real.log 10 * x ^ 4) / (100001 * Real.log (4 / (1 / 10 : ℝ)) * x ^ 2))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x : ℝ =>
        (x * Real.log 4 / ε ^ 2) / (100001 * Real.log (4 / (1 / 10 : ℝ)) / ε ^ 2))
        Filter.atTop Filter.atTop :=
  ⟨theorem_2_1_many_observables (k := 6) b21 (by norm_num [splitDim, b21]) (by norm_num) hc0 hr
      ρ ρ' O hε hδ0 hcount_r p Ehat hrep,
    theorem_2_1_total_copies (d := 10) (by norm_num) hε hε_hi ht_eq hm_le hclo,
    theorem_D6_storage_bound (d := 2) (k := 6) (by norm_num) (by norm_num) hδ0 hδ1 hclo,
    prior_tomography_bound_ratio_tendsto (A := 100001) (d := 10) (m := 4) (δ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prior_classical_shadows_bound_ratio_tendsto (A := 100001) (ε := ε) (m := 4) (δ := 1 / 10)
      (by norm_num) hε.ne' (by norm_num) (by norm_num) (by norm_num)⟩

/-! ## 4. Random projection layer: the block channel, the post-selected state, Theorem E.7,
Claim E.2 / Corollary E.4, and Theorem 2.2 (Appendix E). -/

/-- Consumer invocation of the block channel and the post-selected state: block entries,
Kraus form, trace preservation, complete positivity, unit trace, positive semidefiniteness and
reality of the kept mass (Section E.1, Definition E.1, Claim E.6). -/
theorem consumer_block_channel {d k m : ℕ} (R : Operator d) (c : ℝ) (hc : 0 ≤ c)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (M ρ : Operator d) (hM : M.PosSemidef)
    (hρ : ρ.PosSemidef) (hρH : ρᴴ = ρ) {α : ℝ} (hα : 0 < α)
    (hαm : keptMass ρ V = Complex.ofReal α) (hR : Rᴴ * R = yMatrix c V) (i : Fin d)
    (j : Fin k) :
    projChannel R c V M (Sum.inl i) (Sum.inl i) = (R * M * Rᴴ) i i ∧
      projChannel R c V M (Sum.inl i) (Sum.inr j) = 0 ∧
      projChannel R c V M (Sum.inr j) (Sum.inl i) = 0 ∧
      projChannel R c V M (Sum.inr j) (Sum.inr j) =
        Complex.ofReal c * ((V j)ᴴ * M * V j).trace ∧
      ((projKrausTop k R)ᴴ * projKrausTop k R +
        ∑ l : Fin m, (projKrausBottom c V l)ᴴ * projKrausBottom c V l = 1) ∧
      (projChannel R c V M).PosSemidef ∧
      keptMass ρ V = ((∑ i, V i * (V i)ᴴ) * ρ).trace ∧
      keptMass ρ V = Complex.ofReal (keptMass ρ V).re ∧
      (keptState ρ V).trace = 1 ∧
      (keptState ρ V).PosSemidef ∧
      hsInnerReIdx (keptState ρ V) (projMatrix (M + ρ) V) =
        α⁻¹ * hsInnerReIdx (projMatrix ρ V) (projMatrix (M + ρ) V) :=
  ⟨projChannel_apply_inl_inl R c V M i i, projChannel_apply_inl_inr R c V M i j,
    projChannel_apply_inr_inl R c V M j i, projChannel_apply_inr_inr R c V M j j hc,
    projChannel_trace_preserving R c V hc hR, projChannel_posSemidef R c V hM,
    keptMass_eq_trace ρ V, keptMass_eq_ofReal hρH V, keptState_trace ρ V hα hαm,
    keptState_posSemidef hρ V hα hαm,
    hsInnerReIdx_projMatrix_keptState ρ (M + ρ) V hαm⟩

/-- Consumer invocation of Theorem E.7 and Theorem 2.2: the `β`-step, the `ε`-accurate estimate
`τ = (5 d β/(k−1)) τ'`, and the parameter arithmetic of the medium-accuracy regime. -/
theorem consumer_theorem_E7_and_2_2 {d k m : ℕ} (ρ O : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (hk : 6 ≤ k) (hd : 0 < d) {α β ε τ' : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0.1 ≤ α) (hαm : keptMass ρ V = Complex.ofReal α)
    (hβ1 : β ≤ 1) (hβc : |β - 0.1 * α| ≤ 0.001 * ε)
    (hτ' : |τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)| ≤ 0.1 * ε * (k : ℝ) / (d : ℝ))
    (hγ : |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ V) (projMatrix O V))| ≤ 0.2 * ε)
    (hρO : |hsInnerRe O ρ| ≤ 1) (hk' : 100 * Real.sqrt (d : ℝ) / ε ≤ (k : ℝ)) :
    |10 * β / α - 1| ≤ 0.1 * ε ∧
      |reducedEstimate d k β τ' - hsInnerRe O ρ| ≤ ε ∧
      10 / Real.sqrt (d : ℝ) ≤ 0.1 * ε * (k : ℝ) / (d : ℝ) ∧
      (100 / Real.sqrt (d : ℝ) ≤ ε → 100 * Real.sqrt (d : ℝ) / ε ≤ (d : ℝ)) :=
  ⟨keptFraction_bias hα hε hβc,
    theorem_2_2_estimate_accuracy ρ O V hk hd hε hε1 hα hαm hβ1 hβc hτ' hγ hρO,
    theorem_2_2_inner_accuracy hd hε hk',
    fun hreg => theorem_2_2_reduced_dimension hd hε hreg⟩

/-- Consumer restatement of the failure budget of Theorem E.7 (p. 21): the five failure events
(two matrix-concentration events of Claim E.5, the kept-fraction concentration, the
`0.2ε`-deviation of Corollary E.4, and the inner solver) sum to at most `1/3`. -/
theorem consumer_E7_failure_budget : (0.01 + 0.01 + 0.01 + 0.1 + 0.1 : ℝ) ≤ 1 / 3 :=
  theorem_E7_failure_budget

/-- Consumer invocation of the conditional Claim E.2 and Corollary E.4: unbiasedness from the
per-pair second moment, the `1/10` tail for `k ≥ 100 √d / ε`, and the general Chebyshev bound. -/
theorem consumer_claim_E2_and_corollary_E4 {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d k m : ℕ}
    (p : FinDist Ω) (M N : Operator d) (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (hk : 100 * Real.sqrt (d : ℝ) / ε ≤ (k : ℝ))
    (hpair : ∀ i j : Fin k, i ≠ j →
      p.expect (fun ω => (star (((V ω i)ᴴ * M * V ω j).trace) *
        ((V ω i)ᴴ * N * V ω j).trace).re) = (m : ℝ) / (d : ℝ) ^ 2 * hsInnerRe M N)
    (hmean : p.expect (fun ω => scaledProjPairing M N (V ω)) = hsInnerRe M N)
    (hvar : p.variance (fun ω => scaledProjPairing M N (V ω)) ≤ 20 * (d : ℝ) / (k : ℝ) ^ 2)
    {γ : ℝ} (hγ : 0 < γ) :
    p.expect (fun ω => hsInnerReIdx (projMatrix M (V ω)) (projMatrix N (V ω))) =
        ((k : ℝ) * ((k : ℝ) - 1) * m / (d : ℝ) ^ 2) * hsInnerRe M N ∧
      (∑ ω ∈ Finset.univ.filter
          (fun ω => γ ≤ |scaledProjPairing M N (V ω) - hsInnerRe M N|),
        p.prob ω) ≤ 20 * (d : ℝ) / ((k : ℝ) ^ 2 * γ ^ 2) ∧
      (∑ ω ∈ Finset.univ.filter
          (fun ω => 0.2 * ε ≤ |scaledProjPairing M N (V ω) - hsInnerRe M N|),
        p.prob ω) ≤ 1 / 10 :=
    ⟨claim_E2_of_pair_moments p V hpair, corollary_E4 p M N V hmean hvar hγ,
      corollary_E4_tail p M N V hmean hvar hd hε hk⟩

/-- Consumer invocation of Claim E.2 directly from uncorrelated zero-covariance entries and
independent sheets, without assuming the per-pair moment identity. -/
theorem consumer_claim_E2_from_uncorrelated {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d k m : ℕ}
    (p : FinDist Ω) (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ) (M N : Operator d)
    (hsec : ∀ (i : Fin k) (a : Fin d) (b : Fin m),
      expectC p (fun ω => V ω i a b * star (V ω i a b)) = ((1 / (d : ℝ) : ℝ) : ℂ))
    (hunc : ∀ (i : Fin k) (a a' : Fin d) (b b' : Fin m), (a, b) ≠ (a', b') →
      expectC p (fun ω => V ω i a b * star (V ω i a' b')) = 0)
    (hindep : ∀ (i j : Fin k), i ≠ j → ∀ (a a' c c' : Fin d) (b b' e e' : Fin m),
      expectC p (fun ω => (V ω i a b * star (V ω i a' b')) * (V ω j c e * star (V ω j c' e'))) =
        expectC p (fun ω => V ω i a b * star (V ω i a' b')) *
          expectC p (fun ω => V ω j c e * star (V ω j c' e'))) :
    p.expect (fun ω => hsInnerReIdx (projMatrix M (V ω)) (projMatrix N (V ω))) =
      ((k : ℝ) * ((k : ℝ) - 1) * m / (d : ℝ) ^ 2) * hsInnerRe M N :=
  claim_E2_of_uncorrelated_entries p V hsec hunc hindep

/-- Consumer invocation of the assembled Theorem E.7: five-event failure budget (`≤ 1/4`), median
amplification to failure `≤ δ`, kept-fraction lower bound `β ≥ 9/1000`, and per-run/total copy
budgets. -/
theorem consumer_theorem_E7_assembled {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {d k m c : ℕ} (ρ O : Operator d) (hρH : ρᴴ = ρ) (hk : 6 ≤ k) (hd : 0 < d) (hc0 : 0 < c)
    (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ) (β τ' : Ω → ℝ)
    {ε δ f C α β₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hρO : |hsInnerRe O ρ| ≤ 1) (hδ : 0 < δ)
    (hcount : 8 * Real.log (1 / δ) ≤ c) (hclo : (c : ℝ) ≤ 8 * Real.log (1 / δ) + 1)
    (hf : 0 ≤ f) (hC : 0 ≤ C) (hα : 0.1 ≤ α) (hβc : |β₀ - 0.1 * α| ≤ 0.001 * ε)
    (Conc Frac Inner Pair Opok : Ω → Prop)
    [DecidablePred Conc] [DecidablePred Frac] [DecidablePred Inner] [DecidablePred Pair]
    [DecidablePred Opok]
    (hConc : ∀ ω, Conc ω → 0.1 ≤ (keptMass ρ (V ω)).re)
    (hFrac : ∀ ω, Frac ω → |β ω - 0.1 * (keptMass ρ (V ω)).re| ≤ 0.001 * ε)
    (hβ0 : ∀ ω, 0 ≤ β ω) (hβ1 : ∀ ω, β ω ≤ 1)
    (hInner : ∀ ω, Inner ω →
      |τ' ω - hsInnerReIdx (keptState ρ (V ω)) (projMatrix O (V ω))| ≤ 0.1 * ε * (k : ℝ) / (d : ℝ))
    (hPair : ∀ ω, Pair ω →
      |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ (V ω)) (projMatrix O (V ω)))| ≤ 0.2 * ε)
    (p : FinDist Ω)
    (hConcP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Conc ω), p.prob ω ≤ 0.01)
    (hFracP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Frac ω), p.prob ω ≤ 0.01)
    (hInnerP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Inner ω), p.prob ω ≤ 0.1)
    (hPairP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Pair ω), p.prob ω ≤ 0.1)
    (hOpokP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Opok ω), p.prob ω ≤ 0.01) :
    (0.01 + 0.01 + 0.01 + 0.1 + 0.1 : ℝ) ≤ 1 / 4 ∧
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
          ε < |medianRepetition p (fun ω => reducedEstimate d k (β ω) (τ' ω)) ω - hsInnerRe O ρ|),
        p.probOf ω) ≤ δ ∧
      9 / 1000 ≤ β₀ ∧
      f ≤ (9 / 1000 : ℝ) * ((1000 / 9) * f + C / ε ^ 2) ∧
      ((c : ℝ) * ((1000 / 9 : ℝ) * f + C / ε ^ 2)) ≤
        (8 * Real.log (1 / δ) + 1) * ((1000 / 9) * f + C / ε ^ 2) :=
  ⟨theorem_E7_failure_budget_quarter,
    theorem_E7_median_failure ρ O hρH hk hd hc0 V β τ' hε hε1 hρO hδ hcount
      Conc Frac Inner Pair Opok hConc hFrac hβ0 hβ1 hInner hPair p
      hConcP hFracP hInnerP hPairP hOpokP,
    keptFraction_lower hα hβc hε1,
    (theorem_E7_run_copies hf hC hε).1,
    theorem_E7_total_copies hf hC hε hclo⟩

end HighPrecShadConsumer
