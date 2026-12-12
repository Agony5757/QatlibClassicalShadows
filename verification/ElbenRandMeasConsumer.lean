module

import QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
import QatlibClassicalShadows.Papers.ElbenRandMeas19.BlochAndTomography
import QatlibClassicalShadows.Papers.ElbenRandMeas19.HigherMomentsAndError
import Mathlib.Tactic.NormNum

open scoped BigOperators Classical Kronecker Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.ElbenRandMeas19.MainResults
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
open QatlibClassicalShadows.Papers.ElbenRandMeas19.BlochAndTomography
open QatlibClassicalShadows.Papers.ElbenRandMeas19.HigherMomentsAndError

-- 1. §II Eqs. (1)-(3) & §III.A-D Eqs. (14)-(30): 2-design -> HasProjectiveMoment & Clifford24 witness.
example : renyi2 (maxMixed 2) = 1 ∧ renyiK 2 (maxMixed 2) = renyi2 (maxMixed 2) := by
  refine ⟨?_, renyiK_two_eq_renyi2 (maxMixed 2)⟩
  have h := renyi2_maximally_mixed (by norm_num : 0 < 2)
  simpa [maxMixed] using h

example (b : Fin 2) :
    HasProjectiveMoment clifford1Dist (fun g => ensembleProjector clifford1Op (g, b)) :=
  clifford1_hasProjectiveMoment b

example {n D : ℕ} (e : Fin D ≃ (Fin n → Fin 2)) (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (sharedSettingPair (independentSampleLaw (fun _ : Fin n => clifford1Dist))
      (rotatedBornLaw (localUnitary e (fun _ => clifford1Op))
        (local_unitary_valid e (fun _ => clifford1Op)
          (fun _ g => unitary_mem_unitaryGroup (clifford1Op g) (clifford1Op_unitary g))) ρ hρ)
      (rotatedBornLaw (localUnitary e (fun _ => clifford1Op))
        (local_unitary_valid e (fun _ => clifford1Op)
          (fun _ g => unitary_mem_unitaryGroup (clifford1Op g) (clifford1Op_unitary g))) ρ hρ)).expect
      (fun t => (2 : ℝ) ^ n * (-(2 : ℝ)) ^ (-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) =
      (ρ ^ 2).trace.re :=
  clifford1_local_qubit_purity e ρ hρ

example (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    backTwirl2 clifford1Dist clifford1Op (backTwirl2 clifford1Dist clifford1Op M) =
      backTwirl2 clifford1Dist clifford1Op M :=
  backTwirl2_idempotent (by norm_num : 2 ≤ Fintype.card (Fin 2))
    clifford1Dist clifford1Op clifford1_isUnitary2Design M

example {I : Type} [Fintype I] [DecidableEq I] :
    localTwirl2 (fun _ : I => clifford1Dist) (fun _ : I => clifford1Op)
      (productTwoCopy (fun _ : I => diagLocalKernelOp 2)) =
    swapOp (I → Fin 2) :=
  localDiagKernelOp_twirl_eq_swap (by norm_num : 2 ≤ 2)
    (fun _ => clifford1Dist) (fun _ => clifford1Op) (fun _ => clifford1_isUnitary2Design)

-- 2. §II.B.1-2 Eqs. (6)-(13): 1-qubit & 2-qubit Bloch moment recovery under concrete 24-element Clifford1.
example (ρ : Operator 2) (hρ : ρᴴ = ρ) (htr : ρ.trace = 1) :
    (∑ g : Clifford1, clifford1Dist.prob g * rotZ1 (clifford1Op g) ρ) = 0 ∧
    (∑ g : Clifford1, clifford1Dist.prob g * (rotZ1 (clifford1Op g) ρ) ^ 2) = blochNormSq ρ / 3 ∧
    (ρ * ρ).trace.re = (1 / 2 : ℝ) * (1 + 3 * ∑ g : Clifford1, clifford1Dist.prob g * (rotZ1 (clifford1Op g) ρ) ^ 2) := by
  have h := qubit_rotZ_moments clifford1Dist clifford1Op clifford1_isUnitary2Design ρ hρ htr
  exact ⟨h.1, h.2.1, h.2.2.1⟩

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : ρᴴ = ρ) (htr : ρ.trace = 1) :
    (ρ * ρ).trace.re = (1 / 4 : ℝ) * (1 +
      3 * (∑ g₁ : Clifford1, ∑ g₂ : Clifford1,
            clifford1Dist.prob g₁ * clifford1Dist.prob g₂ *
              (rotZ2_1 (clifford1Op g₁) (clifford1Op g₂) ρ) ^ 2) +
      3 * (∑ g₁ : Clifford1, ∑ g₂ : Clifford1,
            clifford1Dist.prob g₁ * clifford1Dist.prob g₂ *
              (rotZ2_2 (clifford1Op g₁) (clifford1Op g₂) ρ) ^ 2) +
      9 * (∑ g₁ : Clifford1, ∑ g₂ : Clifford1,
            clifford1Dist.prob g₁ * clifford1Dist.prob g₂ *
              (rotZ2_12 (clifford1Op g₁) (clifford1Op g₂) ρ) ^ 2)) :=
  (twoQubit_local_2design_moments clifford1Dist clifford1Op clifford1_isUnitary2Design
    clifford1Dist clifford1Op clifford1_isUnitary2Design ρ hρ htr).2.2.2

-- 3. §V Eqs. (35)-(37) global/local state tomography & §IV.C Loschmidt echo.
example (ρ : Operator 2) (htr : ρ.trace = 1) :
    ((2 : ℂ) + 1) • (∑ g : Clifford1, ∑ b : Fin 2,
        ((clifford1Dist.prob g : ℂ) * (ρ * ensembleProjector clifford1Op (g, b)).trace) •
          ensembleProjector clifford1Op (g, b)) - 1 = ρ :=
  (global_tomography_reconstruction (by norm_num : 2 ≤ 2) clifford1Dist clifford1Op
    clifford1_isUnitary2Design ρ htr).1

example {I : Type} [Fintype I] [DecidableEq I] (ρ : Matrix (I → Fin 2) (I → Fin 2) ℂ) :
    (∑ z : I → Clifford1 × Fin 2 × Fin 2,
      (((∏ i, (clifford1Dist.prob (z i).1 : ℂ)) *
        ((2 : ℂ) ^ (Fintype.card I) /
          (-(2 : ℂ)) ^ (mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
        (ρ * productOperator (fun i => ensembleProjector clifford1Op ((z i).1, (z i).2.1))).trace) •
        productOperator (fun i => ensembleProjector clifford1Op ((z i).1, (z i).2.2))) = ρ :=
  local_tomography_reconstruction (by norm_num : 2 ≤ 2)
    (fun _ => clifford1Dist) (fun _ => clifford1Op) (fun _ => clifford1_isUnitary2Design) ρ

example (V₁ V₂ : Operator 2) (ψ₀ : Fin 2 → ℂ)
    (h1 : (∑ i : Fin 2, ‖V₁.mulVec ψ₀ i‖ ^ 2) = 1)
    (h2n : (∑ i : Fin 2, ‖V₂.mulVec ψ₀ i‖ ^ 2) = 1) :
    (sharedSettingPair clifford1Dist
      (rotatedBornLaw clifford1Op (fun g => unitary_mem_unitaryGroup (clifford1Op g) (clifford1Op_unitary g))
        (pureProj (V₁.mulVec ψ₀)) (pureProj_isDensity _ h1))
      (rotatedBornLaw clifford1Op (fun g => unitary_mem_unitaryGroup (clifford1Op g) (clifford1Op_unitary g))
        (pureProj (V₂.mulVec ψ₀)) (pureProj_isDensity _ h2n))).expect
      (fun z => if z.2.1 = z.2.2 then (2 : ℝ) else -1) =
    ‖dotProduct (star ψ₀) ((V₂ᴴ * V₁).mulVec ψ₀)‖ ^ 2 :=
  global_2design_loschmidt_echo (by norm_num : 2 ≤ 2) clifford1Dist clifford1Op
    clifford1_isUnitary2Design V₁ V₂ ψ₀ h1 h2n

-- 4. Appendix A Eqs. (A1)-(A4), §IV.B Eq. (31) U-statistic variance, subsystem reuse & resource ledger.
example {S : Type} [Fintype S] {D : ℕ} (hD : 1 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h3 : HasUnitaryKDesignProjMoment 3 μ U)
    (ρ : Operator D) (htr : ρ.trace = 1) (b : Fin D) :
    (ρ ^ 3).trace = (1 / 2 : ℂ) *
      ((D : ℂ) * ((D : ℂ) + 1) * ((D : ℂ) + 2) *
        (∑ s : S, (μ.prob s : ℂ) * ((ρ * ensembleProjector U (s, b)).trace) ^ 3) -
        3 * (ρ ^ 2).trace - 1) :=
  (third_moment_and_recursive_trace_cube hD μ U h3 ρ b).2 htr

example (ρ : Operator 2) (hρ : IsDensityOperator ρ) (N_U N_M : ℕ) (hU : 1 ≤ N_U) (hM : 2 ≤ N_M) :
    let q : Clifford1 → FinDist (Fin N_M → Fin 2) := fun g =>
      iidLaw (rotatedBornLaw clifford1Op
        (fun t => unitary_mem_unitaryGroup (clifford1Op t) (clifford1Op_unitary t)) ρ hρ g) N_M
    let law := twoStageLaw clifford1Dist q
    let est : Clifford1 × (Fin N_M → Fin 2) → ℝ := fun x => uStat (globalCollisionKernel 2) x.2
    law.expect est = (ρ ^ 2).trace.re :=
  (global_ustat_total_variance_le (by norm_num : 2 ≤ 2) clifford1Dist clifford1Op
    clifford1_isUnitary2Design ρ hρ hU hM).1

example (N_U N_M : ℕ) (hU : 1 ≤ N_U) (hM : 2 ≤ N_M) :
    let hρ := maxMixed_isDensity (by norm_num : 1 ≤ 2)
    let born : Clifford1 → FinDist (Fin 2) :=
      rotatedBornLaw clifford1Op
        (fun t => unitary_mem_unitaryGroup (clifford1Op t) (clifford1Op_unitary t)) (maxMixed 2) hρ
    let law := twoStageLaw clifford1Dist (fun g => iidLaw (born g) N_M)
    let est : Clifford1 × (Fin N_M → Fin 2) → ℝ := fun x => uStat (globalCollisionKernel 2) x.2
    (iidLaw law N_U).variance (FinDist.avg est) =
      2 * ((2 : ℝ) + 1) ^ 2 * ((2 : ℝ) - 1) /
        ((2 : ℝ) ^ 2 * (N_U : ℝ) * (N_M : ℝ) * ((N_M : ℝ) - 1)) :=
  (global_ustat_maximally_mixed_variance (by norm_num : 2 ≤ 2) clifford1Dist clifford1Op
    (fun t => unitary_mem_unitaryGroup (clifford1Op t) (clifford1Op_unitary t)) hU hM).2.1

example {n d N_M : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (law : FinDist (S × (Fin N_M → Fin n → Fin d)))
    (μ_sub : Finset (Fin n) → ℝ)
    (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hmean : ∀ A' : Finset (Fin n),
      law.expect (fun x => uStat (subsysHammingKernel A') x.2) = μ_sub A')
    (hvar : ∀ A' : Finset (Fin n),
      law.variance (fun x => uStat (subsysHammingKernel A') x.2) ≤ vMax) :
    let m := medianBlockSize vMax ε
    let r := medianHalfWidth (2 ^ n) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ A' : Finset (Fin n),
          ε < |sharedShotMedian
              (fun x : S × (Fin N_M → Fin n → Fin d) => uStat (subsysHammingKernel A') x.2)
              r m record - μ_sub A'|),
      (sharedShotLaw law r m).prob record) ≤ δ :=
  local_subsystem_reuse_confidence law μ_sub vMax ε δ hε hδ hmean hvar

example (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    localCircuitDepth = 1 ∧
    localEntanglingGates = 0 ∧
    localSingleQuditGates n = n ∧
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
    Real.sqrt ((d : ℝ) ^ n) < (standardTomographySettings d n : ℝ) :=
  resource_ledger_comparison d n hd hn
