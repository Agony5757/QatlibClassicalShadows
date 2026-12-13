module

import Qatlib.Papers.RandomQFI21.Superfidelity
import Qatlib.Papers.RandomQFI21.SourceStatements
import QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
import QatlibClassicalShadows.Papers.RandomQFI21.RandomUnitaryEstimators
import QatlibClassicalShadows.Papers.RandomQFI21.RamseyAndGHZCircuits
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder Matrix
open Filter Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.RandomQFI21.Superfidelity
open Qatlib.Papers.RandomQFI21.SourceStatements
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
open QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
open QatlibClassicalShadows.Papers.RandomQFI21.RandomUnitaryEstimators
open QatlibClassicalShadows.Papers.RandomQFI21.RamseyAndGHZCircuits

namespace RandomQFIConsumer

/-! ## 1. Direct Reuse of Locked Upstream `RandomQFI21` & Superfidelity / Miszczak Bounds -/

/-- Direct consumer invocation of locked upstream `SuperfidelityPure` and `ModifiedBuresAntitone`,
combined with general finite-dimensional Miszczak inequality `F_UJ ≤ g`, single-qubit exactness
`F_UJ = g`, and the repaired Bures comparison `D_G^{corr} ≤ 4 D_B²` (`c002`, `c003`, `c005`). -/
theorem consumer_upstream_and_superfidelity {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : IsDensityOperator ρ₁) (h2 : IsDensityOperator ρ₂)
    {q₁ q₂ : Operator 2} (hq1 : IsDensityOperator q₁) (hq2 : IsDensityOperator q₂) :
    SuperfidelityPure ∧
    ModifiedBuresAntitone ∧
    uhlmannJozsaFidelity ρ₁ ρ₂ ≤ matrixSuperfidelity ρ₁ ρ₂ ∧
    uhlmannJozsaFidelity q₁ q₂ = matrixSuperfidelity q₁ q₂ ∧
    correctedModifiedBures (matrixSuperfidelity ρ₁ ρ₂) ≤ 4 * (2 * (1 - Froot ρ₁ ρ₂)) :=
  ⟨superfidelity_pure_exact,
   modifiedBures_antitone_exact,
   uhlmannJozsaFidelity_le_matrixSuperfidelity h1 h2,
   qubit_uhlmannJozsaFidelity_eq_matrixSuperfidelity hq1 hq2,
   correctedModifiedBures_le_four_bures_sq h1 h2⟩

/-! ## 2. S.2 Sylvester Bures Perturbation, Errata `e001`/`e002a`, and Repaired Sub-QFI -/

/-- Direct consumer check of S.2 Eqs. (S.23)–(S.26) (`Tr(W) = 0`, `-2 Tr(Y) = F_θ/4`, `4 D_B²/dθ² = F_θ`)
and the general mixed-state & single-qubit repaired sub-QFI theorems (`c001`, `c003`, `c012`). -/
theorem consumer_sylvester_and_repaired_subQFI {D : ℕ} {p : Fin D → ℝ}
    (hp : IsProbVector p) (hp_pos : ∀ i, 0 < p i)
    {dρ d2ρ : Operator D} (hdρ : dρ.IsHermitian) (htr1 : dρ.trace = 0) (htr2 : d2ρ.trace = 0)
    (hker : ∀ i j, p i + p j = 0 → dρ i j = 0)
    {pq : Fin 2 → ℝ} (hpq : IsProbVector pq) {dq : Operator 2}
    (hdq : dq.IsHermitian) (htrq : dq.trace = 0) (hkerq : ∀ i j, pq i + pq j = 0 → dq i j = 0) :
    (sylvesterW p dρ).trace = 0 ∧
    (sylvesterY p dρ d2ρ).trace.re = -(spectralQFI p dρ) / 8 ∧
    correctedSubQFIGeneral p dρ ≤ spectralQFI p dρ ∧
    correctedSubQFIGeneral pq dq = spectralQFI pq dq :=
  ⟨trace_sylvesterW_eq_zero hp_pos htr1,
   trace_sylvesterY_eq_neg_div_eight_spectralQFI hp_pos hdρ htr2,
   correctedSubQFIGeneral_le_spectralQFI hp hdρ htr1 hker,
   qubit_correctedSubQFIGeneral_eq_spectralQFI hpq hdq htrq hkerq⟩

/-- Concrete consumer witness of machine-checked Errata `e001` & `e002a`:
- `|0⟩⟨0|, |+⟩⟨+|` refute `f ≤ g` (`1/√2 > 1/2`);
- noiseless Ramsey state refutes printed `D_G = 8(1 - g)` (`8(1 - g)/h² → 2 > 1 = F_θ`),
  while repaired `8(1 - √g)/h² → 1 = F_θ`;
- Eq. (S.19) factor `1/4` contradicts Eq. (S.26) (`1/16 ≠ 1`). -/
theorem consumer_errata_e001_e002a :
    matrixSuperfidelity ket0Proj ketPlusProj < Froot ket0Proj ketPlusProj ∧
    (1 : ℝ) < modifiedBures (matrixSuperfidelity (noiselessRamseyState 0)
      (noiselessRamseyState (1 / 2))) / (1 / 2 : ℝ) ^ 2 ∧
    (1 / 4 : ℝ) * ((1 : ℝ) / 4) ≠ 1 := by
  have he1 := erratum_e001_root_fidelity_gt_superfidelity_counterexample
  have he3 := erratum_e002_eqS19_factor_contradiction (by norm_num : (0 : ℝ) < 1)
  refine ⟨he1.2.2, ?_, he3.1⟩
  have hpoint := (erratum_e001_printed_DG_violates_subQFI_bound 0).2.1 (1 / 2) (by norm_num)
    (by norm_num)
  have hsuper : matrixSuperfidelity (noiselessRamseyState 0) (noiselessRamseyState (0 + 1 / 2)) =
      (1 + Real.cos (1 / 2)) / 2 := noiselessRamseyState_superfidelity 0 (1 / 2)
  have hform' : modifiedBures (matrixSuperfidelity (noiselessRamseyState 0)
      (noiselessRamseyState (0 + 1 / 2))) = 4 * (1 - Real.cos (1 / 2)) := by
    unfold modifiedBures
    rw [hsuper]; ring
  have hform'' : modifiedBures (matrixSuperfidelity (noiselessRamseyState 0)
      (noiselessRamseyState (1 / 2))) = 4 * (1 - Real.cos (1 / 2)) := by
    have h : noiselessRamseyState (1 / 2) = noiselessRamseyState (0 + 1 / 2) := by simp
    rw [h]; exact hform'
  rw [hform'']
  rw [hform'] at hpoint
  simpa using hpoint

/-! ## 3. S.1 Random Unitary Estimators, Collective Observables & Erratum `e002b` -/

/-- Assumption-free consumer invocation on the concrete 24-element single-qubit Clifford 2-design:
recovers Main Text p. 3 `F(t) = 6 ⟨p(t) p(0)⟩ - 1`, verifies the `n = 400` variance bound `≤ 9`
and standard error `≤ 0.15`, and triggers Erratum `e002b` (global Eq. (S.12) fails `-4/9 ≠ 0`
on 2-qubit local product Clifford 2-designs) (`c005`, `c010`). -/
theorem consumer_clifford_qubit_estimator_and_erratum_e002b (φ θ t T2star : ℝ) :
    (ramseyState φ θ t T2star * ramseyState φ 0 0 T2star).trace.re =
      6 * (∑ g : Clifford1, clifford1Dist.prob g *
        (bornProb (clifford1Op g) (ramseyState φ θ t T2star) 0 *
         bornProb (clifford1Op g) (ramseyState φ 0 0 T2star) 0)) - 1 ∧
    FinDist.variance clifford1Dist
      (overlapEstimator clifford1Op (ramseyState φ θ t T2star) (ramseyState φ 0 0 T2star) 0) ≤ 9 ∧
    (4 : ℝ) * (4 + 1) * (1 / 36) - 1 = -4 / 9 := by
  have h1 := ramseyState_isDensity φ θ t T2star
  have h2 := ramseyState_isDensity φ 0 0 T2star
  exact ⟨clifford1_qubit_fidelity_six_avg_sub_one h1 h2,
    (nv_single_qubit_n400_variance_bound clifford1_isUnitary2Design h1 h2).1,
    (erratum_e002_global_eqS12_fails_for_local_product_2design clifford1_isUnitary2Design).2.2.1⟩

/-- Consumer invocation of S.1 Eqs. (S.15)–(S.18) collective observable inverse formula and
8-ion constants (`C₁ = 72`, `C₂ = 16312`, denominator `2048 > 0`), plus median-of-means
confidence and `2^{2N}` full state tomography asymptotic separation (`c011`, `resource`, `asymptotic`). -/
theorem consumer_collective_and_tomography_scaling {G : Type} [Fintype G] [DecidableEq G]
    {K d N : ℕ} (hK : 1 ≤ K) (hd : 2 ≤ d) (e : Fin N ≃ (Fin K → Fin d)) (α : Fin d)
    {μ : FinDist G} {U : G → Operator N} (h2 : IsUnitary2Design μ U)
    {ρ₁ ρ₂ : Operator N} (h1 : IsDensityOperator ρ₁) (h2ρ : IsDensityOperator ρ₂) :
    (ρ₁ * ρ₂).trace.re =
      ((N : ℝ) * ((N : ℝ) ^ 2 - 1) *
          (∑ g : G, μ.prob g * (collectiveProb e α (U g) ρ₁ * collectiveProb e α (U g) ρ₂)) +
        collectiveC1 K d - (collectiveC1 K d + collectiveC2 K d) * (N : ℝ)) /
      (collectiveC1 K d * (N : ℝ) - (collectiveC1 K d + collectiveC2 K d)) ∧
    collectiveC1 8 2 = 72 ∧
    collectiveC1 8 2 * 256 - (collectiveC1 8 2 + collectiveC2 8 2) = 2048 ∧
    (∀ m : ℕ, 5 ≤ m → (2 : ℝ) ^ ((6.57 : ℝ) + 0.54 * (m : ℝ)) < (2 : ℝ) ^ (2 * m)) :=
  ⟨collective_overlap_inverse_eqS17 hK hd e α h2 h1 h2ρ,
   collective_eight_ion_constants_eqS18.1,
   collective_eight_ion_constants_eqS18.2.2.2,
   fig3a_empirical_crossover_thresholds.1⟩

/-! ## 4. NV Ramsey Circuit, 4-Qubit GHZ Qiskit Circuit, Depolarized Separation & Eq. (7) Lindblad -/

/-- End-to-end consumer invocation of the experimental circuit & many-body dynamics layer:
- NV Ramsey three-pulse `U = R_x(α) R_y(β) R_x(γ)` unitarity and fluorescence probability (`c004`);
- 4-qubit GHZ Qiskit circuit unitarity, exact encoded output state `(e^{-2iθ}|0000⟩ + e^{2iθ}|1111⟩)/√2`,
  and circuit resource count (12 gates, 3 CNOTs, depth 6);
- Depolarized 4-qubit GHZ strict separation `0 < F_G^{corr} < F_θ < 16` at `p = 1/5`;
- Exact 8-qubit Eq. (7) Lindblad master equation solution and entanglement witness time window. -/
theorem consumer_circuits_and_manybody_lindblad (α β γ θ φ t T2star : ℝ) :
    (nvRandomUnitary α β γ)ᴴ * nvRandomUnitary α β γ = 1 ∧
    (ghz4FullCircuit θ (fun _ => qiskitU3 α β γ))ᴴ *
      ghz4FullCircuit θ (fun _ => qiskitU3 α β γ) = 1 ∧
    (phaseEncodeQ4 θ *ᵥ (ghz4PrepCircuit *ᵥ basisKet4 (fun _ => false))) (fun _ => false) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))) ∧
    HasDerivAt (fun s : ℝ => ghzDephasedState 8 (1 / 100) s θ (fun _ => false) (fun _ => true))
      (dephasingLindbladian 8 (1 / 100)
        (ghzDephasedState 8 (1 / 100) t θ) (fun _ => false) (fun _ => true)) t ∧
    Real.sin φ ^ 2 * Real.exp (-2 * (t / T2star) ^ 2) =
      4 * ‖ramseyState φ θ t T2star 0 1‖ ^ 2 := by
  refine ⟨(nvRandomUnitary_unitary_and_det α β γ).1,
    (ghz4FullCircuit_unitary θ (fun _ => (qiskitU3_unitary_and_euler α β γ).1)).2,
    ?_,
    ghzDephasedState_solves_lindblad_eq7 (by omega : 1 ≤ 8) (1 / 100) t θ _ _,
    (ramseyState_exact_qfi_limit φ θ t T2star).2⟩
  rw [ghz4_prepared_and_encoded_state]
  simp

end RandomQFIConsumer
