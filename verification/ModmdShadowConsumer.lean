module

import QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows
import QatlibClassicalShadows.Papers.ModmdShadow25.KoopmanGramAndDMD
import QatlibClassicalShadows.Papers.ModmdShadow25.SpectralConvergence
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows
open QatlibClassicalShadows.Papers.ModmdShadow25.KoopmanGramAndDMD
open QatlibClassicalShadows.Papers.ModmdShadow25.SpectralConvergence

namespace ModmdShadowConsumer

/-! ## 1. Low-rank shadow layer: Eqs. (6)–(8), (11), (50)–(52)
(`arXiv:2409.13691v3`, Sections II.A–II.B and IV.C.1). -/

/-- Consumer invocation of the low-rank observable layer: the readout of Eq. (8), tracelessness,
the squared shadow norm of Eq. (51), the rank bound `rank(Γ_O) ≤ 2` and Hermiticity. -/
theorem consumer_lowRankShadow_layer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℂ) (hO : Oᴴ = O) (ϕ ϕperp ϕₜ : ι → ℂ) :
    ip (ctrlState ϕₜ ϕperp) (gammaO O ϕ ϕperp *ᵥ ctrlState ϕₜ ϕperp) =
        ((nq ϕperp * (ip ϕ (O *ᵥ ϕₜ)).re : ℝ) : ℂ) ∧
      (gammaO O ϕ ϕperp).trace = 0 ∧
      (gammaO O ϕ ϕperp * gammaO O ϕ ϕperp).trace =
        ((2 * nq (O *ᵥ ϕ) * nq ϕperp : ℝ) : ℂ) ∧
      (gammaO O ϕ ϕperp).rank ≤ 2 ∧
      (gammaO O ϕ ϕperp).IsHermitian :=
  ⟨expect_gammaO O hO ϕ ϕperp ϕₜ, gammaO_trace O ϕ ϕperp, gammaO_trace_mul_self O ϕ ϕperp,
    gammaO_rank_le_two O ϕ ϕperp, gammaO_isHermitian O ϕ ϕperp⟩

/-- Consumer invocation of the controlled-evolution circuit of Eq. (11): the chiral decomposition
with its leading uncontrolled factor, and the fact that the factor cannot be dropped. -/
theorem consumer_chiral_circuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P H : Matrix ι ι ℂ) (hP : P * P = 1) (hanti : P * H * P = -H) (t : ℝ) :
    let A := Complex.I * ((t / 2 : ℝ) : ℂ)
    let V := NormedSpace.exp (-(A • H))
    blockDiag 1 (V * V) = blockDiag V V * blockDiag P 1 * blockDiag V V * blockDiag P 1 ∧
      (blockDiag 1 (V * V) = blockDiag P 1 * blockDiag V V * blockDiag P 1 ↔ V = 1) :=
  ⟨chiral_controlled_evolution P H hP hanti t, chiral_without_leading_factor_iff P H hP hanti t⟩

/-- Consumer invocation of the Pauli-pool shot budget: `Q ≤ 612 · (B/ε²) · log₄(2|Z|/δ)` for the
shared median-of-means stream, i.e. `Q = O(log(I) max_z ‖κ⃗_z‖₁² ε⁻²)`. -/
theorem consumer_pauli_budget {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (κ : Z → PauliWord n → ℂ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hv : ε ^ 2 ≤ 6 * Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)) :
    (medianShotBudget (Fintype.card Z)
        (6 * Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)) ε δ : ℝ) ≤
      612 * (Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2) / ε ^ 2) *
        Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ) :=
  pauliLowRankShadow_budget_rate κ hε hδ hd hv

/-! ## 2. ODMD / Koopman layer: Eqs. (12)–(13), (28), (33)–(34), (37), (46) and Section IV.B
(`arXiv:2409.13691v3`, Section III.B and Appendix E). -/

/-- Consumer invocation of the multi-observable signal of Eq. (12) and of the block Hankel shift
identity `X′ = A X` of Eq. (13). -/
theorem consumer_signal_and_hankel {ι : Type*} [Fintype ι] {N : ℕ} (α : Fin N → ℂ)
    (O U : Matrix ι ι ℂ) (ψ : Fin N → ι → ℂ) (E : Fin N → ℝ) (t : ℝ)
    (hU : ∀ n, U *ᵥ ψ n = Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) • ψ n)
    (ϕ₀ : ι → ℂ) (hϕ₀ : ϕ₀ = ∑ m, α m • ψ m)
    {I d K : ℕ} (a : Fin d → Matrix (Fin I) (Fin I) ℂ) (s : ℕ → Fin I → ℂ)
    (hs : ∀ t' i, s (t' + d) i = -(∑ ℓ : Fin d, ∑ i', a ℓ i i' * s (t' + ℓ.val) i')) :
    ip ϕ₀ (O *ᵥ (U *ᵥ ϕ₀)) = signal α O ψ E t ∧
      blockCompanion a * hankel s d K = hankel (fun t' => s (t' + 1)) d K :=
  ⟨signal_eq_expectation α O U ψ E t hU ϕ₀ hϕ₀, hankel_shift a s hs⟩

/-- Consumer invocation of the Koopman eigenfunction property of Eq. (34) for the time evolution
`U = e^{-iHt}` of a Hermitian Hamiltonian. -/
theorem consumer_koopman_eigenfunction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : Hᴴ = H) (t : ℝ) (ψ : ι → ℂ) (μ : ℂ)
    (hψ : NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) *ᵥ ψ = μ • ψ) (hψ0 : nq ψ ≠ 0)
    (ϕ : ι → ℂ) :
    koopman (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) (ip ψ) ϕ = μ * ip ψ ϕ :=
  koopman_eigenfunction (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) (evolution_isUnitary H hH t)
    ψ μ hψ hψ0 ϕ

/-- Consumer invocation of the harmonic-oscillator Gram matrix of Section IV.B on the concrete
instance `N = 4`, `K = 1`: it is a scaled orthogonal projection and its intrinsic condition
number is one. -/
theorem consumer_harmonic_gram :
    harmonicGram 4 1 * harmonicGram 4 1 = ((4 : ℂ) / ((1 : ℂ) + 1)) • harmonicGram 4 1 ∧
      (harmonicGram 4 1).IsHermitian ∧
      ‖harmonicGram 4 1‖ * ‖harmonicGramPinv 4 1‖ = 1 :=
  ⟨by simpa using harmonicGram_mul_self 4 1 (by norm_num) (by norm_num),
    harmonicGram_isHermitian 4 1, harmonicGram_l2OpNorm_mul_pinv 4 1 (by norm_num) (by norm_num)⟩

/-- Consumer invocation of Appendix E: the Gram block of a degenerate energy subspace has rank at
most one. -/
theorem consumer_degenerate_block {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ)
    (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n) (hnq : ∀ n, nq (ψ n) ≠ 0)
    (S : Finset (Fin N)) (μ₀ : ℂ) (hμS : ∀ n ∈ S, μ n = μ₀) (hμ1 : Complex.normSq μ₀ = 1)
    (ϕ₀ : ι → ℂ) (K : ℕ) :
    (gramBlock (empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K) S).rank ≤ 1 :=
  degenerate_block_rank_le_one U hU ψ μ hψ hnq S μ₀ hμS hμ1 ϕ₀ K

/-! ## 3. Spectral convergence layer: Eqs. (D10)–(D19), (44)/(D1), (49)/(D25)
(`arXiv:2409.13691v3`, Section IV.A and Appendix D). -/

/-- Consumer invocation of the Rogers–Szegő layer: the `q = 1` binomial formula of Eq. (D11), the
modulus `|W_d(ϑ)| = (2 − 2 cos ϑ)^{d/2}`, its maximum `2^d` at `ϑ = π` and the value one at the
window edge `Ω = π/3`. -/
theorem consumer_rogers_szego (d : ℕ) (ϑ : ℝ) :
    rogersSzegoPhase d ϑ = (1 - Complex.exp (-Complex.I * (ϑ : ℂ))) ^ d ∧
      ‖rogersSzegoPhase d ϑ‖ = Real.sqrt (2 - 2 * Real.cos ϑ) ^ d ∧
      ‖rogersSzegoPhase d ϑ‖ ≤ 2 ^ d ∧
      ‖rogersSzegoPhase d Real.pi‖ = 2 ^ d ∧
      ‖rogersSzegoPhase d (Real.pi / 3)‖ = 1 :=
  ⟨rogersSzegoPhase_eq_pow d ϑ, norm_rogersSzegoPhase d ϑ, norm_rogersSzegoPhase_le d ϑ,
    norm_rogersSzegoPhase_pi d, norm_rogersSzegoPhase_pi_div_three d⟩

/-- Consumer invocation of Eq. (D16) at the endpoint `δ = 2π/3`: the printed root form gives
`2 ≤ |W_d(π)|^{1/d}`. -/
theorem consumer_D16_endpoint (d : ℕ) (hd : d ≠ 0) :
    2 ≤ ‖rogersSzegoPhase d Real.pi‖ ^ (1 / (d : ℝ)) := by
  have h := rogersSzego_D16_printed d hd (δ := 2 * Real.pi / 3) (by positivity) le_rfl
  have h1 : 2 * Real.pi / 3 + Real.pi / 3 = Real.pi := by ring
  rw [h1] at h
  have h2 : 1 + 2 * Real.pi / 3 / (2 * Real.pi / 3) = 2 := by
    rw [div_self (by positivity)]
    ring
  linarith

/-- Consumer invocation of the excited-state fraction of Eqs. (D14)–(D15) and (D17). -/
theorem consumer_excited_fraction {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) (w₀ : ℂ)
    (w : Fin N → ℂ) (W : ℂ) (m : ℕ) (ϵt : ℝ)
    (hw₀ : 0 < Complex.normSq (z i₀ * w₀))
    (hw : ∀ n ∈ Finset.univ.erase i₀, Complex.normSq (w n) ≤ Complex.normSq W)
    (hz : ∑ n, Complex.normSq (z n) = 1) (hW : Complex.normSq W = 1)
    (hzi : 0 < Complex.normSq (z i₀)) (hw₀' : 0 < Complex.normSq w₀)
    (hϵ : 1 ≤ ϵt) (hroot : ϵt ^ m ≤ ‖w₀‖) :
    excitedFraction i₀ z w₀ w ≤ excitedFraction i₀ z w₀ (fun _ => W) ∧
      excitedFraction i₀ z w₀ (fun _ => W) ≤
        (1 - Complex.normSq (z i₀)) / (Complex.normSq (z i₀) * Complex.normSq w₀) ∧
      excitedFraction i₀ z w₀ (fun _ => W) ≤ tanSqAngle i₀ z * (ϵt ^ (2 * m))⁻¹ :=
  ⟨excitedFraction_D14 i₀ z w₀ w W hw₀ hw, excitedFraction_D15 i₀ z w₀ W hz hW hzi hw₀',
    excitedFraction_D17 i₀ z w₀ W m ϵt hz hW hzi hw₀' hϵ hroot⟩

/-- Consumer invocation of the trial-phase bounds of Eqs. (D18)–(D19) on the concrete instance
`ϑ₀ = −π/6`, `ϑ₁ = π/6`, `ζ = 1/8`: the phase error lies between `ζ sin(π/3)` and
`ζ sin(π/3)(1 + 4ζ)`. -/
theorem consumer_trial_phase_instance :
    let ϑ₀ := -(Real.pi / 6)
    let ϑ₁ := Real.pi / 6
    let ζ := (1 / 8 : ℝ)
    (1 / 8 : ℝ) * Real.sin (Real.pi / 3) ≤ trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ ∧
      trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ ≤ (1 / 8 : ℝ) * Real.sin (Real.pi / 3) * (1 + 4 * (1 / 8 : ℝ)) := by
  intro ϑ₀ ϑ₁ ζ
  have hA : 0 < trialRe ϑ₀ ϑ₁ ζ := by
    simp only [trialRe, ζ, ϑ₀, ϑ₁, Real.cos_neg, Real.cos_pi_div_six]
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith [show (1 - 1 / 8 : ℝ) * (Real.sqrt 3 / 2) + 1 / 8 * (Real.sqrt 3 / 2) =
      Real.sqrt 3 / 2 by ring]
  have hϑ₀ : -(Real.pi / 2) < ϑ₀ := by dsimp only [ϑ₀]; linarith [Real.pi_pos]
  have hϑ₀' : ϑ₀ ≤ 0 := by dsimp only [ϑ₀]; linarith [Real.pi_pos]
  have hδ : ϑ₁ - ϑ₀ = Real.pi / 3 := by dsimp only [ϑ₀, ϑ₁]; ring
  have hδ0 : 0 ≤ ϑ₁ - ϑ₀ := by rw [hδ]; linarith [Real.pi_pos]
  have hδπ : ϑ₁ - ϑ₀ ≤ Real.pi := by rw [hδ]; linarith [Real.pi_pos]
  have hb := trialPhase_sub_bounds ϑ₀ ϑ₁ ζ (by norm_num) (by norm_num) hϑ₀ hϑ₀' hδ0 hδπ hA
  have hf := trialPhase_sub_le_first_order ϑ₀ ϑ₁ ζ (by norm_num) (by norm_num) hϑ₀ hϑ₀' hδ0 hδπ hA
  rw [hδ] at hb hf
  exact ⟨hb.1, hf⟩

/-- Consumer invocation of Theorem 1 (Eq. (44)/(D1)) and Theorem 2 (Eq. (49)/(D25)): the trial
energy error is bounded by the leading-order expression up to the explicit second-order factor
`1 + 4ζ`, with `tan²Ξ` for the single-observable bound and `‖tan²Θ‖₂` for the multi-observable
bound. -/
theorem consumer_theorems_1_and_2 (E₀ E₁ Δt ϵt Ξ T c : ℝ) (d : ℕ)
    (hΔt : 0 < Δt) (hϵ : 1 ≤ ϵt) (hT : 0 ≤ T) (hc : 1 ≤ c)
    (hE : E₀ ≤ E₁) (hgap : (E₁ - E₀) * Δt ≤ Real.pi)
    (hϑ₀ : -(Real.pi / 2) < E₀ * Δt) (hϑ₀' : E₀ * Δt ≤ 0)
    (hζT : trialDecay ϵt T d ≤ 1 / 4)
    (hAT : 0 < trialRe (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt T d))
    (hζΞ : trialDecay ϵt (Real.tan Ξ ^ 2) d ≤ 1 / 4)
    (hAΞ : 0 < trialRe (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt (Real.tan Ξ ^ 2) d)) :
    c * trialEnergyError (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt T d) Δt ≤
        c * (Real.sin ((E₁ - E₀) * Δt) / (ϵt ^ (2 * (d - 1)) * Δt)) * T *
          (1 + 4 * trialDecay ϵt T d) ∧
      c * trialEnergyError (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt (Real.tan Ξ ^ 2) d) Δt ≤
        c * (Real.sin ((E₁ - E₀) * Δt) / (ϵt ^ (2 * (d - 1)) * Δt)) * Real.tan Ξ ^ 2 *
          (1 + 4 * trialDecay ϵt (Real.tan Ξ ^ 2) d) :=
  ⟨theorem2_lowest_energies_error E₀ E₁ Δt ϵt T c d hΔt hϵ hT hc hE hgap hϑ₀ hϑ₀' hζT hAT,
    theorem1_ground_state_error E₀ E₁ Δt ϵt Ξ c d hΔt hϵ hc hE hgap hϑ₀ hϑ₀' hζΞ hAΞ⟩

/-- Consumer invocation of the asymptotic comparison between the single-observable prefactor
`2^{I−1}ϵt^{2(I−1)}` and the MODMD decay factor `ϵt^{−2(d−1)} T`. -/
theorem consumer_prefactor_comparison (I d : ℕ) (ϵt T : ℝ) (hI : 1 ≤ I) (hd : I ≤ d)
    (hϵ : ϵt ≠ 0) (hϵ1 : 1 < ϵt) :
    2 ^ (I - 1) * ϵt ^ (2 * (I - 1)) * (ϵt ^ (2 * (d - 1)))⁻¹ =
        2 ^ (I - 1) * (ϵt ^ (2 * (d - I)))⁻¹ ∧
      1 ≤ 2 ^ (I - 1) * ϵt ^ (2 * (I - 1)) ∧
      Filter.Tendsto (fun I' : ℕ => 2 ^ (I' - 1) * ϵt ^ (2 * (I' - 1))) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun d' : ℕ => trialDecay ϵt T d') Filter.atTop (nhds 0) :=
  ⟨odmd_prefactor_mul_decay I d ϵt hI hd hϵ, odmd_prefactor_ge_one I ϵt hϵ1.le,
    odmd_prefactor_tendsto_atTop ϵt hϵ1, trialDecay_tendsto_zero ϵt T hϵ1⟩

/-! ## 4. Errata e001 and e002 (`arXiv:2409.13691v3`, Algorithm 1, Eqs. (18), (50), (51), (D10)). -/

/-- Consumer invocation of erratum e001: the state of Algorithm 1, Line 7 and the state of
Eq. (18) are orthogonal for `O = Id`, `H = Z`, `|ϕ₀⟩ = |+⟩`, `Δt = π/4`. -/
theorem consumer_erratum_e001 :
    ip (NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • pauliZ2) *ᵥ plusState2)
       (NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • pauliZ2) *ᵥ plusState2) = 0 :=
  erratum_e001_states_orthogonal

/-- Consumer invocation of erratum e002: the printed Eqs. (50) and (51) disagree for the
traceless low-rank observable of Eq. (6), and the undefined index `j` in the recurrence
coefficient of Eq. (D10) is immaterial at `q = 1`. -/
theorem consumer_erratum_e002 {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ)
    (ϕ ϕperp : ι → ℂ) (hϕperp : nq ϕperp = 1) (hO : 0 < nq (O *ᵥ ϕ)) (d : ℕ) (z : ℂ) :
    (gammaO O ϕ ϕperp).trace / (Fintype.card ι : ℂ) ≠
        3 * (gammaO O ϕ ϕperp * gammaO O ϕ ϕperp).trace ∧
      rogersSzegoGen (fun j => 1 - (1 : ℂ) ^ (j + 7)) d z = (1 + z) ^ d :=
  ⟨erratum_e002_eq50_eq51_disagree O ϕ ϕperp hϕperp hO,
    rogersSzegoGen_q_one_any_exponent (fun j => j + 7) d z⟩

/-! ## 5. Resource ledger (`arXiv:2409.13691v3`, Sections V.B–V.C). -/

/-- Consumer invocation of the resource ledger: the total shot budget, the quoted count
`2(K + d) log(I) ε_noise⁻²` with `2 log 7 < 4`, and the Trotter depth exponents. -/
theorem consumer_resource_ledger {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (κ : Z → PauliWord n → ℂ) (K d : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hv : ε ^ 2 ≤ 6 * Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)) :
    (totalShots K d (Fintype.card Z)
        (6 * Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)) ε δ : ℝ) ≤
      ((K + d : ℕ) : ℝ) *
        (612 * (Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2) / ε ^ 2) *
          Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ)) ∧
      2 * Real.log 7 < 4 ∧
      quotedTotalShots K d 7 ε ≤ 4 * ((K + d : ℕ) : ℝ) / ε ^ 2 ∧
      (2 / 3 + 5 / (3 * (3 : ℝ)) < 1 + 1 / (3 : ℝ)) :=
  ⟨totalShots_le κ K d hε hδ hd hv, two_log_seven_lt_four, quotedTotalShots_seven_le K d hε,
    modmd_depth_exponent_lt_qpe (by norm_num)⟩

end ModmdShadowConsumer
