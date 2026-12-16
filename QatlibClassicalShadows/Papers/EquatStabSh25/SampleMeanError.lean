module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
public import QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sample-mean variance, MSE, Chebyshev complexity, and state-observable energy bounds

[EquatStabSh25], §IV Eqs. (14)–(15) and Appendix B (below Eq. (B18)), establish the
sample-mean variance and mean-squared error over `k = N / 2` independent paired trials,
the Chebyshev single-observable copy complexity `O(Var / (ε² δ))`, and the
dimension-independent centered trace-square bound `tr((σ - I/2ⁿ)²) = tr(σ²) - 2⁻ⁿ ≤ 1`
for any quantum-state observable `σ`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction

namespace QatlibClassicalShadows.Papers.EquatStabSh25.SampleMeanError

section GeneralSampleMean

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Product distribution of `k` independent draws from a single-trial law `p`
(corresponding to `N = 2k` physical copies when `p` is a two-copy paired law). -/
def pairedSampleLaw (p : FinDist X) (k : ℕ) : FinDist (Fin k → X) :=
  independentSampleLaw (fun _ : Fin k => p)

/-- Arithmetic sample mean of `k` independent single-trial scores. -/
def sampleMean (f : X → ℝ) (k : ℕ) : (Fin k → X) → ℝ :=
  weightedSampleSum (fun _ : Fin k => (k : ℝ)⁻¹) (fun _ => f)

/-- Expected value of the `k`-trial sample mean. -/
def pairedSampleExpect (p : FinDist X) (f : X → ℝ) (k : ℕ) : ℝ :=
  (pairedSampleLaw p k).expect (sampleMean f k)

/-- Variance of the `k`-trial sample mean. -/
def pairedSampleVar (p : FinDist X) (f : X → ℝ) (k : ℕ) : ℝ :=
  (pairedSampleLaw p k).variance (sampleMean f k)

/-- Mean-squared error of the `k`-trial sample mean relative to target value `μ`. -/
def pairedSampleMSE (p : FinDist X) (f : X → ℝ) (μ : ℝ) (k : ℕ) : ℝ :=
  (pairedSampleLaw p k).expect (fun ω => (sampleMean f k ω - μ) ^ 2)

/-- The sample mean of `k ≥ 1` independent trials is unbiased. -/
theorem sample_mean_unbiased (p : FinDist X) (f : X → ℝ) {k : ℕ} (hk : 0 < k) :
    pairedSampleExpect p f k = p.expect f := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [pairedSampleExpect, pairedSampleLaw, sampleMean, independent_weighted_expectation]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk']

/-- Eq. (14): the sample-mean variance over `k = N / 2` independent trials equals `Var(Ô) / k`. -/
theorem sample_mean_variance (p : FinDist X) (f : X → ℝ) {k : ℕ} (hk : 0 < k) :
    pairedSampleVar p f k = p.variance f / (k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [pairedSampleVar, pairedSampleLaw, sampleMean, independent_weighted_variance]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hk']

/-- Eq. (15): for an unbiased estimator (`E[f] = μ`), the mean-squared error of the
sample mean equals its variance `Var(f) / k`. -/
theorem sample_mean_mse_eq_variance (p : FinDist X) (f : X → ℝ) {μ : ℝ} {k : ℕ}
    (hk : 0 < k) (hmean : p.expect f = μ) :
    pairedSampleMSE p f μ k = p.variance f / (k : ℝ) := by
  have hvar := sample_mean_variance p f hk
  have hunb := sample_mean_unbiased p f hk
  rw [hmean] at hunb
  change (pairedSampleLaw p k).expect
    (fun ω => (sampleMean f k ω - pairedSampleExpect p f k) ^ 2) = _ at hvar
  simpa only [pairedSampleMSE, hunb] using hvar

/-- §IV Chebyshev tail bound for the sample mean over `k` independent trials. -/
theorem sample_mean_chebyshev (p : FinDist X) (f : X → ℝ) {μ ε : ℝ} {k : ℕ}
    (hk : 0 < k) (hε : 0 < ε) (hmean : p.expect f = μ) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin k → X => ε < |sampleMean f k ω - μ|),
        (pairedSampleLaw p k).prob ω) ≤
      p.variance f / ((k : ℝ) * ε ^ 2) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcheb := independent_weighted_chebyshev (fun _ : Fin k => p)
    (fun _ : Fin k => (k : ℝ)⁻¹) (fun _ => f) ε hε
  have hM : (∑ _i : Fin k, (k : ℝ)⁻¹ * p.expect f) = μ := by
    rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hV : (∑ _i : Fin k, ((k : ℝ)⁻¹) ^ 2 * p.variance f) / ε ^ 2 =
      p.variance f / ((k : ℝ) * ε ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk', hε.ne']
  rw [hM, hV] at hcheb
  refine le_trans (le_of_eq ?_) hcheb
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

/-- §IV Chebyshev sample-copy guarantee: `N = 2k` copies with `k ≥ Var / (ε² δ)` suffice
for additive accuracy `ε` at failure probability at most `δ`. -/
theorem sample_mean_chebyshev_copies (p : FinDist X) (f : X → ℝ) {μ ε δ : ℝ} {k : ℕ}
    (hk : 0 < k) (hε : 0 < ε) (hδ : 0 < δ) (hmean : p.expect f = μ)
    (hbudget : p.variance f / (ε ^ 2 * δ) ≤ (k : ℝ)) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin k → X => ε < |sampleMean f k ω - μ|),
        (pairedSampleLaw p k).prob ω) ≤ δ := by
  refine (sample_mean_chebyshev p f hk hε hmean).trans ?_
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  have hmul : p.variance f ≤ (k : ℝ) * (ε ^ 2 * δ) :=
    (div_le_iff₀ (mul_pos hε2 hδ)).mp hbudget
  rw [div_le_iff₀ (mul_pos hkpos hε2)]
  linarith

end GeneralSampleMean

section EquatorialSampleMean

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Eqs. (14)–(15) for the physical complex ESPOVM + computational-basis paired estimator
on `N = 2k` copies (`k` independent pairs). -/
theorem complex_sample_mean_mse (ρ O : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hO : O.IsHermitian) {k : ℕ} (hk : 0 < k) :
    pairedSampleExpect (complexPair ρ hρ ht) (complexScore O) k = (ρ * O).trace.re ∧
      pairedSampleVar (complexPair ρ hρ ht) (complexScore O) k =
        (complexPair ρ hρ ht).variance (complexScore O) / (k : ℝ) ∧
      pairedSampleMSE (complexPair ρ hρ ht) (complexScore O) (ρ * O).trace.re k =
        (complexPair ρ hρ ht).variance (complexScore O) / (k : ℝ) := by
  have hm := complex_score_mean ρ O hρ ht hO
  exact ⟨(sample_mean_unbiased _ _ hk).trans hm,
    sample_mean_variance _ _ hk,
    sample_mean_mse_eq_variance _ _ hk hm⟩

/-- Eqs. (14)–(15) for the physical real RESPOVM + computational-basis paired estimator
on `N = 2k` copies (`k` independent pairs). -/
theorem real_sample_mean_mse (ρ : Matrix (I → Bool) (I → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (O : Matrix (I → Bool) (I → Bool) ℝ) (hO : ∀ i j, O j i = O i j)
    {k : ℕ} (hk : 0 < k) :
    let pairLaw := (physicalReadoutLaw ρ hρ ht).independentPair
      (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht))
    pairedSampleExpect pairLaw (matrixScore O) k = (ρ * complexify O).trace.re ∧
      pairedSampleVar pairLaw (matrixScore O) k =
        pairLaw.variance (matrixScore O) / (k : ℝ) ∧
      pairedSampleMSE pairLaw (matrixScore O) (ρ * complexify O).trace.re k =
        pairLaw.variance (matrixScore O) / (k : ℝ) := by
  let pairLaw := (physicalReadoutLaw ρ hρ ht).independentPair
    (diagLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht))
  have hm : pairLaw.expect (matrixScore O) = (ρ * complexify O).trace.re := by
    change ((physicalReadoutLaw ρ hρ ht).independentPair _).expect (matrixScore O) = _
    rw [physical_readout_eq ρ hρ ht,
      matrix_score_mean (realPart ρ) O (real_part_psd ρ hρ) (real_part_trace ρ ht) hO,
      ← real_trace_pairing ρ O]
  exact ⟨(sample_mean_unbiased pairLaw _ hk).trans hm,
    sample_mean_variance pairLaw _ hk,
    sample_mean_mse_eq_variance pairLaw _ hk hm⟩

end EquatorialSampleMean

section StateObservableEnergy

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Purity bound `tr(σ²) ≤ 1` for every complex density matrix `σ ≽ 0, tr(σ) = 1`. -/
theorem complex_density_purity_le_one (σ : Matrix J J ℂ) (hσ : σ.PosSemidef) (ht : σ.trace = 1) :
    (σ * σ).trace.re ≤ 1 := by
  let hH := hσ.isHermitian
  have htr_eig : (∑ i : J, hH.eigenvalues i) = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [ht] at h
    have hre := congrArg Complex.re h
    simpa [Complex.ofReal_sum] using hre.symm
  have hsq_eig : (σ * σ).trace = ∑ i : J, ((hH.eigenvalues i) ^ 2 : ℂ) := by
    have hspec := hH.spectral_theorem
    let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
    let D : Matrix J J ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hU : star U * U = 1 := by
      simp [U]
    have hσ_eq : σ = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
    have hsq : σ * σ = U * (D * D) * star U := by
      rw [hσ_eq]
      calc
        U * D * star U * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsq, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply, pow_two]
  have hre : (σ * σ).trace.re = ∑ i : J, (hH.eigenvalues i) ^ 2 := by
    rw [hsq_eig]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [hre]
  have hnn : ∀ i : J, 0 ≤ hH.eigenvalues i := hσ.eigenvalues_nonneg
  have hle : ∀ i : J, (hH.eigenvalues i) ^ 2 ≤ hH.eigenvalues i := by
    intro i
    have hi_le : hH.eigenvalues i ≤ 1 := by
      rw [← htr_eig]
      exact Finset.single_le_sum (fun j _ => hnn j) (mem_univ i)
    nlinarith [hnn i, hi_le]
  calc
    ∑ i : J, (hH.eigenvalues i) ^ 2 ≤ ∑ i : J, hH.eigenvalues i :=
      Finset.sum_le_sum fun i _ => hle i
    _ = 1 := htr_eig

/-- Appendix B (below Eq. (B18)): for any complex quantum state `σ` (`σ ≽ 0, tr(σ) = 1`),
`tr((σ - I/d)²) = tr(σ²) - 1/d ≤ 1 - 1/d ≤ 1`, giving dimension-independent complexity. -/
theorem state_centered_energy_le_one [Nonempty J] (σ : Matrix J J ℂ)
    (hσ : σ.PosSemidef) (ht : σ.trace = 1) :
    (complexCenter σ * complexCenter σ).trace.re =
        (σ * σ).trace.re - (Fintype.card J : ℝ)⁻¹ ∧
      (complexCenter σ * complexCenter σ).trace.re ≤ 1 - (Fintype.card J : ℝ)⁻¹ ∧
      (complexCenter σ * complexCenter σ).trace.re ≤ 1 := by
  have hd : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd_pos : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have htr_re : σ.trace.re = 1 := by rw [ht]; rfl
  have hexact : (complexCenter σ * complexCenter σ).trace.re =
      (σ * σ).trace.re - (Fintype.card J : ℝ)⁻¹ := by
    let c : ℝ := (Fintype.card J : ℝ)⁻¹
    have hcenter : complexCenter σ = σ - (c : ℂ) • (1 : Matrix J J ℂ) := by
      simp [complexCenter, htr_re, c, one_div]
    rw [hcenter]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, trace_sub, trace_smul, ht, trace_one,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, c]
    field_simp [hd]
    ring
  have hpurity := complex_density_purity_le_one σ hσ ht
  have hinv_pos : 0 < (Fintype.card J : ℝ)⁻¹ := inv_pos.mpr hd_pos
  exact ⟨hexact, by linarith, by linarith⟩

/-- Real symmetric density-matrix counterpart of the dimension-independent energy bound:
`tr((σ - I/d)²) = tr(σ²) - 1/d ≤ 1 - 1/d ≤ 1`. -/
theorem real_state_centered_energy_le_one [Nonempty J] (σ : Matrix J J ℝ)
    (hσ : σ.PosSemidef) (ht : σ.trace = 1) :
    (centered σ * centered σ).trace = (σ * σ).trace - (Fintype.card J : ℝ)⁻¹ ∧
      (centered σ * centered σ).trace ≤ 1 - (Fintype.card J : ℝ)⁻¹ ∧
      (centered σ * centered σ).trace ≤ 1 := by
  have hd : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd_pos : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hexact : (centered σ * centered σ).trace = (σ * σ).trace - (Fintype.card J : ℝ)⁻¹ := by
    have hcenter : centered σ = σ - ((Fintype.card J : ℝ)⁻¹) • (1 : Matrix J J ℝ) := by
      simp [centered, ht, one_div]
    rw [hcenter]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, trace_sub, trace_smul, ht, trace_one, smul_eq_mul, mul_one]
    field_simp [hd]
    ring
  have hpurity : (σ * σ).trace ≤ 1 := by
    have hsym : ∀ i j, σ j i = σ i j := fun i j => by
      simpa using congrFun (congrFun hσ.isHermitian i) j
    have htr_frob := QuadraticMatrix.frob_eq_trace_sq σ hsym
    have hle := density_frob_le hσ ht
    linarith
  have hinv_pos : 0 < (Fintype.card J : ℝ)⁻¹ := inv_pos.mpr hd_pos
  exact ⟨hexact, by linarith, by linarith⟩

end StateObservableEnergy

end QatlibClassicalShadows.Papers.EquatStabSh25.SampleMeanError
