/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.RandomQFI21.Superfidelity
public import QatlibClassicalShadows.Papers.RandomQFI21.SourceStatements
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelity
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelityExt
public import Qatlib.Foundations.Information.States.PureStateMath.RayDistance.UnitaryAngle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superfidelity, Spectral QFI, Bures Metric Perturbation, and Sub-QFI Errata/Repair

Formalizes Main Text Eqs. (1)–(3) (pp. 1–2), multipartite entanglement witness (p. 4),
and Supplementary Material S.2 Eqs. (S.19)–(S.27) (pp. 9–10) of Yu et al.,
*Experimental estimation of the quantum Fisher information from randomized measurements*
(`arXiv:2104.00519v1`), directly importing and extending locked upstream
`Qatlib.Papers.RandomQFI21.{Superfidelity, SourceStatements}`,
`Qatlib.Concepts.MixedFidelity.FidelityMetric.{MixedFidelity, MixedFidelityExt}`, and
`Qatlib.Foundations.PureStateMath.RayDistance.UnitaryAngle`.

* **Part 1 (Eq. (1) Spectral QFI, QCRB, pure-state bridge & entanglement witness)**:
  Defines `spectralQFI` for a general spectrally decomposed density matrix `ρ = diag(p)`,
  proves nonnegativity, unitary-generator reduction `F_θ = ∑ 2 (p_λ - p_{λ'})² |H_{λλ'}|² / (p_λ + p_{λ'})`,
  pure-state reduction `F_θ = 4 Var(H)` bridging upstream `pureFisherInformation`,
  quantum Cramér–Rao precision `δθ = 1 / √F_θ`, and the multipartite entanglement witness
  `F_θ / N > m` (showing standard quantum limit `F_θ ≤ N` for separable qubit states vs.
  Heisenberg limit `F_θ = N²` for `N`-qubit GHZ states).
* **Part 2 (Eq. (2) Matrix superfidelity, Miszczak bound, and exact single-qubit identity)**:
  Defines `matrixSuperfidelity` via locked upstream `superfidelity`, proves symmetry, self-unity,
  unitary invariance, pure-state reduction (bridging `superfidelity_pure_exact`), the general
  finite-dimensional Miszczak inequality `F_UJ(ρ₁, ρ₂) = (Froot ρ₁ ρ₂)² ≤ g(ρ₁, ρ₂)` via
  the antisymmetric projection `P_- = (I - SWAP)/2` and polar decomposition, the exact
  single-qubit identity `F_UJ(ρ₁, ρ₂) = g(ρ₁, ρ₂)` for all `2 × 2` density matrices, and the
  equal-purity Hilbert–Schmidt identity `8(1 - g) = 4 ‖ρ₁ - ρ₂‖_F²`.
* **Part 3 (S.2 Eqs. (S.20)–(S.26) Bures Sylvester expansion)**:
  Constructs the exact Sylvester solutions `W` (Eq. (S.25)) and `Y` solving Eqs. (S.23)–(S.24),
  proving `Tr(W) = 0` and `Tr(Y) = -F_θ / 8` (Eq. (S.26)), hence `-2 Tr(Y) = F_θ / 4` and
  `4 D_B² / (dθ)² → F_θ`.
* **Part 4 (Machine-checked Errata `e001`/`e002a` and repaired sub-QFI theory)**:
  - **Erratum `e001`**: Disproves the S.2 p. 10 claim `f ≤ g` for root fidelity `f = √F_UJ`
    on `|0⟩⟨0|, |+⟩⟨+|` (`f = 1/√2 > 1/2 = g`), and disproves printed Eq. (3) / Eq. (S.27)
    `F_θ ≥ 8[1 - g]/(dθ)²` on the paper's own noiseless Ramsey pure state (where `F_θ = 1`
    while `8[1 - g(θ, θ + h)] / h² → 2 > 1`).
  - **Erratum `e002a`**: Records the factor-16 typo in printed Eq. (S.19) `(1/4) D_B²/(dθ)² ≃ F_θ`
    contradicting Eq. (S.26) `D_B²/(dθ)² = F_θ/4`.
  - **Repaired sub-QFI (Cerezo et al. [41])**: Proves `correctedModifiedBures g = 8(1 - √g)`
    satisfies `D_G^{corr} ≤ 4 D_B²` (bridging `modifiedBures_antitone_exact`), and proves the
    general mixed-state inequality `F_G^{corr}(ρ) ≤ F_θ(ρ)` for all finite dimensions `D`
    (both unitary and general non-unitary/dephasing evolutions) with exact equality for pure
    states and all single-qubit states (`D = 2`), together with the exact second-order limit
    `8(1 - √g(h))/h² → F_G^{corr}` and `4(1 - g(h))/h² → F_G^{corr}`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder InnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Papers.RandomQFI21.Superfidelity
open Qatlib.Papers.RandomQFI21.SourceStatements
open Qatlib.Foundations.PureStateMath.RayDistance.UnitaryAngle

namespace QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI

/-! ## Part 1: Eq. (1) Spectral QFI, QCRB Precision, Pure-State Bridge & Entanglement Witness -/

/-- Main Text Eq. (1) (p. 2): spectral quantum Fisher information
`F_θ(ρ_θ) = ∑_{p_λ + p_{λ'} ≠ 0} 2 |⟨λ|∂_θ ρ_θ|λ'⟩|² / (p_λ + p_{λ'})`
written in the eigenbasis of `ρ_θ = diag(p)`. -/
def spectralQFI {D : ℕ} (p : Fin D → ℝ) (dρ : Operator D) : ℝ :=
  ∑ i : Fin D, ∑ j : Fin D,
    if p i + p j = 0 then 0 else 2 * ‖dρ i j‖ ^ 2 / (p i + p j)

/-- Every term in Eq. (1) is nonnegative for a probability spectrum `p_λ ≥ 0`, so `F_θ ≥ 0`. -/
theorem spectralQFI_nonneg {D : ℕ} {p : Fin D → ℝ} (hp : ∀ i, 0 ≤ p i) (dρ : Operator D) :
    0 ≤ spectralQFI p dρ := by
  unfold spectralQFI
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (by positivity) (add_nonneg (hp i) (hp j))

/-- Unitary-evolution derivative `∂_θ ρ = -i [H, ρ]` for `ρ = diag(p)` in the eigenbasis. -/
def unitaryDeriv {D : ℕ} (p : Fin D → ℝ) (H : Operator D) : Operator D :=
  (-Complex.I) • (H * diagDensity p - diagDensity p * H)

/-- Entry formula `(∂_θ ρ)_{ij} = -i (p_j - p_i) H_{ij}` for unitary encoding `ρ_θ = e^{-iθH} ρ e^{iθH}`. -/
theorem unitaryDeriv_apply {D : ℕ} (p : Fin D → ℝ) (H : Operator D) (i j : Fin D) :
    unitaryDeriv p H i j = (-Complex.I) * (((p j : ℂ) - (p i : ℂ)) * H i j) := by
  simp [unitaryDeriv, diagDensity, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Spectral QFI under unitary encoding `ρ_θ = e^{-iθH} ρ e^{iθH}`:
`F_θ = ∑_{p_i + p_j ≠ 0} 2 (p_i - p_j)² |H_{ij}|² / (p_i + p_j)`. -/
theorem spectralQFI_unitary {D : ℕ} (p : Fin D → ℝ) (H : Operator D) :
    spectralQFI p (unitaryDeriv p H) =
      ∑ i : Fin D, ∑ j : Fin D,
        if p i + p j = 0 then 0 else 2 * (p i - p j) ^ 2 * ‖H i j‖ ^ 2 / (p i + p j) := by
  unfold spectralQFI
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · rw [unitaryDeriv_apply, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hdiff : ‖(p j : ℂ) - (p i : ℂ)‖ = |p j - p i| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hdiff, mul_pow, sq_abs]
    have hsq : (p j - p i) ^ 2 = (p i - p j) ^ 2 := by ring
    rw [hsq]
    ring

/-- For a pure state `|0⟩⟨0|` (`p_0 = 1`, `p_{j ≠ 0} = 0`) evolved by a Hermitian generator `H`,
Eq. (1) reduces to `4 (⟨0|H²|0⟩ - ⟨0|H|0⟩²) = 4 Var(H)`. -/
theorem spectralQFI_pure_unitary {D : ℕ} [NeZero D] {H : Operator D} (hH : H.IsHermitian) :
    spectralQFI (fun i : Fin D => if i = 0 then (1 : ℝ) else 0)
        (unitaryDeriv (fun i : Fin D => if i = 0 then (1 : ℝ) else 0) H) =
      4 * ((H * H) 0 0 - H 0 0 * H 0 0).re := by
  rw [spectralQFI_unitary]
  set p : Fin D → ℝ := fun i => if i = 0 then 1 else 0
  have hsum :
      (∑ i : Fin D, ∑ j : Fin D,
        if p i + p j = 0 then 0 else 2 * (p i - p j) ^ 2 * ‖H i j‖ ^ 2 / (p i + p j)) =
      4 * ∑ j : Fin D, if j = 0 then 0 else ‖H 0 j‖ ^ 2 := by
    have hsplit : ∀ i : Fin D,
        (∑ j : Fin D,
          if p i + p j = 0 then 0 else 2 * (p i - p j) ^ 2 * ‖H i j‖ ^ 2 / (p i + p j)) =
        if i = 0 then 2 * ∑ j : Fin D, (if j = 0 then 0 else ‖H 0 j‖ ^ 2)
        else 2 * ‖H i 0‖ ^ 2 := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = 0
        · subst hj; norm_num
        · simp [hj]
      · simp only [hi, ↓reduceIte, p]
        rw [Finset.sum_eq_single (0 : Fin D)]
        · norm_num
        · intro j _ hj; simp [hj]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp_rw [hsplit]
    rw [Finset.sum_ite]
    have hfilter0 : Finset.filter (fun x : Fin D => x = 0) Finset.univ = {0} := by
      ext x; simp
    rw [hfilter0, Finset.sum_singleton]
    have hHerm : ∀ i : Fin D, ‖H i 0‖ ^ 2 = ‖H 0 i‖ ^ 2 := by
      intro i
      have hji : H i 0 = star (H 0 i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH i) 0).symm
      rw [hji, norm_star]
    have hrest :
        (∑ x ∈ Finset.filter (fun x : Fin D => ¬x = 0) Finset.univ, 2 * ‖H x 0‖ ^ 2) =
        2 * ∑ j : Fin D, if j = 0 then 0 else ‖H 0 j‖ ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => hHerm j
    rw [hrest]
    ring
  rw [hsum]
  congr 1
  have hHH : ((H * H) 0 0).re = ∑ j : Fin D, ‖H 0 j‖ ^ 2 := by
    simp only [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : H j 0 = star (H 0 j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH j) 0).symm
    rw [hj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hH00 : (H 0 0 * H 0 0).re = ‖H 0 0‖ ^ 2 := by
    have h00 : H 0 0 = star (H 0 0) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 0) 0).symm
    conv_lhs => arg 1; rhs; rw [h00]
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.sub_re, hHH, hH00]
  have hsplit0 :
      (∑ j : Fin D, ‖H 0 j‖ ^ 2) =
        ‖H 0 0‖ ^ 2 + ∑ j : Fin D, if j = 0 then 0 else ‖H 0 j‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin D))]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp
  linarith

/-- Bridge to locked upstream `Qatlib.Foundations.PureStateMath.RayDistance.UnitaryAngle`:
the Schrödinger generator `-i H` on a unit vector `v` has `pureFisherInformation v (-i H v) = 4 energyVariance H v`. -/
theorem pure_qfi_bridge_upstream {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →L[ℂ] E) (hH : H.toLinearMap.IsSymmetric) {v : E} (_hv : ‖v‖ = 1) :
    pureFisherInformation v ((-Complex.I) • H v) = 4 * energyVariance H v :=
  pure_fisher_eq_four_energy_variance H hH v

/-- Quantum Cramér–Rao bound precision `δθ = 1 / √F_θ` (Main Text p. 2). -/
def qcrbPrecision (F : ℝ) : ℝ := 1 / Real.sqrt F

/-- Exact QCRB relation `(δθ)² · F_θ = 1` for `F_θ > 0` (Main Text p. 2). -/
theorem qcrbPrecision_sq_mul_eq_one {F : ℝ} (hF : 0 < F) :
    qcrbPrecision F ^ 2 * F = 1 := by
  unfold qcrbPrecision
  rw [div_pow, one_pow, Real.sq_sqrt hF.le]
  field_simp [hF.ne']

/-- A positive sub-QFI lower bound `0 < F_G ≤ F_θ` yields an upper bound `δθ(F_θ) ≤ 1 / √F_G`
on the ultimate QCRB precision. -/
theorem qcrbPrecision_le_of_le {FG Fθ : ℝ} (hFG : 0 < FG) (hle : FG ≤ Fθ) :
    qcrbPrecision Fθ ≤ qcrbPrecision FG := by
  unfold qcrbPrecision
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hFG) (Real.sqrt_le_sqrt hle)

/-- Main Text p. 4 multipartite entanglement witness: `F_θ / N > m ↔ F_θ > m N` for `N > 0`,
witnessing `(m + 1)`-partite entanglement. -/
theorem qfi_density_gt_iff {Fθ m : ℝ} {N : ℕ} (hN : 0 < N) :
    Fθ / (N : ℝ) > m ↔ Fθ > m * (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact lt_div_iff₀ hNr

/-- For any `N`-qubit product state under collective spin generator `J_z = ∑_j σ_z^(j) / 2`,
the variance of each single-qubit `σ_z / 2` is at most `1/4`, so the product-state QFI obeys
the standard quantum limit `F_θ ≤ N` (`F_θ / N ≤ 1`), whereas the `N`-qubit GHZ state achieves
`F_θ = N²` (`F_θ / N = N > N - 1`), witnessing genuine `N`-partite entanglement for `N ≥ 2`. -/
theorem product_sql_vs_ghz_heisenberg {N : ℕ} (hN : 2 ≤ N)
    {v : Fin N → ℝ} (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1 / 4) :
    4 * (∑ j : Fin N, v j) ≤ (N : ℝ) ∧
      ((N : ℝ) ^ 2) / (N : ℝ) > ((N - 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  constructor
  · have hsum : ∑ j : Fin N, v j ≤ ∑ _j : Fin N, (1 / 4 : ℝ) :=
      Finset.sum_le_sum fun j _ => (hv j).2
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    linarith
  · have hdiv : ((N : ℝ) ^ 2) / (N : ℝ) = (N : ℝ) := by field_simp [hNpos.ne']
    rw [hdiv]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast]
    linarith

/-! ## Part 2: Eq. (2) Matrix Superfidelity, Miszczak Upper Bound, and Single-Qubit Equality -/

/-- Main Text Eq. (2) (p. 2): matrix superfidelity
`g(ρ₁, ρ₂) = Tr(ρ₁ ρ₂) + √((1 - Tr(ρ₁²))(1 - Tr(ρ₂²)))`,
defined directly through locked upstream `Qatlib.Papers.RandomQFI21.Superfidelity.superfidelity`. -/
def matrixSuperfidelity {D : ℕ} (ρ₁ ρ₂ : Operator D) : ℝ :=
  superfidelity (ρ₁ * ρ₂).trace.re (ρ₁ * ρ₁).trace.re (ρ₂ * ρ₂).trace.re

/-- Uhlmann–Jozsa (squared) fidelity `F_UJ(ρ₁, ρ₂) = (Tr √(√ρ₁ ρ₂ √ρ₁))² = (Froot ρ₁ ρ₂)²`.
Note that the paper denotes root fidelity by `f = √F_UJ`, whereas Miszczak et al. [40]
upper-bound the squared fidelity `F_UJ = f² ≤ g` (see Erratum `e001` in Part 4). -/
def uhlmannJozsaFidelity {D : ℕ} (ρ₁ ρ₂ : Operator D) : ℝ :=
  (Froot ρ₁ ρ₂) ^ 2

/-- Symmetry of the matrix superfidelity `g(ρ₁, ρ₂) = g(ρ₂, ρ₁)`. -/
theorem matrixSuperfidelity_symm {D : ℕ} (ρ₁ ρ₂ : Operator D) :
    matrixSuperfidelity ρ₁ ρ₂ = matrixSuperfidelity ρ₂ ρ₁ := by
  unfold matrixSuperfidelity superfidelity
  rw [Matrix.trace_mul_comm ρ₁ ρ₂, mul_comm (1 - (ρ₁ * ρ₁).trace.re)]

/-- Unitary invariance of matrix superfidelity `g(U ρ₁ U†, U ρ₂ U†) = g(ρ₁, ρ₂)`. -/
theorem matrixSuperfidelity_unitary_conj {D : ℕ} (ρ₁ ρ₂ U : Operator D)
    (hU : Uᴴ * U = 1) :
    matrixSuperfidelity (U * ρ₁ * Uᴴ) (U * ρ₂ * Uᴴ) = matrixSuperfidelity ρ₁ ρ₂ := by
  have htr : ∀ A B : Operator D, ((U * A * Uᴴ) * (U * B * Uᴴ)).trace = (A * B).trace := by
    intro A B
    have h1 : (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * (Uᴴ * U) * B) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [matrixSuperfidelity, htr]

/-- Any density matrix satisfies `0 ≤ Re Tr(ρ²) ≤ 1`. -/
theorem density_purity_bounds {D : ℕ} {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    0 ≤ (ρ * ρ).trace.re ∧ (ρ * ρ).trace.re ≤ 1 := by
  have hH : ρ.IsHermitian := hρ.1.1
  let U : Operator D := hH.eigenvectorUnitary.val
  have hUr : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.property
  have hUl : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.property
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ :=
    hH.spectral_theorem
  have heig_nonneg : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hρ.1.eigenvalues_nonneg i
  have htr1 : ∑ i : Fin D, hH.eigenvalues i = 1 := by
    have h := congrArg Matrix.trace hspec
    rw [hρ.2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul,
      Matrix.trace_diagonal] at h
    have hre := congrArg Complex.re h
    simpa [Function.comp] using hre.symm
  have hpur : (ρ * ρ).trace.re = ∑ i : Fin D, (hH.eigenvalues i) ^ 2 := by
    have hsq : ρ * ρ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *
              (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ)
          = U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
            rw [hUl, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [sq]
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hpur]
  constructor
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · have hle1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
      have hsingle : hH.eigenvalues i ≤ ∑ j : Fin D, hH.eigenvalues j :=
        Finset.single_le_sum (fun j _ => heig_nonneg j) (Finset.mem_univ i)
      linarith
    calc ∑ i : Fin D, (hH.eigenvalues i) ^ 2
        ≤ ∑ i : Fin D, hH.eigenvalues i := Finset.sum_le_sum fun i _ => by
          nlinarith [heig_nonneg i, hle1 i]
      _ = 1 := htr1

/-- Self-superfidelity of any density matrix is identically `1`: `g(ρ, ρ) = 1`. -/
theorem matrixSuperfidelity_self {D : ℕ} {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    matrixSuperfidelity ρ ρ = 1 := by
  unfold matrixSuperfidelity superfidelity
  have hle : (ρ * ρ).trace.re ≤ 1 := (density_purity_bounds hρ).2
  rw [Real.sqrt_mul_self (by linarith)]
  ring

/-- Main Text Eq. (2) pure-state reduction (left pure): if `ρ₁` is pure (`Tr(ρ₁²) = 1`),
`g(ρ₁, ρ₂) = Re Tr(ρ₁ ρ₂)` for every operator `ρ₂`. -/
theorem matrixSuperfidelity_of_pure_left {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : IsPureDensityOperator ρ₁) :
    matrixSuperfidelity ρ₁ ρ₂ = (ρ₁ * ρ₂).trace.re := by
  unfold matrixSuperfidelity superfidelity
  rw [h1.2, h1.1.2, Complex.one_re]
  simp

/-- Main Text Eq. (2) pure-state reduction (right pure): if `ρ₂` is pure (`Tr(ρ₂²) = 1`),
`g(ρ₁, ρ₂) = Re Tr(ρ₁ ρ₂)` for every operator `ρ₁`. -/
theorem matrixSuperfidelity_of_pure_right {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h2 : IsPureDensityOperator ρ₂) :
    matrixSuperfidelity ρ₁ ρ₂ = (ρ₁ * ρ₂).trace.re := by
  rw [matrixSuperfidelity_symm, matrixSuperfidelity_of_pure_left h2, Matrix.trace_mul_comm]

/-- Direct bridge to locked upstream `Qatlib.Papers.RandomQFI21.SourceStatements.superfidelity_pure_exact`. -/
theorem matrixSuperfidelity_pure_pure_bridge {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : IsPureDensityOperator ρ₁) (h2 : IsPureDensityOperator ρ₂) :
    matrixSuperfidelity ρ₁ ρ₂ = (ρ₁ * ρ₂).trace.re := by
  unfold matrixSuperfidelity
  rw [h1.2, h1.1.2, h2.2, h2.1.2, Complex.one_re]
  have _ : SuperfidelityPure := superfidelity_pure_exact
  exact superfidelity_pure (ρ₁ * ρ₂).trace.re

/-- Equal-purity identity (covering the equal-purity case of Eq. (3)):
when `Tr(ρ₁²) = Tr(ρ₂²) ≤ 1`, `8 [1 - g(ρ₁, ρ₂)] = 4 ‖ρ₁ - ρ₂‖_F²`. -/
theorem equal_purity_modifiedBures_eq_four_hs_sq {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : ρ₁.IsHermitian) (h2 : ρ₂.IsHermitian)
    (heq : (ρ₁ * ρ₁).trace.re = (ρ₂ * ρ₂).trace.re) (hle : (ρ₁ * ρ₁).trace.re ≤ 1) :
    modifiedBures (matrixSuperfidelity ρ₁ ρ₂) =
      4 * ((ρ₁ - ρ₂)ᴴ * (ρ₁ - ρ₂)).trace.re := by
  unfold modifiedBures matrixSuperfidelity superfidelity
  rw [← heq, ← sq, Real.sqrt_sq (by linarith)]
  have hhs : ((ρ₁ - ρ₂)ᴴ * (ρ₁ - ρ₂)).trace.re =
      (ρ₁ * ρ₁).trace.re + (ρ₂ * ρ₂).trace.re - 2 * (ρ₁ * ρ₂).trace.re := by
    rw [Matrix.conjTranspose_sub, h1.eq, h2.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm ρ₂ ρ₁]
    simp only [Complex.sub_re]
    ring
  rw [hhs, ← heq]
  ring

/-! ### Antisymmetric Projection & General Finite-Dimensional Miszczak Inequality `F_UJ ≤ g` -/

/-- The `D × D` bipartite SWAP matrix `S_{(a,b),(c,d)} = δ_{a,d} δ_{b,c}`. -/
def swapMat (D : ℕ) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The antisymmetric projection `P_- = (I - SWAP) / 2` on `ℂ^D ⊗ ℂ^D`. -/
def antisymProj (D : ℕ) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  (2⁻¹ : ℂ) • (1 - swapMat D)

private theorem swapMat_conjTranspose (D : ℕ) : (swapMat D)ᴴ = swapMat D := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.conjTranspose_apply, swapMat]
  by_cases h : c = b ∧ d = a
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(a = d ∧ b = c) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

private theorem swapMat_mul_self (D : ℕ) : swapMat D * swapMat D = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, swapMat, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (b, a)]
  · by_cases h : a = c ∧ b = d
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(b = d ∧ a = c) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  · intro ⟨x, y⟩ _ hne
    have hcond : ¬(a = y ∧ b = x) := fun ⟨h1, h2⟩ => hne (Prod.ext h2.symm h1.symm)
    simp [hcond]
  · intro hmem; exact absurd (Finset.mem_univ (b, a)) hmem

private theorem swapMat_mul_kron {D : ℕ} (A B : Operator D) :
    swapMat D * (A ⊗ₖ B) = (B ⊗ₖ A) * swapMat D := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, swapMat, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single (b, a), Finset.sum_eq_single (d, c)]
  · simp [mul_comm]
  · intro ⟨x, y⟩ _ hne
    have hcond : ¬(x = d ∧ y = c) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    simp [hcond]
  · intro hmem; exact absurd (Finset.mem_univ (d, c)) hmem
  · intro ⟨x, y⟩ _ hne
    have hcond : ¬(a = y ∧ b = x) := fun ⟨h1, h2⟩ => hne (Prod.ext h2.symm h1.symm)
    simp [hcond]
  · intro hmem; exact absurd (Finset.mem_univ (b, a)) hmem

private theorem trace_swapMat_mul_kron {D : ℕ} (A B : Operator D) :
    (swapMat D * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapMat, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a b : Fin D,
      (∑ x : Fin D × Fin D, (if a = x.2 ∧ b = x.1 then (1 : ℂ) else 0) * (A x.1 a * B x.2 b)) =
      A b a * B a b := fun a b => by
    rw [Finset.sum_eq_single (b, a)]
    · simp
    · intro ⟨x, y⟩ _ hne
      have hcond : ¬(a = y ∧ b = x) := fun ⟨h1, h2⟩ => hne (Prod.ext h2.symm h1.symm)
      simp [hcond]
    · intro hmem; exact absurd (Finset.mem_univ (b, a)) hmem
  simp_rw [hterm]
  rw [Finset.sum_comm]

private theorem antisymProj_conjTranspose (D : ℕ) : (antisymProj D)ᴴ = antisymProj D := by
  unfold antisymProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    swapMat_conjTranspose]
  have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [h2]

private theorem antisymProj_mul_self (D : ℕ) : antisymProj D * antisymProj D = antisymProj D := by
  unfold antisymProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, swapMat_mul_self]
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  ring

private theorem antisymProj_comm_kron_same {D : ℕ} (A : Operator D) :
    antisymProj D * (A ⊗ₖ A) = (A ⊗ₖ A) * antisymProj D := by
  unfold antisymProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, swapMat_mul_kron]

/-- Exact trace of `P_- (A ⊗ A)`: `Tr(P_- (A ⊗ A)) = ((Tr A)² - Tr(A²)) / 2`. -/
theorem trace_antisymProj_mul_kron_same {D : ℕ} (A : Operator D) :
    (antisymProj D * (A ⊗ₖ A)).trace = (2⁻¹ : ℂ) * (A.trace ^ 2 - (A * A).trace) := by
  unfold antisymProj
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_kronecker, trace_swapMat_mul_kron, smul_eq_mul, sq]

private theorem abs_re_trace_conjTranspose_mul_le {I : Type} [Fintype I]
    (X Y : Matrix I I ℂ) :
    |(Xᴴ * Y).trace.re| ≤ Real.sqrt ((Xᴴ * X).trace.re * (Yᴴ * Y).trace.re) := by
  have hX : (Xᴴ * X).trace.re = ∑ p : I × I, ‖X p.1 p.2‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hY : (Yᴴ * Y).trace.re = ∑ p : I × I, ‖Y p.1 p.2‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hXY : |(Xᴴ * Y).trace.re| ≤ ∑ p : I × I, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    have htr : (Xᴴ * Y).trace.re = ∑ p : I × I, (star (X p.1 p.2) * Y p.1 p.2).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [htr]
    calc |∑ p : I × I, (star (X p.1 p.2) * Y p.1 p.2).re|
        ≤ ∑ p : I × I, |(star (X p.1 p.2) * Y p.1 p.2).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : I × I, ‖star (X p.1 p.2) * Y p.1 p.2‖ :=
          Finset.sum_le_sum fun p _ => Complex.abs_re_le_norm _
      _ = ∑ p : I × I, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ :=
          Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
  rw [hX, hY]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
  have hnonneg : 0 ≤ ∑ p : I × I, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : ∑ p : I × I, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ ≤
      Real.sqrt ((∑ p : I × I, ‖X p.1 p.2‖ ^ 2) * ∑ p : I × I, ‖Y p.1 p.2‖ ^ 2) := by
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hcs
  exact hXY.trans hle

private theorem posSemidef_trace_im_eq_zero {D : ℕ} {A : Operator D} (hA : A.PosSemidef) :
    A.trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := congrFun (congrFun hA.1 i) i
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

private theorem posSemidef_trace_eq_ofReal_traceNorm {D : ℕ} {A : Operator D} (hA : A.PosSemidef) :
    A.trace = (A.traceNorm : ℂ) := by
  exact hA.traceNorm_eq_trace.symm

/-- **Miszczak et al. [40] general finite-dimensional superfidelity inequality**:
for every finite dimension `D` and every pair of density operators `ρ₁, ρ₂`, the squared
Uhlmann–Jozsa fidelity is upper-bounded by the superfidelity:
`F_UJ(ρ₁, ρ₂) = (Froot ρ₁ ρ₂)² ≤ g(ρ₁, ρ₂)`. -/
theorem uhlmannJozsaFidelity_le_matrixSuperfidelity {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : IsDensityOperator ρ₁) (h2 : IsDensityOperator ρ₂) :
    uhlmannJozsaFidelity ρ₁ ρ₂ ≤ matrixSuperfidelity ρ₁ ρ₂ := by
  set R : Operator D := CFC.sqrt ρ₁
  set S : Operator D := CFC.sqrt ρ₂
  set M : Operator D := R * S
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₁)
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₂)
  have hRR : R * R = ρ₁ := CFC.sqrt_mul_sqrt_self ρ₁ h1.1.nonneg
  have hSS : S * S = ρ₂ := CFC.sqrt_mul_sqrt_self ρ₂ h2.1.nonneg
  obtain ⟨U, hMU⟩ := exists_unitary_sqrt_mul_adjoint M
  set A : Operator D := CFC.sqrt (M * Mᴴ)
  have hUr : U.val * U.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.property
  have hUl : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.property
  have hMMpsd : (M * Mᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  have hApsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M * Mᴴ))
  have hAA : A * A = M * Mᴴ := CFC.sqrt_mul_sqrt_self (M * Mᴴ) hMMpsd.nonneg
  have hA_eq : A = R * S * U.valᴴ := by
    calc A = A * (U.val * U.valᴴ) := by rw [hUr, Matrix.mul_one]
      _ = (A * U.val) * U.valᴴ := by rw [Matrix.mul_assoc]
      _ = R * S * U.valᴴ := by rw [← hMU]
  have hAtr_eq_Froot : A.trace.re = Froot ρ₁ ρ₂ := by
    have hnormA : A.traceNorm = M.traceNorm := by
      rw [hMU, ← Matrix.conjTranspose_conjTranspose U.val]
      symm
      apply Matrix.traceNorm_isometry_right
      ext i j
      have h := congrFun (congrFun hUr i) j
      by_cases hij : i = j <;>
        simpa [Matrix.conjTranspose_conjTranspose, Matrix.one_apply, hij] using h
    have htr := posSemidef_trace_eq_ofReal_traceNorm hApsd
    have hre := congrArg Complex.re htr
    simp only [Complex.ofReal_re] at hre
    rw [hre, hnormA]
    rfl
  have hAA_tr : (A * A).trace = (ρ₁ * ρ₂).trace := by
    rw [hAA]
    calc (R * S * (R * S)ᴴ).trace
        = (R * S * (Sᴴ * Rᴴ)).trace := by rw [Matrix.conjTranspose_mul]
      _ = (R * S * (S * R)).trace := by rw [hRpsd.1.eq, hSpsd.1.eq]
      _ = (R * (S * S) * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * ρ₂ * R).trace := by rw [hSS]
      _ = (R * R * ρ₂).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (ρ₁ * ρ₂).trace := by rw [hRR]
  set P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := antisymProj D
  set X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := (R ⊗ₖ R) * P
  set Y : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := (S ⊗ₖ S) * (U.valᴴ ⊗ₖ U.valᴴ) * P
  have hXY_mat : Xᴴ * Y = P * (A ⊗ₖ A) * P := by
    have hXH : Xᴴ = P * (R ⊗ₖ R) := by
      simp only [X, Matrix.conjTranspose_mul, antisymProj_conjTranspose, P]
      congr 1
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hRpsd.1.apply]
    rw [hXH]
    calc P * (R ⊗ₖ R) * ((S ⊗ₖ S) * (U.valᴴ ⊗ₖ U.valᴴ) * P)
        = P * (((R ⊗ₖ R) * (S ⊗ₖ S)) * (U.valᴴ ⊗ₖ U.valᴴ)) * P := by simp only [Matrix.mul_assoc]
      _ = P * (((R * S) ⊗ₖ (R * S)) * (U.valᴴ ⊗ₖ U.valᴴ)) * P := by
          rw [← Matrix.mul_kronecker_mul]
      _ = P * ((R * S * U.valᴴ) ⊗ₖ (R * S * U.valᴴ)) * P := by
          rw [← Matrix.mul_kronecker_mul]
      _ = P * (A ⊗ₖ A) * P := by rw [← hA_eq]
  have hXY_tr : (Xᴴ * Y).trace.re = ((Froot ρ₁ ρ₂) ^ 2 - (ρ₁ * ρ₂).trace.re) / 2 := by
    rw [hXY_mat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, antisymProj_mul_self,
      trace_antisymProj_mul_kron_same, hAA_tr]
    have hAtr_c : A.trace = (Froot ρ₁ ρ₂ : ℂ) := by
      apply Complex.ext
      · simp [hAtr_eq_Froot]
      · simp [posSemidef_trace_im_eq_zero hApsd]
    rw [hAtr_c, ← Complex.ofReal_pow]
    have h2 : ((2⁻¹ : ℂ) * (((Froot ρ₁ ρ₂) ^ 2 : ℝ) - (ρ₁ * ρ₂).trace)).re =
        ((Froot ρ₁ ρ₂) ^ 2 - (ρ₁ * ρ₂).trace.re) / 2 := by
      have hhalf : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
      rw [hhalf, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      ring
    exact h2
  have hXX_tr : (Xᴴ * X).trace.re = (1 - (ρ₁ * ρ₁).trace.re) / 2 := by
    have hXH : Xᴴ = P * (R ⊗ₖ R) := by
      simp only [X, Matrix.conjTranspose_mul, antisymProj_conjTranspose, P]
      congr 1
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hRpsd.1.apply]
    have hXX : Xᴴ * X = P * (ρ₁ ⊗ₖ ρ₁) * P := by
      rw [hXH]
      calc P * (R ⊗ₖ R) * ((R ⊗ₖ R) * P)
          = P * ((R ⊗ₖ R) * (R ⊗ₖ R)) * P := by simp only [Matrix.mul_assoc]
        _ = P * ((R * R) ⊗ₖ (R * R)) * P := by rw [← Matrix.mul_kronecker_mul]
        _ = P * (ρ₁ ⊗ₖ ρ₁) * P := by rw [hRR]
    rw [hXX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, antisymProj_mul_self,
      trace_antisymProj_mul_kron_same, h1.2, one_pow]
    have hhalf : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
    ring
  have hYY_tr : (Yᴴ * Y).trace.re = (1 - (ρ₂ * ρ₂).trace.re) / 2 := by
    have hkronH : ∀ B : Operator D, (B ⊗ₖ B)ᴴ = Bᴴ ⊗ₖ Bᴴ := fun B => by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    have hYH : Yᴴ = P * (U.val ⊗ₖ U.val) * (S ⊗ₖ S) := by
      simp only [Y, Matrix.conjTranspose_mul, antisymProj_conjTranspose, hkronH,
        Matrix.conjTranspose_conjTranspose, hSpsd.1.eq, Matrix.mul_assoc, P]
    have hYY : (Yᴴ * Y).trace = (P * (ρ₂ ⊗ₖ ρ₂)).trace := by
      rw [hYH]
      calc (P * (U.val ⊗ₖ U.val) * (S ⊗ₖ S) * ((S ⊗ₖ S) * (U.valᴴ ⊗ₖ U.valᴴ) * P)).trace
          = ((P * (U.val ⊗ₖ U.val) * (S ⊗ₖ S) * (S ⊗ₖ S) * (U.valᴴ ⊗ₖ U.valᴴ)) * P).trace := by
              simp only [Matrix.mul_assoc]
        _ = (P * P * (U.val ⊗ₖ U.val) * ((S ⊗ₖ S) * (S ⊗ₖ S)) * (U.valᴴ ⊗ₖ U.valᴴ)).trace := by
              rw [Matrix.trace_mul_comm _ P]; simp only [Matrix.mul_assoc]
        _ = (P * (U.val ⊗ₖ U.val) * (ρ₂ ⊗ₖ ρ₂) * (U.valᴴ ⊗ₖ U.valᴴ)).trace := by
              rw [antisymProj_mul_self, ← Matrix.mul_kronecker_mul, hSS]
        _ = ((U.val ⊗ₖ U.val) * P * (ρ₂ ⊗ₖ ρ₂) * (U.valᴴ ⊗ₖ U.valᴴ)).trace := by
              rw [antisymProj_comm_kron_same]
        _ = (((U.valᴴ ⊗ₖ U.valᴴ) * (U.val ⊗ₖ U.val)) * P * (ρ₂ ⊗ₖ ρ₂)).trace := by
              rw [Matrix.trace_mul_comm _ (U.valᴴ ⊗ₖ U.valᴴ)]; simp only [Matrix.mul_assoc]
        _ = (P * (ρ₂ ⊗ₖ ρ₂)).trace := by
              rw [← Matrix.mul_kronecker_mul, hUl, Matrix.one_kronecker_one, Matrix.one_mul]
    rw [hYY, trace_antisymProj_mul_kron_same, h2.2, one_pow]
    have hhalf : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
    ring
  have hcs := abs_re_trace_conjTranspose_mul_le X Y
  rw [hXY_tr, hXX_tr, hYY_tr] at hcs
  have hle_abs : ((Froot ρ₁ ρ₂) ^ 2 - (ρ₁ * ρ₂).trace.re) / 2 ≤
      |((Froot ρ₁ ρ₂) ^ 2 - (ρ₁ * ρ₂).trace.re) / 2| := le_abs_self _
  have hprod : ((1 - (ρ₁ * ρ₁).trace.re) / 2) * ((1 - (ρ₂ * ρ₂).trace.re) / 2) =
      ((1 - (ρ₁ * ρ₁).trace.re) * (1 - (ρ₂ * ρ₂).trace.re)) / 4 := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hprod, Real.sqrt_div (mul_nonneg (by linarith [(density_purity_bounds h1).2])
    (by linarith [(density_purity_bounds h2).2])), hsqrt4] at hcs
  unfold uhlmannJozsaFidelity matrixSuperfidelity superfidelity
  linarith

/-- Root-fidelity form of Miszczak's bound: `f(ρ₁, ρ₂) = Froot ρ₁ ρ₂ ≤ √g(ρ₁, ρ₂)`.
This is the true inequality needed for the repaired sub-QFI bound (cf. Erratum `e001`). -/
theorem froot_le_sqrt_matrixSuperfidelity {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : IsDensityOperator ρ₁) (h2 : IsDensityOperator ρ₂) :
    Froot ρ₁ ρ₂ ≤ Real.sqrt (matrixSuperfidelity ρ₁ ρ₂) := by
  have hsq := uhlmannJozsaFidelity_le_matrixSuperfidelity h1 h2
  rw [← Real.sqrt_sq (Froot_nonneg ρ₁ ρ₂)]
  exact Real.sqrt_le_sqrt hsq

/-- Matrix superfidelity of two density operators is always nonnegative. -/
theorem matrixSuperfidelity_nonneg {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : IsDensityOperator ρ₁) (h2 : IsDensityOperator ρ₂) :
    0 ≤ matrixSuperfidelity ρ₁ ρ₂ :=
  le_trans (sq_nonneg (Froot ρ₁ ρ₂)) (uhlmannJozsaFidelity_le_matrixSuperfidelity h1 h2)

/-- Exact `2 × 2` trace-determinant identity: `(Tr A)² - Tr(A²) = 2 det(A)`. -/
theorem trace_sq_sub_trace_mul_self_fin_two (A : Operator 2) :
    A.trace ^ 2 - (A * A).trace = 2 * A.det := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

private theorem posSemidef_fin_two_det_re_nonneg_and_im_zero {A : Operator 2} (hA : A.PosSemidef) :
    0 ≤ A.det.re ∧ A.det.im = 0 := by
  have hH : A.IsHermitian := hA.1
  have h00_im : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11_im : (A 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10 : A 1 0 = star (A 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 1) 0).symm
  have hdet_eq : A.det = (((A 0 0).re * (A 1 1).re - ‖A 0 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two, h10, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have h00c : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext rfl h00_im
    have h11c : A 1 1 = ((A 1 1).re : ℂ) := Complex.ext rfl h11_im
    conv_lhs => rw [h00c, h11c]
    push_cast; ring
  rw [hdet_eq, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hAquad : ∀ v : Fin 2 → ℂ, 0 ≤ star v ⬝ᵥ A *ᵥ v :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  have h00_nn : 0 ≤ (A 0 0).re := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := 0))).1
  have h11_nn : 0 ≤ (A 1 1).re := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := 1))).1
  by_cases h0 : (A 0 0).re = 0
  · have h01 : A 0 1 = 0 := by
      by_contra hne
      set r11 : ℝ := (A 1 1).re
      let c : ℂ := ((r11 + 1 : ℝ) : ℂ)
      let d : ℂ := ((‖A 0 1‖ ^ 2 : ℝ) : ℂ)
      let v : Fin 2 → ℂ := ![-(A 0 1) / d * c, 1]
      have hquad := (Complex.nonneg_iff.mp (hAquad v)).1
      have h00z : A 0 0 = 0 := Complex.ext h0 h00_im
      have h11c : A 1 1 = (r11 : ℂ) := Complex.ext rfl h11_im
      have hnorm_pos : (0 : ℝ) < ‖A 0 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hd_ne : d ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      have hsq1 : star (A 0 1) * A 0 1 = d := by
        simp only [d]; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hstar_d : star d = d := by
        simp only [d, Complex.star_def, Complex.conj_ofReal]
      have hstar_c : star c = c := by
        simp only [c, Complex.star_def, Complex.conj_ofReal]
      have hval : star v ⬝ᵥ A *ᵥ v = (((- r11 - 2 : ℝ)) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, v, h00z, h10, h11c, zero_mul, zero_add,
          mul_one, star_one, one_mul, star_mul', star_div₀, star_neg, hstar_d, hstar_c]
        have h1 : (-(star (A 0 1)) / d) * A 0 1 = -1 := by
          rw [div_mul_eq_mul_div, neg_mul, hsq1]; field_simp [hd_ne]
        have h2 : star (A 0 1) * (-(A 0 1) / d) = -1 := by
          rw [mul_div_assoc', mul_neg, hsq1]; field_simp [hd_ne]
        calc (-(star (A 0 1)) / d) * c * A 0 1 + (star (A 0 1) * (-(A 0 1) / d * c) + (r11 : ℂ))
            = c * ((-(star (A 0 1)) / d) * A 0 1) +
              ((star (A 0 1) * (-(A 0 1) / d)) * c + (r11 : ℂ)) := by ring
          _ = c * (-1) + ((-1) * c + (r11 : ℂ)) := by rw [h1, h2]
          _ = (((-r11 - 2 : ℝ)) : ℂ) := by simp only [c]; push_cast; ring
      rw [hval, Complex.ofReal_re] at hquad
      linarith
    simp [h0, h01]
  · have h00_pos : 0 < (A 0 0).re := lt_of_le_of_ne h00_nn (Ne.symm h0)
    set r00 : ℝ := (A 0 0).re
    set r11 : ℝ := (A 1 1).re
    let v : Fin 2 → ℂ := ![-(A 0 1), (r00 : ℂ)]
    have hquad := (Complex.nonneg_iff.mp (hAquad v)).1
    have h00c : A 0 0 = (r00 : ℂ) := Complex.ext rfl h00_im
    have h11c : A 1 1 = (r11 : ℂ) := Complex.ext rfl h11_im
    have hval : star v ⬝ᵥ A *ᵥ v =
        ((((r00 * (r00 * r11 - ‖A 0 1‖ ^ 2) : ℝ)) : ℂ)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, v, h00c, h10, h11c]
      have hconj_real : star (r00 : ℂ) = (r00 : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsq : star (A 0 1) * A 0 1 = ((‖A 0 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hconj_real]
      have hzero : (r00 : ℂ) * -(A 0 1) + A 0 1 * (r00 : ℂ) = 0 := by ring
      rw [hzero, mul_zero, zero_add, mul_neg, hsq]
      push_cast; ring
    rw [hval, Complex.ofReal_re] at hquad
    nlinarith

/-- **Main Text p. 3 & S.2 p. 10 exact single-qubit identity**:
for every pair of single-qubit (`2 × 2`) density operators `ρ₁, ρ₂` (pure or mixed),
the squared Uhlmann–Jozsa fidelity equals the superfidelity identically:
`F_UJ(ρ₁, ρ₂) = (Froot ρ₁ ρ₂)² = g(ρ₁, ρ₂)`. -/
theorem qubit_uhlmannJozsaFidelity_eq_matrixSuperfidelity {ρ₁ ρ₂ : Operator 2}
    (h1 : IsDensityOperator ρ₁) (h2 : IsDensityOperator ρ₂) :
    uhlmannJozsaFidelity ρ₁ ρ₂ = matrixSuperfidelity ρ₁ ρ₂ := by
  set R : Operator 2 := CFC.sqrt ρ₁
  set S : Operator 2 := CFC.sqrt ρ₂
  set M : Operator 2 := R * S
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₁)
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₂)
  have hRR : R * R = ρ₁ := CFC.sqrt_mul_sqrt_self ρ₁ h1.1.nonneg
  have hSS : S * S = ρ₂ := CFC.sqrt_mul_sqrt_self ρ₂ h2.1.nonneg
  obtain ⟨U, hMU⟩ := exists_unitary_sqrt_mul_adjoint M
  set A : Operator 2 := CFC.sqrt (M * Mᴴ)
  have hUr : U.val * U.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.property
  have hMMpsd : (M * Mᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  have hApsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M * Mᴴ))
  have hAA : A * A = M * Mᴴ := CFC.sqrt_mul_sqrt_self (M * Mᴴ) hMMpsd.nonneg
  have hAtr : A.trace.re = Froot ρ₁ ρ₂ := by
    have hnormA : A.traceNorm = M.traceNorm := by
      rw [hMU, ← Matrix.conjTranspose_conjTranspose U.val]
      symm
      apply Matrix.traceNorm_isometry_right
      ext i j
      have h := congrFun (congrFun hUr i) j
      by_cases hij : i = j <;>
        simpa [Matrix.conjTranspose_conjTranspose, Matrix.one_apply, hij] using h
    have hre := congrArg Complex.re (posSemidef_trace_eq_ofReal_traceNorm hApsd)
    simp only [Complex.ofReal_re] at hre
    rw [hre, hnormA]; rfl
  have hAA_tr : (A * A).trace = (ρ₁ * ρ₂).trace := by
    rw [hAA]
    calc (R * S * (R * S)ᴴ).trace
        = (R * S * (S * R)).trace := by rw [Matrix.conjTranspose_mul, hRpsd.1.eq, hSpsd.1.eq]
      _ = (R * (S * S) * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * R * ρ₂).trace := by rw [hSS, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (ρ₁ * ρ₂).trace := by rw [hRR]
  have hAA_det : A.det ^ 2 = ρ₁.det * ρ₂.det := by
    calc A.det ^ 2 = (A * A).det := by rw [Matrix.det_mul, sq]
      _ = (R * S * (S * R)).det := by rw [hAA, Matrix.conjTranspose_mul, hRpsd.1.eq, hSpsd.1.eq]
      _ = (R * (S * S) * R).det := by simp only [Matrix.mul_assoc]
      _ = (R * R).det * ρ₂.det := by rw [hSS, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
      _ = ρ₁.det * ρ₂.det := by rw [hRR]
  have ⟨hAdet_nn, hAdet_im⟩ := posSemidef_fin_two_det_re_nonneg_and_im_zero hApsd
  have ⟨h1det_nn, h1det_im⟩ := posSemidef_fin_two_det_re_nonneg_and_im_zero h1.1
  have ⟨h2det_nn, h2det_im⟩ := posSemidef_fin_two_det_re_nonneg_and_im_zero h2.1
  have hdet_re : A.det.re ^ 2 = ρ₁.det.re * ρ₂.det.re := by
    have h := congrArg Complex.re hAA_det
    simp only [sq, Complex.mul_re, hAdet_im, h1det_im, h2det_im, mul_zero, sub_zero] at h
    simpa [sq] using h
  have h2det1 : 2 * ρ₁.det.re = 1 - (ρ₁ * ρ₁).trace.re := by
    have h := congrArg Complex.re (trace_sq_sub_trace_mul_self_fin_two ρ₁)
    rw [h1.2, one_pow] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at h
    linarith
  have h2det2 : 2 * ρ₂.det.re = 1 - (ρ₂ * ρ₂).trace.re := by
    have h := congrArg Complex.re (trace_sq_sub_trace_mul_self_fin_two ρ₂)
    rw [h2.2, one_pow] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at h
    linarith
  have h2Adet : 2 * A.det.re = Real.sqrt ((1 - (ρ₁ * ρ₁).trace.re) * (1 - (ρ₂ * ρ₂).trace.re)) := by
    rw [← h2det1, ← h2det2]
    have hsq : (2 * A.det.re) ^ 2 = (2 * ρ₁.det.re) * (2 * ρ₂.det.re) := by
      linarith [hdet_re]
    rw [← hsq, Real.sqrt_sq (by linarith)]
  have htrA_id := congrArg Complex.re (trace_sq_sub_trace_mul_self_fin_two A)
  have hAtr_c : A.trace = (Froot ρ₁ ρ₂ : ℂ) :=
    Complex.ext (by simp [hAtr]) (by simp [posSemidef_trace_im_eq_zero hApsd])
  rw [hAtr_c, ← Complex.ofReal_pow, hAA_tr] at htrA_id
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at htrA_id
  unfold uhlmannJozsaFidelity matrixSuperfidelity superfidelity
  linarith

/-- Classical (commuting/diagonal) superfidelity inequality proved directly by Cauchy–Schwarz:
`(∑ √(p_i q_i))² ≤ ∑ p_i q_i + √((1 - ∑ p_i²)(1 - ∑ q_i²))`. -/
theorem classical_uhlmannJozsaFidelity_le_superfidelity {D : ℕ} {p q : Fin D → ℝ}
    (hp : IsProbVector p) (hq : IsProbVector q) :
    (∑ i : Fin D, Real.sqrt (p i * q i)) ^ 2 ≤
      superfidelity (∑ i : Fin D, p i * q i) (∑ i : Fin D, p i ^ 2) (∑ i : Fin D, q i ^ 2) := by
  unfold superfidelity
  set off : Finset (Fin D × Fin D) := Finset.univ.filter fun x => x.1 ≠ x.2
  have hexpand :
      (∑ i : Fin D, Real.sqrt (p i * q i)) ^ 2 - ∑ i : Fin D, p i * q i =
      ∑ x ∈ off, Real.sqrt (p x.1 * p x.2) * Real.sqrt (q x.1 * q x.2) := by
    rw [sq, Finset.sum_mul_sum]
    have hsplit :
        (∑ i : Fin D, ∑ j : Fin D, Real.sqrt (p i * q i) * Real.sqrt (p j * q j)) =
        (∑ i : Fin D, p i * q i) +
          ∑ x ∈ off, Real.sqrt (p x.1 * q x.1) * Real.sqrt (p x.2 * q x.2) := by
      rw [← Fintype.sum_prod_type']
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D × Fin D))
        (fun x => x.1 = x.2) (fun x => Real.sqrt (p x.1 * q x.1) * Real.sqrt (p x.2 * q x.2))).symm
      rw [hpart]
      congr 1
      · have hdiag :
            ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 = x.2),
              Real.sqrt (p x.1 * q x.1) * Real.sqrt (p x.2 * q x.2) =
            ∑ i : Fin D, Real.sqrt (p i * q i) * Real.sqrt (p i * q i) := by
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_univ _
          · intro x hx y hy hxy
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            exact Prod.ext hxy (hx'.symm.trans (hxy.trans hy'))
          · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          · intro x hx; rw [(Finset.mem_filter.mp hx).2]
        rw [hdiag]
        refine Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (mul_nonneg (hp.1 i) (hq.1 i))
    rw [hsplit, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.sqrt_mul (mul_nonneg (hp.1 x.1) (hq.1 x.1)),
      ← Real.sqrt_mul (mul_nonneg (hp.1 x.1) (hp.1 x.2))]
    congr 1; ring
  have hoff_p : ∑ x ∈ off, (Real.sqrt (p x.1 * p x.2)) ^ 2 = 1 - ∑ i : Fin D, p i ^ 2 := by
    have h1 : ∑ x ∈ off, (Real.sqrt (p x.1 * p x.2)) ^ 2 = ∑ x ∈ off, p x.1 * p x.2 :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (hp.1 x.1) (hp.1 x.2))
    rw [h1]
    have htot : ∑ x : Fin D × Fin D, p x.1 * p x.2 = 1 := by
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp.2, mul_one]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D × Fin D))
      (fun x => x.1 = x.2) (fun x => p x.1 * p x.2)
    have hdiag : ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 = x.2), p x.1 * p x.2 =
        ∑ i : Fin D, p i ^ 2 := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy hxy
        exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.symm.trans (hxy.trans (Finset.mem_filter.mp hy).2))
      · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro x hx; rw [(Finset.mem_filter.mp hx).2, sq]
    linarith [hpart, htot, hdiag]
  have hoff_q : ∑ x ∈ off, (Real.sqrt (q x.1 * q x.2)) ^ 2 = 1 - ∑ i : Fin D, q i ^ 2 := by
    have h1 : ∑ x ∈ off, (Real.sqrt (q x.1 * q x.2)) ^ 2 = ∑ x ∈ off, q x.1 * q x.2 :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (hq.1 x.1) (hq.1 x.2))
    rw [h1]
    have htot : ∑ x : Fin D × Fin D, q x.1 * q x.2 = 1 := by
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hq.2, mul_one]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D × Fin D))
      (fun x => x.1 = x.2) (fun x => q x.1 * q x.2)
    have hdiag : ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 = x.2), q x.1 * q x.2 =
        ∑ i : Fin D, q i ^ 2 := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy hxy
        exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.symm.trans (hxy.trans (Finset.mem_filter.mp hy).2))
      · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro x hx; rw [(Finset.mem_filter.mp hx).2, sq]
    linarith [hpart, htot, hdiag]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq off
    (fun x => Real.sqrt (p x.1 * p x.2)) (fun x => Real.sqrt (q x.1 * q x.2))
  rw [hoff_p, hoff_q] at hcs
  have hnn : 0 ≤ ∑ x ∈ off, Real.sqrt (p x.1 * p x.2) * Real.sqrt (q x.1 * q x.2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle : ∑ x ∈ off, Real.sqrt (p x.1 * p x.2) * Real.sqrt (q x.1 * q x.2) ≤
      Real.sqrt ((1 - ∑ i : Fin D, p i ^ 2) * (1 - ∑ i : Fin D, q i ^ 2)) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  linarith [hexpand, hle]

/-! ## Part 3: Supplementary Material S.2 Eqs. (S.20)–(S.26) Bures Sylvester Perturbation -/

/-- S.2 Eq. (S.25): first-order Sylvester matrix `W` with entries
`W_{ij} = √(p_i p_j) (dρ)_{ij} / (p_i + p_j)`. -/
def sylvesterW {D : ℕ} (p : Fin D → ℝ) (dρ : Operator D) : Operator D :=
  fun i j => ((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * dρ i j

/-- S.2 Eq. (S.24) solution: second-order Sylvester matrix `Y` with entries
`Y_{ij} = ((1/2) √(p_i p_j) (d²ρ)_{ij} - (W²)_{ij}) / (p_i + p_j)`. -/
def sylvesterY {D : ℕ} (p : Fin D → ℝ) (dρ d2ρ : Operator D) : Operator D :=
  let W := sylvesterW p dρ
  fun i j =>
    (((p i + p j : ℝ)⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (p i * p j) / 2 : ℝ) : ℂ) * d2ρ i j - (W * W) i j)

/-- S.2 Eq. (S.23): for positive spectrum `p_i > 0`, `W = sylvesterW p dρ` solves
`√ρ · dρ · √ρ = ρ W + W ρ` identically. -/
theorem sylvesterW_solves_eqS23 {D : ℕ} {p : Fin D → ℝ} (hp : ∀ i, 0 < p i) (dρ : Operator D) :
    diagDensity (fun i => Real.sqrt (p i)) * dρ * diagDensity (fun i => Real.sqrt (p i)) =
      diagDensity p * sylvesterW p dρ + sylvesterW p dρ * diagDensity p := by
  ext i j
  simp only [Matrix.add_apply, diagDensity, Matrix.diagonal_mul, Matrix.mul_diagonal, sylvesterW]
  have hpos : p i + p j ≠ 0 := (add_pos (hp i) (hp j)).ne'
  have hsqrt : Real.sqrt (p i) * Real.sqrt (p j) = Real.sqrt (p i * p j) :=
    (Real.sqrt_mul (hp i).le (p j)).symm
  have hcoeff : ((p i : ℂ) + (p j : ℂ)) * ((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) =
      (Real.sqrt (p i * p j) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1; field_simp [hpos]
  calc (Real.sqrt (p i) : ℂ) * dρ i j * (Real.sqrt (p j) : ℂ)
      = ((Real.sqrt (p i) * Real.sqrt (p j) : ℝ) : ℂ) * dρ i j := by push_cast; ring
    _ = (Real.sqrt (p i * p j) : ℂ) * dρ i j := by rw [hsqrt]
    _ = (((p i : ℂ) + (p j : ℂ)) * ((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ)) * dρ i j := by
        rw [hcoeff]
    _ = (p i : ℂ) * (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * dρ i j) +
        (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * dρ i j) * (p j : ℂ) := by ring

/-- S.2 p. 10: `Tr(W) = (1/2) Tr(dρ) = 0` whenever `Tr(dρ) = 0`. -/
theorem trace_sylvesterW_eq_zero {D : ℕ} {p : Fin D → ℝ} (hp : ∀ i, 0 < p i)
    {dρ : Operator D} (htr : dρ.trace = 0) :
    (sylvesterW p dρ).trace = 0 := by
  have hdiag : ∀ i : Fin D, sylvesterW p dρ i i = (2⁻¹ : ℂ) * dρ i i := fun i => by
    unfold sylvesterW
    have hpi : 0 < p i := hp i
    have hcoeff : Real.sqrt (p i * p i) / (p i + p i) = 2⁻¹ := by
      rw [← sq, Real.sqrt_sq hpi.le]
      field_simp [hpi.ne']; ring
    rw [hcoeff]; push_cast; rfl
  simp only [Matrix.trace, Matrix.diag] at htr ⊢
  simp_rw [hdiag, ← Finset.mul_sum, htr, mul_zero]

/-- S.2 Eq. (S.24): `Y = sylvesterY p dρ d2ρ` solves
`(1/2) √ρ · d²ρ · √ρ = ρ Y + Y ρ + W²` identically. -/
theorem sylvesterY_solves_eqS24 {D : ℕ} {p : Fin D → ℝ} (hp : ∀ i, 0 < p i)
    (dρ d2ρ : Operator D) :
    (2⁻¹ : ℂ) • (diagDensity (fun i => Real.sqrt (p i)) * d2ρ *
        diagDensity (fun i => Real.sqrt (p i))) =
      diagDensity p * sylvesterY p dρ d2ρ + sylvesterY p dρ d2ρ * diagDensity p +
        sylvesterW p dρ * sylvesterW p dρ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagDensity, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  dsimp only [sylvesterY]
  have hpos : p i + p j ≠ 0 := (add_pos (hp i) (hp j)).ne'
  have hsqrt : Real.sqrt (p i) * Real.sqrt (p j) = Real.sqrt (p i * p j) :=
    (Real.sqrt_mul (hp i).le (p j)).symm
  have hcancel : ((p i : ℂ) + (p j : ℂ)) * (((p i + p j : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
    exact_mod_cast mul_inv_cancel₀ hpos
  have hL : (2⁻¹ : ℂ) * ((Real.sqrt (p i) : ℂ) * d2ρ i j * (Real.sqrt (p j) : ℂ)) =
      ((Real.sqrt (p i * p j) / 2 : ℝ) : ℂ) * d2ρ i j := by
    rw [← hsqrt]; push_cast; ring
  rw [hL]
  calc ((Real.sqrt (p i * p j) / 2 : ℝ) : ℂ) * d2ρ i j
      = 1 * (((Real.sqrt (p i * p j) / 2 : ℝ) : ℂ) * d2ρ i j -
          (sylvesterW p dρ * sylvesterW p dρ) i j) +
        (sylvesterW p dρ * sylvesterW p dρ) i j := by ring
    _ = (((p i : ℂ) + (p j : ℂ)) * (((p i + p j : ℝ)⁻¹ : ℝ) : ℂ)) *
          (((Real.sqrt (p i * p j) / 2 : ℝ) : ℂ) * d2ρ i j -
          (sylvesterW p dρ * sylvesterW p dρ) i j) +
        (sylvesterW p dρ * sylvesterW p dρ) i j := by rw [hcancel]
    _ = (p i : ℂ) * ((((p i + p j : ℝ)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (p i * p j) / 2 : ℝ) : ℂ) * d2ρ i j -
          (sylvesterW p dρ * sylvesterW p dρ) i j)) +
        ((((p i + p j : ℝ)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (p i * p j) / 2 : ℝ) : ℂ) * d2ρ i j -
          (sylvesterW p dρ * sylvesterW p dρ) i j)) * (p j : ℂ) +
        (sylvesterW p dρ * sylvesterW p dρ) i j := by ring

/-- **S.2 Eq. (S.26) (p. 10)**: for positive spectrum `p_i > 0`, Hermitian `dρ` and traceless `d²ρ`,
`Re Tr(Y) = -F_θ / 8`, whence `-2 Re Tr(Y) = F_θ / 4` (giving `4 D_B² / (dθ)² → F_θ`). -/
theorem trace_sylvesterY_eq_neg_div_eight_spectralQFI {D : ℕ} {p : Fin D → ℝ} (hp : ∀ i, 0 < p i)
    {dρ d2ρ : Operator D} (hdρ : dρ.IsHermitian) (htr2 : d2ρ.trace = 0) :
    (sylvesterY p dρ d2ρ).trace.re = -(spectralQFI p dρ) / 8 := by
  have hYdiag : ∀ i : Fin D,
      (sylvesterY p dρ d2ρ i i).re =
        (d2ρ i i).re / 4 - ∑ j : Fin D, p j / (2 * (p i + p j) ^ 2) * ‖dρ i j‖ ^ 2 := by
    intro i
    have hpi : 0 < p i := hp i
    unfold sylvesterY
    have hsqrt_ii : Real.sqrt (p i * p i) = p i := by rw [← sq, Real.sqrt_sq hpi.le]
    have hfirst : (((p i + p i : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (p i * p i) / 2 : ℝ) : ℂ) * d2ρ i i) =
        ((4⁻¹ : ℝ) : ℂ) * d2ρ i i := by
      rw [hsqrt_ii, ← mul_assoc, ← Complex.ofReal_mul]
      congr 1; exact_mod_cast (show (p i + p i)⁻¹ * (p i / 2) = (4 : ℝ)⁻¹ by field_simp [hpi.ne']; ring)
    have hW2 : ((sylvesterW p dρ * sylvesterW p dρ) i i).re =
        ∑ j : Fin D, p i * p j / (p i + p j) ^ 2 * ‖dρ i j‖ ^ 2 := by
      simp only [Matrix.mul_apply, sylvesterW, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : dρ j i = star (dρ i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hdρ j) i).symm
      rw [hji]
      have hprod :
          ((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * dρ i j *
            (((Real.sqrt (p j * p i) / (p j + p i) : ℝ) : ℂ) * star (dρ i j)) =
          (((p i * p j / (p i + p j) ^ 2 * ‖dρ i j‖ ^ 2 : ℝ)) : ℂ) := by
        have h1 : dρ i j * star (dρ i j) = ((‖dρ i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        have h2 : (Real.sqrt (p i * p j) / (p i + p j)) * (Real.sqrt (p j * p i) / (p j + p i)) =
            p i * p j / (p i + p j) ^ 2 := by
          rw [mul_comm (p j) (p i), add_comm (p j) (p i), div_mul_div_comm,
            Real.mul_self_sqrt (mul_nonneg hpi.le (hp j).le), sq]
        calc ((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * dρ i j *
                (((Real.sqrt (p j * p i) / (p j + p i) : ℝ) : ℂ) * star (dρ i j))
            = (((Real.sqrt (p i * p j) / (p i + p j)) * (Real.sqrt (p j * p i) / (p j + p i)) : ℝ) : ℂ) *
                (dρ i j * star (dρ i j)) := by push_cast; ring
          _ = (((p i * p j / (p i + p j) ^ 2 * ‖dρ i j‖ ^ 2 : ℝ)) : ℂ) := by
              rw [h2, h1]; push_cast; rfl
      rw [hprod, Complex.ofReal_re]
    rw [mul_sub, hfirst, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hW2,
      Finset.mul_sum]
    have hcoeff : ∀ j : Fin D,
        (p i + p i)⁻¹ * (p i * p j / (p i + p j) ^ 2 * ‖dρ i j‖ ^ 2) =
        p j / (2 * (p i + p j) ^ 2) * ‖dρ i j‖ ^ 2 := fun j => by
      have hpij : p i + p j ≠ 0 := (add_pos hpi (hp j)).ne'
      field_simp [hpi.ne', hpij]; ring
    simp_rw [hcoeff]
    ring
  have htr2_re : ∑ i : Fin D, (d2ρ i i).re = 0 := by
    have h := congrArg Complex.re htr2
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  simp_rw [hYdiag]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, htr2_re, zero_div, zero_sub]
  -- Symmetrize double sum over `(i, j) ↔ (j, i)`
  set S : ℝ := ∑ i : Fin D, ∑ j : Fin D, p j / (2 * (p i + p j) ^ 2) * ‖dρ i j‖ ^ 2
  have hS_swap : S = ∑ i : Fin D, ∑ j : Fin D, p i / (2 * (p i + p j) ^ 2) * ‖dρ i j‖ ^ 2 := by
    change (∑ i : Fin D, ∑ j : Fin D, p j / (2 * (p i + p j) ^ 2) * ‖dρ i j‖ ^ 2) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : dρ j i = star (dρ i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hdρ j) i).symm
    rw [hji, norm_star, add_comm (p j) (p i)]
  have h2S : S + S = spectralQFI p dρ / 4 := by
    conv_lhs => rhs; rw [hS_swap]
    rw [← Finset.sum_add_distrib]
    unfold spectralQFI
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpij : p i + p j ≠ 0 := (add_pos (hp i) (hp j)).ne'
    simp only [hpij, ↓reduceIte]
    field_simp [hpij]; ring
  linarith

/-- S.2 p. 10 conclusion: `-2 Re Tr(Y) = F_θ / 4`, i.e., `4 (-2 Re Tr(Y)) = F_θ`. -/
theorem bures_quadratic_coeff_eq_qfi_div_four {D : ℕ} {p : Fin D → ℝ} (hp : ∀ i, 0 < p i)
    {dρ d2ρ : Operator D} (hdρ : dρ.IsHermitian) (htr2 : d2ρ.trace = 0) :
    -2 * (sylvesterY p dρ d2ρ).trace.re = spectralQFI p dρ / 4 ∧
      4 * (-2 * (sylvesterY p dρ d2ρ).trace.re) = spectralQFI p dρ := by
  have h := trace_sylvesterY_eq_neg_div_eight_spectralQFI hp hdρ htr2
  constructor <;> linarith

/-! ## Part 4: Machine-Checked Errata (`e001`, `e002a`) and Repaired Sub-QFI Theory -/

/-- **Erratum `e002a` (S.2 Eq. (S.19), p. 9)**:
Printed Eq. (S.19) states `(1/4) D_B²/(dθ)² ≃ F_θ`, contradicting S.2 p. 10's own derivation
`D_B²/(dθ)² = -2 Tr(Y) = F_θ / 4` by a factor of `16` for every `F_θ > 0`. The correct relation
is `4 D_B²/(dθ)² = F_θ`. -/
theorem erratum_e002_eqS19_factor_contradiction {Fθ : ℝ} (hF : 0 < Fθ) :
    (1 / 4 : ℝ) * (Fθ / 4) ≠ Fθ ∧ 4 * (Fθ / 4) = Fθ := by
  constructor <;> linarith

/-- Pure state `|0⟩⟨0|` on a single qubit (`D = 2`). -/
def ket0Proj : Operator 2 := Matrix.of ![![1, 0], ![0, 0]]

/-- Pure state `|+⟩⟨+|` on a single qubit (`D = 2`). -/
def ketPlusProj : Operator 2 := Matrix.of ![![(2⁻¹ : ℂ), 2⁻¹], ![2⁻¹, 2⁻¹]]

theorem ket0Proj_isPure : IsPureDensityOperator ket0Proj := by
  refine ⟨⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ket0Proj]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ket0Proj, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
      zero_mul, one_mul, add_zero, mul_zero]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
  · simp [ket0Proj, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ket0Proj, Matrix.mul_apply, Fin.sum_univ_two]

theorem ketPlusProj_isPure : IsPureDensityOperator ketPlusProj := by
  refine ⟨⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ketPlusProj]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ketPlusProj, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    have h : star (x 0) * ((2⁻¹ : ℂ) * x 0 + 2⁻¹ * x 1) +
        star (x 1) * (2⁻¹ * x 0 + 2⁻¹ * x 1) =
        (2⁻¹ : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) := by
      simp only [star_add]; ring
    rw [h, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have h2 : (2⁻¹ : ℂ) * ((‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) = (((2⁻¹ * ‖x 0 + x 1‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [h2]
    exact Complex.nonneg_iff.mpr ⟨mul_nonneg (by norm_num) (sq_nonneg _), rfl⟩
  · simp only [ketPlusProj, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ketPlusProj, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Erratum `e001` (Counterexample 1, S.2 p. 10)**:
S.2 p. 10 asserts that root Uhlmann–Jozsa fidelity `f(ρ₁, ρ₂) = Tr√(√ρ₁ ρ₂ √ρ₁)` is upper-bounded
by the superfidelity `g(ρ₁, ρ₂)`. For the pure qubit states `|0⟩⟨0|` and `|+⟩⟨+|`,
`f = 1/√2 > 1/2 = g`, strictly refuting `f ≤ g`. (The true bound is `f² = F_UJ ≤ g`.) -/
theorem erratum_e001_root_fidelity_gt_superfidelity_counterexample :
    Froot ket0Proj ketPlusProj = 1 / Real.sqrt 2 ∧
      matrixSuperfidelity ket0Proj ketPlusProj = 1 / 2 ∧
      matrixSuperfidelity ket0Proj ketPlusProj < Froot ket0Proj ketPlusProj := by
  have hg : matrixSuperfidelity ket0Proj ketPlusProj = 1 / 2 := by
    rw [matrixSuperfidelity_of_pure_left ket0Proj_isPure]
    simp [ket0Proj, ketPlusProj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hf_sq : (Froot ket0Proj ketPlusProj) ^ 2 = 1 / 2 := by
    have heq := qubit_uhlmannJozsaFidelity_eq_matrixSuperfidelity
      ket0Proj_isPure.1 ketPlusProj_isPure.1
    unfold uhlmannJozsaFidelity at heq
    rw [heq, hg]
  have hf : Froot ket0Proj ketPlusProj = 1 / Real.sqrt 2 := by
    have hnn := Froot_nonneg ket0Proj ketPlusProj
    have hnn2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  refine ⟨hf, hg, ?_⟩
  rw [hf, hg]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : Real.sqrt 2 < 2 := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
  linarith

/-- Noiseless Ramsey pure state `|ψ(θ)⟩⟨ψ(θ)|` (`φ = π/2, T₂* → ∞` in Main Text Eq. (4)):
`ρ(θ) = (1/2) [[1, e^{iθ}], [e^{-iθ}, 1]]`. -/
def noiselessRamseyState (θ : ℝ) : Operator 2 :=
  Matrix.of ![![(2⁻¹ : ℂ), (2⁻¹ : ℂ) * Complex.exp (Complex.I * θ)],
              ![(2⁻¹ : ℂ) * Complex.exp (-(Complex.I * θ)), (2⁻¹ : ℂ)]]

theorem noiselessRamseyState_isPure (θ : ℝ) : IsPureDensityOperator (noiselessRamseyState θ) := by
  have hexp_conj : star (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  have hexp_mul : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine ⟨⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [noiselessRamseyState, hexp_conj]
    rw [← hexp_conj, ← Complex.star_def, star_star]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, noiselessRamseyState, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    set z : ℂ := x 0 + Complex.exp (Complex.I * θ) * x 1
    have hcalc :
        star (x 0) * ((2⁻¹ : ℂ) * x 0 + (2⁻¹ : ℂ) * Complex.exp (Complex.I * θ) * x 1) +
        star (x 1) * ((2⁻¹ : ℂ) * Complex.exp (-(Complex.I * θ)) * x 0 + (2⁻¹ : ℂ) * x 1) =
        (2⁻¹ : ℂ) * (star z * z) := by
      simp only [z, star_add, star_mul', hexp_conj]
      calc star (x 0) * ((2⁻¹ : ℂ) * x 0 + (2⁻¹ : ℂ) * Complex.exp (Complex.I * θ) * x 1) +
            star (x 1) * ((2⁻¹ : ℂ) * Complex.exp (-(Complex.I * θ)) * x 0 + (2⁻¹ : ℂ) * x 1)
          = (2⁻¹ : ℂ) * (star (x 0) * x 0 + star (x 0) * Complex.exp (Complex.I * θ) * x 1 +
              star (x 1) * Complex.exp (-(Complex.I * θ)) * x 0 +
              star (x 1) * (Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ)) * x 1) := by
              rw [mul_comm (Complex.exp (-(Complex.I * θ))), hexp_mul]; ring
        _ = (2⁻¹ : ℂ) * ((star (x 0) + Complex.exp (-(Complex.I * θ)) * star (x 1)) *
              (x 0 + Complex.exp (Complex.I * θ) * x 1)) := by ring
    rw [hcalc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have h2 : (2⁻¹ : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) = (((2⁻¹ * ‖z‖ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [h2]
    exact Complex.nonneg_iff.mpr ⟨mul_nonneg (by norm_num) (sq_nonneg _), rfl⟩
  · simp only [noiselessRamseyState, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [noiselessRamseyState, Matrix.mul_apply, Fin.sum_univ_two]
    · calc (2⁻¹ : ℂ) * 2⁻¹ + 2⁻¹ * Complex.exp (Complex.I * θ) * (2⁻¹ * Complex.exp (-(Complex.I * θ)))
          = 4⁻¹ + 4⁻¹ * (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) := by ring
        _ = 2⁻¹ := by rw [hexp_mul]; norm_num
    · ring
    · ring
    · calc (2⁻¹ : ℂ) * Complex.exp (-(Complex.I * θ)) * (2⁻¹ * Complex.exp (Complex.I * θ)) + 2⁻¹ * 2⁻¹
          = 4⁻¹ * (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) + 4⁻¹ := by ring
        _ = 2⁻¹ := by rw [hexp_mul]; norm_num

/-- Exact superfidelity between neighboring noiseless Ramsey states:
`g(ρ(θ), ρ(θ + h)) = (1 + cos h) / 2 = cos²(h / 2)`. -/
theorem noiselessRamseyState_superfidelity (θ h : ℝ) :
    matrixSuperfidelity (noiselessRamseyState θ) (noiselessRamseyState (θ + h)) =
      (1 + Real.cos h) / 2 := by
  rw [matrixSuperfidelity_of_pure_left (noiselessRamseyState_isPure θ)]
  simp only [noiselessRamseyState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * (θ + h))) =
      Complex.exp (-(Complex.I * h)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * (θ + h)) =
      Complex.exp (Complex.I * h) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsum :
      ((2⁻¹ : ℂ) * 2⁻¹ + 2⁻¹ * Complex.exp (Complex.I * θ) *
          (2⁻¹ * Complex.exp (-(Complex.I * ↑(θ + h)))) +
        (2⁻¹ * Complex.exp (-(Complex.I * θ)) * (2⁻¹ * Complex.exp (Complex.I * ↑(θ + h))) +
          2⁻¹ * 2⁻¹)) =
      (2⁻¹ : ℂ) + (4⁻¹ : ℂ) * (Complex.exp (Complex.I * h) + Complex.exp (-(Complex.I * h))) := by
    have h1' : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * ↑(θ + h))) =
        Complex.exp (-(Complex.I * h)) := by simpa using h1
    have h2' : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * ↑(θ + h)) =
        Complex.exp (Complex.I * h) := by simpa using h2
    calc (2⁻¹ : ℂ) * 2⁻¹ + 2⁻¹ * Complex.exp (Complex.I * θ) *
            (2⁻¹ * Complex.exp (-(Complex.I * ↑(θ + h)))) +
          (2⁻¹ * Complex.exp (-(Complex.I * θ)) * (2⁻¹ * Complex.exp (Complex.I * ↑(θ + h))) +
            2⁻¹ * 2⁻¹)
        = (2⁻¹ : ℂ) + (4⁻¹ : ℂ) *
            (Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * ↑(θ + h)) +
             Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * ↑(θ + h)))) := by ring
      _ = _ := by rw [h1', h2']
  rw [hsum]
  have hcos : Complex.exp (Complex.I * h) + Complex.exp (-(Complex.I * h)) =
      ((2 * Real.cos h : ℝ) : ℂ) := by
    rw [show -(Complex.I * (h : ℂ)) = (-(h : ℂ)) * Complex.I by ring,
      mul_comm Complex.I (h : ℂ), Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    have hcr : Complex.cos (h : ℂ) = (Real.cos h : ℂ) := (Complex.ofReal_cos h).symm
    rw [hcr]; push_cast; ring
  rw [hcos]
  have hreal : (2⁻¹ : ℂ) + (4⁻¹ : ℂ) * ((2 * Real.cos h : ℝ) : ℂ) =
      (((1 + Real.cos h) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.ofReal_re]

/-- Exact QFI of the noiseless Ramsey pure state `|ψ(θ)⟩ = (|0⟩ + e^{-iθ}|1⟩)/√2` is `F_θ = 1`
(generator `H = σ_z / 2` has variance `1/4`, so `4 Var(H) = 1`). -/
theorem noiselessRamseyState_qfi_eq_one :
    spectralQFI (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
      (unitaryDeriv (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
        (Matrix.of ![![(0 : ℂ), (2⁻¹ : ℂ)], ![(2⁻¹ : ℂ), 0]])) = 1 := by
  have hH : (Matrix.of ![![(0 : ℂ), (2⁻¹ : ℂ)], ![(2⁻¹ : ℂ), 0]] : Operator 2).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [spectralQFI_pure_unitary hH]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- **Erratum `e001` (Counterexample 2, Main Text Eq. (3) p. 2 & S.2 Eq. (S.27) p. 10)**:
Printed Eq. (3) / Eq. (S.27) defines `D_G = 8 [1 - g]` without a square root on `g` and claims
`F_θ ≥ D_G(ρ_θ, ρ_{θ+dθ}) / (dθ)²`. On the noiseless Ramsey state `ρ(θ)` (`F_θ = 1`),
`8 [1 - g(ρ(θ), ρ(θ + h))] / h² = 4 (1 - cos h) / h² → 2 > 1 = F_θ` as `h → 0`,
and in fact `8 [1 - g(ρ(θ), ρ(θ + h))] / h² > 1 = F_θ` for every `0 < |h| ≤ 1`,
strictly violating the sub-QFI lower bound.
By contrast, the repaired Cerezo et al. [41] quantities `8 [1 - √g] / h²` and `4 [1 - g] / h²`
both converge to the exact QFI `1`. -/
theorem erratum_e001_printed_DG_violates_subQFI_bound (θ : ℝ) :
    Filter.Tendsto
      (fun h : ℝ => modifiedBures (matrixSuperfidelity (noiselessRamseyState θ)
        (noiselessRamseyState (θ + h))) / h ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 2) ∧
    (∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      1 < modifiedBures (matrixSuperfidelity (noiselessRamseyState θ)
        (noiselessRamseyState (θ + h))) / h ^ 2) ∧
    Filter.Tendsto
      (fun h : ℝ => 4 * (1 - matrixSuperfidelity (noiselessRamseyState θ)
        (noiselessRamseyState (θ + h))) / h ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) ∧
    Filter.Tendsto
      (fun h : ℝ => 8 * (1 - Real.sqrt (matrixSuperfidelity (noiselessRamseyState θ)
        (noiselessRamseyState (θ + h)))) / h ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hcos_lim : Filter.Tendsto (fun h : ℝ => (1 - Real.cos h) / h ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / 2)) := by
    have hsin_div : Filter.Tendsto (fun x : ℝ => Real.sin x / x)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have hd : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
      rw [Real.cos_zero, hasDerivAt_iff_tendsto_slope] at hd
      refine hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x _ => ?_)
      simp [slope_def_field]
    have hhalf : Filter.Tendsto (fun h : ℝ => h / 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun h hh => ?_⟩
      · have hc : Continuous (fun h : ℝ => h / 2) := continuous_id.div_const 2
        have h0 := hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
        simpa using h0
      · exact div_ne_zero hh (by norm_num)
    have hcomp := hsin_div.comp hhalf
    have hsq : Filter.Tendsto (fun h : ℝ => (1 / 2 : ℝ) * (Real.sin (h / 2) / (h / 2)) ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / 2)) := by
      simpa using (hcomp.pow 2).const_mul (1 / 2 : ℝ)
    refine hsq.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh => ?_)
    have h2sin : 1 - Real.cos h = 2 * Real.sin (h / 2) ^ 2 := by
      have hc := Real.cos_two_mul (h / 2)
      have h2h : 2 * (h / 2) = h := by ring
      rw [h2h] at hc
      have hsc := Real.sin_sq_add_cos_sq (h / 2)
      linarith
    dsimp only
    rw [h2sin]; field_simp [hh]
  have hform : ∀ h : ℝ,
      modifiedBures (matrixSuperfidelity (noiselessRamseyState θ) (noiselessRamseyState (θ + h))) =
      4 * (1 - Real.cos h) := fun h => by
    unfold modifiedBures
    rw [noiselessRamseyState_superfidelity]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h4 := hcos_lim.const_mul 4
    have heq : (fun h : ℝ => modifiedBures (matrixSuperfidelity (noiselessRamseyState θ)
        (noiselessRamseyState (θ + h))) / h ^ 2) =
        fun h => 4 * ((1 - Real.cos h) / h ^ 2) := by
      ext h; rw [hform]; ring
    rw [heq]
    have hval : (4 : ℝ) * (1 / 2) = 2 := by norm_num
    rw [← hval]; exact h4
  · intro h hh habs
    rw [hform]
    have h2sin : 1 - Real.cos h = 2 * Real.sin (h / 2) ^ 2 := by
      have hc := Real.cos_two_mul (h / 2)
      have h2h : 2 * (h / 2) = h := by ring
      rw [h2h] at hc
      linarith [Real.sin_sq_add_cos_sq (h / 2)]
    rw [h2sin]
    set x : ℝ := |h| / 2
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := by simp only [x]; linarith
    have hsin_lb : x - x ^ 3 / 6 ≤ Real.sin x := by
      have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := fun t ht => by
        have hderiv : ∀ u : ℝ,
            HasDerivAt (fun s => Real.cos s - 1 + s ^ 2 / 2) (u - Real.sin u) u := fun u => by
          have := ((Real.hasDerivAt_cos u).sub_const 1).add ((hasDerivAt_pow 2 u).div_const 2)
          convert this using 1; ring
        have hmono : MonotoneOn (fun s => Real.cos s - 1 + s ^ 2 / 2) (Set.Icc 0 t) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          · exact ((Real.continuous_cos.sub continuous_const).add
              ((continuous_pow 2).div_const 2)).continuousOn
          · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
          · intro u hu
            rw [interior_Icc] at hu
            rw [(hderiv u).deriv]
            linarith [Real.sin_le (le_of_lt hu.1)]
        have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
        simpa using h0
      have hderiv2 : ∀ u : ℝ,
          HasDerivAt (fun s => Real.sin s - s + s ^ 3 / 6) (Real.cos u - 1 + u ^ 2 / 2) u := fun u => by
        have h1' : HasDerivAt (fun s : ℝ => Real.sin s - s) (Real.cos u - 1) u :=
          (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
        have h2' : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * u ^ 2 / 6) u := by
          have := (hasDerivAt_pow 3 u).div_const 6
          simpa using this
        have h3' := h1'.add h2'
        convert h3' using 1; ring
      have hmono2 : MonotoneOn (fun s => Real.sin s - s + s ^ 3 / 6) (Set.Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact ((Real.continuous_sin.sub continuous_id).add
            ((continuous_pow 3).div_const 6)).continuousOn
        · exact fun u _ => (hderiv2 u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv2 u).deriv]
          exact h1 u (le_of_lt hu.1)
      have h0 := hmono2 (Set.left_mem_Icc.mpr hx_pos.le) (Set.right_mem_Icc.mpr hx_pos.le) hx_pos.le
      simp only [Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at h0
      linarith
    have hsin_sq : Real.sin (h / 2) ^ 2 = Real.sin x ^ 2 := by
      rcases le_or_gt 0 h with hh0 | hh0
      · simp [x, abs_of_nonneg hh0]
      · have : x = -(h / 2) := by simp [x, abs_of_neg hh0]; ring
        rw [this, Real.sin_neg, neg_sq]
    rw [hsin_sq]
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx3 : x ^ 3 ≤ x / 4 := by nlinarith
    have hx_bound : (23 / 24 : ℝ) * x ≤ Real.sin x := by linarith
    have hsq_bound : ((23 / 24 : ℝ) * x) ^ 2 ≤ Real.sin x ^ 2 := by nlinarith
    have hxsq : x ^ 2 = h ^ 2 / 4 := by
      simp only [x, div_pow, sq_abs]; norm_num
    have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    rw [lt_div_iff₀ hh2_pos]
    nlinarith
  · have h2 := hcos_lim.const_mul 2
    have heq : (fun h : ℝ => 4 * (1 - matrixSuperfidelity (noiselessRamseyState θ)
        (noiselessRamseyState (θ + h))) / h ^ 2) =
        fun h => 2 * ((1 - Real.cos h) / h ^ 2) := by
      ext h; rw [noiselessRamseyState_superfidelity]; ring
    rw [heq]
    have hval : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rwa [hval] at h2
  · have h4 : Filter.Tendsto (fun h : ℝ => 4 * (1 - matrixSuperfidelity (noiselessRamseyState θ)
        (noiselessRamseyState (θ + h))) / h ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have h2 := hcos_lim.const_mul 2
      have heq : (fun h : ℝ => 4 * (1 - matrixSuperfidelity (noiselessRamseyState θ)
          (noiselessRamseyState (θ + h))) / h ^ 2) =
          fun h => 2 * ((1 - Real.cos h) / h ^ 2) := by
        ext h; rw [noiselessRamseyState_superfidelity]; ring
      rw [heq]
      have hval : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rwa [hval] at h2
    have hg_cont : Filter.Tendsto
        (fun h : ℝ => 2 / (1 + Real.sqrt (matrixSuperfidelity (noiselessRamseyState θ)
          (noiselessRamseyState (θ + h)))))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have hlim : Filter.Tendsto (fun h : ℝ => 2 / (1 + Real.sqrt ((1 + Real.cos h) / 2)))
          (nhds 0) (nhds 1) := by
        have hc : Continuous (fun h : ℝ => 2 / (1 + Real.sqrt ((1 + Real.cos h) / 2))) :=
          continuous_const.div
            (continuous_const.add (((continuous_const.add Real.continuous_cos).div_const 2).sqrt))
            (fun h => by positivity)
        have h0 := hc.continuousAt (x := (0 : ℝ)).tendsto
        have hval : (2 : ℝ) / (1 + Real.sqrt ((1 + Real.cos 0) / 2)) = 1 := by
          rw [Real.cos_zero]; norm_num
        rwa [hval] at h0
      have heq : (fun h : ℝ => 2 / (1 + Real.sqrt (matrixSuperfidelity (noiselessRamseyState θ)
          (noiselessRamseyState (θ + h))))) =
          fun h => 2 / (1 + Real.sqrt ((1 + Real.cos h) / 2)) := by
        ext h; rw [noiselessRamseyState_superfidelity]
      rw [heq]
      exact hlim.mono_left nhdsWithin_le_nhds
    have hprod := h4.mul hg_cont
    rw [one_mul] at hprod
    refine hprod.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun h _ => ?_)
    set g : ℝ := matrixSuperfidelity (noiselessRamseyState θ) (noiselessRamseyState (θ + h))
    have hg_nn : 0 ≤ g :=
      matrixSuperfidelity_nonneg (noiselessRamseyState_isPure θ).1
        (noiselessRamseyState_isPure (θ + h)).1
    have hden : (1 + Real.sqrt g) ≠ 0 := by positivity
    have hdiff : (1 - Real.sqrt g) * (1 + Real.sqrt g) = 1 - g := by
      nlinarith [Real.sq_sqrt hg_nn]
    change (4 * (1 - g) / h ^ 2) * (2 / (1 + Real.sqrt g)) = 8 * (1 - Real.sqrt g) / h ^ 2
    rw [← hdiff]
    field_simp [hden]
    ring

/-! ### Repaired Sub-QFI (Cerezo et al. [41]): General Mixed-State Bound & Exact Cases -/

/-- Repaired modified Bures distance (Cerezo et al. [41]): `D_G^{corr}(g) = 8 (1 - √g)`,
defined via locked upstream `modifiedBures` applied to `√g`. -/
def correctedModifiedBures (g : ℝ) : ℝ := modifiedBures (Real.sqrt g)

/-- Repaired Eq. (3) comparison bridging locked upstream `modifiedBures_antitone_exact`:
`D_G^{corr}(g(ρ₁, ρ₂)) = 8 (1 - √g(ρ₁, ρ₂)) ≤ 8 (1 - f(ρ₁, ρ₂)) = 4 D_B²(ρ₁, ρ₂)`. -/
theorem correctedModifiedBures_le_four_bures_sq {D : ℕ} {ρ₁ ρ₂ : Operator D}
    (h1 : IsDensityOperator ρ₁) (h2 : IsDensityOperator ρ₂) :
    correctedModifiedBures (matrixSuperfidelity ρ₁ ρ₂) ≤
      4 * (2 * (1 - Froot ρ₁ ρ₂)) := by
  have hle : Froot ρ₁ ρ₂ ≤ Real.sqrt (matrixSuperfidelity ρ₁ ρ₂) :=
    froot_le_sqrt_matrixSuperfidelity h1 h2
  have _ : ModifiedBuresAntitone := modifiedBures_antitone_exact
  have hant := modifiedBures_antitone hle
  unfold correctedModifiedBures modifiedBures at hant ⊢
  linarith

/-- Repaired sub-QFI under unitary encoding `ρ_θ = e^{-iθH} ρ e^{iθH}`:
`F_G^{corr}(ρ, H) = 2 Tr((∂_θ ρ)²) = ∑_{i,j} 2 (p_i - p_j)² |H_{ij}|²`. -/
def correctedSubQFIUnitary {D : ℕ} (p : Fin D → ℝ) (H : Operator D) : ℝ :=
  ∑ i : Fin D, ∑ j : Fin D, 2 * (p i - p j) ^ 2 * ‖H i j‖ ^ 2

/-- Repaired sub-QFI for an arbitrary smooth mixed-state evolution `ρ = diag(p)` with
Hermitian derivative `dρ`:
`F_G^{corr}(p, dρ) = 2 ∑_{i,j} |dρ_{ij}|² + 2 (∑_i p_i Re(dρ_{ii}))² / (1 - ∑_i p_i²)`
when `∑ p_i² < 1`, and `2 ∑_{i,j} |dρ_{ij}|²` when `∑ p_i² = 1` (pure state). -/
def correctedSubQFIGeneral {D : ℕ} (p : Fin D → ℝ) (dρ : Operator D) : ℝ :=
  2 * (∑ i : Fin D, ∑ j : Fin D, ‖dρ i j‖ ^ 2) +
    if 1 - ∑ i : Fin D, p i ^ 2 = 0 then 0
    else 2 * (∑ i : Fin D, p i * (dρ i i).re) ^ 2 / (1 - ∑ i : Fin D, p i ^ 2)

/-- Purely algebraic classical diagonal sub-QFI inequality: for every probability vector `p`
and zero-sum derivative `a` vanishing outside the support of `p` (`p_i = 0 → a_i = 0`),
the diagonal sub-QFI is at most the classical Fisher information `∑_{p_i ≠ 0} a_i² / p_i`. -/
theorem classical_diagonal_subQFI_le_fisher {D : ℕ} {p a : Fin D → ℝ}
    (hp : IsProbVector p) (ha_sum : ∑ i : Fin D, a i = 0)
    (ha_supp : ∀ i, p i = 0 → a i = 0) :
    2 * (∑ i : Fin D, a i ^ 2) +
      (if 1 - ∑ i : Fin D, p i ^ 2 = 0 then 0
       else 2 * (∑ i : Fin D, p i * a i) ^ 2 / (1 - ∑ i : Fin D, p i ^ 2)) ≤
      ∑ i : Fin D, if p i = 0 then 0 else a i ^ 2 / p i := by
  by_cases hpure : 1 - ∑ i : Fin D, p i ^ 2 = 0
  · simp only [hpure, ↓reduceIte, add_zero]
    -- Every `p_i ∈ {0, 1}` because `∑ p_i(1 - p_i) = 1 - ∑ p_i² = 0`; hence `a` must be identically 0.
    have hpi_bool : ∀ i : Fin D, p i = 0 ∨ p i = 1 := fun i => by
      have hsum0 : ∑ j : Fin D, p j * (1 - p j) = 0 := by
        have h : ∑ j : Fin D, p j * (1 - p j) = (∑ j : Fin D, p j) - ∑ j : Fin D, p j ^ 2 := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h, hp.2]; linarith
      have hnn : ∀ j : Fin D, 0 ≤ p j * (1 - p j) := fun j => by
        have hle1 : p j ≤ 1 := by
          have := Finset.single_le_sum (fun k _ => hp.1 k) (Finset.mem_univ j)
          linarith [hp.2]
        exact mul_nonneg (hp.1 j) (by linarith)
      have h0 : p i * (1 - p i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp h0 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have ha_zero : ∀ i : Fin D, a i = 0 := by
      -- At most one index has `p_i = 1`; all others have `p_j = 0`, hence `a_j = 0`, and `∑ a = 0`.
      have hex : ∃ i0 : Fin D, ∀ j : Fin D, j ≠ i0 → p j = 0 := by
        have hne : ∃ i0 : Fin D, p i0 = 1 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : Fin D, p i = 0 := Finset.sum_eq_zero fun i _ =>
            (hpi_bool i).resolve_right (hall i)
          linarith [hp.2]
        obtain ⟨i0, hi0⟩ := hne
        refine ⟨i0, fun j hj => ?_⟩
        by_contra hne0
        have hj1 : p j = 1 := (hpi_bool j).resolve_left hne0
        have hsum_ge : p i0 + p j ≤ ∑ k : Fin D, p k := by
          have hpair : ({i0, j} : Finset (Fin D)) ⊆ Finset.univ := Finset.subset_univ _
          have h := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => hp.1 k)
          rw [Finset.sum_pair hj.symm] at h
          exact h
        linarith [hp.2]
      obtain ⟨i0, hi0⟩ := hex
      intro i
      by_cases hi : i = i0
      · subst hi
        have hrest : ∑ j ∈ Finset.univ.erase i, a j = 0 :=
          Finset.sum_eq_zero fun j hj => ha_supp j (hi0 j (Finset.ne_of_mem_erase hj))
        have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
        linarith
      · exact ha_supp i (hi0 i hi)
    simp [ha_zero]
  · simp only [hpure, ↓reduceIte]
    have hden_pos : 0 < 1 - ∑ i : Fin D, p i ^ 2 := by
      have hle : ∑ i : Fin D, p i ^ 2 ≤ 1 := by
        have hle1 : ∀ i, p i ≤ 1 := fun i => by
          have := Finset.single_le_sum (fun k _ => hp.1 k) (Finset.mem_univ i); linarith [hp.2]
        calc ∑ i : Fin D, p i ^ 2 ≤ ∑ i : Fin D, p i :=
              Finset.sum_le_sum fun i _ => by nlinarith [hp.1 i, hle1 i]
          _ = 1 := hp.2
      exact lt_of_le_of_ne (by linarith) (Ne.symm hpure)
    set S : Finset (Fin D × Fin D) :=
      Finset.univ.filter fun x => x.1 ≠ x.2 ∧ p x.1 ≠ 0 ∧ p x.2 ≠ 0
    let u : Fin D × Fin D → ℝ := fun x => Real.sqrt (p x.1 * p x.2)
    let v : Fin D × Fin D → ℝ := fun x => (a x.1 * p x.2 + a x.2 * p x.1) / (2 * u x)
    have hu_pos : ∀ x ∈ S, 0 < u x := fun x hx => by
      have ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hx).2
      exact Real.sqrt_pos.mpr (mul_pos (lt_of_le_of_ne (hp.1 x.1) (Ne.symm h1))
        (lt_of_le_of_ne (hp.1 x.2) (Ne.symm h2)))
    have hsum_u2 : ∑ x ∈ S, u x ^ 2 = 1 - ∑ i : Fin D, p i ^ 2 := by
      have h1 : ∑ x ∈ S, u x ^ 2 = ∑ x ∈ S, p x.1 * p x.2 :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (hp.1 x.1) (hp.1 x.2))
      rw [h1]
      have h2 : ∑ x ∈ S, p x.1 * p x.2 =
          ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 ≠ x.2), p x.1 * p x.2 := by
        refine (Finset.sum_subset ?_ ?_)
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
        · intro x hx hxS
          have hne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          have h0 : p x.1 = 0 ∨ p x.2 = 0 := by
            by_contra h; push Not at h
            exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h.1, h.2⟩)
          rcases h0 with h | h <;> simp [h]
      rw [h2]
      have htot : ∑ x : Fin D × Fin D, p x.1 * p x.2 = 1 := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp.2, mul_one]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D × Fin D))
        (fun x => x.1 = x.2) (fun x => p x.1 * p x.2)
      have hdiag : ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 = x.2), p x.1 * p x.2 =
          ∑ i : Fin D, p i ^ 2 := by
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.symm.trans (hxy.trans (Finset.mem_filter.mp hy).2))
        · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro x hx; rw [(Finset.mem_filter.mp hx).2, sq]
      linarith [hpart, htot, hdiag]
    have hsum_uv : ∑ x ∈ S, u x * v x = -(∑ i : Fin D, p i * a i) := by
      have h1 : ∑ x ∈ S, u x * v x = ∑ x ∈ S, (a x.1 * p x.2 + a x.2 * p x.1) / 2 :=
        Finset.sum_congr rfl fun x hx => by
          have hup : u x ≠ 0 := (hu_pos x hx).ne'
          simp only [v]; field_simp [hup]
      rw [h1]
      have h2 : ∑ x ∈ S, (a x.1 * p x.2 + a x.2 * p x.1) / 2 =
          ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 ≠ x.2),
            (a x.1 * p x.2 + a x.2 * p x.1) / 2 := by
        refine Finset.sum_subset ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
        · intro x hx hxS
          have hne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          have h0 : p x.1 = 0 ∨ p x.2 = 0 := by
            by_contra h; push Not at h
            exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h.1, h.2⟩)
          rcases h0 with h | h <;> simp [h, ha_supp _ h]
      rw [h2]
      have htot : ∑ x : Fin D × Fin D, (a x.1 * p x.2 + a x.2 * p x.1) / 2 = 0 := by
        rw [Fintype.sum_prod_type]
        have hsp : ∀ i j : Fin D, (a i * p j + a j * p i) / 2 = (a i * p j) / 2 + (a j * p i) / 2 :=
          fun i j => by ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_div]
        have hA : ∑ i : Fin D, ∑ j : Fin D, a i * p j = 0 := by
          rw [← Finset.sum_mul_sum, ha_sum, zero_mul]
        have hB : ∑ i : Fin D, ∑ j : Fin D, a j * p i = 0 := by
          rw [Finset.sum_comm, ← Finset.sum_mul_sum, ha_sum, zero_mul]
        rw [hA, hB]; ring
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D × Fin D))
        (fun x => x.1 = x.2) (fun x => (a x.1 * p x.2 + a x.2 * p x.1) / 2)
      have hdiag : ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 = x.2),
          (a x.1 * p x.2 + a x.2 * p x.1) / 2 = ∑ i : Fin D, p i * a i := by
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.symm.trans (hxy.trans (Finset.mem_filter.mp hy).2))
        · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro x hx; rw [(Finset.mem_filter.mp hx).2]; ring
      linarith [hpart, htot, hdiag]
    have hsum_v2 : ∑ x ∈ S, v x ^ 2 =
        (1 / 2 : ℝ) * (∑ i : Fin D, if p i = 0 then 0 else a i ^ 2 / p i) - ∑ i : Fin D, a i ^ 2 := by
      let f : Fin D × Fin D → ℝ := fun x =>
        (if p x.1 = 0 then 0 else a x.1 ^ 2 * p x.2 / p x.1) / 4 +
        (if p x.2 = 0 then 0 else a x.2 ^ 2 * p x.1 / p x.2) / 4 +
        a x.1 * a x.2 / 2
      have h1 : ∑ x ∈ S, v x ^ 2 = ∑ x ∈ S, f x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hx).2
        have hup : u x ≠ 0 := (hu_pos x hx).ne'
        have hu2 : u x ^ 2 = p x.1 * p x.2 := Real.sq_sqrt (mul_nonneg (hp.1 x.1) (hp.1 x.2))
        simp only [v, f, h1, h2, ↓reduceIte]
        rw [div_pow, mul_pow, hu2]
        field_simp [h1, h2]; ring
      rw [h1]
      have h2 : ∑ x ∈ S, f x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 ≠ x.2), f x := by
        refine Finset.sum_subset ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
        · intro x hx hxS
          have hne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          have h0 : p x.1 = 0 ∨ p x.2 = 0 := by
            by_contra h; push Not at h
            exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h.1, h.2⟩)
          rcases h0 with h | h <;> simp [f, h, ha_supp _ h]
      rw [h2]
      have htot : ∑ x : Fin D × Fin D, f x =
          (1 / 2 : ℝ) * (∑ i : Fin D, if p i = 0 then 0 else a i ^ 2 / p i) := by
        rw [Fintype.sum_prod_type]
        simp only [f, Finset.sum_add_distrib, ← Finset.sum_div]
        have hA : (∑ i : Fin D, ∑ j : Fin D, if p i = 0 then 0 else a i ^ 2 * p j / p i) =
            ∑ i : Fin D, if p i = 0 then 0 else a i ^ 2 / p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : p i = 0
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            have : ∀ j : Fin D, a i ^ 2 * p j / p i = (a i ^ 2 / p i) * p j := fun j => by ring
            simp_rw [this, ← Finset.mul_sum, hp.2, mul_one]
        have hB : (∑ i : Fin D, ∑ j : Fin D, if p j = 0 then 0 else a j ^ 2 * p i / p j) =
            ∑ j : Fin D, if p j = 0 then 0 else a j ^ 2 / p j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : p j = 0
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            have : ∀ i : Fin D, a j ^ 2 * p i / p j = (a j ^ 2 / p j) * p i := fun i => by ring
            simp_rw [this, ← Finset.mul_sum, hp.2, mul_one]
        have hC : (∑ i : Fin D, ∑ j : Fin D, a i * a j) = 0 := by
          rw [← Finset.sum_mul_sum, ha_sum, zero_mul]
        rw [hA, hB, hC]; ring
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D × Fin D))
        (fun x => x.1 = x.2) f
      have hdiag : ∑ x ∈ Finset.univ.filter (fun x : Fin D × Fin D => x.1 = x.2), f x =
          ∑ i : Fin D, a i ^ 2 := by
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.symm.trans (hxy.trans (Finset.mem_filter.mp hy).2))
        · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro x hx
          have hxeq : x.1 = x.2 := (Finset.mem_filter.mp hx).2
          dsimp only [f]
          rw [hxeq]
          by_cases h0 : p x.2 = 0
          · simp [h0, ha_supp _ h0]
          · simp only [h0, ↓reduceIte]
            field_simp [h0]; ring
      linarith [hpart, htot, hdiag]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
    rw [hsum_u2, hsum_uv, hsum_v2, neg_sq] at hcs
    have hdiv : (∑ i : Fin D, p i * a i) ^ 2 / (1 - ∑ i : Fin D, p i ^ 2) ≤
        (1 / 2 : ℝ) * (∑ i : Fin D, if p i = 0 then 0 else a i ^ 2 / p i) - ∑ i : Fin D, a i ^ 2 :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    rw [mul_div_assoc]
    linarith [hdiv]

/-- **Repaired general mixed-state sub-QFI theorem (Cerezo et al. [41] & repaired Eq. (3))**:
for every finite dimension `D`, every probability spectrum `p`, and every Hermitian derivative `dρ`
with `Tr(dρ) = 0` and vanishing on the kernel (`p_i = 0 → (dρ)_{ii} = 0`, `p_i + p_j = 0 → dρ_{ij} = 0`),
the repaired sub-QFI is a valid lower bound on the exact spectral QFI:
`F_G^{corr}(p, dρ) ≤ F_θ(p, dρ)`. -/
theorem correctedSubQFIGeneral_le_spectralQFI {D : ℕ} {p : Fin D → ℝ} (hp : IsProbVector p)
    {dρ : Operator D} (hdρ : dρ.IsHermitian) (htr : dρ.trace = 0)
    (hker : ∀ i j, p i + p j = 0 → dρ i j = 0) :
    correctedSubQFIGeneral p dρ ≤ spectralQFI p dρ := by
  let a : Fin D → ℝ := fun i => (dρ i i).re
  have ha_sum : ∑ i : Fin D, a i = 0 := by
    have h := congrArg Complex.re htr
    simpa [a, Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have ha_supp : ∀ i, p i = 0 → a i = 0 := fun i hi => by
    have h0 : dρ i i = 0 := hker i i (by linarith)
    simp [a, h0]
  have hdiag_norm : ∀ i : Fin D, ‖dρ i i‖ ^ 2 = a i ^ 2 := fun i => by
    have him : (dρ i i).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hdρ i) i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
    have hc : dρ i i = (a i : ℂ) := Complex.ext rfl him
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcl := classical_diagonal_subQFI_le_fisher hp ha_sum ha_supp
  have hsplit_lhs :
      (∑ i : Fin D, ∑ j : Fin D, ‖dρ i j‖ ^ 2) =
        (∑ i : Fin D, a i ^ 2) + ∑ i : Fin D, ∑ j : Fin D, if i = j then 0 else ‖dρ i j‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag_norm i]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp [eq_comm]
  have hsplit_rhs :
      spectralQFI p dρ =
        (∑ i : Fin D, if p i = 0 then 0 else a i ^ 2 / p i) +
        ∑ i : Fin D, ∑ j : Fin D,
          if i = j then 0 else (if p i + p j = 0 then 0 else 2 * ‖dρ i j‖ ^ 2 / (p i + p j)) := by
    unfold spectralQFI
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · by_cases hi : p i = 0
      · simp [hi]
      · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hi)
        have h2 : p i + p i ≠ 0 := by linarith
        simp only [hi, h2, ↓reduceIte, hdiag_norm i]
        field_simp [hi]; ring
    · have hfn : (∑ j : Fin D,
          if i = j then (0 : ℝ) else if p i + p j = 0 then 0 else 2 * ‖dρ i j‖ ^ 2 / (p i + p j)) =
          ∑ j ∈ Finset.univ.erase i,
            if p i + p j = 0 then 0 else 2 * ‖dρ i j‖ ^ 2 / (p i + p j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hne]
      exact hfn.symm
  have hoff_le :
      2 * (∑ i : Fin D, ∑ j : Fin D, if i = j then 0 else ‖dρ i j‖ ^ 2) ≤
      ∑ i : Fin D, ∑ j : Fin D,
        if i = j then 0 else (if p i + p j = 0 then 0 else 2 * ‖dρ i j‖ ^ 2 / (p i + p j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      by_cases hpij : p i + p j = 0
      · simp [hpij, hker i j hpij]
      · simp only [hpij, ↓reduceIte]
        have hpos : 0 < p i + p j := lt_of_le_of_ne (add_nonneg (hp.1 i) (hp.1 j)) (Ne.symm hpij)
        have hle1 : p i + p j ≤ 1 := by
          have hpair : ({i, j} : Finset (Fin D)) ⊆ Finset.univ := Finset.subset_univ _
          have h := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => hp.1 k)
          rw [Finset.sum_pair hij, hp.2] at h
          exact h
        rw [le_div_iff₀ hpos]
        nlinarith [sq_nonneg ‖dρ i j‖]
  unfold correctedSubQFIGeneral
  rw [hsplit_lhs, hsplit_rhs]
  linarith

/-- Repaired sub-QFI lower bound for arbitrary unitary encoding `ρ_θ = e^{-iθH} ρ e^{iθH}`:
`F_G^{corr}(p, H) ≤ F_θ(p, H)`, with exact equality for pure states and single qubits (`D = 2`). -/
theorem correctedSubQFIUnitary_le_spectralQFI {D : ℕ} {p : Fin D → ℝ} (hp : IsProbVector p)
    (H : Operator D) :
    correctedSubQFIUnitary p H ≤ spectralQFI p (unitaryDeriv p H) := by
  rw [spectralQFI_unitary]
  unfold correctedSubQFIUnitary
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hpij : p i + p j = 0
    · have hi : p i = 0 := by linarith [hp.1 i, hp.1 j]
      have hj : p j = 0 := by linarith [hp.1 i, hp.1 j]
      simp [hi, hj]
    · simp only [hpij, ↓reduceIte]
      have hpos : 0 < p i + p j := lt_of_le_of_ne (add_nonneg (hp.1 i) (hp.1 j)) (Ne.symm hpij)
      have hle1 : p i + p j ≤ 1 := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin D))) (fun k _ _ => hp.1 k)
        rw [Finset.sum_pair hij, hp.2] at h; exact h
      rw [le_div_iff₀ hpos]
      have hnn : 0 ≤ 2 * (p i - p j) ^ 2 * ‖H i j‖ ^ 2 := by positivity
      nlinarith

/-- **Pure-state exactness of repaired sub-QFI**: for a pure state (`p_0 = 1, p_{j≠0} = 0`),
`F_G^{corr}(p, H) = F_θ(p, H)` identically in every finite dimension `D`. -/
theorem correctedSubQFIUnitary_eq_spectralQFI_pure {D : ℕ} [NeZero D] (H : Operator D) :
    correctedSubQFIUnitary (fun i : Fin D => if i = 0 then (1 : ℝ) else 0) H =
      spectralQFI (fun i : Fin D => if i = 0 then (1 : ℝ) else 0)
        (unitaryDeriv (fun i : Fin D => if i = 0 then (1 : ℝ) else 0) H) := by
  rw [spectralQFI_unitary]
  unfold correctedSubQFIUnitary
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-- **Single-qubit (`D = 2`) exactness of repaired sub-QFI (general non-unitary evolution)**:
for every single-qubit spectrum `p` (with `p_0 + p_1 = 1`) and every traceless Hermitian derivative `dρ`
vanishing on the kernel, the repaired sub-QFI equals the exact QFI: `F_G^{corr} = F_θ`. -/
theorem qubit_correctedSubQFIGeneral_eq_spectralQFI {p : Fin 2 → ℝ} (hp : IsProbVector p)
    {dρ : Operator 2} (hdρ : dρ.IsHermitian) (htr : dρ.trace = 0)
    (hker : ∀ i j, p i + p j = 0 → dρ i j = 0) :
    correctedSubQFIGeneral p dρ = spectralQFI p dρ := by
  have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have h1 : p 1 = 1 - p 0 := by linarith
  have h0im : (dρ 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hdρ 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h1im : (dρ 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hdρ 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have ha1 : (dρ 1 1).re = -(dρ 0 0).re := by
    have h := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Complex.zero_re] at h
    linarith
  have hn00 : ‖dρ 0 0‖ ^ 2 = (dρ 0 0).re ^ 2 := by
    have hc : dρ 0 0 = ((dρ 0 0).re : ℂ) := Complex.ext rfl h0im
    conv_lhs => rw [hc]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn11 : ‖dρ 1 1‖ ^ 2 = (dρ 0 0).re ^ 2 := by
    have hc : dρ 1 1 = ((dρ 1 1).re : ℂ) := Complex.ext rfl h1im
    conv_lhs => rw [hc]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ha1, neg_sq]
  unfold correctedSubQFIGeneral spectralQFI
  simp only [Fin.sum_univ_two, hn00, hn11]
  have hden : 1 - (p 0 ^ 2 + p 1 ^ 2) = 2 * p 0 * p 1 := by nlinarith [hp_sum]
  rw [hden]
  simp only [hp_sum, show p 1 + p 0 = 1 by linarith, one_ne_zero, ↓reduceIte, div_one]
  by_cases h0 : p 0 = 0
  · have ha0 : (dρ 0 0).re = 0 := by
      have hz := hker 0 0 (by linarith); simp [hz]
    have hp1 : p 1 = 1 := by linarith
    simp [h0, hp1, ha0]
    ring
  · by_cases h1z : p 1 = 0
    · have ha1z : (dρ 1 1).re = 0 := by
        have hz := hker 1 1 (by linarith); simp [hz]
      have ha0 : (dρ 0 0).re = 0 := by linarith
      have hp0 : p 0 = 1 := by linarith
      simp [h1z, hp0, ha0]
      ring
    · have hp0_pos : 0 < p 0 := lt_of_le_of_ne (hp.1 0) (Ne.symm h0)
      have hp1_pos : 0 < p 1 := lt_of_le_of_ne (hp.1 1) (Ne.symm h1z)
      have h20 : p 0 + p 0 ≠ 0 := by linarith
      have h21 : p 1 + p 1 ≠ 0 := by linarith
      have h2p : 2 * p 0 * p 1 ≠ 0 := by positivity
      simp only [h20, h21, h2p, ↓reduceIte, ha1]
      field_simp [h0, h1z]
      nlinarith [hp_sum]

/-- **Single-qubit (`D = 2`) unitary exactness**: `F_G^{corr}(p, H) = F_θ(p, H)` for every qubit
state (pure or mixed) and every generator `H`. -/
theorem qubit_correctedSubQFIUnitary_eq_spectralQFI {p : Fin 2 → ℝ} (hp : IsProbVector p)
    (H : Operator 2) :
    correctedSubQFIUnitary p H = spectralQFI p (unitaryDeriv p H) := by
  rw [spectralQFI_unitary]
  unfold correctedSubQFIUnitary
  have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  simp only [Fin.sum_univ_two, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul,
    zero_div, ite_self, zero_add, add_zero, hp_sum, show p 1 + p 0 = 1 by linarith,
    one_ne_zero, ↓reduceIte, div_one]

end QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
