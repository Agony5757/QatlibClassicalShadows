/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variance Form Factors, Exact Maximally Mixed Second Moment, and Erratum e001

Formalizes [HuHamShad21] (`2102.10132v2`, Hong-Ye Hu & Yi-Zhuang You,
*Hamiltonian-Driven Shadow Tomography of Quantum States*), Eqs. (14)–(18) and
Appendices B–D (Eqs. (B7)–(B16), (C1)–(C7), (D1)–(D3)):

1. **Exact finite-`D` second moment on the maximally mixed state `ρ = I/D`**:
   For ANY finite unitary ensemble whose shadow channel has the two-rate form
   `M = twoRateChannel c_o c_d` (`c_o, c_d ≠ 0`) and ANY Hermitian traceless observable
   `O = O_o + O_d`, the single-shot second moment under `shadowShotLaw` equals
   `E_{ρ=I/D}[ô²] = (c_o⁻¹ / D) Tr(O_o²) + (c_d⁻¹ / D) Tr(O_d²)` identically with zero
   approximations, converging to `(1 - r⁴)⁻¹ Tr(O_o²)` and `(1 + D r⁴)⁻¹ Tr(O_d²)` in the
   large-`D` scaling limits.
2. **Appendix B form factors `f₁..f₈` (Eqs. (B7), (B10)–(B16))**:
   Exact rational factorizations (`f₁(r) = (1 + 2r²)/(1 + r²)²`, `f₁ + f₃/D = 1/(1 - r⁴)`,
   `f₆ = r²/D`), global range bounds (`3/4 < f₁ ≤ 1`, `3/2 < f₂ ≤ 2`, `0 < f₄ ≤ 1`,
   `f₅ ≤ 9/4 + (3√3/16)√D` via a purely algebraic sum-of-squares proof), exact peak
   `f₅(D, (3/D)^{1/4}) = 5/4 + (3√3/16)√D` (Eq. (B16)), and rigorous `Filter.Tendsto`
   early-time (`f₃ ~ D/(2t²)`, Eqs. (B12)/(D2)) and long-time limits (Eqs. (B11), (B13)–(B15)).
3. **Variance kernel `V[O⊗²]`, dynamic form factors `F_o, F_d`, and Erratum `e001`**:
   Formalizes the printed literal Eq. (16)/(B9)/(D1) kernel (with traceless `ρ_d`) alongside
   the corrected kernel (with full diagonal `diag(ρ) = (1/D)I + ρ_d`) and proves **Erratum `e001`**:
   because `Tr(O_o² ρ_d) = Tr(ρ_d) = 0` for every off-diagonal Pauli operator (`O_o² = I`) and
   for every `O_o` on `ρ = I/D`, the printed Eq. (16)/(B9)/(D1) gives `F_o^{lit} = f₁ + f₂/D ≤ 1 + 2/D`
   (bounded as `t → 0`), directly contradicting Eq. (C5), Eq. (18) (`F_o = 1/(1 - r⁴)`), and the
   exact `ρ = I/D` second moment; replacing `ρ_d` by `diag(ρ)` restores exact consistency across
   Eqs. (16), (18), (B9), (C5), and the exact `ρ = I/D` second moment.
4. **Long-time limit, scrambling beats, and intermediate time window (`c008`, `c009`)**:
   Proves Eq. (17) (`F_o(∞) = F_d(∞) ≤ 3`), Eq. (18)/(C5)/(C7) Pauli closed forms with
   explicit finite-`D` error bounds, Appendix D Case 3 projector peak, scrambling-beat maxima
   `f₄(t_k) = 1` at zeros `r(t_k) = 0`, characteristic scale `t_d = D^{1/6}`, and the
   simultaneous intermediate-window advantage `F_o = O(1)` & `F_d = O(1/D)` (exponential
   speedup over 2-design shadows for diagonal observables without losing off-diagonal efficiency).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction

namespace QatlibClassicalShadows.Papers.HuHamShad21.VarianceFormFactors

/-! ## Section 1: Density-Operator Positivity & Exact Maximally Mixed State Second Moment -/

/-- Maximally mixed `D`-dimensional quantum state `ρ = (1 / D) • I`. -/
def maxMixedState (D : ℕ) : Operator D :=
  ((1 : ℂ) / (D : ℂ)) • (1 : Operator D)

theorem maxMixedState_density {D : ℕ} (hD : 0 < D) :
    IsDensityOperator (maxMixedState D) := by
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hpos : (0 : ℂ) ≤ (1 : ℂ) / (D : ℂ) := by
    rw [show (1 : ℂ) / (D : ℂ) = ((1 / (D : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
  constructor
  · exact Matrix.PosSemidef.one.smul hpos
  · simp [maxMixedState, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hD0]

theorem diagPart_density {D : ℕ} {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (diagPart ρ) := by
  constructor
  · unfold diagPart
    exact Matrix.posSemidef_diagonal_iff.mpr fun i => hρ.1.diag_nonneg (i := i)
  · rw [trace_diagPart, hρ.2]

/-- Trace of the product of two positive semidefinite operators has nonnegative real part. -/
theorem trace_mul_posSemidef_re_nonneg {D : ℕ} {P Q : Operator D}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have hQH : Q.IsHermitian := hQ.isHermitian
  let U : Matrix (Fin D) (Fin D) ℂ := (hQH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hspec : Q = U * Matrix.diagonal (fun i => (hQH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hQH.spectral_theorem
  have htr : (P * Q).trace =
      ∑ i : Fin D, (Uᴴ * P * U) i i * (hQH.eigenvalues i : ℂ) := by
    calc
      (P * Q).trace = (P * (U * Matrix.diagonal (fun i => (hQH.eigenvalues i : ℂ)) * Uᴴ)).trace := by
        conv_lhs => rw [hspec]
      _ = (Uᴴ * P * U * Matrix.diagonal (fun i => (hQH.eigenvalues i : ℂ))).trace := by
        rw [← Matrix.mul_assoc P, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin D, (Uᴴ * P * U) i i * (hQH.eigenvalues i : ℂ) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hU_psd : (Uᴴ * P * U).PosSemidef := hP.conjTranspose_mul_mul_same U
  have hdiag_nonneg : 0 ≤ ((Uᴴ * P * U) i i).re := (Complex.nonneg_iff.mp (hU_psd.diag_nonneg (i := i))).1
  have hev_nonneg : 0 ≤ hQH.eigenvalues i := hQ.eigenvalues_nonneg i
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg hdiag_nonneg hev_nonneg

/-- Every density operator satisfies `ρ ≤ I`, i.e., `(I - ρ).PosSemidef`. -/
theorem density_one_sub_posSemidef {D : ℕ} {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    ((1 : Operator D) - ρ).PosSemidef := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hUUh : U * Uᴴ = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using hmem
  have hspec : ρ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hev_nonneg : ∀ i : Fin D, 0 ≤ hH.eigenvalues i := fun i => hρ.1.eigenvalues_nonneg i
  have hsum_ev : (∑ i : Fin D, hH.eigenvalues i) = 1 := by
    have htr : ρ.trace = ∑ i : Fin D, (hH.eigenvalues i : ℂ) := by
      simpa using hH.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re (htr.symm.trans hρ.2)
    simpa [Complex.re_sum] using hre
  have hev_le_one : ∀ i : Fin D, hH.eigenvalues i ≤ 1 := fun i => by
    have hle : hH.eigenvalues i ≤ ∑ j : Fin D, hH.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hev_nonneg j) (Finset.mem_univ i)
    linarith
  have hdiag_psd : (Matrix.diagonal (fun i : Fin D => ((1 - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr (hev_le_one i)], by simp⟩
  have hrew : (1 : Operator D) - ρ =
      U * Matrix.diagonal (fun i : Fin D => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hsub : (1 : Operator D) - Matrix.diagonal (fun i : Fin D => (hH.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i : Fin D => ((1 - hH.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc
      (1 : Operator D) - ρ
          = U * 1 * Uᴴ - U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
            rw [Matrix.mul_one, hUUh, ← hspec]
      _ = U * ((1 : Operator D) - Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by rw [hsub]
  rw [hrew]
  exact hdiag_psd.mul_mul_conjTranspose_same U

/-- For any positive semidefinite `P` and density operator `ρ`, `0 ≤ Re Tr(P ρ) ≤ Re Tr(P)`. -/
theorem trace_mul_density_bounds {D : ℕ} {P ρ : Operator D}
    (hP : P.PosSemidef) (hρ : IsDensityOperator ρ) :
    0 ≤ (P * ρ).trace.re ∧ (P * ρ).trace.re ≤ P.trace.re := by
  have hlo : 0 ≤ (P * ρ).trace.re := trace_mul_posSemidef_re_nonneg hP hρ.1
  have hdiff : 0 ≤ (P * ((1 : Operator D) - ρ)).trace.re :=
    trace_mul_posSemidef_re_nonneg hP (density_one_sub_posSemidef hρ)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hdiff
  exact ⟨hlo, by linarith⟩

/-- For any Hermitian `A`, `(A * A).trace.re = ∑ i, ∑ j, ‖A i j‖² ≥ 0`, and `> 0` whenever `A ≠ 0`. -/
theorem trace_sq_re_eq_sum_normSq {D : ℕ} {A : Operator D} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (A i j) := by
  have hterm (i j : Fin D) : (A i j * A j i).re = Complex.normSq (A i j) := by
    have hji : A j i = star (A i j) := by
      have h := congrFun (congrFun hA.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hji]
    simp [Complex.normSq_apply, Complex.mul_re]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j

theorem trace_sq_pos_of_hermitian_ne_zero {D : ℕ} {A : Operator D}
    (hA : A.IsHermitian) (hne : A ≠ 0) :
    0 < (A * A).trace.re := by
  rw [trace_sq_re_eq_sum_normSq hA]
  have hex : ∃ i j : Fin D, A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    exact hall i j
  rcases hex with ⟨i₀, j₀, hne₀⟩
  have hpos₀ : 0 < Complex.normSq (A i₀ j₀) := Complex.normSq_pos.mpr hne₀
  have hle_j : Complex.normSq (A i₀ j₀) ≤ ∑ j : Fin D, Complex.normSq (A i₀ j) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
  have hle_i : (∑ j : Fin D, Complex.normSq (A i₀ j)) ≤
      ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (A i j) :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i₀)
  linarith

theorem twoRateChannel_hermitian {D : ℕ} (co cd : ℝ) {A : Operator D} (hA : A.IsHermitian) :
    (twoRateChannel co cd A).IsHermitian := by
  unfold twoRateChannel
  have h1 : (scalarPart A).IsHermitian := scalarPart_hermitian hA
  have h2 : ((co : ℂ) • offDiagPart A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (offDiagPart_hermitian hA).eq]
  have h3 : ((cd : ℂ) • tracelessDiagPart A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (tracelessDiagPart_hermitian hA).eq]
  exact (h1.add h2).add h3

theorem offDiagPart_twoRateChannel {D : ℕ} (co cd : ℝ) (A : Operator D) :
    offDiagPart (twoRateChannel co cd A) = (co : ℂ) • offDiagPart A := by
  simp only [twoRateChannel, offDiagPart_add, offDiagPart_smul, offDiagPart_scalarPart,
    offDiagPart_offDiagPart, offDiagPart_tracelessDiagPart, smul_zero, add_zero, zero_add]

theorem tracelessDiagPart_twoRateChannel {D : ℕ} (hD : 0 < D) (co cd : ℝ) (A : Operator D) :
    tracelessDiagPart (twoRateChannel co cd A) = (cd : ℂ) • tracelessDiagPart A := by
  simp only [twoRateChannel, tracelessDiagPart_add, tracelessDiagPart_smul,
    tracelessDiagPart_scalarPart hD, tracelessDiagPart_offDiagPart,
    tracelessDiagPart_tracelessDiagPart hD, smul_zero, add_zero, zero_add]

theorem trace_mul_twoRateChannel {D : ℕ} (hD : 0 < D) (co cd : ℝ) (A B : Operator D) :
    (A * twoRateChannel co cd B).trace = (twoRateChannel co cd A * B).trace := by
  rw [trace_mul_three_sector hD A (twoRateChannel co cd B),
    trace_mul_three_sector hD (twoRateChannel co cd A) B,
    trace_twoRateChannel hD, trace_twoRateChannel hD,
    offDiagPart_twoRateChannel, offDiagPart_twoRateChannel,
    tracelessDiagPart_twoRateChannel hD, tracelessDiagPart_twoRateChannel hD]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem bornProb_maxMixedState {D : ℕ} {U : Operator D} (hU : IsUnitaryOp U)
    (b : Fin D) :
    bornProb U (maxMixedState D) b = 1 / (D : ℝ) := by
  have hmul : U * maxMixedState D * Uᴴ = maxMixedState D := by
    unfold maxMixedState
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU.1]
  have hre : ((maxMixedState D) b b).re = 1 / (D : ℝ) := by
    simp [maxMixedState]
  unfold bornProb
  rw [hmul, hre]

/-- **Exact finite-`D` second moment on the maximally mixed state `ρ = I / D`**.
For ANY finite unitary ensemble `(μ, U)` whose shadow channel has the two-rate form
`shadowChannel μ U = twoRateChannel c_o c_d` (`c_o ≠ 0, c_d ≠ 0`) and ANY traceless Hermitian
observable `O = O_o + O_d`, the single-shot second moment of `ô = Re Tr(O M⁻¹(σ̂))` under
`shadowShotLaw μ U hU (maxMixedState_density hD)` equals
`(c_o⁻¹ / D) Tr(O_o²) + (c_d⁻¹ / D) Tr(O_d²)` identically, with zero large-`D` approximations. -/
theorem maxMixed_secondMoment_twoRate {ι : Type} [Fintype ι] {D : ℕ} (hD : 0 < D)
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    {co cd : ℝ} (hco : co ≠ 0) (hcd : cd ≠ 0)
    (hchan : ∀ X : Operator D, shadowChannel μ U X = twoRateChannel co cd X)
    {O : Operator D} (hOH : O.IsHermitian) (hOtr : O.trace = 0) :
    (shadowShotLaw μ U hU (maxMixedState_density hD)).expect
      (fun p => ((O * twoRateLinearMap co⁻¹ cd⁻¹ (snapshot (U p.1) p.2)).trace.re) ^ 2) =
      (co⁻¹ / (D : ℝ)) * (offDiagPart O * offDiagPart O).trace.re +
      (cd⁻¹ / (D : ℝ)) * (tracelessDiagPart O * tracelessDiagPart O).trace.re := by
  let A : Operator D := twoRateChannel co⁻¹ cd⁻¹ O
  have hAH : A.IsHermitian := twoRateChannel_hermitian co⁻¹ cd⁻¹ hOH
  have hMA : shadowChannel μ U A = O := by
    rw [hchan A]
    unfold A
    rw [twoRateChannel_comp hD, mul_inv_cancel₀ hco, mul_inv_cancel₀ hcd, twoRateChannel_one_one]
  -- For each shot (i, b), Tr(O M⁻¹(snapshot)) = Tr(A snapshot) = (U i A U iᴴ)_{bb}, which is real
  have hshot (i : ι) (b : Fin D) :
      ((O * twoRateLinearMap co⁻¹ cd⁻¹ (snapshot (U i) b)).trace.re : ℂ) =
        (U i * A * (U i)ᴴ) b b := by
    have htr : (O * twoRateLinearMap co⁻¹ cd⁻¹ (snapshot (U i) b)).trace =
        (U i * A * (U i)ᴴ) b b := by
      change (O * twoRateChannel co⁻¹ cd⁻¹ (snapshot (U i) b)).trace = _
      rw [trace_mul_twoRateChannel hD co⁻¹ cd⁻¹ O (snapshot (U i) b), Matrix.trace_mul_comm]
      exact trace_snapshot_mul (U i) b A
    rw [htr]
    have hUAU : (U i * A * (U i)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hAH.eq, Matrix.mul_assoc]
    have hdiag := congrFun (congrFun hUAU b) b
    simp only [Matrix.conjTranspose_apply] at hdiag
    exact Complex.conj_eq_iff_re.mp hdiag
  -- Key identity: ∑_{i,b} μ_i ((U i A U iᴴ)_{bb})² = Tr(A M(A)) = Tr(A O)
  have hC :
      (∑ i : ι, ∑ b : Fin D, (μ.prob i : ℂ) *
        (((O * twoRateLinearMap co⁻¹ cd⁻¹ (snapshot (U i) b)).trace.re : ℂ) ^ 2)) =
        (A * O).trace := by
    have hstep : (A * shadowChannel μ U A).trace =
        ∑ i : ι, ∑ b : Fin D, (μ.prob i : ℂ) * ((U i * A * (U i)ᴴ) b b) ^ 2 := by
      unfold shadowChannel
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.trace_mul_comm A (snapshot (U i) b), trace_snapshot_mul (U i) b A]
      ring
    conv_rhs => rw [← hMA]
    rw [hstep]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hshot i b]
  -- Evaluate Tr(A O) by three-sector orthogonality using Tr(O) = 0
  have hAO : (A * O).trace =
      ((co⁻¹ : ℝ) : ℂ) * (offDiagPart O * offDiagPart O).trace +
      ((cd⁻¹ : ℝ) : ℂ) * (tracelessDiagPart O * tracelessDiagPart O).trace := by
    rw [trace_mul_three_sector hD A O]
    simp only [A, trace_twoRateChannel hD, hOtr, mul_zero, zero_div, zero_add,
      offDiagPart_twoRateChannel, tracelessDiagPart_twoRateChannel hD,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  -- Combine with bornProb (U i) (maxMixedState D) b = 1 / D
  have hC_re :
      (∑ i : ι, ∑ b : Fin D, μ.prob i *
        ((O * twoRateLinearMap co⁻¹ cd⁻¹ (snapshot (U i) b)).trace.re) ^ 2) =
      co⁻¹ * (offDiagPart O * offDiagPart O).trace.re +
      cd⁻¹ * (tracelessDiagPart O * tracelessDiagPart O).trace.re := by
    have h := congrArg Complex.re (hC.trans hAO)
    simpa only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sq, ← Complex.ofReal_mul] using h
  unfold FinDist.expect shadowShotLaw
  dsimp only
  rw [Fintype.sum_prod_type]
  have hpull :
      (∑ i : ι, ∑ b : Fin D,
        μ.prob i * bornProb (U i) (maxMixedState D) b *
          ((O * twoRateLinearMap co⁻¹ cd⁻¹ (snapshot (U i) b)).trace.re) ^ 2) =
      (1 / (D : ℝ)) * (∑ i : ι, ∑ b : Fin D,
        μ.prob i * ((O * twoRateLinearMap co⁻¹ cd⁻¹ (snapshot (U i) b)).trace.re) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [bornProb_maxMixedState (hU i) b]
    ring
  rw [hpull, hC_re]
  ring

/-- Specialization of `maxMixed_secondMoment_twoRate` to the Hamiltonian-driven shadow channel
`hamChannel D r1 r2`: `E_{ρ=I/D}[ô²] = (α_D / D) Tr(O_o²) + (β_D / D) Tr(O_d²)`. -/
theorem maxMixed_secondMoment_hamChannel {ι : Type} [Fintype ι] {D : ℕ} (hD : 0 < D)
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    {r1 r2 : ℝ} (ho : offRateD D r1 r2 ≠ 0) (hd : diagRateD D r1 r2 ≠ 0)
    (hchan : ∀ X : Operator D, shadowChannel μ U X = hamChannel D r1 r2 X)
    {O : Operator D} (hOH : O.IsHermitian) (hOtr : O.trace = 0) :
    (shadowShotLaw μ U hU (maxMixedState_density hD)).expect
      (fun p => ((O * twoRateLinearMap (alphaD D r1 r2) (betaD D r1 r2)
          (snapshot (U p.1) p.2)).trace.re) ^ 2) =
      (alphaD D r1 r2 / (D : ℝ)) * (offDiagPart O * offDiagPart O).trace.re +
      (betaD D r1 r2 / (D : ℝ)) * (tracelessDiagPart O * tracelessDiagPart O).trace.re :=
  maxMixed_secondMoment_twoRate hD μ U hU ho hd hchan hOH hOtr

/-- Large-`D` limit of the exact maximally mixed off-diagonal variance factor:
`α_D(r, r₂) / D → 1 / (1 - r⁴)` for every fixed `|r| < 1` and `r₂ : ℝ`, matching Eq. (18). -/
theorem tendsto_alphaD_div_D_eq_inv_one_sub_r4 {r : ℝ} (hr : |r| < 1) (r2 : ℝ) :
    Filter.Tendsto (fun D : ℕ => alphaD D r r2 / (D : ℝ))
      Filter.atTop (nhds (1 / (1 - r ^ 4))) := by
  have hr4_lt : r ^ 4 < 1 := by
    have hsq : r ^ 2 < 1 := by
      have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
      simpa using h
    nlinarith [sq_nonneg r]
  have h1mr4_ne : (1 : ℝ) - r ^ 4 ≠ 0 := by linarith
  have hinvD : Filter.Tendsto (fun D : ℕ => ((D : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1pInv : Filter.Tendsto (fun D : ℕ => 1 + ((D : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinvD
  have hD_div_Dp1 : Filter.Tendsto (fun D : ℕ => (D : ℝ) / ((D : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have hev : (fun D : ℕ => (D : ℝ) / ((D : ℝ) + 1)) =ᶠ[Filter.atTop]
        (fun D : ℕ => (1 : ℝ) / (1 + ((D : ℝ))⁻¹)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with D hD
      have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hD0]
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div h1pInv (by norm_num)
  have hD_lam : Filter.Tendsto (fun D : ℕ => (D : ℝ) * lambdaD D r r2) Filter.atTop (nhds (r ^ 4)) := by
    have hev : (fun D : ℕ => (D : ℝ) * lambdaD D r r2) =ᶠ[Filter.atTop]
        (fun D : ℕ => ((r ^ 2 + r2 * ((D : ℝ))⁻¹) ^ 2 - 4 * r ^ 2 * ((D : ℝ))⁻¹ ^ 2) /
          ((1 + 3 * ((D : ℝ))⁻¹) * (1 - ((D : ℝ))⁻¹ ^ 2))) := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with D hD
      have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hD0 : (D : ℝ) ≠ 0 := by linarith
      have hDp3 : (D : ℝ) + 3 ≠ 0 := by linarith
      have hDsq : (D : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      unfold lambdaD
      field_simp [hD0, hDp3, hDsq]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hnum : Filter.Tendsto
        (fun D : ℕ => (r ^ 2 + r2 * ((D : ℝ))⁻¹) ^ 2 - 4 * r ^ 2 * ((D : ℝ))⁻¹ ^ 2)
        Filter.atTop (nhds (r ^ 4)) := by
      have h1 := (((tendsto_const_nhds (x := r ^ 2)).add (hinvD.const_mul r2)).pow 2).sub
        ((hinvD.pow 2).const_mul (4 * r ^ 2))
      convert h1 using 2
      ring
    have hden : Filter.Tendsto
        (fun D : ℕ => (1 + 3 * ((D : ℝ))⁻¹) * (1 - ((D : ℝ))⁻¹ ^ 2))
        Filter.atTop (nhds 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinvD.const_mul 3)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvD.pow 2))
      simpa using h1
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  have hDoff : Filter.Tendsto (fun D : ℕ => (D : ℝ) * offRateD D r r2)
      Filter.atTop (nhds (1 - r ^ 4)) := by
    have heq : (fun D : ℕ => (D : ℝ) * offRateD D r r2) =
        (fun D : ℕ => (D : ℝ) / ((D : ℝ) + 1) - (D : ℝ) * lambdaD D r r2) := by
      funext D; unfold offRateD; ring
    rw [heq]
    exact hD_div_Dp1.sub hD_lam
  have hev_alpha : (fun D : ℕ => alphaD D r r2 / (D : ℝ)) =ᶠ[Filter.atTop]
      (fun D : ℕ => ((D : ℝ) * offRateD D r r2)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with D _
    unfold alphaD
    rw [div_eq_mul_inv, mul_inv, mul_comm]
  refine Filter.Tendsto.congr' hev_alpha.symm ?_
  simpa [one_div] using hDoff.inv₀ h1mr4_ne

/-- Large-`D` ratio equivalence of the exact maximally mixed diagonal variance factor:
for every fixed `r ≠ 0` and `r₂ : ℝ`, `(1 + D r⁴) · (β_D(r, r₂) / D) → 1` as `D → ∞`,
confirming `β_D / D ~ 1 / (1 + D r⁴)` (Eq. (18)). -/
theorem tendsto_betaD_div_D_ratio_eq_one {r : ℝ} (hr : r ≠ 0) (r2 : ℝ) :
    Filter.Tendsto (fun D : ℕ => (1 + (D : ℝ) * r ^ 4) * (betaD D r r2 / (D : ℝ)))
      Filter.atTop (nhds 1) := by
  have hr4_pos : 0 < r ^ 4 := by positivity
  have hinvD : Filter.Tendsto (fun D : ℕ => ((D : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1pInv : Filter.Tendsto (fun D : ℕ => 1 + ((D : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinvD
  have hnum : Filter.Tendsto (fun D : ℕ => ((D : ℝ))⁻¹ + r ^ 4) Filter.atTop (nhds (r ^ 4)) := by
    simpa using hinvD.add (tendsto_const_nhds (x := r ^ 4))
  have hD_lam : Filter.Tendsto (fun D : ℕ => (D : ℝ) * lambdaD D r r2) Filter.atTop (nhds (r ^ 4)) := by
    have hev : (fun D : ℕ => (D : ℝ) * lambdaD D r r2) =ᶠ[Filter.atTop]
        (fun D : ℕ => ((r ^ 2 + r2 * ((D : ℝ))⁻¹) ^ 2 - 4 * r ^ 2 * ((D : ℝ))⁻¹ ^ 2) /
          ((1 + 3 * ((D : ℝ))⁻¹) * (1 - ((D : ℝ))⁻¹ ^ 2))) := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with D hD
      have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hD0 : (D : ℝ) ≠ 0 := by linarith
      have hDp3 : (D : ℝ) + 3 ≠ 0 := by linarith
      have hDsq : (D : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      unfold lambdaD
      field_simp [hD0, hDp3, hDsq]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hn : Filter.Tendsto
        (fun D : ℕ => (r ^ 2 + r2 * ((D : ℝ))⁻¹) ^ 2 - 4 * r ^ 2 * ((D : ℝ))⁻¹ ^ 2)
        Filter.atTop (nhds (r ^ 4)) := by
      have h1 := (((tendsto_const_nhds (x := r ^ 2)).add (hinvD.const_mul r2)).pow 2).sub
        ((hinvD.pow 2).const_mul (4 * r ^ 2))
      convert h1 using 2
      ring
    have hd : Filter.Tendsto
        (fun D : ℕ => (1 + 3 * ((D : ℝ))⁻¹) * (1 - ((D : ℝ))⁻¹ ^ 2))
        Filter.atTop (nhds 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinvD.const_mul 3)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvD.pow 2))
      simpa using h1
    simpa [Pi.div_def] using hn.div hd (by norm_num)
  have hinvDp1 : Filter.Tendsto (fun D : ℕ => 1 / ((D : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hev : (fun D : ℕ => 1 / ((D : ℝ) + 1)) =ᶠ[Filter.atTop]
        (fun D : ℕ => ((D : ℝ))⁻¹ / (1 + ((D : ℝ))⁻¹)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with D hD
      have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hD0]
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa [Pi.div_def] using hinvD.div h1pInv (by norm_num)
  have hden : Filter.Tendsto (fun D : ℕ => diagRateD D r r2) Filter.atTop (nhds (r ^ 4)) := by
    unfold diagRateD
    simpa using hinvDp1.add hD_lam
  have hev_ratio :
      (fun D : ℕ => (1 + (D : ℝ) * r ^ 4) * (betaD D r r2 / (D : ℝ))) =ᶠ[Filter.atTop]
        (fun D : ℕ => (((D : ℝ))⁻¹ + r ^ 4) / diagRateD D r r2) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with D hD
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold betaD
    field_simp [hD0]
  refine Filter.Tendsto.congr' hev_ratio.symm ?_
  simpa [Pi.div_def, div_self hr4_pos.ne'] using hnum.div hden hr4_pos.ne'

/-! ## Section 2: Appendix B Dynamic Form Factors `f₁..f₈` (Eqs. (B7), (B10)–(B16)) -/

/-- Appendix B Eq. (B7): `f₁(r) = (1 - 3 r⁴ + 2 r⁶) / (1 - r⁴)²`. -/
def f1 (r : ℝ) : ℝ :=
  (1 - 3 * r ^ 4 + 2 * r ^ 6) / (1 - r ^ 4) ^ 2

/-- Appendix B Eq. (B7): `f₂(r) = 2 f₁(r)`. -/
def f2 (r : ℝ) : ℝ :=
  2 * f1 r

/-- Appendix B Eq. (B7): `f₃(D, r) = 2 D (r⁴ - r⁶) / (1 - r⁴)²`. -/
def f3 (D r : ℝ) : ℝ :=
  (2 * D * (r ^ 4 - r ^ 6)) / (1 - r ^ 4) ^ 2

/-- Appendix B Eq. (B7): `f₄(D, r) = 1 / (1 + D r⁴)`. -/
def f4 (D r : ℝ) : ℝ :=
  1 / (1 + D * r ^ 4)

/-- Appendix B Eq. (B7): `f₅(D, r) = (2 + D² r⁶ + 6 D r⁴) / (1 + D r⁴)²`. -/
def f5 (D r : ℝ) : ℝ :=
  (2 + D ^ 2 * r ^ 6 + 6 * D * r ^ 4) / (1 + D * r ^ 4) ^ 2

/-- Appendix B Eq. (B7): `f₆(D, r) = (r² - r⁶) / (D (1 - r⁴))`. -/
def f6 (D r : ℝ) : ℝ :=
  (r ^ 2 - r ^ 6) / (D * (1 - r ^ 4))

/-- Appendix B Eq. (B7): `f₇(D, r) = r⁶ / (1 + D r⁴)`. -/
def f7 (D r : ℝ) : ℝ :=
  r ^ 6 / (1 + D * r ^ 4)

/-- Appendix B Eq. (B7): `f₈(D, r) = (2 D (r⁴ - r⁶) + 2) / ((1 + D r⁴)(1 - r⁴))`. -/
def f8 (D r : ℝ) : ℝ :=
  (2 * D * (r ^ 4 - r ^ 6) + 2) / ((1 + D * r ^ 4) * (1 - r ^ 4))

@[simp] theorem f1_zero : f1 0 = 1 := by norm_num [f1]
@[simp] theorem f2_zero : f2 0 = 2 := by norm_num [f2, f1]
@[simp] theorem f3_zero (D : ℝ) : f3 D 0 = 0 := by norm_num [f3]
@[simp] theorem f4_zero (D : ℝ) : f4 D 0 = 1 := by norm_num [f4]
@[simp] theorem f5_zero (D : ℝ) : f5 D 0 = 2 := by norm_num [f5]
@[simp] theorem f6_zero (D : ℝ) : f6 D 0 = 0 := by norm_num [f6]
@[simp] theorem f7_zero (D : ℝ) : f7 D 0 = 0 := by norm_num [f7]
@[simp] theorem f8_zero (D : ℝ) : f8 D 0 = 2 := by norm_num [f8]

/-- Exact cancellation of `(1 - r²)²` in `f₁`: `f₁(r) = (1 + 2 r²) / (1 + r²)²`. -/
theorem f1_eq_simplified {r : ℝ} (hr : r ^ 2 ≠ 1) :
    f1 r = (1 + 2 * r ^ 2) / (1 + r ^ 2) ^ 2 := by
  unfold f1
  have h1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr.symm
  have h2 : 1 + r ^ 2 ≠ 0 := by positivity
  have h3 : 1 - r ^ 4 ≠ 0 := by
    have hfac : 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  field_simp [h2, h3]
  ring

/-- Exact cancellation of `1 - r²` in `f₃`: `f₃(D, r) = 2 D r⁴ / ((1 - r²)(1 + r²)²)`. -/
theorem f3_eq_simplified (D : ℝ) {r : ℝ} (hr : r ^ 2 ≠ 1) :
    f3 D r = (2 * D * r ^ 4) / ((1 - r ^ 2) * (1 + r ^ 2) ^ 2) := by
  unfold f3
  have h1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr.symm
  have h2 : 1 + r ^ 2 ≠ 0 := by positivity
  have h3 : 1 - r ^ 4 ≠ 0 := by
    have hfac : 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  field_simp [h1, h2, h3]
  ring

/-- **Fundamental unification identity**: `f₁(r) + f₃(D, r) / D = 1 / (1 - r⁴)` identically
for all `D ≠ 0` and `r² ≠ 1`. This identity directly connects Eqs. (B7), (C5), (18), and
the corrected `P₃` term of Erratum `e001`. -/
theorem f1_add_f3_div_D {D r : ℝ} (hD : D ≠ 0) (hr : r ^ 2 ≠ 1) :
    f1 r + f3 D r / D = 1 / (1 - r ^ 4) := by
  rw [f1_eq_simplified hr, f3_eq_simplified D hr]
  have h1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr.symm
  have h2 : 1 + r ^ 2 ≠ 0 := by positivity
  have h3 : 1 - r ^ 4 ≠ 0 := by
    have hfac : 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  field_simp [hD, h1, h2, h3]
  ring

/-- Exact cancellation in `f₆`: `f₆(D, r) = r² / D` for all `D ≠ 0` and `r⁴ ≠ 1`. -/
theorem f6_eq_r_sq_div_D {D r : ℝ} (hD : D ≠ 0) (hr : r ^ 4 ≠ 1) :
    f6 D r = r ^ 2 / D := by
  unfold f6
  have h1 : 1 - r ^ 4 ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hD, h1]

/-- Global range bounds for `f₁` (Appendix B, Fig. 3 & Eq. (B11)): `3/4 < f₁(r) ≤ 1` for `|r| < 1`. -/
theorem f1_bounds {r : ℝ} (hr : |r| < 1) :
    3 / 4 < f1 r ∧ f1 r ≤ 1 := by
  have hsq : r ^ 2 < 1 := by
    have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
    simpa using h
  rw [f1_eq_simplified hsq.ne]
  have hden : (0 : ℝ) < (1 + r ^ 2) ^ 2 := by positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden]
    nlinarith [sq_nonneg r]
  · rw [div_le_one hden]
    nlinarith [sq_nonneg (r ^ 2)]

/-- Global range bounds for `f₂ = 2 f₁` (Appendix B, Eq. (B11)): `3/2 < f₂(r) ≤ 2` for `|r| < 1`. -/
theorem f2_bounds {r : ℝ} (hr : |r| < 1) :
    3 / 2 < f2 r ∧ f2 r ≤ 2 := by
  have ⟨hlo, hhi⟩ := f1_bounds hr
  unfold f2
  exact ⟨by linarith, by linarith⟩

theorem f3_nonneg {D r : ℝ} (hD : 0 ≤ D) (hr : |r| < 1) :
    0 ≤ f3 D r := by
  have hsq : r ^ 2 < 1 := by
    have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
    simpa using h
  rw [f3_eq_simplified D hsq.ne]
  have hnum : 0 ≤ 2 * D * r ^ 4 := by positivity
  have hden : 0 < (1 - r ^ 2) * (1 + r ^ 2) ^ 2 := mul_pos (by linarith) (by positivity)
  exact div_nonneg hnum hden.le

/-- Bounds and exact scrambling-beat characterization of `f₄(D, r) = 1 / (1 + D r⁴)`. -/
theorem f4_bounds {D : ℝ} (hD : 0 < D) (r : ℝ) :
    0 < f4 D r ∧ f4 D r ≤ 1 := by
  unfold f4
  have hden : 1 ≤ 1 + D * r ^ 4 := by
    have : 0 ≤ D * r ^ 4 := by positivity
    linarith
  exact ⟨div_pos one_pos (by linarith), div_le_one_of_le₀ hden (by linarith)⟩

theorem f4_eq_one_iff {D : ℝ} (hD : 0 < D) (r : ℝ) :
    f4 D r = 1 ↔ r = 0 := by
  unfold f4
  have hden : 0 < 1 + D * r ^ 4 := by
    have : 0 ≤ D * r ^ 4 := by positivity
    linarith
  constructor
  · intro h
    rw [div_eq_one_iff_eq hden.ne'] at h
    have hr4 : r ^ 4 = 0 := by nlinarith
    exact (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp hr4
  · rintro rfl; norm_num

theorem f4_zero_time (D : ℝ) : f4 D 1 = 1 / (1 + D) := by
  simp [f4]

theorem f4_le_inv_D_r4 {D r : ℝ} (hD : 0 < D) (hr : r ≠ 0) :
    f4 D r ≤ 1 / (D * r ^ 4) := by
  unfold f4
  have hpos : 0 < D * r ^ 4 := by positivity
  exact one_div_le_one_div_of_le hpos (by linarith)

theorem f5_pos {D : ℝ} (hD : 0 < D) (r : ℝ) :
    0 < f5 D r := by
  unfold f5
  have hnum : 0 < 2 + D ^ 2 * r ^ 6 + 6 * D * r ^ 4 := by
    have h1 : 0 ≤ D ^ 2 * r ^ 6 := by positivity
    have h2 : 0 ≤ 6 * D * r ^ 4 := by positivity
    linarith
  have hden : 0 < (1 + D * r ^ 4) ^ 2 := by positivity
  exact div_pos hnum hden

/-- Purely algebraic sum-of-squares upper bound on `f₅(D, r)` (Appendix B, Eq. (B16) & Eq. (C7)):
for ALL `D > 0` and ALL `r : ℝ`,
`f₅(D, r) ≤ 9 / 4 + (3 √3 / 16) √D`, proving `max_r f₅(D, r) = O(√D)`. -/
theorem f5_le_global {D : ℝ} (hD : 0 < D) (r : ℝ) :
    f5 D r ≤ 9 / 4 + (3 * Real.sqrt 3 / 16) * Real.sqrt D := by
  unfold f5
  set y : ℝ := D * r ^ 4 with hy_def
  set x : ℝ := Real.sqrt D * r ^ 2 with hx_def
  have hx_sq : x ^ 2 = y := by
    rw [hx_def, mul_pow, Real.sq_sqrt hD.le, hy_def]; ring
  have hD2r6 : D ^ 2 * r ^ 6 = Real.sqrt D * x ^ 3 := by
    rw [hx_def]
    have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
    calc
      D ^ 2 * r ^ 6 = (Real.sqrt D * Real.sqrt D) * (Real.sqrt D * Real.sqrt D) * r ^ 6 := by
        rw [hsq]; ring
      _ = Real.sqrt D * (Real.sqrt D * r ^ 2) ^ 3 := by ring
  have hden_pos : 0 < (1 + y) ^ 2 := by
    have hy0 : 0 ≤ y := by positivity
    positivity
  have hsplit : (2 + D ^ 2 * r ^ 6 + 6 * D * r ^ 4) / (1 + D * r ^ 4) ^ 2 =
      (2 + 6 * y) / (1 + y) ^ 2 + Real.sqrt D * (x ^ 3 / (1 + x ^ 2) ^ 2) := by
    rw [hx_sq, hD2r6, ← hy_def]
    ring
  have h1 : (2 + 6 * y) / (1 + y) ^ 2 ≤ 9 / 4 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (3 * y - 1)]
  have h2 : x ^ 3 / (1 + x ^ 2) ^ 2 ≤ 3 * Real.sqrt 3 / 16 := by
    have hdenx : 0 < (1 + x ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hdenx (by norm_num : (0 : ℝ) < 16)]
    set s : ℝ := x / Real.sqrt 3 with hs_def
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hx_eq : x = Real.sqrt 3 * s := by
      rw [hs_def]; field_simp [hsqrt3_pos.ne']
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hfactor :
        3 * Real.sqrt 3 * (1 + x ^ 2) ^ 2 - 16 * x ^ 3 =
          3 * Real.sqrt 3 * (s - 1) ^ 2 * (9 * s ^ 2 + 2 * s + 1) := by
      rw [hx_eq]
      have hcube : (Real.sqrt 3 * s) ^ 3 = 3 * Real.sqrt 3 * s ^ 3 := by
        calc
          (Real.sqrt 3 * s) ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 * s ^ 3 := by ring
          _ = 3 * Real.sqrt 3 * s ^ 3 := by rw [hsq3]
      have hsqx : (Real.sqrt 3 * s) ^ 2 = 3 * s ^ 2 := by
        rw [mul_pow, hsq3]
      rw [hcube, hsqx]
      ring
    have hquad : 0 ≤ 9 * s ^ 2 + 2 * s + 1 := by
      nlinarith [sq_nonneg (3 * s + 1 / 3)]
    have hnonneg : 0 ≤ 3 * Real.sqrt 3 * (1 + x ^ 2) ^ 2 - 16 * x ^ 3 := by
      rw [hfactor]
      exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hquad
    linarith
  have h2_mul : Real.sqrt D * (x ^ 3 / (1 + x ^ 2) ^ 2) ≤
      (3 * Real.sqrt 3 / 16) * Real.sqrt D := by
    have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg D)
    linarith
  rw [hsplit]
  linarith

/-- Exact Appendix B Eq. (B16) peak value of `f₅`: whenever `D r⁴ = 3` (matching
`δt = ± 3^{1/4} / (a_k D^{1/4})` around a Bessel zero `t_k`),
`f₅(D, r) = 5 / 4 + (3 √3 / 16) √D`. -/
theorem f5_at_peak_eq {D : ℝ} (hD : 0 < D) {r : ℝ} (hr : D * r ^ 4 = 3) :
    f5 D r = 5 / 4 + (3 * Real.sqrt 3 / 16) * Real.sqrt D := by
  unfold f5
  have hr2_sq : (r ^ 2) ^ 2 = 3 / D := by
    have hD0 : D ≠ 0 := hD.ne'
    field_simp [hD0]
    linarith
  have hr2_eq : r ^ 2 = Real.sqrt 3 / Real.sqrt D := by
    have h1 : r ^ 2 = Real.sqrt (3 / D) := by
      rw [← hr2_sq, Real.sqrt_sq (sq_nonneg r)]
    rw [h1, Real.sqrt_div (by norm_num)]
  have hD2r6 : D ^ 2 * r ^ 6 = 3 * Real.sqrt 3 * Real.sqrt D := by
    have hsqrtD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      D ^ 2 * r ^ 6 = D ^ 2 * (r ^ 2) ^ 3 := by ring
      _ = (Real.sqrt D ^ 2) ^ 2 * (Real.sqrt 3 / Real.sqrt D) ^ 3 := by rw [hr2_eq, hsqD]
      _ = Real.sqrt D ^ 4 * (Real.sqrt 3 ^ 2 * Real.sqrt 3 / Real.sqrt D ^ 3) := by ring
      _ = 3 * Real.sqrt 3 * Real.sqrt D := by
            rw [hsq3]
            field_simp [hsqrtD_ne]
  have h6 : 6 * D * r ^ 4 = 18 := by linarith
  rw [hr, hD2r6, h6]
  ring

/-- Uniform-in-`r` vanishing of `f₅(D, r) / D` (Eq. (C7)):
`f₅(D, r) / D ≤ 9 / (4 D) + (3 √3 / 16) / √D = O(D^{-1/2})`. -/
theorem f5_div_D_le {D : ℝ} (hD : 0 < D) (r : ℝ) :
    f5 D r / D ≤ 9 / (4 * D) + (3 * Real.sqrt 3 / 16) / Real.sqrt D := by
  have h1 := div_le_div_of_nonneg_right (f5_le_global hD r) hD.le
  have hsqrtD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
  have hratio : Real.sqrt D / D = 1 / Real.sqrt D := by
    rw [div_eq_div_iff hD.ne' hsqrtD_ne, one_mul, hsqD]
  have hrew : (9 / 4 + 3 * Real.sqrt 3 / 16 * Real.sqrt D) / D =
      9 / (4 * D) + (3 * Real.sqrt 3 / 16) / Real.sqrt D := by
    calc
      (9 / 4 + 3 * Real.sqrt 3 / 16 * Real.sqrt D) / D
          = 9 / (4 * D) + (3 * Real.sqrt 3 / 16) * (Real.sqrt D / D) := by ring
      _ = 9 / (4 * D) + (3 * Real.sqrt 3 / 16) * (1 / Real.sqrt D) := by rw [hratio]
      _ = 9 / (4 * D) + (3 * Real.sqrt 3 / 16) / Real.sqrt D := by ring
  rwa [hrew] at h1

/-- Stronger `O(1/D)` bound on `f₅(D, r) / D` whenever `|r| ≥ c > 0` (between scrambling beats
in the intermediate time window). -/
theorem f5_div_D_le_inv_D_of_lower {D c r : ℝ} (hD : 0 < D) (hc : 0 < c) (hr : c ≤ |r|) :
    f5 D r / D ≤ (2 / (D ^ 2 * c ^ 8) + 6 / (D * c ^ 4) + 1 / c ^ 2) / D := by
  refine div_le_div_of_nonneg_right ?_ hD.le
  have hc2 : c ^ 2 ≤ r ^ 2 := by
    have h := sq_le_sq.mpr (by simpa [abs_of_pos hc] using hr : |c| ≤ |r|)
    exact h
  have hc4 : c ^ 4 ≤ r ^ 4 := by
    have h : (c ^ 2) ^ 2 ≤ (r ^ 2) ^ 2 := sq_le_sq' (by nlinarith) hc2
    linarith
  have hr2_pos : 0 < r ^ 2 := by nlinarith [sq_pos_of_pos hc]
  have hr4_pos : 0 < r ^ 4 := by
    have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [h4]
    exact sq_pos_of_pos hr2_pos
  have hDr4_pos : 0 < D * r ^ 4 := mul_pos hD hr4_pos
  have hden_ge : (D * r ^ 4) ^ 2 ≤ (1 + D * r ^ 4) ^ 2 := by nlinarith
  unfold f5
  have hnum_nonneg : 0 ≤ 2 + D ^ 2 * r ^ 6 + 6 * D * r ^ 4 := by positivity
  have hstep1 : (2 + D ^ 2 * r ^ 6 + 6 * D * r ^ 4) / (1 + D * r ^ 4) ^ 2 ≤
      (2 + D ^ 2 * r ^ 6 + 6 * D * r ^ 4) / (D * r ^ 4) ^ 2 :=
    div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hDr4_pos) hden_ge
  have hsplit : (2 + D ^ 2 * r ^ 6 + 6 * D * r ^ 4) / (D * r ^ 4) ^ 2 =
      2 / (D ^ 2 * r ^ 8) + 6 / (D * r ^ 4) + 1 / r ^ 2 := by
    field_simp [hD.ne', hr2_pos.ne']
    ring
  have hb1 : 2 / (D ^ 2 * r ^ 8) ≤ 2 / (D ^ 2 * c ^ 8) := by
    have hc8 : c ^ 8 ≤ r ^ 8 := by
      have h : (c ^ 4) ^ 2 ≤ (r ^ 4) ^ 2 := sq_le_sq' (by nlinarith [pow_pos hc 4]) hc4
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos hD) (pow_pos hc 8))
      (mul_le_mul_of_nonneg_left hc8 (sq_nonneg D))
  have hb2 : 6 / (D * r ^ 4) ≤ 6 / (D * c ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hD (pow_pos hc 4))
      (mul_le_mul_of_nonneg_left hc4 hD.le)
  have hb3 : 1 / r ^ 2 ≤ 1 / c ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc) hc2
  linarith

theorem f7_bounds {D r : ℝ} (hD : 0 ≤ D) (hr : |r| ≤ 1) :
    0 ≤ f7 D r ∧ f7 D r ≤ 1 / (1 + D) := by
  have hr2 : r ^ 2 ≤ 1 := by
    have h := sq_le_sq.mpr (by simpa using hr : |r| ≤ |(1 : ℝ)|)
    simpa using h
  unfold f7
  have hden : 0 < 1 + D * r ^ 4 := by
    have : 0 ≤ D * r ^ 4 := by positivity
    linarith
  constructor
  · exact div_nonneg (by positivity) hden.le
  · rw [div_le_div_iff₀ hden (by linarith : (0 : ℝ) < 1 + D)]
    have hfac : 1 + D * r ^ 4 - (1 + D) * r ^ 6 =
        (1 - r ^ 2) * (1 + r ^ 2 + r ^ 4 + D * r ^ 4) := by ring
    have hpos : 0 ≤ (1 - r ^ 2) * (1 + r ^ 2 + r ^ 4 + D * r ^ 4) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

theorem f8_pos {D r : ℝ} (hD : 0 < D) (hr : |r| < 1) :
    0 < f8 D r := by
  have hr2 : r ^ 2 < 1 := by
    have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
    simpa using h
  have hr4 : r ^ 4 < 1 := by nlinarith [sq_nonneg r]
  unfold f8
  have hnum : 0 < 2 * D * (r ^ 4 - r ^ 6) + 2 := by
    have h1 : 0 ≤ 2 * D * (r ^ 4 * (1 - r ^ 2)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    linarith
  have hden1 : 0 < 1 + D * r ^ 4 := by
    have h0 : 0 ≤ D * r ^ 4 := by positivity
    linarith
  have hden : 0 < (1 + D * r ^ 4) * (1 - r ^ 4) := mul_pos hden1 (by linarith)
  exact div_pos hnum hden

/-- Exact decomposition of `f₅(D, r) - 2` matching Eq. (B15):
`f₅(D, r) = 2 + (2 D r⁴ + D² r⁶ - 2 D² r⁸) / (1 + D r⁴)²`. -/
theorem f5_sub_two_exact {D : ℝ} (hD : 0 ≤ D) (r : ℝ) :
    f5 D r - 2 = (2 * D * r ^ 4 + D ^ 2 * r ^ 6 - 2 * D ^ 2 * r ^ 8) / (1 + D * r ^ 4) ^ 2 := by
  unfold f5
  have hden : 1 + D * r ^ 4 ≠ 0 := by
    have h0 : 0 ≤ D * r ^ 4 := by positivity
    linarith
  field_simp [hden]
  ring

/-! ### Rigorous `Filter.Tendsto` Early-Time & Long-Time Asymptotics (Eqs. (B11)–(B15), (D2)) -/

/-- Appendix B Eq. (B11) early-time limits: as `r(t) → 1` with `|r(t)| < 1`,
`f₁(r(t)) → 3/4` and `f₂(r(t)) → 3/2`. -/
theorem tendsto_f1_f2_early_time {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Filter.Tendsto r l (nhds 1))
    (hlt : ∀ᶠ t in l, r t ^ 2 ≠ 1) :
    Filter.Tendsto (fun t => f1 (r t)) l (nhds (3 / 4)) ∧
    Filter.Tendsto (fun t => f2 (r t)) l (nhds (3 / 2)) := by
  have hf1 : Filter.Tendsto (fun t => f1 (r t)) l (nhds (3 / 4)) := by
    have hev : (fun t => f1 (r t)) =ᶠ[l] (fun t => (1 + 2 * r t ^ 2) / (1 + r t ^ 2) ^ 2) := by
      filter_upwards [hlt] with t ht
      exact f1_eq_simplified ht
    refine Filter.Tendsto.congr' hev.symm ?_
    have hr2 : Filter.Tendsto (fun t => r t ^ 2) l (nhds 1) := by simpa using hr.pow 2
    have hnum : Filter.Tendsto (fun t => 1 + 2 * r t ^ 2) l (nhds 3) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hr2.const_mul 2)
      norm_num at h
      exact h
    have hden : Filter.Tendsto (fun t => (1 + r t ^ 2) ^ 2) l (nhds 4) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hr2).pow 2
      norm_num at h
      exact h
    exact hnum.div hden (by norm_num)
  refine ⟨hf1, ?_⟩
  unfold f2
  have h := hf1.const_mul 2
  norm_num at h
  exact h

/-- Appendix B Eq. (B11), (B14)–(B15) long-time limits: as `r(t) → 0`,
`f₁ → 1`, `f₂ → 2`, `f₃ → 0`, `f₄ → 1`, `f₅ → 2`, `f₇ → 0`, `f₈ → 2`. -/
theorem tendsto_formFactors_long_time {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Filter.Tendsto r l (nhds 0)) (D : ℝ) :
    Filter.Tendsto (fun t => f1 (r t)) l (nhds 1) ∧
    Filter.Tendsto (fun t => f2 (r t)) l (nhds 2) ∧
    Filter.Tendsto (fun t => f3 D (r t)) l (nhds 0) ∧
    Filter.Tendsto (fun t => f4 D (r t)) l (nhds 1) ∧
    Filter.Tendsto (fun t => f5 D (r t)) l (nhds 2) ∧
    Filter.Tendsto (fun t => f7 D (r t)) l (nhds 0) ∧
    Filter.Tendsto (fun t => f8 D (r t)) l (nhds 2) := by
  have hr4 : Filter.Tendsto (fun t => r t ^ 4) l (nhds 0) := by simpa using hr.pow 4
  have hr6 : Filter.Tendsto (fun t => r t ^ 6) l (nhds 0) := by simpa using hr.pow 6
  have h1mr4 : Filter.Tendsto (fun t => 1 - r t ^ 4) l (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr4
  have h1pDr4 : Filter.Tendsto (fun t => 1 + D * r t ^ 4) l (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hr4.const_mul D)
  have hf1 : Filter.Tendsto (fun t => f1 (r t)) l (nhds 1) := by
    unfold f1
    have hnum : Filter.Tendsto (fun t => 1 - 3 * r t ^ 4 + 2 * r t ^ 6) l (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr4.const_mul 3)).add (hr6.const_mul 2)
    simpa [Pi.div_def] using hnum.div (h1mr4.pow 2) (by norm_num)
  have hf2 : Filter.Tendsto (fun t => f2 (r t)) l (nhds 2) := by
    unfold f2; simpa using hf1.const_mul 2
  have hf3 : Filter.Tendsto (fun t => f3 D (r t)) l (nhds 0) := by
    unfold f3
    have hnum : Filter.Tendsto (fun t => 2 * D * (r t ^ 4 - r t ^ 6)) l (nhds 0) := by
      simpa using (hr4.sub hr6).const_mul (2 * D)
    simpa [Pi.div_def] using hnum.div (h1mr4.pow 2) (by norm_num)
  have hf4 : Filter.Tendsto (fun t => f4 D (r t)) l (nhds 1) := by
    unfold f4
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div h1pDr4 (by norm_num)
  have hf5 : Filter.Tendsto (fun t => f5 D (r t)) l (nhds 2) := by
    unfold f5
    have hnum : Filter.Tendsto (fun t => 2 + D ^ 2 * r t ^ 6 + 6 * D * r t ^ 4) l (nhds 2) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add (hr6.const_mul (D ^ 2))).add
        (hr4.const_mul (6 * D))
    simpa [Pi.div_def] using hnum.div (h1pDr4.pow 2) (by norm_num)
  have hf7 : Filter.Tendsto (fun t => f7 D (r t)) l (nhds 0) := by
    unfold f7
    simpa [Pi.div_def] using hr6.div h1pDr4 (by norm_num)
  have hf8 : Filter.Tendsto (fun t => f8 D (r t)) l (nhds 2) := by
    unfold f8
    have hnum : Filter.Tendsto (fun t => 2 * D * (r t ^ 4 - r t ^ 6) + 2) l (nhds 2) := by
      simpa using ((hr4.sub hr6).const_mul (2 * D)).add (tendsto_const_nhds (x := (2 : ℝ)))
    have hden : Filter.Tendsto (fun t => (1 + D * r t ^ 4) * (1 - r t ^ 4)) l (nhds 1) := by
      simpa using h1pDr4.mul h1mr4
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  exact ⟨hf1, hf2, hf3, hf4, hf5, hf7, hf8⟩

/-- Appendix B Eq. (B12) & Appendix D Eq. (D2) exact early-time divergence:
whenever `r(t)` satisfies the Eq. (B10) small-`t` expansion `(1 - r(t)) / t² → 1/2` as `t → 0`
(as holds for `r(t) = J₁(2t)/t = 1 - t²/2 + O(t⁴)`),
`t² f₃(D, r(t)) → D / 2`, i.e., `f₃(D, t) ~ (1/2) D t⁻²`. -/
theorem tendsto_f3_early_time_asymptotic {r : ℝ → ℝ} (D : ℝ)
    (hquad : Filter.Tendsto (fun t : ℝ => (1 - r t) / t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2))) :
    Filter.Tendsto (fun t : ℝ => t ^ 2 * f3 D (r t)) (nhdsWithin 0 {0}ᶜ) (nhds (D / 2)) := by
  have ht2_zero : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhds (0 : ℝ)) (nhds ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have h1mr_zero : Filter.Tendsto (fun t : ℝ => 1 - r t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hev : (fun t : ℝ => 1 - r t) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t : ℝ => ((1 - r t) / t ^ 2) * t ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      exact (div_mul_cancel₀ (1 - r t) ht2).symm
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using hquad.mul ht2_zero
  have hr_one : Filter.Tendsto r (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h : Filter.Tendsto (fun t : ℝ => 1 - (1 - r t)) (nhdsWithin 0 {0}ᶜ) (nhds (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub h1mr_zero
    simpa using h
  have h1mr2_div : Filter.Tendsto (fun t : ℝ => (1 - r t ^ 2) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have heq : (fun t : ℝ => (1 - r t ^ 2) / t ^ 2) =
        (fun t : ℝ => ((1 - r t) / t ^ 2) * (1 + r t)) := by
      funext t; ring
    rw [heq]
    have h := hquad.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hr_one)
    norm_num at h
    exact h
  have hne1 : ∀ᶠ t in nhdsWithin 0 ({0}ᶜ : Set ℝ), r t ^ 2 ≠ 1 := by
    have hpos : ∀ᶠ t in nhdsWithin 0 ({0}ᶜ : Set ℝ), (0 : ℝ) < (1 - r t ^ 2) / t ^ 2 :=
      h1mr2_div.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht hne0
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero hne0
    have h1 : 0 < 1 - r t ^ 2 := (div_pos_iff_of_pos_right ht2).mp ht
    linarith
  have hev : (fun t : ℝ => t ^ 2 * f3 D (r t)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun t : ℝ => (2 * D * r t ^ 4) / (((1 - r t ^ 2) / t ^ 2) * (1 + r t ^ 2) ^ 2)) := by
    filter_upwards [hne1, self_mem_nhdsWithin] with t ht hne0
    rw [f3_eq_simplified D ht]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 hne0
    have h1mr2 : 1 - r t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
    have h1pr2 : 1 + r t ^ 2 ≠ 0 := by positivity
    field_simp [ht2, h1mr2, h1pr2]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hr4 : Filter.Tendsto (fun t : ℝ => r t ^ 4) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa using hr_one.pow 4
  have hr2 : Filter.Tendsto (fun t : ℝ => r t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa using hr_one.pow 2
  have hnum : Filter.Tendsto (fun t : ℝ => 2 * D * r t ^ 4) (nhdsWithin 0 {0}ᶜ) (nhds (2 * D)) := by
    simpa using hr4.const_mul (2 * D)
  have hden : Filter.Tendsto (fun t : ℝ => ((1 - r t ^ 2) / t ^ 2) * (1 + r t ^ 2) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 4) := by
    have h := h1mr2_div.mul (((tendsto_const_nhds (x := (1 : ℝ))).add hr2).pow 2)
    norm_num at h
    exact h
  have hdiv := hnum.div hden (by norm_num)
  have heq_lim : 2 * D / 4 = D / 2 := by ring
  rwa [heq_lim] at hdiv

/-- Appendix B Eq. (B13) & Eq. (B14) leading long-time ratios: as `r(t) → 0` (`r(t) ≠ 0`),
`f₃(D, r(t)) / (2 D r(t)⁴) → 1` and `(1 - f₄(D, r(t))) / (D r(t)⁴) → 1`. -/
theorem tendsto_f3_f4_long_time_ratios {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Filter.Tendsto r l (nhds 0))
    (hne : ∀ᶠ t in l, r t ≠ 0) {D : ℝ} (hD : D ≠ 0) :
    Filter.Tendsto (fun t => f3 D (r t) / (2 * D * r t ^ 4)) l (nhds 1) ∧
    Filter.Tendsto (fun t => (1 - f4 D (r t)) / (D * r t ^ 4)) l (nhds 1) := by
  have hr2 : Filter.Tendsto (fun t => r t ^ 2) l (nhds 0) := by simpa using hr.pow 2
  have hr4 : Filter.Tendsto (fun t => r t ^ 4) l (nhds 0) := by simpa using hr.pow 4
  have h1mr2 : Filter.Tendsto (fun t => 1 - r t ^ 2) l (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr2
  have h1mr4 : Filter.Tendsto (fun t => 1 - r t ^ 4) l (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr4
  have h1pDr4 : Filter.Tendsto (fun t => 1 + D * r t ^ 4) l (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hr4.const_mul D)
  constructor
  · have hev : (fun t => f3 D (r t) / (2 * D * r t ^ 4)) =ᶠ[l]
        (fun t => (1 - r t ^ 2) / (1 - r t ^ 4) ^ 2) := by
      filter_upwards [hne] with t ht
      unfold f3
      have hr4_ne : r t ^ 4 ≠ 0 := pow_ne_zero 4 ht
      field_simp [hD, hr4_ne]
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa [Pi.div_def] using h1mr2.div (h1mr4.pow 2) (by norm_num)
  · have hev : (fun t => (1 - f4 D (r t)) / (D * r t ^ 4)) =ᶠ[l]
        (fun t => 1 / (1 + D * r t ^ 4)) := by
      have hpos : ∀ᶠ t in l, 1 + D * r t ^ 4 ≠ 0 :=
        h1pDr4.eventually (isOpen_ne.mem_nhds one_ne_zero)
      filter_upwards [hne, hpos] with t ht hden
      unfold f4
      have hr4_ne : r t ^ 4 ≠ 0 := pow_ne_zero 4 ht
      field_simp [hD, hr4_ne, hden]
      ring
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div h1pDr4 (by norm_num)

/-- Uniform vanishing of the `f₅ / D` bound as `D → ∞` (Eq. (C7)). -/
theorem tendsto_f5_div_D_bound_zero :
    Filter.Tendsto
      (fun D : ℕ => 9 / (4 * (D : ℝ)) + (3 * Real.sqrt 3 / 16) / Real.sqrt (D : ℝ))
      Filter.atTop (nhds 0) := by
  have hD_top : Filter.Tendsto (fun D : ℕ => (D : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun D : ℕ => 9 / (4 * (D : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (9 : ℝ))).div_atTop
      (hD_top.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hsqrt_top : Filter.Tendsto (fun D : ℕ => Real.sqrt (D : ℝ)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨max 0 (b ^ 2), fun x hx => by
        have hxb : b ^ 2 ≤ x := le_trans (le_max_right _ _) hx
        by_cases hb : b ≤ 0
        · exact le_trans hb (Real.sqrt_nonneg x)
        · push Not at hb
          rw [← Real.sqrt_sq hb.le]
          exact Real.sqrt_le_sqrt hxb⟩).comp hD_top
  have h2 : Filter.Tendsto (fun D : ℕ => (3 * Real.sqrt 3 / 16) / Real.sqrt (D : ℝ))
      Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (3 * Real.sqrt 3 / 16 : ℝ))).div_atTop hsqrt_top
  simpa using h1.add h2

/-! ## Section 3: Variance Kernel `V[O⊗²]`, Dynamic Form Factors `F_o, F_d`, and Erratum `e001` -/

/-- Printed literal Eq. (16)/(B9)/(D1) off-diagonal variance term with traceless `ρ_d = P_d(ρ)`:
`f₁ Tr(O_o²) + f₂ Tr(O_o² ρ) + f₃ Tr(O_o² ρ_d)`. -/
def literalOffDiagVar (D : ℕ) (r : ℝ) (O ρ : Operator D) : ℝ :=
  let Oo := offDiagPart O
  let ρd := tracelessDiagPart ρ
  f1 r * (Oo * Oo).trace.re + f2 r * (Oo * Oo * ρ).trace.re + f3 (D : ℝ) r * (Oo * Oo * ρd).trace.re

/-- Corrected off-diagonal variance term (replacing traceless `ρ_d` by full computational
diagonal `diag(ρ) = (1/D) I + ρ_d`), simultaneously reconciling Eqs. (16), (18), (B9), (C5),
and the exact `ρ = I/D` second moment:
`f₁ Tr(O_o²) + f₂ Tr(O_o² ρ) + f₃ Tr(O_o² diag(ρ))`. -/
def correctedOffDiagVar (D : ℕ) (r : ℝ) (O ρ : Operator D) : ℝ :=
  let Oo := offDiagPart O
  f1 r * (Oo * Oo).trace.re + f2 r * (Oo * Oo * ρ).trace.re +
    f3 (D : ℝ) r * (Oo * Oo * diagPart ρ).trace.re

/-- Appendix B Eq. (B9) traceless-diagonal variance term `V[O_d⊗²] = f₄ Tr(O_d²) + f₅ Tr(O_d² ρ)`. -/
def diagVar (D : ℕ) (r : ℝ) (O ρ : Operator D) : ℝ :=
  let Od := tracelessDiagPart O
  f4 (D : ℝ) r * (Od * Od).trace.re + f5 (D : ℝ) r * (Od * Od * ρ).trace.re

/-- Appendix B Eq. (B9) scalar-off-diagonal cross term `V[1 ⊗ O_o] = f₆ Tr(O_o ρ) Tr(O)`. -/
def scalarOffCrossVar (D : ℕ) (r : ℝ) (O ρ : Operator D) : ℝ :=
  f6 (D : ℝ) r * (offDiagPart O * ρ).trace.re * O.trace.re

/-- Appendix B Eq. (B9) scalar-diagonal cross term `V[1 ⊗ O_d] = f₇ Tr(O_d ρ) Tr(O)`. -/
def scalarDiagCrossVar (D : ℕ) (r : ℝ) (O ρ : Operator D) : ℝ :=
  f7 (D : ℝ) r * (tracelessDiagPart O * ρ).trace.re * O.trace.re

/-- Appendix B Eq. (B9) off-diagonal/diagonal cross term
`V[O_o ⊗ O_d] = f₈ (Tr(O_d O_o ρ) + Tr(O_o O_d ρ))`. -/
def offDiagCrossVar (D : ℕ) (r : ℝ) (O ρ : Operator D) : ℝ :=
  let Oo := offDiagPart O
  let Od := tracelessDiagPart O
  f8 (D : ℝ) r * ((Od * Oo * ρ).trace.re + (Oo * Od * ρ).trace.re)

/-- Full five-part variance kernel `V[O⊗²]` (Eq. (B8)–(B9), using the corrected `P₃` term). -/
def varianceKernel (D : ℕ) (r : ℝ) (O ρ : Operator D) : ℝ :=
  correctedOffDiagVar D r O ρ + diagVar D r O ρ + offDiagCrossVar D r O ρ +
    2 * scalarOffCrossVar D r O ρ + 2 * scalarDiagCrossVar D r O ρ

/-- Eq. (15) & Eq. (C3): For any traceless observable `Tr(O) = 0`, the scalar cross terms vanish
and `V[O⊗²] = V[O_o⊗²] + V[O_d⊗²] + V[O_o ⊗ O_d]`. -/
theorem varianceKernel_traceless {D : ℕ} (r : ℝ) {O : Operator D} (hOtr : O.trace = 0)
    (ρ : Operator D) :
    varianceKernel D r O ρ =
      correctedOffDiagVar D r O ρ + diagVar D r O ρ + offDiagCrossVar D r O ρ := by
  simp [varianceKernel, scalarOffCrossVar, scalarDiagCrossVar, hOtr]

/-- Printed literal off-diagonal dynamic form factor `F_o^{lit}(t)` from Eq. (16)/(B9)/(D1). -/
def literalFo (D : ℕ) (r : ℝ) (Oo ρ : Operator D) : ℝ :=
  f1 r + f2 r * ((Oo * Oo * ρ).trace.re / (Oo * Oo).trace.re) +
    f3 (D : ℝ) r * ((Oo * Oo * tracelessDiagPart ρ).trace.re / (Oo * Oo).trace.re)

/-- Corrected off-diagonal dynamic form factor `F_o(t) = V[O_o⊗²] / Tr(O_o²)` (Eqs. (16), (C4), (C5)). -/
def Fo (D : ℕ) (r : ℝ) (Oo ρ : Operator D) : ℝ :=
  f1 r + f2 r * ((Oo * Oo * ρ).trace.re / (Oo * Oo).trace.re) +
    f3 (D : ℝ) r * ((Oo * Oo * diagPart ρ).trace.re / (Oo * Oo).trace.re)

/-- Diagonal dynamic form factor `F_d(t) = V[O_d⊗²] / Tr(O_d²)` (Eqs. (16), (C6), (C7)). -/
def Fd (D : ℕ) (r : ℝ) (Od ρ : Operator D) : ℝ :=
  f4 (D : ℝ) r + f5 (D : ℝ) r * ((Od * Od * ρ).trace.re / (Od * Od).trace.re)

/-- Exact difference between the corrected and printed Eq. (16) off-diagonal form factors:
`F_o - F_o^{lit} = (f₃(D, r) / D) · Tr(ρ)`. -/
theorem Fo_sub_literalFo {D : ℕ} (hD : 0 < D) (r : ℝ) {Oo ρ : Operator D}
    (hTr : (Oo * Oo).trace.re ≠ 0) (hρ : ρ.trace = 1) :
    Fo D r Oo ρ - literalFo D r Oo ρ = f3 (D : ℝ) r / (D : ℝ) := by
  have hdecomp : diagPart ρ - tracelessDiagPart ρ = ((1 : ℂ) / (D : ℂ)) • (1 : Operator D) := by
    simp [tracelessDiagPart, scalarPart, hρ]
  have htr_diff : (Oo * Oo * diagPart ρ).trace.re - (Oo * Oo * tracelessDiagPart ρ).trace.re =
      (1 / (D : ℝ)) * (Oo * Oo).trace.re := by
    have h1 : (Oo * Oo * diagPart ρ - Oo * Oo * tracelessDiagPart ρ).trace =
        ((1 : ℂ) / (D : ℂ)) * (Oo * Oo).trace := by
      rw [← Matrix.mul_sub, hdecomp, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hre := congrArg Complex.re h1
    rw [Matrix.trace_sub, Complex.sub_re] at hre
    have hdiv : ((1 : ℂ) / (D : ℂ)) = ((1 / (D : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  unfold Fo literalFo
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  calc
    (f1 r + f2 r * ((Oo * Oo * ρ).trace.re / (Oo * Oo).trace.re) +
          f3 (D : ℝ) r * ((Oo * Oo * diagPart ρ).trace.re / (Oo * Oo).trace.re)) -
        (f1 r + f2 r * ((Oo * Oo * ρ).trace.re / (Oo * Oo).trace.re) +
          f3 (D : ℝ) r * ((Oo * Oo * tracelessDiagPart ρ).trace.re / (Oo * Oo).trace.re))
        = f3 (D : ℝ) r * (((Oo * Oo * diagPart ρ).trace.re -
            (Oo * Oo * tracelessDiagPart ρ).trace.re) / (Oo * Oo).trace.re) := by ring
    _ = f3 (D : ℝ) r * ((1 / (D : ℝ)) * (Oo * Oo).trace.re / (Oo * Oo).trace.re) := by rw [htr_diff]
    _ = f3 (D : ℝ) r / (D : ℝ) := by field_simp [hD0, hTr]

theorem correctedOffDiagVar_eq_mul_Fo {D : ℕ} (r : ℝ) {O ρ : Operator D}
    (hOo : offDiagPart O = O) (hTr : (O * O).trace.re ≠ 0) :
    correctedOffDiagVar D r O ρ = (O * O).trace.re * Fo D r O ρ := by
  unfold correctedOffDiagVar Fo
  simp only [hOo]
  field_simp [hTr]

theorem diagVar_eq_mul_Fd {D : ℕ} (r : ℝ) {O ρ : Operator D}
    (hOd : tracelessDiagPart O = O) (hTr : (O * O).trace.re ≠ 0) :
    diagVar D r O ρ = (O * O).trace.re * Fd D r O ρ := by
  unfold diagVar Fd
  simp only [hOd]
  field_simp [hTr]

/-- **Erratum `e001` (Pauli contradiction theorem)**:
For EVERY dimension `2 ≤ D`, EVERY density state `ρ`, EVERY off-diagonal Pauli / involutive
observable `O_o` (`O_o² = I`), and EVERY `|r| < 1`:
1. The printed Eq. (16)/(B9)/(D1) factor `Tr(O_o² ρ_d) = Tr(ρ_d) = 0` vanishes identically,
   forcing `F_o^{lit}(t) = f₁(r) + f₂(r) / D ≤ 1 + 2 / D` (bounded as `|r| → 1`, converging to
   `3/4 + 3/(2D)` instead of diverging as `t⁻²`!);
2. Replacing traceless `ρ_d` by `diag(ρ)` gives `F_o(t) = 1 / (1 - r⁴) + f₂(r) / D`, recovering
   Eq. (C5) and Eq. (18) (`F_o(t) = 1/(1 - r⁴) + O(1/D)`) with the exact `t⁻²` divergence;
3. For every `r ≠ 0` (`|r| < 1`), `F_o^{lit}(t) < F_o(t)` strictly, with gap `f₃(D, r) / D`. -/
theorem erratum_e001_pauli_contradiction {D : ℕ} (hD : 2 ≤ D) {Oo ρ : Operator D}
    (hsq : Oo * Oo = 1) (hρ : IsDensityOperator ρ) {r : ℝ} (hr : |r| < 1) :
    (Oo * Oo * tracelessDiagPart ρ).trace = 0 ∧
    literalFo D r Oo ρ = f1 r + f2 r / (D : ℝ) ∧
    literalFo D r Oo ρ ≤ 1 + 2 / (D : ℝ) ∧
    Fo D r Oo ρ = 1 / (1 - r ^ 4) + f2 r / (D : ℝ) ∧
    (r ≠ 0 → literalFo D r Oo ρ < Fo D r Oo ρ) := by
  have hDpos : 0 < D := by omega
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hr2_ne : r ^ 2 ≠ 1 := by
    have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
    simpa using h.ne
  have hTr1 : (Oo * Oo).trace.re = (D : ℝ) := by
    rw [hsq, Matrix.trace_one, Fintype.card_fin]; simp
  have hTrρ : (Oo * Oo * ρ).trace.re = 1 := by
    rw [hsq, Matrix.one_mul, hρ.2]; simp
  have hTrρd : (Oo * Oo * tracelessDiagPart ρ).trace = 0 := by
    rw [hsq, Matrix.one_mul, trace_tracelessDiagPart hDpos]
  have hTrdiag : (Oo * Oo * diagPart ρ).trace.re = 1 := by
    rw [hsq, Matrix.one_mul, trace_diagPart, hρ.2]; simp
  have hlit : literalFo D r Oo ρ = f1 r + f2 r / (D : ℝ) := by
    unfold literalFo
    rw [hTr1, hTrρ, hTrρd, Complex.zero_re, zero_div, mul_zero, add_zero]
    ring
  have hlit_le : literalFo D r Oo ρ ≤ 1 + 2 / (D : ℝ) := by
    rw [hlit]
    have ⟨_, h1⟩ := f1_bounds hr
    have ⟨_, h2⟩ := f2_bounds hr
    have hdiv : f2 r / (D : ℝ) ≤ 2 / (D : ℝ) :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg D)
    linarith
  have hcorr : Fo D r Oo ρ = 1 / (1 - r ^ 4) + f2 r / (D : ℝ) := by
    unfold Fo
    rw [hTr1, hTrρ, hTrdiag]
    have huni := f1_add_f3_div_D hD0 hr2_ne
    linarith [show f1 r + f2 r * (1 / (D : ℝ)) + f3 (D : ℝ) r * (1 / (D : ℝ)) =
      (f1 r + f3 (D : ℝ) r / (D : ℝ)) + f2 r / (D : ℝ) by ring]
  refine ⟨hTrρd, hlit, hlit_le, hcorr, fun hrne => ?_⟩
  have hgap := Fo_sub_literalFo hDpos r (by rw [hTr1]; exact hD0) hρ.2
  have hf3_pos : 0 < f3 (D : ℝ) r := by
    have hr2_lt : r ^ 2 < 1 := by
      have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
      simpa using h
    rw [f3_eq_simplified (D : ℝ) hr2_ne]
    exact div_pos (by positivity) (mul_pos (by linarith) (by positivity))
  have hdiv_pos : 0 < f3 (D : ℝ) r / (D : ℝ) := div_pos hf3_pos (Nat.cast_pos.mpr hDpos)
  linarith

/-- **Erratum `e001` (Maximally mixed state contradiction theorem)**:
For EVERY `2 ≤ D` and EVERY nonzero Hermitian off-diagonal observable `O_o` on `ρ = I/D`,
`literalFo` is bounded by `1 + 2/D` whereas `Fo = 1/(1 - r⁴) + f₂(r)/D`, matching the exact
large-`D` second moment `tendsto_alphaD_div_D_eq_inv_one_sub_r4` of `shadowShotLaw`. -/
theorem erratum_e001_maxMixed_contradiction {D : ℕ} (hD : 2 ≤ D) {Oo : Operator D}
    (hH : Oo.IsHermitian) (hne : Oo ≠ 0) {r : ℝ} (hr : |r| < 1) :
    tracelessDiagPart (maxMixedState D) = 0 ∧
    literalFo D r Oo (maxMixedState D) = f1 r + f2 r / (D : ℝ) ∧
    literalFo D r Oo (maxMixedState D) ≤ 1 + 2 / (D : ℝ) ∧
    Fo D r Oo (maxMixedState D) = 1 / (1 - r ^ 4) + f2 r / (D : ℝ) := by
  have hDpos : 0 < D := by omega
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hr2_ne : r ^ 2 ≠ 1 := by
    have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
    simpa using h.ne
  have hTr_pos : 0 < (Oo * Oo).trace.re := trace_sq_pos_of_hermitian_ne_zero hH hne
  have hρd0 : tracelessDiagPart (maxMixedState D) = 0 := by
    unfold maxMixedState
    rw [tracelessDiagPart_smul, tracelessDiagPart_one hDpos, smul_zero]
  have hdiag_eq : diagPart (maxMixedState D) = maxMixedState D := by
    unfold maxMixedState
    rw [diagPart_smul, diagPart_one]
  have htr_mm : (Oo * Oo * maxMixedState D).trace.re / (Oo * Oo).trace.re = 1 / (D : ℝ) := by
    unfold maxMixedState
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hdiv : ((1 : ℂ) / (D : ℂ)) = ((1 / (D : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hD0, hTr_pos.ne']
  have hlit : literalFo D r Oo (maxMixedState D) = f1 r + f2 r / (D : ℝ) := by
    unfold literalFo
    rw [hρd0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, zero_div, mul_zero, add_zero,
      htr_mm]
    ring
  have hlit_le : literalFo D r Oo (maxMixedState D) ≤ 1 + 2 / (D : ℝ) := by
    rw [hlit]
    have ⟨_, h1⟩ := f1_bounds hr
    have ⟨_, h2⟩ := f2_bounds hr
    have hdiv : f2 r / (D : ℝ) ≤ 2 / (D : ℝ) :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg D)
    linarith
  have hcorr : Fo D r Oo (maxMixedState D) = 1 / (1 - r ^ 4) + f2 r / (D : ℝ) := by
    unfold Fo
    rw [hdiag_eq, htr_mm]
    have huni := f1_add_f3_div_D hD0 hr2_ne
    linarith [show f1 r + f2 r * (1 / (D : ℝ)) + f3 (D : ℝ) r * (1 / (D : ℝ)) =
      (f1 r + f3 (D : ℝ) r / (D : ℝ)) + f2 r / (D : ℝ) by ring]
  exact ⟨hρd0, hlit, hlit_le, hcorr⟩

/-- Explicit single-qubit Pauli-`X` numerical witness for Erratum `e001` at `D = 2, r = 9/10`:
`literalFo ≤ 2` while `Fo > 3.5` (strict separation exceeding `1.5`, diverging to `+∞` as `r → 1`). -/
def pauliX2 : Operator 2 :=
  Matrix.of fun i j => if i = j then (0 : ℂ) else 1

theorem erratum_e001_qubit_pauliX_witness :
    offDiagPart pauliX2 = pauliX2 ∧
    pauliX2 * pauliX2 = 1 ∧
    literalFo 2 (9 / 10 : ℝ) pauliX2 (maxMixedState 2) ≤ 2 ∧
    (35 / 10 : ℝ) < Fo 2 (9 / 10 : ℝ) pauliX2 (maxMixedState 2) := by
  have hoff : offDiagPart pauliX2 = pauliX2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, offDiagPart_apply]
  have hsq : pauliX2 * pauliX2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX2, Matrix.mul_apply, Fin.sum_univ_two]
  have h := erratum_e001_pauli_contradiction (D := 2) (le_refl 2) hsq
    (maxMixedState_density (by norm_num : 0 < 2))
    (r := (9 / 10 : ℝ)) (by norm_num)
  refine ⟨hoff, hsq, ?_, ?_⟩
  · have hle := h.2.2.1
    norm_num at hle
    exact hle
  · have hcorr := h.2.2.2.1
    rw [hcorr]
    have hf2 : 3 / 2 < f2 (9 / 10 : ℝ) := (f2_bounds (by norm_num)).1
    norm_num at hf2 ⊢
    linarith

/-- **Eq. (17) long-time limit**: at `r = 0` (`t → ∞`), BOTH `F_o` and `F_d` collapse to
`1 + 2 Tr(O² ρ) / Tr(O²) ≤ 3` for every nonzero Hermitian off-diagonal / traceless-diagonal
observable and every density operator `ρ` (matching unitary 2-design classical shadows). -/
theorem Fo_and_Fd_long_time_le_three {D : ℕ} {Oo Od ρ : Operator D}
    (hOoH : Oo.IsHermitian) (hOone : Oo ≠ 0)
    (hOdH : Od.IsHermitian) (hOdne : Od ≠ 0)
    (hρ : IsDensityOperator ρ) :
    Fo D 0 Oo ρ = 1 + 2 * ((Oo * Oo * ρ).trace.re / (Oo * Oo).trace.re) ∧
    Fo D 0 Oo ρ ≤ 3 ∧
    Fd D 0 Od ρ = 1 + 2 * ((Od * Od * ρ).trace.re / (Od * Od).trace.re) ∧
    Fd D 0 Od ρ ≤ 3 := by
  have hOo_psd : (Oo * Oo).PosSemidef := by
    simpa [hOoH.eq] using Matrix.posSemidef_conjTranspose_mul_self Oo
  have hOd_psd : (Od * Od).PosSemidef := by
    simpa [hOdH.eq] using Matrix.posSemidef_conjTranspose_mul_self Od
  have hOo_pos : 0 < (Oo * Oo).trace.re := trace_sq_pos_of_hermitian_ne_zero hOoH hOone
  have hOd_pos : 0 < (Od * Od).trace.re := trace_sq_pos_of_hermitian_ne_zero hOdH hOdne
  have hOo_le : (Oo * Oo * ρ).trace.re / (Oo * Oo).trace.re ≤ 1 :=
    (div_le_one hOo_pos).mpr (trace_mul_density_bounds hOo_psd hρ).2
  have hOd_le : (Od * Od * ρ).trace.re / (Od * Od).trace.re ≤ 1 :=
    (div_le_one hOd_pos).mpr (trace_mul_density_bounds hOd_psd hρ).2
  have hFo_eq : Fo D 0 Oo ρ = 1 + 2 * ((Oo * Oo * ρ).trace.re / (Oo * Oo).trace.re) := by
    simp [Fo]
  have hFd_eq : Fd D 0 Od ρ = 1 + 2 * ((Od * Od * ρ).trace.re / (Od * Od).trace.re) := by
    simp [Fd]
  exact ⟨hFo_eq, by linarith, hFd_eq, by linarith⟩

/-- **Eq. (18), Eq. (C5), Eq. (C7), and Appendix D Case 2 (Eq. (D3))**:
Exact finite-`D` Pauli form factors and explicit uniform finite-`D` error bounds relative to
the leading-`D` formulas `1 / (1 - r⁴)` and `1 / (1 + D r⁴)`. -/
theorem pauli_formFactors_exact_and_error {D : ℕ} (hD : 0 < D) {Oo Od ρ : Operator D}
    (hOo_sq : Oo * Oo = 1) (hOd_sq : Od * Od = 1) (hρ : IsDensityOperator ρ)
    {r : ℝ} (hr : |r| < 1) :
    Fo D r Oo ρ = 1 / (1 - r ^ 4) + f2 r / (D : ℝ) ∧
    |Fo D r Oo ρ - 1 / (1 - r ^ 4)| ≤ 2 / (D : ℝ) ∧
    Fd D r Od ρ = 1 / (1 + (D : ℝ) * r ^ 4) + f5 (D : ℝ) r / (D : ℝ) ∧
    |Fd D r Od ρ - 1 / (1 + (D : ℝ) * r ^ 4)| ≤
      9 / (4 * (D : ℝ)) + (3 * Real.sqrt 3 / 16) / Real.sqrt (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hr2_ne : r ^ 2 ≠ 1 := by
    have h := sq_lt_sq.mpr (by simpa using hr : |r| < |(1 : ℝ)|)
    simpa using h.ne
  have hTrO : (Oo * Oo).trace.re = (D : ℝ) := by
    rw [hOo_sq, Matrix.trace_one, Fintype.card_fin]; simp
  have hTrOρ : (Oo * Oo * ρ).trace.re = 1 := by
    rw [hOo_sq, Matrix.one_mul, hρ.2]; simp
  have hTrOd : (Oo * Oo * diagPart ρ).trace.re = 1 := by
    rw [hOo_sq, Matrix.one_mul, trace_diagPart, hρ.2]; simp
  have hTrD : (Od * Od).trace.re = (D : ℝ) := by
    rw [hOd_sq, Matrix.trace_one, Fintype.card_fin]; simp
  have hTrDρ : (Od * Od * ρ).trace.re = 1 := by
    rw [hOd_sq, Matrix.one_mul, hρ.2]; simp
  have hFo : Fo D r Oo ρ = 1 / (1 - r ^ 4) + f2 r / (D : ℝ) := by
    unfold Fo
    rw [hTrO, hTrOρ, hTrOd]
    have huni := f1_add_f3_div_D hDpos.ne' hr2_ne
    linarith [show f1 r + f2 r * (1 / (D : ℝ)) + f3 (D : ℝ) r * (1 / (D : ℝ)) =
      (f1 r + f3 (D : ℝ) r / (D : ℝ)) + f2 r / (D : ℝ) by ring]
  have hFd : Fd D r Od ρ = 1 / (1 + (D : ℝ) * r ^ 4) + f5 (D : ℝ) r / (D : ℝ) := by
    unfold Fd f4
    rw [hTrD, hTrDρ]
    ring
  refine ⟨hFo, ?_, hFd, ?_⟩
  · rw [hFo, add_sub_cancel_left]
    have ⟨hf2_lo, hf2_hi⟩ := f2_bounds hr
    have hnonneg : 0 ≤ f2 r / (D : ℝ) := div_nonneg (by linarith) hDpos.le
    rw [abs_of_nonneg hnonneg]
    exact div_le_div_of_nonneg_right hf2_hi hDpos.le
  · rw [hFd, add_sub_cancel_left]
    have hnonneg : 0 ≤ f5 (D : ℝ) r / (D : ℝ) := div_nonneg (f5_pos hDpos r).le hDpos.le
    rw [abs_of_nonneg hnonneg]
    exact f5_div_D_le hDpos r

/-- Appendix D Case 3 (rank-1 computational basis projector witness):
for `ρ = |b⟩⟨b|` and `O_d = |b⟩⟨b| - (1/D) I` (`2 ≤ D`), `Tr(O_d² ρ) / Tr(O_d²) = (D - 1) / D`,
so the `f₅(D, r)` peak `~ √D` is NOT suppressed by `1/D` and dominates `F_d` near `D r⁴ = 3`. -/
theorem appendixD_case3_projector_ratio {D : ℕ} (hD : 2 ≤ D) (b : Fin D) (r : ℝ) :
    let Od := tracelessDiagPart (basisProj b)
    (Od * Od * basisProj b).trace.re / (Od * Od).trace.re = ((D : ℝ) - 1) / (D : ℝ) ∧
    Fd D r Od (basisProj b) = f4 (D : ℝ) r + (((D : ℝ) - 1) / (D : ℝ)) * f5 (D : ℝ) r := by
  have hDpos : 0 < D := by omega
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hD0R : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  have hbp_tr : (basisProj b).trace = 1 := by
    have h := basisProj_mul_trace b (1 : Operator D)
    simpa [Matrix.mul_one] using h
  have hbp_sq : basisProj b * basisProj b = basisProj b := by
    ext i j
    simp only [Matrix.mul_apply, basisProj, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = b <;> by_cases hj : j = b <;> simp [hi, hj]
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdiag_bp : diagPart (basisProj b) = basisProj b := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [diagPart_apply, basisProj]
    · simp only [diagPart_apply, hij, ite_false, basisProj, Matrix.of_apply]
      have hne : ¬(i = b ∧ j = b) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hne]
  have hOd_eq : tracelessDiagPart (basisProj b) =
      basisProj b - ((1 : ℂ) / (D : ℂ)) • (1 : Operator D) := by
    simp [tracelessDiagPart, scalarPart, hdiag_bp, hbp_tr]
  have hOd_sq : tracelessDiagPart (basisProj b) * tracelessDiagPart (basisProj b) =
      (1 - (2 : ℂ) / (D : ℂ)) • basisProj b +
      (((1 : ℂ) / (D : ℂ)) ^ 2) • (1 : Operator D) := by
    rw [hOd_eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hbp_sq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul, sub_smul, one_smul]
    have h2 : ((2 : ℂ) / (D : ℂ)) • basisProj b =
        ((1 : ℂ) / (D : ℂ)) • basisProj b + ((1 : ℂ) / (D : ℂ)) • basisProj b := by
      rw [← add_smul]; congr 1; ring
    rw [h2, sq]
    abel
  have hTr1 : (tracelessDiagPart (basisProj b) * tracelessDiagPart (basisProj b)).trace.re =
      ((D : ℝ) - 1) / (D : ℝ) := by
    rw [hOd_sq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hbp_tr,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    have hC : (1 - (2 : ℂ) / (D : ℂ)) * 1 + ((1 : ℂ) / (D : ℂ)) ^ 2 * (D : ℂ) =
        ((((D : ℝ) - 1) / (D : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [hD0]; ring
    rw [hC, Complex.ofReal_re]
  have hTr2 : (tracelessDiagPart (basisProj b) * tracelessDiagPart (basisProj b) * basisProj b).trace.re =
      (((D : ℝ) - 1) / (D : ℝ)) ^ 2 := by
    rw [hOd_sq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hbp_sq,
      Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hbp_tr,
      smul_eq_mul, smul_eq_mul]
    have hC : (1 - (2 : ℂ) / (D : ℂ)) * 1 + ((1 : ℂ) / (D : ℂ)) ^ 2 * 1 =
        (((((D : ℝ) - 1) / (D : ℝ)) ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hD0]; ring
    rw [hC, Complex.ofReal_re]
  have hratio : (tracelessDiagPart (basisProj b) * tracelessDiagPart (basisProj b) * basisProj b).trace.re /
      (tracelessDiagPart (basisProj b) * tracelessDiagPart (basisProj b)).trace.re =
      ((D : ℝ) - 1) / (D : ℝ) := by
    rw [hTr1, hTr2]
    field_simp [hD0R, hDm1]
  refine ⟨hratio, ?_⟩
  unfold Fd
  rw [hratio]
  ring

/-! ## Section 4: Scrambling Beats & Intermediate Time Window Advantage (`c008`, `c009`) -/

/-- Scrambling beats (Main Text p. 4 & Appendix B): at every zero `t_k` with `r(t_k) = 0`
(such as `t_k = x_k / 2` where `x_k` is the `k`-th zero of `J₁`), `f₄(D, r(t_k)) = 1` attains its
global maximum and `F_d` peaks to `1 + 2 / D` for diagonal Pauli observables. -/
theorem scrambling_beat_peak {D : ℕ} (hD : 0 < D) {Od ρ : Operator D}
    (hOd_sq : Od * Od = 1) (hρ : IsDensityOperator ρ) {r : ℝ → ℝ} {tk : ℝ}
    (hzero : r tk = 0) :
    f4 (D : ℝ) (r tk) = 1 ∧
    (∀ t : ℝ, f4 (D : ℝ) (r t) ≤ f4 (D : ℝ) (r tk)) ∧
    Fd D (r tk) Od ρ = 1 + 2 / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨by rw [hzero, f4_zero], fun t => by rw [hzero, f4_zero]; exact (f4_bounds hDpos (r t)).2, ?_⟩
  have h := (pauli_formFactors_exact_and_error hD hOd_sq hOd_sq hρ (r := 0) (by norm_num)).2.2.1
  rw [hzero, h]
  norm_num [f5]

/-- Characteristic scrambling-beat decay scale `t_d = D^{1/6}` (Main Text p. 5 & Eq. (B14)):
for envelope decay `r(t) = t^{-3/2}`, `D · r(t_d)⁴ = 1` holds identically at `t_d = D^{1/6}`. -/
theorem characteristic_decay_time_eq {D : ℝ} (hD : 0 < D) :
    let td := D ^ ((1 : ℝ) / 6)
    D * (td ^ (-(3 : ℝ) / 2)) ^ 4 = 1 := by
  dsimp only
  have h1 : (D ^ ((1 : ℝ) / 6)) ^ (-(3 : ℝ) / 2) = D ^ (-(1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hD.le]
    congr 1; norm_num
  have h2 : (D ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) = D ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    congr 1; norm_num
  rw [h1, h2, Real.rpow_neg_one, mul_inv_cancel₀ hD.ne']

/-- **Simultaneous Intermediate Time Window Advantage (Main Text pp. 4–5, Claim `c009`)**:
Whenever the autocorrelation sits in the intermediate band `c₁ ≤ |r| ≤ c₂ < 1` (i.e., past the
`O(1)` scrambling time `t_o ~ 1` and away from Bessel zeros), Hamiltonian-driven shadow
tomography SIMULTANEOUSLY achieves:
1. `O(1)` off-diagonal efficiency matching unitary 2-design shadows:
   `F_o(D, r, O_o, ρ) ≤ 1 / (1 - c₂⁴) + 2 / D`;
2. `Θ(1/D)` (exponentially better in qubit number `N = log₂ D`) diagonal efficiency:
   `F_d(D, r, O_d, ρ) ≤ (1 / c₁⁴ + 1 / c₁² + 6 / (D c₁⁴) + 2 / (D² c₁⁸)) / D`! -/
theorem intermediate_window_simultaneous_advantage {D : ℕ} (hD : 0 < D)
    {c1 c2 r : ℝ} (hc1 : 0 < c1) (hc2 : c2 < 1) (hlo : c1 ≤ |r|) (hhi : |r| ≤ c2)
    {Oo Od ρ : Operator D} (hOo_sq : Oo * Oo = 1) (hOd_sq : Od * Od = 1)
    (hρ : IsDensityOperator ρ) :
    Fo D r Oo ρ ≤ 1 / (1 - c2 ^ 4) + 2 / (D : ℝ) ∧
    Fd D r Od ρ ≤ (1 / c1 ^ 4 + 1 / c1 ^ 2 + 6 / ((D : ℝ) * c1 ^ 4) +
      2 / ((D : ℝ) ^ 2 * c1 ^ 8)) / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hr_lt : |r| < 1 := lt_of_le_of_lt hhi hc2
  have hpauli := pauli_formFactors_exact_and_error hD hOo_sq hOd_sq hρ hr_lt
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlo; linarith
  have hc2_pos : 0 < c2 := lt_of_lt_of_le hc1 (le_trans hlo hhi)
  have hr4_le : r ^ 4 ≤ c2 ^ 4 := by
    have hr2 : r ^ 2 ≤ c2 ^ 2 := by
      have h := sq_le_sq.mpr (by simpa [abs_of_pos hc2_pos] using hhi : |r| ≤ |c2|)
      exact h
    have h4 : (r ^ 2) ^ 2 ≤ (c2 ^ 2) ^ 2 := sq_le_sq' (by nlinarith) hr2
    linarith
  have hc2_4_lt : c2 ^ 4 < 1 := by
    have h2 : c2 ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg c2]
  have hc1_4_le : c1 ^ 4 ≤ r ^ 4 := by
    have hr2 : c1 ^ 2 ≤ r ^ 2 := by
      have h := sq_le_sq.mpr (by simpa [abs_of_pos hc1] using hlo : |c1| ≤ |r|)
      exact h
    have h4 : (c1 ^ 2) ^ 2 ≤ (r ^ 2) ^ 2 := sq_le_sq' (by nlinarith) hr2
    linarith
  constructor
  · rw [hpauli.1]
    have h1 : 1 / (1 - r ^ 4) ≤ 1 / (1 - c2 ^ 4) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : f2 r / (D : ℝ) ≤ 2 / (D : ℝ) :=
      div_le_div_of_nonneg_right (f2_bounds hr_lt).2 hDpos.le
    linarith
  · rw [hpauli.2.2.1]
    have hf4_le : 1 / (1 + (D : ℝ) * r ^ 4) ≤ (1 / c1 ^ 4) / (D : ℝ) := by
      have h1 : 1 / (1 + (D : ℝ) * r ^ 4) ≤ 1 / ((D : ℝ) * r ^ 4) :=
        f4_le_inv_D_r4 hDpos hr_ne
      have h2 : 1 / ((D : ℝ) * r ^ 4) ≤ 1 / ((D : ℝ) * c1 ^ 4) :=
        one_div_le_one_div_of_le (mul_pos hDpos (pow_pos hc1 4))
          (mul_le_mul_of_nonneg_left hc1_4_le hDpos.le)
      have h3 : 1 / ((D : ℝ) * c1 ^ 4) = (1 / c1 ^ 4) / (D : ℝ) := by
        field_simp [hDpos.ne', (pow_pos hc1 4).ne']
      linarith
    have hf5_le := f5_div_D_le_inv_D_of_lower hDpos hc1 hlo
    linarith [show (1 / c1 ^ 4) / (D : ℝ) +
        (2 / ((D : ℝ) ^ 2 * c1 ^ 8) + 6 / ((D : ℝ) * c1 ^ 4) + 1 / c1 ^ 2) / (D : ℝ) =
      (1 / c1 ^ 4 + 1 / c1 ^ 2 + 6 / ((D : ℝ) * c1 ^ 4) + 2 / ((D : ℝ) ^ 2 * c1 ^ 8)) / (D : ℝ)
      by ring]

/-- **General Power-Law Intermediate Window (`1 ≲ t ≪ D^{1/6}`)**:
For any exponent `0 ≤ α < 1/4` and autocorrelation satisfying `c₁ D^{-α} ≤ |r| ≤ c₂ < 1`
(corresponding to `t ~ D^{2α/3} ≪ D^{1/6}` between scrambling beats):
`F_o ≤ (1 - c₂⁴)⁻¹ + 2/D = O(1)` while `F_d ≤ c₁⁻⁴ D^{4α - 1} + 9/(4D) + (3√3/16)/√D → 0`
as `D → ∞`. -/
theorem powerLaw_intermediate_window_advantage {D : ℕ} (hD : 0 < D)
    {α c1 c2 r : ℝ} (hα : 0 ≤ α) (hαlt : α < 1 / 4) (hc1 : 0 < c1) (hc2 : c2 < 1)
    (hlo : c1 * (D : ℝ) ^ (-α) ≤ |r|) (hhi : |r| ≤ c2)
    {Oo Od ρ : Operator D} (hOo_sq : Oo * Oo = 1) (hOd_sq : Od * Od = 1)
    (hρ : IsDensityOperator ρ) :
    Fo D r Oo ρ ≤ 1 / (1 - c2 ^ 4) + 2 / (D : ℝ) ∧
    Fd D r Od ρ ≤ (1 / c1 ^ 4) * (D : ℝ) ^ (4 * α - 1) +
      9 / (4 * (D : ℝ)) + (3 * Real.sqrt 3 / 16) / Real.sqrt (D : ℝ) := by
  have _ := hα
  have _ := hαlt
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hr_lt : |r| < 1 := lt_of_le_of_lt hhi hc2
  have hpauli := pauli_formFactors_exact_and_error hD hOo_sq hOd_sq hρ hr_lt
  have hlow_pos : 0 < c1 * (D : ℝ) ^ (-α) := mul_pos hc1 (Real.rpow_pos_of_pos hDpos (-α))
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlo; linarith
  have hc2_pos : 0 < c2 := lt_of_lt_of_le hlow_pos (le_trans hlo hhi)
  have hr4_le : r ^ 4 ≤ c2 ^ 4 := by
    have hr2 : r ^ 2 ≤ c2 ^ 2 := by
      have h := sq_le_sq.mpr (by simpa [abs_of_pos hc2_pos] using hhi : |r| ≤ |c2|)
      exact h
    have h4 : (r ^ 2) ^ 2 ≤ (c2 ^ 2) ^ 2 := sq_le_sq' (by nlinarith) hr2
    linarith
  have hc2_4_lt : c2 ^ 4 < 1 := by
    have h2 : c2 ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg c2]
  have hDr4_ge : c1 ^ 4 * (D : ℝ) ^ (1 - 4 * α) ≤ (D : ℝ) * r ^ 4 := by
    have hr2 : (c1 * (D : ℝ) ^ (-α)) ^ 2 ≤ r ^ 2 := by
      have h := sq_le_sq.mpr (by simpa [abs_of_pos hlow_pos] using hlo :
        |c1 * (D : ℝ) ^ (-α)| ≤ |r|)
      exact h
    have hr4 : (c1 * (D : ℝ) ^ (-α)) ^ 4 ≤ r ^ 4 := by
      have h := sq_le_sq' (by nlinarith [sq_nonneg (c1 * (D : ℝ) ^ (-α))]) hr2
      linarith
    have hpow : (D : ℝ) * (c1 * (D : ℝ) ^ (-α)) ^ 4 = c1 ^ 4 * (D : ℝ) ^ (1 - 4 * α) := by
      rw [mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ (-α)) 4, ← Real.rpow_mul hDpos.le]
      have hprod : (D : ℝ) * (D : ℝ) ^ (-α * ((4 : ℕ) : ℝ)) = (D : ℝ) ^ (1 - 4 * α) := by
        calc
          (D : ℝ) * (D : ℝ) ^ (-α * ((4 : ℕ) : ℝ))
              = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-α * ((4 : ℕ) : ℝ)) := by rw [Real.rpow_one]
          _ = (D : ℝ) ^ (1 + -α * ((4 : ℕ) : ℝ)) := (Real.rpow_add hDpos _ _).symm
          _ = (D : ℝ) ^ (1 - 4 * α) := by congr 1; push_cast; ring
      calc
        (D : ℝ) * (c1 ^ 4 * (D : ℝ) ^ (-α * ((4 : ℕ) : ℝ)))
            = c1 ^ 4 * ((D : ℝ) * (D : ℝ) ^ (-α * ((4 : ℕ) : ℝ))) := by ring
        _ = c1 ^ 4 * (D : ℝ) ^ (1 - 4 * α) := by rw [hprod]
    calc
      c1 ^ 4 * (D : ℝ) ^ (1 - 4 * α) = (D : ℝ) * (c1 * (D : ℝ) ^ (-α)) ^ 4 := hpow.symm
      _ ≤ (D : ℝ) * r ^ 4 := mul_le_mul_of_nonneg_left hr4 hDpos.le
  constructor
  · rw [hpauli.1]
    have h1 : 1 / (1 - r ^ 4) ≤ 1 / (1 - c2 ^ 4) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : f2 r / (D : ℝ) ≤ 2 / (D : ℝ) :=
      div_le_div_of_nonneg_right (f2_bounds hr_lt).2 hDpos.le
    linarith
  · rw [hpauli.2.2.1]
    have hf4_le : 1 / (1 + (D : ℝ) * r ^ 4) ≤ (1 / c1 ^ 4) * (D : ℝ) ^ (4 * α - 1) := by
      have h1 : 1 / (1 + (D : ℝ) * r ^ 4) ≤ 1 / ((D : ℝ) * r ^ 4) :=
        f4_le_inv_D_r4 hDpos hr_ne
      have hpos_lhs : 0 < c1 ^ 4 * (D : ℝ) ^ (1 - 4 * α) :=
        mul_pos (pow_pos hc1 4) (Real.rpow_pos_of_pos hDpos _)
      have h2 : 1 / ((D : ℝ) * r ^ 4) ≤ 1 / (c1 ^ 4 * (D : ℝ) ^ (1 - 4 * α)) :=
        one_div_le_one_div_of_le hpos_lhs hDr4_ge
      have h3 : 1 / (c1 ^ 4 * (D : ℝ) ^ (1 - 4 * α)) = (1 / c1 ^ 4) * (D : ℝ) ^ (4 * α - 1) := by
        rw [one_div, mul_inv, ← one_div, ← Real.rpow_neg hDpos.le]
        congr 2; ring
      linarith
    have hf5_le := f5_div_D_le hDpos r
    linarith

end QatlibClassicalShadows.Papers.HuHamShad21.VarianceFormFactors
