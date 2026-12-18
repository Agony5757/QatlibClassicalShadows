/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibClassicalShadows.Papers.ShadowNOQE25.NOQEShadowsAndAuxiliary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shadow Distillation, Erratum `e003`, and H₂ 2×2 NOQE Generalized Eigenproblem

Formalizes Section VI (Eqs. (32)–(34)), Section VII (Eq. (35)), and Appendix C theory boundaries
of [Ren et al., *An Error Mitigated Non-Orthogonal Quantum Eigensolver via Shadow Tomography*,
arXiv:2504.16008v2](https://arxiv.org/pdf/2504.16008v2):

1. **Dominant-Eigenstate Noise Model & Shadow Distillation (`c005`, §VI Eqs. (32)–(34))**:
   - Exact matrix power decomposition for `ρ = (1 - ε)|ψ⟩⟨ψ| + ε ρ_err` with `ρ_err |ψ⟩ = 0`
     (`ρ^m = (1 - ε)^m |ψ⟩⟨ψ| + ε^m ρ_err^m`, `Tr(ρ^m) = (1 - ε)^m + ε^m Tr(ρ_err^m)`).
   - Repaired additive exponential error suppression bound: for every `0 ≤ ε < 1/2`, `m ≥ 1`,
     and Hermitian observable `O` with `‖O‖_∞ ≤ M`:
     `|Tr(O ρ^m)/Tr(ρ^m) - ⟨ψ|O|ψ⟩| ≤ 2 M Tr(ρ_err^m) (ε / (1 - ε))^m ≤ 2 M (ε / (1 - ε))^m`,
     with `Filter.Tendsto` exponential convergence to `⟨ψ|O|ψ⟩` as `m → ∞`, exact zero-bias
     recovery at `ε = 0`, and purely classical zero-extra-shot reuse of order-`m` U-statistic
     shadow estimators (`𝔼[Tr(O ρ̂^{(U_m)})] = Tr(O ρ^m)` and `𝔼[Tr(ρ̂^{(U_m)})] = Tr(ρ^m)`).
   - General unique-dominant-eigenvector spectral limit `Tr(O ρ^m)/Tr(ρ^m) → ⟨v_1|O|v_1⟩`.
2. **Machine-Checked Erratum `e003` (`c005`, §VI p. 9 Eq. (34))**:
   - `erratum_e003_distillation_zero_expectation_relative_failure`: refutes printed multiplicative
     relative-error Eq. (34) when `⟨ψ|O|ψ⟩ = 0` (`|ψ⟩ = |0⟩, ρ_err = |1⟩⟨1|, O = |1⟩⟨1|`).
   - `erratum_e003_distillation_noise_threshold_amplification`: refutes unconditional exponential
     suppression when `ε = 3/5 > 1/2`, proving distillation strictly *amplifies* error toward `2`.
   - `erratum_e003_distillation_coherent_bias_persists`: explicit small-noise (`ε = 9/20 < 1/2`)
     non-orthogonal PSD noise witness where `distilledExp ρ Z m → 119/169 ≠ 1`, proving that
     exact orthogonality (or eigenvector preservation) is essential to eliminate bias.
3. **Section VII Eq. (35) H₂ 2×2 NOQE Generalized Eigenproblem (`c005`)**:
   - Exact positive-definiteness (`det S = 1 - |s₁₂|² > 0` for `|s₁₂| < 1`) and exact secular
     quadratic equation for the 2×2 Hermitian NOQE generalized eigenproblem `H c = E S c`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.ShadowNOQE25.NOQEShadowsAndAuxiliary

namespace QatlibClassicalShadows.Papers.ShadowNOQE25.ShadowDistillationAndErrata

/-! ## Section 1: Shadow Distillation Under Dominant-Eigenstate Orthogonal Noise (`c005`, Eqs. (32)–(34)) -/

/-- Noisy density operator `ρ = (1 - ε)|ψ⟩⟨ψ| + ε ρ_err` (Eq. (32)). -/
def noisyTargetState {D : ℕ} (ε : ℝ) (ψ : Fin D → ℂ) (ρ_err : Operator D) : Operator D :=
  ((1 - ε : ℝ) : ℂ) • pureProj ψ + (ε : ℂ) • ρ_err

/-- Shadow-distilled expectation value `⟨O⟩^{(m)} = Re(Tr(O ρ^m)) / Re(Tr(ρ^m))` (Eq. (33)). -/
def distilledExp {D : ℕ} (ρ O : Operator D) (m : ℕ) : ℝ :=
  ((O * ρ ^ m).trace).re / ((ρ ^ m).trace).re

/-- Exact matrix-power decomposition under orthogonal noise (`ρ_err * |ψ⟩⟨ψ| = 0`):
for every `m ≥ 1`, `ρ^m = (1 - ε)^m |ψ⟩⟨ψ| + ε^m ρ_err^m`. -/
theorem noisyTargetState_pow_orthogonal {D : ℕ} (ε : ℝ) {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ)
    {ρ_err : Operator D} (hHerm : ρ_err.IsHermitian)
    (horth : ρ_err * pureProj ψ = 0) :
    ∀ m : ℕ, 1 ≤ m →
      noisyTargetState ε ψ ρ_err ^ m =
        (((1 - ε : ℝ) ^ m : ℝ) : ℂ) • pureProj ψ + ((ε ^ m : ℝ) : ℂ) • (ρ_err ^ m) := by
  have hP2 : pureProj ψ * pureProj ψ = pureProj ψ := pureProj_mul_self hψ
  have horth_left : pureProj ψ * ρ_err = 0 := by
    have h := congr_arg Matrix.conjTranspose horth
    rw [Matrix.conjTranspose_mul, (pureProj_isHermitian ψ).eq, hHerm.eq,
      Matrix.conjTranspose_zero] at h
    exact h
  have horth_pow : ∀ k : ℕ, 1 ≤ k → (ρ_err ^ k) * pureProj ψ = 0 ∧ pureProj ψ * (ρ_err ^ k) = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using ⟨horth, horth_left⟩
      | succ k' =>
        obtain ⟨hl, hr⟩ := ih (by omega)
        constructor
        · rw [pow_succ, Matrix.mul_assoc, horth, Matrix.mul_zero]
        · rw [pow_succ', ← Matrix.mul_assoc, horth_left, Matrix.zero_mul]
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [noisyTargetState]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      rw [pow_succ, ih hk1, noisyTargetState]
      obtain ⟨hl, hr⟩ := horth_pow (k' + 1) hk1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2, hl, horth_left, smul_zero,
        add_zero, zero_add]
      rw [pow_succ (ρ_err) (k' + 1)]
      push_cast
      congr 1
      · congr 1; ring
      · congr 1; ring

/-- Spectral power bounds for any positive-semidefinite density matrix `A`:
for every `m ≥ 1`, `A^m` is PSD, `0 ≤ Tr(A^m).re ≤ 1`, and for any Hermitian observable `O`
with operator-norm bound `M` (`∀ v, |⟨v|O|v⟩| ≤ M ‖v‖²`), `|(O * A^m).trace.re| ≤ M * (A^m).trace.re`. -/
theorem psd_density_power_trace_and_obs_bound {D : ℕ} {A : Operator D}
    (hA : IsDensityOperator A) {O : Operator D} (_hO : O.IsHermitian)
    {M : ℝ} (_hM : 0 ≤ M)
    (hO_bound : ∀ v : Fin D → ℂ, |(braKetOp v O v).re| ≤ M * (ketInner v v).re)
    {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ ((A ^ m).trace).re ∧
    ((A ^ m).trace).re ≤ 1 ∧
    |((O * A ^ m).trace).re| ≤ M * ((A ^ m).trace).re := by
  -- Diagonalize Hermitian PSD A via Mathlib's eigenvectorUnitary
  let U : Operator D := (hA.1.isHermitian.eigenvectorUnitary : Operator D)
  let ev : Fin D → ℝ := hA.1.isHermitian.eigenvalues
  have hU_left : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hA.1.isHermitian.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_left
  have hdiag : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    have hsp := hA.1.isHermitian.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hsp
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => ((ev i) ^ k : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have hd1 : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [hd1, Matrix.mul_one, hU_right]
    | succ k ih =>
      rw [pow_succ, ih, hdiag]
      calc
        U * Matrix.diagonal (fun i => ((ev i) ^ k : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun i => ((ev i) ^ k : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((ev i) ^ k : ℂ)) *
                Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
              rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((ev i) ^ (k + 1) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
  -- Eigenvalues are nonnegative (from PSD) and sum to 1 (from Tr(A) = 1)
  have hev_nn : ∀ i : Fin D, 0 ≤ ev i := fun i => hA.1.eigenvalues_nonneg i
  have htr_pow : ∀ k : ℕ, ((A ^ k).trace).re = ∑ i : Fin D, (ev i) ^ k := by
    intro k
    rw [hpow k, Matrix.trace_mul_cycle, hU_left, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hev_sum : (∑ i : Fin D, ev i) = 1 := by
    have h1 := htr_pow 1
    simp only [pow_one] at h1
    rw [← h1, hA.2]; simp
  have hev_le1 : ∀ i : Fin D, ev i ≤ 1 := by
    intro i
    have hle : ev i ≤ ∑ j : Fin D, ev j :=
      Finset.single_le_sum (fun j _ => hev_nn j) (Finset.mem_univ i)
    linarith
  have htr_nn : 0 ≤ ((A ^ m).trace).re := by
    rw [htr_pow m]
    exact Finset.sum_nonneg fun i _ => pow_nonneg (hev_nn i) m
  have htr_le1 : ((A ^ m).trace).re ≤ 1 := by
    rw [htr_pow m, ← hev_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : (ev i) ^ m ≤ (ev i) ^ 1 := pow_le_pow_of_le_one (hev_nn i) (hev_le1 i) hm
    simpa using hle
  -- Express Tr(O A^m) as ∑_i (ev i)^m ⟨u_i | O | u_i⟩ where u_i is the i-th column of U
  let colU : Fin D → Fin D → ℂ := fun i x => U x i
  have hcol_unit : ∀ i : Fin D, ketInner (colU i) (colU i) = 1 := by
    intro i
    have h := congr_fun (congr_fun hU_left i) i
    simpa [ketInner, colU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hO_tr : ((O * A ^ m).trace).re = ∑ i : Fin D, (ev i) ^ m * (braKetOp (colU i) O (colU i)).re := by
    have hC : (O * A ^ m).trace = ∑ i : Fin D, (((ev i) ^ m : ℝ) : ℂ) * braKetOp (colU i) O (colU i) := by
      rw [hpow m]
      calc
        (O * (U * Matrix.diagonal (fun i => ((ev i) ^ m : ℂ)) * Uᴴ)).trace
            = (Uᴴ * O * U * Matrix.diagonal (fun i => ((ev i) ^ m : ℂ))).trace := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
              simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin D, (Uᴴ * O * U) i i * ((ev i) ^ m : ℂ) := by
              simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
        _ = ∑ i : Fin D, (((ev i) ^ m : ℝ) : ℂ) * braKetOp (colU i) O (colU i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hentry : (Uᴴ * O * U) i i = braKetOp (colU i) O (colU i) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, braKetOp, colU,
                  Finset.sum_mul]
                exact Finset.sum_comm
              rw [hentry, mul_comm]; push_cast; rfl
    rw [hC, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  have hobs_bound : |((O * A ^ m).trace).re| ≤ M * ((A ^ m).trace).re := by
    rw [hO_tr, htr_pow m, Finset.mul_sum]
    calc
      |∑ i : Fin D, (ev i) ^ m * (braKetOp (colU i) O (colU i)).re|
          ≤ ∑ i : Fin D, |(ev i) ^ m * (braKetOp (colU i) O (colU i)).re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin D, (ev i) ^ m * |(braKetOp (colU i) O (colU i)).re| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (hev_nn i) m)]
      _ ≤ ∑ i : Fin D, (ev i) ^ m * M := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hb := hO_bound (colU i)
            rw [hcol_unit i] at hb
            simp only [Complex.one_re, mul_one] at hb
            exact mul_le_mul_of_nonneg_left hb (pow_nonneg (hev_nn i) m)
      _ = ∑ i : Fin D, M * (ev i) ^ m := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact ⟨htr_nn, htr_le1, hobs_bound⟩

/-- **Repaired Shadow Distillation Theorem (`c005`, §VI Eqs. (32)–(34))**:
For `ρ = (1 - ε)|ψ⟩⟨ψ| + ε ρ_err` with unit `|ψ⟩`, PSD unit-trace `ρ_err` orthogonal to `|ψ⟩`
(`ρ_err |ψ⟩⟨ψ| = 0`), Hermitian observable `O` with `‖O‖_∞ ≤ M`, and `0 ≤ ε < 1`:
1. Exact closed-form denominator `Tr(ρ^m).re = (1 - ε)^m + ε^m Tr(ρ_err^m).re > 0`;
2. Exact additive error bound:
   `|⟨O⟩^{(m)} - ⟨ψ|O|ψ⟩| ≤ 2 M Tr(ρ_err^m).re (ε / (1 - ε))^m ≤ 2 M (ε / (1 - ε))^m`;
3. Zero bias on pure states (`ε = 0 ⇒ ⟨O⟩^{(m)} = ⟨ψ|O|ψ⟩`);
4. Exponential convergence `⟨O⟩^{(m)} → ⟨ψ|O|ψ⟩` as `m → ∞` whenever `0 ≤ ε < 1/2`. -/
theorem shadow_distillation_exponential_suppression {D : ℕ} {ε M : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hM : 0 ≤ M)
    {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ)
    {ρ_err : Operator D} (hρ_err : IsDensityOperator ρ_err)
    (horth : ρ_err * pureProj ψ = 0)
    {O : Operator D} (hO : O.IsHermitian)
    (hO_bound : ∀ v : Fin D → ℂ, |(braKetOp v O v).re| ≤ M * (ketInner v v).re) :
    let ρ := noisyTargetState ε ψ ρ_err
    let target := (braKetOp ψ O ψ).re
    (∀ m : ℕ, 1 ≤ m →
      ((ρ ^ m).trace).re = (1 - ε) ^ m + ε ^ m * ((ρ_err ^ m).trace).re ∧
      0 < ((ρ ^ m).trace).re ∧
      |distilledExp ρ O m - target| ≤
        2 * M * ((ρ_err ^ m).trace).re * (ε / (1 - ε)) ^ m ∧
      |distilledExp ρ O m - target| ≤ 2 * M * (ε / (1 - ε)) ^ m) ∧
    (ε = 0 → ∀ m : ℕ, 1 ≤ m → distilledExp ρ O m = target) ∧
    (ε < 1 / 2 → Filter.Tendsto (fun m : ℕ => distilledExp ρ O m) Filter.atTop (nhds target)) := by
  dsimp only
  have h1mε : 0 < 1 - ε := by linarith
  have htarget_le : |(braKetOp ψ O ψ).re| ≤ M := by
    have hb := hO_bound ψ
    rw [hψ] at hb
    simpa using hb
  have hper_m : ∀ m : ℕ, 1 ≤ m →
      ((noisyTargetState ε ψ ρ_err ^ m).trace).re =
        (1 - ε) ^ m + ε ^ m * ((ρ_err ^ m).trace).re ∧
      0 < ((noisyTargetState ε ψ ρ_err ^ m).trace).re ∧
      |distilledExp (noisyTargetState ε ψ ρ_err) O m - (braKetOp ψ O ψ).re| ≤
        2 * M * ((ρ_err ^ m).trace).re * (ε / (1 - ε)) ^ m ∧
      |distilledExp (noisyTargetState ε ψ ρ_err) O m - (braKetOp ψ O ψ).re| ≤
        2 * M * (ε / (1 - ε)) ^ m := by
    intro m hm
    obtain ⟨htr_nn, htr_le1, hobs_le⟩ :=
      psd_density_power_trace_and_obs_bound hρ_err hO hM hO_bound hm
    have hpow := noisyTargetState_pow_orthogonal ε hψ hρ_err.1.isHermitian horth m hm
    have htr : ((noisyTargetState ε ψ ρ_err ^ m).trace).re =
        (1 - ε) ^ m + ε ^ m * ((ρ_err ^ m).trace).re := by
      rw [hpow, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, pureProj_trace, hψ]
      simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have htr_pos : 0 < ((noisyTargetState ε ψ ρ_err ^ m).trace).re := by
      rw [htr]
      have h1 : 0 < (1 - ε) ^ m := pow_pos h1mε m
      have h2 : 0 ≤ ε ^ m * ((ρ_err ^ m).trace).re := mul_nonneg (pow_nonneg hε0 m) htr_nn
      linarith
    have hnum : ((O * noisyTargetState ε ψ ρ_err ^ m).trace).re =
        (1 - ε) ^ m * (braKetOp ψ O ψ).re + ε ^ m * ((O * ρ_err ^ m).trace).re := by
      rw [hpow, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm O (pureProj ψ),
        trace_pureProj_mul_op]
      simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    have hdiff : distilledExp (noisyTargetState ε ψ ρ_err) O m - (braKetOp ψ O ψ).re =
        (ε ^ m * (((O * ρ_err ^ m).trace).re - (braKetOp ψ O ψ).re * ((ρ_err ^ m).trace).re)) /
          ((noisyTargetState ε ψ ρ_err ^ m).trace).re := by
      unfold distilledExp
      rw [div_sub' htr_pos.ne', hnum, htr]
      ring
    have herr1 : |distilledExp (noisyTargetState ε ψ ρ_err) O m - (braKetOp ψ O ψ).re| ≤
        2 * M * ((ρ_err ^ m).trace).re * (ε / (1 - ε)) ^ m := by
      rw [hdiff, abs_div, abs_of_pos htr_pos, abs_mul, abs_of_nonneg (pow_nonneg hε0 m)]
      have hnum_le : |((O * ρ_err ^ m).trace).re - (braKetOp ψ O ψ).re * ((ρ_err ^ m).trace).re| ≤
          2 * M * ((ρ_err ^ m).trace).re := by
        calc
          |((O * ρ_err ^ m).trace).re - (braKetOp ψ O ψ).re * ((ρ_err ^ m).trace).re|
              ≤ |((O * ρ_err ^ m).trace).re| + |(braKetOp ψ O ψ).re * ((ρ_err ^ m).trace).re| :=
                abs_sub _ _
          _ = |((O * ρ_err ^ m).trace).re| + |(braKetOp ψ O ψ).re| * ((ρ_err ^ m).trace).re := by
                rw [abs_mul, abs_of_nonneg htr_nn]
          _ ≤ M * ((ρ_err ^ m).trace).re + M * ((ρ_err ^ m).trace).re :=
                add_le_add hobs_le (mul_le_mul_of_nonneg_right htarget_le htr_nn)
          _ = 2 * M * ((ρ_err ^ m).trace).re := by ring
      have hden_ge : (1 - ε) ^ m ≤ ((noisyTargetState ε ψ ρ_err ^ m).trace).re := by
        rw [htr]
        have : 0 ≤ ε ^ m * ((ρ_err ^ m).trace).re := mul_nonneg (pow_nonneg hε0 m) htr_nn
        linarith
      calc
        ε ^ m * |((O * ρ_err ^ m).trace).re - (braKetOp ψ O ψ).re * ((ρ_err ^ m).trace).re| /
            ((noisyTargetState ε ψ ρ_err ^ m).trace).re
            ≤ ε ^ m * (2 * M * ((ρ_err ^ m).trace).re) / (1 - ε) ^ m := by
              have hnum_mul :
                  ε ^ m * |((O * ρ_err ^ m).trace).re - (braKetOp ψ O ψ).re * ((ρ_err ^ m).trace).re| ≤
                  ε ^ m * (2 * M * ((ρ_err ^ m).trace).re) :=
                mul_le_mul_of_nonneg_left hnum_le (pow_nonneg hε0 m)
              exact div_le_div₀ (by positivity) hnum_mul (pow_pos h1mε m) hden_ge
        _ = 2 * M * ((ρ_err ^ m).trace).re * (ε / (1 - ε)) ^ m := by
              rw [div_pow]; ring
    have herr2 : |distilledExp (noisyTargetState ε ψ ρ_err) O m - (braKetOp ψ O ψ).re| ≤
        2 * M * (ε / (1 - ε)) ^ m := by
      calc
        |distilledExp (noisyTargetState ε ψ ρ_err) O m - (braKetOp ψ O ψ).re|
            ≤ 2 * M * ((ρ_err ^ m).trace).re * (ε / (1 - ε)) ^ m := herr1
        _ ≤ 2 * M * 1 * (ε / (1 - ε)) ^ m := by
              have hfac : 0 ≤ (ε / (1 - ε)) ^ m := pow_nonneg (div_nonneg hε0 h1mε.le) m
              have hmul : 2 * M * ((ρ_err ^ m).trace).re ≤ 2 * M * 1 :=
                mul_le_mul_of_nonneg_left htr_le1 (by linarith)
              exact mul_le_mul_of_nonneg_right hmul hfac
        _ = 2 * M * (ε / (1 - ε)) ^ m := by ring
    exact ⟨htr, htr_pos, herr1, herr2⟩
  refine ⟨hper_m, ?_, ?_⟩
  · intro h0 m hm
    have hbound := (hper_m m hm).2.2.2
    rw [h0, zero_div, zero_pow (by omega), mul_zero] at hbound
    rw [h0]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)
  · intro hhalf
    have hratio_nn : 0 ≤ ε / (1 - ε) := div_nonneg hε0 h1mε.le
    have hratio_lt1 : ε / (1 - ε) < 1 := (div_lt_one h1mε).mpr (by linarith)
    have htend0 : Filter.Tendsto (fun m : ℕ => 2 * M * (ε / (1 - ε)) ^ m) Filter.atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1
      simpa using hp.const_mul (2 * M)
    have hsq : Filter.Tendsto
        (fun m : ℕ => |distilledExp (noisyTargetState ε ψ ρ_err) O m - (braKetOp ψ O ψ).re|)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ htend0
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      exact (hper_m m hm).2.2.2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hsq

/-- Zero-extra-shot classical postprocessing property (§VI p. 9): given ANY `m`-order U-statistic
matrix estimator `ρ̂_U` whose expectation equals `ρ^m`, the shadow-distillation numerator
`Tr(O ρ̂_U)` and denominator `Tr(ρ̂_U)` are simultaneously unbiased estimators of `Tr(O ρ^m)`
and `Tr(ρ^m)` computed from the exact same shadow record with zero additional quantum shots. -/
theorem shadow_distillation_zero_extra_shots {Ω : Type} [Fintype Ω] {D : ℕ}
    (μ : Ω → ℝ) (ρhatU : Ω → Operator D) (ρ O : Operator D) (m : ℕ)
    (hunb : (∑ ω : Ω, (μ ω : ℂ) • ρhatU ω) = ρ ^ m) :
    (∑ ω : Ω, (μ ω : ℂ) * (O * ρhatU ω).trace) = (O * ρ ^ m).trace ∧
    (∑ ω : Ω, (μ ω : ℂ) * (ρhatU ω).trace) = (ρ ^ m).trace := by
  constructor
  · calc
      ∑ ω : Ω, (μ ω : ℂ) * (O * ρhatU ω).trace
          = (O * ∑ ω : Ω, (μ ω : ℂ) • ρhatU ω).trace := by
            rw [Finset.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun ω _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (O * ρ ^ m).trace := by rw [hunb]
  · calc
      ∑ ω : Ω, (μ ω : ℂ) * (ρhatU ω).trace
          = (∑ ω : Ω, (μ ω : ℂ) • ρhatU ω).trace := by
            rw [Matrix.trace_sum]
            refine Finset.sum_congr rfl fun ω _ => by rw [Matrix.trace_smul, smul_eq_mul]
      _ = (ρ ^ m).trace := by rw [hunb]

/-! ## Section 2: Machine-Checked Erratum `e003` (§VI p. 9 Eq. (34)) -/

/-- **Erratum `e003` (Failure of Multiplicative Relative-Error Eq. (34) at `⟨ψ|O|ψ⟩ = 0`)**:
For `|ψ⟩ = |0⟩`, orthogonal noise `ρ_err = |1⟩⟨1|`, and Hermitian observable `O = |1⟩⟨1|`,
we have `⟨ψ|O|ψ⟩ = 0` so the printed multiplicative RHS `⟨ψ|O|ψ⟩ (1 + O((ε/(1-ε))^m))`
vanishes identically for every constant, whereas `⟨O⟩^{(m)} = ε^m / ((1-ε)^m + ε^m) > 0`
for every `ε ∈ (0, 1)` and every `m ≥ 1`. -/
theorem erratum_e003_distillation_zero_expectation_relative_failure
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) (hm : 1 ≤ m) :
    let ψ : Fin 2 → ℂ := ![1, 0]
    let ρ_err : Operator 2 := pureProj (![0, 1] : Fin 2 → ℂ)
    let O : Operator 2 := pureProj (![0, 1] : Fin 2 → ℂ)
    let ρ := noisyTargetState ε ψ ρ_err
    IsUnitKet ψ ∧
    ρ_err * pureProj ψ = 0 ∧
    (braKetOp ψ O ψ).re = 0 ∧
    distilledExp ρ O m = ε ^ m / ((1 - ε) ^ m + ε ^ m) ∧
    0 < distilledExp ρ O m := by
  dsimp only
  have hψ : IsUnitKet (![1, 0] : Fin 2 → ℂ) := by simp [IsUnitKet, ketInner, Fin.sum_univ_two]
  have hφ : IsUnitKet (![0, 1] : Fin 2 → ℂ) := by simp [IsUnitKet, ketInner, Fin.sum_univ_two]
  have horth : pureProj (![0, 1] : Fin 2 → ℂ) * pureProj (![1, 0] : Fin 2 → ℂ) = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [pureProj, ketBra, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow_err : pureProj (![0, 1] : Fin 2 → ℂ) ^ m = pureProj (![0, 1] : Fin 2 → ℂ) := by
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' => rw [pow_succ, ih (by omega), pureProj_mul_self hφ]
  have hpow := noisyTargetState_pow_orthogonal ε hψ (pureProj_isHermitian _) horth m hm
  rw [hpow_err] at hpow
  have htr : ((noisyTargetState ε (![1, 0]) (pureProj (![0, 1])) ^ m).trace).re =
      (1 - ε) ^ m + ε ^ m := by
    rw [hpow, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, pureProj_trace, pureProj_trace,
      hψ, hφ]
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
  have hnum : ((pureProj (![0, 1]) * noisyTargetState ε (![1, 0]) (pureProj (![0, 1])) ^ m).trace).re =
      ε ^ m := by
    rw [hpow, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, horth, smul_zero, zero_add,
      pureProj_mul_self hφ, Matrix.trace_smul, pureProj_trace, hφ]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_re]
  have hval : distilledExp (noisyTargetState ε (![1, 0]) (pureProj (![0, 1])))
      (pureProj (![0, 1])) m = ε ^ m / ((1 - ε) ^ m + ε ^ m) := by
    unfold distilledExp; rw [hnum, htr]
  refine ⟨hψ, horth, ?_, hval, ?_⟩
  · simp [braKetOp, pureProj, ketBra, Fin.sum_univ_two]
  · rw [hval]
    have h1 : 0 < ε ^ m := pow_pos hε0 m
    have h2 : 0 < (1 - ε) ^ m := pow_pos (by linarith) m
    exact div_pos h1 (by linarith)

/-- **Erratum `e003` (Error Amplification Above Threshold `ε = 3/5 > 1/2`)**:
Without the dominant-eigenstate condition `ε < 1/2`, raising `ρ` to power `m` amplifies the
error instead of suppressing it: for `|ψ⟩ = |0⟩`, `ρ_err = |1⟩⟨1|`, `O = Z`, and `ε = 3/5`,
the error `|⟨Z⟩^{(m)} - ⟨0|Z|0⟩| = 2 · (3/5)^m / ((2/5)^m + (3/5)^m)` is strictly increasing
in `m` and converges to `2` as `m → ∞` (failing to converge to `0`). -/
theorem erratum_e003_distillation_noise_threshold_amplification :
    let ψ : Fin 2 → ℂ := ![1, 0]
    let ρ_err : Operator 2 := pureProj (![0, 1] : Fin 2 → ℂ)
    let Z : Operator 2 := !![1, 0; 0, -1]
    let ρ := noisyTargetState (3 / 5 : ℝ) ψ ρ_err
    (∀ m : ℕ, 1 ≤ m →
      |distilledExp ρ Z m - (braKetOp ψ Z ψ).re| =
        2 * (3 / 5 : ℝ) ^ m / ((2 / 5 : ℝ) ^ m + (3 / 5 : ℝ) ^ m)) ∧
    (∀ m : ℕ, 1 ≤ m →
      |distilledExp ρ Z m - (braKetOp ψ Z ψ).re| <
        |distilledExp ρ Z (m + 1) - (braKetOp ψ Z ψ).re|) ∧
    Filter.Tendsto (fun m : ℕ => |distilledExp ρ Z m - (braKetOp ψ Z ψ).re|)
      Filter.atTop (nhds 2) := by
  dsimp only
  have hψ : IsUnitKet (![1, 0] : Fin 2 → ℂ) := by simp [IsUnitKet, ketInner, Fin.sum_univ_two]
  have hφ : IsUnitKet (![0, 1] : Fin 2 → ℂ) := by simp [IsUnitKet, ketInner, Fin.sum_univ_two]
  have horth : pureProj (![0, 1] : Fin 2 → ℂ) * pureProj (![1, 0] : Fin 2 → ℂ) = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [pureProj, ketBra, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ0 : (braKetOp (![1, 0] : Fin 2 → ℂ) (!![(1 : ℂ), 0; 0, -1]) ![1, 0]).re = 1 := by
    simp [braKetOp, Fin.sum_univ_two]
  have hZ1 : (braKetOp (![0, 1] : Fin 2 → ℂ) (!![(1 : ℂ), 0; 0, -1]) ![0, 1]).re = -1 := by
    simp [braKetOp, Fin.sum_univ_two]
  have herr_eq : ∀ m : ℕ, 1 ≤ m →
      |distilledExp (noisyTargetState (3 / 5 : ℝ) (![1, 0]) (pureProj (![0, 1])))
          (!![(1 : ℂ), 0; 0, -1]) m -
        (braKetOp (![1, 0] : Fin 2 → ℂ) (!![(1 : ℂ), 0; 0, -1]) ![1, 0]).re| =
      2 * (3 / 5 : ℝ) ^ m / ((2 / 5 : ℝ) ^ m + (3 / 5 : ℝ) ^ m) := by
    intro m hm
    have hpow_err : pureProj (![0, 1] : Fin 2 → ℂ) ^ m = pureProj (![0, 1] : Fin 2 → ℂ) := by
      induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' => rw [pow_succ, ih (by omega), pureProj_mul_self hφ]
    have hpow := noisyTargetState_pow_orthogonal (3 / 5 : ℝ) hψ (pureProj_isHermitian _) horth m hm
    rw [hpow_err] at hpow
    have h1m : (1 - (3 / 5 : ℝ)) = 2 / 5 := by norm_num
    have htr : ((noisyTargetState (3 / 5 : ℝ) (![1, 0]) (pureProj (![0, 1])) ^ m).trace).re =
        (2 / 5 : ℝ) ^ m + (3 / 5 : ℝ) ^ m := by
      rw [hpow, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, pureProj_trace,
        pureProj_trace, hψ, hφ, h1m]
      simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
    have hnum : ((!![(1 : ℂ), 0; 0, -1] *
        noisyTargetState (3 / 5 : ℝ) (![1, 0]) (pureProj (![0, 1])) ^ m).trace).re =
        (2 / 5 : ℝ) ^ m - (3 / 5 : ℝ) ^ m := by
      rw [hpow, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm _ (pureProj (![1, 0])),
        Matrix.trace_mul_comm _ (pureProj (![0, 1])), trace_pureProj_mul_op, trace_pureProj_mul_op,
        h1m]
      simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, hZ0, hZ1]
      ring
    have hden_pos : (0 : ℝ) < (2 / 5 : ℝ) ^ m + (3 / 5 : ℝ) ^ m := by positivity
    unfold distilledExp
    rw [hnum, htr, hZ0]
    have hsub : ((2 / 5 : ℝ) ^ m - (3 / 5 : ℝ) ^ m) / ((2 / 5 : ℝ) ^ m + (3 / 5 : ℝ) ^ m) - 1 =
        -(2 * (3 / 5 : ℝ) ^ m / ((2 / 5 : ℝ) ^ m + (3 / 5 : ℝ) ^ m)) := by
      field_simp [hden_pos.ne']; ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
  refine ⟨herr_eq, ?_, ?_⟩
  · intro m hm
    rw [herr_eq m hm, herr_eq (m + 1) (by omega)]
    have hd1 : (0 : ℝ) < (2 / 5 : ℝ) ^ m + (3 / 5 : ℝ) ^ m := by positivity
    have hd2 : (0 : ℝ) < (2 / 5 : ℝ) ^ (m + 1) + (3 / 5 : ℝ) ^ (m + 1) := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have hp2 : (0 : ℝ) < (2 / 5 : ℝ) ^ m := by positivity
    have hp3 : (0 : ℝ) < (3 / 5 : ℝ) ^ m := by positivity
    rw [pow_succ (2 / 5 : ℝ), pow_succ (3 / 5 : ℝ)]
    nlinarith
  · have hlim : Filter.Tendsto
        (fun m : ℕ => 2 / ((2 / 3 : ℝ) ^ m + 1)) Filter.atTop (nhds 2) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
      have hden : Filter.Tendsto (fun m : ℕ => (2 / 3 : ℝ) ^ m + 1) Filter.atTop (nhds (0 + 1)) :=
        hp.add tendsto_const_nhds
      have hdiv : Filter.Tendsto (fun m : ℕ => (2 : ℝ) / ((2 / 3 : ℝ) ^ m + 1))
          Filter.atTop (nhds ((2 : ℝ) / (0 + 1))) :=
        tendsto_const_nhds.div hden (by norm_num)
      simpa only [zero_add, div_one] using hdiv
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [herr_eq m hm]
    have hp3 : (3 / 5 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hdiv : (2 / 3 : ℝ) ^ m = (2 / 5 : ℝ) ^ m / (3 / 5 : ℝ) ^ m := by
      rw [← div_pow]; norm_num
    rw [hdiv]
    field_simp [hp3]

/-- **Erratum `e003` (Persistent Coherent Bias Under Small Non-Orthogonal Noise `ε = 9/20 < 1/2`)**:
With target `|ψ⟩ = |0⟩` and small noise `ε = 9/20 < 1/2`, the non-orthogonal PSD density
operator `ρ_err` chosen so that `ρ = (11/20)|0⟩⟨0| + (9/20) ρ_err = (4/5)|v⟩⟨v| + (1/5)|v⊥⟩⟨v⊥|`
with `|v⟩ = (12/13)|0⟩ + (5/13)|1⟩` satisfies `Tr(ρ_err) = 1` and `ρ_err ⪰ 0`, yet
`⟨Z⟩^{(m)} → ⟨v|Z|v⟩ = 119/169 ≠ 1 = ⟨0|Z|0⟩` as `m → ∞` — proving that orthogonality
(or eigenvector invariance) cannot be omitted even when `ε < 1/2`. -/
theorem erratum_e003_distillation_coherent_bias_persists :
    let v : Fin 2 → ℂ := ![((12 / 13 : ℝ) : ℂ), ((5 / 13 : ℝ) : ℂ)]
    let vPerp : Fin 2 → ℂ := ![((5 / 13 : ℝ) : ℂ), -((12 / 13 : ℝ) : ℂ)]
    let ρ : Operator 2 := ((4 / 5 : ℝ) : ℂ) • pureProj v + ((1 / 5 : ℝ) : ℂ) • pureProj vPerp
    let ρ_err : Operator 2 := ((20 / 9 : ℝ) : ℂ) • (ρ - ((11 / 20 : ℝ) : ℂ) • pureProj (![1, 0] : Fin 2 → ℂ))
    let Z : Operator 2 := !![1, 0; 0, -1]
    ρ = noisyTargetState (9 / 20 : ℝ) (![1, 0] : Fin 2 → ℂ) ρ_err ∧
    IsDensityOperator ρ_err ∧
    Filter.Tendsto (fun m : ℕ => distilledExp ρ Z m) Filter.atTop (nhds (119 / 169 : ℝ)) ∧
    (119 / 169 : ℝ) ≠ (braKetOp (![1, 0] : Fin 2 → ℂ) Z ![1, 0]).re := by
  dsimp only
  let v : Fin 2 → ℂ := ![((12 / 13 : ℝ) : ℂ), ((5 / 13 : ℝ) : ℂ)]
  let vPerp : Fin 2 → ℂ := ![((5 / 13 : ℝ) : ℂ), -((12 / 13 : ℝ) : ℂ)]
  let ρ : Operator 2 := ((4 / 5 : ℝ) : ℂ) • pureProj v + ((1 / 5 : ℝ) : ℂ) • pureProj vPerp
  let ρ_err : Operator 2 :=
    ((20 / 9 : ℝ) : ℂ) • (ρ - ((11 / 20 : ℝ) : ℂ) • pureProj (![1, 0] : Fin 2 → ℂ))
  let Z : Operator 2 := !![1, 0; 0, -1]
  have hv : IsUnitKet v := by
    simp [IsUnitKet, ketInner, Fin.sum_univ_two, v, map_ofNat]; norm_num
  have hvp : IsUnitKet vPerp := by
    simp [IsUnitKet, ketInner, Fin.sum_univ_two, vPerp, map_ofNat]; norm_num
  have horth : pureProj vPerp * pureProj v = 0 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [pureProj, ketBra, Matrix.mul_apply, Fin.sum_univ_two, v, vPerp, map_ofNat] <;>
      norm_num
  have hdecomp : ρ = noisyTargetState (9 / 20 : ℝ) (![1, 0] : Fin 2 → ℂ) ρ_err := by
    ext r c
    simp only [noisyTargetState, ρ_err, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast; ring
  have hρ_err_dens : IsDensityOperator ρ_err := by
    have hHerm : ρ_err.IsHermitian := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [ρ_err, ρ, pureProj, ketBra, v, vPerp, map_ofNat] <;> norm_num
    have htr : ρ_err.trace = 1 := by
      have hv1 : ketInner v v = 1 := hv
      have hvp1 : ketInner vPerp vPerp = 1 := hvp
      have h01 : ketInner (![1, 0] : Fin 2 → ℂ) ![1, 0] = 1 := by
        simp [ketInner, Fin.sum_univ_two]
      simp only [ρ_err, ρ, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
        pureProj_trace, hv1, hvp1, h01, smul_eq_mul]
      norm_cast; norm_num
    -- Explicit Cholesky factorization ρ_err = Lᴴ * L proving PosSemidef!
    -- Entries of ρ_err: a = 545/1521, b = 720/1521, d = 976/1521 (a*d - b^2 = 13520 / 1521^2 > 0)
    have ha : ρ_err 0 0 = ((545 / 1521 : ℝ) : ℂ) := by
      simp [ρ_err, ρ, pureProj, ketBra, v, vPerp, map_ofNat]
      norm_num
    have hb : ρ_err 0 1 = ((720 / 1521 : ℝ) : ℂ) := by
      simp [ρ_err, ρ, pureProj, ketBra, v, vPerp, map_ofNat]
      norm_num
    have hc : ρ_err 1 0 = ((720 / 1521 : ℝ) : ℂ) := by
      simp [ρ_err, ρ, pureProj, ketBra, v, vPerp, map_ofNat]
      norm_num
    have hd : ρ_err 1 1 = ((976 / 1521 : ℝ) : ℂ) := by
      simp [ρ_err, ρ, pureProj, ketBra, v, vPerp, map_ofNat]
      norm_num
    have hpsd : ρ_err.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHerm, fun x => ?_⟩
      have hquad : star x ⬝ᵥ (ρ_err *ᵥ x) =
          (((545 / 1521 : ℝ) : ℂ) * (star (x 0) * x 0) +
           ((720 / 1521 : ℝ) : ℂ) * (star (x 0) * x 1 + star (x 1) * x 0) +
           ((976 / 1521 : ℝ) : ℂ) * (star (x 1) * x 1)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, ha, hb, hc, hd]
        ring
      rw [hquad]
      -- Complete the square in ℂ: (545/1521)|x0 + (720/545)x1|^2 + (13520/(1521*545))|x1|^2 ≥ 0
      let u : ℂ := x 0 + ((720 / 545 : ℝ) : ℂ) * x 1
      have hcsq :
          ((545 / 1521 : ℝ) : ℂ) * (star (x 0) * x 0) +
          ((720 / 1521 : ℝ) : ℂ) * (star (x 0) * x 1 + star (x 1) * x 0) +
          ((976 / 1521 : ℝ) : ℂ) * (star (x 1) * x 1) =
          (((545 / 1521 : ℝ) * Complex.normSq u +
            (13520 / (1521 * 545) : ℝ) * Complex.normSq (x 1) : ℝ) : ℂ) := by
        have hu : star u * u = (Complex.normSq u : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        have hx1 : star (x 1) * x 1 = (Complex.normSq (x 1) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        push_cast
        rw [← hu, ← hx1]
        simp only [u, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [hcsq, Complex.zero_le_real]
      have h1 : 0 ≤ (545 / 1521 : ℝ) * Complex.normSq u :=
        mul_nonneg (by norm_num) (Complex.normSq_nonneg u)
      have h2 : 0 ≤ (13520 / (1521 * 545) : ℝ) * Complex.normSq (x 1) :=
        mul_nonneg (by norm_num) (Complex.normSq_nonneg (x 1))
      linarith
    exact ⟨hpsd, htr⟩
  -- Since ρ = noisyTargetState (1/5) v (pureProj vPerp), apply shadow_distillation_exponential_suppression!
  have hρ_eq : ρ = noisyTargetState (1 / 5 : ℝ) v (pureProj vPerp) := by
    simp only [ρ, noisyTargetState]; norm_num
  have hZ_herm : Z.IsHermitian := by ext r c; fin_cases r <;> fin_cases c <;> simp [Z]
  have hZ_bound : ∀ w : Fin 2 → ℂ, |(braKetOp w Z w).re| ≤ 1 * (ketInner w w).re := by
    intro w
    have hre : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      have hc : star z * z = (Complex.normSq z : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hc]; simp
    have h1 : (braKetOp w Z w).re = Complex.normSq (w 0) - Complex.normSq (w 1) := by
      simp only [braKetOp, Fin.sum_univ_two, Z, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, mul_neg, Complex.add_re, hre]
      rw [neg_mul, Complex.neg_re, hre]; ring
    have h2 : (ketInner w w).re = Complex.normSq (w 0) + Complex.normSq (w 1) := by
      simp only [ketInner, Fin.sum_univ_two, Complex.add_re, hre]
    rw [h1, h2, one_mul, abs_le]
    have n0 := Complex.normSq_nonneg (w 0)
    have n1 := Complex.normSq_nonneg (w 1)
    constructor <;> linarith
  have hvp_dens : IsDensityOperator (pureProj vPerp) := by
    refine ⟨?_, by rw [pureProj_trace, hvp]⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨pureProj_isHermitian vPerp, fun x => ?_⟩
    have hq : star x ⬝ᵥ (pureProj vPerp *ᵥ x) = star (ketInner vPerp x) * ketInner vPerp x := by
      simp only [dotProduct, Matrix.mulVec, pureProj, ketBra, Matrix.of_apply, ketInner,
        Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    rw [hq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.zero_le_real]
    exact Complex.normSq_nonneg _
  have hlim := (shadow_distillation_exponential_suppression
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
    hv hvp_dens horth hZ_herm hZ_bound).2.2 (by norm_num : (1 / 5 : ℝ) < 1 / 2)
  have hvZ : (braKetOp v Z v).re = (119 / 169 : ℝ) := by
    simp only [braKetOp, Fin.sum_univ_two, Z, v, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.star_def, Complex.conj_ofReal]
    norm_num
  have h0Z : (braKetOp (![1, 0] : Fin 2 → ℂ) Z ![1, 0]).re = 1 := by
    simp [braKetOp, Z, Fin.sum_univ_two]
  rw [← hρ_eq, hvZ] at hlim
  exact ⟨hdecomp, hρ_err_dens, hlim, by rw [h0Z]; norm_num⟩

/-! ## Section 3: Section VII Eq. (35) H₂ 2×2 NOQE Generalized Eigenproblem (`c005`) -/

/-- Section VII Eq. (35): For any 2×2 Hermitian NOQE system `H = [[h11, h12], [h12*, h22]]` and
overlap matrix `S = [[1, s12], [s12*, 1]]` with `|s12|² < 1`:
1. `S` is strictly positive definite (`det S = 1 - |s12|² > 0` and `c† S c > 0` for all `c ≠ 0`);
2. The secular determinant `det(H - E S) = 0` is the exact real quadratic
   `(1 - |s12|²) E² - (h11 + h22 - 2 Re(h12 s12*)) E + (h11 h22 - |h12|²) = 0`. -/
theorem h2_two_by_two_generalized_eigenproblem (h11 h22 : ℝ) (h12 s12 : ℂ)
    (hs : Complex.normSq s12 < 1) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![(h11 : ℂ), h12; star h12, (h22 : ℂ)]
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, s12; star s12, 1]
    H.IsHermitian ∧
    S.IsHermitian ∧
    S.det = ((1 - Complex.normSq s12 : ℝ) : ℂ) ∧
    (0 < (S.det).re) ∧
    (∀ c : Fin 2 → ℂ, c ≠ 0 → 0 < (braKetOp c S c).re) ∧
    (∀ E : ℝ,
      (H - (E : ℂ) • S).det =
        (((1 - Complex.normSq s12) * E ^ 2 -
          (h11 + h22 - 2 * (h12 * star s12).re) * E +
          (h11 * h22 - Complex.normSq h12) : ℝ) : ℂ)) := by
  dsimp only
  have hSdet : (!![(1 : ℂ), s12; star s12, 1]).det = ((1 - Complex.normSq s12 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, Complex.star_def, Complex.mul_conj]
    push_cast; ring
  refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp,
    by ext r c; fin_cases r <;> fin_cases c <;> simp,
    hSdet, by rw [hSdet]; simp; linarith, ?_, ?_⟩
  · intro c hc
    have hre_norm : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      have h : star z * z = (Complex.normSq z : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [h]; simp
    -- Complete the square: c† S c = |c0 + s12 c1|^2 + (1 - |s12|^2)|c1|^2
    let u : ℂ := c 0 + s12 * c 1
    have hquad : braKetOp c (!![(1 : ℂ), s12; star s12, 1]) c =
        ((Complex.normSq u + (1 - Complex.normSq s12) * Complex.normSq (c 1) : ℝ) : ℂ) := by
      have hu : star u * u = (Complex.normSq u : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hc1 : star (c 1) * c 1 = (Complex.normSq (c 1) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hs12 : star s12 * s12 = (Complex.normSq s12 : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      push_cast
      rw [← hu, ← hc1, ← hs12]
      simp only [braKetOp, Fin.sum_univ_two, u, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_add, star_mul']
      ring
    rw [hquad, Complex.ofReal_re]
    by_cases hc1 : c 1 = 0
    · have hc0 : c 0 ≠ 0 := by
        intro h0
        apply hc; ext i; fin_cases i <;> assumption
      have hu0 : u = c 0 := by simp [u, hc1]
      rw [hu0, hc1, Complex.normSq_zero, mul_zero, add_zero]
      exact Complex.normSq_pos.mpr hc0
    · have h1 : 0 ≤ Complex.normSq u := Complex.normSq_nonneg u
      have h2 : 0 < (1 - Complex.normSq s12) * Complex.normSq (c 1) :=
        mul_pos (by linarith) (Complex.normSq_pos.mpr hc1)
      linarith
  · intro E
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hre2 : (2 * (h12 * star s12).re : ℂ) = h12 * star s12 + star h12 * s12 := by
      have h := Complex.add_conj (h12 * star s12)
      have hc : (starRingEnd ℂ) (h12 * star s12) = star h12 * s12 := by
        rw [map_mul, Complex.star_def, RingHomCompTriple.comp_apply]; simp
      rw [hc] at h
      push_cast at h
      exact h.symm
    have hnh : (Complex.normSq h12 : ℂ) = h12 * star h12 := by
      rw [Complex.star_def, Complex.mul_conj]
    have hns : (Complex.normSq s12 : ℂ) = s12 * star s12 := by
      rw [Complex.star_def, Complex.mul_conj]
    push_cast
    rw [hre2, hnh, hns]
    ring

end QatlibClassicalShadows.Papers.ShadowNOQE25.ShadowDistillationAndErrata
