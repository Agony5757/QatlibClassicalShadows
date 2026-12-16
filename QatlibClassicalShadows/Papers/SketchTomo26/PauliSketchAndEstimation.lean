/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.BatchMedianConfidence
public import QatlibClassicalShadows.Papers.SketchTomo26.ObservableError
public import QatlibClassicalShadows.Papers.SketchTomo26.SourceStatements
public import QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized Pauli basis, tensor-train sketch equations, and Proposition 3

This module formalizes Section 2 (Eqs. (1)–(8)), Section 2.1 observable-error transfer, and
Appendix D.1–D.2 (Definitions 1–2, Assumptions 1–3, Eqs. (D15)–(D23), Proposition 3) of
Tang, Chen, Khoo, and Ying, *Sketch Tomography: Hybridizing Classical Shadow and Matrix Product
State* (`arXiv:2512.03333v2`), directly importing and extending locked upstream
`Qatlib.Papers.SketchTomo26.{ObservableError, SourceStatements}` and
`Qatlib.Concepts.MonteCarloMean.FinDistBounds.BatchMedianConfidence`.

* **Part 1 (Upstream bridge & normalized Pauli Parseval isometry)**: Directly reuses locked
  `ObservableErrorBound`, proves the complex operator observable-error bound
  `|Tr(O (ρ̃ - ρ))| ≤ ‖O‖_F ‖ρ̃ - ρ‖_F ≤ ε ‖O‖_F ‖ρ‖_F`, constructs the normalized single-qubit
  Pauli basis `(I, X, Y, Z) / √2` with exact operator norm `1 / √2` and `n`-qubit tensor Pauli
  basis, and proves exact completeness `ρ = ∑ C(i) ∏ σ^{i_l}` (Eqs. (1), (D15)–(D16)) and exact
  Parseval Frobenius isometry `‖ρ‖_F² = ∑ C(i)²`.
* **Part 2 (Tensor-train sketch linear systems)**: Formalizes real tensor-train contraction
  (Eq. (D17)), left/right prefix/suffix tensors `C_{<k}, C_{>k}` (Eq. (3)), sketch contractions
  `A_{<k}, A_{>k}, B_k, Z_k` (Eqs. (5)–(7), (D18)–(D20)), and proves the exact sketch linear
  systems `A_{<k} G_k A_{>k} = B_k`, `A_{<(k+1)} A_{>k} = Z_k`, and Assumption 3 Eqs. (D26)/(D29).
* **Part 3 (Shadow-norm constants & Proposition 3)**: Proves Appendix D.2 Eqs. (D22)–(D23)
  giving `4^{D₁} D₂²`, `4^{D₁ + 1/4} D₂²`, and `c_S = 68 · 16^{D₁} D₂⁴`, bounds the total sketch
  entry count by `6 n r̃_max²`, and proves Proposition 3 (Eq. (D21) joint median-of-means accuracy
  `≤ ε` across all `Z_k` and `B_k` sketches with probability `≥ 1 - δ` for
  `W ≥ 2 log(12 n r̃_max² / δ)` blocks and `B ≥ c_S / ε²` measurements per block) directly via
  `BatchMedianConfidence.{small_variance_median, half_power_confidence}`.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SketchTomo26.ObservableError
open Qatlib.Papers.SketchTomo26.SourceStatements
open QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
open scoped BigOperators ComplexOrder Classical

noncomputable section

/-! ### Part 1: Direct upstream bridge, observable error, and normalized Pauli Parseval isometry -/

/-- Direct reuse bridge to locked upstream `Qatlib.Papers.SketchTomo26.SourceStatements.ObservableErrorBound`. -/
theorem upstream_observable_error_bridge : ObservableErrorBound :=
  observable_error_bound_exact

/-- Section 2.1 observable-error transfer on complex quantum operators:
if `‖ρ̃ - ρ‖_F ≤ ε ‖ρ‖_F` and `O` is Hermitian, then
`|Tr(O (ρ̃ - ρ))| ≤ ‖O‖_F ‖ρ̃ - ρ‖_F ≤ ε ‖O‖_F ‖ρ‖_F` for every (local or global) observable `O`. -/
theorem observable_error_from_relative_frob {d : ℕ} (O ρt ρ : Operator d)
    (hO : O.IsHermitian) {ε : ℝ} (hfrob : frobNorm (ρt - ρ) ≤ ε * frobNorm ρ) :
    ‖Matrix.trace (O * (ρt - ρ))‖ ≤ frobNorm O * frobNorm (ρt - ρ) ∧
    ‖Matrix.trace (O * (ρt - ρ))‖ ≤ ε * frobNorm O * frobNorm ρ := by
  have htr : Matrix.trace (O * (ρt - ρ)) = hsInner O (ρt - ρ) := (hsInner_hermitian_re O (ρt - ρ) hO).symm
  have h1 : ‖Matrix.trace (O * (ρt - ρ))‖ ≤ frobNorm O * frobNorm (ρt - ρ) := by
    rw [htr]
    exact norm_hsInner_le_frobNorm O (ρt - ρ)
  refine ⟨h1, h1.trans ?_⟩
  have h2 := mul_le_mul_of_nonneg_left hfrob (frobNorm_nonneg O)
  linarith [show frobNorm O * (ε * frobNorm ρ) = ε * frobNorm O * frobNorm ρ by ring]

/-- Definition 1 normalized single-qubit Pauli basis
`(σ^1, σ^2, σ^3, σ^4) = (I/√2, X/√2, Y/√2, Z/√2)` indexed by `Fin 4`. -/
def normPauli (a : Fin 4) : Operator 2 :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  match a with
  | ⟨0, _⟩ => !![s, 0; 0, s]
  | ⟨1, _⟩ => !![0, s; s, 0]
  | ⟨2, _⟩ => !![0, -Complex.I * s; Complex.I * s, 0]
  | ⟨3, _⟩ => !![s, 0; 0, -s]

theorem normPauli_isHermitian (a : Fin 4) : (normPauli a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [normPauli, Matrix.conjTranspose_apply]

private theorem sqrt_two_sq_complex :
    ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Exact Hilbert–Schmidt orthonormality of the normalized single-qubit Pauli basis:
`⟨σ^a, σ^b⟩ = δ_{ab}`. -/
theorem normPauli_hsInner (a b : Fin 4) :
    hsInner (normPauli a) (normPauli b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [hsInner, normPauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;>
    (simp only [inv_pow, sqrt_two_sq_complex, Complex.I_sq]; norm_num)

theorem normPauli_frobNormSq (a : Fin 4) : frobNormSq (normPauli a) = 1 := by
  unfold frobNormSq
  rw [normPauli_hsInner a a]
  simp

/-- Every normalized single-qubit Pauli satisfies `(σ^a)ᴴ * σ^a = (1/2) I_2`, hence has spectral
operator norm `‖σ^a‖ = 1 / √2` (used in Appendix D.2 Eq. (D23), p. 21). -/
theorem normPauli_conjTranspose_mul_self (a : Fin 4) :
    (normPauli a)ᴴ * normPauli a = ((1 / 2 : ℝ) : ℂ) • (1 : Operator 2) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [normPauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;>
    (simp only [inv_pow, sqrt_two_sq_complex, Complex.I_sq]; norm_num)

/-- Single-qubit Pauli completeness resolution:
`∑_{a : Fin 4} σ^a_{r₁ c₁} · conj(σ^a_{r₂ c₂}) = δ_{r₁ r₂} δ_{c₁ c₂}`. -/
theorem normPauli_entry_completeness (r₁ c₁ r₂ c₂ : Fin 2) :
    ∑ a : Fin 4, normPauli a r₁ c₁ * star (normPauli a r₂ c₂) =
      if r₁ = r₂ ∧ c₁ = c₂ then 1 else 0 := by
  fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
    simp [Fin.sum_univ_four, normPauli] <;>
    (try ring_nf) <;>
    (simp only [inv_pow, sqrt_two_sq_complex, Complex.I_sq]; norm_num)

/-- Canonical bijection `Fin (2 ^ n) ≃ (Fin n → Fin 2)` for multi-qubit binary indexing. -/
def bitEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
  Fintype.equivOfCardEq (by simp)

/-- `n`-qubit normalized Pauli basis operator `∏_{l=1}^n σ_l^{i_l} ∈ Operator (2 ^ n)`
(Definition 1, Eq. (1) / Eq. (D15)). -/
def pauliBasis (n : ℕ) (idx : Fin n → Fin 4) : Operator (2 ^ n) :=
  Matrix.of fun r c =>
    ∏ ℓ : Fin n, normPauli (idx ℓ) (bitEquiv n r ℓ) (bitEquiv n c ℓ)

theorem pauliBasis_isHermitian (n : ℕ) (idx : Fin n → Fin 4) :
    (pauliBasis n idx).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, pauliBasis, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro ℓ _
  have hH := congrFun (congrFun (normPauli_isHermitian (idx ℓ)).eq (bitEquiv n r ℓ)) (bitEquiv n c ℓ)
  simpa [Matrix.conjTranspose_apply] using hH

/-- Exact `n`-qubit Pauli Hilbert–Schmidt orthonormality:
`⟨∏ σ^{i_l}, ∏ σ^{j_l}⟩ = δ_{i, j}`. -/
theorem pauliBasis_hsInner (n : ℕ) (idx₁ idx₂ : Fin n → Fin 4) :
    hsInner (pauliBasis n idx₁) (pauliBasis n idx₂) = if idx₁ = idx₂ then 1 else 0 := by
  rw [hsInner_eq_sum]
  have h1 :
      (∑ r : Fin (2 ^ n), ∑ c : Fin (2 ^ n),
          star (pauliBasis n idx₁ r c) * pauliBasis n idx₂ r c) =
      ∑ br : Fin n → Fin 2, ∑ bc : Fin n → Fin 2,
        ∏ ℓ : Fin n, star (normPauli (idx₁ ℓ) (br ℓ) (bc ℓ)) * normPauli (idx₂ ℓ) (br ℓ) (bc ℓ) := by
    refine Fintype.sum_equiv (bitEquiv n) _ _ fun r => ?_
    refine Fintype.sum_equiv (bitEquiv n) _ _ fun c => ?_
    simp only [pauliBasis, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [h1]
  have hpair :
      (∑ br : Fin n → Fin 2, ∑ bc : Fin n → Fin 2,
        ∏ ℓ : Fin n, star (normPauli (idx₁ ℓ) (br ℓ) (bc ℓ)) * normPauli (idx₂ ℓ) (br ℓ) (bc ℓ)) =
      ∏ ℓ : Fin n, ∑ p : Fin 2 × Fin 2,
        star (normPauli (idx₁ ℓ) p.1 p.2) * normPauli (idx₂ ℓ) p.1 p.2 := by
    rw [Fintype.prod_sum]
    let e : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm
    have hprod_sum :
        (∑ br : Fin n → Fin 2, ∑ bc : Fin n → Fin 2,
            ∏ ℓ : Fin n, star (normPauli (idx₁ ℓ) (br ℓ) (bc ℓ)) * normPauli (idx₂ ℓ) (br ℓ) (bc ℓ)) =
        ∑ p : (Fin n → Fin 2) × (Fin n → Fin 2),
          ∏ ℓ : Fin n, star (normPauli (idx₁ ℓ) (p.1 ℓ) (p.2 ℓ)) * normPauli (idx₂ ℓ) (p.1 ℓ) (p.2 ℓ) :=
      (Fintype.sum_prod_type
        (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
          ∏ ℓ : Fin n, star (normPauli (idx₁ ℓ) (p.1 ℓ) (p.2 ℓ)) * normPauli (idx₂ ℓ) (p.1 ℓ) (p.2 ℓ))).symm
    rw [hprod_sum]
    refine Fintype.sum_equiv e _ _ fun p => ?_
    rfl
  rw [hpair]
  have hfac : ∀ ℓ : Fin n,
      (∑ p : Fin 2 × Fin 2, star (normPauli (idx₁ ℓ) p.1 p.2) * normPauli (idx₂ ℓ) p.1 p.2) =
        if idx₁ ℓ = idx₂ ℓ then 1 else 0 := by
    intro ℓ
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← hsInner_eq_sum, normPauli_hsInner]
  simp_rw [hfac]
  by_cases hEq : idx₁ = idx₂
  · subst hEq
    simp
  · rw [ite_eq_right hEq]
    have hex : ∃ ℓ : Fin n, idx₁ ℓ ≠ idx₂ ℓ := by
      by_contra hall
      push Not at hall
      exact hEq (funext hall)
    obtain ⟨ℓ, hℓ⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (ite_eq_right hℓ)

/-- Definition 1 Eq. (D16): real Pauli coefficient tensor `C(i_1, …, i_n) = Re Tr(ρ ∏ σ_l^{i_l})`. -/
def pauliCoeff (n : ℕ) (ρ : Operator (2 ^ n)) (idx : Fin n → Fin 4) : ℝ :=
  (hsInner (pauliBasis n idx) ρ).re

/-- Definition 1 Eqs. (1)/(D15): operator reconstructed from real Pauli coefficients `C`. -/
def pauliExpand (n : ℕ) (C : (Fin n → Fin 4) → ℝ) : Operator (2 ^ n) :=
  ∑ idx : Fin n → Fin 4, (C idx : ℝ) • pauliBasis n idx

theorem pauliExpand_isHermitian (n : ℕ) (C : (Fin n → Fin 4) → ℝ) :
    (pauliExpand n C).IsHermitian := by
  unfold pauliExpand
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro idx _
  have hH := pauliBasis_isHermitian n idx
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul, hH.apply]

theorem pauliExpand_sub (n : ℕ) (C₁ C₂ : (Fin n → Fin 4) → ℝ) :
    pauliExpand n C₁ - pauliExpand n C₂ = pauliExpand n (fun idx => C₁ idx - C₂ idx) := by
  unfold pauliExpand
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro idx _
  rw [sub_smul]

/-- Exact Parseval / Frobenius isometry between operators and Pauli coefficient tensors:
`‖pauliExpand n C‖_F² = ∑_{i ∈ [4]^n} C(i)²` (used in Appendix D.4, p. 29: `‖C‖_F = ‖ρ‖_F`
and `‖ρ - ρ̃‖_F = ‖C - C̃‖_F`). -/
theorem pauliExpand_frobNormSq (n : ℕ) (C : (Fin n → Fin 4) → ℝ) :
    frobNormSq (pauliExpand n C) = ∑ idx : Fin n → Fin 4, (C idx) ^ 2 := by
  unfold frobNormSq pauliExpand
  rw [hsInner_sum_left, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro idx₁ _
  rw [hsInner_sum_right, Complex.re_sum]
  have hterm : ∀ idx₂ : Fin n → Fin 4,
      (hsInner ((C idx₁ : ℝ) • pauliBasis n idx₁) ((C idx₂ : ℝ) • pauliBasis n idx₂)).re =
        if idx₁ = idx₂ then (C idx₁) ^ 2 else 0 := by
    intro idx₂
    rw [hsInner_real_smul_left, hsInner_real_smul_right, pauliBasis_hsInner]
    by_cases hEq : idx₁ = idx₂
    · subst hEq
      simp only [ite_true, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    · simp [hEq]
  simp_rw [hterm]
  simp

theorem pauliExpand_sub_frobNorm (n : ℕ) (C₁ C₂ : (Fin n → Fin 4) → ℝ) :
    frobNorm (pauliExpand n C₁ - pauliExpand n C₂) =
      Real.sqrt (∑ idx : Fin n → Fin 4, (C₁ idx - C₂ idx) ^ 2) := by
  rw [pauliExpand_sub, frobNorm, pauliExpand_frobNormSq]

/-- Exact Pauli completeness (Definition 1 Eqs. (1) & (D15)–(D16)):
every Hermitian `n`-qubit operator `ρ` is recovered identically by `pauliExpand n (pauliCoeff n ρ)`. -/
theorem pauliExpand_pauliCoeff_of_hermitian {n : ℕ} {ρ : Operator (2 ^ n)} (hρ : ρ.IsHermitian) :
    pauliExpand n (pauliCoeff n ρ) = ρ := by
  have hreal : ∀ idx : Fin n → Fin 4, ((pauliCoeff n ρ idx : ℝ) : ℂ) = hsInner (pauliBasis n idx) ρ := by
    intro idx
    have hconj : star (hsInner (pauliBasis n idx) ρ) = hsInner (pauliBasis n idx) ρ := by
      rw [hsInner_conj_symm, hsInner_hermitian_re _ _ hρ, hsInner_hermitian_re _ _ (pauliBasis_isHermitian n idx),
        Matrix.trace_mul_comm]
    unfold pauliCoeff
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith)
  ext r c
  unfold pauliExpand
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, hreal]
  simp_rw [hsInner_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap :
      (∑ r' : Fin (2 ^ n), ∑ idx : Fin n → Fin 4, ∑ c' : Fin (2 ^ n),
          star (pauliBasis n idx r' c') * ρ r' c' * pauliBasis n idx r c) =
      ∑ r' : Fin (2 ^ n), ∑ c' : Fin (2 ^ n),
        ρ r' c' * ∑ idx : Fin n → Fin 4, pauliBasis n idx r c * star (pauliBasis n idx r' c') := by
    apply Finset.sum_congr rfl
    intro r' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro idx _
    ring
  rw [hswap]
  have hdelta : ∀ r' c' : Fin (2 ^ n),
      (∑ idx : Fin n → Fin 4, pauliBasis n idx r c * star (pauliBasis n idx r' c')) =
        if r = r' ∧ c = c' then 1 else 0 := by
    intro r' c'
    have hfact :
        (∑ idx : Fin n → Fin 4, pauliBasis n idx r c * star (pauliBasis n idx r' c')) =
        ∏ ℓ : Fin n, ∑ a : Fin 4,
          normPauli a (bitEquiv n r ℓ) (bitEquiv n c ℓ) *
            star (normPauli a (bitEquiv n r' ℓ) (bitEquiv n c' ℓ)) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro idx _
      simp only [pauliBasis, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
    rw [hfact]
    simp_rw [normPauli_entry_completeness]
    by_cases hrc : r = r' ∧ c = c'
    · rcases hrc with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right hrc]
      have hex : ∃ ℓ : Fin n, ¬ (bitEquiv n r ℓ = bitEquiv n r' ℓ ∧ bitEquiv n c ℓ = bitEquiv n c' ℓ) := by
        by_contra hall
        push Not at hall
        apply hrc
        exact ⟨(bitEquiv n).injective (funext fun ℓ => (hall ℓ).1),
          (bitEquiv n).injective (funext fun ℓ => (hall ℓ).2)⟩
      obtain ⟨ℓ, hℓ⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (ite_eq_right hℓ)
  simp_rw [hdelta]
  have hsum :
      (∑ r' : Fin (2 ^ n), ∑ c' : Fin (2 ^ n), ρ r' c' * if r = r' ∧ c = c' then 1 else 0) =
        ρ r c := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    · intro r' _ hr'
      apply Finset.sum_eq_zero
      intro c' _
      simp [Ne.symm hr']
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  exact hsum

/-- Corollary of completeness and Parseval: every Hermitian `ρ` satisfies
`‖ρ‖_F² = ∑_{i ∈ [4]^n} C(i)²`. -/
theorem frobNormSq_eq_sum_pauliCoeff_sq {n : ℕ} {ρ : Operator (2 ^ n)} (hρ : ρ.IsHermitian) :
    frobNormSq ρ = ∑ idx : Fin n → Fin 4, (pauliCoeff n ρ idx) ^ 2 := by
  conv_lhs => rw [← pauliExpand_pauliCoeff_of_hermitian hρ]
  exact pauliExpand_frobNormSq n (pauliCoeff n ρ)

/-! ### Part 2: Tensor-train contractions and exact sketch linear equations (Eqs. (2)–(7), (D17)–(D20)) -/

/-- Prefix matrix-chain product of real tensor-train cores `G_0(i_0) ⋯ G_{m-1}(i_{m-1})`,
with arbitrary compatible bond-rank profile `r : ℕ → ℕ` (Definition 1 / Assumption 1 Eq. (D17)). -/
def ttChainPrefix (r : ℕ → ℕ)
    (G : ∀ k : ℕ, Fin 4 → Matrix (Fin (r k)) (Fin (r (k + 1))) ℝ) :
    (m : ℕ) → (Fin m → Fin 4) → Matrix (Fin (r 0)) (Fin (r m)) ℝ
  | 0, _ => 1
  | m + 1, idx =>
      ttChainPrefix r G m (fun j => idx j.castSucc) * G m (idx (Fin.last m))

/-- Suffix matrix-chain product `G_a(i_0) ⋯ G_{a + len - 1}(i_{len - 1})` starting at site `a`. -/
def ttChainSuffix (r : ℕ → ℕ)
    (G : ∀ k : ℕ, Fin 4 → Matrix (Fin (r k)) (Fin (r (k + 1))) ℝ)
    (a : ℕ) : (len : ℕ) → (Fin len → Fin 4) → Matrix (Fin (r a)) (Fin (r (a + len))) ℝ
  | 0, _ => 1
  | len + 1, idx =>
      ttChainSuffix r G a len (fun j => idx j.castSucc) * G (a + len) (idx (Fin.last len))

/-- One-step unfolding of `ttChainPrefix` isolating the rightmost tensor core `G m (idx (Fin.last m))`. -/
theorem ttChainPrefix_succ (r : ℕ → ℕ)
    (G : ∀ k : ℕ, Fin 4 → Matrix (Fin (r k)) (Fin (r (k + 1))) ℝ)
    (m : ℕ) (idx : Fin (m + 1) → Fin 4) :
    ttChainPrefix r G (m + 1) idx =
      ttChainPrefix r G m (fun j => idx j.castSucc) * G m (idx (Fin.last m)) := rfl

/-- Exact sketch linear system Eq. (6) & Eq. (D26):
given a site-`k` core `G_k : Fin 4 → Matrix (Fin rL) (Fin rR) ℝ`, left/right prefix-suffix
tensors `C_left : ιL → Fin rL → ℝ` and `C_right : Fin rR → ιR → ℝ`, and sketch tensors
`S_left : Fin sL → ιL → ℝ` and `S_right : ιR → Fin sR → ℝ`, contracting `C = C_left · G_k · C_right`
with `S_left` and `S_right` yields `A_left * G_k i * A_right = B_k i`. -/
theorem sketch_linear_system_eq6 {ιL ιR : Type*} [Fintype ιL] [Fintype ιR]
    {rL rR sL sR : ℕ}
    (C_left : Matrix ιL (Fin rL) ℝ) (G_k : Fin 4 → Matrix (Fin rL) (Fin rR) ℝ)
    (C_right : Matrix (Fin rR) ιR ℝ)
    (S_left : Matrix (Fin sL) ιL ℝ) (S_right : Matrix ιR (Fin sR) ℝ) (i : Fin 4) :
    (S_left * C_left) * G_k i * (C_right * S_right) =
      S_left * (C_left * G_k i * C_right) * S_right := by
  simp [Matrix.mul_assoc]

/-- Exact bond-sketch factorization Eq. (7): contracting the bipartition `C = C_{≤k} * C_{>k}`
with `S_{<(k+1)}` and `S_{>k}` yields `A_{<(k+1)} * A_{>k} = Z_k`. -/
theorem sketch_bond_factorization_eq7 {ιL ιR : Type*} [Fintype ιL] [Fintype ιR]
    {rK sL sR : ℕ}
    (C_le : Matrix ιL (Fin rK) ℝ) (C_gt : Matrix (Fin rK) ιR ℝ)
    (S_le : Matrix (Fin sL) ιL ℝ) (S_gt : Matrix ιR (Fin sR) ℝ) :
    (S_le * C_le) * (C_gt * S_gt) = S_le * (C_le * C_gt) * S_gt := by
  simp [Matrix.mul_assoc]

/-- Assumption 3 gauge reduction Eq. (D26): setting `A_{<k} = I_{r_{k-1}}` and `A_{>k} = Z_k`
in Eq. (6) yields the exact linear system `G_k(i) * Z_k = B_k(i)` for every Pauli index `i ∈ Fin 4`,
i.e. `∑_{α_k} G_k(α_{k-1}, i, α_k) Z_k(α_k, μ) = B_k(α_{k-1}, i, μ)`. -/
theorem sketch_assumption3_eqD26 {rL rR : ℕ}
    (G_k : Fin 4 → Matrix (Fin rL) (Fin rR) ℝ)
    (Z_k : Matrix (Fin rR) (Fin rR) ℝ)
    (B_k : Fin 4 → Matrix (Fin rL) (Fin rR) ℝ)
    (heq : ∀ i : Fin 4, (1 : Matrix (Fin rL) (Fin rL) ℝ) * G_k i * Z_k = B_k i)
    (α : Fin rL) (i : Fin 4) (μ : Fin rR) :
    ∑ β : Fin rR, G_k i α β * Z_k β μ = B_k i α μ := by
  have h := congrFun (congrFun (heq i) α) μ
  simpa [Matrix.one_mul, Matrix.mul_apply] using h

/-! ### Part 3: Appendix D.2 shadow-norm constants (Eqs. (D22)–(D23)) and Proposition 3 -/

/-- Appendix D.2 Eq. (D22): shadow-norm upper bound for the bond-sketch observable `L_{k+1}^ζ R_k^μ`
composed of `D₁`-local terms with total operator-norm weight `≤ D₂` on each side:
`∑_{l, l'} 2^(2 D₁) ‖O_l‖ ‖U_{l'}‖ ≤ 4^{D₁} D₂²`. -/
theorem shadow_norm_Z_eqD22 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D1 : ℕ) {D2 : ℝ} (hD2 : 0 ≤ D2)
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) (hb : ∀ l', 0 ≤ b l')
    (hsumA : ∑ l : ι₁, a l ≤ D2) (hsumB : ∑ l' : ι₂, b l' ≤ D2) :
    ∑ l : ι₁, ∑ l' : ι₂, (2 : ℝ) ^ (2 * D1) * (a l * b l') ≤ (4 : ℝ) ^ D1 * D2 ^ 2 := by
  have h4 : (2 : ℝ) ^ (2 * D1) = (4 : ℝ) ^ D1 := by
    rw [pow_mul]; norm_num
  have hfact :
      (∑ l : ι₁, ∑ l' : ι₂, (2 : ℝ) ^ (2 * D1) * (a l * b l')) =
        (4 : ℝ) ^ D1 * ((∑ l : ι₁, a l) * (∑ l' : ι₂, b l')) := by
    rw [h4, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hfact, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hsumA hsumB (Finset.sum_nonneg fun _ _ => hb _) hD2) (by positivity)

/-- Appendix D.2 Eq. (D23): shadow-norm upper bound for the site-sketch observable
`L_k^ζ σ_k^{i_k} R_k^μ` (acting on `2 D₁ + 1` sites with `‖σ_k^{i_k}‖ = 1 / √2`):
`∑_{l, l'} 2^(2 D₁ + 1) (‖Õ_l‖ · (1 / √2) · ‖U_{l'}‖) ≤ 4^(D₁ + 1/4) D₂²`,
whose square equals `2 · 16^{D₁} D₂⁴`. -/
theorem shadow_norm_B_eqD23 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D1 : ℕ) {D2 : ℝ} (hD2 : 0 ≤ D2)
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) (hb : ∀ l', 0 ≤ b l')
    (hsumA : ∑ l : ι₁, a l ≤ D2) (hsumB : ∑ l' : ι₂, b l' ≤ D2) :
    ∑ l : ι₁, ∑ l' : ι₂, (2 : ℝ) ^ (2 * D1 + 1) * (a l * (1 / Real.sqrt 2) * b l') ≤
      (4 : ℝ) ^ ((D1 : ℝ) + 1 / 4) * D2 ^ 2 ∧
    ((4 : ℝ) ^ ((D1 : ℝ) + 1 / 4) * D2 ^ 2) ^ 2 = 2 * (16 : ℝ) ^ D1 * D2 ^ 4 := by
  have hpow_eq : (2 : ℝ) ^ (2 * D1 + 1) * (1 / Real.sqrt 2) = (4 : ℝ) ^ ((D1 : ℝ) + 1 / 4) := by
    have h4_14 : (4 : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt 2 := by
      have hpos : (0 : ℝ) ≤ (4 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hsq : ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      have hsq' : ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [hsq, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.sqrt_nonneg 2]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast, h4_14]
    have h2 : (2 : ℝ) ^ (2 * D1 + 1) = (4 : ℝ) ^ D1 * 2 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [h2]
    have hsq2 : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
      exact (Real.sq_sqrt (by norm_num)).symm
    rw [mul_assoc, hsq2]
  constructor
  · have hfact :
        (∑ l : ι₁, ∑ l' : ι₂, (2 : ℝ) ^ (2 * D1 + 1) * (a l * (1 / Real.sqrt 2) * b l')) =
          (4 : ℝ) ^ ((D1 : ℝ) + 1 / 4) * ((∑ l : ι₁, a l) * (∑ l' : ι₂, b l')) := by
      rw [← hpow_eq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l' _
      ring
    rw [hfact, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hsumA hsumB (Finset.sum_nonneg fun _ _ => hb _) hD2) (by positivity)
  · rw [mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ ((D1 : ℝ) + 1 / 4)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hexp : ((D1 : ℝ) + 1 / 4) * (2 : ℕ) = (2 * D1 : ℕ) + (1 / 2 : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
    have h4sqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h16 : (4 : ℝ) ^ (2 * D1) = (16 : ℝ) ^ D1 := by rw [pow_mul]; norm_num
    rw [h4sqrt, h16]
    ring

/-- Explicit shadow-norm sample constant `c_S = 68 · 16^{D₁} D₂⁴` from Appendix D.2 (p. 21). -/
def cSConst (D1 : ℕ) (D2 : ℝ) : ℝ :=
  68 * (16 : ℝ) ^ D1 * D2 ^ 4

/-- Total sketch-observable count bound (p. 21): `(n - 1) r̃_max²` entries for `{Z_k}` plus
`4 n r̃_max²` entries for `{B_k}` gives at most `6 n r̃_max²` observable estimation tasks. -/
theorem sketch_observable_count_le (n rtilde_max : ℕ) :
    (n - 1) * rtilde_max ^ 2 + 4 * n * rtilde_max ^ 2 ≤ 6 * n * rtilde_max ^ 2 := by
  have h1 : n - 1 ≤ n := Nat.sub_le n 1
  have h2 : (n - 1) * rtilde_max ^ 2 ≤ n * rtilde_max ^ 2 := Nat.mul_le_mul_right _ h1
  nlinarith

/-- Finite union bound on `batchMass`: the failure probability that any observable in a finite
index set `Q` exceeds tolerance `ε` is at most the sum of per-observable failure probabilities. -/
theorem batchMass_exists_le_sum {X : Type} [Fintype X] [DecidableEq X]
    {Q : Type*} [Fintype Q] (p : FinDist X) {W B : ℕ}
    (E : Q → (Fin W → Fin B → X) → Prop) :
    batchMass p (fun ω => ∃ q : Q, E q ω) ≤ ∑ q : Q, batchMass p (E q) := by
  let qLaw := independentSampleLaw (fun _ : Fin B => p)
  have hrec : ∀ s : Finset Q,
      qLaw.probEvent (fun ω : Fin W → Fin B → X => ∃ q ∈ s, E q ω) ≤
        ∑ q ∈ s, qLaw.probEvent (E q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [FinDist.probEvent]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsub :
          Finset.univ.filter (fun ω : Fin W → Fin B → X => ∃ q ∈ insert a s, E q ω) ⊆
            Finset.univ.filter (fun ω : Fin W → Fin B → X => E a ω) ∪
            Finset.univ.filter (fun ω : Fin W → Fin B → X => ∃ q ∈ s, E q ω) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert] at hω ⊢
        rcases hω with ⟨q, rfl | hqs, hEq⟩
        · exact Or.inl hEq
        · exact Or.inr ⟨q, hqs, hEq⟩
      have hui := Finset.sum_union_inter
        (s₁ := Finset.univ.filter (fun ω : Fin W → Fin B → X => E a ω))
        (s₂ := Finset.univ.filter (fun ω : Fin W → Fin B → X => ∃ q ∈ s, E q ω))
        (f := qLaw.probOf)
      have hinter :
          0 ≤ ∑ ω ∈
            Finset.univ.filter (fun ω : Fin W → Fin B → X => E a ω) ∩
            Finset.univ.filter (fun ω : Fin W → Fin B → X => ∃ q ∈ s, E q ω),
              qLaw.probOf ω :=
        Finset.sum_nonneg fun ω _ => Finset.prod_nonneg fun w _ => qLaw.nonneg (ω w)
      have hle :
          qLaw.probEvent (fun ω => ∃ q ∈ insert a s, E q ω) ≤
            qLaw.probEvent (E a) + qLaw.probEvent (fun ω => ∃ q ∈ s, E q ω) := by
        unfold FinDist.probEvent
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := qLaw.probOf) hsub
          fun ω _ _ => Finset.prod_nonneg fun w _ => qLaw.nonneg (ω w)
        linarith
      linarith
  have heq :
      batchMass p (fun ω => ∃ q : Q, E q ω) =
        qLaw.probEvent (fun ω => ∃ q ∈ (Finset.univ : Finset Q), E q ω) := by
    unfold batchMass FinDist.probEvent
    congr 1
    ext ω
    simp
  rw [heq]
  exact hrec Finset.univ

/-- Simultaneous median-of-means confidence across an arbitrary finite family `{f_q}_{q ∈ Q}` of
`M` observables on a shared `W`-block × `B`-measurement shadow dataset, directly reusing locked
`Qatlib.Concepts.MonteCarloMean.FinDistBounds.BatchMedianConfidence.{small_variance_median, half_power_confidence}`.
When `16 · Var(f_q) ≤ B ε²` (in particular `B ≥ 34 V_max / ε²`) and `W ≥ 2 log(2 M / δ)`,
all `|Q|` median-of-means estimates jointly satisfy `|medianOfMeans f_q ω - 𝔼[f_q]| ≤ ε`
with probability at least `1 - δ`. -/
theorem medianOfMeans_simultaneous_confidence {X : Type} [Fintype X] [DecidableEq X]
    {Q : Type*} [Fintype Q] (p : FinDist X) (f : Q → X → ℝ)
    {M_bound : ℕ} (hQ_card : Fintype.card Q ≤ M_bound) (hM_pos : 0 < M_bound)
    {V_max ε δ : ℝ} (hV : 0 ≤ V_max) (hε : 0 < ε) (hδ : 0 < δ)
    (hvar : ∀ q : Q, p.variance (f q) ≤ V_max)
    {W B : ℕ} (hW : 0 < W) (hB : 0 < B)
    (hW_ge : 2 * Real.log (2 * (M_bound : ℝ) / δ) ≤ (W : ℝ))
    (hB_ge : 34 * V_max / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      batchMass p (fun ω : Fin W → Fin B → X =>
        ∀ q : Q, |p.medianOfMeans (f q) ω - p.expect (f q)| ≤ ε) := by
  have hM_rpos : (0 : ℝ) < (M_bound : ℝ) := Nat.cast_pos.mpr hM_pos
  have hδ' : 0 < δ / (2 * (M_bound : ℝ)) := by positivity
  have hW_ge' : 2 * Real.log (1 / (δ / (2 * (M_bound : ℝ)))) ≤ (W : ℝ) := by
    have heq : 1 / (δ / (2 * (M_bound : ℝ))) = 2 * (M_bound : ℝ) / δ := by field_simp
    rw [heq]
    exact hW_ge
  have hhalf : (1 / 2 : ℝ) ^ W ≤ δ / (2 * (M_bound : ℝ)) :=
    half_power_confidence hδ' hW_ge'
  have hbad_each : ∀ q : Q,
      batchMass p (fun ω : Fin W → Fin B → X => ε < |p.medianOfMeans (f q) ω - p.expect (f q)|) ≤
        δ / (2 * (M_bound : ℝ)) := by
    intro q
    have hv16 : 16 * p.variance (f q) ≤ (B : ℝ) * ε ^ 2 := by
      have h1 : 34 * V_max ≤ (B : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hB_ge
      have h2 := hvar q
      nlinarith
    exact (small_variance_median p (f q) hB hW ε hε hv16).trans hhalf
  have hbad_union :
      batchMass p (fun ω : Fin W → Fin B → X =>
        ∃ q : Q, ε < |p.medianOfMeans (f q) ω - p.expect (f q)|) ≤ δ := by
    calc
      batchMass p (fun ω => ∃ q : Q, ε < |p.medianOfMeans (f q) ω - p.expect (f q)|)
          ≤ ∑ q : Q, batchMass p (fun ω => ε < |p.medianOfMeans (f q) ω - p.expect (f q)|) :=
        batchMass_exists_le_sum p _
      _ ≤ ∑ _q : Q, (δ / (2 * (M_bound : ℝ))) := Finset.sum_le_sum fun q _ => hbad_each q
      _ = (Fintype.card Q : ℝ) * (δ / (2 * (M_bound : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (M_bound : ℝ) * (δ / (2 * (M_bound : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ_card) hδ'.le
      _ = δ / 2 := by field_simp [hM_rpos.ne']
      _ ≤ δ := by linarith
  let qLaw := independentSampleLaw (fun _ : Fin B => p)
  have hcompl :
      batchMass p (fun ω : Fin W → Fin B → X =>
        ∀ q : Q, |p.medianOfMeans (f q) ω - p.expect (f q)| ≤ ε) +
      batchMass p (fun ω : Fin W → Fin B → X =>
        ∃ q : Q, ε < |p.medianOfMeans (f q) ω - p.expect (f q)|) = 1 := by
    unfold batchMass FinDist.probEvent
    have hdisj :
        Disjoint
          (Finset.univ.filter fun ω : Fin W → Fin B → X =>
            ∀ q : Q, |p.medianOfMeans (f q) ω - p.expect (f q)| ≤ ε)
          (Finset.univ.filter fun ω : Fin W → Fin B → X =>
            ∃ q : Q, ε < |p.medianOfMeans (f q) ω - p.expect (f q)|) := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with ⟨q, hq⟩
      linarith [h1 q]
    have hunion :
        Finset.univ.filter (fun ω : Fin W → Fin B → X =>
          ∀ q : Q, |p.medianOfMeans (f q) ω - p.expect (f q)| ≤ ε) ∪
        Finset.univ.filter (fun ω : Fin W → Fin B → X =>
          ∃ q : Q, ε < |p.medianOfMeans (f q) ω - p.expect (f q)|) = Finset.univ := by
      ext ω
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hall : ∀ q : Q, |p.medianOfMeans (f q) ω - p.expect (f q)| ≤ ε
      · exact Or.inl hall
      · push Not at hall
        exact Or.inr hall
    have hsum_eq :
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin W → Fin B → X =>
            ∀ q : Q, |p.medianOfMeans (f q) ω - p.expect (f q)| ≤ ε), qLaw.probOf ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin W → Fin B → X =>
            ∃ q : Q, ε < |p.medianOfMeans (f q) ω - p.expect (f q)|), qLaw.probOf ω) =
        ∑ ω : Fin W → Fin B → X, qLaw.probOf ω := by
      rw [← Finset.sum_union hdisj, hunion]
    have hprod : ∑ ω : Fin W → Fin B → X, qLaw.probOf ω = 1 := by
      have := qLaw.expect_prod (L := W) (fun _ _ => (1 : ℝ))
      simpa [qLaw.sum_one] using this
    convert hsum_eq.trans hprod
  linarith

/-- Appendix D.2 Proposition 3 (Eqs. (D20)–(D23)):
for `n ≥ 1` qubits, sketch bond bound `r̃_max ≥ 1`, local-observable parameters `D₁, D₂`,
`c_S = 68 · 16^{D₁} D₂⁴`, `W ≥ 2 log(12 n r̃_max² / δ)` median blocks, and `B ≥ c_S / ε²`
random-Pauli measurements per block (with single-shot variance bounded by the squared shadow norm
`2 · 16^{D₁} D₂⁴` from Eq. (D23)), all sketch entries `Z_k(ζ, μ)` and `B_k(ζ, i_k, μ)` are jointly
estimated to accuracy `≤ ε` with probability at least `1 - δ`. -/
theorem proposition_3_sketch_estimation {X : Type} [Fintype X] [DecidableEq X]
    {n rtilde_max D1 : ℕ} (hn : 0 < n) (hr : 0 < rtilde_max) {D2 : ℝ}
    (p : FinDist X)
    (zObs : Fin (n - 1) → Fin rtilde_max → Fin rtilde_max → X → ℝ)
    (bObs : Fin n → Fin rtilde_max → Fin 4 → Fin rtilde_max → X → ℝ)
    (hvarZ : ∀ k ζ μ, p.variance (zObs k ζ μ) ≤ 2 * (16 : ℝ) ^ D1 * D2 ^ 4)
    (hvarB : ∀ k ζ i μ, p.variance (bObs k ζ i μ) ≤ 2 * (16 : ℝ) ^ D1 * D2 ^ 4)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {W B : ℕ} (hW : 0 < W) (hB : 0 < B)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (rtilde_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : cSConst D1 D2 / ε ^ 2 ≤ (B : ℝ)) :
    1 - δ ≤
      batchMass p (fun ω : Fin W → Fin B → X =>
        (∀ (k : Fin (n - 1)) (ζ μ : Fin rtilde_max),
          |p.medianOfMeans (zObs k ζ μ) ω - p.expect (zObs k ζ μ)| ≤ ε) ∧
        (∀ (k : Fin n) (ζ : Fin rtilde_max) (i : Fin 4) (μ : Fin rtilde_max),
          |p.medianOfMeans (bObs k ζ i μ) ω - p.expect (bObs k ζ i μ)| ≤ ε)) := by
  let Q := (Fin (n - 1) × Fin rtilde_max × Fin rtilde_max) ⊕
    (Fin n × Fin rtilde_max × Fin 4 × Fin rtilde_max)
  let f : Q → X → ℝ := fun q =>
    match q with
    | Sum.inl (k, ζ, μ) => zObs k ζ μ
    | Sum.inr (k, ζ, i, μ) => bObs k ζ i μ
  have hcard : Fintype.card Q ≤ 6 * n * rtilde_max ^ 2 := by
    have h1 : Fintype.card Q = (n - 1) * rtilde_max ^ 2 + 4 * n * rtilde_max ^ 2 := by
      dsimp only [Q]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [h1]
    exact sketch_observable_count_le n rtilde_max
  have hM_pos : 0 < 6 * n * rtilde_max ^ 2 := by positivity
  have hvar : ∀ q : Q, p.variance (f q) ≤ 2 * (16 : ℝ) ^ D1 * D2 ^ 4 := by
    rintro (⟨k, ζ, μ⟩ | ⟨k, ζ, i, μ⟩)
    · exact hvarZ k ζ μ
    · exact hvarB k ζ i μ
  have hW_eq : 2 * ((6 * n * rtilde_max ^ 2 : ℕ) : ℝ) / δ =
      12 * (n : ℝ) * (rtilde_max : ℝ) ^ 2 / δ := by
    push_cast
    ring
  have hB_eq : 34 * (2 * (16 : ℝ) ^ D1 * D2 ^ 4) / ε ^ 2 = cSConst D1 D2 / ε ^ 2 := by
    unfold cSConst
    ring
  have hmain := medianOfMeans_simultaneous_confidence p f hcard hM_pos
    (V_max := 2 * (16 : ℝ) ^ D1 * D2 ^ 4) (by positivity) hε hδ hvar hW hB
    (by rw [hW_eq]; exact hW_ge) (by rw [hB_eq]; exact hB_ge)
  refine hmain.trans ?_
  unfold batchMass FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact ⟨fun k ζ μ => hω (Sum.inl (k, ζ, μ)), fun k ζ i μ => hω (Sum.inr (k, ζ, i, μ))⟩
  · intro ω _ _; exact Finset.prod_nonneg fun w _ => (independentSampleLaw (fun _ : Fin B => p)).nonneg (ω w)

end

end QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation
