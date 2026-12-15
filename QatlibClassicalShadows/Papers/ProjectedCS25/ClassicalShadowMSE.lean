/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Classical shadow snapshots, projective measurements, and exact Frobenius MSE

This module formalizes Section II and Appendix A (Eqs. (1)–(5) and Eq. (A1)) of
Qin, Lukens, Kirby, and Zhu, *Enhancing Quantum State Reconstruction with Structured Classical
Shadows* (`arXiv:2501.03144v2`).

* Defines the Hilbert–Schmidt inner product and Frobenius norm on `Operator d`, proving
  Cauchy–Schwarz, triangle inequality, parallelogram/expansion identities, and purity bounds
  `1 / d ≤ ‖ρ‖_F² ≤ 1` for every density operator `ρ`.
* Formalizes single-shot projective measurements (Eq. (1)), classical-shadow snapshots
  `ρ_m = (d + 1) ϕ ϕ† - I_d` (Eq. (2)), and the `M`-copy empirical estimator `ρ_CS` (Eq. (3)).
* Proves exact unbiasedness `𝔼[ρ_m] = 𝔼[ρ_CS] = ρ⋆` under any unitary 2-design shadow channel,
  the exact mean squared Frobenius error `𝔼‖ρ_CS - ρ⋆‖_F² = (d² + d - 1 - ‖ρ⋆‖_F²) / M`
  (Eq. (4) & Appendix A Eq. (A1), specializing to `(4^n + 2^n - 1 - ‖ρ⋆‖_F²) / M` for `n` qubits),
  large-`n` convergence `(M · 𝔼‖ρ_CS - ρ⋆‖_F²) / 4^n → 1` (Eq. (5)), and the Chebyshev copy
  complexity bound `M ≥ 4^n / (δ ξ²)` for unprojected full-state tomography.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder Classical

noncomputable section

/-! ### Part 1: Hilbert–Schmidt inner product and Frobenius norm on `Operator d` -/

/-- Hilbert–Schmidt inner product `⟨A, B⟩ = Tr(A† B)` (Section I Notation, p. 2). -/
def hsInner {d : ℕ} (A B : Operator d) : ℂ :=
  Matrix.trace (Aᴴ * B)

/-- Squared Frobenius norm `‖A‖_F² = Re Tr(A† A)`. -/
def frobNormSq {d : ℕ} (A : Operator d) : ℝ :=
  (hsInner A A).re

/-- Frobenius norm `‖A‖_F = √(‖A‖_F²)`. -/
def frobNorm {d : ℕ} (A : Operator d) : ℝ :=
  Real.sqrt (frobNormSq A)

theorem hsInner_conj_symm {d : ℕ} (A B : Operator d) :
    star (hsInner A B) = hsInner B A := by
  unfold hsInner
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem hsInner_add_left {d : ℕ} (A B C : Operator d) :
    hsInner (A + B) C = hsInner A C + hsInner B C := by
  simp [hsInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

theorem hsInner_add_right {d : ℕ} (A B C : Operator d) :
    hsInner A (B + C) = hsInner A B + hsInner A C := by
  simp [hsInner, Matrix.mul_add, Matrix.trace_add]

theorem hsInner_sub_left {d : ℕ} (A B C : Operator d) :
    hsInner (A - B) C = hsInner A C - hsInner B C := by
  simp [hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem hsInner_sub_right {d : ℕ} (A B C : Operator d) :
    hsInner A (B - C) = hsInner A B - hsInner A C := by
  simp [hsInner, Matrix.mul_sub, Matrix.trace_sub]

theorem hsInner_smul_right {d : ℕ} (c : ℂ) (A B : Operator d) :
    hsInner A (c • B) = c * hsInner A B := by
  simp [hsInner, Matrix.trace_smul]

theorem hsInner_real_smul_right {d : ℕ} (c : ℝ) (A B : Operator d) :
    hsInner A (c • B) = (c : ℂ) * hsInner A B := by
  have h : c • B = ((c : ℂ)) • B := by ext i j; simp [Complex.real_smul]
  rw [h, hsInner_smul_right]

theorem hsInner_smul_left {d : ℕ} (c : ℂ) (A B : Operator d) :
    hsInner (c • A) B = star c * hsInner A B := by
  simp [hsInner, Matrix.conjTranspose_smul, Matrix.trace_smul]

theorem hsInner_real_smul_left {d : ℕ} (c : ℝ) (A B : Operator d) :
    hsInner (c • A) B = (c : ℂ) * hsInner A B := by
  have h : c • A = ((c : ℂ)) • A := by ext i j; simp [Complex.real_smul]
  rw [h, hsInner_smul_left, Complex.star_def, Complex.conj_ofReal]

theorem hsInner_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Operator d) (B : Operator d) :
    hsInner (∑ i ∈ s, A i) B = ∑ i ∈ s, hsInner (A i) B := by
  simp [hsInner, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]

theorem hsInner_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (A : Operator d) (B : ι → Operator d) :
    hsInner A (∑ i ∈ s, B i) = ∑ i ∈ s, hsInner A (B i) := by
  simp [hsInner, Finset.mul_sum, Matrix.trace_sum]

/-- Entrywise expansion of `hsInner A B = ∑ i, ∑ j, conj(A i j) * B i j`. -/
theorem hsInner_eq_sum {d : ℕ} (A B : Operator d) :
    hsInner A B = ∑ i : Fin d, ∑ j : Fin d, star (A i j) * B i j := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- Entrywise expansion of squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, ‖A i j‖²`. -/
theorem frobNormSq_eq_sum_normSq {d : ℕ} (A : Operator d) :
    frobNormSq A = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
  unfold frobNormSq
  rw [hsInner_eq_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem frobNormSq_nonneg {d : ℕ} (A : Operator d) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNorm_nonneg {d : ℕ} (A : Operator d) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {d : ℕ} (A : Operator d) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

theorem frobNormSq_eq_zero_iff {d : ℕ} (A : Operator d) : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_normSq]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin d, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · intro h
    subst h
    simp

theorem frobNorm_eq_zero_iff {d : ℕ} (A : Operator d) : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_eq_zero_iff]

theorem frobNormSq_zero {d : ℕ} : frobNormSq (0 : Operator d) = 0 := by
  simp [frobNormSq, hsInner]

theorem frobNorm_zero {d : ℕ} : frobNorm (0 : Operator d) = 0 := by
  simp [frobNorm, frobNormSq_zero]

theorem frobNormSq_neg {d : ℕ} (A : Operator d) : frobNormSq (-A) = frobNormSq A := by
  simp [frobNormSq, hsInner]

theorem frobNorm_neg {d : ℕ} (A : Operator d) : frobNorm (-A) = frobNorm A := by
  simp [frobNorm, frobNormSq_neg]

theorem frobNormSq_smul {d : ℕ} (c : ℝ) (A : Operator d) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq
  rw [hsInner_real_smul_left, hsInner_real_smul_right, ← mul_assoc, ← Complex.ofReal_mul,
    ← pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem frobNorm_smul {d : ℕ} (c : ℝ) (A : Operator d) :
    frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm
  rw [frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem frobNormSq_add {d : ℕ} (A B : Operator d) :
    frobNormSq (A + B) = frobNormSq A + 2 * (hsInner A B).re + frobNormSq B := by
  unfold frobNormSq
  rw [hsInner_add_left, hsInner_add_right, hsInner_add_right]
  have hsym : (hsInner B A).re = (hsInner A B).re := by
    rw [← hsInner_conj_symm A B, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, hsym]
  ring

theorem frobNormSq_sub {d : ℕ} (A B : Operator d) :
    frobNormSq (A - B) = frobNormSq A - 2 * (hsInner A B).re + frobNormSq B := by
  have h := frobNormSq_add A (-B)
  have hneg : hsInner A (-B) = -hsInner A B := by
    simp [hsInner]
  rw [sub_eq_add_neg, h, frobNormSq_neg, hneg, Complex.neg_re]
  ring

theorem hsInner_hermitian_re {d : ℕ} (A B : Operator d) (hA : A.IsHermitian) :
    hsInner A B = Matrix.trace (A * B) := by
  simp [hsInner, hA.eq]

/-- Hilbert–Schmidt Cauchy–Schwarz inequality: `‖⟨A, B⟩‖ ≤ ‖A‖_F ‖B‖_F`. -/
theorem norm_hsInner_le_frobNorm {d : ℕ} (A B : Operator d) :
    ‖hsInner A B‖ ≤ frobNorm A * frobNorm B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  have h1 : ‖hsInner A B‖ ≤ ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [hsInner_eq_sum, ← Fintype.sum_prod_type']
    calc
      ‖∑ p : Fin d × Fin d, star (A p.1 p.2) * B p.1 p.2‖
          ≤ ∑ p : Fin d × Fin d, ‖star (A p.1 p.2) * B p.1 p.2‖ := norm_sum_le _ _
      _ = ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [norm_mul, norm_star]
  have hfA : (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) = frobNormSq A := by
    rw [frobNormSq_eq_sum_normSq]
    exact Fintype.sum_prod_type (fun p : Fin d × Fin d => ‖A p.1 p.2‖ ^ 2)
  have hfB : (∑ p : Fin d × Fin d, ‖B p.1 p.2‖ ^ 2) = frobNormSq B := by
    rw [frobNormSq_eq_sum_normSq]
    exact Fintype.sum_prod_type (fun p : Fin d × Fin d => ‖B p.1 p.2‖ ^ 2)
  rw [hfA, hfB] at hcs
  have hsq : ‖hsInner A B‖ ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    calc
      ‖hsInner A B‖ ^ 2 ≤ (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ frobNormSq A * frobNormSq B := hcs
      _ = (frobNorm A * frobNorm B) ^ 2 := by rw [mul_pow, frobNorm_sq, frobNorm_sq]
  nlinarith [norm_nonneg (hsInner A B), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

theorem re_hsInner_le_frobNorm {d : ℕ} (A B : Operator d) :
    |(hsInner A B).re| ≤ frobNorm A * frobNorm B :=
  (Complex.abs_re_le_norm _).trans (norm_hsInner_le_frobNorm A B)

/-- Frobenius norm triangle inequality `‖A + B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
theorem frobNorm_add_le {d : ℕ} (A B : Operator d) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, frobNormSq_add]
    have hre : (hsInner A B).re ≤ frobNorm A * frobNorm B :=
      (le_abs_self _).trans (re_hsInner_le_frobNorm A B)
    have hA : frobNorm A ^ 2 = frobNormSq A := frobNorm_sq A
    have hB : frobNorm B ^ 2 = frobNormSq B := frobNorm_sq B
    nlinarith
  nlinarith [frobNorm_nonneg (A + B), frobNorm_nonneg A, frobNorm_nonneg B]

theorem frobNorm_sub_le {d : ℕ} (A B : Operator d) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]
  exact (frobNorm_add_le A (-B)).trans (by rw [frobNorm_neg])

theorem frobNorm_sub_comm {d : ℕ} (A B : Operator d) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [← frobNorm_neg, neg_sub]

/-- Frobenius norm squared of the identity `I_d` equals `d`. -/
theorem frobNormSq_one (d : ℕ) : frobNormSq (1 : Operator d) = (d : ℝ) := by
  simp [frobNormSq, hsInner, Matrix.trace_one]

/-- Purity bounds `1 / d ≤ ‖ρ‖_F² ≤ 1` for every density operator `ρ` (p. 3 line 219). -/
theorem frobNormSq_density_bounds {d : ℕ} (hd : 0 < d) (ρ : Operator d)
    (hρ : IsDensityOperator ρ) :
    (1 : ℝ) / (d : ℝ) ≤ frobNormSq ρ ∧ frobNormSq ρ ≤ 1 := by
  have hpsd : ρ.PosSemidef := hρ.1
  have hH : ρ.IsHermitian := hpsd.isHermitian
  have heig_nonneg : ∀ i : Fin d, 0 ≤ hH.eigenvalues i :=
    hH.posSemidef_iff_eigenvalues_nonneg.mp hpsd
  have hsum_one : ∑ i : Fin d, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  let U : Operator d := (hH.eigenvectorUnitary : Operator d)
  have hUhU : Uᴴ * U = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using hmem
  have hspec : ρ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hfrob_eq : frobNormSq ρ = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
    unfold frobNormSq hsInner
    rw [hH.eq]
    conv_lhs => rw [hspec]
    have hmul :
        U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) =
          U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
      calc
        U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i
            simp [sq]
    rw [hmul, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    norm_cast
  rw [hfrob_eq]
  constructor
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun i => hH.eigenvalues i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_one] at hcs
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_le_iff₀ hd_pos]
    linarith
  · have hle : ∀ i : Fin d, (hH.eigenvalues i) ^ 2 ≤ hH.eigenvalues i := by
      intro i
      have h1 : hH.eigenvalues i ≤ 1 := by
        rw [← hsum_one]
        exact Finset.single_le_sum (fun j _ => heig_nonneg j) (Finset.mem_univ i)
      nlinarith [heig_nonneg i]
    calc
      ∑ i : Fin d, (hH.eigenvalues i) ^ 2 ≤ ∑ i : Fin d, hH.eigenvalues i :=
        Finset.sum_le_sum fun i _ => hle i
      _ = 1 := hsum_one

/-! ### Part 2: Projective measurements and classical shadow snapshots (Eqs. (1)–(3)) -/

/-- Rank-one projector `ϕ ϕ†` associated with a state vector `ϕ : Fin d → ℂ`. -/
def rankOneProj {d : ℕ} (v : Fin d → ℂ) : Operator d :=
  Matrix.of fun i j => v i * star (v j)

theorem rankOneProj_isHermitian {d : ℕ} (v : Fin d → ℂ) :
    (rankOneProj v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, rankOneProj, mul_comm]

theorem rankOneProj_posSemidef {d : ℕ} (v : Fin d → ℂ) :
    (rankOneProj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rankOneProj_isHermitian v, fun x => ?_⟩
  have hcalc : star x ⬝ᵥ (rankOneProj v *ᵥ x) =
      star (∑ i, star (v i) * x i) * (∑ i, star (v i) * x i) := by
    rw [star_sum, Finset.sum_mul]
    simp only [dotProduct, Matrix.mulVec, rankOneProj, Matrix.of_apply,
      Finset.mul_sum, Pi.star_apply, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcalc, Complex.star_def, Complex.conj_mul']
  exact_mod_cast (sq_nonneg ‖∑ i, star (v i) * x i‖)

/-- Trace of `ϕ ϕ†` equals `∑ i, ‖ϕ i‖²`. -/
theorem rankOneProj_trace {d : ℕ} (v : Fin d → ℂ) :
    Matrix.trace (rankOneProj v) = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, rankOneProj, Matrix.of_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

/-- Unit-vector predicate `∑ i, ‖v i‖² = 1`. -/
def IsUnitKet {d : ℕ} (v : Fin d → ℂ) : Prop :=
  ∑ i : Fin d, ‖v i‖ ^ 2 = 1

theorem rankOneProj_trace_of_unit {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitKet v) :
    Matrix.trace (rankOneProj v) = 1 := by
  rw [rankOneProj_trace, hv, Complex.ofReal_one]

theorem rankOneProj_mul_self_of_unit {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitKet v) :
    rankOneProj v * rankOneProj v = rankOneProj v := by
  ext i j
  simp only [Matrix.mul_apply, rankOneProj, Matrix.of_apply]
  have hsum : (∑ k : Fin d, v i * star (v k) * (v k * star (v j))) =
      v i * star (v j) * ∑ k : Fin d, star (v k) * v k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have h1 : (∑ k : Fin d, star (v k) * v k) = 1 := by
    have htr := rankOneProj_trace_of_unit hv
    rw [rankOneProj_trace] at htr
    calc
      ∑ k : Fin d, star (v k) * v k = ∑ k : Fin d, v k * star (v k) :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = ((∑ k : Fin d, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Complex.star_def, Complex.mul_conj']
        norm_cast
      _ = 1 := htr
  rw [h1, mul_one]

theorem rankOneProj_frobNormSq_of_unit {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitKet v) :
    frobNormSq (rankOneProj v) = 1 := by
  unfold frobNormSq hsInner
  rw [(rankOneProj_isHermitian v).eq, rankOneProj_mul_self_of_unit hv,
    rankOneProj_trace_of_unit hv, Complex.one_re]

/-- Standard computational-basis ket `e_k : Fin d → ℂ`. -/
def stdKet {d : ℕ} (k : Fin d) : Fin d → ℂ :=
  fun i => if i = k then 1 else 0

/-- Equation (1): Born outcome probability `p_k = ⟨ϕ_k ϕ_k†, ρ⟩ = e_k† U† ρ U e_k` for
projective measurement in basis `ϕ_k = U e_k`. -/
theorem born_prob_eq1 {d : ℕ} (U ρ : Operator d) (k : Fin d) :
    hsInner (rankOneProj (U *ᵥ stdKet k)) ρ = (Uᴴ * ρ * U) k k := by
  unfold hsInner
  rw [(rankOneProj_isHermitian _).eq]
  have hcol : ∀ i : Fin d, (U *ᵥ stdKet k) i = U i k := by
    intro i
    simp [Matrix.mulVec, dotProduct, stdKet]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneProj, Matrix.of_apply,
    hcol, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Projective measurement in a unitary basis `U` resolves the identity `∑_k (U e_k)(U e_k)† = I`. -/
theorem unitary_rankOneProj_complete {d : ℕ} (U : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ k : Fin d, rankOneProj (U *ᵥ stdKet k) = 1 := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU
  ext i j
  have hcol : ∀ (k r : Fin d), (U *ᵥ stdKet k) r = U r k := by
    intro k r
    simp [Matrix.mulVec, dotProduct, stdKet]
  have hij := congrFun (congrFun hUU i) j
  simpa [Matrix.sum_apply, rankOneProj, Matrix.of_apply, hcol, Matrix.mul_apply,
    Matrix.conjTranspose_apply] using hij

/-- Every column `ϕ_k = U e_k` of a unitary matrix `U` is a unit vector. -/
theorem unitary_col_isUnitKet {d : ℕ} (U : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    IsUnitKet (U *ᵥ stdKet k) := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  have hkk := congrFun (congrFun hUU k) k
  have hcol : ∀ r : Fin d, (U *ᵥ stdKet k) r = U r k := by
    intro r
    simp [Matrix.mulVec, dotProduct, stdKet]
  unfold IsUnitKet
  have hsum : ((∑ r : Fin d, ‖U r k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    calc
      ∑ r : Fin d, ((‖U r k‖ ^ 2 : ℝ) : ℂ)
          = ∑ r : Fin d, star (U r k) * U r k := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Complex.star_def, Complex.conj_mul']
        norm_cast
      _ = (Uᴴ * U) k k := by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = 1 := by simpa using hkk
  simp_rw [hcol]
  exact Complex.ofReal_injective (by simpa using hsum)

/-- Equation (2): single-shot classical-shadow snapshot `ρ_m = (d + 1) ϕ ϕ† - I_d`. -/
def csSnapshot (d : ℕ) (v : Fin d → ℂ) : Operator d :=
  ((d + 1 : ℝ) : ℂ) • rankOneProj v - 1

theorem csSnapshot_isHermitian {d : ℕ} (v : Fin d → ℂ) :
    (csSnapshot d v).IsHermitian :=
  ((rankOneProj_isHermitian v).smul (by simp [IsSelfAdjoint])).sub Matrix.isHermitian_one

/-- Every classical-shadow snapshot of a unit vector has trace `1`. -/
theorem csSnapshot_trace_of_unit {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitKet v) :
    Matrix.trace (csSnapshot d v) = 1 := by
  unfold csSnapshot
  rw [Matrix.trace_sub, Matrix.trace_smul, rankOneProj_trace_of_unit hv, Matrix.trace_one]
  simp

/-- Exact squared Frobenius norm of any unit-vector snapshot: `‖ρ_1‖_F² = d² + d - 1`
(Appendix A Eq. (A1) intermediate step). -/
theorem csSnapshot_frobNormSq_of_unit {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitKet v) :
    frobNormSq (csSnapshot d v) = (d : ℝ) ^ 2 + (d : ℝ) - 1 := by
  have heq : csSnapshot d v = ((d : ℝ) + 1) • rankOneProj v - (1 : Operator d) := by
    ext i j
    simp [csSnapshot, Complex.real_smul]
  rw [heq, frobNormSq_sub, frobNormSq_smul, rankOneProj_frobNormSq_of_unit hv, frobNormSq_one]
  have hinner : (hsInner (((d : ℝ) + 1) • rankOneProj v) (1 : Operator d)).re = (d : ℝ) + 1 := by
    rw [hsInner_real_smul_left, hsInner, (rankOneProj_isHermitian v).eq, Matrix.mul_one,
      rankOneProj_trace_of_unit hv, mul_one, Complex.ofReal_re]
  rw [hinner]
  ring

/-- Equation (3): `M`-copy empirical classical shadow estimator `ρ_CS = (1/M) ∑_{m=1}^M ρ_m`. -/
def csEstimator {d : ℕ} {Ω : Type*} (S : Ω → Operator d) {M : ℕ} (z : Fin M → Ω) :
    Operator d :=
  ((M : ℝ)⁻¹ : ℝ) • ∑ m : Fin M, S (z m)

theorem csEstimator_trace_one {d : ℕ} {Ω : Type*} (S : Ω → Operator d)
    (htr : ∀ o, Matrix.trace (S o) = 1) {M : ℕ} (hM : 0 < M) (z : Fin M → Ω) :
    Matrix.trace (csEstimator S z) = 1 := by
  unfold csEstimator
  rw [Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [htr]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Complex.real_smul]
  have hMne : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hM.ne')
  push_cast
  field_simp [hMne]

/-! ### Part 3: Unbiasedness and Exact Appendix A Frobenius MSE (Eqs. (4)–(5), (A1)) -/

/-- Exact unbiasedness of `ρ_CS` (Eq. (3)): `𝔼[ρ_CS] = 𝔼[ρ_1]`. -/
theorem csEstimator_unbiased {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (S : Ω → Operator d) (ρ : Operator d)
    (hunbiased : ∑ o, p.prob o • S o = ρ) {M : ℕ} (hM : 0 < M) :
    ∑ z : Fin M → Ω, p.probOf z • csEstimator S z = ρ := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcoord : ∀ m : Fin M,
      ∑ z : Fin M → Ω, p.probOf z • S (z m) = ρ := by
    intro m
    rw [← hunbiased]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    have hre : ∀ c : Ω → ℝ,
        ∑ z : Fin M → Ω, p.probOf z * c (z m) = ∑ o, p.prob o * c o := by
      intro c
      have hprod := p.expect_prod (L := M) (fun s x => if s = m then c x else 1)
      have hlhs :
          (∑ z : Fin M → Ω, p.probOf z * ∏ s : Fin M, (if s = m then c (z s) else 1)) =
            ∑ z : Fin M → Ω, p.probOf z * c (z m) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.prod_ite_eq' Finset.univ m (fun s => c (z s))]
        simp
      have hrhs :
          (∏ s : Fin M, ∑ x, p.prob x * (if s = m then c x else 1)) = ∑ o, p.prob o * c o := by
        have hstep : ∀ s : Fin M,
            (∑ x, p.prob x * (if s = m then c x else 1)) =
              if s = m then ∑ x, p.prob x * c x else 1 := by
          intro s
          by_cases hsm : s = m
          · simp [hsm]
          · simp [hsm, p.sum_one]
        simp_rw [hstep]
        rw [Finset.prod_ite_eq' Finset.univ m]
        simp
      exact hlhs.symm.trans (hprod.trans hrhs)
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact hre (fun o => (S o i j).re)
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact hre (fun o => (S o i j).im)
  calc
    ∑ z : Fin M → Ω, p.probOf z • csEstimator S z
        = ((M : ℝ)⁻¹ : ℝ) • ∑ z : Fin M → Ω, p.probOf z • ∑ m, S (z m) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [csEstimator, smul_comm (p.probOf z)]
    _ = ((M : ℝ)⁻¹ : ℝ) • ∑ m : Fin M, ∑ z : Fin M → Ω, p.probOf z • S (z m) := by
      congr 1
      simp_rw [Finset.smul_sum]
      exact Finset.sum_comm
    _ = ((M : ℝ)⁻¹ : ℝ) • ∑ _m : Fin M, ρ := by
      congr 1
      exact Finset.sum_congr rfl fun m _ => hcoord m
    _ = ρ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hMne, one_smul]

/-- Single-shot squared Frobenius variance for any unbiased unit-vector snapshot ensemble:
`𝔼[‖ρ_1 - ρ⋆‖_F²] = d² + d - 1 - ‖ρ⋆‖_F²`. -/
theorem cs_single_shot_mse {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (v : Ω → Fin d → ℂ) (ρ : Operator d)
    (hunit : ∀ o, IsUnitKet (v o))
    (hunbiased : ∑ o, p.prob o • csSnapshot d (v o) = ρ) :
    ∑ o, p.prob o * frobNormSq (csSnapshot d (v o) - ρ) =
      (d : ℝ) ^ 2 + (d : ℝ) - 1 - frobNormSq ρ := by
  have hexpand : ∀ o,
      frobNormSq (csSnapshot d (v o) - ρ) =
        ((d : ℝ) ^ 2 + (d : ℝ) - 1) - 2 * (hsInner (csSnapshot d (v o)) ρ).re + frobNormSq ρ := by
    intro o
    rw [frobNormSq_sub, csSnapshot_frobNormSq_of_unit (hunit o)]
  simp_rw [hexpand]
  have hcross : ∑ o, p.prob o * (hsInner (csSnapshot d (v o)) ρ).re = frobNormSq ρ := by
    have h1 : (hsInner (∑ o, p.prob o • csSnapshot d (v o)) ρ).re =
        ∑ o, p.prob o * (hsInner (csSnapshot d (v o)) ρ).re := by
      rw [hsInner_sum_left, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [hsInner_real_smul_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [← h1, hunbiased]
    rfl
  calc
    ∑ o, p.prob o * (((d : ℝ) ^ 2 + (d : ℝ) - 1) - 2 * (hsInner (csSnapshot d (v o)) ρ).re +
        frobNormSq ρ)
        = ((d : ℝ) ^ 2 + (d : ℝ) - 1) * (∑ o, p.prob o) -
            2 * (∑ o, p.prob o * (hsInner (csSnapshot d (v o)) ρ).re) +
            frobNormSq ρ * (∑ o, p.prob o) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => by ring
    _ = (d : ℝ) ^ 2 + (d : ℝ) - 1 - frobNormSq ρ := by
      rw [p.sum_one, hcross]
      ring

/-- General independent-average Frobenius MSE law:
`𝔼[‖(1/M) ∑ X_m‖_F²] = (1/M) 𝔼[‖X_1‖_F²]` for centered i.i.d. matrix samples `X_m`. -/
theorem independent_avg_frobNormSq {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → Operator d)
    (hmean : ∑ o, p.prob o • X o = 0) {M : ℕ} (hM : 0 < M) :
    ∑ z : Fin M → Ω, p.probOf z * frobNormSq (((M : ℝ)⁻¹ : ℝ) • ∑ m, X (z m)) =
      (∑ o, p.prob o * frobNormSq (X o)) / (M : ℝ) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum_sq : ∀ z : Fin M → Ω,
      frobNormSq (∑ m, X (z m)) =
        ∑ m₁ : Fin M, ∑ m₂ : Fin M, (hsInner (X (z m₁)) (X (z m₂))).re := by
    intro z
    unfold frobNormSq
    rw [hsInner_sum_left, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro m₁ _
    rw [hsInner_sum_right, Complex.re_sum]
  have hpair : ∀ m₁ m₂ : Fin M,
      ∑ z : Fin M → Ω, p.probOf z * (hsInner (X (z m₁)) (X (z m₂))).re =
        if m₁ = m₂ then ∑ o, p.prob o * frobNormSq (X o) else 0 := by
    intro m₁ m₂
    by_cases hEq : m₁ = m₂
    · subst hEq
      rw [ite_eq_left rfl]
      have hprod := p.expect_prod (L := M) (fun s x => if s = m₁ then frobNormSq (X x) else 1)
      have hlhs :
          (∑ z : Fin M → Ω, p.probOf z * ∏ s : Fin M, (if s = m₁ then frobNormSq (X (z s)) else 1)) =
            ∑ z : Fin M → Ω, p.probOf z * (hsInner (X (z m₁)) (X (z m₁))).re := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.prod_ite_eq' Finset.univ m₁]
        simp [frobNormSq]
      have hrhs :
          (∏ s : Fin M, ∑ x, p.prob x * (if s = m₁ then frobNormSq (X x) else 1)) =
            ∑ o, p.prob o * frobNormSq (X o) := by
        have hstep : ∀ s : Fin M,
            (∑ x, p.prob x * (if s = m₁ then frobNormSq (X x) else 1)) =
              if s = m₁ then ∑ x, p.prob x * frobNormSq (X x) else 1 := by
          intro s
          by_cases hsm : s = m₁
          · simp [hsm]
          · simp [hsm, p.sum_one]
        simp_rw [hstep]
        rw [Finset.prod_ite_eq' Finset.univ m₁]
        simp
      exact hlhs.symm.trans (hprod.trans hrhs)
    · rw [ite_eq_right hEq]
      have hlin : ∀ i j : Fin d,
          ∑ z : Fin M → Ω, p.probOf z * (star (X (z m₁) i j) * X (z m₂) i j).re = 0 := by
        intro i j
        have hzero_re : ∑ o, p.prob o * (X o i j).re = 0 := by
          have := congrArg (fun A : Operator d => (A i j).re) hmean
          simpa [Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.real_smul] using this
        have hzero_im : ∑ o, p.prob o * (X o i j).im = 0 := by
          have := congrArg (fun A : Operator d => (A i j).im) hmean
          simpa [Matrix.sum_apply, Matrix.smul_apply, Complex.im_sum, Complex.real_smul] using this
        have hfactor : ∀ (f g : Ω → ℝ),
            (∑ o, p.prob o * f o = 0) →
            ∑ z : Fin M → Ω, p.probOf z * (f (z m₁) * g (z m₂)) = 0 := by
          intro f g hf
          have hprod := p.expect_prod (L := M)
            (fun s x => if s = m₁ then f x else if s = m₂ then g x else 1)
          have hlhs :
              (∑ z : Fin M → Ω, p.probOf z *
                  ∏ s : Fin M, (if s = m₁ then f (z s) else if s = m₂ then g (z s) else 1)) =
                ∑ z : Fin M → Ω, p.probOf z * (f (z m₁) * g (z m₂)) := by
            apply Finset.sum_congr rfl
            intro z _
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁)]
            simp only [ite_true]
            congr 1
            rw [← Finset.mul_prod_erase (Finset.univ.erase m₁) _
              (Finset.mem_erase.mpr ⟨Ne.symm hEq, Finset.mem_univ m₂⟩)]
            simp only [ite_eq_right (Ne.symm hEq), ite_true]
            have hrest :
                (∏ s ∈ (Finset.univ.erase m₁).erase m₂,
                  if s = m₁ then f (z s) else if s = m₂ then g (z s) else 1) = 1 := by
              apply Finset.prod_eq_one
              intro s hs
              have hs2 : s ≠ m₂ := (Finset.mem_erase.mp hs).1
              have hs1 : s ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
              simp [hs1, hs2]
            rw [hrest, mul_one]
          have hrhs :
              (∏ s : Fin M, ∑ x, p.prob x *
                  (if s = m₁ then f x else if s = m₂ then g x else 1)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ m₁) ?_
            simp [hf]
          exact hlhs.symm.trans (hprod.trans hrhs)
        have hdecomp : ∀ z : Fin M → Ω,
            (star (X (z m₁) i j) * X (z m₂) i j).re =
              (X (z m₁) i j).re * (X (z m₂) i j).re + (X (z m₁) i j).im * (X (z m₂) i j).im := by
          intro z
          simp [Complex.mul_re]
        simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
        rw [hfactor (fun o => (X o i j).re) (fun o => (X o i j).re) hzero_re,
          hfactor (fun o => (X o i j).im) (fun o => (X o i j).im) hzero_im, add_zero]
      have hexp : ∀ z : Fin M → Ω,
          (hsInner (X (z m₁)) (X (z m₂))).re =
            ∑ i : Fin d, ∑ j : Fin d, (star (X (z m₁) i j) * X (z m₂) i j).re := by
        intro z
        rw [hsInner_eq_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => Complex.re_sum _ _
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      exact hlin i j
  calc
    ∑ z : Fin M → Ω, p.probOf z * frobNormSq (((M : ℝ)⁻¹ : ℝ) • ∑ m, X (z m))
        = ((M : ℝ)⁻¹) ^ 2 * ∑ z : Fin M → Ω, p.probOf z * frobNormSq (∑ m, X (z m)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [frobNormSq_smul]
      ring
    _ = ((M : ℝ)⁻¹) ^ 2 *
          ∑ m₁ : Fin M, ∑ m₂ : Fin M,
            ∑ z : Fin M → Ω, p.probOf z * (hsInner (X (z m₁)) (X (z m₂))).re := by
      congr 1
      simp_rw [hsum_sq, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m₁ _
      rw [Finset.sum_comm]
    _ = ((M : ℝ)⁻¹) ^ 2 * ∑ _m₁ : Fin M, ∑ o, p.prob o * frobNormSq (X o) := by
      congr 1
      apply Finset.sum_congr rfl
      intro m₁ _
      simp_rw [hpair m₁]
      simp
    _ = (∑ o, p.prob o * frobNormSq (X o)) / (M : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMne]

/-- Exact Equation (4) and Appendix A Eq. (A1) for arbitrary dimension `d`:
`𝔼‖ρ_CS - ρ⋆‖_F² = (d² + d - 1 - ‖ρ⋆‖_F²) / M`. -/
theorem cs_estimator_mse_eq4 {d : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (v : Ω → Fin d → ℂ) (ρ : Operator d)
    (hunit : ∀ o, IsUnitKet (v o))
    (hunbiased : ∑ o, p.prob o • csSnapshot d (v o) = ρ)
    {M : ℕ} (hM : 0 < M) :
    ∑ z : Fin M → Ω, p.probOf z * frobNormSq (csEstimator (fun o => csSnapshot d (v o)) z - ρ) =
      ((d : ℝ) ^ 2 + (d : ℝ) - 1 - frobNormSq ρ) / (M : ℝ) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let X : Ω → Operator d := fun o => csSnapshot d (v o) - ρ
  have hmean : ∑ o, p.prob o • X o = 0 := by
    simp only [X, smul_sub, Finset.sum_sub_distrib, hunbiased, ← Finset.sum_smul,
      p.sum_one, one_smul, sub_self]
  have hsub : ∀ z : Fin M → Ω,
      csEstimator (fun o => csSnapshot d (v o)) z - ρ = ((M : ℝ)⁻¹ : ℝ) • ∑ m, X (z m) := by
    intro z
    simp only [csEstimator, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hMne, one_smul]
  simp_rw [hsub]
  rw [independent_avg_frobNormSq p X hmean hM, cs_single_shot_mse p v ρ hunit hunbiased]

/-- Exact `n`-qubit Equation (4): `𝔼‖ρ_CS - ρ⋆‖_F² = (4^n + 2^n - 1 - ‖ρ⋆‖_F²) / M`. -/
theorem cs_estimator_mse_n_qubit {n : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (v : Ω → Fin (2 ^ n) → ℂ) (ρ : Operator (2 ^ n))
    (hunit : ∀ o, IsUnitKet (v o))
    (hunbiased : ∑ o, p.prob o • csSnapshot (2 ^ n) (v o) = ρ)
    {M : ℕ} (hM : 0 < M) :
    ∑ z : Fin M → Ω, p.probOf z * frobNormSq (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ) =
      ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - frobNormSq ρ) / (M : ℝ) := by
  rw [cs_estimator_mse_eq4 p v ρ hunit hunbiased hM]
  have h4 : ((2 ^ n : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ n := by
    push_cast
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [h4]
  push_cast
  rfl

/-- Equation (5) asymptotic scaling: for any density-operator purity `p_n ∈ [0, 1]`,
`((4^n + 2^n - 1 - p_n) / 4^n) → 1` as `n → ∞`, so `𝔼‖ρ_CS - ρ⋆‖_F² ~ 4^n / M`. -/
theorem cs_estimator_mse_asymptotic_eq5 (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) :
    Tendsto (fun n : ℕ => ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - p n) / (4 : ℝ) ^ n) atTop (nhds 1) := by
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hqtr : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlow : Tendsto (fun n : ℕ => 1 + (1 / 2 : ℝ) ^ n - 2 * (1 / 4 : ℝ) ^ n) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.add hhalf).sub (hqtr.const_mul 2)
    simpa using h
  have hhigh : Tendsto (fun n : ℕ => 1 + (1 / 2 : ℝ) ^ n - (1 / 4 : ℝ) ^ n) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.add hhalf).sub hqtr
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun n => ?_) (fun n => ?_)
  · have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have h24 : (2 : ℝ) ^ n / (4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← div_pow]; norm_num
    have h14 : (1 : ℝ) / (4 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
      rw [one_div, ← inv_pow]; norm_num
    have hle : (4 : ℝ) ^ n + (2 : ℝ) ^ n - 2 ≤ (4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - p n := by
      linarith [hp1 n]
    calc
      1 + (1 / 2 : ℝ) ^ n - 2 * (1 / 4 : ℝ) ^ n
          = ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 2) / (4 : ℝ) ^ n := by
        rw [sub_div, add_div, div_self h4pos.ne', h24, show (2 : ℝ) / (4 : ℝ) ^ n = 2 * ((1 : ℝ) / (4 : ℝ) ^ n) by ring, h14]
      _ ≤ ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - p n) / (4 : ℝ) ^ n := by gcongr
  · have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have h24 : (2 : ℝ) ^ n / (4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← div_pow]; norm_num
    have h14 : (1 : ℝ) / (4 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
      rw [one_div, ← inv_pow]; norm_num
    have hle : (4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - p n ≤ (4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 := by
      linarith [hp0 n]
    calc
      ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - p n) / (4 : ℝ) ^ n
          ≤ ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1) / (4 : ℝ) ^ n := by gcongr
      _ = 1 + (1 / 2 : ℝ) ^ n - (1 / 4 : ℝ) ^ n := by
        rw [sub_div, add_div, div_self h4pos.ne', h24, h14]

/-- Unprojected full-state CS Chebyshev copy complexity (p. 3 Eq. (5)):
`M ≥ 2 * 4^n / (δ ξ²)` guarantees `Pr(‖ρ_CS - ρ⋆‖_F ≤ ξ) ≥ 1 - δ` for every `n`-qubit state. -/
theorem cs_full_state_chebyshev_copies {n : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (v : Ω → Fin (2 ^ n) → ℂ) (ρ : Operator (2 ^ n))
    (hunit : ∀ o, IsUnitKet (v o))
    (hunbiased : ∑ o, p.prob o • csSnapshot (2 ^ n) (v o) = ρ)
    {M : ℕ} (hM : 0 < M) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (hbudget : 2 * (4 : ℝ) ^ n / (δ * ξ ^ 2) ≤ (M : ℝ)) :
    p.probEvent (fun z : Fin M → Ω =>
      ξ ≤ frobNorm (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ)) ≤ δ := by
  have hmarkov :
      p.probEvent (fun z : Fin M → Ω =>
        ξ ≤ frobNorm (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ)) * ξ ^ 2 ≤
      ∑ z : Fin M → Ω, p.probOf z * frobNormSq (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ) := by
    unfold FinDist.probEvent
    rw [Finset.sum_mul]
    calc
      ∑ z ∈ Finset.univ.filter (fun z : Fin M → Ω =>
          ξ ≤ frobNorm (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ)), p.probOf z * ξ ^ 2
          ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin M → Ω =>
              ξ ≤ frobNorm (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ)),
            p.probOf z * frobNormSq (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ) := by
        apply Finset.sum_le_sum
        intro z hz
        have hge : ξ ≤ frobNorm (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ) :=
          (Finset.mem_filter.mp hz).2
        have hp : 0 ≤ p.probOf z := Finset.prod_nonneg fun t _ => p.nonneg (z t)
        have hsq : ξ ^ 2 ≤ frobNormSq (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ) := by
          rw [← frobNorm_sq]
          exact pow_le_pow_left₀ hξ.le hge 2
        exact mul_le_mul_of_nonneg_left hsq hp
      _ ≤ ∑ z : Fin M → Ω, p.probOf z *
            frobNormSq (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ) :=
        Finset.sum_le_univ_sum_of_nonneg fun z =>
          mul_nonneg (Finset.prod_nonneg fun t _ => p.nonneg (z t)) (frobNormSq_nonneg _)
  rw [cs_estimator_mse_n_qubit p v ρ hunit hunbiased hM] at hmarkov
  have h2le4 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hnum : (4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - frobNormSq ρ ≤ 2 * (4 : ℝ) ^ n := by
    linarith [frobNormSq_nonneg ρ]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbound : ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - frobNormSq ρ) / (M : ℝ) ≤ δ * ξ ^ 2 := by
    have h1 : ((4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 - frobNormSq ρ) / (M : ℝ) ≤ 2 * (4 : ℝ) ^ n / (M : ℝ) :=
      div_le_div_of_nonneg_right hnum hMpos.le
    have h2 : 2 * (4 : ℝ) ^ n / (M : ℝ) ≤ δ * ξ ^ 2 := by
      rw [div_le_iff₀ hMpos]
      have hmul := mul_le_mul_of_nonneg_left hbudget (by positivity : 0 ≤ δ * ξ ^ 2)
      have hcancel : δ * ξ ^ 2 * (2 * (4 : ℝ) ^ n / (δ * ξ ^ 2)) = 2 * (4 : ℝ) ^ n :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    exact h1.trans h2
  have hfin : p.probEvent (fun z : Fin M → Ω =>
      ξ ≤ frobNorm (csEstimator (fun o => csSnapshot (2 ^ n) (v o)) z - ρ)) * ξ ^ 2 ≤ δ * ξ ^ 2 :=
    hmarkov.trans hbound
  exact le_of_mul_le_mul_right hfin (pow_pos hξ 2)

end

end QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
