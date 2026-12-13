/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local least-squares perturbation, tensor-train stability, and Proposition 5 / Proposition 1

This module formalizes Appendix D.3–D.4 and Section 2.1 (Lemma 1, Proposition 4, Lemma 2,
Proposition 5, Proposition 1, Eqs. (D24)–(D44)) of Tang, Chen, Khoo, and Ying,
*Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State* (`arXiv:2512.03333v2`).

* **Part 1 (Real Frobenius/Euclidean norms, Lemma 1 & Proposition 4)**: Proves perturbed
  least-squares stability `‖v̂ - v‖₂ ≤ (2 / s_min) (‖ΔA‖_op ‖v‖₂ + ‖Δb‖₂)` from scratch via
  orthogonality of the least-squares residual (exact constant `2`, Lemma 1), aggregates slice-wise
  component errors to exact Eq. (D24) `‖Ĝ_k - G_k‖_F² ≤ 2 c_Z² (c_G² ε₁² + ε₂²)`, and chains
  Proposition 3 to prove Eq. (D25) (`B ≥ 2 c_S r_max² c_Z² (c_G² + 4) ε⁻²`).
* **Part 2 (Appendix D.4 Lemma 2 — Tensor-Train Perturbation Stability)**: Proves the matrix
  relative perturbation inequality Eq. (D36) `‖(A - Â) B‖_F ≤ (‖ΔA‖_op / s_min) ‖A B‖_F`,
  the telescoping induction recurrence Eqs. (D33)–(D40) `b_k ≤ c_F ε (1 + c_F ε)^(k-1) ‖D‖_F`,
  and the exact relative Frobenius error bound Eq. (D32)
  `‖D - D̃‖_F ≤ ((1 + c_F ε)^d - 1) ‖D‖_F ≤ 2 d c_F ε ‖D‖_F` for `c_F ε ≤ 1 / d`.
* **Part 3 (Block merging, Proposition 5 Eq. (D42) & Proposition 1)**: Proves the `n > L²`
  Frobenius coin decomposition `n = a L + b (L + 1)` with `(a + b)(L + 1) ≤ 2 n`, multilinear
  block perturbation Eq. (D41) `2 (L + 1) c_G^L ε₃` via Eqs. (D43)–(D44), and chains
  Propositions 3–4 + Lemma 2 + Pauli Parseval isometry to establish exact Eq. (D42)
  `B ≥ 128 n² c_G^(2 L) c_F² c_S r_max² c_Z² (c_G² + 4) ε⁻²` with relative Frobenius error
  `‖ρ̃ - ρ‖_F ≤ ε ‖ρ‖_F` and global observable error `|Tr(O (ρ̃ - ρ))| ≤ ε ‖O‖_F ‖ρ‖_F`.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace QatlibClassicalShadows.Papers.SketchTomo26.LocalPerturbationAndGlobalBound

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
open QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation
open scoped BigOperators Classical

noncomputable section

/-! ### Part 1: Real vector/matrix norms, Lemma 1 (perturbed least squares), and Proposition 4 -/

/-- Squared Euclidean norm `‖v‖₂² = ∑ i, (v i)²` on `ι → ℝ`. -/
def realVecNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, (v i) ^ 2

/-- Euclidean norm `‖v‖₂ = √(∑ i, (v i)²)` on `ι → ℝ`. -/
def realVecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (realVecNormSq v)

theorem realVecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ realVecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem realVecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ realVecNorm v :=
  Real.sqrt_nonneg _

theorem realVecNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    realVecNorm v ^ 2 = realVecNormSq v :=
  Real.sq_sqrt (realVecNormSq_nonneg v)

theorem dotProduct_le_realVecNorm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |dotProduct u v| ≤ realVecNorm u * realVecNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  have hsq : |dotProduct u v| ^ 2 ≤ (realVecNorm u * realVecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, realVecNorm_sq, realVecNorm_sq]
    exact hcs
  nlinarith [abs_nonneg (dotProduct u v), mul_nonneg (realVecNorm_nonneg u) (realVecNorm_nonneg v)]

theorem realVecNormSq_sub {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    realVecNormSq (u - v) = realVecNormSq u - 2 * dotProduct u v + realVecNormSq v := by
  unfold realVecNormSq dotProduct
  calc
    ∑ i : ι, (u i - v i) ^ 2
        = ∑ i : ι, ((u i) ^ 2 - 2 * (u i * v i) + (v i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i : ι, (u i) ^ 2) - 2 * (∑ i : ι, u i * v i) + ∑ i : ι, (v i) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem realVecNormSq_add {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    realVecNormSq (u + v) = realVecNormSq u + 2 * dotProduct u v + realVecNormSq v := by
  unfold realVecNormSq dotProduct
  calc
    ∑ i : ι, (u i + v i) ^ 2
        = ∑ i : ι, ((u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i : ι, (u i) ^ 2) + 2 * (∑ i : ι, u i * v i) + ∑ i : ι, (v i) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem realVecNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    realVecNorm (u + v) ≤ realVecNorm u + realVecNorm v := by
  have hdot : dotProduct u v ≤ realVecNorm u * realVecNorm v :=
    (le_abs_self _).trans (dotProduct_le_realVecNorm u v)
  have hsq : realVecNorm (u + v) ^ 2 ≤ (realVecNorm u + realVecNorm v) ^ 2 := by
    rw [realVecNorm_sq, realVecNormSq_add]
    have hu := realVecNorm_sq u
    have hv := realVecNorm_sq v
    nlinarith
  nlinarith [realVecNorm_nonneg (u + v), realVecNorm_nonneg u, realVecNorm_nonneg v]

theorem realVecNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    realVecNorm (u - v) ≤ realVecNorm u + realVecNorm v := by
  have hdot : -dotProduct u v ≤ realVecNorm u * realVecNorm v :=
    (neg_le_abs _).trans (dotProduct_le_realVecNorm u v)
  have hsq : realVecNorm (u - v) ^ 2 ≤ (realVecNorm u + realVecNorm v) ^ 2 := by
    rw [realVecNorm_sq, realVecNormSq_sub]
    have hu := realVecNorm_sq u
    have hv := realVecNorm_sq v
    nlinarith
  nlinarith [realVecNorm_nonneg (u - v), realVecNorm_nonneg u, realVecNorm_nonneg v]

/-- Squared Frobenius norm `‖M‖_F² = ∑ i, ∑ j, (M i j)²` of a real rectangular matrix. -/
def realFrobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2

/-- Frobenius norm `‖M‖_F = √(‖M‖_F²)` of a real rectangular matrix. -/
def realFrobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (realFrobNormSq M)

theorem realFrobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ realFrobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem realFrobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ realFrobNorm M :=
  Real.sqrt_nonneg _

theorem realFrobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    realFrobNorm M ^ 2 = realFrobNormSq M :=
  Real.sq_sqrt (realFrobNormSq_nonneg M)

/-- Operator-norm-boundedness of a real matrix `M` by Frobenius norm:
`‖M *ᵥ v‖₂ ≤ ‖M‖_F ‖v‖₂`. -/
theorem realVecNorm_mulVec_le_frob {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    realVecNorm (M *ᵥ v) ≤ realFrobNorm M * realVecNorm v := by
  have hsq : realVecNormSq (M *ᵥ v) ≤ realFrobNormSq M * realVecNormSq v := by
    unfold realVecNormSq realFrobNormSq
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
  have hsq' : realVecNorm (M *ᵥ v) ^ 2 ≤ (realFrobNorm M * realVecNorm v) ^ 2 := by
    rw [realVecNorm_sq, mul_pow, realFrobNorm_sq, realVecNorm_sq]
    exact hsq
  nlinarith [realVecNorm_nonneg (M *ᵥ v), mul_nonneg (realFrobNorm_nonneg M) (realVecNorm_nonneg v)]

/-- Frobenius norm submultiplicativity under a spectral operator-norm bound:
if `∀ v, ‖A *ᵥ v‖₂ ≤ c * ‖v‖₂` (`c ≥ 0`), then `‖A * B‖_F ≤ c * ‖B‖_F`. -/
theorem realFrobNorm_mul_le_of_opBound {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (A : Matrix m r ℝ) (B : Matrix r p ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ v : r → ℝ, realVecNorm (A *ᵥ v) ≤ c * realVecNorm v) :
    realFrobNorm (A * B) ≤ c * realFrobNorm B := by
  have hsq : realFrobNormSq (A * B) ≤ c ^ 2 * realFrobNormSq B := by
    have hAB : realFrobNormSq (A * B) = ∑ j : p, realVecNormSq (A *ᵥ fun k => B k j) := by
      unfold realFrobNormSq realVecNormSq
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hB : realFrobNormSq B = ∑ j : p, realVecNormSq (fun k => B k j) := by
      unfold realFrobNormSq realVecNormSq
      exact Finset.sum_comm
    rw [hAB, hB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hj := pow_le_pow_left₀ (realVecNorm_nonneg _) (hA (fun k => B k j)) 2
    rw [realVecNorm_sq, mul_pow, realVecNorm_sq] at hj
    exact hj
  have hsq' : realFrobNorm (A * B) ^ 2 ≤ (c * realFrobNorm B) ^ 2 := by
    rw [realFrobNorm_sq, mul_pow, realFrobNorm_sq]
    exact hsq
  nlinarith [realFrobNorm_nonneg (A * B), mul_nonneg hc (realFrobNorm_nonneg B)]

/-- Standard Frobenius submultiplicativity `‖A * B‖_F ≤ ‖A‖_F ‖B‖_F` (Appendix D.4 Eq. (D43)). -/
theorem realFrobNorm_mul_le {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (A : Matrix m r ℝ) (B : Matrix r p ℝ) :
    realFrobNorm (A * B) ≤ realFrobNorm A * realFrobNorm B :=
  realFrobNorm_mul_le_of_opBound A B (realFrobNorm_nonneg A) (realVecNorm_mulVec_le_frob A)

/-- Entrywise-to-Frobenius norm conversion: if `|M i j| ≤ ε` for all `i, j`, then
`‖M‖_F ≤ √(|m| · |n|) · ε` (used in Appendix D.3 lines 1982–1986). -/
theorem realFrobNorm_le_of_entrywise {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hM : ∀ i j, |M i j| ≤ ε) :
    realFrobNorm M ≤ Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * ε := by
  have hsq : realFrobNormSq M ≤ (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * ε ^ 2 := by
    unfold realFrobNormSq
    calc
      ∑ i : m, ∑ j : n, (M i j) ^ 2
          ≤ ∑ _i : m, ∑ _j : n, ε ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have h := pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
        rwa [sq_abs] at h
      _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * ε ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hsq' : realFrobNorm M ^ 2 ≤ (Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * ε) ^ 2 := by
    rw [realFrobNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  nlinarith [realFrobNorm_nonneg M,
    mul_nonneg (Real.sqrt_nonneg ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) hε]

/-- Normal equations for any least-squares minimizer `v̂ : r → ℝ` of `x ↦ ‖M *ᵥ x - y‖₂²`:
`∀ u, dotProduct (M *ᵥ u) (M *ᵥ v̂ - y) = 0`. -/
theorem leastSquares_orthogonal_residual {m r : Type*} [Fintype m] [Fintype r]
    (M : Matrix m r ℝ) (vhat : r → ℝ) (yvec : m → ℝ)
    (hmin : ∀ x : r → ℝ, realVecNormSq (M *ᵥ vhat - yvec) ≤ realVecNormSq (M *ᵥ x - yvec))
    (u : r → ℝ) :
    dotProduct (M *ᵥ u) (M *ᵥ vhat - yvec) = 0 := by
  by_contra hne
  let rvec : m → ℝ := M *ᵥ vhat - yvec
  let w : m → ℝ := M *ᵥ u
  have hw_pos : 0 < realVecNormSq w := by
    by_contra h0
    have hw0 : realVecNormSq w = 0 := le_antisymm (not_lt.mp h0) (realVecNormSq_nonneg w)
    have hzero : ∀ i : m, w i = 0 := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hw0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    apply hne
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro i _
    change w i * rvec i = 0
    rw [hzero i, zero_mul]
  let t : ℝ := -dotProduct w rvec / realVecNormSq w
  have hle := hmin (vhat + t • u)
  have hdiff : M *ᵥ (vhat + t • u) - yvec = rvec + t • w := by
    ext i
    simp only [rvec, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    ring
  rw [hdiff, realVecNormSq_add] at hle
  have hsmul_sq : realVecNormSq (t • w) = t ^ 2 * realVecNormSq w := by
    unfold realVecNormSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  have hsmul_dot : dotProduct rvec (t • w) = t * dotProduct w rvec := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsmul_sq, hsmul_dot] at hle
  have hcalc : 2 * (t * dotProduct w rvec) + t ^ 2 * realVecNormSq w =
      -(dotProduct w rvec) ^ 2 / realVecNormSq w := by
    dsimp only [t]
    field_simp [hw_pos.ne']
    ring
  have hneg : -(dotProduct w rvec) ^ 2 / realVecNormSq w < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos (sq_pos_of_ne_zero hne) hw_pos
  linarith

/-- Appendix D.3, Lemma 1 (p. 22, `[149, Thm. 3.48]`): exact perturbed least-squares stability.
For a full-column-rank matrix `A` with minimum singular value lower bound `s_min > 0`
(`∀ x, s_min ‖x‖₂ ≤ ‖A x‖₂`, i.e., `‖A†‖ = 1 / s_min`), perturbation `ΔA` with
`‖ΔA‖_op ≤ ε₁ ≤ s_min / 2`, exact solution `A v = b`, and least-squares minimizer `v̂` of
`‖(A + ΔA) x - (b + Δb)‖₂²`, proves the exact constant-2 bound
`‖v̂ - v‖₂ ≤ (2 / s_min) * (ε₁ ‖v‖₂ + ‖Δb‖₂)`. -/
theorem lemma_1_perturbed_least_squares {m r : Type*} [Fintype m] [Fintype r]
    (A ΔA : Matrix m r ℝ) (b Δb : m → ℝ) (v vhat : r → ℝ)
    {s_min ε₁ : ℝ} (hs : 0 < s_min) (hε₁_half : ε₁ ≤ s_min / 2)
    (hs_lb : ∀ x : r → ℝ, s_min * realVecNorm x ≤ realVecNorm (A *ᵥ x))
    (hΔA : ∀ x : r → ℝ, realVecNorm (ΔA *ᵥ x) ≤ ε₁ * realVecNorm x)
    (hAv : A *ᵥ v = b)
    (hmin : ∀ x : r → ℝ,
      realVecNormSq ((A + ΔA) *ᵥ vhat - (b + Δb)) ≤ realVecNormSq ((A + ΔA) *ᵥ x - (b + Δb))) :
    realVecNorm (vhat - v) ≤ (2 / s_min) * (ε₁ * realVecNorm v + realVecNorm Δb) := by
  have horth := leastSquares_orthogonal_residual (A + ΔA) vhat (b + Δb) hmin (vhat - v)
  let rvec : m → ℝ := (A + ΔA) *ᵥ vhat - (b + Δb)
  let w : m → ℝ := (A + ΔA) *ᵥ (vhat - v)
  have hpyth_vec : (A + ΔA) *ᵥ v - (b + Δb) = rvec - w := by
    ext i
    simp only [rvec, w, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  have hpyth : realVecNormSq ((A + ΔA) *ᵥ v - (b + Δb)) = realVecNormSq rvec + realVecNormSq w := by
    rw [hpyth_vec, realVecNormSq_sub]
    have hcomm : dotProduct rvec w = dotProduct w rvec := by
      unfold dotProduct; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, horth]
    ring
  have hw_le_rhs : realVecNorm w ≤ realVecNorm ((A + ΔA) *ᵥ v - (b + Δb)) := by
    have hsq : realVecNormSq w ≤ realVecNormSq ((A + ΔA) *ᵥ v - (b + Δb)) := by
      linarith [realVecNormSq_nonneg rvec]
    exact Real.sqrt_le_sqrt hsq
  have hrhs_eq : (A + ΔA) *ᵥ v - (b + Δb) = ΔA *ᵥ v - Δb := by
    ext i
    have h1 := congrFun hAv i
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply]
    linarith
  have hrhs_le : realVecNorm ((A + ΔA) *ᵥ v - (b + Δb)) ≤ ε₁ * realVecNorm v + realVecNorm Δb := by
    rw [hrhs_eq]
    exact (realVecNorm_sub_le (ΔA *ᵥ v) Δb).trans (add_le_add (hΔA v) le_rfl)
  have hw_lb : (s_min / 2) * realVecNorm (vhat - v) ≤ realVecNorm w := by
    have hAw : A *ᵥ (vhat - v) = w - ΔA *ᵥ (vhat - v) := by
      ext i
      simp only [w, Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply]
      ring
    have htri : realVecNorm (A *ᵥ (vhat - v)) ≤ realVecNorm w + realVecNorm (ΔA *ᵥ (vhat - v)) := by
      rw [hAw]
      exact realVecNorm_sub_le w (ΔA *ᵥ (vhat - v))
    have h1 := hs_lb (vhat - v)
    have h2 := hΔA (vhat - v)
    nlinarith [realVecNorm_nonneg (vhat - v)]
  have hcomb : (s_min / 2) * realVecNorm (vhat - v) ≤ ε₁ * realVecNorm v + realVecNorm Δb :=
    hw_lb.trans (hw_le_rhs.trans hrhs_le)
  have h2s : 0 < 2 / s_min := div_pos (by norm_num) hs
  have hmul := mul_le_mul_of_nonneg_left hcomb h2s.le
  have hcancel : (2 / s_min) * ((s_min / 2) * realVecNorm (vhat - v)) = realVecNorm (vhat - v) := by
    field_simp [hs.ne']
  linarith

/-- Appendix D.3, Proposition 4 Eq. (D24) (deterministic core-wise perturbation bound):
for any site core `G_k : (Fin rL × Fin 4) × Fin rR` solving `G_k(α, i, :) · Z_k = B_k(α, i, :)`
and perturbed core `Ĝ_k` obtained via least squares from `(Ẑ_k, B̂_k)` with
`‖Z_k - Ẑ_k‖_op ≤ ε₁ ≤ s_min / 2`, `‖B_k - B̂_k‖_F ≤ ε₂`, `2 / s_min ≤ c_Z`, and `‖G_k‖_F ≤ c_G`,
proves exact Eq. (D24): `‖Ĝ_k - G_k‖_F² ≤ 2 c_Z² (c_G² ε₁² + ε₂²)`. -/
theorem proposition_4_local_deterministic_eqD24 {rL rR : ℕ}
    (G_k Ghat_k B_k Bhat_k : Matrix (Fin rL × Fin 4) (Fin rR) ℝ)
    (Z_k Zhat_k : Matrix (Fin rR) (Fin rR) ℝ)
    {s_min ε₁ ε₂ c_Z c_G : ℝ}
    (hs : 0 < s_min) (hε₁_half : ε₁ ≤ s_min / 2)
    (hcZ : 2 / s_min ≤ c_Z) (hcG : realFrobNorm G_k ≤ c_G)
    (hs_lb : ∀ x : Fin rR → ℝ, s_min * realVecNorm x ≤ realVecNorm (Z_kᵀ *ᵥ x))
    (hZ_err : ∀ x : Fin rR → ℝ, realVecNorm ((Zhat_kᵀ - Z_kᵀ) *ᵥ x) ≤ ε₁ * realVecNorm x)
    (hB_err : realFrobNorm (Bhat_k - B_k) ≤ ε₂)
    (hexact : ∀ row : Fin rL × Fin 4, Z_kᵀ *ᵥ G_k row = B_k row)
    (hls : ∀ (row : Fin rL × Fin 4) (x : Fin rR → ℝ),
      realVecNormSq (Zhat_kᵀ *ᵥ Ghat_k row - Bhat_k row) ≤
        realVecNormSq (Zhat_kᵀ *ᵥ x - Bhat_k row)) :
    realFrobNormSq (Ghat_k - G_k) ≤ 2 * c_Z ^ 2 * (c_G ^ 2 * ε₁ ^ 2 + ε₂ ^ 2) := by
  have hZsplit : Zhat_kᵀ = Z_kᵀ + (Zhat_kᵀ - Z_kᵀ) := by ext i j; simp
  have hrow : ∀ row : Fin rL × Fin 4,
      realVecNormSq (Ghat_k row - G_k row) ≤
        2 * (2 / s_min) ^ 2 * (ε₁ ^ 2 * realVecNormSq (G_k row) + realVecNormSq (Bhat_k row - B_k row)) := by
    intro row
    have hBsplit : Bhat_k row = B_k row + (Bhat_k row - B_k row) := by ext j; simp
    have hmin_row : ∀ x : Fin rR → ℝ,
        realVecNormSq ((Z_kᵀ + (Zhat_kᵀ - Z_kᵀ)) *ᵥ Ghat_k row - (B_k row + (Bhat_k row - B_k row))) ≤
          realVecNormSq ((Z_kᵀ + (Zhat_kᵀ - Z_kᵀ)) *ᵥ x - (B_k row + (Bhat_k row - B_k row))) := by
      intro x
      rw [← hZsplit, ← hBsplit]
      exact hls row x
    have hl1 := lemma_1_perturbed_least_squares Z_kᵀ (Zhat_kᵀ - Z_kᵀ) (B_k row) (Bhat_k row - B_k row)
      (G_k row) (Ghat_k row) hs hε₁_half hs_lb hZ_err (hexact row) hmin_row
    have hsq := pow_le_pow_left₀ (realVecNorm_nonneg _) hl1 2
    rw [realVecNorm_sq, mul_pow] at hsq
    have hcs : (ε₁ * realVecNorm (G_k row) + realVecNorm (Bhat_k row - B_k row)) ^ 2 ≤
        2 * (ε₁ ^ 2 * realVecNormSq (G_k row) + realVecNormSq (Bhat_k row - B_k row)) := by
      have h1 := realVecNorm_sq (G_k row)
      have h2 := realVecNorm_sq (Bhat_k row - B_k row)
      nlinarith [sq_nonneg (ε₁ * realVecNorm (G_k row) - realVecNorm (Bhat_k row - B_k row))]
    calc
      realVecNormSq (Ghat_k row - G_k row)
          ≤ (2 / s_min) ^ 2 * (ε₁ * realVecNorm (G_k row) + realVecNorm (Bhat_k row - B_k row)) ^ 2 := hsq
      _ ≤ (2 / s_min) ^ 2 * (2 * (ε₁ ^ 2 * realVecNormSq (G_k row) + realVecNormSq (Bhat_k row - B_k row))) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = 2 * (2 / s_min) ^ 2 * (ε₁ ^ 2 * realVecNormSq (G_k row) + realVecNormSq (Bhat_k row - B_k row)) := by
          ring
  have hsum_eq : ∀ M : Matrix (Fin rL × Fin 4) (Fin rR) ℝ,
      realFrobNormSq M = ∑ row : Fin rL × Fin 4, realVecNormSq (M row) := fun _ => rfl
  have hGsq : realFrobNormSq G_k ≤ c_G ^ 2 := by
    have h := pow_le_pow_left₀ (realFrobNorm_nonneg G_k) hcG 2
    rwa [realFrobNorm_sq] at h
  have hBsq : realFrobNormSq (Bhat_k - B_k) ≤ ε₂ ^ 2 := by
    have h := pow_le_pow_left₀ (realFrobNorm_nonneg _) hB_err 2
    rwa [realFrobNorm_sq] at h
  have hcZsq : (2 / s_min) ^ 2 ≤ c_Z ^ 2 := pow_le_pow_left₀ (by positivity) hcZ 2
  calc
    realFrobNormSq (Ghat_k - G_k)
        = ∑ row : Fin rL × Fin 4, realVecNormSq (Ghat_k row - G_k row) := rfl
    _ ≤ ∑ row : Fin rL × Fin 4,
          2 * (2 / s_min) ^ 2 * (ε₁ ^ 2 * realVecNormSq (G_k row) + realVecNormSq (Bhat_k row - B_k row)) :=
        Finset.sum_le_sum fun row _ => hrow row
    _ = 2 * (2 / s_min) ^ 2 * (ε₁ ^ 2 * realFrobNormSq G_k + realFrobNormSq (Bhat_k - B_k)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum_eq G_k]
        rfl
    _ ≤ 2 * c_Z ^ 2 * (ε₁ ^ 2 * c_G ^ 2 + ε₂ ^ 2) := by
        have hinner : ε₁ ^ 2 * realFrobNormSq G_k + realFrobNormSq (Bhat_k - B_k) ≤
            ε₁ ^ 2 * c_G ^ 2 + ε₂ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hGsq (sq_nonneg ε₁)) hBsq
        have hinner_nn : 0 ≤ ε₁ ^ 2 * realFrobNormSq G_k + realFrobNormSq (Bhat_k - B_k) := by
          have := realFrobNormSq_nonneg G_k
          have := realFrobNormSq_nonneg (Bhat_k - B_k)
          positivity
        have h2c : 2 * (2 / s_min) ^ 2 ≤ 2 * c_Z ^ 2 := by linarith
        exact mul_le_mul h2c hinner hinner_nn (by positivity)
    _ = 2 * c_Z ^ 2 * (c_G ^ 2 * ε₁ ^ 2 + ε₂ ^ 2) := by ring

/-- Algebraic calibration of Proposition 4 Eq. (D25): choosing entrywise sketch tolerance
`ε̃ = ε / √(2 c_Z² r_max² (c_G² + 4))` for `ε ∈ (0, 1]`, `c_Z ≥ max(1, 2 / s_min)`, `c_G ≥ 1`,
`r_max ≥ 1` automatically ensures both `r_max ε̃ ≤ s_min / 2` and
`2 c_Z² (c_G² (r_max ε̃)² + (2 r_max ε̃)²) = ε²`. -/
theorem proposition_4_calibration_eqD25 {r_max : ℕ} (hr : 1 ≤ r_max)
    {s_min c_Z c_G ε : ℝ} (hs : 0 < s_min) (hcZ1 : 1 ≤ c_Z) (hcZs : 2 / s_min ≤ c_Z)
    (hcG1 : 1 ≤ c_G) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    let ε_tilde := ε / Real.sqrt (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4))
    0 < ε_tilde ∧
    (r_max : ℝ) * ε_tilde ≤ s_min / 2 ∧
    2 * c_Z ^ 2 * (c_G ^ 2 * ((r_max : ℝ) * ε_tilde) ^ 2 + (2 * (r_max : ℝ) * ε_tilde) ^ 2) = ε ^ 2 := by
  intro ε_tilde
  have hr_pos : (0 : ℝ) < (r_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcZ_pos : 0 < c_Z := by linarith
  have hrad_pos : 0 < 2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4)) :=
    Real.sqrt_pos.mpr hrad_pos
  refine ⟨div_pos hε_pos hsqrt_pos, ?_, ?_⟩
  · have h2cZ_le : 2 * (r_max : ℝ) * ε ≤ s_min * Real.sqrt (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4)) := by
      have hsq_lhs : (2 * (r_max : ℝ) * ε) ^ 2 ≤
          (s_min * Real.sqrt (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le]
        have hs_cZ : 2 ≤ s_min * c_Z := by linarith [(div_le_iff₀ hs).mp hcZs]
        have hs2_cZ2 : 4 ≤ s_min ^ 2 * c_Z ^ 2 := by nlinarith
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have h4 : 4 * (r_max : ℝ) ^ 2 * ε ^ 2 ≤ 4 * (r_max : ℝ) ^ 2 := by nlinarith
        have h10 : 4 * (r_max : ℝ) ^ 2 ≤ 2 * (s_min ^ 2 * c_Z ^ 2) * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4) := by
          have hcG2 : (5 : ℝ) ≤ c_G ^ 2 + 4 := by nlinarith
          have h20 : (40 : ℝ) ≤ 2 * (s_min ^ 2 * c_Z ^ 2) * (c_G ^ 2 + 4) := by nlinarith
          nlinarith [sq_nonneg (r_max : ℝ)]
        nlinarith
      nlinarith [mul_nonneg hs.le hsqrt_pos.le, mul_nonneg (show 0 ≤ 2 * (r_max : ℝ) by positivity) hε_pos.le]
    dsimp only [ε_tilde]
    rw [mul_div_assoc', div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · dsimp only [ε_tilde]
    have hsq : ε_tilde ^ 2 = ε ^ 2 / (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4)) := by
      dsimp only [ε_tilde]
      rw [div_pow, Real.sq_sqrt hrad_pos.le]
    have hrew :
        2 * c_Z ^ 2 * (c_G ^ 2 * ((r_max : ℝ) * ε_tilde) ^ 2 + (2 * (r_max : ℝ) * ε_tilde) ^ 2) =
          (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4)) * ε_tilde ^ 2 := by ring
    rw [hrew, hsq, mul_div_cancel₀ _ hrad_pos.ne']

/-! ### Part 2: Appendix D.4 Lemma 2 (Tensor-Train Perturbation Stability, Eqs. (D30)–(D40)) -/

/-- Appendix D.4 Eq. (D36): matrix-product relative perturbation bound.
If `A` has minimum singular value lower bound `s_min > 0` (`∀ v, s_min ‖v‖₂ ≤ ‖A v‖₂`, i.e.,
`‖A†‖ = 1 / s_min`) and `‖(A - Â) v‖₂ ≤ δ_A ‖v‖₂`, then for EVERY conformable matrix `B`,
`‖(A - Â) B‖_F ≤ (δ_A / s_min) ‖A B‖_F`. -/
theorem eqD36_matrix_relative_perturbation {m r L : Type*} [Fintype m] [Fintype r] [Fintype L]
    (A Ahat : Matrix m r ℝ) (B : Matrix r L ℝ)
    {s_min δ_A : ℝ} (hs : 0 < s_min) (hδ : 0 ≤ δ_A)
    (hs_lb : ∀ v : r → ℝ, s_min * realVecNorm v ≤ realVecNorm (A *ᵥ v))
    (hdiff : ∀ v : r → ℝ, realVecNorm ((A - Ahat) *ᵥ v) ≤ δ_A * realVecNorm v) :
    realFrobNorm ((A - Ahat) * B) ≤ (δ_A / s_min) * realFrobNorm (A * B) := by
  have hB_lb : s_min * realFrobNorm B ≤ realFrobNorm (A * B) := by
    have hsq : s_min ^ 2 * realFrobNormSq B ≤ realFrobNormSq (A * B) := by
      have hAB : realFrobNormSq (A * B) = ∑ j : L, realVecNormSq (A *ᵥ fun k => B k j) := by
        unfold realFrobNormSq realVecNormSq
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hB : realFrobNormSq B = ∑ j : L, realVecNormSq (fun k => B k j) := by
        unfold realFrobNormSq realVecNormSq
        exact Finset.sum_comm
      rw [hAB, hB, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hj := pow_le_pow_left₀ (mul_nonneg hs.le (realVecNorm_nonneg _)) (hs_lb (fun k => B k j)) 2
      rw [mul_pow, realVecNorm_sq, realVecNorm_sq] at hj
      exact hj
    have hsq' : (s_min * realFrobNorm B) ^ 2 ≤ realFrobNorm (A * B) ^ 2 := by
      rw [mul_pow, realFrobNorm_sq, realFrobNorm_sq]
      exact hsq
    nlinarith [mul_nonneg hs.le (realFrobNorm_nonneg B), realFrobNorm_nonneg (A * B)]
  have htop : realFrobNorm ((A - Ahat) * B) ≤ δ_A * realFrobNorm B :=
    realFrobNorm_mul_le_of_opBound (A - Ahat) B hδ hdiff
  have hB_le : realFrobNorm B ≤ realFrobNorm (A * B) / s_min := (le_div_iff₀ hs).mpr (by linarith)
  calc
    realFrobNorm ((A - Ahat) * B) ≤ δ_A * realFrobNorm B := htop
    _ ≤ δ_A * (realFrobNorm (A * B) / s_min) := mul_le_mul_of_nonneg_left hB_le hδ
    _ = (δ_A / s_min) * realFrobNorm (A * B) := by ring

/-- Elementary exponential bound used in Lemma 2 & Proposition 5 (pp. 27–28):
for every `x ∈ [0, 1]`, `exp x ≤ 1 + 2 x`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hconv : Real.exp x ≤ (1 - x) * Real.exp 0 + x * Real.exp 1 := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show 0 ≤ 1 - x by linarith) hx0 (by ring)
    simpa [smul_eq_mul] using h
  rw [Real.exp_zero, mul_one] at hconv
  nlinarith

/-- Core induction recurrence of Appendix D.4 Lemma 2 (p. 27):
if `b_k ≥ 0` satisfies `b_k ≤ α (∑_{l < k} b_l + D_norm)` for all `k < d` (with `α ≥ 0, D_norm ≥ 0`),
then `b_k ≤ α (1 + α)^k D_norm`, `∑_{k < d} b_k ≤ ((1 + α)^d - 1) D_norm`, and whenever `d α ≤ 1`,
`∑_{k < d} b_k ≤ 2 d α D_norm`. -/
theorem lemma_2_telescoping_recurrence {d : ℕ} (b : Fin d → ℝ) {α D_norm : ℝ}
    (hα : 0 ≤ α) (hD : 0 ≤ D_norm)
    (hrec : ∀ k : Fin d, b k ≤ α * ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k.val), b j) + D_norm)) :
    (∀ k : Fin d, b k ≤ α * (1 + α) ^ k.val * D_norm) ∧
    (∑ k : Fin d, b k) ≤ ((1 + α) ^ d - 1) * D_norm ∧
    ((d : ℝ) * α ≤ 1 → (∑ k : Fin d, b k) ≤ 2 * (d : ℝ) * α * D_norm) := by
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, α * (1 + α) ^ i = (1 + α) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hpt : ∀ (m : ℕ) (hm : m < d), b ⟨m, hm⟩ ≤ α * (1 + α) ^ m * D_norm := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hsub :
          (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < m), b j) ≤
            ((1 + α) ^ m - 1) * D_norm := by
        have hbij :
            (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < m), b j) =
              ∑ i ∈ Finset.range m, if hi : i < d then b ⟨i, hi⟩ else 0 := by
          symm
          apply Finset.sum_nbij'
            (fun i => if hi : i < d then ⟨i, hi⟩ else ⟨0, by omega⟩)
            (fun j => j.val)
          · intro i hi
            have him : i < m := Finset.mem_range.mp hi
            have hid : i < d := lt_trans him hm
            simp [hid, him]
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro i hi
            have him : i < m := Finset.mem_range.mp hi
            have hid : i < d := lt_trans him hm
            simp [hid]
          · intro j _
            simp [j.isLt]
          · intro i hi
            have him : i < m := Finset.mem_range.mp hi
            have hid : i < d := lt_trans him hm
            simp [hid]
        rw [hbij]
        calc
          ∑ i ∈ Finset.range m, (if hi : i < d then b ⟨i, hi⟩ else 0)
              ≤ ∑ i ∈ Finset.range m, α * (1 + α) ^ i * D_norm := by
            apply Finset.sum_le_sum
            intro i hi
            have him : i < m := Finset.mem_range.mp hi
            have hid : i < d := lt_trans him hm
            simp only [hid, dite_true]
            exact ih i him hid
          _ = (∑ i ∈ Finset.range m, α * (1 + α) ^ i) * D_norm := (Finset.sum_mul _ _ _).symm
          _ = ((1 + α) ^ m - 1) * D_norm := by rw [hgeom m]
      have hk := hrec ⟨m, hm⟩
      calc
        b ⟨m, hm⟩ ≤ α * ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < m), b j) + D_norm) := hk
        _ ≤ α * (((1 + α) ^ m - 1) * D_norm + D_norm) :=
          mul_le_mul_of_nonneg_left (add_le_add hsub le_rfl) hα
        _ = α * (1 + α) ^ m * D_norm := by ring
  have hpt_fin : ∀ k : Fin d, b k ≤ α * (1 + α) ^ k.val * D_norm := fun k => hpt k.val k.isLt
  have hsum : (∑ k : Fin d, b k) ≤ ((1 + α) ^ d - 1) * D_norm := by
    calc
      ∑ k : Fin d, b k ≤ ∑ k : Fin d, α * (1 + α) ^ k.val * D_norm :=
        Finset.sum_le_sum fun k _ => hpt_fin k
      _ = (∑ k : Fin d, α * (1 + α) ^ k.val) * D_norm := (Finset.sum_mul _ _ _).symm
      _ = (∑ i ∈ Finset.range d, α * (1 + α) ^ i) * D_norm := by
        rw [Fin.sum_univ_eq_sum_range (fun i => α * (1 + α) ^ i) d]
      _ = ((1 + α) ^ d - 1) * D_norm := by rw [hgeom d]
  refine ⟨hpt_fin, hsum, fun hdα => ?_⟩
  have h1 : (1 + α) ^ d ≤ Real.exp ((d : ℝ) * α) := by
    calc
      (1 + α) ^ d ≤ (Real.exp α) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) d
      _ = Real.exp ((d : ℝ) * α) := (Real.exp_nat_mul α d).symm
  have h2 : Real.exp ((d : ℝ) * α) ≤ 1 + 2 * ((d : ℝ) * α) :=
    exp_le_one_add_two_mul (by positivity) hdα
  have h3 : (1 + α) ^ d - 1 ≤ 2 * (d : ℝ) * α := by linarith
  exact hsum.trans (mul_le_mul_of_nonneg_right h3 hD)

/-- Appendix D.4, Lemma 2 (Eqs. (D30)–(D40), Tensor-Train Perturbation Stability):
for a telescoping chain `D_0, D_1, …, D_d` of tensors in `ι → ℝ` with `D_0 = D` and `D_d = D̃`,
where each single-site swap `D_{k+1} - D_k` satisfies the unfolding Eq. (D36)–(D40) bound
`‖D_{k+1} - D_k‖_F ≤ c_F ε (‖D_k - D‖_F + ‖D‖_F)` (`c_F ≥ 0, ε ≥ 0`), proves exact Eq. (D32):
`‖D - D̃‖_F ≤ ((1 + c_F ε)^d - 1) ‖D‖_F`, and when `d c_F ε ≤ 1`,
`‖D - D̃‖_F ≤ 2 d c_F ε ‖D‖_F`. -/
theorem lemma_2_tt_perturbation_stability {ι : Type*} [Fintype ι] {d : ℕ}
    (D : Fin (d + 1) → ι → ℝ) {c_F ε : ℝ} (hcF : 0 ≤ c_F) (hε : 0 ≤ ε)
    (hstep : ∀ k : Fin d,
      realVecNorm (D k.succ - D k.castSucc) ≤
        c_F * ε * (realVecNorm (D k.castSucc - D 0) + realVecNorm (D 0))) :
    realVecNorm (D (Fin.last d) - D 0) ≤ ((1 + c_F * ε) ^ d - 1) * realVecNorm (D 0) ∧
    ((d : ℝ) * (c_F * ε) ≤ 1 →
      realVecNorm (D (Fin.last d) - D 0) ≤ 2 * (d : ℝ) * c_F * ε * realVecNorm (D 0)) := by
  let b : Fin d → ℝ := fun k => realVecNorm (D k.succ - D k.castSucc)
  have htri_prefix : ∀ (m : ℕ) (hm : m ≤ d),
      realVecNorm (D ⟨m, by omega⟩ - D 0) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < m), b j := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (d + 1)) = 0 := rfl
      rw [h0, sub_self]
      have hzero : realVecNorm (0 : ι → ℝ) = 0 := by simp [realVecNorm, realVecNormSq]
      rw [hzero]
      exact Finset.sum_nonneg fun _ _ => realVecNorm_nonneg _
    | succ m ih =>
      intro hm
      have hsplit : D ⟨m + 1, by omega⟩ - D 0 =
          (D ⟨m + 1, by omega⟩ - D ⟨m, by omega⟩) + (D ⟨m, by omega⟩ - D 0) := by
        ext x; simp
      have hfilt :
          Finset.univ.filter (fun j : Fin d => j.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin d => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, by omega⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.val < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, hsplit]
      have hstep_tri := realVecNorm_add_le
        (D ⟨m + 1, by omega⟩ - D ⟨m, by omega⟩) (D ⟨m, by omega⟩ - D 0)
      have hb_eq : b ⟨m, by omega⟩ = realVecNorm (D ⟨m + 1, by omega⟩ - D ⟨m, by omega⟩) := rfl
      rw [hb_eq]
      exact hstep_tri.trans (add_le_add le_rfl (ih (by omega)))
  have hrec : ∀ k : Fin d,
      b k ≤ (c_F * ε) * ((∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k.val), b j) +
        realVecNorm (D 0)) := by
    intro k
    have h1 := hstep k
    have h2 : realVecNorm (D k.castSucc - D 0) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k.val), b j :=
      htri_prefix k.val k.isLt.le
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (mul_nonneg hcF hε))
  have hlem := lemma_2_telescoping_recurrence b (mul_nonneg hcF hε) (realVecNorm_nonneg (D 0)) hrec
  have htot : realVecNorm (D (Fin.last d) - D 0) ≤ ∑ k : Fin d, b k := by
    have h := htri_prefix d le_rfl
    have hfilt_all : Finset.univ.filter (fun j : Fin d => j.val < d) = Finset.univ := by
      ext j; simp
    rw [hfilt_all] at h
    exact h
  refine ⟨htot.trans hlem.2.1, fun hsmall => ?_⟩
  have h2 := htot.trans (hlem.2.2 hsmall)
  linarith [show 2 * (d : ℝ) * (c_F * ε) * realVecNorm (D 0) =
    2 * (d : ℝ) * c_F * ε * realVecNorm (D 0) by ring]

/-! ### Part 3: Block merging, Proposition 5 (Eqs. (D41)–(D44)), and Section 2.1 Proposition 1 -/

/-- Frobenius coin partition used in Appendix D.4 Proposition 5 (pp. 27, 29):
for every `L ≥ 1` and `n > L²`, there exist `a, b : ℕ` with `n = a L + b (L + 1)`,
`1 ≤ a + b`, and `(a + b) (L + 1) ≤ 2 n`. -/
theorem frobenius_coin_partition {L n : ℕ} (hL : 1 ≤ L) (hn : L ^ 2 < n) :
    ∃ a b : ℕ, n = a * L + b * (L + 1) ∧ 1 ≤ a + b ∧ (a + b) * (L + 1) ≤ 2 * n := by
  let q := n / L
  let r := n % L
  have hr_lt : r < L := Nat.mod_lt n (by omega)
  have hdiv : q * L + r = n := by
    dsimp only [q, r]
    have := Nat.div_add_mod n L
    linarith [mul_comm L (n / L)]
  have hq_ge : L ≤ q := by
    have : L * L < n := by simpa [sq] using hn
    exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by omega)
  refine ⟨q - r, r, ?_, ?_, ?_⟩
  · have h1 : (q - r) * L + r * (L + 1) = (q - r) * L + r * L + r := by ring
    rw [h1, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    exact hdiv.symm
  · omega
  · rw [Nat.sub_add_cancel (by omega)]
    have hq_le_n : q ≤ n := Nat.div_le_self n L
    have hqL_le : q * L ≤ n := by omega
    calc
      q * (L + 1) = q * L + q := by ring
      _ ≤ n + n := Nat.add_le_add hqL_le hq_le_n
      _ = 2 * n := by ring

/-- Prefix real matrix chain product `M_0 M_1 ⋯ M_{m-1}` for arbitrary compatible rectangular
dimensions `r : ℕ → ℕ`. -/
def realRectChainProd (r : ℕ → ℕ)
    (M : ∀ k : ℕ, Matrix (Fin (r k)) (Fin (r (k + 1))) ℝ) :
    (m : ℕ) → Matrix (Fin (r 0)) (Fin (r m)) ℝ
  | 0 => 1
  | m + 1 => realRectChainProd r M m * M m

/-- Appendix D.4 Eq. (D43): Frobenius submultiplicativity for an arbitrary `K`-factor matrix chain
(`K ≥ 1`): `‖M_0 ⋯ M_{K-1}‖_F ≤ ∏_{k < K} ‖M_k‖_F`. -/
theorem eqD43_chain_frobNorm_le (r : ℕ → ℕ)
    (M : ∀ k : ℕ, Matrix (Fin (r k)) (Fin (r (k + 1))) ℝ) :
    ∀ (m : ℕ),
      realFrobNorm (realRectChainProd r M (m + 1)) ≤
        ∏ k : Fin (m + 1), realFrobNorm (M k.val)
  | 0 => by
    simp [realRectChainProd, Matrix.one_mul]
  | m + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      realFrobNorm (realRectChainProd r M (m + 1) * M (m + 1))
          ≤ realFrobNorm (realRectChainProd r M (m + 1)) * realFrobNorm (M (m + 1)) :=
        realFrobNorm_mul_le _ _
      _ ≤ (∏ k : Fin (m + 1), realFrobNorm (M k.val)) * realFrobNorm (M (m + 1)) :=
        mul_le_mul_of_nonneg_right (eqD43_chain_frobNorm_le r M m) (realFrobNorm_nonneg _)

/-- Appendix D.4 Eqs. (D41) & (D44): binomial multilinear perturbation bound.
For `K ≥ 1`, `ζ ≥ 1`, `0 ≤ γ ≤ ζ / K`,
`(γ + ζ)^K - ζ^K ≤ 2 K γ ζ^(K - 1)`.
Specializing `ζ = c_G ≥ 1`, `K ≤ L + 1`, `γ = ε₃ ≤ c_G / (L + 1)` yields exact Eq. (D41):
`(ε₃ + c_G)^K - c_G^K ≤ 2 (L + 1) c_G^L ε₃`. -/
theorem eqD44_binomial_perturbation_bound {K : ℕ} (hK : 1 ≤ K) {ζ γ : ℝ}
    (hζ : 0 < ζ) (hγ0 : 0 ≤ γ) (hγ_le : γ ≤ ζ / (K : ℝ)) :
    (γ + ζ) ^ K - ζ ^ K ≤ 2 * (K : ℝ) * γ * ζ ^ (K - 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_le1 : (K : ℝ) * (γ / ζ) ≤ 1 := by
    have h1 : (K : ℝ) * γ ≤ ζ := (le_div_iff₀ hK_pos).mp hγ_le |> fun h => by linarith
    rw [← mul_div_assoc, div_le_one hζ]
    exact h1
  have hfact : (γ + ζ) ^ K - ζ ^ K = ζ ^ K * ((1 + γ / ζ) ^ K - 1) := by
    have h1 : γ + ζ = ζ * (1 + γ / ζ) := by field_simp [hζ.ne']; ring
    rw [h1, mul_pow]
    ring
  have h1 : (1 + γ / ζ) ^ K ≤ Real.exp ((K : ℝ) * (γ / ζ)) := by
    calc
      (1 + γ / ζ) ^ K ≤ (Real.exp (γ / ζ)) ^ K :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (γ / ζ)]) K
      _ = Real.exp ((K : ℝ) * (γ / ζ)) := (Real.exp_nat_mul _ K).symm
  have h2 : Real.exp ((K : ℝ) * (γ / ζ)) - 1 ≤ 2 * ((K : ℝ) * (γ / ζ)) := by
    linarith [exp_le_one_add_two_mul (by positivity : 0 ≤ (K : ℝ) * (γ / ζ)) hratio_le1]
  have hpow : ζ ^ K = ζ ^ (K - 1) * ζ := by
    cases K with
    | zero => omega
    | succ m => simp [pow_succ]
  calc
    (γ + ζ) ^ K - ζ ^ K = ζ ^ K * ((1 + γ / ζ) ^ K - 1) := hfact
    _ ≤ ζ ^ K * (2 * ((K : ℝ) * (γ / ζ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (K : ℝ) * γ * ζ ^ (K - 1) := by
      rw [hpow]
      field_simp [hζ.ne']

/-- Exact Eq. (D41) block-merge specialization of `eqD44_binomial_perturbation_bound`:
for block size `1 ≤ K ≤ L + 1`, `c_G ≥ 1`, and `0 ≤ ε₃ ≤ c_G / (L + 1)`,
`(ε₃ + c_G)^K - c_G^K ≤ 2 (L + 1) c_G^L ε₃`. -/
theorem eqD41_merged_block_bound {K L : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L + 1)
    {c_G ε₃ : ℝ} (hcG : 1 ≤ c_G) (hε₃0 : 0 ≤ ε₃) (hε₃_le : ε₃ ≤ c_G / ((L + 1 : ℕ) : ℝ)) :
    (ε₃ + c_G) ^ K - c_G ^ K ≤ 2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε₃ := by
  have hK_le : (K : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hKL
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε₃_K : ε₃ ≤ c_G / (K : ℝ) :=
    hε₃_le.trans (div_le_div_of_nonneg_left (by linarith) hK_pos hK_le)
  have hbase := eqD44_binomial_perturbation_bound hK1 (by linarith : 0 < c_G) hε₃0 hε₃_K
  have hpow_le : c_G ^ (K - 1) ≤ c_G ^ L := pow_le_pow_right₀ hcG (by omega)
  calc
    (ε₃ + c_G) ^ K - c_G ^ K ≤ 2 * (K : ℝ) * ε₃ * c_G ^ (K - 1) := hbase
    _ ≤ 2 * ((L + 1 : ℕ) : ℝ) * ε₃ * c_G ^ L := by
      have h1 : 2 * (K : ℝ) * ε₃ ≤ 2 * ((L + 1 : ℕ) : ℝ) * ε₃ := by nlinarith
      exact mul_le_mul h1 hpow_le (by positivity) (by positivity)
    _ = 2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε₃ := by ring

/-- Explicit Proposition 5 Eq. (D42) per-block measurement constant:
`B_req = 128 n² c_G^(2 L) c_F² c_S r_max² c_Z² (c_G² + 4) ε⁻²`. -/
def prop5BlockBudget (n L r_max D1 : ℕ) (D2 c_G c_F c_Z ε : ℝ) : ℝ :=
  128 * (n : ℝ) ^ 2 * c_G ^ (2 * L) * c_F ^ 2 * cSConst D1 D2 *
    (r_max : ℝ) ^ 2 * c_Z ^ 2 * (c_G ^ 2 + 4) / ε ^ 2

/-- Appendix D.4 Proposition 5 (Eq. (D42)) & Section 2.1 Proposition 1 (full end-to-end global
sketch-tomography theorem):
for `n > L²` qubits (`L ≥ 1`), `r_max ≥ 1`, `c_G ≥ 1`, `c_F ≥ 1`, `c_Z ≥ max(1, 2 / s_min)`,
`ε, δ ∈ (0, 1)`, `W ≥ 2 log(12 n r_max² / δ)` median blocks, and
`B ≥ 128 n² c_G^(2 L) c_F² c_S r_max² c_Z² (c_G² + 4) ε⁻²` measurements per block,
with probability at least `1 - δ` over the shared classical-shadow measurement tape:
1. the reconstructed density matrix `ρ̃` satisfies exact Eq. (D42):
   `‖ρ̃ - ρ‖_F ≤ ε ‖ρ‖_F` (hence `‖ρ̃ - ρ‖_F ≤ ε` for pure MPS states with `‖ρ‖_F = 1`);
2. for EVERY (local or global) Hermitian observable `O`,
   `|Tr(O (ρ̃ - ρ))| ≤ ε ‖O‖_F ‖ρ‖_F`. -/
theorem proposition_5_global_sketch_tomography {X : Type} [Fintype X] [DecidableEq X]
    {n L r_max D1 : ℕ} (hL : 1 ≤ L) (hn_gt : L ^ 2 < n) (hr : 1 ≤ r_max) {D2 : ℝ}
    (p : FinDist X)
    (zObs : Fin (n - 1) → Fin r_max → Fin r_max → X → ℝ)
    (bObs : Fin n → Fin r_max → Fin 4 → Fin r_max → X → ℝ)
    (hvarZ : ∀ k ζ μ, p.variance (zObs k ζ μ) ≤ 2 * (16 : ℝ) ^ D1 * D2 ^ 4)
    (hvarB : ∀ k ζ i μ, p.variance (bObs k ζ i μ) ≤ 2 * (16 : ℝ) ^ D1 * D2 ^ 4)
    (C_true : (Fin n → Fin 4) → ℝ)
    {W B : ℕ} (hW : 0 < W) (hB : 0 < B)
    (C_est : (Fin W → Fin B → X) → (Fin n → Fin 4) → ℝ)
    {c_G c_F c_Z ε δ : ℝ} (hcG : 1 ≤ c_G) (hcF : 1 ≤ c_F) (hcZ : 1 ≤ c_Z)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hδ_pos : 0 < δ)
    (hW_ge : 2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) ≤ (W : ℝ))
    (hB_ge : prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε ≤ (B : ℝ))
    (hlocal_to_global :
      ∀ (ω : Fin W → Fin B → X) (ε_sketch : ℝ),
        0 < ε_sketch →
        (∀ (k : Fin (n - 1)) (ζ μ : Fin r_max),
          |p.medianOfMeans (zObs k ζ μ) ω - p.expect (zObs k ζ μ)| ≤ ε_sketch) →
        (∀ (k : Fin n) (ζ : Fin r_max) (i : Fin 4) (μ : Fin r_max),
          |p.medianOfMeans (bObs k ζ i μ) ω - p.expect (bObs k ζ i μ)| ≤ ε_sketch) →
        ∀ (a b : ℕ), n = a * L + b * (L + 1) →
          let ε_loc := Real.sqrt (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4)) * ε_sketch
          ε_loc ≤ c_G / ((L + 1 : ℕ) : ℝ) →
          ((a + b : ℕ) : ℝ) * (c_F * (2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε_loc)) ≤ 1 →
          realVecNorm (C_est ω - C_true) ≤
            2 * ((a + b : ℕ) : ℝ) * c_F * (2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε_loc) *
              realVecNorm C_true) :
    let ρ := pauliExpand n C_true
    1 - δ ≤
      batchMass p (fun ω : Fin W → Fin B → X =>
        let ρt := pauliExpand n (C_est ω)
        frobNorm (ρt - ρ) ≤ ε * frobNorm ρ ∧
        ∀ O : Operator (2 ^ n), O.IsHermitian →
          ‖Matrix.trace (O * (ρt - ρ))‖ ≤ ε * frobNorm O * frobNorm ρ) := by
  intro ρ
  obtain ⟨a, b, hpart, _, hab_bound⟩ := frobenius_coin_partition hL hn_gt
  have hn_pos : 0 < n := by
    have : 1 ≤ L ^ 2 := by nlinarith
    omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hr_rpos : (0 : ℝ) < (r_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcG_pos : 0 < c_G := by linarith
  have hcF_pos : 0 < c_F := by linarith
  have hcZ_pos : 0 < c_Z := by linarith
  let K_loc : ℝ := Real.sqrt (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4))
  have hK_rad : 0 < 2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4) := by positivity
  have hK_pos : 0 < K_loc := Real.sqrt_pos.mpr hK_rad
  let ε_loc : ℝ := ε / (8 * (n : ℝ) * c_F * c_G ^ L)
  have hεloc_pos : 0 < ε_loc := by positivity
  let ε_sketch : ℝ := ε_loc / K_loc
  have hεsk_pos : 0 < ε_sketch := div_pos hεloc_pos hK_pos
  have hB_sketch : cSConst D1 D2 / ε_sketch ^ 2 ≤ (B : ℝ) := by
    have hrew : cSConst D1 D2 / ε_sketch ^ 2 = prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε := by
      dsimp only [ε_sketch, ε_loc, K_loc, prop5BlockBudget]
      rw [div_pow, div_pow, Real.sq_sqrt hK_rad.le, mul_pow,
        show (c_G ^ L) ^ 2 = c_G ^ (2 * L) by rw [← pow_mul, mul_comm]]
      field_simp [hε_pos.ne']
      ring
    rw [hrew]
    exact hB_ge
  have hp3 := proposition_3_sketch_estimation hn_pos (by omega : 0 < r_max) p zObs bObs
    hvarZ hvarB hεsk_pos hδ_pos hW hB hW_ge hB_sketch
  have hL1_le_n : ((L + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : L + 1 ≤ 2 * n := by
      have : L ≤ L ^ 2 := by nlinarith
      omega
    exact_mod_cast this
  have hεloc_le_cG : ε_loc ≤ c_G / ((L + 1 : ℕ) : ℝ) := by
    dsimp only [ε_loc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcGL_ge1 : (1 : ℝ) ≤ c_G ^ L := one_le_pow₀ hcG
    have h1 : ε * ((L + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by nlinarith
    have h2 : 2 * (n : ℝ) ≤ c_G * (8 * (n : ℝ) * c_F * c_G ^ L) := by
      have h12 : (1 : ℝ) ≤ c_G * c_F := by nlinarith
      have : (1 : ℝ) ≤ c_G * c_F * c_G ^ L := by nlinarith
      nlinarith
    linarith
  have hab_real : ((a + b : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast hab_bound
  have hlem2_cond :
      ((a + b : ℕ) : ℝ) * (c_F * (2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε_loc)) ≤ 1 := by
    have h1 :
        ((a + b : ℕ) : ℝ) * (c_F * (2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε_loc)) =
          2 * (((a + b : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) * c_F * c_G ^ L * ε_loc := by ring
    rw [h1]
    have h2 : 2 * (((a + b : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) * c_F * c_G ^ L * ε_loc ≤
        2 * (2 * (n : ℝ)) * c_F * c_G ^ L * ε_loc := by
      have : 0 ≤ 2 * c_F * c_G ^ L * ε_loc := by positivity
      nlinarith
    have h3 : 2 * (2 * (n : ℝ)) * c_F * c_G ^ L * ε_loc = ε / 2 := by
      dsimp only [ε_loc]
      field_simp [hn_rpos.ne', hcF_pos.ne', (pow_pos hcG_pos L).ne']
      ring
    linarith
  refine hp3.trans ?_
  unfold batchMass FinDist.probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have hKcancel : Real.sqrt (2 * c_Z ^ 2 * (r_max : ℝ) ^ 2 * (c_G ^ 2 + 4)) * ε_sketch = ε_loc :=
      mul_div_cancel₀ ε_loc hK_pos.ne'
    have hglob := hlocal_to_global ω ε_sketch hεsk_pos hω.1 hω.2 a b hpart
      (by simpa [hKcancel] using hεloc_le_cG)
      (by simpa [hKcancel] using hlem2_cond)
    rw [hKcancel] at hglob
    have hcoeff_le :
        2 * ((a + b : ℕ) : ℝ) * c_F * (2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε_loc) ≤ ε := by
      have h1 :
          2 * ((a + b : ℕ) : ℝ) * c_F * (2 * ((L + 1 : ℕ) : ℝ) * c_G ^ L * ε_loc) =
            4 * (((a + b : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) * c_F * c_G ^ L * ε_loc := by ring
      rw [h1]
      have h2 : 4 * (((a + b : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) * c_F * c_G ^ L * ε_loc ≤
          4 * (2 * (n : ℝ)) * c_F * c_G ^ L * ε_loc := by
        have : 0 ≤ 4 * c_F * c_G ^ L * ε_loc := by positivity
        nlinarith
      have h3 : 4 * (2 * (n : ℝ)) * c_F * c_G ^ L * ε_loc = ε := by
        dsimp only [ε_loc]
        field_simp [hn_rpos.ne', hcF_pos.ne', (pow_pos hcG_pos L).ne']
        ring
      linarith
    have hvec_le : realVecNorm (C_est ω - C_true) ≤ ε * realVecNorm C_true :=
      hglob.trans (mul_le_mul_of_nonneg_right hcoeff_le (realVecNorm_nonneg C_true))
    have hfrob_diff : frobNorm (pauliExpand n (C_est ω) - ρ) = realVecNorm (C_est ω - C_true) := by
      dsimp only [ρ]
      rw [pauliExpand_sub_frobNorm]
      rfl
    have hfrob_true : frobNorm ρ = realVecNorm C_true := by
      dsimp only [ρ]
      rw [frobNorm, pauliExpand_frobNormSq]
      rfl
    have hfrob_bound : frobNorm (pauliExpand n (C_est ω) - ρ) ≤ ε * frobNorm ρ := by
      rw [hfrob_diff, hfrob_true]
      exact hvec_le
    exact ⟨hfrob_bound, fun O hO => (observable_error_from_relative_frob O _ ρ hO hfrob_bound).2⟩
  · intro ω _ _
    exact Finset.prod_nonneg fun w _ => (independentSampleLaw (fun _ : Fin B => p)).nonneg (ω w)

/-- Pure-state Proposition 1 specialization (p. 4 & p. 29):
when `ρ` is a pure density matrix (`‖ρ‖_F = 1`), the relative Frobenius guarantee
`‖ρ̃ - ρ‖_F ≤ ε ‖ρ‖_F` simplifies identically to `‖ρ̃ - ρ‖_F ≤ ε`. -/
theorem pure_state_relative_to_absolute_frob {d : ℕ} {ρ ρt : Operator d}
    (hpure : IsPureDensityOperator ρ) {ε : ℝ}
    (hrel : frobNorm (ρt - ρ) ≤ ε * frobNorm ρ) :
    frobNorm (ρt - ρ) ≤ ε := by
  have hf1 : frobNorm ρ = 1 := by
    unfold frobNorm frobNormSq hsInner
    rw [hpure.1.1.1.eq, hpure.2, hpure.1.2, Complex.one_re, Real.sqrt_one]
  simpa [hf1] using hrel

/-- Total measurement-complexity asymptotic scaling of Proposition 1 / Proposition 5:
with `W(n) = 2 log(12 n r_max² / δ)` blocks and `B(n) = C_prop5 · n² / ε²` measurements per block,
the total measurement count `W(n) · B(n)` satisfies
`(W(n) · B(n)) / (n² log n / ε²) → 2 C_prop5` as `n → ∞` (`O(n² log(n / δ) ε⁻²)`). -/
theorem proposition_1_total_sample_asymptotic {L r_max D1 : ℕ} (hr : 1 ≤ r_max)
    {D2 c_G c_F c_Z ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let C_const := 128 * c_G ^ (2 * L) * c_F ^ 2 * cSConst D1 D2 *
      (r_max : ℝ) ^ 2 * c_Z ^ 2 * (c_G ^ 2 + 4)
    Tendsto
      (fun n : ℕ =>
        (2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) *
            prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε) /
          ((n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2))
      atTop (𝓝 (2 * C_const)) := by
  intro C_const
  have hr_pos : (0 : ℝ) < (r_max : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℝ := 12 * (r_max : ℝ) ^ 2 / δ
  have hK_pos : 0 < K := by positivity
  have hev :
      (fun n : ℕ =>
        (2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) *
            prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε) /
          ((n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2)) =ᶠ[atTop]
      (fun n : ℕ => 2 * C_const * (1 + Real.log K / Real.log (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have harg : 12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ = (n : ℝ) * K := by dsimp only [K]; ring
    have hlog_split : Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) =
        Real.log (n : ℝ) + Real.log K := by
      rw [harg, Real.log_mul hn_pos.ne' hK_pos.ne']
    have hbud : prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε = C_const * (n : ℝ) ^ 2 / ε ^ 2 := by
      dsimp only [prop5BlockBudget, C_const]
      ring
    rw [hlog_split, hbud]
    field_simp [hn_pos.ne', hlogn_pos.ne', hε.ne']
  have hinv_log : Tendsto (fun n : ℕ => Real.log K / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog_top).const_mul (Real.log K)
  have hlim : Tendsto (fun n : ℕ => 2 * C_const * (1 + Real.log K / Real.log (n : ℝ)))
      atTop (𝓝 (2 * C_const)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_log).const_mul (2 * C_const)
  exact hlim.congr' hev.symm

end

end QatlibClassicalShadows.Papers.SketchTomo26.LocalPerturbationAndGlobalBound
