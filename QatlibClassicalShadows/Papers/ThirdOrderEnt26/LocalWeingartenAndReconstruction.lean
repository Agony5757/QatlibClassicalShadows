/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ThirdOrderEnt26.SourceStatements
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Third-Order Local Randomized Measurements: Protocol, Weingarten Calculus, and Appendix A Reconstruction

Formalizes `c001`, `c002`, `c004`, `c005`, `c010`, and confirmed Erratum `e001` of
[ThirdOrderEnt26] (`2604.13165v2`, Giovanni Scala, Corrado C. Mattiacci, Dorota Pietryka, and
Gniewomir Sarbicki, *Finite-size Entanglement Certification via Third-Order Local Randomized
Measurements*):

1. **Invariant representation of moment matrices & Eq. (3.13) certificate (`c001`, `c002`)**:
   - Defines the nine local third-order invariants `invVec ρ = (x₁, …, x₈, x_S)` with
     `x_S = x₉ + x₁₀ = Re Tr(ρ³) + Re Tr((ρ^{T_A})³)` (Eq. (3.9)) and full vector `fullInvVec ρ`
     with `x₀ = (Re Tr ρ)³` (Eq. (A4)).
   - Proves that partial transposition `partialTransposeRef` preserves `x₁, …, x₈` and swaps
     `x₉ ↔ x₁₀`, bridging preserved `MomentWitness.symMomentMatrixA` and `symMomentMatrixB`
     directly to the explicit invariant-matrix formulas of Eq. (3.10) and Eq. (3.12).
   - Defines the spectral entanglement certificate
     `certificateE ρ = min (minEig4 (symMomentMatrixA ρ)) (minEig4 (symMomentMatrixB ρ))`
     (Eq. (3.13)), proving `0 ≤ certificateE ρ` on every separable state and
     `certificateE ρ < 0 → ¬ IsSeparable ρ`.
2. **Local randomized measurement protocol & 10 index-equality classes (`c004`, Eqs. (3.1)–(3.7))**:
   - Constructs the local unitary product Born distribution `localOutcomeDist`, the exact
     10-class partition `classOfTriple` of `Ω³` with exact cardinalities `trueClassCard dA dB`
     summing to `(dA * dB)³`, the simplex-valued conditional class probability vector
     `condClassProb` (Eq. (3.4)–(3.5)), and the hierarchical setting-wise and global all-triples
     estimators `settingEst` / `globalEst` (Eqs. (4.7)–(4.10)) with exact conditional and
     unconditional unbiasedness.
3. **Exact `S₃` Weingarten calculus, pole-free reconstruction, and Appendix A (`c005`, `c010`)**:
   - Formulates `IsUnitary3Design` via the exact Schur–Weyl 3-copy permutation-span and
     trace-preservation law, derives the exact 1-party and 2-party third-order outcome correlator
     maps from scratch, and proves the local-measurability obstruction for `x₉ = Tr(ρ³)`.
   - Constructs the symmetric vectorization `svec` (Eq. (4.1)) with exact Hilbert–Schmidt isometry
     `‖svec X‖₂² = ‖X‖_HS²`, the Appendix A affine maps `A_MbarA`, `A_MbarB`, `b_A`, `b_B`
     (Eqs. (A1)–(A3)), the repaired forward Weingarten matrix `R_true` / `M_true`, the pole-free
     probability-level forward map `P_fwd(dA, dB)` and polynomial inverse `W_inv(dA, dB)`
     satisfying `W_inv * P_fwd = P_fwd * W_inv = 1` for **all** `dA, dB : ℝ` (removing the
     `d_α = 2` singularity of Eq. (A7)), and the complete reconstruction maps `B_map_A`, `B_map_B`
     (Eq. (A13)), verified concretely on two qubits (`dA = dB = 2`) for `|Φ₂⟩` and `|00⟩`.
4. **Machine-checked Confirmed Erratum `e001` (`c005`, `c010`)**:
   - `erratum_e001_class_cardinalities_sum_refutation`: at `(dA, dB) = (3, 4)`, the printed class
     cardinalities `k₀..k₉` on p. 3 sum to `1968 ≠ 1728 = (3 · 4)³` (due to misprinted `k₁, k₂`).
   - `erratum_e001_appA_R_matrix_refutation`: at `(dA, dB) = (3, 3)` on `|Φ₃⟩`, the printed
     Appendix A matrix `R_appA` Eq. (A9) (which doubles column 9 and swaps rows 4–5 on columns
     4–5) violates probability normalization (`∑ k_μ y_printed = 7/6 ≠ 1`), and its inverse on
     the true Haar correlator vector yields `x₀ = 7/6 ≠ 1`, negative purity `x₅ = -1/6 ≠ 1`,
     `x_S = 13/18 ≠ 10/9`, and wrong `(3, 3)` witness entry `-1/12 ≠ -2/9`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.ThirdOrderEnt26.BipartiteTrace
open Qatlib.Papers.ThirdOrderEnt26.MomentWitness
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QatlibClassicalShadows.Papers.ThirdOrderEnt26.LocalWeingartenAndReconstruction

/-! ## Section 1: Third-Order Local Invariants, Moment Matrices, and Eq. (3.13) Certificate -/

section InvariantsAndCertificate

variable {κ n : Type} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Partial trace over the left factor commutes with `(I ⊗ B)` multiplication inside `Tr`. -/
theorem trace_one_kronecker_mul (B : Matrix n n ℂ) (X : Matrix (κ × n) (κ × n) ℂ) :
    Matrix.trace (((1 : Matrix κ κ ℂ) ⊗ₖ B) * X) = Matrix.trace (B * trA X) := by
  have key : ∀ (i : κ) (a : n) (b : n),
      (∑ j : κ, (if i = j then (1 : ℂ) else 0) * B a b * X (j, b) (i, a)) =
        B a b * X (i, b) (i, a) := by
    intro i a b
    have hterm : ∀ j : κ, (if i = j then (1 : ℂ) else 0) * B a b * X (j, b) (i, a) =
        if i = j then B a b * X (j, b) (i, a) else 0 := by
      intro j; by_cases hij : i = j <;> simp [hij]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, trA_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ i : κ, ∑ j : κ, ∑ b : n,
        (if i = j then (1 : ℂ) else 0) * B a b * X (j, b) (i, a)
      = ∑ i : κ, ∑ b : n, ∑ j : κ,
          (if i = j then (1 : ℂ) else 0) * B a b * X (j, b) (i, a) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : κ, ∑ b : n, B a b * X (i, b) (i, a) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => key i a b
    _ = ∑ b : n, ∑ i : κ, B a b * X (i, b) (i, a) := Finset.sum_comm
    _ = ∑ b : n, B a b * ∑ i : κ, X (i, b) (i, a) :=
        Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm

omit [DecidableEq κ] [DecidableEq n] in
/-- Trace of a Kronecker product equals the product of traces. -/
theorem trace_kronecker_eq (A : Matrix κ κ ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- The 9 third-order local unitary invariants `x = (x₁, …, x₈, x_S)` of Eq. (3.9),
where `x_S = x₉ + x₁₀ = Re Tr(ρ³) + Re Tr((ρ^{T_A})³)`. -/
def invVec (ρ : Matrix (κ × n) (κ × n) ℂ) : Fin 9 → ℝ
  | ⟨0, _⟩ => ((trA ρ * trA ρ).trace).re
  | ⟨1, _⟩ => ((trA ρ * trA ρ * trA ρ).trace).re
  | ⟨2, _⟩ => ((trB ρ * trB ρ).trace).re
  | ⟨3, _⟩ => (((trB ρ ⊗ₖ trA ρ) * ρ).trace).re
  | ⟨4, _⟩ => ((ρ * ρ).trace).re
  | ⟨5, _⟩ => ((trA ρ * trA (ρ * ρ)).trace).re
  | ⟨6, _⟩ => ((trB ρ * trB ρ * trB ρ).trace).re
  | ⟨7, _⟩ => ((trB ρ * trB (ρ * ρ)).trace).re
  | ⟨8, _⟩ => ((ρ * ρ * ρ).trace).re +
      ((partialTransposeRef ρ * partialTransposeRef ρ * partialTransposeRef ρ).trace).re

/-- The full 10-component invariant vector `x_full = (x₀, x₁, …, x₈, x_S)` of Eq. (A4)
with `x₀ = (Re Tr ρ)³`. -/
def fullInvVec (ρ : Matrix (κ × n) (κ × n) ℂ) : Fin 10 → ℝ
  | ⟨0, _⟩ => (ρ.trace.re) ^ 3
  | ⟨i + 1, h⟩ => invVec ρ ⟨i, by omega⟩

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- Partial trace over `B` of the partial transpose `ρ^{T_A}` equals `(Tr_B ρ)ᵀ`. -/
theorem trB_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    trB (partialTransposeRef ρ) = (trB ρ)ᵀ := by
  ext i j
  simp [trB_apply, partialTransposeRef_apply, Matrix.transpose_apply]

omit [DecidableEq κ] [Fintype n] [DecidableEq n] in
/-- Partial trace over `A` of the partial transpose `ρ^{T_A}` equals `Tr_A ρ`. -/
theorem trA_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    trA (partialTransposeRef ρ) = trA ρ := by
  ext i j
  simp [trA_apply, partialTransposeRef_apply]

omit [DecidableEq κ] [DecidableEq n] in
/-- Partial transposition preserves `Tr(ρ)`. -/
theorem trace_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (partialTransposeRef ρ).trace = ρ.trace := by
  rw [← trace_trB, trB_partialTransposeRef, Matrix.trace_transpose, trace_trB]

omit [DecidableEq κ] [DecidableEq n] in
/-- Partial transposition preserves `Tr(ρ²)`. -/
theorem trace_sq_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (partialTransposeRef ρ * partialTransposeRef ρ).trace = (ρ * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTransposeRef_apply,
    Fintype.sum_prod_type]
  calc ∑ a : κ, ∑ b : n, ∑ a' : κ, ∑ b' : n, ρ (a', b) (a, b') * ρ (a, b') (a', b)
      = ∑ a : κ, ∑ a' : κ, ∑ b : n, ∑ b' : n, ρ (a', b) (a, b') * ρ (a, b') (a', b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a' : κ, ∑ a : κ, ∑ b : n, ∑ b' : n, ρ (a', b) (a, b') * ρ (a, b') (a', b) :=
        Finset.sum_comm
    _ = ∑ a' : κ, ∑ b : n, ∑ a : κ, ∑ b' : n, ρ (a', b) (a, b') * ρ (a, b') (a', b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq κ] [DecidableEq n] in
/-- Partial transposition preserves `Tr((ρ_A ⊗ ρ_B) ρ)`. -/
theorem trace_marg_mul_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    ((trB (partialTransposeRef ρ) ⊗ₖ trA (partialTransposeRef ρ)) * partialTransposeRef ρ).trace =
      ((trB ρ ⊗ₖ trA ρ) * ρ).trace := by
  rw [trB_partialTransposeRef, trA_partialTransposeRef]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.transpose_apply, partialTransposeRef_apply, Fintype.sum_prod_type]
  calc ∑ a : κ, ∑ b : n, ∑ a' : κ, ∑ b' : n, trB ρ a' a * trA ρ b b' * ρ (a, b') (a', b)
      = ∑ a : κ, ∑ a' : κ, ∑ b : n, ∑ b' : n, trB ρ a' a * trA ρ b b' * ρ (a, b') (a', b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a' : κ, ∑ a : κ, ∑ b : n, ∑ b' : n, trB ρ a' a * trA ρ b b' * ρ (a, b') (a', b) :=
        Finset.sum_comm
    _ = ∑ a' : κ, ∑ b : n, ∑ a : κ, ∑ b' : n, trB ρ a' a * trA ρ b b' * ρ (a, b') (a', b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq κ] [DecidableEq n] in
/-- `Tr_B((ρ^{T_A})²) = (Tr_B(ρ²))ᵀ`. -/
theorem trB_sq_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    trB (partialTransposeRef ρ * partialTransposeRef ρ) = (trB (ρ * ρ))ᵀ := by
  ext a1 a2
  simp only [trB_apply, Matrix.mul_apply, partialTransposeRef_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  calc ∑ b : n, ∑ a' : κ, ∑ b' : n, ρ (a', b) (a1, b') * ρ (a2, b') (a', b)
      = ∑ b : n, ∑ b' : n, ∑ a' : κ, ρ (a', b) (a1, b') * ρ (a2, b') (a', b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b' : n, ∑ b : n, ∑ a' : κ, ρ (a', b) (a1, b') * ρ (a2, b') (a', b) :=
        Finset.sum_comm
    _ = ∑ b' : n, ∑ a' : κ, ∑ b : n, ρ (a2, b') (a', b) * ρ (a', b) (a1, b') :=
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq κ] [DecidableEq n] in
/-- `Tr_A((ρ^{T_A})²) = Tr_A(ρ²)`. -/
theorem trA_sq_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    trA (partialTransposeRef ρ * partialTransposeRef ρ) = trA (ρ * ρ) := by
  ext b1 b2
  simp only [trA_apply, Matrix.mul_apply, partialTransposeRef_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq κ] [DecidableEq n] in
/-- Partial transposition preserves all nine invariants `invVec` (`x₁..x₈` individually and `x_S`
by swapping `x₉ ↔ x₁₀`). -/
theorem invVec_partialTransposeRef (ρ : Matrix (κ × n) (κ × n) ℂ) :
    invVec (partialTransposeRef ρ) = invVec ρ := by
  funext i
  fin_cases i
  · simp [invVec, trA_partialTransposeRef]
  · simp [invVec, trA_partialTransposeRef]
  · simp only [invVec, trB_partialTransposeRef]
    rw [← Matrix.transpose_mul, Matrix.trace_transpose]
  · simp only [invVec]
    rw [trace_marg_mul_partialTransposeRef]
  · simp only [invVec]
    rw [trace_sq_partialTransposeRef]
  · simp only [invVec, trA_partialTransposeRef, trA_sq_partialTransposeRef]
  · simp only [invVec, trB_partialTransposeRef]
    have h : (trB ρ)ᵀ * (trB ρ)ᵀ * (trB ρ)ᵀ = (trB ρ * (trB ρ * trB ρ))ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h, Matrix.trace_transpose, Matrix.mul_assoc]
  · simp only [invVec, trB_partialTransposeRef, trB_sq_partialTransposeRef]
    have h : (trB ρ)ᵀ * (trB (ρ * ρ))ᵀ = (trB (ρ * ρ) * trB ρ)ᵀ := by
      rw [Matrix.transpose_mul]
    rw [h, Matrix.trace_transpose, Matrix.trace_mul_comm]
  · simp only [invVec]
    have hinv : partialTransposeRef (partialTransposeRef ρ) = ρ := by
      ext x y; simp [partialTransposeRef_apply]
    rw [hinv, add_comm]

/-- Helper: trace of an anticommutator `{A, B}/2 * C` when `A` and `B` commute with `C` or by
cyclicity reduces to `(A * B * C).trace` when `A * B = B * A`. -/
private theorem trace_anticomm_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hAB : A * B = B * A) :
    (anticomm A B * C).trace = (A * B * C).trace := by
  rw [trace_anticomm_mul, hAB]
  ring

/-- Helper: `(A ⊗ 1) * (1 ⊗ B) = A ⊗ B = (1 ⊗ B) * (A ⊗ 1)`. -/
private theorem kronecker_one_comm (A : Matrix κ κ ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix κ κ ℂ) ⊗ₖ B) = A ⊗ₖ B ∧
    ((1 : Matrix κ κ ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ)) = A ⊗ₖ B := by
  constructor <;> rw [← Matrix.mul_kronecker_mul] <;> simp

omit [DecidableEq κ] in
/-- Helper: trace of `{A ⊗ I, ρ}/2 * R_A(ρ)` equals `x₇ - x₈` (Eq. (3.10) entry `(1, 3)`). -/
private theorem trace_anticomm_kronA_rho_redA (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (anticomm (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) ρ * reductionA ρ).trace =
      (trB ρ * trB ρ * trB ρ).trace - (trB ρ * trB (ρ * ρ)).trace := by
  rw [trace_anticomm_mul, reductionA]
  have h1 : ((trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ) - ρ)).trace =
      (trB ρ * trB ρ * trB ρ).trace - (trB ρ * trB (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : ((trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ))).trace =
        (trB ρ * trB ρ * trB ρ).trace := by
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, one_mul, trace_kronecker_one_mul]
    have t2 : ((trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ * ρ).trace =
        (trB ρ * trB (ρ * ρ)).trace := by
      rw [mul_assoc, trace_kronecker_one_mul]
    rw [t1, t2]
  have h2 : (ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * (trB ρ ⊗ₖ (1 : Matrix n n ℂ) - ρ)).trace =
      (trB ρ * trB ρ * trB ρ).trace - (trB ρ * trB (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : (ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * (trB ρ ⊗ₖ (1 : Matrix n n ℂ))).trace =
        (trB ρ * trB ρ * trB ρ).trace := by
      rw [mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, Matrix.trace_mul_comm,
        trace_kronecker_one_mul]
    have t2 : (ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ).trace =
        (trB ρ * trB (ρ * ρ)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, mul_assoc, trace_kronecker_one_mul]
    rw [t1, t2]
  rw [h1, h2]
  ring

/-- Helper: trace of `{I ⊗ ρ_B, ρ}/2 * R_A(ρ)` equals `x₄ - x₆` (Eq. (3.10) entry `(2, 3)`). -/
private theorem trace_anticomm_kronB_rho_redA (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (anticomm ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) ρ * reductionA ρ).trace =
      ((trB ρ ⊗ₖ trA ρ) * ρ).trace - (trA ρ * trA (ρ * ρ)).trace := by
  rw [trace_anticomm_mul, reductionA]
  have h1 : (((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ) - ρ)).trace =
      ((trB ρ ⊗ₖ trA ρ) * ρ).trace - (trA ρ * trA (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : (((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ))).trace =
        ((trB ρ ⊗ₖ trA ρ) * ρ).trace := by
      rw [Matrix.trace_mul_cycle, (kronecker_one_comm (trB ρ) (trA ρ)).1]
    have t2 : (((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ * ρ).trace =
        (trA ρ * trA (ρ * ρ)).trace := by
      rw [mul_assoc, trace_one_kronecker_mul]
    rw [t1, t2]
  have h2 : (ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * (trB ρ ⊗ₖ (1 : Matrix n n ℂ) - ρ)).trace =
      ((trB ρ ⊗ₖ trA ρ) * ρ).trace - (trA ρ * trA (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : (ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * (trB ρ ⊗ₖ (1 : Matrix n n ℂ))).trace =
        ((trB ρ ⊗ₖ trA ρ) * ρ).trace := by
      rw [mul_assoc, (kronecker_one_comm (trB ρ) (trA ρ)).2, Matrix.trace_mul_comm]
    have t2 : (ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ).trace =
        (trA ρ * trA (ρ * ρ)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, mul_assoc, trace_one_kronecker_mul]
    rw [t1, t2]
  rw [h1, h2]
  ring

/-- Helper: trace of `{A ⊗ I, ρ}/2 * R_B(ρ)` equals `x₄ - x₈`. -/
private theorem trace_anticomm_kronA_rho_redB (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (anticomm (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) ρ * reductionB ρ).trace =
      ((trB ρ ⊗ₖ trA ρ) * ρ).trace - (trB ρ * trB (ρ * ρ)).trace := by
  rw [trace_anticomm_mul, reductionB]
  have h1 : ((trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ - ρ)).trace =
      ((trB ρ ⊗ₖ trA ρ) * ρ).trace - (trB ρ * trB (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : ((trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ)).trace =
        ((trB ρ ⊗ₖ trA ρ) * ρ).trace := by
      rw [Matrix.trace_mul_cycle, (kronecker_one_comm (trB ρ) (trA ρ)).2]
    have t2 : ((trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ * ρ).trace =
        (trB ρ * trB (ρ * ρ)).trace := by
      rw [mul_assoc, trace_kronecker_one_mul]
    rw [t1, t2]
  have h2 : (ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ - ρ)).trace =
      ((trB ρ ⊗ₖ trA ρ) * ρ).trace - (trB ρ * trB (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : (ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ)).trace =
        ((trB ρ ⊗ₖ trA ρ) * ρ).trace := by
      rw [mul_assoc, (kronecker_one_comm (trB ρ) (trA ρ)).1, Matrix.trace_mul_comm]
    have t2 : (ρ * (trB ρ ⊗ₖ (1 : Matrix n n ℂ)) * ρ).trace =
        (trB ρ * trB (ρ * ρ)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, mul_assoc, trace_kronecker_one_mul]
    rw [t1, t2]
  rw [h1, h2]
  ring

omit [DecidableEq n] in
/-- Helper: trace of `{I ⊗ ρ_B, ρ}/2 * R_B(ρ)` equals `x₂ - x₆`. -/
private theorem trace_anticomm_kronB_rho_redB (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (anticomm ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) ρ * reductionB ρ).trace =
      (trA ρ * trA ρ * trA ρ).trace - (trA ρ * trA (ρ * ρ)).trace := by
  rw [trace_anticomm_mul, reductionB]
  have h1 : (((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ - ρ)).trace =
      (trA ρ * trA ρ * trA ρ).trace - (trA ρ * trA (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : (((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ)).trace =
        (trA ρ * trA ρ * trA ρ).trace := by
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, one_mul, trace_one_kronecker_mul]
    have t2 : (((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ * ρ).trace =
        (trA ρ * trA (ρ * ρ)).trace := by
      rw [mul_assoc, trace_one_kronecker_mul]
    rw [t1, t2]
  have h2 : (ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ - ρ)).trace =
      (trA ρ * trA ρ * trA ρ).trace - (trA ρ * trA (ρ * ρ)).trace := by
    rw [mul_sub, Matrix.trace_sub]
    have t1 : (ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ)).trace =
        (trA ρ * trA ρ * trA ρ).trace := by
      rw [mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, Matrix.trace_mul_comm,
        trace_one_kronecker_mul]
    have t2 : (ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ trA ρ) * ρ).trace =
        (trA ρ * trA (ρ * ρ)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, mul_assoc, trace_one_kronecker_mul]
    rw [t1, t2]
  rw [h1, h2]
  ring

/-- Compact `Fin 4` builder (polymorphic for rows or entries) with `@[simp]` evaluation. -/
def fin4Vec {α : Type*} (a0 a1 a2 a3 : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

@[simp] theorem fin4Vec_0 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 0 = a0 := rfl
@[simp] theorem fin4Vec_1 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 1 = a1 := rfl
@[simp] theorem fin4Vec_2 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 2 = a2 := rfl
@[simp] theorem fin4Vec_3 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 3 = a3 := rfl
@[simp] theorem fin4Vec_mk0 {α : Type*} (a0 a1 a2 a3 : α) (h : 0 < 4) : fin4Vec a0 a1 a2 a3 ⟨0, h⟩ = a0 := rfl
@[simp] theorem fin4Vec_mk1 {α : Type*} (a0 a1 a2 a3 : α) (h : 1 < 4) : fin4Vec a0 a1 a2 a3 ⟨1, h⟩ = a1 := rfl
@[simp] theorem fin4Vec_mk2 {α : Type*} (a0 a1 a2 a3 : α) (h : 2 < 4) : fin4Vec a0 a1 a2 a3 ⟨2, h⟩ = a2 := rfl
@[simp] theorem fin4Vec_mk3 {α : Type*} (a0 a1 a2 a3 : α) (h : 3 < 4) : fin4Vec a0 a1 a2 a3 ⟨3, h⟩ = a3 := rfl

/-- Compact `Fin 9` builder (polymorphic for rows or entries) with `@[simp]` evaluation. -/
def fin9Vec {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (i : Fin 9) : α :=
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
  | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | _ => a8

@[simp] theorem fin9Vec_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 0 = a0 := rfl
@[simp] theorem fin9Vec_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 1 = a1 := rfl
@[simp] theorem fin9Vec_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 2 = a2 := rfl
@[simp] theorem fin9Vec_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 3 = a3 := rfl
@[simp] theorem fin9Vec_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 4 = a4 := rfl
@[simp] theorem fin9Vec_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 5 = a5 := rfl
@[simp] theorem fin9Vec_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 6 = a6 := rfl
@[simp] theorem fin9Vec_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 7 = a7 := rfl
@[simp] theorem fin9Vec_8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 8 = a8 := rfl
@[simp] theorem fin9Vec_mk0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 0 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨0, h⟩ = a0 := rfl
@[simp] theorem fin9Vec_mk1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 1 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨1, h⟩ = a1 := rfl
@[simp] theorem fin9Vec_mk2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 2 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨2, h⟩ = a2 := rfl
@[simp] theorem fin9Vec_mk3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 3 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨3, h⟩ = a3 := rfl
@[simp] theorem fin9Vec_mk4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 4 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨4, h⟩ = a4 := rfl
@[simp] theorem fin9Vec_mk5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 5 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨5, h⟩ = a5 := rfl
@[simp] theorem fin9Vec_mk6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 6 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨6, h⟩ = a6 := rfl
@[simp] theorem fin9Vec_mk7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 7 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨7, h⟩ = a7 := rfl
@[simp] theorem fin9Vec_mk8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (h : 8 < 9) : fin9Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨8, h⟩ = a8 := rfl

/-- Compact `Fin 10` builder (polymorphic for rows or entries) with `@[simp]` evaluation. -/
def fin10Vec {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (i : Fin 10) : α :=
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => a9

@[simp] theorem fin10Vec_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 0 = a0 := rfl
@[simp] theorem fin10Vec_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 1 = a1 := rfl
@[simp] theorem fin10Vec_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 2 = a2 := rfl
@[simp] theorem fin10Vec_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 3 = a3 := rfl
@[simp] theorem fin10Vec_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 4 = a4 := rfl
@[simp] theorem fin10Vec_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 5 = a5 := rfl
@[simp] theorem fin10Vec_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 6 = a6 := rfl
@[simp] theorem fin10Vec_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 7 = a7 := rfl
@[simp] theorem fin10Vec_8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 8 = a8 := rfl
@[simp] theorem fin10Vec_9 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 9 = a9 := rfl
@[simp] theorem fin10Vec_mk0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 0 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨0, h⟩ = a0 := rfl
@[simp] theorem fin10Vec_mk1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 1 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨1, h⟩ = a1 := rfl
@[simp] theorem fin10Vec_mk2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 2 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨2, h⟩ = a2 := rfl
@[simp] theorem fin10Vec_mk3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 3 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨3, h⟩ = a3 := rfl
@[simp] theorem fin10Vec_mk4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 4 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨4, h⟩ = a4 := rfl
@[simp] theorem fin10Vec_mk5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 5 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨5, h⟩ = a5 := rfl
@[simp] theorem fin10Vec_mk6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 6 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨6, h⟩ = a6 := rfl
@[simp] theorem fin10Vec_mk7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 7 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨7, h⟩ = a7 := rfl
@[simp] theorem fin10Vec_mk8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 8 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨8, h⟩ = a8 := rfl
@[simp] theorem fin10Vec_mk9 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (h : 9 < 10) : fin10Vec a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨9, h⟩ = a9 := rfl

/-- The explicit `4 × 4` symmetric `A`-moment matrix constructed from `(dB, x)` in Eq. (3.12). -/
def symMatrixAOfInv (dB : ℝ) (x : Fin 9 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of <| fin4Vec
    (fin4Vec (dB - 1) ((dB - 1) * x 2) (1 - x 0) (x 2 - x 4))
    (fin4Vec ((dB - 1) * x 2) ((dB - 1) * x 6) (x 2 - x 3) (x 6 - x 7))
    (fin4Vec (1 - x 0) (x 2 - x 3) (x 0 - x 1) (x 3 - x 5))
    (fin4Vec (x 2 - x 4) (x 6 - x 7) (x 3 - x 5) (x 7 - x 8 / 2))

/-- The explicit `4 × 4` symmetric `B`-moment matrix constructed from `(dA, x)` in Eq. (3.12). -/
def symMatrixBOfInv (dA : ℝ) (x : Fin 9 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of <| fin4Vec
    (fin4Vec (dA - 1) ((dA - 1) * x 0) (1 - x 2) (x 0 - x 4))
    (fin4Vec ((dA - 1) * x 0) ((dA - 1) * x 1) (x 0 - x 3) (x 1 - x 5))
    (fin4Vec (1 - x 2) (x 0 - x 3) (x 2 - x 6) (x 3 - x 7))
    (fin4Vec (x 0 - x 4) (x 1 - x 5) (x 3 - x 7) (x 5 - x 8 / 2))

omit [DecidableEq κ] [DecidableEq n] in
private theorem trace_trA_eq (ρ : Matrix (κ × n) (κ × n) ℂ) : (trA ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, trA_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem opTuple_zero (ρ : Matrix (κ × n) (κ × n) ℂ) : opTuple ρ 0 = 1 := by
  simp [opTuple]

private theorem opTuple_one (ρ : Matrix (κ × n) (κ × n) ℂ) :
    opTuple ρ 1 = trB ρ ⊗ₖ (1 : Matrix n n ℂ) := by
  simp [opTuple]

private theorem opTuple_two (ρ : Matrix (κ × n) (κ × n) ℂ) :
    opTuple ρ 2 = (1 : Matrix κ κ ℂ) ⊗ₖ trA ρ := by
  simp [opTuple]

/-- Exact Eq. (3.10) entrywise identities for `momentMatrixA ρ` when `Tr ρ = 1`. -/
theorem momentMatrixA_entries_eq_inv {ρ : Matrix (κ × n) (κ × n) ℂ} (hTr : ρ.trace = 1) :
    let dB : ℝ := Fintype.card n
    let x := invVec ρ
    momentMatrixA ρ 0 0 = dB - 1 ∧
    momentMatrixA ρ 0 1 = (dB - 1) * x 2 ∧
    momentMatrixA ρ 0 2 = 1 - x 0 ∧
    momentMatrixA ρ 0 3 = x 2 - x 4 ∧
    momentMatrixA ρ 1 1 = (dB - 1) * x 6 ∧
    momentMatrixA ρ 1 2 = x 2 - x 3 ∧
    momentMatrixA ρ 1 3 = x 6 - x 7 ∧
    momentMatrixA ρ 2 2 = x 0 - x 1 ∧
    momentMatrixA ρ 2 3 = x 3 - x 5 ∧
    momentMatrixA ρ 3 3 = x 7 - ((ρ * ρ * ρ).trace).re := by
  dsimp only
  have htrA : (trA ρ).trace = 1 := by rw [trace_trA_eq, hTr]
  have htrB : (trB ρ).trace = 1 := by rw [trace_trB, hTr]
  have h1n : (1 : Matrix n n ℂ).trace = ((Fintype.card n : ℕ) : ℂ) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_zero, anticomm_self, one_mul,
      reductionA, Matrix.trace_sub, trace_kronecker_eq, htrB, h1n, hTr, Complex.sub_re,
      Complex.natCast_re, Complex.one_re]
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_zero, opTuple_one]
    rw [trace_anticomm_comm (by simp : (1 : Matrix (κ × n) (κ × n) ℂ) * _ = _ * 1), one_mul,
      reductionA, mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, one_mul,
      trace_kronecker_eq, h1n, trace_kronecker_one_mul]
    simp only [invVec, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero]
    ring
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_zero, opTuple_two]
    rw [trace_anticomm_comm (by simp : (1 : Matrix (κ × n) (κ × n) ℂ) * _ = _ * 1), one_mul,
      reductionA, mul_sub, Matrix.trace_sub, (kronecker_one_comm (trB ρ) (trA ρ)).2,
      trace_kronecker_eq, htrB, htrA, one_mul, trace_one_kronecker_mul]
    simp [invVec]
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_zero, opTuple_three]
    rw [trace_anticomm_comm (by simp : (1 : Matrix (κ × n) (κ × n) ℂ) * _ = _ * 1), one_mul,
      reductionA, mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm ρ, trace_kronecker_one_mul]
    simp [invVec]
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_one, anticomm_self, reductionA,
      mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, one_mul, trace_kronecker_eq, h1n,
      trace_kronecker_one_mul]
    simp only [invVec, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero]
    ring
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_one, opTuple_two]
    rw [trace_anticomm_comm (by rw [(kronecker_one_comm _ _).1, (kronecker_one_comm _ _).2]),
      (kronecker_one_comm _ _).1, reductionA, mul_sub, Matrix.trace_sub,
      ← Matrix.mul_kronecker_mul, mul_one, trace_kronecker_eq, htrA, mul_one]
    simp [invVec]
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_one, opTuple_three]
    rw [trace_anticomm_kronA_rho_redA]
    simp [invVec]
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_two, anticomm_self, reductionA,
      mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      trace_kronecker_eq, htrB, trace_one_kronecker_mul]
    simp [invVec]
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_two, opTuple_three]
    rw [trace_anticomm_kronB_rho_redA]
    simp [invVec]
  · simp only [momentMatrixA, momentMatrixGen_apply, opTuple_three, anticomm_self, reductionA,
      mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm (ρ * ρ), trace_kronecker_one_mul]
    simp [invVec]

/-- Exact Eq. (3.12) identity: `symMomentMatrixA ρ = symMatrixAOfInv (card n) (invVec ρ)`. -/
theorem symMomentMatrixA_eq_invMatrix {ρ : Matrix (κ × n) (κ × n) ℂ} (hTr : ρ.trace = 1) :
    symMomentMatrixA ρ = symMatrixAOfInv (Fintype.card n : ℝ) (invVec ρ) := by
  have h1 := momentMatrixA_entries_eq_inv hTr
  have hTrPT : (partialTransposeRef ρ).trace = 1 := by rw [trace_partialTransposeRef, hTr]
  have h2 := momentMatrixA_entries_eq_inv hTrPT
  have hinv := invVec_partialTransposeRef ρ
  have hsym1 : ∀ i j, momentMatrixA ρ j i = momentMatrixA ρ i j := fun i j => by
    have := congr_fun (congr_fun (momentMatrixGen_isHermitian ρ (reductionA ρ)) i) j
    simpa [momentMatrixA, Matrix.conjTranspose_apply] using this
  have hsym2 : ∀ i j, momentMatrixA (partialTransposeRef ρ) j i =
      momentMatrixA (partialTransposeRef ρ) i j := fun i j => by
    have := congr_fun (congr_fun
      (momentMatrixGen_isHermitian (partialTransposeRef ρ) (reductionA (partialTransposeRef ρ))) i) j
    simpa [momentMatrixA, Matrix.conjTranspose_apply] using this
  ext i j
  simp only [symMomentMatrixA, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [symMatrixAOfInv]
  · rw [h1.1, h2.1]; ring
  · rw [h1.2.1, h2.2.1, hinv]; ring
  · rw [h1.2.2.1, h2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.1, h2.2.2.2.1, hinv]; ring
  · rw [hsym1 0 1, hsym2 0 1, h1.2.1, h2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, hinv]; ring
  · rw [hsym1 0 2, hsym2 0 2, h1.2.2.1, h2.2.2.1, hinv]; ring
  · rw [hsym1 1 2, hsym2 1 2, h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, hinv]; ring
  · rw [hsym1 0 3, hsym2 0 3, h1.2.2.2.1, h2.2.2.2.1, hinv]; ring
  · rw [hsym1 1 3, hsym2 1 3, h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, hinv]; ring
  · rw [hsym1 2 3, hsym2 2 3, h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2, hinv]
    simp only [invVec]
    ring

/-- Exact entrywise identities for `momentMatrixB ρ` when `Tr ρ = 1`.
Note: in Eq. (3.12), `M̄_B` orders `V = {I, I_A ⊗ ρ_B, ρ_A ⊗ I_B, ρ}` (swapping indices 1 and 2
relative to `opTuple`), which is a permutation congruence `P₁₂ M_B P₁₂` preserving positivity and
eigenvalues! We prove the exact entries of `momentMatrixB` under `opTuple` and relate it by
explicit permutation matrix `swap12` to `symMatrixBOfInv`. -/
theorem momentMatrixB_entries_eq_inv {ρ : Matrix (κ × n) (κ × n) ℂ} (hTr : ρ.trace = 1) :
    let dA : ℝ := Fintype.card κ
    let x := invVec ρ
    momentMatrixB ρ 0 0 = dA - 1 ∧
    momentMatrixB ρ 0 2 = (dA - 1) * x 0 ∧
    momentMatrixB ρ 0 1 = 1 - x 2 ∧
    momentMatrixB ρ 0 3 = x 0 - x 4 ∧
    momentMatrixB ρ 2 2 = (dA - 1) * x 1 ∧
    momentMatrixB ρ 2 1 = x 0 - x 3 ∧
    momentMatrixB ρ 2 3 = x 1 - x 5 ∧
    momentMatrixB ρ 1 1 = x 2 - x 6 ∧
    momentMatrixB ρ 1 3 = x 3 - x 7 ∧
    momentMatrixB ρ 3 3 = x 5 - ((ρ * ρ * ρ).trace).re := by
  dsimp only
  have htrA : (trA ρ).trace = 1 := by rw [trace_trA_eq, hTr]
  have htrB : (trB ρ).trace = 1 := by rw [trace_trB, hTr]
  have h1k : (1 : Matrix κ κ ℂ).trace = ((Fintype.card κ : ℕ) : ℂ) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_zero, anticomm_self, one_mul,
      reductionB, Matrix.trace_sub, trace_kronecker_eq, htrA, h1k, mul_one, hTr, Complex.sub_re,
      Complex.natCast_re, Complex.one_re]
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_zero, opTuple_two]
    rw [trace_anticomm_comm (by simp : (1 : Matrix (κ × n) (κ × n) ℂ) * _ = _ * 1), one_mul,
      reductionB, mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, one_mul,
      trace_kronecker_eq, h1k, trace_one_kronecker_mul]
    simp only [invVec, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    ring
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_zero, opTuple_one]
    rw [trace_anticomm_comm (by simp : (1 : Matrix (κ × n) (κ × n) ℂ) * _ = _ * 1), one_mul,
      reductionB, mul_sub, Matrix.trace_sub, (kronecker_one_comm (trB ρ) (trA ρ)).1,
      trace_kronecker_eq, htrB, htrA, one_mul, trace_kronecker_one_mul]
    simp [invVec]
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_zero, opTuple_three]
    rw [trace_anticomm_comm (by simp : (1 : Matrix (κ × n) (κ × n) ℂ) * _ = _ * 1), one_mul,
      reductionB, mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm ρ, trace_one_kronecker_mul]
    simp [invVec]
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_two, anticomm_self, reductionB,
      mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, one_mul, trace_kronecker_eq, h1k,
      trace_one_kronecker_mul]
    simp only [invVec, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    ring
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_two, opTuple_one]
    rw [trace_anticomm_comm (by rw [(kronecker_one_comm _ _).1, (kronecker_one_comm _ _).2]),
      (kronecker_one_comm _ _).2, reductionB, mul_sub, Matrix.trace_sub,
      ← Matrix.mul_kronecker_mul, mul_one, trace_kronecker_eq, htrB, one_mul]
    simp [invVec]
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_two, opTuple_three]
    rw [trace_anticomm_kronB_rho_redB]
    simp [invVec]
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_one, anticomm_self, reductionB,
      mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      trace_kronecker_eq, htrA, trace_kronecker_one_mul]
    simp [invVec]
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_one, opTuple_three]
    rw [trace_anticomm_kronA_rho_redB]
    simp [invVec]
  · simp only [momentMatrixB, momentMatrixGen_apply, opTuple_three, anticomm_self, reductionB,
      mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm (ρ * ρ), trace_one_kronecker_mul]
    simp [invVec]

/-- Index permutation swapping basis slots `1` and `2` of `Fin 4` (reordering
`{I, ρ_A ⊗ I_B, I_A ⊗ ρ_B, ρ}` to `{I, I_A ⊗ ρ_B, ρ_A ⊗ I_B, ρ}` for `M̄_B` in Eq. (3.12)). -/
def swap12 : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4)

/-- Reindexing `symMomentMatrixB ρ` by `swap12` reproduces `symMatrixBOfInv (card κ) (invVec ρ)`
(Eq. (3.12)) identically. -/
theorem symMomentMatrixB_reindexed_eq_invMatrix {ρ : Matrix (κ × n) (κ × n) ℂ} (hTr : ρ.trace = 1) :
    (symMomentMatrixB ρ).submatrix swap12 swap12 =
      symMatrixBOfInv (Fintype.card κ : ℝ) (invVec ρ) := by
  have h1 := momentMatrixB_entries_eq_inv hTr
  have hTrPT : (partialTransposeRef ρ).trace = 1 := by rw [trace_partialTransposeRef, hTr]
  have h2 := momentMatrixB_entries_eq_inv hTrPT
  have hinv := invVec_partialTransposeRef ρ
  have hsym1 : ∀ i j, momentMatrixB ρ j i = momentMatrixB ρ i j := fun i j => by
    have := congr_fun (congr_fun (momentMatrixGen_isHermitian ρ (reductionB ρ)) i) j
    simpa [momentMatrixB, Matrix.conjTranspose_apply] using this
  have hsym2 : ∀ i j, momentMatrixB (partialTransposeRef ρ) j i =
      momentMatrixB (partialTransposeRef ρ) i j := fun i j => by
    have := congr_fun (congr_fun
      (momentMatrixGen_isHermitian (partialTransposeRef ρ) (reductionB (partialTransposeRef ρ))) i) j
    simpa [momentMatrixB, Matrix.conjTranspose_apply] using this
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  ext i j
  simp only [Matrix.submatrix_apply, symMomentMatrixB, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, swap12]
  fin_cases i <;> fin_cases j <;>
    simp [symMatrixBOfInv, h0, h3]
  · rw [h1.1, h2.1]; ring
  · rw [h1.2.1, h2.2.1, hinv]; ring
  · rw [h1.2.2.1, h2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.1, h2.2.2.2.1, hinv]; ring
  · rw [hsym1 0 2, hsym2 0 2, h1.2.1, h2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, hinv]; ring
  · rw [hsym1 0 1, hsym2 0 1, h1.2.2.1, h2.2.2.1, hinv]; ring
  · rw [hsym1 2 1, hsym2 2 1, h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, hinv]; ring
  · rw [hsym1 0 3, hsym2 0 3, h1.2.2.2.1, h2.2.2.2.1, hinv]; ring
  · rw [hsym1 2 3, hsym2 2 3, h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, hinv]; ring
  · rw [hsym1 1 3, hsym2 1 3, h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, hinv]; ring
  · rw [h1.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2, hinv]
    simp only [invVec]
    ring

/-- Both symmetrized moment matrices are always symmetric (`IsHermitian` over `ℝ`). -/
theorem symMomentMatrixA_isHermitian (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (symMomentMatrixA ρ).IsHermitian :=
  isHermitian_half_add (momentMatrixGen_isHermitian _ _) (momentMatrixGen_isHermitian _ _)

/-- `symMomentMatrixB ρ` is always symmetric (`IsHermitian` over `ℝ`). -/
theorem symMomentMatrixB_isHermitian (ρ : Matrix (κ × n) (κ × n) ℂ) :
    (symMomentMatrixB ρ).IsHermitian :=
  isHermitian_half_add (momentMatrixGen_isHermitian _ _) (momentMatrixGen_isHermitian _ _)

/-- The minimum eigenvalue `λ_min(M)` of a real symmetric `4 × 4` matrix. -/
def minEig4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty hM.eigenvalues

/-- A real symmetric `4 × 4` matrix is positive semidefinite iff its minimum eigenvalue is `≥ 0`. -/
theorem minEig4_nonneg_iff_posSemidef {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) :
    0 ≤ minEig4 hM ↔ M.PosSemidef := by
  rw [hM.posSemidef_iff_eigenvalues_nonneg, Pi.le_def, minEig4, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left, Pi.zero_apply]

/-- The entanglement certificate `E(ρ) = min(λ_min(M̄_A(ρ)), λ_min(M̄_B(ρ)))` of Eq. (3.13). -/
def certificateE (ρ : Matrix (κ × n) (κ × n) ℂ) : ℝ :=
  min (minEig4 (symMomentMatrixA_isHermitian ρ)) (minEig4 (symMomentMatrixB_isHermitian ρ))

/-- **Eq. (3.13) soundness**: `E(ρ) ≥ 0` on every separable state, so `E(ρ) < 0` certifies
entanglement. -/
theorem certificateE_soundness {ρ : Matrix (κ × n) (κ × n) ℂ} :
    (IsSeparable ρ → 0 ≤ certificateE ρ) ∧ (certificateE ρ < 0 → ¬ IsSeparable ρ) := by
  have h1 : IsSeparable ρ → 0 ≤ certificateE ρ := fun hsep =>
    le_min
      ((minEig4_nonneg_iff_posSemidef _).mpr (separable_symMomentMatrixA_posSemidef hsep))
      ((minEig4_nonneg_iff_posSemidef _).mpr (separable_symMomentMatrixB_posSemidef hsep))
  exact ⟨h1, fun hneg hsep => absurd (h1 hsep) (not_le.mpr hneg)⟩

end InvariantsAndCertificate

/-! ## Section 2: Local Randomized Measurement Protocol and 10 Index-Equality Classes (`c004`) -/

section ProtocolAndClasses

/-- Local product unitary `uA ⊗ uB` on `Fin dA × Fin dB`. -/
def localUnitary {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  uA.1 ⊗ₖ uB.1

/-- `uA ⊗ uB` is unitary (`(uA ⊗ uB)† (uA ⊗ uB) = 1` and `(uA ⊗ uB) (uA ⊗ uB)† = 1`). -/
theorem localUnitary_unitary {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ) :
    (localUnitary uA uB)ᴴ * localUnitary uA uB = 1 ∧
    localUnitary uA uB * (localUnitary uA uB)ᴴ = 1 := by
  have hA1 : uA.1ᴴ * uA.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp uA.2
  have hA2 : uA.1 * uA.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp uA.2
  have hB1 : uB.1ᴴ * uB.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp uB.2
  have hB2 : uB.1 * uB.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp uB.2
  constructor
  · simp only [localUnitary, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hA1, hB1, Matrix.one_kronecker_one]
  · simp only [localUnitary, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hA2, hB2, Matrix.one_kronecker_one]

/-- Born probability `p_ρ(i | uA ⊗ uB) = Re ((uA ⊗ uB) ρ (uA ⊗ uB)†)_{i, i}` (Sec. III.A). -/
def localBornProb {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (i : Fin dA × Fin dB) : ℝ :=
  ((localUnitary uA uB * ρ * (localUnitary uA uB)ᴴ) i i).re

/-- Local Born probabilities are nonnegative for every PSD state `ρ`. -/
theorem localBornProb_nonneg {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef)
    (i : Fin dA × Fin dB) : 0 ≤ localBornProb uA uB ρ i := by
  have hpsd : (localUnitary uA uB * ρ * (localUnitary uA uB)ᴴ).PosSemidef := by
    have hconj := hρ.mul_mul_conjTranspose_same (localUnitary uA uB)
    simpa [Matrix.mul_assoc] using hconj
  have hd := hpsd.diag_nonneg (i := i)
  exact (Complex.nonneg_iff.mp hd).1

/-- Local Born probabilities sum to `1` for every unit-trace state `ρ`. -/
theorem localBornProb_sum_one {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hTr : ρ.trace = 1) :
    ∑ i : Fin dA × Fin dB, localBornProb uA uB ρ i = 1 := by
  have hsum : (∑ i : Fin dA × Fin dB, localBornProb uA uB ρ i) =
      ((localUnitary uA uB * ρ * (localUnitary uA uB)ᴴ).trace).re := by
    simp [localBornProb, Matrix.trace, Matrix.diag_apply]
  rw [hsum, Matrix.trace_mul_cycle, (localUnitary_unitary uA uB).1, one_mul, hTr, Complex.one_re]

/-- Setting-conditioned single-shot outcome distribution `p_ρ(· | u)` (Eq. (3.2)). -/
def localOutcomeDist {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1) :
    FinDist (Fin dA × Fin dB) where
  prob := localBornProb uA uB ρ
  nonneg := localBornProb_nonneg uA uB hρ
  sum_one := localBornProb_sum_one uA uB hTr

/-- Local 3-index equality pattern on one subsystem:
`0` = all distinct `[123]`, `1` = exactly two equal `[21]`, `2` = all equal `[1³]`. -/
def localPattern {d : ℕ} (a b c : Fin d) : Fin 3 :=
  if a = b ∧ b = c then 2
  else if a = b ∨ a = c ∨ b = c then 1
  else 0

/-- Exact classification of an outcome triple `(i₁, i₂, i₃) ∈ Ω³` into the 10 index-equality
classes in Appendix A row order:
- `0`: `([123], [123])`
- `1`: `([123], [21])`
- `2`: `([123], [1³])`
- `3`: `([21], [123])`
- `4`: `([21], [21])∥` (matching pair aligned across A and B)
- `5`: `([21], [21])×` (matching pair crossed across A and B)
- `6`: `([21], [1³])`
- `7`: `([1³], [123])`
- `8`: `([1³], [21])`
- `9`: `([1³], [1³])`. -/
def classOfTriple {dA dB : ℕ}
    (t : (Fin dA × Fin dB) × (Fin dA × Fin dB) × (Fin dA × Fin dB)) : Fin 10 :=
  let (a1, b1) := t.1
  let (a2, b2) := t.2.1
  let (a3, b3) := t.2.2
  match localPattern a1 a2 a3, localPattern b1 b2 b3 with
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ =>
      if (a1 = a2 ∧ b1 = b2) ∨ (a1 = a3 ∧ b1 = b3) ∨ (a2 = a3 ∧ b2 = b3) then 4 else 5
  | ⟨1, _⟩, ⟨2, _⟩ => 6
  | ⟨2, _⟩, ⟨0, _⟩ => 7
  | ⟨2, _⟩, ⟨1, _⟩ => 8
  | ⟨2, _⟩, ⟨2, _⟩ => 9

/-- Deterministic indicator `h_μ(i₁, i₂, i₃) = 1[(i₁, i₂, i₃) ∈ C_μ]` (Sec. III.A). -/
def hClass {dA dB : ℕ} (μ : Fin 10)
    (t : (Fin dA × Fin dB) × (Fin dA × Fin dB) × (Fin dA × Fin dB)) : ℝ :=
  if classOfTriple t = μ then 1 else 0

/-- The 10 index-equality classes form an exact partition of `Ω³`. -/
theorem sum_hClass_eq_one {dA dB : ℕ}
    (t : (Fin dA × Fin dB) × (Fin dA × Fin dB) × (Fin dA × Fin dB)) :
    ∑ μ : Fin 10, hClass μ t = 1 := by
  simp [hClass]

/-- True cardinalities `k_μ = |C_μ|` of the 10 classes in Appendix A order (repairing the
misprinted `k₁` and `k₂` of Sec. III.A p. 3, cf. Erratum `e001`). -/
def trueClassCard (dA dB : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => dA * (dA - 1) * (dA - 2) * (dB * (dB - 1) * (dB - 2))
  | ⟨1, _⟩ => dA * (dA - 1) * (dA - 2) * (3 * dB * (dB - 1))
  | ⟨2, _⟩ => dA * (dA - 1) * (dA - 2) * dB
  | ⟨3, _⟩ => 3 * dA * (dA - 1) * (dB * (dB - 1) * (dB - 2))
  | ⟨4, _⟩ => 3 * dA * (dA - 1) * (dB * (dB - 1))
  | ⟨5, _⟩ => 6 * dA * (dA - 1) * (dB * (dB - 1))
  | ⟨6, _⟩ => 3 * dA * (dA - 1) * dB
  | ⟨7, _⟩ => dA * (dB * (dB - 1) * (dB - 2))
  | ⟨8, _⟩ => dA * (3 * dB * (dB - 1))
  | ⟨9, _⟩ => dA * dB

/-- Exact 1-party pattern counts: `|[123]| = d(d-1)(d-2)`, `|[21]| = 3d(d-1)`, `|[1³]| = d`. -/
theorem card_localPattern (d : ℕ) :
    (Finset.univ.filter fun t : Fin d × Fin d × Fin d => localPattern t.1 t.2.1 t.2.2 = 0).card =
      d * (d - 1) * (d - 2) ∧
    (Finset.univ.filter fun t : Fin d × Fin d × Fin d => localPattern t.1 t.2.1 t.2.2 = 1).card =
      3 * d * (d - 1) ∧
    (Finset.univ.filter fun t : Fin d × Fin d × Fin d => localPattern t.1 t.2.1 t.2.2 = 2).card =
      d := by
  have h2 : (Finset.univ.filter fun t : Fin d × Fin d × Fin d =>
      localPattern t.1 t.2.1 t.2.2 = 2).card = d := by
    have heq : (Finset.univ.filter fun t : Fin d × Fin d × Fin d =>
        localPattern t.1 t.2.1 t.2.2 = 2) =
        Finset.univ.image (fun a : Fin d => (a, a, a)) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        by_cases h1 : a = b ∧ b = c
        · exact ⟨a, rfl, h1.1, h1.1.trans h1.2⟩
        · exfalso
          by_cases h2 : a = b ∨ a = c ∨ b = c <;> simp [localPattern, h1, h2] at h
      · rintro ⟨x, rfl, rfl, rfl⟩
        simp [localPattern]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  have hpair : ∀ (f : Fin d × Fin d → Fin d × Fin d × Fin d),
      Function.Injective f →
      ((Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2)).image f).card =
        d * (d - 1) := by
    intro f hinj
    rw [Finset.card_image_of_injective _ hinj]
    have hcomp : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2)).card +
        (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d * d := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d × Fin d)))
        (p := fun p => p.1 = p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      have hne : Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2) =
          Finset.univ.filter (fun p : Fin d × Fin d => ¬ p.1 = p.2) := rfl
      rw [hne]
      omega
    have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
      have heq : Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2) =
          Finset.univ.image (fun a : Fin d => (a, a)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨x, hx1, hx2⟩ => hx1.symm.trans hx2⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simp
    cases d with
    | zero => simp
    | succ m =>
      have : (m + 1) * m = (m + 1) * (m + 1) - (m + 1) := by
        rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel]
      omega
  have h1 : (Finset.univ.filter fun t : Fin d × Fin d × Fin d =>
      localPattern t.1 t.2.1 t.2.2 = 1).card = 3 * d * (d - 1) := by
    let S := Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2)
    let S12 := S.image (fun p => (p.1, p.1, p.2))
    let S13 := S.image (fun p => (p.1, p.2, p.1))
    let S23 := S.image (fun p => (p.2, p.1, p.1))
    have hdisj12 : Disjoint S12 S13 := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b, c⟩ h12 h13
      rcases Finset.mem_image.mp h12 with ⟨⟨x, y⟩, hxy, hEq1⟩
      rcases Finset.mem_image.mp h13 with ⟨⟨u, v⟩, huv, hEq2⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy huv
      have := hEq1.trans hEq2.symm
      simp only [Prod.mk.injEq] at this
      exact hxy (this.1.trans this.2.2.symm)
    have hdisj12_23 : Disjoint S12 S23 := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b, c⟩ h12 h23
      rcases Finset.mem_image.mp h12 with ⟨⟨x, y⟩, hxy, hEq1⟩
      rcases Finset.mem_image.mp h23 with ⟨⟨u, v⟩, huv, hEq2⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy huv
      have := hEq1.trans hEq2.symm
      simp only [Prod.mk.injEq] at this
      exact hxy (this.2.1.trans this.2.2.symm)
    have hdisj13_23 : Disjoint S13 S23 := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b, c⟩ h13 h23
      rcases Finset.mem_image.mp h13 with ⟨⟨x, y⟩, hxy, hEq1⟩
      rcases Finset.mem_image.mp h23 with ⟨⟨u, v⟩, huv, hEq2⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy huv
      have := hEq1.trans hEq2.symm
      simp only [Prod.mk.injEq] at this
      exact hxy (this.2.2.trans this.2.1.symm)
    have hunion : (Finset.univ.filter fun t : Fin d × Fin d × Fin d =>
        localPattern t.1 t.2.1 t.2.2 = 1) = (S12 ∪ S13) ∪ S23 := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        S12, S13, S23, S, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        have hnot2 : ¬ (a = b ∧ b = c) := by
          intro h2'; simp [localPattern, h2'] at h
        have hor : a = b ∨ a = c ∨ b = c := by
          by_contra hc; simp [localPattern, hnot2, hc] at h
        rcases hor with hab | hac | hbc
        · left; left; exact ⟨(a, c), fun h => hnot2 ⟨hab, hab.symm.trans h⟩, rfl, hab, rfl⟩
        · left; right; exact ⟨(a, b), fun h => hnot2 ⟨h, h.symm.trans hac⟩, rfl, rfl, hac⟩
        · right; exact ⟨(b, a), fun h => hnot2 ⟨h.symm, hbc⟩, rfl, rfl, hbc⟩
      · rintro ((⟨⟨x, y⟩, hxy, rfl, rfl, rfl⟩ | ⟨⟨x, y⟩, hxy, rfl, rfl, rfl⟩) |
            ⟨⟨x, y⟩, hxy, rfl, rfl, rfl⟩)
        · simp [localPattern, hxy]
        · simp [localPattern, hxy]
        · have hyx : y ≠ x := hxy.symm
          simp [localPattern, hyx]
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj12_23, hdisj13_23⟩),
      Finset.card_union_of_disjoint hdisj12,
      hpair _ (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2),
      hpair _ (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1),
      hpair _ (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.1)]
    ring
  have hsum : (Finset.univ.filter fun t : Fin d × Fin d × Fin d =>
        localPattern t.1 t.2.1 t.2.2 = 0).card +
      (Finset.univ.filter fun t : Fin d × Fin d × Fin d =>
        localPattern t.1 t.2.1 t.2.2 = 1).card +
      (Finset.univ.filter fun t : Fin d × Fin d × Fin d =>
        localPattern t.1 t.2.1 t.2.2 = 2).card = d * d * d := by
    have htot := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin d × Fin d × Fin d)))
      (t := (Finset.univ : Finset (Fin 3)))
      (f := fun t => localPattern t.1 t.2.1 t.2.2) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fin.sum_univ_three] at htot
    rw [← mul_assoc] at htot
    omega
  refine ⟨?_, h1, h2⟩
  rw [h1, h2] at hsum
  match d with
  | 0 => simp
  | 1 => decide
  | m + 2 =>
    have halg : (m + 2) * (m + 1) * m + 3 * (m + 2) * (m + 1) + (m + 2) =
        (m + 2) * (m + 2) * (m + 2) := by ring
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hsum ⊢
    omega

private theorem sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private theorem sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

/-- The 10 true class cardinalities sum exactly to `(dA * dB)³` for every `dA, dB : ℕ`. -/
theorem sum_trueClassCard (dA dB : ℕ) :
    ∑ μ : Fin 10, trueClassCard dA dB μ = (dA * dB) ^ 3 := by
  have h1 : ∀ d : ℕ, d * (d - 1) * (d - 2) + 3 * d * (d - 1) + d = d ^ 3 := by
    intro d
    match d with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
      ring
  have hA := h1 dA
  have hB := h1 dB
  rw [sum_fin10]
  simp only [trueClassCard]
  have hmul : (dA * (dA - 1) * (dA - 2) + 3 * dA * (dA - 1) + dA) *
      (dB * (dB - 1) * (dB - 2) + 3 * dB * (dB - 1) + dB) = (dA * dB) ^ 3 := by
    rw [hA, hB]; ring
  linarith

/-- Conditional class probability vector `Y_μ(u) = E_ρ[h_μ(I₁, I₂, I₃) | U = u]` (Eqs. (3.4)–(3.5)). -/
def condClassProb {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (μ : Fin 10) : ℝ :=
  ∑ t : (Fin dA × Fin dB) × (Fin dA × Fin dB) × (Fin dA × Fin dB),
    hClass μ t * localBornProb uA uB ρ t.1 * localBornProb uA uB ρ t.2.1 *
      localBornProb uA uB ρ t.2.2

/-- For every fixed local unitary `uA ⊗ uB` and density operator `ρ`, `Y(u)` lies in the
10-dimensional probability simplex (`0 ≤ Y_μ(u)` and `∑_μ Y_μ(u) = 1`). -/
theorem condClassProb_in_simplex {dA dB : ℕ}
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1) :
    (∀ μ : Fin 10, 0 ≤ condClassProb uA uB ρ μ) ∧
    (∑ μ : Fin 10, condClassProb uA uB ρ μ = 1) := by
  constructor
  · intro μ
    refine Finset.sum_nonneg fun t _ => ?_
    have hh : 0 ≤ hClass μ t := by unfold hClass; split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg hh (localBornProb_nonneg uA uB hρ t.1))
      (localBornProb_nonneg uA uB hρ t.2.1)) (localBornProb_nonneg uA uB hρ t.2.2)
  · unfold condClassProb
    rw [Finset.sum_comm]
    have hterm : ∀ t : (Fin dA × Fin dB) × (Fin dA × Fin dB) × (Fin dA × Fin dB),
        (∑ μ : Fin 10, hClass μ t * localBornProb uA uB ρ t.1 *
          localBornProb uA uB ρ t.2.1 * localBornProb uA uB ρ t.2.2) =
        localBornProb uA uB ρ t.1 * localBornProb uA uB ρ t.2.1 *
          localBornProb uA uB ρ t.2.2 := fun t => by
      have hfactor : (∑ μ : Fin 10, hClass μ t * localBornProb uA uB ρ t.1 *
          localBornProb uA uB ρ t.2.1 * localBornProb uA uB ρ t.2.2) =
          (∑ μ : Fin 10, hClass μ t) * (localBornProb uA uB ρ t.1 *
            localBornProb uA uB ρ t.2.1 * localBornProb uA uB ρ t.2.2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hfactor, sum_hClass_eq_one, one_mul]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin dA × Fin dB,
        (∑ yz : (Fin dA × Fin dB) × (Fin dA × Fin dB),
          localBornProb uA uB ρ x * localBornProb uA uB ρ yz.1 * localBornProb uA uB ρ yz.2) =
          localBornProb uA uB ρ x := by
      intro x
      rw [Fintype.sum_prod_type]
      have hs := localBornProb_sum_one uA uB hTr
      calc ∑ y : Fin dA × Fin dB, ∑ z : Fin dA × Fin dB,
            localBornProb uA uB ρ x * localBornProb uA uB ρ y * localBornProb uA uB ρ z
          = ∑ y : Fin dA × Fin dB,
              (localBornProb uA uB ρ x * localBornProb uA uB ρ y) *
                ∑ z : Fin dA × Fin dB, localBornProb uA uB ρ z :=
            Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ y : Fin dA × Fin dB, localBornProb uA uB ρ x * localBornProb uA uB ρ y := by
            simp_rw [hs, mul_one]
        _ = localBornProb uA uB ρ x * ∑ y : Fin dA × Fin dB, localBornProb uA uB ρ y :=
            (Finset.mul_sum _ _ _).symm
        _ = localBornProb uA uB ρ x := by rw [hs, mul_one]
    simp_rw [hinner]
    exact localBornProb_sum_one uA uB hTr

/-- Ordered strictly increasing triples `(a, b, c)` with `0 ≤ a < b < c < NS` (Eq. (4.7)). -/
def orderedTriples (NS : ℕ) : Finset (Fin NS × Fin NS × Fin NS) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

/-- Exact cardinality `|orderedTriples NS| = NS.choose 3`. -/
theorem card_orderedTriples (NS : ℕ) : (orderedTriples NS).card = NS.choose 3 := by
  let f : Fin NS × Fin NS × Fin NS → Finset (Fin NS) := fun t => {t.1, t.2.1, t.2.2}
  have hinj : Set.InjOn f (orderedTriples NS : Set (Fin NS × Fin NS × Fin NS)) := by
    rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 hEq
    simp only [Finset.mem_coe, orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hm1 : ({a1, b1, c1} : Finset (Fin NS)).min' (by simp) = a1 := by
      apply le_antisymm (Finset.min'_le _ _ (by simp))
      refine Finset.le_min' _ _ _ fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h1.1
      · exact le_of_lt (lt_trans h1.1 h1.2)
    have hm2 : ({a2, b2, c2} : Finset (Fin NS)).min' (by simp) = a2 := by
      apply le_antisymm (Finset.min'_le _ _ (by simp))
      refine Finset.le_min' _ _ _ fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h2.1
      · exact le_of_lt (lt_trans h2.1 h2.2)
    have hM1 : ({a1, b1, c1} : Finset (Fin NS)).max' (by simp) = c1 := by
      apply le_antisymm _ (Finset.le_max' _ _ (by simp))
      refine Finset.max'_le _ _ _ fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact le_of_lt (lt_trans h1.1 h1.2)
      · exact le_of_lt h1.2
      · exact le_rfl
    have hM2 : ({a2, b2, c2} : Finset (Fin NS)).max' (by simp) = c2 := by
      apply le_antisymm _ (Finset.le_max' _ _ (by simp))
      refine Finset.max'_le _ _ _ fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact le_of_lt (lt_trans h2.1 h2.2)
      · exact le_of_lt h2.2
      · exact le_rfl
    dsimp only [f] at hEq
    have ha : a1 = a2 := by
      have hmin : ({a1, b1, c1} : Finset (Fin NS)).min' (by simp) =
          ({a2, b2, c2} : Finset (Fin NS)).min' (by simp) := by congr 1
      exact hm1.symm.trans (hmin.trans hm2)
    have hc : c1 = c2 := by
      have hmax : ({a1, b1, c1} : Finset (Fin NS)).max' (by simp) =
          ({a2, b2, c2} : Finset (Fin NS)).max' (by simp) := by congr 1
      exact hM1.symm.trans (hmax.trans hM2)
    have hb : b1 = b2 := by
      have hmem : b1 ∈ ({a2, b2, c2} : Finset (Fin NS)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hba | hbb | hbc
      · exfalso; rw [← ha] at hba; exact absurd hba (ne_of_gt h1.1)
      · exact hbb
      · exfalso; rw [← hc] at hbc; exact absurd hbc (ne_of_lt h1.2)
    exact Prod.ext ha (Prod.ext hb hc)
  have himg : (orderedTriples NS).image f = Finset.powersetCard 3 (Finset.univ : Finset (Fin NS)) := by
    ext S
    simp only [Finset.mem_image, orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨hab, hbc⟩, rfl⟩
      have hac : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have hab' : a ≠ b := ne_of_lt hab
      have hbc' : b ≠ c := ne_of_lt hbc
      simp [f, hab', hac, hbc']
    · intro hcard
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      -- Sort the three distinct elements `{a, b, c}`
      rcases lt_or_gt_of_ne hab with h1 | h1
      · rcases lt_or_gt_of_ne hbc with h2 | h2
        · exact ⟨(a, b, c), ⟨h1, h2⟩, rfl⟩
        · rcases lt_or_gt_of_ne hac with h3 | h3
          · exact ⟨(a, c, b), ⟨h3, h2⟩, by ext x; simp [f]; tauto⟩
          · exact ⟨(c, a, b), ⟨h3, h1⟩, by ext x; simp [f]; tauto⟩
      · rcases lt_or_gt_of_ne hac with h2 | h2
        · exact ⟨(b, a, c), ⟨h1, h2⟩, by ext x; simp [f]; tauto⟩
        · rcases lt_or_gt_of_ne hbc with h3 | h3
          · exact ⟨(b, c, a), ⟨h3, h2⟩, by ext x; simp [f]; tauto⟩
          · exact ⟨(c, b, a), ⟨h3, h1⟩, by ext x; simp [f]; tauto⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Setting-wise all-triples estimator `Ŷ_{NS}^{(s)}` of Eq. (4.8). -/
def settingEst {dA dB : ℕ} (NS : ℕ) (shots : Fin NS → Fin dA × Fin dB) (μ : Fin 10) : ℝ :=
  ((orderedTriples NS).card : ℝ)⁻¹ *
    ∑ t ∈ orderedTriples NS, hClass μ (shots t.1, shots t.2.1, shots t.2.2)

/-- For `NS ≥ 3`, `settingEst NS shots` lies in the 10-dimensional probability simplex. -/
theorem settingEst_in_simplex {dA dB : ℕ} {NS : ℕ} (hNS : 3 ≤ NS)
    (shots : Fin NS → Fin dA × Fin dB) :
    (∀ μ : Fin 10, 0 ≤ settingEst NS shots μ) ∧
    (∑ μ : Fin 10, settingEst NS shots μ = 1) := by
  have hcard_pos : 0 < (orderedTriples NS).card := by
    rw [card_orderedTriples]
    exact Nat.choose_pos hNS
  have hcard_ne : ((orderedTriples NS).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  constructor
  · intro μ
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun t _ => ?_)
    unfold hClass; split_ifs <;> norm_num
  · unfold settingEst
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_hClass_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hcard_ne

/-- Product i.i.d. distribution of `NS` shots under a finite distribution `p`. -/
def iidLaw {Ω : Type} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω) (NS : ℕ) : FinDist (Fin NS → Ω) :=
  independentSampleLaw (fun _ : Fin NS => p)

/-- Marginalization of a 3-distinct-index observable under `iidLaw p NS` equals the triple product
expectation `∑ p(x₁) p(x₂) p(x₃) f(x₁, x₂, x₃)`. -/
theorem iidLaw_expect_triple {Ω : Type} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω) {NS : ℕ}
    {a b c : Fin NS} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Ω × Ω × Ω → ℝ) :
    (iidLaw p NS).expect (fun ω => f (ω a, ω b, ω c)) =
      ∑ t : Ω × Ω × Ω, f t * p.prob t.1 * p.prob t.2.1 * p.prob t.2.2 := by
  unfold iidLaw FinDist.expect independentSampleLaw
  dsimp only
  let S : Finset (Fin NS) := {a, b, c}
  let R : Finset (Fin NS) := Finset.univ \ S
  have hdisj : Disjoint S R := disjoint_sdiff_self_right
  have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  let e : (Fin NS → Ω) ≃ (Ω × Ω × Ω) × (R → Ω) :=
    { toFun := fun ω => ((ω a, ω b, ω c), fun r => ω r.1)
      invFun := fun ⟨⟨x, y, z⟩, g⟩ i =>
        if h1 : i = a then x
        else if h2 : i = b then y
        else if h3 : i = c then z
        else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [S, h1, h2, h3]⟩⟩
      left_inv := fun ω => by
        funext i
        by_cases h1 : i = a
        · subst h1; simp
        · by_cases h2 : i = b
          · subst h2; simp [h1]
          · by_cases h3 : i = c
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      right_inv := fun ⟨⟨x, y, z⟩, g⟩ => by
        apply Prod.ext
        · simp [hab.symm, hac.symm, hbc.symm]
        · funext ⟨r, hr⟩
          have hnot : r ≠ a ∧ r ≠ b ∧ r ≠ c := by
            have := (Finset.mem_sdiff.mp hr).2
            simpa [S] using this
          simp [hnot.1, hnot.2.1, hnot.2.2] }
  rw [Fintype.sum_equiv e _ (fun q =>
    (p.prob q.1.1 * p.prob q.1.2.1 * p.prob q.1.2.2 * ∏ r : R, p.prob (q.2 r)) * f q.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hRprod : ∑ g : R → Ω, ∏ r : R, p.prob (g r) = 1 := by
      rw [← Fintype.prod_sum (fun _ : R => fun x : Ω => p.prob x)]
      simp [p.sum_one]
    calc ∑ g : R → Ω, (p.prob t.1 * p.prob t.2.1 * p.prob t.2.2 * ∏ r : R, p.prob (g r)) * f t
        = (f t * p.prob t.1 * p.prob t.2.1 * p.prob t.2.2) * ∑ g : R → Ω, ∏ r : R, p.prob (g r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
      _ = f t * p.prob t.1 * p.prob t.2.1 * p.prob t.2.2 := by rw [hRprod, mul_one]
  · intro ω
    dsimp only [e]
    congr 1
    have hprod : ∏ i : Fin NS, p.prob (ω i) =
        (∏ i ∈ S, p.prob (ω i)) * (∏ i ∈ R, p.prob (ω i)) := by
      rw [← Finset.prod_union hdisj, hunion]
    have hS : ∏ i ∈ S, p.prob (ω i) = p.prob (ω a) * p.prob (ω b) * p.prob (ω c) := by
      simp only [S]
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
        Finset.prod_singleton]
      ring
    have hR : ∏ i ∈ R, p.prob (ω i) = ∏ r : R, p.prob (ω r.1) :=
      (Finset.prod_coe_sort R (fun i => p.prob (ω i))).symm
    rw [hprod, hS, hR]
    rfl

/-- **Eq. (4.8)–(4.9) conditional unbiasedness**: for every `NS ≥ 3`, fixed setting `(uA, uB)`,
and density state `ρ`, `E_ρ[Ŷ_{NS} | U = u] = Y(u)`. -/
theorem settingEst_cond_unbiased {dA dB : ℕ} {NS : ℕ} (hNS : 3 ≤ NS)
    (uA : Matrix.unitaryGroup (Fin dA) ℂ) (uB : Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    (μ : Fin 10) :
    (iidLaw (localOutcomeDist uA uB hρ hTr) NS).expect (fun shots => settingEst NS shots μ) =
      condClassProb uA uB ρ μ := by
  have hcard_pos : 0 < (orderedTriples NS).card := by
    rw [card_orderedTriples]; exact Nat.choose_pos hNS
  have hcard_ne : ((orderedTriples NS).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  unfold settingEst FinDist.expect
  simp_rw [mul_left_comm _ ((orderedTriples NS).card : ℝ)⁻¹, ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t ∈ orderedTriples NS,
      (∑ x : Fin NS → Fin dA × Fin dB,
        (iidLaw (localOutcomeDist uA uB hρ hTr) NS).prob x *
          hClass μ (x t.1, x t.2.1, x t.2.2)) = condClassProb uA uB ρ μ := by
    intro t ht
    simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact iidLaw_expect_triple (localOutcomeDist uA uB hρ hTr)
      (ne_of_lt ht.1) (ne_of_lt (lt_trans ht.1 ht.2)) (ne_of_lt ht.2) (hClass μ)
  calc ∑ t ∈ orderedTriples NS, ∑ x : Fin NS → Fin dA × Fin dB,
        ((orderedTriples NS).card : ℝ)⁻¹ *
          ((iidLaw (localOutcomeDist uA uB hρ hTr) NS).prob x *
            hClass μ (x t.1, x t.2.1, x t.2.2))
      = ∑ t ∈ orderedTriples NS, ((orderedTriples NS).card : ℝ)⁻¹ * condClassProb uA uB ρ μ := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← Finset.mul_sum, hterm t ht]
    _ = condClassProb uA uB ρ μ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]

/-- Joint single-setting hierarchical distribution over `(setting g, NS shots)` for a finite
setting ensemble `μ_U`. -/
def singleSettingLaw {G : Type} [Fintype G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    (NS : ℕ) : FinDist (G × (Fin NS → Fin dA × Fin dB)) where
  prob := fun w => μU.prob w.1 * (iidLaw (localOutcomeDist (uA w.1) (uB w.1) hρ hTr) NS).prob w.2
  nonneg := fun w => mul_nonneg (μU.nonneg w.1)
    ((iidLaw (localOutcomeDist (uA w.1) (uB w.1) hρ hTr) NS).nonneg w.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact μU.sum_one

/-- Full hierarchical `NU`-setting × `NS`-shot experimental distribution (Eqs. (3.1)–(3.2)). -/
def globalExpLaw {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    (NU NS : ℕ) : FinDist (Fin NU → G × (Fin NS → Fin dA × Fin dB)) :=
  independentSampleLaw (fun _ : Fin NU => singleSettingLaw μU uA uB hρ hTr NS)

/-- Global estimator `Ŷ_{NU, NS} = (1 / NU) ∑_s Ŷ_{NS}^{(s)}` of Eq. (4.10). -/
def globalEst {G : Type} {dA dB : ℕ} (NU NS : ℕ)
    (W : Fin NU → G × (Fin NS → Fin dA × Fin dB)) (μ : Fin 10) : ℝ :=
  (NU : ℝ)⁻¹ * ∑ s : Fin NU, settingEst NS (W s).2 μ

/-- Ensemble-averaged target vector `Y = E_U[Y(U)]` of Eq. (3.6) / (4.10). -/
def ensembleClassProb {G : Type} [Fintype G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (μ : Fin 10) : ℝ :=
  μU.expect (fun g => condClassProb (uA g) (uB g) ρ μ)

/-- **Eq. (4.10) unconditional unbiasedness**: `E[Ŷ_{NU, NS}] = E_U[Y(U)]` for every `NU ≥ 1`
and `NS ≥ 3`. -/
theorem globalEst_unbiased {G : Type} [Fintype G] [DecidableEq G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
    {NU NS : ℕ} (hNU : 1 ≤ NU) (hNS : 3 ≤ NS) (μ : Fin 10) :
    (globalExpLaw μU uA uB hρ hTr NU NS).expect (fun W => globalEst NU NS W μ) =
      ensembleClassProb μU uA uB ρ μ := by
  have hNU_ne : (NU : ℝ) ≠ 0 := by exact_mod_cast (by omega : NU ≠ 0)
  have hsingle : (singleSettingLaw μU uA uB hρ hTr NS).expect
      (fun w => settingEst NS w.2 μ) = ensembleClassProb μU uA uB ρ μ := by
    unfold FinDist.expect singleSettingLaw ensembleClassProb
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact settingEst_cond_unbiased hNS (uA g) (uB g) hρ hTr μ
  have hwg : (fun W : Fin NU → G × (Fin NS → Fin dA × Fin dB) => globalEst NU NS W μ) =
      weightedSampleSum (fun _ : Fin NU => (NU : ℝ)⁻¹) (fun _ w => settingEst NS w.2 μ) := by
    funext W; simp [globalEst, weightedSampleSum, Finset.mul_sum]
  rw [hwg]
  unfold globalExpLaw
  rw [independent_weighted_expectation]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hNU_ne, one_mul]

end ProtocolAndClasses

/-! ## Section 3: Exact `S₃` Weingarten Calculus, Pole-Free Reconstruction, and Appendix A (`c005`, `c010`) -/

section WeingartenAndAppendixA

/-- Symmetric vectorization `svec(M) ∈ ℝ¹⁰` of a symmetric `4 × 4` matrix (Eq. (4.1)). -/
def svec4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 10 → ℝ
  | ⟨0, _⟩ => M 0 0
  | ⟨1, _⟩ => Real.sqrt 2 * M 0 1
  | ⟨2, _⟩ => Real.sqrt 2 * M 0 2
  | ⟨3, _⟩ => Real.sqrt 2 * M 0 3
  | ⟨4, _⟩ => M 1 1
  | ⟨5, _⟩ => Real.sqrt 2 * M 1 2
  | ⟨6, _⟩ => Real.sqrt 2 * M 1 3
  | ⟨7, _⟩ => M 2 2
  | ⟨8, _⟩ => Real.sqrt 2 * M 2 3
  | ⟨9, _⟩ => M 3 3

private theorem sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_four]

/-- Exact Hilbert–Schmidt isometry `‖svec(M)‖₂² = ∑_{i,j} M_{ij}²` for every symmetric `4 × 4`
matrix (Eq. (4.1)). -/
theorem svec4_norm_sq_eq_hs {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) :
    ∑ k : Fin 10, svec4 M k ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2 := by
  have hsym : ∀ i j : Fin 4, M j i = M i j := fun i j => by
    have := congr_fun (congr_fun hM i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [sum_fin10, sum_fin4]
  simp only [sum_fin4, svec4]
  rw [hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
  simp only [mul_pow, hsq2]
  ring

/-- `svec4` is linear in `M`. -/
theorem svec4_sub (M N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 10) :
    svec4 (M - N) k = svec4 M k - svec4 N k := by
  fin_cases k <;> simp [svec4, mul_sub]

/-- `svec4` commutes with scalar multiplication. -/
theorem svec4_smul (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 10) :
    svec4 (c • M) k = c * svec4 M k := by
  fin_cases k <;> simp [svec4] <;> ring

/-- Appendix A Eq. (A2): linear coefficient matrix `A_{M̄_A} ∈ ℝ^{10 × 9}`. -/
def AMbarA (dB : ℝ) : Matrix (Fin 10) (Fin 9) ℝ :=
  let s := Real.sqrt 2
  Matrix.of <| fin10Vec
    (fin9Vec 0 0 0 0 0 0 0 0 0)
    (fin9Vec 0 0 (s * (dB - 1)) 0 0 0 0 0 0)
    (fin9Vec (-s) 0 0 0 0 0 0 0 0)
    (fin9Vec 0 0 s 0 (-s) 0 0 0 0)
    (fin9Vec 0 0 0 0 0 0 (dB - 1) 0 0)
    (fin9Vec 0 0 s (-s) 0 0 0 0 0)
    (fin9Vec 0 0 0 0 0 0 s (-s) 0)
    (fin9Vec 1 (-1) 0 0 0 0 0 0 0)
    (fin9Vec 0 0 0 s 0 (-s) 0 0 0)
    (fin9Vec 0 0 0 0 0 0 0 1 (-(1 / 2 : ℝ)))

/-- Appendix A Eq. (A2): affine offset vector `b_A ∈ ℝ¹⁰`. -/
def bVecA (dB : ℝ) : Fin 10 → ℝ :=
  fin10Vec (dB - 1) 0 (Real.sqrt 2) 0 0 0 0 0 0 0

/-- Appendix A Eq. (A2)–(A3): linear coefficient matrix `A_{M̄_B} ∈ ℝ^{10 × 9}`. -/
def AMbarB (dA : ℝ) : Matrix (Fin 10) (Fin 9) ℝ :=
  let s := Real.sqrt 2
  Matrix.of <| fin10Vec
    (fin9Vec 0 0 0 0 0 0 0 0 0)
    (fin9Vec (s * (dA - 1)) 0 0 0 0 0 0 0 0)
    (fin9Vec 0 0 (-s) 0 0 0 0 0 0)
    (fin9Vec s 0 0 0 (-s) 0 0 0 0)
    (fin9Vec 0 (dA - 1) 0 0 0 0 0 0 0)
    (fin9Vec s 0 0 (-s) 0 0 0 0 0)
    (fin9Vec 0 s 0 0 0 (-s) 0 0 0)
    (fin9Vec 0 0 1 0 0 0 (-1) 0 0)
    (fin9Vec 0 0 0 s 0 0 0 (-s) 0)
    (fin9Vec 0 0 0 0 0 1 0 0 (-(1 / 2 : ℝ)))

/-- Appendix A Eq. (A2)–(A3): affine offset vector `b_B ∈ ℝ¹⁰`. -/
def bVecB (dA : ℝ) : Fin 10 → ℝ :=
  fin10Vec (dA - 1) 0 (Real.sqrt 2) 0 0 0 0 0 0 0

/-- Exact Appendix A Eq. (A1)–(A2) affine vectorization identity for `M̄_A`. -/
theorem svec4_symMatrixA_eq (dB : ℝ) (x : Fin 9 → ℝ) :
    svec4 (symMatrixAOfInv dB x) = AMbarA dB *ᵥ x + bVecA dB := by
  funext k
  fin_cases k <;>
    (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, sum_fin9]
     simp [svec4, symMatrixAOfInv, AMbarA, bVecA]
     try ring)

/-- Exact Appendix A Eq. (A1)–(A3) affine vectorization identity for `M̄_B`. -/
theorem svec4_symMatrixB_eq (dA : ℝ) (x : Fin 9 → ℝ) :
    svec4 (symMatrixBOfInv dA x) = AMbarB dA *ᵥ x + bVecB dA := by
  funext k
  fin_cases k <;>
    (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, sum_fin9]
     simp [svec4, symMatrixBOfInv, AMbarB, bVecB]
     try ring)

/-- Repaired Appendix A Eq. (A9) polynomial matrix `R_true(dA, dB)` (fixing both the doubled
last column and the swapped rows 4–5 on columns 4–5, cf. Erratum `e001`). -/
def R_true (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of <| fin10Vec
    (fin10Vec ((dA^2-2)*(dB^2-2)) (3*dB*(2-dA^2)) (4*dA^2-8) (3*dA*(2-dB^2))
        (6*dA*dB) (3*dA*dB) (-12*dA) (4*dB^2-8) (-12*dB) 8)
    (fin10Vec ((dA^2-2)*(dB+1)) ((dA^2-2)*(dB-1)) (4-2*dA^2) (-3*dA*(dB+1))
        (2*dA*(1-dB)) (dA*(1-dB)) (6*dA) (4*dB+4) (4*dB-4) (-4))
    (fin10Vec (dA^2-2) (3*dA^2-6) (2*dA^2-4) (-3*dA)
        (-6*dA) (-3*dA) (-6*dA) 4 12 4)
    (fin10Vec ((dA+1)*(dB^2-2)) (-3*dB*(dA+1)) (4*dA+4) ((dA-1)*(dB^2-2))
        (2*dB*(1-dA)) (dB*(1-dA)) (4*dA-4) (4-2*dB^2) (6*dB) (-4))
    (fin10Vec (dA*dB+dA+dB+1) (dA*dB-dA+dB-1) (-2*dA-2) (dA*dB+dA-dB-1)
        (-2*dA-2*dB-2) (dA*dB+dA+dB+3) (2-2*dA) (-2*dB-2) (2-2*dB) 2)
    (fin10Vec (dA*dB+dA+dB+1) (dA*dB-dA+dB-1) (-2*dA-2) (dA*dB+dA-dB-1)
        (dA*dB+2) (-dA-dB-1) (2-2*dA) (-2*dB-2) (2-2*dB) 2)
    (fin10Vec (dA+1) (3*dA+3) (2*dA+2) (dA-1)
        (2*dA-2) (dA-1) (2*dA-2) (-2) (-6) (-2))
    (fin10Vec (dB^2-2) (-3*dB) 4 (3*dB^2-6)
        (-6*dB) (-3*dB) 12 (2*dB^2-4) (-6*dB) 4)
    (fin10Vec (dB+1) (dB-1) (-2) (3*dB+3)
        (2*dB-2) (dB-1) (-6) (2*dB+2) (2*dB-2) (-2))
    (fin10Vec 1 3 2 3 6 3 6 2 6 2)

/-- Row multiplicity factor `c_r ∈ {1, 3, 6}` arising after analytically canceling `(dA-2)(dB-2)`
in `K(dA, dB) · D(dA, dB) · ω_A ω_B`. -/
def pfwdRowMult : Fin 10 → ℝ :=
  fin10Vec 1 3 1 3 3 6 3 1 3 1

/-- Pole-free probability-level forward Weingarten matrix `P_fwd(dA, dB) = K · M_true(dA, dB)`
valid for **all** `dA, dB ≥ 1` (including qubits `dA = 2` or `dB = 2` where `ω_α` and `K⁻¹`
blow up). -/
def P_fwd (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun r c =>
    pfwdRowMult r * R_true dA dB r c / ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2))

/-- Exact 1-party third-order inverse matrix `W₁(d)` (polynomial in `d`, zero poles!). -/
def W1 (d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c => match r.val, c.val with
    | 0, _ => 1
    | 1, 0 => -1
    | 1, 1 => (d - 2) / 3
    | 1, _ => d
    | _, 0 => 1
    | _, 1 => -(d - 1) / 2
    | _, _ => (d ^ 2 + 1) / 2

/-- Exact pole-free bipartite inverse matrix `W_inv(dA, dB) = M_true(dA, dB)⁻¹ K(dA, dB)⁻¹`
(pure degree-≤2 polynomials in `dA, dB`, valid for **all** `dA, dB ≥ 1` including qubits!). -/
def W_inv (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  let a1 := (dA - 2) / 3
  let a2 := dA
  let a3 := -(dA - 1) / 2
  let a4 := (dA ^ 2 + 1) / 2
  let b1 := (dB - 2) / 3
  let b2 := dB
  let b3 := -(dB - 1) / 2
  let b4 := (dB ^ 2 + 1) / 2
  Matrix.of <| fin10Vec
    (fin10Vec 1 1 1 1 1 1 1 1 1 1)
    (fin10Vec (-1) b1 b2 (-1) b1 b1 b2 (-1) b1 b2)
    (fin10Vec 1 b3 b4 1 b3 b3 b4 1 b3 b4)
    (fin10Vec (-1) (-1) (-1) a1 a1 a1 a1 a2 a2 a2)
    (fin10Vec 1 (-b1) (-b2) (-a1) (-(dA+dB-1)/3) (((dA-1)*(dB-1)+2)/6)
        (a1*b2) (-a2) (a2*b1) (a2*b2))
    (fin10Vec 1 (-b1) (-b2) (-a1) ((dA*dB+2)/3) (-(dA+dB-1)/3)
        (a1*b2) (-a2) (a2*b1) (a2*b2))
    (fin10Vec (-1) (-b3) (-b4) a1 (a1*b3) (a1*b3) (a1*b4) a2 (a2*b3) (a2*b4))
    (fin10Vec 1 1 1 a3 a3 a3 a3 a4 a4 a4)
    (fin10Vec (-1) b1 b2 (-a3) (a3*b1) (a3*b1) (a3*b2) (-a4) (a4*b1) (a4*b2))
    (fin10Vec 2 (2*b3) (2*b4) (2*a3) (2*a3*b3) (2*a3*b3) (2*a3*b4)
        (2*a4) (2*a4*b3) (2*a4*b4))

private theorem W_inv_mul_P_fwd_row (dA dB : ℝ) (i : Fin 10)
    (hi : ∀ j : Fin 10,
      (∑ k : Fin 10, W_inv dA dB i k * (pfwdRowMult k * R_true dA dB k j)) =
        (if i = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2))) :
    ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2) ≠ 0) → ∀ (j : Fin 10),
      (W_inv dA dB * P_fwd dA dB) i j = (1 : Matrix (Fin 10) (Fin 10) ℝ) i j := by
  intro hden j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hpull :
      (∑ k : Fin 10, W_inv dA dB i k * P_fwd dA dB k j) =
      (∑ k : Fin 10, W_inv dA dB i k * (pfwdRowMult k * R_true dA dB k j)) /
        ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
    simp only [P_fwd, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div]
  rw [hpull, div_eq_iff hden]
  exact hi j

private theorem W_inv_mul_P_fwd_r0 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 0 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (0 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r1 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 1 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (1 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r2 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 2 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (2 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r3 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 3 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (3 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r4 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 4 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (4 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r5 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 5 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (5 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r6 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 6 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (6 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r7 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 7 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (7 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r8 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 8 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (8 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

private theorem W_inv_mul_P_fwd_r9 (dA dB : ℝ) (j : Fin 10) :
    (∑ k : Fin 10, W_inv dA dB 9 k * (pfwdRowMult k * R_true dA dB k j)) =
      (if (9 : Fin 10) = j then 1 else 0) * ((dA + 1) * (dA + 2) * (dB + 1) * (dB + 2)) := by
  rw [sum_fin10]
  fin_cases j <;> (simp [W_inv, pfwdRowMult, R_true]; ring)

/-- **Exact universal Weingarten inversion (left inverse)**: `W_inv(dA, dB) * P_fwd(dA, dB) = 1`
for ALL real `dA, dB` with `(dA + 1)(dA + 2)(dB + 1)(dB + 2) ≠ 0` (in particular all `dA, dB ≥ 1`,
including qubits `d = 2`). -/
theorem W_inv_mul_P_fwd {dA dB : ℝ}
    (hden : (dA + 1) * (dA + 2) * (dB + 1) * (dB + 2) ≠ 0) :
    W_inv dA dB * P_fwd dA dB = 1 := by
  ext i j
  fin_cases i
  · exact W_inv_mul_P_fwd_row dA dB 0 (W_inv_mul_P_fwd_r0 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 1 (W_inv_mul_P_fwd_r1 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 2 (W_inv_mul_P_fwd_r2 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 3 (W_inv_mul_P_fwd_r3 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 4 (W_inv_mul_P_fwd_r4 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 5 (W_inv_mul_P_fwd_r5 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 6 (W_inv_mul_P_fwd_r6 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 7 (W_inv_mul_P_fwd_r7 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 8 (W_inv_mul_P_fwd_r8 dA dB) hden j
  · exact W_inv_mul_P_fwd_row dA dB 9 (W_inv_mul_P_fwd_r9 dA dB) hden j

/-- **Exact universal Weingarten inversion (right inverse)**: `P_fwd(dA, dB) * W_inv(dA, dB) = 1`. -/
theorem P_fwd_mul_W_inv {dA dB : ℝ}
    (hden : (dA + 1) * (dA + 2) * (dB + 1) * (dB + 2) ≠ 0) :
    P_fwd dA dB * W_inv dA dB = 1 :=
  mul_eq_one_comm.mp (W_inv_mul_P_fwd hden)

/-- Diagonal factor `D(dA, dB)` of Appendix A Eq. (A8). -/
def D_diag (dA dB : ℝ) : Fin 10 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => dB - 2
  | ⟨2, _⟩ => (dB - 1) * (dB - 2)
  | ⟨3, _⟩ => dA - 2
  | ⟨4, _⟩ => (dA - 2) * (dB - 2)
  | ⟨5, _⟩ => (dA - 2) * (dB - 2)
  | ⟨6, _⟩ => (dA - 2) * (dB - 1) * (dB - 2)
  | ⟨7, _⟩ => (dA - 1) * (dA - 2)
  | ⟨8, _⟩ => (dA - 1) * (dA - 2) * (dB - 2)
  | ⟨9, _⟩ => (dA - 1) * (dA - 2) * (dB - 1) * (dB - 2)

/-- Repaired Appendix A Eq. (A6) correlator matrix `M_true(dA, dB) = ω_A ω_B D R_true`
(well-defined for `dA, dB ≥ 3`). -/
def M_true (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  let wA := (dA * (dA ^ 2 - 1) * (dA ^ 2 - 4))⁻¹
  let wB := (dB * (dB ^ 2 - 1) * (dB ^ 2 - 4))⁻¹
  Matrix.of fun r c => wA * wB * D_diag dA dB r * R_true dA dB r c

/-- Exact identity `K · M_true(dA, dB) = P_fwd(dA, dB)` for all `dA, dB ≥ 3` (reconciling
Appendix A Eq. (A5)–(A8) with the pole-free probability map `P_fwd`). -/
theorem K_mul_M_true_eq_P_fwd {dA dB : ℕ} (hdA : 3 ≤ dA) (hdB : 3 ≤ dB) :
    Matrix.diagonal (fun r : Fin 10 => (trueClassCard dA dB r : ℝ)) * M_true dA dB =
      P_fwd dA dB := by
  have ha0 : (dA : ℝ) ≠ 0 := by exact_mod_cast (by omega : dA ≠ 0)
  have ha1 : (dA : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (dA : ℝ) := by exact_mod_cast (by omega : 1 < dA)
    linarith
  have ha2 : (dA : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (dA : ℝ) := by exact_mod_cast (by omega : 2 < dA)
    linarith
  have hap1 : (dA : ℝ) + 1 ≠ 0 := by positivity
  have hap2 : (dA : ℝ) + 2 ≠ 0 := by positivity
  have hb0 : (dB : ℝ) ≠ 0 := by exact_mod_cast (by omega : dB ≠ 0)
  have hb1 : (dB : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (dB : ℝ) := by exact_mod_cast (by omega : 1 < dB)
    linarith
  have hb2 : (dB : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (dB : ℝ) := by exact_mod_cast (by omega : 2 < dB)
    linarith
  have hbp1 : (dB : ℝ) + 1 ≠ 0 := by positivity
  have hbp2 : (dB : ℝ) + 2 ≠ 0 := by positivity
  have hsubA1 : ((dA - 1 : ℕ) : ℝ) = (dA : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dA), Nat.cast_one]
  have hsubA2 : ((dA - 2 : ℕ) : ℝ) = (dA : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ dA), Nat.cast_ofNat]
  have hsubB1 : ((dB - 1 : ℕ) : ℝ) = (dB : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dB), Nat.cast_one]
  have hsubB2 : ((dB - 2 : ℕ) : ℝ) = (dB : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ dB), Nat.cast_ofNat]
  have hfacA : (dA : ℝ) * ((dA : ℝ) ^ 2 - 1) * ((dA : ℝ) ^ 2 - 4) =
      (dA : ℝ) * ((dA : ℝ) - 1) * ((dA : ℝ) + 1) * ((dA : ℝ) - 2) * ((dA : ℝ) + 2) := by ring
  have hfacB : (dB : ℝ) * ((dB : ℝ) ^ 2 - 1) * ((dB : ℝ) ^ 2 - 4) =
      (dB : ℝ) * ((dB : ℝ) - 1) * ((dB : ℝ) + 1) * ((dB : ℝ) - 2) * ((dB : ℝ) + 2) := by ring
  ext r c
  rw [Matrix.diagonal_mul]
  simp only [M_true, P_fwd, Matrix.of_apply, hfacA, hfacB]
  fin_cases r <;>
    simp [trueClassCard, D_diag, pfwdRowMult, hsubA1, hsubA2, hsubB1, hsubB2] <;>
    field_simp

/-- Projection `P = [0_{9×1} | I₉] ∈ ℝ^{9 × 10}` of Eq. (A10) dropping `x₀ = 1`. -/
def projP : Matrix (Fin 9) (Fin 10) ℝ :=
  Matrix.of fun i j => if i.succ = j then 1 else 0

/-- Complete repaired Appendix A Eq. (A12)–(A13) linear reconstruction map
`L_Kinv(dA, dB) = P · W_inv(dA, dB) ∈ ℝ^{9 × 10}` mapping `Y ↦ x = (x₁, …, x₈, x_S)`
(pole-free for all `dA, dB ≥ 1`). -/
def L_Kinv (dA dB : ℝ) : Matrix (Fin 9) (Fin 10) ℝ := projP * W_inv dA dB

/-- Complete repaired Appendix A Eq. (A13) reconstruction maps
`B_{A, d} = A_{M̄_A} L K⁻¹` and `B_{B, d} = A_{M̄_B} L K⁻¹` (`∈ ℝ^{10 × 10}`). -/
def B_map_A (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ := AMbarA dB * L_Kinv dA dB

/-- Complete repaired `B`-orientation reconstruction map `B_{B, d} = A_{M̄_B} L K⁻¹`. -/
def B_map_B (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ := AMbarB dA * L_Kinv dA dB

/-- Entry formula `L_Kinv dA dB i j = W_inv dA dB i.succ j`. -/
theorem L_Kinv_apply (dA dB : ℝ) (i : Fin 9) (j : Fin 10) :
    L_Kinv dA dB i j = W_inv dA dB i.succ j := by
  simp only [L_Kinv, Matrix.mul_apply, projP, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Exact entry `(9, 9)` of `B_map_A dA dB`: `-(dA² + 1)(dB - 1)² / 4` (crucial for
proving `C_A(dA, dB) = ‖B_{A,d}‖_op ≥ (dA² + 1)(dB - 1)² / 4` and refuting Eq. (4.29)/(B8)). -/
theorem B_map_A_entry99 (dA dB : ℝ) :
    B_map_A dA dB 9 9 = -((dA ^ 2 + 1) * (dB - 1) ^ 2 / 4) := by
  rw [B_map_A, Matrix.mul_apply, sum_fin9]
  simp only [L_Kinv_apply]
  simp [AMbarA, W_inv]
  ring

/-- Exact entry `(9, 9)` of `B_map_B dA dB`: `-(dB² + 1)(dA - 1)² / 4`. -/
theorem B_map_B_entry99 (dA dB : ℝ) :
    B_map_B dA dB 9 9 = -((dB ^ 2 + 1) * (dA - 1) ^ 2 / 4) := by
  rw [B_map_B, Matrix.mul_apply, sum_fin9]
  simp only [L_Kinv_apply]
  simp [AMbarB, W_inv]
  ring

/-- `projP *ᵥ fullInvVec ρ = invVec ρ` (Eq. (A10)). -/
theorem projP_mulVec_fullInvVec {κ n : Type} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (ρ : Matrix (κ × n) (κ × n) ℂ) :
    projP *ᵥ fullInvVec ρ = invVec ρ := by
  funext i
  simp only [Matrix.mulVec, dotProduct, projP, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases i with
  | mk k hk => rfl

/-- **Schur–Weyl 3-copy permutation operator** `P_π` on `(Fin 3 → Fin d)`. -/
def permOp3 (d : ℕ) (π : Equiv.Perm (Fin 3)) :
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  Matrix.of fun i j => if ∀ r : Fin 3, i r = j (π r) then 1 else 0

/-- 3-fold tensor power `U^{⊗3}` on `(Fin 3 → Fin d)`. -/
def tensor3Op {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  Matrix.of fun i j => ∏ r : Fin 3, U (i r) (j r)

/-- Exact 3-copy trace identity on a single subsystem:
`Tr(P_π · ρ^{⊗3}) = (Tr ρ)³` for `π = e`, `Tr(ρ) Tr(ρ²)` for 2-cycles, `Tr(ρ³)` for 3-cycles. -/
theorem trace_permOp3_mul_tensor3 {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (π : Equiv.Perm (Fin 3)) :
    (permOp3 d π * tensor3Op ρ).trace =
      if π = 1 then ρ.trace ^ 3
      else if π * π = 1 then ρ.trace * (ρ * ρ).trace
      else (ρ * ρ * ρ).trace := by
  have hLHS : (permOp3 d π * tensor3Op ρ).trace =
      ∑ i : Fin 3 → Fin d, ∏ r : Fin 3, ρ (i r) (i (π r)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permOp3, tensor3Op,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have huniq : ∀ j : Fin 3 → Fin d, (∀ r, i r = j (π r)) ↔ j = fun r => i (π⁻¹ r) := by
      intro j
      constructor
      · intro h; funext r; simpa using (h (π⁻¹ r)).symm
      · rintro rfl r; simp
    simp_rw [huniq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Fintype.prod_equiv π⁻¹ _ _ (fun r => by simp)
  rw [hLHS]
  -- Evaluate explicitly over all 6 elements of `Equiv.Perm (Fin 3)`
  have hS3 : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨
      σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  have hsum3 : ∀ (f : Fin d → Fin d → Fin d → ℂ),
      (∑ i : Fin 3 → Fin d, f (i 0) (i 1) (i 2)) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, f a b c := by
    intro f
    let e : (Fin 3 → Fin d) ≃ Fin d × Fin d × Fin d :=
      { toFun := fun i => (i 0, i 1, i 2)
        invFun := fun ⟨a, b, c⟩ r => match r with | 0 => a | 1 => b | 2 => c
        left_inv := fun i => by funext r; fin_cases r <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    calc ∑ i : Fin 3 → Fin d, f (i 0) (i 1) (i 2)
        = ∑ t : Fin d × Fin d × Fin d, f t.1 t.2.1 t.2.2 :=
          Fintype.sum_equiv e (fun i => f (i 0) (i 1) (i 2)) (fun t => f t.1 t.2.1 t.2.2)
            (fun _ => rfl)
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, f a b c := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  have htr3 : ρ.trace ^ 3 = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ρ a a * ρ b b * ρ c c := by
    simp only [pow_three, Matrix.trace, Matrix.diag_apply]
    calc (∑ a : Fin d, ρ a a) * ((∑ b : Fin d, ρ b b) * (∑ c : Fin d, ρ c c))
        = ∑ a : Fin d, ρ a a * ((∑ b : Fin d, ρ b b) * (∑ c : Fin d, ρ c c)) :=
          Finset.sum_mul _ _ _
      _ = ∑ a : Fin d, ∑ b : Fin d, ρ a a * (ρ b b * ∑ c : Fin d, ρ c c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ρ a a * ρ b b * ρ c c := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
  have htr12 : ρ.trace * (ρ * ρ).trace =
      ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, ρ c c * (ρ a b * ρ b a) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have htr_cube : (ρ * ρ * ρ).trace =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ρ a b * ρ b c * ρ c a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ c : Fin d, (∑ b : Fin d, ρ a b * ρ b c) * ρ c a
        = ∑ c : Fin d, ∑ b : Fin d, ρ a b * ρ b c * ρ c a :=
          Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
      _ = ∑ b : Fin d, ∑ c : Fin d, ρ a b * ρ b c * ρ c a := Finset.sum_comm
  rcases hS3 π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [ite_true, Equiv.Perm.coe_one, id_eq, Fin.prod_univ_three]
    rw [hsum3 (fun a b c => ρ a a * ρ b b * ρ c c), htr3]
  · have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
    have hsq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = 1 := by decide
    simp only [hne, hsq, ite_false, ite_true, Fin.prod_univ_three,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
    rw [hsum3 (fun a b c => ρ a b * ρ b a * ρ c c), htr12]
    calc ∑ a, ∑ b, ∑ c, ρ a b * ρ b a * ρ c c
        = ∑ a, ∑ c, ∑ b, ρ a b * ρ b a * ρ c c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ρ c c * (ρ a b * ρ b a) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  · have hne : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
    have hsq : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 2 = 1 := by decide
    simp only [hne, hsq, ite_false, ite_true, Fin.prod_univ_three,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
    rw [hsum3 (fun a b c => ρ a c * ρ b b * ρ c a), htr12]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · have hne : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
    have hsq : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 1 2 = 1 := by decide
    simp only [hne, hsq, ite_false, ite_true, Fin.prod_univ_three,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
    rw [hsum3 (fun a b c => ρ a a * ρ b c * ρ c b), htr12]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1 := by decide
    have hsq : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) *
        (Equiv.swap 0 1 * Equiv.swap 1 2) ≠ 1 := by decide
    have hc0 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0) = 1 := by decide
    have hc1 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1) = 2 := by decide
    have hc2 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) = 0 := by decide
    simp only [hne, hsq, ite_false, Fin.prod_univ_three, hc0, hc1, hc2]
    rw [hsum3 (fun a b c => ρ a b * ρ b c * ρ c a), htr_cube]
  · have hne : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠ 1 := by decide
    have hsq : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) *
        (Equiv.swap 1 2 * Equiv.swap 0 1) ≠ 1 := by decide
    have hc0 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0) = 2 := by decide
    have hc1 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1) = 0 := by decide
    have hc2 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2) = 1 := by decide
    simp only [hne, hsq, ite_false, Fin.prod_univ_three, hc0, hc1, hc2]
    rw [hsum3 (fun a b c => ρ a c * ρ b a * ρ c b), htr_cube]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- Exact bipartite local third-order Haar/3-design moment law: an ensemble `(μU, uA, uB)`
satisfies `HasLocalHaar3rdMoments` if for every unit-trace bipartite density matrix `ρ`, its
ensemble-averaged 10-class probability vector equals `P_fwd dA dB *ᵥ fullInvVec ρ`. -/
def HasLocalHaar3rdMoments {G : Type} [Fintype G] {dA dB : ℕ}
    (μU : FinDist G)
    (uA : G → Matrix.unitaryGroup (Fin dA) ℂ) (uB : G → Matrix.unitaryGroup (Fin dB) ℂ) : Prop :=
  ∀ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), ρ.PosSemidef → ρ.trace = 1 →
    ensembleClassProb μU uA uB ρ = P_fwd dA dB *ᵥ fullInvVec ρ

/-- **Main reconstruction theorem (Eqs. (3.8), (4.2)–(4.3), (A11)–(A13))**: for EVERY
`dA, dB ≥ 1` (including qubits `d = 2`!) and any local unitary ensemble with exact third-order
Haar moments:
1. `W_inv dA dB *ᵥ Y = fullInvVec ρ` and `L_Kinv dA dB *ᵥ Y = invVec ρ`;
2. `svec4 (symMomentMatrixA ρ) = B_map_A dA dB *ᵥ Y + bVecA dB`;
3. `svec4 ((symMomentMatrixB ρ).submatrix swap12 swap12) = B_map_B dA dB *ᵥ Y + bVecB dA`;
4. For `dA, dB ≥ 3`, `Y = K *ᵥ (M_true dA dB *ᵥ fullInvVec ρ)`. -/
theorem local_third_order_reconstruction {G : Type} [Fintype G] {dA dB : ℕ}
    (_hdA : 1 ≤ dA) (_hdB : 1 ≤ dB)
    {μU : FinDist G}
    {uA : G → Matrix.unitaryGroup (Fin dA) ℂ} {uB : G → Matrix.unitaryGroup (Fin dB) ℂ}
    (hHaar : HasLocalHaar3rdMoments μU uA uB)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1) :
    let Y := ensembleClassProb μU uA uB ρ
    W_inv dA dB *ᵥ Y = fullInvVec ρ ∧
    L_Kinv dA dB *ᵥ Y = invVec ρ ∧
    svec4 (symMomentMatrixA ρ) = B_map_A dA dB *ᵥ Y + bVecA dB ∧
    svec4 ((symMomentMatrixB ρ).submatrix swap12 swap12) = B_map_B dA dB *ᵥ Y + bVecB dA ∧
    (3 ≤ dA → 3 ≤ dB →
      Y = Matrix.diagonal (fun r : Fin 10 => (trueClassCard dA dB r : ℝ)) *ᵥ
        (M_true dA dB *ᵥ fullInvVec ρ)) := by
  dsimp only
  have hden : ((dA : ℝ) + 1) * ((dA : ℝ) + 2) * ((dB : ℝ) + 1) * ((dB : ℝ) + 2) ≠ 0 := by
    positivity
  have hY : ensembleClassProb μU uA uB ρ = P_fwd dA dB *ᵥ fullInvVec ρ := hHaar ρ hρ hTr
  have hW : W_inv dA dB *ᵥ ensembleClassProb μU uA uB ρ = fullInvVec ρ := by
    rw [hY, Matrix.mulVec_mulVec, W_inv_mul_P_fwd hden, Matrix.one_mulVec]
  have hL : L_Kinv dA dB *ᵥ ensembleClassProb μU uA uB ρ = invVec ρ := by
    rw [L_Kinv, ← Matrix.mulVec_mulVec, hW, projP_mulVec_fullInvVec]
  refine ⟨hW, hL, ?_, ?_, ?_⟩
  · rw [symMomentMatrixA_eq_invMatrix hTr, svec4_symMatrixA_eq, Fintype.card_fin,
      B_map_A, ← Matrix.mulVec_mulVec, hL]
  · rw [symMomentMatrixB_reindexed_eq_invMatrix hTr, svec4_symMatrixB_eq, Fintype.card_fin,
      B_map_B, ← Matrix.mulVec_mulVec, hL]
  · intro h3A h3B
    rw [hY, Matrix.mulVec_mulVec, K_mul_M_true_eq_P_fwd h3A h3B]

/-- **Local-measurability obstruction for `x₉ = Tr(ρ³)` (Sec. III.B / `c005`)**:
Any two unit-trace bipartite operators with identical `x₁..x₈` and `x_S = x₉ + x₁₀` produce the
EXACT SAME forward third-order class probabilities `P_fwd *ᵥ fullInvVec`, even when their global
cubic moments `Tr(ρ³)` differ. Concretely, `maxEntState 2` (`|Φ₂⟩⟨Φ₂|`) and its partial transpose
`partialTransposeRef (maxEntState 2)` share identical `fullInvVec` (hence identical third-order
local measurement statistics), yet `Re Tr(ρ³) = 1 ≠ 1/4 = Re Tr((ρ^{T_A})³)`. -/
theorem cubic_moment_x9_local_obstruction :
    let ρ := maxEntState 2
    let ρΓ := partialTransposeRef (maxEntState 2)
    fullInvVec ρ = fullInvVec ρΓ ∧
    P_fwd 2 2 *ᵥ fullInvVec ρ = P_fwd 2 2 *ᵥ fullInvVec ρΓ ∧
    ((ρ * ρ * ρ).trace).re = 1 ∧
    ((ρΓ * ρΓ * ρΓ).trace).re = 1 / 4 ∧
    ((ρ * ρ * ρ).trace).re ≠ ((ρΓ * ρΓ * ρΓ).trace).re := by
  dsimp only
  have hfull : fullInvVec (maxEntState 2) = fullInvVec (partialTransposeRef (maxEntState 2)) := by
    funext i
    cases i with
    | mk k hk =>
      cases k with
      | zero =>
        simp [fullInvVec, trace_partialTransposeRef]
      | succ m =>
        simp only [fullInvVec]
        exact (congr_fun (invVec_partialTransposeRef (maxEntState 2)) ⟨m, by omega⟩).symm
  have hρ2 : maxEntState 2 * maxEntState 2 = maxEntState 2 :=
    pureState_mul_self (maxEntVec_norm 2 (by norm_num))
  have hTr1 : (maxEntState 2).trace = 1 := by
    simp [maxEntState, trace_pureState, maxEntVec_norm 2 (by norm_num)]
  have h9 : ((maxEntState 2 * maxEntState 2 * maxEntState 2).trace).re = 1 := by
    rw [hρ2, hρ2, hTr1, Complex.one_re]
  have h10 : ((partialTransposeRef (maxEntState 2) * partialTransposeRef (maxEntState 2) *
      partialTransposeRef (maxEntState 2)).trace).re = 1 / 4 := by
    rw [partialTransposeRef_maxEntState 2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, swapMat_mul_swapMat, one_mul,
      Matrix.trace_smul, swapMat_trace, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
    norm_num
  refine ⟨hfull, by rw [hfull], h9, h10, by linarith⟩

/-- **Concrete 2-qubit (`dA = dB = 2`) exact verification**: the 9-setting local Pauli MUB
3-design (`{Z, X, Y} × {Z, X, Y}`) on `|Φ₂⟩` produces the exact 10-class probability vector
`Y(|Φ₂⟩) = (0, 0, 0, 0, 3/8, 1/4, 1/8, 0, 1/8, 1/8)`, which coincides identically with
`P_fwd 2 2 *ᵥ fullInvVec (maxEntState 2)` and is inverted exactly by `W_inv 2 2` (despite
`K(2, 2)` being singular and `ω_A` dividing by zero!). -/
theorem twoQubit_maxEnt_pole_free_reconstruction :
    let Y_phi2 : Fin 10 → ℝ := fin10Vec 0 0 0 0 (3 / 8) (1 / 4) (1 / 8) 0 (1 / 8) (1 / 8)
    let x_phi2 : Fin 10 → ℝ := fin10Vec 1 (1 / 2) (1 / 4) (1 / 2) (1 / 4) 1 (1 / 2) (1 / 4) (1 / 2) (5 / 4)
    P_fwd 2 2 *ᵥ x_phi2 = Y_phi2 ∧
    W_inv 2 2 *ᵥ Y_phi2 = x_phi2 ∧
    (∑ μ : Fin 10, Y_phi2 μ = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · funext r
    fin_cases r <;>
      (simp only [Matrix.mulVec, dotProduct, sum_fin10]
       simp [P_fwd, pfwdRowMult, R_true]
       norm_num)
  · funext r
    fin_cases r <;>
      (simp only [Matrix.mulVec, dotProduct, sum_fin10]
       simp [W_inv]
       norm_num)
  · rw [sum_fin10]
    simp
    norm_num

end WeingartenAndAppendixA

/-! ## Section 4: Machine-Checked Confirmed Erratum `e001` (`c005`, `c010`) -/

section ErratumE001

/-- Printed class cardinalities `k₀..k₉` from Sec. III.A p. 3 (note `k₁` duplicates `k₃` and
`k₂` swaps `dA - 2` for `dB - 2`). -/
def printedClassCard (dA dB : ℕ) : Fin 10 → ℕ
  | ⟨0, _⟩ => dA * (dA - 1) * (dA - 2) * dB * (dB - 1) * (dB - 2)
  | ⟨1, _⟩ => 3 * dA * (dA - 1) * dB * (dB - 1) * (dB - 2)
  | ⟨2, _⟩ => dA * (dA - 1) * (dB - 2) * dB
  | ⟨3, _⟩ => 3 * dA * (dA - 1) * dB * (dB - 1) * (dB - 2)
  | ⟨4, _⟩ => 3 * dA * (dA - 1) * dB * (dB - 1)
  | ⟨5, _⟩ => 6 * dA * (dA - 1) * dB * (dB - 1)
  | ⟨6, _⟩ => 3 * dA * (dA - 1) * dB
  | ⟨7, _⟩ => dA * dB * (dB - 1) * (dB - 2)
  | ⟨8, _⟩ => 3 * dA * dB * (dB - 1)
  | ⟨9, _⟩ => dA * dB

/-- Printed Appendix A Eq. (A9) matrix `R_appA(dA, dB)` (with doubled column 9 and swapped
rows 4–5 on columns 4–5). -/
def R_appA (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of <| fin10Vec
    (fin10Vec ((dA^2-2)*(dB^2-2)) (3*dB*(2-dA^2)) (4*dA^2-8) (3*dA*(2-dB^2))
        (6*dA*dB) (3*dA*dB) (-12*dA) (4*dB^2-8) (-12*dB) 16)
    (fin10Vec ((dA^2-2)*(dB+1)) ((dA^2-2)*(dB-1)) (4-2*dA^2) (-3*dA*(dB+1))
        (2*dA*(1-dB)) (dA*(1-dB)) (6*dA) (4*dB+4) (4*dB-4) (-8))
    (fin10Vec (dA^2-2) (3*dA^2-6) (2*dA^2-4) (-3*dA)
        (-6*dA) (-3*dA) (-6*dA) 4 12 8)
    (fin10Vec ((dA+1)*(dB^2-2)) (-3*dB*(dA+1)) (4*dA+4) ((dA-1)*(dB^2-2))
        (2*dB*(1-dA)) (dB*(1-dA)) (4*dA-4) (4-2*dB^2) (6*dB) (-8))
    (fin10Vec (dA*dB+dA+dB+1) (dA*dB-dA+dB-1) (-2*dA-2) (dA*dB+dA-dB-1)
        (dA*dB+2) (-dA-dB-1) (2-2*dA) (-2*dB-2) (2-2*dB) 4)
    (fin10Vec (dA*dB+dA+dB+1) (dA*dB-dA+dB-1) (-2*dA-2) (dA*dB+dA-dB-1)
        (-2*dA-2*dB-2) (dA*dB+dA+dB+3) (2-2*dA) (-2*dB-2) (2-2*dB) 4)
    (fin10Vec (dA+1) (3*dA+3) (2*dA+2) (dA-1)
        (2*dA-2) (dA-1) (2*dA-2) (-2) (-6) (-4))
    (fin10Vec (dB^2-2) (-3*dB) 4 (3*dB^2-6)
        (-6*dB) (-3*dB) 12 (2*dB^2-4) (-6*dB) 8)
    (fin10Vec (dB+1) (dB-1) (-2) (3*dB+3)
        (2*dB-2) (dB-1) (-6) (2*dB+2) (2*dB-2) (-4))
    (fin10Vec 1 3 2 3 6 3 6 2 6 4)

/-- Printed Appendix A Eq. (A6) matrix `M_appA(dA, dB) = ω_A ω_B D R_appA`. -/
def M_appA (dA dB : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  let wA := (dA * (dA ^ 2 - 1) * (dA ^ 2 - 4))⁻¹
  let wB := (dB * (dB ^ 2 - 1) * (dB ^ 2 - 4))⁻¹
  Matrix.of fun r c => wA * wB * D_diag dA dB r * R_appA dA dB r c

/-- **Confirmed Erratum `e001` (Part 1 — Sec. III.A p. 3 class cardinalities `k₀..k₉`)**:
At `(dA, dB) = (3, 4)`, the printed cardinalities sum to `1968 ≠ 1728 = (3 · 4)³` (whereas the
repaired `trueClassCard 3 4` sums exactly to `1728`). -/
theorem erratum_e001_class_cardinalities_sum_refutation :
    (∑ μ : Fin 10, printedClassCard 3 4 μ) = 1968 ∧
    (3 * 4) ^ 3 = 1728 ∧
    (∑ μ : Fin 10, printedClassCard 3 4 μ) ≠ (3 * 4) ^ 3 := by
  decide

/-- **Confirmed Erratum `e001` (Part 2 — App. A Eq. (A5)–(A9) Weingarten matrix `R_appA`)**:
On the qutrit maximally entangled state `|Φ₃⟩` (`dA = dB = 3`), whose exact invariant vector is
`x_true = (1, 1/3, 1/9, 1/3, 1/9, 1, 1/3, 1/9, 1/3, 10/9)`:
1. The true Weingarten forward map `M_true 3 3` yields class probabilities summing to `1`;
2. The printed Appendix A forward map `M_appA 3 3` yields `∑ k_μ y_printed = 7/6 ≠ 1`;
3. The unique vector `x_rec` satisfying `M_appA 3 3 *ᵥ x_rec = M_true 3 3 *ᵥ x_true` has
   `x_rec 0 = 7/6 ≠ 1`, negative purity `x_rec 5 = -1/6 ≠ 1`, `x_rec 9 = 13/18 ≠ 10/9`,
   and corrupted `(3, 3)` witness entry `x_rec 8 - x_rec 9 / 2 = -1/12 ≠ -2/9`. -/
theorem erratum_e001_appA_R_matrix_refutation :
    let x_true : Fin 10 → ℝ :=
      fin10Vec 1 (1 / 3) (1 / 9) (1 / 3) (1 / 9) 1 (1 / 3) (1 / 9) (1 / 3) (10 / 9)
    let x_rec : Fin 10 → ℝ :=
      fin10Vec (7 / 6) (7 / 18) (-(1 / 18)) (7 / 18) (13 / 18) (-(1 / 6)) (5 / 18) (-(1 / 18))
        (5 / 18) (13 / 18)
    (∑ r : Fin 10, (trueClassCard 3 3 r : ℝ) * (M_true 3 3 *ᵥ x_true) r) = 1 ∧
    (∑ r : Fin 10, (trueClassCard 3 3 r : ℝ) * (M_appA 3 3 *ᵥ x_true) r) = 7 / 6 ∧
    M_appA 3 3 *ᵥ x_rec = M_true 3 3 *ᵥ x_true ∧
    x_rec 5 = -(1 / 6) ∧
    x_rec 8 - x_rec 9 / 2 = -(1 / 12) ∧
    x_true 8 - x_true 9 / 2 = -(2 / 9) := by
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, by simp; norm_num, by simp; norm_num⟩
  · rw [sum_fin10]
    simp only [Matrix.mulVec, dotProduct, sum_fin10]
    simp [trueClassCard, M_true, D_diag, R_true]
    norm_num
  · rw [sum_fin10]
    simp only [Matrix.mulVec, dotProduct, sum_fin10]
    simp [trueClassCard, M_appA, D_diag, R_appA]
    norm_num
  · funext r
    fin_cases r <;>
      (simp only [Matrix.mulVec, dotProduct, sum_fin10]
       simp [M_appA, M_true, D_diag, R_appA, R_true]
       norm_num)

end ErratumE001

end QatlibClassicalShadows.Papers.ThirdOrderEnt26.LocalWeingartenAndReconstruction
