/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ThirdOrderEnt26.BipartiteTrace
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Third-order moment matrices and the symmetrized entanglement witness

arXiv:2604.13165v2 projects the reduction criterion `R_A(ρ) = ρ_A ⊗ I_B − ρ` onto
the operator tuple `V = {I, ρ_A ⊗ I_B, I_A ⊗ ρ_B, ρ}` of Sec. II and studies the
matrix of third-order anticommutator moments
`M[i,j] = Tr[({V_i, V_j}/2) R]`, the objects behind Eqs. (2.1)-(2.2).

This module defines the generic moment matrix `momentMatrixGen` on that tuple,
its instances `momentMatrixA` (second factor `R = ρ`) and `momentMatrixB`
(second factor `R = ρ^{Γ_B}`, i.e. the partially transposed state), and their
Hermitian symmetrizations `symMomentMatrixA` / `symMomentMatrixB`.

The soundness half of Eq. (3.11) is formalized as
`separable_symMomentMatrixA_posSemidef` and `separable_symMomentMatrixB_posSemidef`:
for every separable input the symmetrized moment matrices are positive
semidefinite, so a negative eigenvalue certifies entanglement.

App. B, Eqs. (B.1)-(B.4) supply the benchmark: the maximally entangled state
`maxEntState d` of local dimension `d` has `(3, 3)` entry `−(d − 1)² / (2d²)`
in `symMomentMatrixA`, strictly negative for `d ≥ 2`
(`maxEnt_sym_entry_lt_zero`), hence `not_isSeparable_maxEntState`.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace Qatlib.Papers.ThirdOrderEnt26.MomentWitness

open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.ThirdOrderEnt26.BipartiteTrace

variable {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The anticommutator `{X, Y}/2` of the moment-matrix entries, Sec. II. -/
noncomputable def anticomm (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (X * Y + Y * X)

omit [DecidableEq ι] in
/-- The anticommutator is symmetric in its two arguments. -/
@[simp] theorem anticomm_comm (X Y : Matrix ι ι ℂ) : anticomm X Y = anticomm Y X := by
  simp only [anticomm, add_comm]

omit [DecidableEq ι] in
/-- The anticommutator of an operator with itself is its square. -/
theorem anticomm_self (X : Matrix ι ι ℂ) : anticomm X X = X * X := by
  ext i j
  simp only [anticomm, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply]
  ring

omit [DecidableEq ι] in
/-- Trace of an anticommutator product, split into the two orderings. -/
theorem trace_anticomm_mul (X Y R : Matrix ι ι ℂ) :
    (anticomm X Y * R).trace = (2 : ℂ)⁻¹ * ((X * Y * R).trace + (Y * X * R).trace) := by
  simp only [anticomm, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add,
    smul_eq_mul]

omit [DecidableEq ι] in
/-- The trace of `Mᴴ M` is the real sum of squared moduli. -/
theorem trace_conjTranspose_mul_self (X : Matrix ι ι ℂ) :
    (Xᴴ * X).trace = ((∑ i, ∑ j, Complex.normSq (X j i) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_mul_self, ← Complex.ofReal_sum]

/-- The real part of `Tr[Mᴴ M B]` is nonnegative whenever `B` is positive semidefinite. -/
theorem trace_re_nonneg_of_posSemidef {B : Matrix ι ι ℂ} (hB : B.PosSemidef)
    (M : Matrix ι ι ℂ) : 0 ≤ ((Mᴴ * M * B).trace).re := by
  obtain ⟨T, rfl⟩ : ∃ T : Matrix ι ι ℂ, B = Tᴴ * T :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h : (Mᴴ * M * (Tᴴ * T)).trace = ((M * Tᴴ)ᴴ * (M * Tᴴ)).trace := by
    rw [Matrix.trace_mul_cycle', Matrix.mul_assoc, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h, trace_conjTranspose_mul_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

omit [DecidableEq ι] in
/-- The trace of a doubly-scaled product of matrices. -/
theorem trace_smul_smul_mul (c d : ℂ) (X Y R : Matrix ι ι ℂ) :
    ((c • X) * (d • Y) * R).trace = (c * d) * (X * Y * R).trace := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Double sums over a finite index type commute with index swap. -/
theorem sumSwap {ι' : Type*} [Fintype ι'] (F : ι' → ι' → ℂ) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, F j i := by
  rw [Finset.sum_comm]

/-- The operator tuple `V = {I, ρ_A ⊗ I_B, I_A ⊗ ρ_B, ρ}` of Sec. II. -/
def opTuple (ρ : Matrix (κ × n) (κ × n) ℂ) : Fin 4 → Matrix (κ × n) (κ × n) ℂ := fun i =>
  if i = 0 then 1
  else if i = 1 then trB ρ ⊗ₖ (1 : Matrix n n ℂ)
  else if i = 2 then (1 : Matrix κ κ ℂ) ⊗ₖ trA ρ
  else ρ

/-- The fourth operator-tuple entry is `ρ` itself. -/
theorem opTuple_three (ρ : Matrix (κ × n) (κ × n) ℂ) : opTuple ρ 3 = ρ := by
  simp [opTuple]

/-- Each operator-tuple entry is self-adjoint for positive semidefinite `ρ`. -/
theorem opTuple_conjTranspose {ρ : Matrix (κ × n) (κ × n) ℂ} (hρ : ρ.PosSemidef) (i : Fin 4) :
    (opTuple ρ i)ᴴ = opTuple ρ i := by
  have hB : (trB ρ)ᴴ = trB ρ :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (trB_posSemidef hρ)).1
  have hA : (trA ρ)ᴴ = trA ρ :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (trA_posSemidef hρ)).1
  have hρ' : ρᴴ = ρ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).1
  fin_cases i <;> simp [opTuple, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB,
    hA, hρ']

/-- The real combination `∑_i a_i V_i` of the operator tuple. -/
def comboVec (ρ : Matrix (κ × n) (κ × n) ℂ) (a : Fin 4 → ℝ) : Matrix (κ × n) (κ × n) ℂ :=
  ∑ i, ((a i : ℝ) : ℂ) • opTuple ρ i

/-- The combination `∑_i a_i V_i` is self-adjoint for positive semidefinite `ρ`. -/
theorem comboVec_conjTranspose {ρ : Matrix (κ × n) (κ × n) ℂ} (hρ : ρ.PosSemidef)
    (a : Fin 4 → ℝ) : (comboVec ρ a)ᴴ = comboVec ρ a := by
  rw [comboVec, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, star_ofReal, opTuple_conjTranspose hρ i]

/-- The moment matrix of `ρ` against a fixed bipartite operator `R`, Eq. (2.2). -/
noncomputable def momentMatrixGen (ρ : Matrix (κ × n) (κ × n) ℂ) (R : Matrix (κ × n) (κ × n) ℂ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ((anticomm (opTuple ρ i) (opTuple ρ j) * R).trace).re

/-- Entry formula of the moment matrix. -/
theorem momentMatrixGen_apply (ρ R : Matrix (κ × n) (κ × n) ℂ) (i j : Fin 4) :
    momentMatrixGen ρ R i j = ((anticomm (opTuple ρ i) (opTuple ρ j) * R).trace).re :=
  rfl

/-- The moment matrix is symmetric, hence Hermitian over `ℝ`. -/
theorem momentMatrixGen_isHermitian (ρ R : Matrix (κ × n) (κ × n) ℂ) :
    (momentMatrixGen ρ R).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, momentMatrixGen_apply, anticomm_comm, star_trivial]

/-- The real quadratic form of the moment matrix equals the real part of the trace of the
squared real combination times `R`. -/
theorem quadraticForm_momentMatrixGen (a : Fin 4 → ℝ) (ρ R : Matrix (κ × n) (κ × n) ℂ) :
    a ⬝ᵥ (momentMatrixGen ρ R *ᵥ a) = (((comboVec ρ a * comboVec ρ a) * R).trace).re := by
  have hL : a ⬝ᵥ (momentMatrixGen ρ R *ᵥ a)
      = ∑ i, ∑ j, a i * a j * ((anticomm (opTuple ρ i) (opTuple ρ j) * R).trace).re := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [momentMatrixGen_apply]
      ring
  have hterm : ∀ i j : Fin 4,
      a i * a j * ((anticomm (opTuple ρ i) (opTuple ρ j) * R).trace).re
        = Complex.re (((a i * a j : ℝ) : ℂ) * (anticomm (opTuple ρ i) (opTuple ρ j) * R).trace) := by
    intro i j
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre : ∑ i, ∑ j, a i * a j * ((anticomm (opTuple ρ i) (opTuple ρ j) * R).trace).re
      = Complex.re (∑ i, ∑ j,
          ((a i * a j : ℝ) : ℂ) * (anticomm (opTuple ρ i) (opTuple ρ j) * R).trace) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => hterm i j
  have hC : ∑ i, ∑ j,
      ((a i * a j : ℝ) : ℂ) * (anticomm (opTuple ρ i) (opTuple ρ j) * R).trace
      = ((comboVec ρ a * comboVec ρ a) * R).trace := by
    have hR : ((comboVec ρ a * comboVec ρ a) * R).trace
        = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace := by
      simp only [comboVec, Finset.sum_mul_sum]
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_smul_smul_mul, ← Complex.ofReal_mul]
    have hswap : ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace
        = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace := by
      rw [sumSwap (fun i j =>
        ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (a j) (a i)]
    rw [hR]
    have h1 : ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (anticomm (opTuple ρ i) (opTuple ρ j) * R).trace
        = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ)
            * ((2 : ℂ)⁻¹ * ((opTuple ρ i * opTuple ρ j * R).trace
                + (opTuple ρ j * opTuple ρ i * R).trace)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [trace_anticomm_mul]
    rw [h1]
    have h2 : ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ)
        * ((2 : ℂ)⁻¹ * ((opTuple ρ i * opTuple ρ j * R).trace
            + (opTuple ρ j * opTuple ρ i * R).trace))
        = (2 : ℂ)⁻¹ * (∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace
            + ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace) := by
      have hpull : ∀ (c : ℂ) (g : Fin 4 → Fin 4 → ℂ),
          ∑ i, ∑ j, c * g i j = c * (∑ i, ∑ j, g i j) := by
        intro c g
        calc ∑ i, ∑ j, c * g i j = ∑ i, c * ∑ j, g i j :=
              Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
          _ = c * (∑ i, ∑ j, g i j) := by rw [← Finset.mul_sum]
      have hsplit : ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ)
          * ((opTuple ρ i * opTuple ρ j * R).trace
              + (opTuple ρ j * opTuple ρ i * R).trace)
          = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace
            + ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace := by
        have hstep1 : ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ)
            * ((opTuple ρ i * opTuple ρ j * R).trace
                + (opTuple ρ j * opTuple ρ i * R).trace)
            = ∑ i, ∑ j, (((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace
                + ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_add]
        rw [hstep1]
        calc ∑ i, ∑ j, (((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace
                + ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace)
            = ∑ i, (∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace
                + ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
          _ = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ i * opTuple ρ j * R).trace
              + ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (opTuple ρ j * opTuple ρ i * R).trace :=
              Finset.sum_add_distrib
      have hhead1 : ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ)
          * ((2 : ℂ)⁻¹ * ((opTuple ρ i * opTuple ρ j * R).trace
              + (opTuple ρ j * opTuple ρ i * R).trace))
          = ∑ i, ∑ j, (2 : ℂ)⁻¹ * (((a i * a j : ℝ) : ℂ)
              * ((opTuple ρ i * opTuple ρ j * R).trace
                  + (opTuple ρ j * opTuple ρ i * R).trace)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hhead : ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ)
          * ((2 : ℂ)⁻¹ * ((opTuple ρ i * opTuple ρ j * R).trace
              + (opTuple ρ j * opTuple ρ i * R).trace))
          = (2 : ℂ)⁻¹ * ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ)
              * ((opTuple ρ i * opTuple ρ j * R).trace
                  + (opTuple ρ j * opTuple ρ i * R).trace) := by
        rw [hhead1,
          hpull (2 : ℂ)⁻¹ (fun i j => ((a i * a j : ℝ) : ℂ)
            * ((opTuple ρ i * opTuple ρ j * R).trace
                + (opTuple ρ j * opTuple ρ i * R).trace))]
      rw [hhead, hsplit]
    rw [h2, hswap]
    ring
  rw [hL, hre, hC]

/-- **Soundness of the moment-matrix criterion, Eq. (2.2)**: for separable `ρ` and positive
semidefinite `R`, the moment matrix `M(ρ, R)` is positive semidefinite. -/
theorem momentMatrixGen_posSemidef {ρ R : Matrix (κ × n) (κ × n) ℂ} (hρ : IsSeparable ρ)
    (hR : R.PosSemidef) : (momentMatrixGen ρ R).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (momentMatrixGen_isHermitian ρ R) ?_
  intro a
  have hpsd : ρ.PosSemidef := hρ.posSemidef
  have hH : (comboVec ρ a)ᴴ = comboVec ρ a := comboVec_conjTranspose hpsd a
  show 0 ≤ a ⬝ᵥ (momentMatrixGen ρ R *ᵥ a)
  rw [quadraticForm_momentMatrixGen]
  have hEq : comboVec ρ a * comboVec ρ a * R = (comboVec ρ a)ᴴ * comboVec ρ a * R := by rw [hH]
  rw [hEq]
  exact trace_re_nonneg_of_posSemidef hR (comboVec ρ a)

/-- The `A`-oriented moment matrix `M_A(ρ)`, Eq. (2.2). -/
noncomputable def momentMatrixA (ρ : Matrix (κ × n) (κ × n) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  momentMatrixGen ρ (reductionA ρ)

/-- The `B`-oriented moment matrix `M_B(ρ)`, Eq. (2.2). -/
noncomputable def momentMatrixB (ρ : Matrix (κ × n) (κ × n) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  momentMatrixGen ρ (reductionB ρ)

/-- The partially-transpose-symmetrized `A`-moment matrix `M̄_A(ρ)`, Eq. (3.11). -/
noncomputable def symMomentMatrixA (ρ : Matrix (κ × n) (κ × n) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ)⁻¹ • (momentMatrixA ρ + momentMatrixA (partialTransposeRef ρ))

/-- The partially-transpose-symmetrized `B`-moment matrix `M̄_B(ρ)`, Eq. (3.11). -/
noncomputable def symMomentMatrixB (ρ : Matrix (κ × n) (κ × n) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ)⁻¹ • (momentMatrixB ρ + momentMatrixB (partialTransposeRef ρ))

omit [Fintype ι] [DecidableEq ι] in
/-- Half the sum of two self-adjoint real matrices is self-adjoint. -/
theorem isHermitian_half_add {M N : Matrix ι ι ℝ} (hM : Mᴴ = M) (hN : Nᴴ = N) :
    ((2 : ℝ)⁻¹ • (M + N)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    hM, hN]

omit [DecidableEq ι] in
/-- Extract the conjTranspose equation from real positive semidefiniteness. -/
theorem posSemidef_conjTranspose {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : Mᴴ = M :=
  (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).1

/-- **Soundness of the third-order moment witness, `A` orientation, Eq. (3.11)**: for
separable `ρ` the symmetrized `A`-moment matrix is positive semidefinite. -/
theorem separable_symMomentMatrixA_posSemidef {ρ : Matrix (κ × n) (κ × n) ℂ}
    (hρ : IsSeparable ρ) : (symMomentMatrixA ρ).PosSemidef := by
  have hΓ : IsSeparable (partialTransposeRef ρ) := isSeparable_partialTransposeRef hρ
  have hM₁ : (momentMatrixA ρ).PosSemidef := momentMatrixGen_posSemidef hρ (reductionA_posSemidef hρ)
  have hM₂ : (momentMatrixA (partialTransposeRef ρ)).PosSemidef :=
    momentMatrixGen_posSemidef hΓ (reductionA_posSemidef hΓ)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact isHermitian_half_add (posSemidef_conjTranspose hM₁) (posSemidef_conjTranspose hM₂)
  · intro a
    show 0 ≤ a ⬝ᵥ (symMomentMatrixA ρ *ᵥ a)
    have q₁ : 0 ≤ a ⬝ᵥ (momentMatrixA ρ *ᵥ a) := hM₁.dotProduct_mulVec_nonneg a
    have q₂ : 0 ≤ a ⬝ᵥ (momentMatrixA (partialTransposeRef ρ) *ᵥ a) :=
      hM₂.dotProduct_mulVec_nonneg a
    have hq : a ⬝ᵥ (symMomentMatrixA ρ *ᵥ a)
        = (2 : ℝ)⁻¹ * (a ⬝ᵥ (momentMatrixA ρ *ᵥ a)
            + a ⬝ᵥ (momentMatrixA (partialTransposeRef ρ) *ᵥ a)) := by
      simp only [symMomentMatrixA, momentMatrixA, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [hq]
    exact mul_nonneg (by positivity) (add_nonneg q₁ q₂)

/-- **Soundness of the third-order moment witness, `B` orientation, Eq. (3.11)**: for
separable `ρ` the symmetrized `B`-moment matrix is positive semidefinite. -/
theorem separable_symMomentMatrixB_posSemidef {ρ : Matrix (κ × n) (κ × n) ℂ}
    (hρ : IsSeparable ρ) : (symMomentMatrixB ρ).PosSemidef := by
  have hΓ : IsSeparable (partialTransposeRef ρ) := isSeparable_partialTransposeRef hρ
  have hM₁ : (momentMatrixB ρ).PosSemidef := momentMatrixGen_posSemidef hρ (reductionB_posSemidef hρ)
  have hM₂ : (momentMatrixB (partialTransposeRef ρ)).PosSemidef :=
    momentMatrixGen_posSemidef hΓ (reductionB_posSemidef hΓ)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact isHermitian_half_add (posSemidef_conjTranspose hM₁) (posSemidef_conjTranspose hM₂)
  · intro a
    show 0 ≤ a ⬝ᵥ (symMomentMatrixB ρ *ᵥ a)
    have q₁ : 0 ≤ a ⬝ᵥ (momentMatrixB ρ *ᵥ a) := hM₁.dotProduct_mulVec_nonneg a
    have q₂ : 0 ≤ a ⬝ᵥ (momentMatrixB (partialTransposeRef ρ) *ᵥ a) :=
      hM₂.dotProduct_mulVec_nonneg a
    have hq : a ⬝ᵥ (symMomentMatrixB ρ *ᵥ a)
        = (2 : ℝ)⁻¹ * (a ⬝ᵥ (momentMatrixB ρ *ᵥ a)
            + a ⬝ᵥ (momentMatrixB (partialTransposeRef ρ) *ᵥ a)) := by
      simp only [symMomentMatrixB, momentMatrixB, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [hq]
    exact mul_nonneg (by positivity) (add_nonneg q₁ q₂)


/-! ### The maximally entangled benchmark, App. B -/

/-- The amplitude vector of the maximally entangled state `|Φ_d⟩ = d^{-1/2} ∑_i |ii⟩`. -/
noncomputable def maxEntVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun x => if x.1 = x.2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0

/-- The maximally entangled state `|Φ_d⟩⟨Φ_d|` on `Fin d × Fin d`. -/
noncomputable def maxEntState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  pureState (maxEntVec d)

omit [DecidableEq ι] in
/-- The trace of a pure state is the squared norm of its vector. -/
theorem trace_pureState (v : ι → ℂ) : (pureState v).trace = star v ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (star (v i))

/-- A constant sum over `Fin d`, as a cast product. -/
theorem sum_const_card (d : ℕ) (z : ℂ) : ∑ _ : Fin d, z = ((d : ℝ) : ℂ) * z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, ih]
    simp
    ring

/-- The maximally entangled amplitude vector has unit norm. -/
theorem maxEntVec_norm (d : ℕ) (hd : 0 < d) : star (maxEntVec d) ⬝ᵥ (maxEntVec d) = 1 := by
  have hc : ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hterm : ∀ x : Fin d × Fin d, star (maxEntVec d x) * maxEntVec d x
      = if x.1 = x.2 then (((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
    intro x
    by_cases hx : x.1 = x.2
    · simp only [maxEntVec, ite_eq_left hx]
      rw [← Complex.ofReal_inv, star_ofReal, ← Complex.ofReal_mul]
    · simp only [maxEntVec, ite_eq_right hx, star_zero, zero_mul]
  show ∑ x : Fin d × Fin d, star (maxEntVec d x) * maxEntVec d x = 1
  simp only [hterm, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_const_card, hc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt (Nat.cast_pos.mpr hd)), Complex.ofReal_one]

/-- The partial trace of the maximally entangled state is the maximally mixed state. -/
theorem trB_maxEntState (d : ℕ) :
    trB (maxEntState d) = ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hc : ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [trB_apply]
    have hterm : ∀ a : Fin d, maxEntState d (i, a) (i, a)
        = if i = a then (((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
      intro a
      by_cases hia : i = a
      · simp only [maxEntState, pureState, Matrix.vecMulVec_apply, Pi.star_apply, maxEntVec,
          ite_eq_left hia]
        rw [← Complex.ofReal_inv, star_ofReal, ← Complex.ofReal_mul]
      · simp only [maxEntState, pureState, Matrix.vecMulVec_apply, Pi.star_apply, maxEntVec,
          ite_eq_right hia, star_zero, zero_mul]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
    simp
  · rw [trB_apply]
    have hterm : ∀ a : Fin d, maxEntState d (i, a) (j, a) = 0 := by
      intro a
      by_cases hia : i = a
      · have hja : ¬ j = a := fun h => hij (hia.trans h.symm)
        simp only [maxEntState, pureState, Matrix.vecMulVec_apply, Pi.star_apply, maxEntVec,
          ite_eq_left hia, ite_eq_right hja, star_zero, mul_zero]
      · simp only [maxEntState, pureState, Matrix.vecMulVec_apply, Pi.star_apply, maxEntVec,
          ite_eq_right hia, zero_mul]
    simp only [hterm, Finset.sum_const_zero]
    simp [hij]

/-- The partial transpose of the maximally entangled state is the normalized swap. -/
theorem partialTransposeRef_maxEntState (d : ℕ) :
    partialTransposeRef (maxEntState d) = ((d : ℝ)⁻¹ : ℂ) • swapMat (Fin d) := by
  have hc : ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  ext x y
  by_cases hxy : y.1 = x.2 ∧ x.1 = y.2
  · have hE1 : maxEntVec d (y.1, x.2) = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) := by
      simp only [maxEntVec, ite_eq_left hxy.1]
    have hE2 : maxEntVec d (x.1, y.2) = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) := by
      simp only [maxEntVec, ite_eq_left hxy.2]
    have hyx : x.1 = y.2 ∧ x.2 = y.1 := ⟨hxy.2, hxy.1.symm⟩
    simp only [partialTransposeRef_apply, maxEntState, pureState, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.smul_apply, swapMat_apply]
    rw [hE1, hE2, ← Complex.ofReal_inv, star_ofReal, ← Complex.ofReal_mul, hc,
      Complex.ofReal_inv, ite_eq_left hyx, smul_eq_mul, mul_one]
  · have hxy' : ¬ (x.1 = y.2 ∧ x.2 = y.1) := by
      rintro ⟨h1, h2⟩
      exact hxy ⟨h2.symm, h1⟩
    by_cases h1 : y.1 = x.2
    · have h2 : ¬ x.1 = y.2 := fun h => hxy ⟨h1, h⟩
      simp [maxEntState, maxEntVec, pureState, Matrix.vecMulVec_apply, h1, h2]
    · simp [maxEntState, maxEntVec, pureState, Matrix.vecMulVec_apply, h1, hxy']

/-- Entry `(3, 3)` of `M_A(ρ)` for the maximally entangled state, App. B. -/
theorem momentMatrixA_maxEnt_apply33 (d : ℕ) (hd : 0 < d) :
    momentMatrixA (maxEntState d) 3 3 = (d : ℝ)⁻¹ - 1 := by
  have hρρ : maxEntState d * maxEntState d = maxEntState d :=
    pureState_mul_self (maxEntVec_norm d hd)
  have hT : (maxEntState d).trace = 1 := by
    simp only [maxEntState, trace_pureState, maxEntVec_norm d hd]
  have hR₁ : reductionA (maxEntState d) = ((d : ℝ)⁻¹ : ℂ) • 1 - maxEntState d := by
    unfold reductionA
    rw [trB_maxEntState, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hTr₁ : (maxEntState d * reductionA (maxEntState d)).trace
      = (((d : ℝ)⁻¹ - 1 : ℝ) : ℂ) := by
    rw [hR₁, mul_sub, Matrix.trace_sub, Matrix.mul_smul, mul_one, Matrix.trace_smul,
      hT, hρρ, hT, smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_one]
  simp only [momentMatrixA, momentMatrixGen_apply, opTuple_three, anticomm_self, hρρ, hTr₁,
    Complex.ofReal_re]

/-- Entry `(3, 3)` of `M_A(ρ^Γ)` for the maximally entangled state, App. B. -/
theorem momentMatrixA_maxEntPartial_apply33 (d : ℕ) (hd : 0 < d) :
    momentMatrixA (partialTransposeRef (maxEntState d)) 3 3
      = (d : ℝ)⁻¹ - (d : ℝ)⁻¹ * (d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hΓ : partialTransposeRef (maxEntState d) = ((d : ℝ)⁻¹ : ℂ) • swapMat (Fin d) :=
    partialTransposeRef_maxEntState d
  have hσσ : partialTransposeRef (maxEntState d) * partialTransposeRef (maxEntState d)
      = ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ : ℂ)
        • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
    rw [hΓ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, swapMat_mul_swapMat,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have hR₂ : reductionA (partialTransposeRef (maxEntState d))
      = ((d : ℝ)⁻¹ : ℂ) • (1 - swapMat (Fin d)) := by
    unfold reductionA
    rw [hΓ, trB_smul, trB_swapMat, Matrix.smul_kronecker, Matrix.one_kronecker_one, ← smul_sub]
  have hcard : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace
      = ((d : ℝ) * (d : ℝ) : ℂ) := by
    rw [Matrix.trace_one]
    simp [Fintype.card_prod, Fintype.card_fin]
  have hS : (swapMat (Fin d)).trace = ((d : ℝ) : ℂ) := by
    rw [swapMat_trace]
    simp [Fintype.card_fin]
  have hTr₂ : (partialTransposeRef (maxEntState d) * partialTransposeRef (maxEntState d)
      * reductionA (partialTransposeRef (maxEntState d))).trace
      = Complex.ofReal ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ * (d : ℝ)⁻¹
          * ((d : ℝ) * (d : ℝ) - (d : ℝ))) := by
    rw [hR₂, hσσ, Matrix.mul_smul, Matrix.smul_mul, one_mul, smul_smul, Matrix.trace_smul,
      Matrix.trace_sub, hcard, hS]
    push_cast
    ring
  simp only [momentMatrixA, momentMatrixGen_apply, opTuple_three, anticomm_self, hTr₂,
    Complex.ofReal_re]
  field_simp

/-- **The App. B benchmark, Eq. (B.4)**: entry `(3, 3)` of the symmetrized `A`-moment matrix
of the maximally entangled state equals `−(d − 1)² / (2d²)`. -/
theorem symMomentMatrixA_maxEnt_apply33 (d : ℕ) (hd : 0 < d) :
    symMomentMatrixA (maxEntState d) 3 3
      = -(((d : ℝ) - 1) ^ 2 / (2 * (d : ℝ) ^ 2)) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd20 : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  simp only [symMomentMatrixA, Matrix.smul_apply, Matrix.add_apply]
  rw [momentMatrixA_maxEnt_apply33 d hd, momentMatrixA_maxEntPartial_apply33 d hd,
    div_eq_mul_inv, mul_inv, mul_left_comm, ← mul_neg]
  congr 1
  field_simp
  ring

/-- The `(3, 3)` entry of the symmetrized witness is strictly negative for `d ≥ 2`. -/
theorem maxEnt_sym_entry_lt_zero (d : ℕ) (hd : 2 ≤ d) :
    symMomentMatrixA (maxEntState d) 3 3 < 0 := by
  rw [symMomentMatrixA_maxEnt_apply33 d (by omega)]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) < d)
  have hne : (d : ℝ) - 1 ≠ 0 := by
    intro h
    linarith
  rw [neg_lt_zero]
  exact div_pos (sq_pos_iff.mpr hne) (mul_pos two_pos (sq_pos_iff.mpr hd0))

/-- **App. B conclusion**: the maximally entangled state is not separable, witnessed by the
third-order moment matrix having a negative diagonal entry. -/
theorem not_isSeparable_maxEntState (d : ℕ) (hd : 2 ≤ d) : ¬ IsSeparable (maxEntState d) := by
  intro hsep
  have hpsd : (symMomentMatrixA (maxEntState d)).PosSemidef :=
    separable_symMomentMatrixA_posSemidef hsep
  have hq : 0 ≤ (fun i : Fin 4 => if i = 3 then (1 : ℝ) else 0) ⬝ᵥ
      (symMomentMatrixA (maxEntState d) *ᵥ (fun i : Fin 4 => if i = 3 then (1 : ℝ) else 0)) :=
    hpsd.dotProduct_mulVec_nonneg _
  have hval : (fun i : Fin 4 => if i = 3 then (1 : ℝ) else 0) ⬝ᵥ
      (symMomentMatrixA (maxEntState d) *ᵥ (fun i : Fin 4 => if i = 3 then (1 : ℝ) else 0))
      = symMomentMatrixA (maxEntState d) 3 3 := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, ite_mul, mul_ite, one_mul, zero_mul,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hval] at hq
  linarith [maxEnt_sym_entry_lt_zero d hd, hq]

end Qatlib.Papers.ThirdOrderEnt26.MomentWitness
