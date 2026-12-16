/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HuHamShad21.SourceStatements
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hamiltonian-Driven Shadow Channel, Exact S₄ Weingarten Derivation, and Reconstruction

Formalizes [HuHamShad21] (`2102.10132v2`, Hong-Ye Hu & Yi-Zhuang You,
*Hamiltonian-Driven Shadow Tomography of Quantum States*), Sections "Brief Review of Shadow
Tomography" & "Hamiltonian-Driven Shadow Tomography" (Eqs. (1)–(11)) and Appendix A
(Eqs. (A1)–(A6)):

1. **Orthogonal operator decomposition (`ρ = (Tr ρ / D) I + ρ_o + ρ_d`)**:
   Full diagonal projection `diagPart`, off-diagonal projection `offDiagPart` (`P_o`), scalar
   identity projection `scalarPart`, and traceless diagonal projection `tracelessDiagPart` (`P_d`),
   together with idempotency, Hermitian preservation, and Hilbert–Schmidt orthogonality.
2. **Finite-ensemble shadow channel and unbiased linear/nonlinear estimation (Eqs. (1)–(4))**:
   Born snapshot distribution, trace preservation, unitality, trace self-adjointness
   `Tr(A M(B)) = Tr(M(A) B)`, bridge to upstream `ZeroTimeReadout.record`, unbiased linear
   observable expectation (Eq. (3)), and unbiased two-copy U-statistic expectation (Eq. (4)).
3. **Phase-and-permutation symmetry ⇒ exact two-rate diagonalization**:
   Any finite unitary ensemble whose shadow channel commutes with quarter-turn diagonal phase
   gates and coordinate permutations automatically satisfies `M(ρ) = (Tr ρ / D) I + c_o ρ_o + c_d ρ_d`
   with `c_d + D c_o = 1`, `c_o ≥ 0`, `c_d ≥ 0`, and `M(|0⟩⟨0|)_{00} = 1/D + ((D-1)/D) c_d`.
4. **Appendix A exact finite-`D` `S₄` Weingarten derivation (Eqs. (5)–(8), (A1)–(A6))**:
   Explicit five-class `S₄` Weingarten function `wg4`, symbolic proof of the exact 24×24 inverse
   identity `G · Wg = I` for all `D ≠ 0, ±1, ±2, ±3`, exact evaluation of the Eq. (A2) 4-fold
   Haar contraction for any unitary diagonal spectrum `Λ = diag(z_1, …, z_D)`, and exact reduction
   under the leading-`D` GUE spectral form factor (`Tr Λ(t) = D r(t)`, `Tr Λ(2t) = D r(2t)`) to
   Eq. (8)'s `λ_D(t) = ((D r(t)² + r(2t))² - 4 r(t)²) / ((D + 3)(D² - 1))`.
5. **Two-rate inverse reconstruction, arbitrary-`D` zero-time obstruction, and long-time limit
   (Eqs. (7)–(11))**:
   Strict positivity and exact two-sided invertibility `M⁻¹ ∘ M = Id` (Eq. (11)) for all nonzero
   scrambling times (`3 ≤ D` with `|r(t)| < 1`, or `2 ≤ D` under the real-spectrum Jensen bound
   `r(2t) ≥ 2 r(t)² - 1`); exact zero-time reduction `M(ρ) = I/D + ρ_d` (Eq. (9)) with
   non-invertibility in every dimension `2 ≤ D` (bridging upstream `zero_time_no_inverse_exact`);
   and rigorous `Filter.Tendsto` long-time convergence to the unitary 2-design shadow channel
   `I/D + (ρ_o + ρ_d)/(D + 1)` (Eq. (10)).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.HuHamShad21.ZeroTimeReadout
open Qatlib.Papers.HuHamShad21.SourceStatements

namespace QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction

/-! ## Section 1: Orthogonal Operator Decomposition (I/D, Off-Diagonal P_o, Traceless Diagonal P_d) -/

/-- Full computational-basis diagonal part `diag(A)` of a `D × D` operator. -/
def diagPart {D : ℕ} (A : Operator D) : Operator D :=
  Matrix.diagonal (Matrix.diag A)

/-- Off-diagonal projection `P_o(A) = A - diag(A)`. -/
def offDiagPart {D : ℕ} (A : Operator D) : Operator D :=
  A - diagPart A

/-- Scalar identity projection `(Tr(A) / D) • I`. -/
def scalarPart {D : ℕ} (A : Operator D) : Operator D :=
  (A.trace / (D : ℂ)) • (1 : Operator D)

/-- Traceless diagonal projection `P_d(A) = diag(A) - (Tr(A) / D) • I`. -/
def tracelessDiagPart {D : ℕ} (A : Operator D) : Operator D :=
  diagPart A - scalarPart A

/-- Computational-basis rank-1 projector `|b⟩⟨b|`. -/
def basisProj {D : ℕ} (b : Fin D) : Operator D :=
  Matrix.of fun r c => if r = b ∧ c = b then (1 : ℂ) else 0

@[simp] theorem diagPart_apply {D : ℕ} (A : Operator D) (i j : Fin D) :
    diagPart A i j = if i = j then A i i else 0 := by
  simp [diagPart, Matrix.diagonal_apply, Matrix.diag_apply]

@[simp] theorem offDiagPart_apply {D : ℕ} (A : Operator D) (i j : Fin D) :
    offDiagPart A i j = if i = j then 0 else A i j := by
  by_cases h : i = j
  · subst h; simp [offDiagPart, diagPart_apply]
  · simp [offDiagPart, diagPart_apply, h]

theorem diagPart_add_offDiagPart {D : ℕ} (A : Operator D) :
    diagPart A + offDiagPart A = A := by
  simp [offDiagPart]

/-- Orthogonal three-sector decomposition `A = (Tr(A)/D) I + A_o + A_d` (Eqs. (7), (A5)). -/
theorem operator_three_sector_decomp {D : ℕ} (A : Operator D) :
    scalarPart A + offDiagPart A + tracelessDiagPart A = A := by
  unfold offDiagPart tracelessDiagPart
  abel

/-- Unit-trace specialization `ρ = (1/D) I + ρ_o + ρ_d` (Eq. (7)). -/
theorem unit_trace_three_sector_decomp {D : ℕ} {ρ : Operator D} (hTr : ρ.trace = 1) :
    ((1 : ℂ) / (D : ℂ)) • (1 : Operator D) + offDiagPart ρ + tracelessDiagPart ρ = ρ := by
  have h := operator_three_sector_decomp ρ
  simpa [scalarPart, hTr] using h

@[simp] theorem trace_diagPart {D : ℕ} (A : Operator D) :
    (diagPart A).trace = A.trace := by
  simp [Matrix.trace, Matrix.diag, diagPart]

@[simp] theorem trace_offDiagPart {D : ℕ} (A : Operator D) :
    (offDiagPart A).trace = 0 := by
  simp [offDiagPart]

theorem trace_scalarPart {D : ℕ} (hD : 0 < D) (A : Operator D) :
    (scalarPart A).trace = A.trace := by
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp [scalarPart, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp [hD0]

theorem trace_tracelessDiagPart {D : ℕ} (hD : 0 < D) (A : Operator D) :
    (tracelessDiagPart A).trace = 0 := by
  simp [tracelessDiagPart, trace_diagPart, trace_scalarPart hD]

@[simp] theorem diagPart_add {D : ℕ} (A B : Operator D) :
    diagPart (A + B) = diagPart A + diagPart B := by
  ext i j; by_cases h : i = j <;> simp [diagPart_apply, h]

@[simp] theorem diagPart_smul {D : ℕ} (c : ℂ) (A : Operator D) :
    diagPart (c • A) = c • diagPart A := by
  ext i j; by_cases h : i = j <;> simp [diagPart_apply, h]

@[simp] theorem offDiagPart_add {D : ℕ} (A B : Operator D) :
    offDiagPart (A + B) = offDiagPart A + offDiagPart B := by
  ext i j; by_cases h : i = j <;> simp [offDiagPart_apply, h]

@[simp] theorem offDiagPart_smul {D : ℕ} (c : ℂ) (A : Operator D) :
    offDiagPart (c • A) = c • offDiagPart A := by
  ext i j; by_cases h : i = j <;> simp [offDiagPart_apply, h]

@[simp] theorem scalarPart_add {D : ℕ} (A B : Operator D) :
    scalarPart (A + B) = scalarPart A + scalarPart B := by
  simp [scalarPart, add_div, add_smul]

@[simp] theorem scalarPart_smul {D : ℕ} (c : ℂ) (A : Operator D) :
    scalarPart (c • A) = c • scalarPart A := by
  simp [scalarPart, mul_div_assoc, smul_smul]

@[simp] theorem tracelessDiagPart_add {D : ℕ} (A B : Operator D) :
    tracelessDiagPart (A + B) = tracelessDiagPart A + tracelessDiagPart B := by
  simp [tracelessDiagPart]; abel

@[simp] theorem tracelessDiagPart_smul {D : ℕ} (c : ℂ) (A : Operator D) :
    tracelessDiagPart (c • A) = c • tracelessDiagPart A := by
  simp [tracelessDiagPart, smul_sub]

@[simp] theorem diagPart_one {D : ℕ} : diagPart (1 : Operator D) = 1 := by
  ext i j; by_cases h : i = j <;> simp [diagPart_apply, Matrix.one_apply, h]

@[simp] theorem offDiagPart_one {D : ℕ} : offDiagPart (1 : Operator D) = 0 := by
  simp [offDiagPart]

theorem scalarPart_one {D : ℕ} (hD : 0 < D) : scalarPart (1 : Operator D) = 1 := by
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp [scalarPart, Matrix.trace_one, Fintype.card_fin, div_self hD0]

theorem tracelessDiagPart_one {D : ℕ} (hD : 0 < D) :
    tracelessDiagPart (1 : Operator D) = 0 := by
  simp [tracelessDiagPart, scalarPart_one hD]

@[simp] theorem diagPart_diagPart {D : ℕ} (A : Operator D) :
    diagPart (diagPart A) = diagPart A := by
  ext i j; by_cases h : i = j <;> simp [diagPart_apply, h]

@[simp] theorem diagPart_offDiagPart {D : ℕ} (A : Operator D) :
    diagPart (offDiagPart A) = 0 := by
  ext i j; by_cases h : i = j <;> simp [diagPart_apply, offDiagPart_apply, h]

@[simp] theorem offDiagPart_diagPart {D : ℕ} (A : Operator D) :
    offDiagPart (diagPart A) = 0 := by
  ext i j; by_cases h : i = j <;> simp [diagPart_apply, offDiagPart_apply, h]

@[simp] theorem offDiagPart_offDiagPart {D : ℕ} (A : Operator D) :
    offDiagPart (offDiagPart A) = offDiagPart A := by
  ext i j; by_cases h : i = j <;> simp [offDiagPart_apply, h]

@[simp] theorem offDiagPart_scalarPart {D : ℕ} (A : Operator D) :
    offDiagPart (scalarPart A) = 0 := by
  simp [scalarPart]

@[simp] theorem offDiagPart_tracelessDiagPart {D : ℕ} (A : Operator D) :
    offDiagPart (tracelessDiagPart A) = 0 := by
  unfold tracelessDiagPart
  rw [sub_eq_add_neg, offDiagPart_add, offDiagPart_diagPart, zero_add]
  have hneg : offDiagPart (-scalarPart A) = 0 := by
    rw [show -scalarPart A = (-1 : ℂ) • scalarPart A by simp, offDiagPart_smul,
      offDiagPart_scalarPart, smul_zero]
  exact hneg

@[simp] theorem scalarPart_offDiagPart {D : ℕ} (A : Operator D) :
    scalarPart (offDiagPart A) = 0 := by
  simp [scalarPart]

theorem scalarPart_tracelessDiagPart {D : ℕ} (hD : 0 < D) (A : Operator D) :
    scalarPart (tracelessDiagPart A) = 0 := by
  simp [scalarPart, trace_tracelessDiagPart hD]

theorem scalarPart_scalarPart {D : ℕ} (hD : 0 < D) (A : Operator D) :
    scalarPart (scalarPart A) = scalarPart A := by
  unfold scalarPart
  have htr : ((A.trace / (D : ℂ)) • (1 : Operator D)).trace = A.trace :=
    trace_scalarPart hD A
  rw [htr]

@[simp] theorem tracelessDiagPart_offDiagPart {D : ℕ} (A : Operator D) :
    tracelessDiagPart (offDiagPart A) = 0 := by
  simp [tracelessDiagPart]

theorem tracelessDiagPart_scalarPart {D : ℕ} (hD : 0 < D) (A : Operator D) :
    tracelessDiagPart (scalarPart A) = 0 := by
  simp [scalarPart, tracelessDiagPart_one hD]

theorem tracelessDiagPart_tracelessDiagPart {D : ℕ} (hD : 0 < D) (A : Operator D) :
    tracelessDiagPart (tracelessDiagPart A) = tracelessDiagPart A := by
  have hd : diagPart (tracelessDiagPart A) = tracelessDiagPart A := by
    unfold tracelessDiagPart
    rw [sub_eq_add_neg, diagPart_add, diagPart_diagPart,
      show diagPart (-scalarPart A) = -scalarPart A by
        rw [show -scalarPart A = (-1 : ℂ) • scalarPart A by simp, diagPart_smul]
        simp [scalarPart]]
  calc
    tracelessDiagPart (tracelessDiagPart A)
        = diagPart (tracelessDiagPart A) - scalarPart (tracelessDiagPart A) := rfl
    _ = tracelessDiagPart A - 0 := by rw [hd, scalarPart_tracelessDiagPart hD A]
    _ = tracelessDiagPart A := sub_zero _

theorem diagPart_hermitian {D : ℕ} {A : Operator D} (hA : A.IsHermitian) :
    (diagPart A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, diagPart_apply]
  by_cases h : i = j
  · subst h
    have hdiag := congrFun (congrFun hA i) i
    simpa [Matrix.conjTranspose_apply] using hdiag
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

theorem offDiagPart_hermitian {D : ℕ} {A : Operator D} (hA : A.IsHermitian) :
    (offDiagPart A).IsHermitian := by
  unfold offDiagPart
  exact hA.sub (diagPart_hermitian hA)

theorem scalarPart_hermitian {D : ℕ} {A : Operator D} (hA : A.IsHermitian) :
    (scalarPart A).IsHermitian := by
  have htr : star A.trace = A.trace := by
    simpa [Matrix.trace_conjTranspose] using congrArg Matrix.trace hA
  ext i j
  simp only [Matrix.conjTranspose_apply, scalarPart, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, star_mul', star_div₀, htr, Complex.star_def, Complex.conj_natCast]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

theorem tracelessDiagPart_hermitian {D : ℕ} {A : Operator D} (hA : A.IsHermitian) :
    (tracelessDiagPart A).IsHermitian :=
  (diagPart_hermitian hA).sub (scalarPart_hermitian hA)

/-- Hilbert–Schmidt orthogonality between diagonal and off-diagonal sectors. -/
theorem trace_mul_diagPart_offDiagPart {D : ℕ} (A B : Operator D) :
    (diagPart A * offDiagPart B).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [offDiagPart_apply]
  · simp [diagPart_apply, hij]

theorem trace_mul_offDiagPart_diagPart {D : ℕ} (A B : Operator D) :
    (offDiagPart A * diagPart B).trace = 0 := by
  rw [Matrix.trace_mul_comm]
  exact trace_mul_diagPart_offDiagPart B A

theorem trace_mul_scalarPart_tracelessDiagPart {D : ℕ} (hD : 0 < D) (A B : Operator D) :
    (scalarPart A * tracelessDiagPart B).trace = 0 := by
  simp [scalarPart, Matrix.trace_smul, trace_tracelessDiagPart hD]

theorem trace_mul_tracelessDiagPart_offDiagPart {D : ℕ} (A B : Operator D) :
    (tracelessDiagPart A * offDiagPart B).trace = 0 := by
  unfold tracelessDiagPart
  rw [Matrix.sub_mul, Matrix.trace_sub, trace_mul_diagPart_offDiagPart]
  simp [scalarPart, Matrix.trace_smul]

/-- Orthogonal Hilbert–Schmidt trace decomposition `Tr(AB) = Tr(A)Tr(B)/D + Tr(A_o B_o) + Tr(A_d B_d)`. -/
theorem trace_mul_three_sector {D : ℕ} (hD : 0 < D) (A B : Operator D) :
    (A * B).trace =
      (A.trace * B.trace) / (D : ℂ) +
      (offDiagPart A * offDiagPart B).trace +
      (tracelessDiagPart A * tracelessDiagPart B).trace := by
  have hA := (operator_three_sector_decomp A).symm
  have hB := (operator_three_sector_decomp B).symm
  conv_lhs => rw [hA, hB]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  have h12 : (scalarPart A * offDiagPart B).trace = 0 := by
    simp [scalarPart, Matrix.trace_smul]
  have h21 : (offDiagPart A * scalarPart B).trace = 0 := by
    rw [Matrix.trace_mul_comm]; simp [scalarPart, Matrix.trace_smul]
  have h13 : (scalarPart A * tracelessDiagPart B).trace = 0 :=
    trace_mul_scalarPart_tracelessDiagPart hD A B
  have h31 : (tracelessDiagPart A * scalarPart B).trace = 0 := by
    rw [Matrix.trace_mul_comm]; exact trace_mul_scalarPart_tracelessDiagPart hD B A
  have h23 : (offDiagPart A * tracelessDiagPart B).trace = 0 := by
    rw [Matrix.trace_mul_comm]; exact trace_mul_tracelessDiagPart_offDiagPart B A
  have h32 : (tracelessDiagPart A * offDiagPart B).trace = 0 :=
    trace_mul_tracelessDiagPart_offDiagPart A B
  have h11 : (scalarPart A * scalarPart B).trace = (A.trace * B.trace) / (D : ℂ) := by
    have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    simp [scalarPart, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hD0]
  rw [h11, h12, h21, h13, h31, h23, h32]
  ring

/-! ## Section 2: Finite-Ensemble Classical Shadow Channel & Unbiased Estimation (Eqs. (1)–(4)) -/

/-- A `D × D` complex matrix is unitary (`U Uᴴ = I` and `Uᴴ U = I`). -/
def IsUnitaryOp {D : ℕ} (U : Operator D) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- Classical snapshot `σ̂(U, b) = Uᴴ |b⟩⟨b| U` (Eq. (1)). -/
def snapshot {D : ℕ} (U : Operator D) (b : Fin D) : Operator D :=
  Uᴴ * basisProj b * U

/-- Born outcome probability `P(b | U, ρ) = Re⟨b| U ρ Uᴴ |b⟩` (Eq. (1)). -/
def bornProb {D : ℕ} (U : Operator D) (ρ : Operator D) (b : Fin D) : ℝ :=
  ((U * ρ * Uᴴ) b b).re

private theorem basisProj_hermitian {D : ℕ} (b : Fin D) : (basisProj b).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, basisProj, Matrix.of_apply]
  by_cases h : c = b ∧ r = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(r = b ∧ c = b) := fun ⟨a, e⟩ => h ⟨e, a⟩
    simp [h, h']

private theorem basisProj_mul_self {D : ℕ} (b : Fin D) :
    basisProj b * basisProj b = basisProj b := by
  ext r c
  simp only [Matrix.mul_apply, basisProj, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hr : r = b <;> by_cases hc : c = b <;> simp [hr, hc]
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem basisProj_sum_eq_one {D : ℕ} :
    (∑ b : Fin D, basisProj b) = (1 : Operator D) := by
  ext r c
  simp only [Matrix.sum_apply, basisProj, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hrc]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : ¬(r = b ∧ c = b) := fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
    simp [hne]

private theorem basisProj_trace {D : ℕ} (b : Fin D) : (basisProj b).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, basisProj, Matrix.of_apply, and_self]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem basisProj_mul_trace {D : ℕ} (b : Fin D) (A : Operator D) :
    (basisProj b * A).trace = A b b := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, basisProj, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r _ hr
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [hr]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem trace_snapshot_mul {D : ℕ} (U : Operator D) (b : Fin D) (A : Operator D) :
    (snapshot U b * A).trace = (U * A * Uᴴ) b b := by
  unfold snapshot
  calc
    (Uᴴ * basisProj b * U * A).trace
        = (basisProj b * (U * A * Uᴴ)).trace := by
          rw [Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Uᴴ, Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]
    _ = (U * A * Uᴴ) b b := basisProj_mul_trace b (U * A * Uᴴ)

theorem snapshot_hermitian {D : ℕ} (U : Operator D) (b : Fin D) :
    (snapshot U b).IsHermitian := by
  unfold snapshot
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (basisProj_hermitian b).eq, Matrix.mul_assoc]

theorem snapshot_posSemidef {D : ℕ} (U : Operator D) (b : Fin D) :
    (snapshot U b).PosSemidef := by
  have hbp : (basisProj b).PosSemidef := by
    have h1 := Matrix.posSemidef_conjTranspose_mul_self (basisProj b)
    simpa [(basisProj_hermitian b).eq, basisProj_mul_self b] using h1
  have h2 := hbp.conjTranspose_mul_mul_same U
  simpa [snapshot, Matrix.mul_assoc] using h2

theorem snapshot_trace {D : ℕ} {U : Operator D} (hU : IsUnitaryOp U) (b : Fin D) :
    (snapshot U b).trace = 1 := by
  have h := trace_snapshot_mul U b 1
  simp only [Matrix.mul_one, hU.1, Matrix.one_apply_eq] at h
  exact h

theorem snapshot_mul_self {D : ℕ} {U : Operator D} (hU : IsUnitaryOp U) (b : Fin D) :
    snapshot U b * snapshot U b = snapshot U b := by
  unfold snapshot
  calc
    Uᴴ * basisProj b * U * (Uᴴ * basisProj b * U)
        = Uᴴ * basisProj b * (U * Uᴴ) * basisProj b * U := by simp [Matrix.mul_assoc]
    _ = Uᴴ * (basisProj b * basisProj b) * U := by rw [hU.1]; simp [Matrix.mul_assoc]
    _ = Uᴴ * basisProj b * U := by rw [basisProj_mul_self b]

theorem sum_snapshot_eq_one {D : ℕ} {U : Operator D} (hU : IsUnitaryOp U) :
    (∑ b : Fin D, snapshot U b) = 1 := by
  unfold snapshot
  rw [← Finset.sum_mul, ← Finset.mul_sum, basisProj_sum_eq_one, Matrix.mul_one, hU.2]

theorem bornProb_eq_complex {D : ℕ} (U : Operator D) {ρ : Operator D} (hρ : ρ.IsHermitian)
    (b : Fin D) :
    ((bornProb U ρ b : ℂ)) = (U * ρ * Uᴴ) b b := by
  have hH : (U * ρ * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
  have hdiag := congrFun (congrFun hH b) b
  simp only [Matrix.conjTranspose_apply] at hdiag
  unfold bornProb
  exact Complex.conj_eq_iff_re.mp hdiag

theorem bornProb_nonneg {D : ℕ} (U : Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (b : Fin D) :
    0 ≤ bornProb U ρ b := by
  have hpsd : (U * ρ * Uᴴ).PosSemidef := hρ.1.mul_mul_conjTranspose_same U
  have hdiag := hpsd.diag_nonneg (i := b)
  exact (Complex.le_def.mp hdiag).1

theorem sum_bornProb_eq_one {D : ℕ} {U : Operator D} (hU : IsUnitaryOp U)
    {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    (∑ b : Fin D, bornProb U ρ b) = 1 := by
  have htr : (U * ρ * Uᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.2, Matrix.one_mul, hρ.2]
  have hsum : (∑ b : Fin D, ((bornProb U ρ b : ℂ))) = (U * ρ * Uᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun b _ => bornProb_eq_complex U hρ.1.isHermitian b
  have hre := congrArg Complex.re (hsum.trans htr)
  simpa using hre

/-- Direct bridge to upstream `Qatlib.Papers.HuHamShad21.ZeroTimeReadout.record`:
the Hamiltonian-evolution Born probability `bornProb (HamiltonianEvolution H t) ρ b` is
definitionally equal to `ZeroTimeReadout.record H t ρ b`. -/
theorem bornProb_hamiltonianEvolution_eq_record {D : ℕ} (H ρ : Operator D) (t : ℝ) (b : Fin D) :
    bornProb (HamiltonianEvolution H t) ρ b = record H t ρ b :=
  rfl

/-- Joint `(unitary index, computational outcome)` probability distribution of one shadow shot
for any finite unitary ensemble `(μ, U)` on a density operator `ρ` (Eq. (1)). -/
def shadowShotLaw {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι) (U : ι → Operator D)
    (hU : ∀ i, IsUnitaryOp (U i)) {ρ : Operator D} (hρ : IsDensityOperator ρ) :
    FinDist (ι × Fin D) where
  prob p := μ.prob p.1 * bornProb (U p.1) ρ p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (bornProb_nonneg (U p.1) hρ p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fun i => sum_bornProb_eq_one (hU i) hρ, mul_one]
    exact μ.sum_one

/-- Measure-and-prepare shadow channel `M(ρ) = E_{U,b}[Uᴴ |b⟩⟨b| U]` (Eq. (1)). -/
def shadowChannel {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι) (U : ι → Operator D)
    (ρ : Operator D) : Operator D :=
  ∑ i : ι, (μ.prob i : ℂ) • ∑ b : Fin D, ((U i * ρ * (U i)ᴴ) b b) • snapshot (U i) b

theorem shadowChannel_add {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι) (U : ι → Operator D)
    (A B : Operator D) :
    shadowChannel μ U (A + B) = shadowChannel μ U A + shadowChannel μ U B := by
  unfold shadowChannel
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
    smul_add]

theorem shadowChannel_smul {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι) (U : ι → Operator D)
    (c : ℂ) (A : Operator D) :
    shadowChannel μ U (c • A) = c • shadowChannel μ U A := by
  unfold shadowChannel
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm c (μ.prob i : ℂ), Finset.smul_sum (r := c)]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, smul_smul]

theorem trace_shadowChannel {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι) (U : ι → Operator D)
    (hU : ∀ i, IsUnitaryOp (U i)) (A : Operator D) :
    (shadowChannel μ U A).trace = A.trace := by
  unfold shadowChannel
  rw [Matrix.trace_sum]
  have hinner (i : ι) :
      ((μ.prob i : ℂ) • ∑ b : Fin D, ((U i * A * (U i)ᴴ) b b) • snapshot (U i) b).trace =
        (μ.prob i : ℂ) * A.trace := by
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    calc
      (∑ b : Fin D, (((U i * A * (U i)ᴴ) b b) • snapshot (U i) b).trace)
          = ∑ b : Fin D, (U i * A * (U i)ᴴ) b b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Matrix.trace_smul, snapshot_trace (hU i) b, smul_eq_mul, mul_one]
      _ = (U i * A * (U i)ᴴ).trace := rfl
      _ = A.trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hU i).2, Matrix.one_mul]
  simp_rw [hinner, ← Finset.sum_mul]
  have hsum : (∑ i : ι, (μ.prob i : ℂ)) = 1 := by exact_mod_cast μ.sum_one
  rw [hsum, one_mul]

theorem shadowChannel_one {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι) (U : ι → Operator D)
    (hU : ∀ i, IsUnitaryOp (U i)) :
    shadowChannel μ U 1 = 1 := by
  unfold shadowChannel
  have hinner (i : ι) :
      (∑ b : Fin D, ((U i * 1 * (U i)ᴴ) b b) • snapshot (U i) b) = 1 := by
    have h1 : ∀ b : Fin D, (U i * 1 * (U i)ᴴ) b b = 1 := fun b => by
      rw [Matrix.mul_one, (hU i).1, Matrix.one_apply_eq]
    simp_rw [h1, one_smul]
    exact sum_snapshot_eq_one (hU i)
  simp_rw [hinner, ← Finset.sum_smul]
  have hsum : (∑ i : ι, (μ.prob i : ℂ)) = 1 := by exact_mod_cast μ.sum_one
  rw [hsum, one_smul]

/-- Trace self-adjointness of every random-unitary shadow channel: `Tr(A M(B)) = Tr(M(A) B)`. -/
theorem trace_mul_shadowChannel {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι) (U : ι → Operator D)
    (A B : Operator D) :
    (A * shadowChannel μ U B).trace = (shadowChannel μ U A * B).trace := by
  unfold shadowChannel
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.trace_mul_comm A (snapshot (U i) b), trace_snapshot_mul (U i) b A,
    trace_snapshot_mul (U i) b B]
  ring

/-- Eq. (2): Applying any `ℂ`-linear inverse `Minv` of `shadowChannel μ U` to snapshots yields an
unbiased density-matrix estimator `E[ρ̂] = ρ`. -/
theorem classicalShadow_unbiased {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (Minv : Operator D →ₗ[ℂ] Operator D)
    {ρ : Operator D} (hinv : Minv (shadowChannel μ U ρ) = ρ) :
    (∑ i : ι, (μ.prob i : ℂ) • ∑ b : Fin D, ((U i * ρ * (U i)ᴴ) b b) • Minv (snapshot (U i) b)) =
      ρ := by
  have hlin :
      (∑ i : ι, (μ.prob i : ℂ) • ∑ b : Fin D, ((U i * ρ * (U i)ᴴ) b b) • Minv (snapshot (U i) b)) =
        Minv (shadowChannel μ U ρ) := by
    unfold shadowChannel
    simp only [map_sum, map_smul]
  exact hlin.trans hinv

/-- Eq. (3): The single-shot classical shadow observable estimator `ô = Re Tr(O ρ̂)` is unbiased
under `shadowShotLaw μ U hU hρ` whenever `Minv (M(ρ)) = ρ`. -/
theorem linear_estimator_unbiased {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i)) (Minv : Operator D →ₗ[ℂ] Operator D)
    {ρ : Operator D} (hρ : IsDensityOperator ρ) (hinv : Minv (shadowChannel μ U ρ) = ρ)
    (O : Operator D) :
    (shadowShotLaw μ U hU hρ).expect (fun p => (O * Minv (snapshot (U p.1) p.2)).trace.re) =
      (O * ρ).trace.re := by
  unfold FinDist.expect shadowShotLaw
  dsimp only
  have hC :
      (∑ p : ι × Fin D, ((μ.prob p.1 * bornProb (U p.1) ρ p.2 : ℝ) : ℂ) *
          (O * Minv (snapshot (U p.1) p.2)).trace) = (O * ρ).trace := by
    rw [Fintype.sum_prod_type]
    have hstep :
        (∑ i : ι, ∑ b : Fin D, ((μ.prob i * bornProb (U i) ρ b : ℝ) : ℂ) *
            (O * Minv (snapshot (U i) b)).trace) =
          (O * (∑ i : ι, (μ.prob i : ℂ) •
            ∑ b : Fin D, ((U i * ρ * (U i)ᴴ) b b) • Minv (snapshot (U i) b))).trace := by
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [bornProb_eq_complex (U i) hρ.1.isHermitian b]
      ring
    rw [hstep, classicalShadow_unbiased μ U Minv hinv]
  have hre := congrArg Complex.re hC
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hre

/-- Eq. (4): Exact unbiasedness of the two-copy independent shadow product estimator
`E[Tr(O (ρ̂₁ ⊗ ρ̂₂))] = Tr(O (ρ ⊗ ρ))` for any bipartite observable `O` and two independent draws
from `shadowShotLaw`. -/
theorem nonlinear_twoCopy_product_unbiased {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i)) (Minv : Operator D →ₗ[ℂ] Operator D)
    {ρ : Operator D} (hρ : IsDensityOperator ρ) (hinv : Minv (shadowChannel μ U ρ) = ρ)
    (O : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    let law := shadowShotLaw μ U hU hρ
    (∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D,
      (law.prob p₁ * law.prob p₂) *
        (O * (Minv (snapshot (U p₁.1) p₁.2) ⊗ₖ Minv (snapshot (U p₂.1) p₂.2))).trace.re) =
      (O * (ρ ⊗ₖ ρ)).trace.re := by
  dsimp only
  have hC :
      (∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D,
        (((shadowShotLaw μ U hU hρ).prob p₁ * (shadowShotLaw μ U hU hρ).prob p₂ : ℝ) : ℂ) *
          (O * (Minv (snapshot (U p₁.1) p₁.2) ⊗ₖ Minv (snapshot (U p₂.1) p₂.2))).trace) =
        (O * (ρ ⊗ₖ ρ)).trace := by
    have hmean :
        (∑ p : ι × Fin D, ((shadowShotLaw μ U hU hρ).prob p : ℂ) • Minv (snapshot (U p.1) p.2)) =
          ρ := by
      rw [Fintype.sum_prod_type]
      have hrew :
          (∑ i : ι, ∑ b : Fin D, ((shadowShotLaw μ U hU hρ).prob (i, b) : ℂ) •
              Minv (snapshot (U i) b)) =
            ∑ i : ι, (μ.prob i : ℂ) •
              ∑ b : Fin D, ((U i * ρ * (U i)ᴴ) b b) • Minv (snapshot (U i) b) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [shadowShotLaw, Complex.ofReal_mul, smul_smul,
          bornProb_eq_complex (U i) hρ.1.isHermitian b]
      exact hrew.trans (classicalShadow_unbiased μ U Minv hinv)
    have hkron_sum :
        (∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D,
          (((shadowShotLaw μ U hU hρ).prob p₁ * (shadowShotLaw μ U hU hρ).prob p₂ : ℝ) : ℂ) •
            (Minv (snapshot (U p₁.1) p₁.2) ⊗ₖ Minv (snapshot (U p₂.1) p₂.2))) =
          ρ ⊗ₖ ρ := by
      have h1 :
          (∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D,
            (((shadowShotLaw μ U hU hρ).prob p₁ * (shadowShotLaw μ U hU hρ).prob p₂ : ℝ) : ℂ) •
              (Minv (snapshot (U p₁.1) p₁.2) ⊗ₖ Minv (snapshot (U p₂.1) p₂.2))) =
            (∑ p₁ : ι × Fin D, ((shadowShotLaw μ U hU hρ).prob p₁ : ℂ) •
              Minv (snapshot (U p₁.1) p₁.2)) ⊗ₖ
            (∑ p₂ : ι × Fin D, ((shadowShotLaw μ U hU hρ).prob p₂ : ℂ) •
              Minv (snapshot (U p₂.1) p₂.2)) := by
        ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
          Complex.ofReal_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        ring
      rw [h1, hmean]
    calc
      (∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D,
          (((shadowShotLaw μ U hU hρ).prob p₁ * (shadowShotLaw μ U hU hρ).prob p₂ : ℝ) : ℂ) *
            (O * (Minv (snapshot (U p₁.1) p₁.2) ⊗ₖ Minv (snapshot (U p₂.1) p₂.2))).trace)
          = (O * (∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D,
              (((shadowShotLaw μ U hU hρ).prob p₁ * (shadowShotLaw μ U hU hρ).prob p₂ : ℝ) : ℂ) •
                (Minv (snapshot (U p₁.1) p₁.2) ⊗ₖ Minv (snapshot (U p₂.1) p₂.2)))).trace := by
            simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
              smul_eq_mul]
      _ = (O * (ρ ⊗ₖ ρ)).trace := by rw [hkron_sum]
  have hre := congrArg Complex.re hC
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hre

/-- `M`-fold independent product distribution `law^{⊗ M}` on `Fin M → X`. -/
def iidFinDist {X : Type} [Fintype X] (p : FinDist X) (M : ℕ) : FinDist (Fin M → X) where
  prob ω := p.probOf ω
  nonneg ω := Finset.prod_nonneg fun k _ => p.nonneg (ω k)
  sum_one := by
    change ∑ ω : Fin M → X, ∏ k : Fin M, p.prob (ω k) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin M) (x : X) => p.prob x)]
    simp [p.sum_one]

/-- Eq. (4) empirical two-copy U-statistic over `M ≥ 2` i.i.d. shadow shots:
`(1 / (M(M-1))) ∑_{r ≠ s} Re Tr(O (ρ̂_r ⊗ ρ̂_s))`. -/
def empiricalTwoCopyUStat {D M : ℕ} (O : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (shadows : Fin M → Operator D) : ℝ :=
  ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
    ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r,
      (O * (shadows r ⊗ₖ shadows s)).trace.re

/-- Eq. (4): Exact unbiasedness of the `M`-shot empirical two-copy U-statistic for all `2 ≤ M`
under the `M`-fold i.i.d. product law `iidFinDist (shadowShotLaw μ U hU hρ) M`. -/
theorem empiricalTwoCopyUStat_unbiased {ι : Type} [Fintype ι] {D M : ℕ} (hM : 2 ≤ M)
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (Minv : Operator D →ₗ[ℂ] Operator D) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (hinv : Minv (shadowChannel μ U ρ) = ρ)
    (O : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    let law := shadowShotLaw μ U hU hρ
    (iidFinDist law M).expect
      (fun ω => empiricalTwoCopyUStat O (fun k => Minv (snapshot (U (ω k).1) (ω k).2))) =
      (O * (ρ ⊗ₖ ρ)).trace.re := by
  dsimp only
  set law := shadowShotLaw μ U hU hρ
  set g : (ι × Fin D) → (ι × Fin D) → ℝ := fun p₁ p₂ =>
    (O * (Minv (snapshot (U p₁.1) p₁.2) ⊗ₖ Minv (snapshot (U p₂.1) p₂.2))).trace.re
  have hpair (r s : Fin M) (hrs : r ≠ s) :
      (iidFinDist law M).expect (fun ω => g (ω r) (ω s)) = (O * (ρ ⊗ₖ ρ)).trace.re := by
    have hprod_sum :
        (iidFinDist law M).expect (fun ω => g (ω r) (ω s)) =
          ∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D, (law.prob p₁ * law.prob p₂) * g p₁ p₂ := by
      unfold FinDist.expect iidFinDist FinDist.probOf
      dsimp only
      -- Marginalize all coordinates except r and s
      have hmarg (p₁ p₂ : ι × Fin D) :
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → ι × Fin D => ω r = p₁ ∧ ω s = p₂),
              ∏ k : Fin M, law.prob (ω k)) = law.prob p₁ * law.prob p₂ := by
        let S : Finset (Fin M) := (Finset.univ.erase r).erase s
        have hr_not : r ∉ S := by simp [S]
        have hs_not : s ∉ S := by simp [S]
        have hdecomp : ∀ ω : Fin M → ι × Fin D, ω r = p₁ ∧ ω s = p₂ →
            (∏ k : Fin M, law.prob (ω k)) =
              (law.prob p₁ * law.prob p₂) * ∏ k ∈ S, law.prob (ω k) := by
          intro ω ⟨hωr, hωs⟩
          have h1 : (∏ k : Fin M, law.prob (ω k)) =
              law.prob (ω r) * ∏ k ∈ Finset.univ.erase r, law.prob (ω k) :=
            (Finset.mul_prod_erase Finset.univ (fun k => law.prob (ω k)) (Finset.mem_univ r)).symm
          have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
          have h2 : (∏ k ∈ Finset.univ.erase r, law.prob (ω k)) =
              law.prob (ω s) * ∏ k ∈ S, law.prob (ω k) :=
            (Finset.mul_prod_erase (Finset.univ.erase r) (fun k => law.prob (ω k)) hs_mem).symm
          rw [h1, h2, hωr, hωs, mul_assoc]
        calc
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → ι × Fin D => ω r = p₁ ∧ ω s = p₂),
              ∏ k : Fin M, law.prob (ω k))
              = ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → ι × Fin D => ω r = p₁ ∧ ω s = p₂),
                  (law.prob p₁ * law.prob p₂) * ∏ k ∈ S, law.prob (ω k) := by
                refine Finset.sum_congr rfl fun ω hω => hdecomp ω (Finset.mem_filter.mp hω).2
          _ = (law.prob p₁ * law.prob p₂) *
                ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → ι × Fin D => ω r = p₁ ∧ ω s = p₂),
                  ∏ k ∈ S, law.prob (ω k) := by rw [← Finset.mul_sum]
          _ = (law.prob p₁ * law.prob p₂) * ∏ _k ∈ S, (∑ x : ι × Fin D, law.prob x) := by
                congr 1
                have hprod_eq : (∏ _k ∈ S, ∑ x : ι × Fin D, law.prob x) =
                    ∏ (_k : S), ∑ x : ι × Fin D, law.prob x :=
                  (Finset.prod_attach S (fun _ => ∑ x : ι × Fin D, law.prob x)).symm
                rw [hprod_eq, Fintype.prod_sum (fun (_ : S) (x : ι × Fin D) => law.prob x)]
                refine Finset.sum_bij
                  (fun (ω : Fin M → ι × Fin D) _ => fun (k : S) => ω k.1)
                  (fun _ _ => Finset.mem_univ _)
                  (fun ω₁ hω₁ ω₂ hω₂ h => by
                    funext k
                    by_cases hkr : k = r
                    · subst hkr
                      exact (Finset.mem_filter.mp hω₁).2.1.trans (Finset.mem_filter.mp hω₂).2.1.symm
                    · by_cases hks : k = s
                      · subst hks
                        exact (Finset.mem_filter.mp hω₁).2.2.trans (Finset.mem_filter.mp hω₂).2.2.symm
                      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hks, Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩⟩
                        exact congrFun h ⟨k, hkS⟩)
                  (fun f _ => by
                    refine ⟨fun k => if hkr : k = r then p₁ else if hks : k = s then p₂
                      else f ⟨k, Finset.mem_erase.mpr ⟨hks, Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩⟩⟩, ?_, ?_⟩
                    · rw [Finset.mem_filter]
                      exact ⟨Finset.mem_univ _, by simp, by simp [hrs.symm]⟩
                    · funext ⟨k, hk⟩
                      have hks : k ≠ s := (Finset.mem_erase.mp hk).1
                      have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                      simp [hkr, hks])
                  (fun ω _ => by
                    rw [← Finset.prod_attach S (fun k => law.prob (ω k))]
                    rfl)
          _ = law.prob p₁ * law.prob p₂ := by simp [law.sum_one]
      calc
        (∑ ω : Fin M → ι × Fin D, (∏ k : Fin M, law.prob (ω k)) * g (ω r) (ω s))
            = ∑ p : (ι × Fin D) × (ι × Fin D),
                ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → ι × Fin D => (ω r, ω s) = p),
                  (∏ k : Fin M, law.prob (ω k)) * g (ω r) (ω s) := by
              rw [← Finset.sum_fiberwise_of_maps_to
                (s := (Finset.univ : Finset (Fin M → ι × Fin D)))
                (t := (Finset.univ : Finset ((ι × Fin D) × (ι × Fin D))))
                (g := fun ω => (ω r, ω s))
                (fun _ _ => Finset.mem_univ _)]
        _ = ∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D,
              (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → ι × Fin D => ω r = p₁ ∧ ω s = p₂),
                ∏ k : Fin M, law.prob (ω k)) * g p₁ p₂ := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr (by ext ω; simp [Prod.mk.injEq]) fun ω hω => ?_
              rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
              simp [h1, h2]
        _ = ∑ p₁ : ι × Fin D, ∑ p₂ : ι × Fin D, (law.prob p₁ * law.prob p₂) * g p₁ p₂ := by
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
              rw [hmarg p₁ p₂]
    rw [hprod_sum]
    exact nonlinear_twoCopy_product_unbiased μ U hU Minv hρ hinv O
  unfold FinDist.expect empiricalTwoCopyUStat
  have hpull :
      (∑ ω : Fin M → ι × Fin D,
        (iidFinDist law M).prob ω *
          (((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r, g (ω r) (ω s))) =
      ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
        ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r,
          (iidFinDist law M).expect (fun ω => g (ω r) (ω s)) := by
    calc
      (∑ ω : Fin M → ι × Fin D,
        (iidFinDist law M).prob ω *
          (((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r, g (ω r) (ω s)))
          = ∑ ω : Fin M → ι × Fin D,
              ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
                ((iidFinDist law M).prob ω * ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r, g (ω r) (ω s)) :=
            Finset.sum_congr rfl fun ω _ => by ring
      _ = ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
            ∑ ω : Fin M → ι × Fin D,
              ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r, (iidFinDist law M).prob ω * g (ω r) (ω s) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
            ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r,
              (iidFinDist law M).expect (fun ω => g (ω r) (ω s)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            rfl
  rw [hpull]
  have hval :
      (∑ r : Fin M, ∑ s ∈ Finset.univ.erase r,
        (iidFinDist law M).expect (fun ω => g (ω r) (ω s))) =
      ((M : ℝ) * ((M : ℝ) - 1)) * (O * (ρ ⊗ₖ ρ)).trace.re := by
    have hinner (r : Fin M) :
        (∑ s ∈ Finset.univ.erase r,
          (iidFinDist law M).expect (fun ω => g (ω r) (ω s))) =
          ((M : ℝ) - 1) * (O * (ρ ⊗ₖ ρ)).trace.re := by
      have hcongr :
          (∑ s ∈ Finset.univ.erase r,
            (iidFinDist law M).expect (fun ω => g (ω r) (ω s))) =
          ∑ _s ∈ Finset.univ.erase r, (O * (ρ ⊗ₖ ρ)).trace.re := by
        refine Finset.sum_congr rfl fun s hs => hpair r s (Finset.mem_erase.mp hs).1.symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hM1 : 1 ≤ M := by omega
      rw [Nat.cast_sub hM1, Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [hval]
  have hMpos : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) := by
    have h1 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  rw [← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]

/-! ## Section 3: Phase-and-Permutation Symmetry ⇒ Exact Two-Rate Diagonalization & c_d + D c_o = 1 -/

/-- General two-rate diagonal/off-diagonal channel `A ↦ (Tr A / D) I + c_o A_o + c_d A_d`
(Eq. (7), (11)). -/
def twoRateChannel {D : ℕ} (c_o c_d : ℝ) (A : Operator D) : Operator D :=
  scalarPart A + (c_o : ℂ) • offDiagPart A + (c_d : ℂ) • tracelessDiagPart A

theorem twoRateChannel_add {D : ℕ} (c_o c_d : ℝ) (A B : Operator D) :
    twoRateChannel c_o c_d (A + B) = twoRateChannel c_o c_d A + twoRateChannel c_o c_d B := by
  unfold twoRateChannel
  simp only [scalarPart_add, offDiagPart_add, tracelessDiagPart_add, smul_add]
  abel

theorem twoRateChannel_smul {D : ℕ} (c_o c_d : ℝ) (z : ℂ) (A : Operator D) :
    twoRateChannel c_o c_d (z • A) = z • twoRateChannel c_o c_d A := by
  unfold twoRateChannel
  simp only [scalarPart_smul, offDiagPart_smul, tracelessDiagPart_smul, smul_add, smul_smul]
  ring_nf

/-- `twoRateChannel` bundled as a `ℂ`-linear map. -/
def twoRateLinearMap {D : ℕ} (c_o c_d : ℝ) : Operator D →ₗ[ℂ] Operator D where
  toFun := twoRateChannel c_o c_d
  map_add' := twoRateChannel_add c_o c_d
  map_smul' := twoRateChannel_smul c_o c_d

theorem trace_twoRateChannel {D : ℕ} (hD : 0 < D) (c_o c_d : ℝ) (A : Operator D) :
    (twoRateChannel c_o c_d A).trace = A.trace := by
  unfold twoRateChannel
  simp [Matrix.trace_add, Matrix.trace_smul, trace_scalarPart hD, trace_offDiagPart,
    trace_tracelessDiagPart hD]

theorem twoRateChannel_comp {D : ℕ} (hD : 0 < D) (a₁ b₁ a₂ b₂ : ℝ) (A : Operator D) :
    twoRateChannel a₁ b₁ (twoRateChannel a₂ b₂ A) = twoRateChannel (a₁ * a₂) (b₁ * b₂) A := by
  unfold twoRateChannel
  simp only [scalarPart_add, scalarPart_smul, offDiagPart_add, offDiagPart_smul,
    tracelessDiagPart_add, tracelessDiagPart_smul, scalarPart_scalarPart hD,
    scalarPart_offDiagPart, scalarPart_tracelessDiagPart hD,
    offDiagPart_scalarPart, offDiagPart_offDiagPart, offDiagPart_tracelessDiagPart,
    tracelessDiagPart_scalarPart hD, tracelessDiagPart_offDiagPart,
    tracelessDiagPart_tracelessDiagPart hD, smul_zero, add_zero, zero_add, smul_smul]
  push_cast
  ring_nf

theorem twoRateChannel_one_one {D : ℕ} (A : Operator D) :
    twoRateChannel 1 1 A = A := by
  unfold twoRateChannel
  simpa using operator_three_sector_decomp A

/-- Quarter-turn phase matrix `T_a = diag(j ↦ if j = a then i else 1)`. -/
def phaseGate {D : ℕ} (a : Fin D) : Operator D :=
  Matrix.diagonal fun j => if j = a then Complex.I else 1

/-- Coordinate permutation matrix `(P_π)_{ij} = δ_{i, π(j)}`. -/
def coordPermMat {D : ℕ} (π : Equiv.Perm (Fin D)) : Operator D :=
  Matrix.of fun i j => if i = π j then (1 : ℂ) else 0

/-- Matrix unit `E_{pq} = |p⟩⟨q|`. -/
def matUnit {D : ℕ} (p q : Fin D) : Operator D :=
  Matrix.of fun i j => if i = p ∧ j = q then (1 : ℂ) else 0

private theorem phaseGate_mul_matUnit_mul_conjTranspose {D : ℕ} (a p q : Fin D) :
    phaseGate a * matUnit p q * (phaseGate a)ᴴ =
      ((if p = a then Complex.I else 1) * (if q = a then -Complex.I else 1)) • matUnit p q := by
  ext i j
  simp only [Matrix.mul_apply, phaseGate, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    matUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases hp : i = p ∧ j = q
      · rcases hp with ⟨rfl, rfl⟩
        by_cases hpa : i = a <;> by_cases hqa : j = a <;> simp [hpa, hqa]
      · simp [hp]
    · intro k _ hki; simp [hki.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hkj; simp [hkj.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem phaseGate_conj_apply {D : ℕ} (a : Fin D) (A : Operator D) (i j : Fin D) :
    (phaseGate a * A * (phaseGate a)ᴴ) i j =
      (if i = a then Complex.I else 1) * A i j * (if j = a then -Complex.I else 1) := by
  simp only [Matrix.mul_apply, phaseGate, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases hia : i = a <;> by_cases hja : j = a <;> simp [hia, hja]
    · intro k _ hki; simp [hki.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hkj; simp [hkj.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem coordPermMat_mul_matUnit_mul_conjTranspose {D : ℕ} (π : Equiv.Perm (Fin D))
    (p q : Fin D) :
    coordPermMat π * matUnit p q * (coordPermMat π)ᴴ = matUnit (π p) (π q) := by
  ext i j
  simp only [Matrix.mul_apply, coordPermMat, Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · by_cases h1 : i = π p <;> by_cases h2 : j = π q <;> simp [h1, h2]
    · intro k _ hkp; simp [hkp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hkq
    have h0 : ∑ x : Fin D, (if i = π x then (1 : ℂ) else 0) * (if x = p ∧ k = q then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [hkq]
    rw [h0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem coordPermMat_conj_apply {D : ℕ} (π : Equiv.Perm (Fin D)) (A : Operator D)
    (i j : Fin D) :
    (coordPermMat π * A * (coordPermMat π)ᴴ) i j = A (π.symm i) (π.symm j) := by
  simp only [Matrix.mul_apply, coordPermMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (π.symm j)]
  · rw [Finset.sum_eq_single (π.symm i)]
    · simp
    · intro k _ hk
      have hne : i ≠ π k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk
    have hne : j ≠ π k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem matrix_eq_sum_matUnit {D : ℕ} (A : Operator D) :
    A = ∑ p : Fin D, ∑ q : Fin D, A p q • matUnit p q := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq; simp [hq.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hp.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Exact diagonal fourth-moment formula `∑_i μ_i ∑_b |U_{b,a}|^4` for a finite unitary ensemble. -/
def ensembleDiagFourthMoment {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (a : Fin D) : ℝ :=
  ∑ i : ι, μ.prob i * ∑ b : Fin D, (Complex.normSq (U i b a)) ^ 2

/-- Exact off-diagonal second-moment overlap `∑_i μ_i ∑_b |U_{b,p}|^2 |U_{b,q}|^2`. -/
def ensembleOffDiagOverlap {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (p q : Fin D) : ℝ :=
  ∑ i : ι, μ.prob i * ∑ b : Fin D, Complex.normSq (U i b p) * Complex.normSq (U i b q)

theorem shadowChannel_matUnit_entry {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (p q : Fin D) :
    (shadowChannel μ U (matUnit p q)) p q =
      (ensembleOffDiagOverlap μ U p q : ℂ) := by
  unfold shadowChannel ensembleOffDiagOverlap
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (U i * matUnit p q * (U i)ᴴ) b b = U i b p * star (U i b q) := by
    simp only [Matrix.mul_apply, matUnit, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hxp; simp [hxp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hyq
      have h0 : ∑ x : Fin D, U i b x * (if x = p ∧ y = q then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hyq]
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : snapshot (U i) b p q = star (U i b p) * U i b q := by
    simp only [snapshot, Matrix.mul_apply, basisProj, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hxb; simp [hxb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hyb
      have h0 : ∑ x : Fin D, star (U i x p) * (if x = b ∧ y = b then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hyb]
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1, h2]
  have hns (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [hns (U i b p), hns (U i b q)]
  ring

theorem ensembleOffDiagOverlap_self {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (a : Fin D) :
    ensembleOffDiagOverlap μ U a a = ensembleDiagFourthMoment μ U a := by
  unfold ensembleOffDiagOverlap ensembleDiagFourthMoment
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => (sq _).symm

/-- Unitary column-norm sum identity: for every unitary ensemble and index `a`,
`∑_{q : Fin D} ensembleOffDiagOverlap μ U a q = 1`. -/
theorem sum_ensembleOffDiagOverlap_eq_one {ι : Type} [Fintype ι] {D : ℕ} (μ : FinDist ι)
    (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i)) (a : Fin D) :
    (∑ q : Fin D, ensembleOffDiagOverlap μ U a q) = 1 := by
  unfold ensembleOffDiagOverlap
  rw [Finset.sum_comm]
  have hrow (i : ι) (b : Fin D) : (∑ q : Fin D, Complex.normSq (U i b q)) = 1 := by
    have h1 := congrFun (congrFun (hU i).1 b) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have h2 : (∑ q : Fin D, (Complex.normSq (U i b q) : ℂ)) = 1 := by
      convert h1 using 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.star_def, Complex.mul_conj]
    have hre := congrArg Complex.re h2
    simpa using hre
  have hcol (i : ι) : (∑ b : Fin D, Complex.normSq (U i b a)) = 1 := by
    have h1 := congrFun (congrFun (hU i).2 a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have h2 : (∑ b : Fin D, (Complex.normSq (U i b a) : ℂ)) = 1 := by
      convert h1 using 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hre := congrArg Complex.re h2
    simpa using hre
  have hinner (i : ι) :
      (∑ q : Fin D, μ.prob i * ∑ b : Fin D, Complex.normSq (U i b a) * Complex.normSq (U i b q)) =
        μ.prob i := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hb (b : Fin D) :
        (∑ q : Fin D, Complex.normSq (U i b a) * Complex.normSq (U i b q)) =
          Complex.normSq (U i b a) := by
      rw [← Finset.mul_sum, hrow i b, mul_one]
    simp_rw [hb, hcol i, mul_one]
  simp_rw [hinner]
  exact μ.sum_one

/-- Symmetry theorem deriving Eq. (7)'s exact block-diagonalization and universal rate relation
`c_d + D c_o = 1`: for any dimension `2 ≤ D` and any finite unitary ensemble `(μ, U)` whose
shadow channel is equivariant under quarter-turn diagonal phase gates and coordinate permutations,
there exist `c_o, c_d ≥ 0` and `λ ∈ [-1/(D(D+1)), 1/(D+1)]` such that
1. `shadowChannel μ U ρ = twoRateChannel c_o c_d ρ` for all `ρ : Operator D`,
2. `c_d + D * c_o = 1`,
3. `c_o = 1/(D+1) - λ` and `c_d = 1/(D+1) + D * λ`, and
4. `ensembleDiagFourthMoment μ U a = 2/(D+1) + (D - 1) * λ` for every `a : Fin D`. -/
theorem phase_perm_equivariant_shadowChannel {ι : Type} [Fintype ι] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist ι) (U : ι → Operator D) (hU : ∀ i, IsUnitaryOp (U i))
    (hphase : ∀ (a : Fin D) (A : Operator D),
      shadowChannel μ U (phaseGate a * A * (phaseGate a)ᴴ) =
        phaseGate a * shadowChannel μ U A * (phaseGate a)ᴴ)
    (hperm : ∀ (π : Equiv.Perm (Fin D)) (A : Operator D),
      shadowChannel μ U (coordPermMat π * A * (coordPermMat π)ᴴ) =
        coordPermMat π * shadowChannel μ U A * (coordPermMat π)ᴴ) :
    let a0 : Fin D := ⟨0, by omega⟩
    let a1 : Fin D := ⟨1, by omega⟩
    let c_o : ℝ := ensembleOffDiagOverlap μ U a0 a1
    let c_d : ℝ := 1 - (D : ℝ) * c_o
    let lam : ℝ := 1 / ((D : ℝ) + 1) - c_o
    (∀ ρ : Operator D, shadowChannel μ U ρ = twoRateChannel c_o c_d ρ) ∧
    0 ≤ c_o ∧ 0 ≤ c_d ∧
    c_d + (D : ℝ) * c_o = 1 ∧
    c_o = 1 / ((D : ℝ) + 1) - lam ∧
    c_d = 1 / ((D : ℝ) + 1) + (D : ℝ) * lam ∧
    -(1 / ((D : ℝ) * ((D : ℝ) + 1))) ≤ lam ∧ lam ≤ 1 / ((D : ℝ) + 1) ∧
    (∀ a : Fin D, ensembleDiagFourthMoment μ U a =
      2 / ((D : ℝ) + 1) + ((D : ℝ) - 1) * lam) := by
  dsimp only
  set a0 : Fin D := ⟨0, by omega⟩
  set a1 : Fin D := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  set c_o : ℝ := ensembleOffDiagOverlap μ U a0 a1
  set c_d : ℝ := 1 - (D : ℝ) * c_o
  set lam : ℝ := 1 / ((D : ℝ) + 1) - c_o
  have hDpos : 0 < D := by omega
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  have hD1 : ((D : ℝ) + 1) ≠ 0 := by linarith
  have hDm1 : ((D : ℝ) - 1) ≠ 0 := by linarith
  -- Step 1: Off-diagonal matrix unit E_{pq} (p ≠ q) is an eigenvector with eigenvalue c_o
  have hoff_diag (p q : Fin D) (hpq : p ≠ q) :
      shadowChannel μ U (matUnit p q) = (c_o : ℂ) • matUnit p q := by
    -- First show M(E_{pq}) is supported only at (p, q) using phaseGate p and phaseGate q
    have hsupp : ∀ i j : Fin D, ¬(i = p ∧ j = q) → (shadowChannel μ U (matUnit p q)) i j = 0 := by
      intro i j hnot
      have hp_eq := congrFun (congrFun (hphase p (matUnit p q)) i) j
      rw [phaseGate_mul_matUnit_mul_conjTranspose, ite_eq_left rfl, ite_eq_right hpq.symm, mul_one,
        shadowChannel_smul, Matrix.smul_apply, smul_eq_mul, phaseGate_conj_apply] at hp_eq
      have hq_eq := congrFun (congrFun (hphase q (matUnit p q)) i) j
      rw [phaseGate_mul_matUnit_mul_conjTranspose, ite_eq_right hpq, ite_eq_left rfl, one_mul,
        shadowChannel_smul, Matrix.smul_apply, smul_eq_mul, phaseGate_conj_apply] at hq_eq
      by_cases hip : i = p
      · subst hip
        have hjq : j ≠ q := fun h => hnot ⟨rfl, h⟩
        simp only [ite_eq_right hpq, ite_eq_right hjq, one_mul, mul_one] at hq_eq
        -- hq_eq : -I * x = x
        have hfac : (-Complex.I - 1) * (shadowChannel μ U (matUnit i q)) i j = 0 := by
          linear_combination hq_eq
        have hnz : (-Complex.I - 1 : ℂ) ≠ 0 := by
          intro h
          have := congrArg Complex.re h
          norm_num at this
        exact (mul_eq_zero.mp hfac).resolve_left hnz
      · by_cases hjp : j = p
        · subst hjp
          simp only [ite_eq_right hip, ite_true, one_mul] at hp_eq
          -- hp_eq : I * x = x * (-I)
          have hfac : (2 * Complex.I) * (shadowChannel μ U (matUnit j q)) i j = 0 := by
            linear_combination hp_eq
          have hnz : (2 * Complex.I : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.im h; norm_num at this
          exact (mul_eq_zero.mp hfac).resolve_left hnz
        · simp only [ite_eq_right hip, ite_eq_right hjp, one_mul, mul_one] at hp_eq
          have hfac : (Complex.I - 1) * (shadowChannel μ U (matUnit p q)) i j = 0 := by
            linear_combination hp_eq
          have hnz : (Complex.I - 1 : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.re h; norm_num at this
          exact (mul_eq_zero.mp hfac).resolve_left hnz
    -- Next show eigenvalue at (p, q) equals eigenvalue at (a0, a1) via permutation π sending a0 ↦ p, a1 ↦ q
    have hex_perm : ∃ π : Equiv.Perm (Fin D), π a0 = p ∧ π a1 = q := by
      let π₁ : Equiv.Perm (Fin D) := Equiv.swap a0 p
      have hπ₁a0 : π₁ a0 = p := Equiv.swap_apply_left a0 p
      have hπ₁a1_ne : π₁ a1 ≠ p := fun h => ha01 (π₁.injective (hπ₁a0.trans h.symm))
      let π₂ : Equiv.Perm (Fin D) := Equiv.swap (π₁ a1) q
      refine ⟨π₂ * π₁, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ₁a0, π₂]
        exact Equiv.swap_apply_of_ne_of_ne hπ₁a1_ne.symm hpq
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, π₂]
        exact Equiv.swap_apply_left (π₁ a1) q
    rcases hex_perm with ⟨π, hπ0, hπ1⟩
    have heig : (shadowChannel μ U (matUnit p q)) p q = (c_o : ℂ) := by
      have hp := congrFun (congrFun (hperm π (matUnit a0 a1)) p) q
      rw [coordPermMat_mul_matUnit_mul_conjTranspose, hπ0, hπ1, coordPermMat_conj_apply] at hp
      have hs0 : π.symm p = a0 := by rw [← hπ0, Equiv.symm_apply_apply]
      have hs1 : π.symm q = a1 := by rw [← hπ1, Equiv.symm_apply_apply]
      rw [hs0, hs1] at hp
      rw [hp, shadowChannel_matUnit_entry]
    ext i j
    by_cases hij : i = p ∧ j = q
    · rcases hij with ⟨rfl, rfl⟩
      rw [heig]
      simp only [Matrix.smul_apply, matUnit, Matrix.of_apply, and_self, ite_true, smul_eq_mul,
        mul_one]
    · rw [hsupp i j hij]
      simp only [Matrix.smul_apply, matUnit, Matrix.of_apply, ite_eq_right hij, smul_eq_mul,
        mul_zero]
  -- Step 2: Diagonal matrix unit E_{pp} is mapped to a diagonal matrix with M(E_{pp})_{qq} = c_o (q ≠ p)
  -- and M(E_{pp})_{pp} = 1 - (D - 1) c_o = 1/D + ((D-1)/D) c_d!
  have hdiag_unit (p : Fin D) :
      shadowChannel μ U (matUnit p p) = twoRateChannel c_o c_d (matUnit p p) := by
    have hoff_zero : ∀ i j : Fin D, i ≠ j → (shadowChannel μ U (matUnit p p)) i j = 0 := by
      intro i j hij
      have hi_eq := congrFun (congrFun (hphase i (matUnit p p)) i) j
      rw [phaseGate_mul_matUnit_mul_conjTranspose] at hi_eq
      have hphase_one : (if p = i then Complex.I else 1) * (if p = i then -Complex.I else 1) = 1 := by
        by_cases hpi : p = i <;> simp [hpi]
      rw [hphase_one, one_smul, phaseGate_conj_apply, ite_eq_left rfl, ite_eq_right hij.symm, mul_one] at hi_eq
      have hfac : (1 - Complex.I) * (shadowChannel μ U (matUnit p p)) i j = 0 := by
        linear_combination hi_eq
      have hnz : (1 - Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      exact (mul_eq_zero.mp hfac).resolve_left hnz
    -- Off-diagonal entry M(E_{pp})_{qq} for q ≠ p equals ensembleOffDiagOverlap μ U p q = c_o
    have hdiag_off (q : Fin D) (hqp : q ≠ p) :
        (shadowChannel μ U (matUnit p p)) q q = (c_o : ℂ) := by
      have hq_val : (shadowChannel μ U (matUnit p p)) q q =
          (ensembleOffDiagOverlap μ U p q : ℂ) := by
        unfold shadowChannel ensembleOffDiagOverlap
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
          Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : (U i * matUnit p p * (U i)ᴴ) b b = U i b p * star (U i b p) := by
          simp only [Matrix.mul_apply, matUnit, Matrix.of_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single p]
            · simp
            · intro x _ hxp; simp [hxp]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y _ hyp
            have h0 : ∑ x : Fin D, U i b x * (if x = p ∧ y = p then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun x _ => by simp [hyp]
            rw [h0, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have h2 : snapshot (U i) b q q = star (U i b q) * U i b q := by
          simp only [snapshot, Matrix.mul_apply, basisProj, Matrix.of_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro x _ hxb; simp [hxb]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y _ hyb
            have h0 : ∑ x : Fin D, star (U i x q) * (if x = b ∧ y = b then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun x _ => by simp [hyb]
            rw [h0, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [h1, h2]
        have hns (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
          rw [Complex.star_def, Complex.mul_conj]
        rw [hns (U i b p), hns (U i b q)]
        ring
      have hco_eq : (ensembleOffDiagOverlap μ U p q : ℂ) = (c_o : ℂ) := by
        have h := congrFun (congrFun (hoff_diag p q hqp.symm) p) q
        rw [shadowChannel_matUnit_entry] at h
        simpa [matUnit] using h
      exact hq_val.trans hco_eq
    have hdiag_self : (shadowChannel μ U (matUnit p p)) p p = 1 - ((D : ℂ) - 1) * (c_o : ℂ) := by
      have htr : (shadowChannel μ U (matUnit p p)).trace = 1 := by
        rw [trace_shadowChannel μ U hU]
        simp only [Matrix.trace, Matrix.diag, matUnit, Matrix.of_apply, and_self]
        rw [Finset.sum_eq_single p]
        · simp
        · intro x _ hx; simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsum : (shadowChannel μ U (matUnit p p)).trace =
          (shadowChannel μ U (matUnit p p)) p p +
            ∑ q ∈ Finset.univ.erase p, (shadowChannel μ U (matUnit p p)) q q := by
        simp only [Matrix.trace, Matrix.diag]
        exact (Finset.add_sum_erase Finset.univ (fun q => shadowChannel μ U (matUnit p p) q q)
          (Finset.mem_univ p)).symm
      have herase : (∑ q ∈ Finset.univ.erase p, (shadowChannel μ U (matUnit p p)) q q) =
          ((D : ℂ) - 1) * (c_o : ℂ) := by
        have hc : (∑ q ∈ Finset.univ.erase p, (shadowChannel μ U (matUnit p p)) q q) =
            ∑ _q ∈ Finset.univ.erase p, (c_o : ℂ) :=
          Finset.sum_congr rfl fun q hq => hdiag_off q (Finset.mem_erase.mp hq).1
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      rw [hsum, herase] at htr
      linear_combination htr
    -- Compare entrywise with twoRateChannel c_o c_d (matUnit p p)
    have htr_u : (matUnit p p).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, matUnit, Matrix.of_apply, and_self]
      rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hD0C : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hip : i = p
      · subst hip
        rw [hdiag_self]
        simp only [twoRateChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          scalarPart, offDiagPart_apply, tracelessDiagPart, diagPart_apply, Matrix.sub_apply,
          Matrix.one_apply_eq, htr_u, mul_one]
        simp only [matUnit, Matrix.of_apply, and_self, ite_true, mul_zero, add_zero]
        have hcdC : (c_d : ℂ) = 1 - (D : ℂ) * (c_o : ℂ) := by
          dsimp only [c_d]; push_cast; rfl
        rw [hcdC]
        field_simp [hD0C]
        ring
      · rw [hdiag_off i hip]
        simp only [twoRateChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          scalarPart, offDiagPart_apply, tracelessDiagPart, diagPart_apply, Matrix.sub_apply,
          Matrix.one_apply_eq, htr_u, mul_one]
        simp only [matUnit, Matrix.of_apply, hip, and_self, ite_false, ite_true, mul_zero,
          add_zero, zero_sub]
        have hcdC : (c_d : ℂ) = 1 - (D : ℂ) * (c_o : ℂ) := by
          dsimp only [c_d]; push_cast; rfl
        rw [hcdC]
        field_simp [hD0C]
        ring
    · rw [hoff_zero i j hij]
      simp only [twoRateChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        scalarPart, offDiagPart_apply, tracelessDiagPart, diagPart_apply, Matrix.sub_apply,
        Matrix.one_apply_ne hij, matUnit, Matrix.of_apply, ite_eq_right hij]
      have hnot : ¬(i = p ∧ j = p) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hnot]
  -- Step 3: Full linearity over matrix units gives M(ρ) = twoRateChannel c_o c_d ρ
  have hchan : ∀ ρ : Operator D, shadowChannel μ U ρ = twoRateChannel c_o c_d ρ := by
    intro ρ
    conv_lhs => rw [matrix_eq_sum_matUnit ρ]
    conv_rhs => rw [matrix_eq_sum_matUnit ρ]
    have hlinM (f : Fin D → Operator D) :
        shadowChannel μ U (∑ x : Fin D, f x) = ∑ x : Fin D, shadowChannel μ U (f x) := by
      have h : ∀ s : Finset (Fin D),
          shadowChannel μ U (∑ x ∈ s, f x) = ∑ x ∈ s, shadowChannel μ U (f x) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · simp [shadowChannel]
        · intro x s hx ih; rw [Finset.sum_insert hx, Finset.sum_insert hx, shadowChannel_add, ih]
      exact h Finset.univ
    have hlinT (f : Fin D → Operator D) :
        twoRateChannel c_o c_d (∑ x : Fin D, f x) = ∑ x : Fin D, twoRateChannel c_o c_d (f x) :=
      map_sum (twoRateLinearMap c_o c_d) f Finset.univ
    rw [hlinM, hlinT]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hlinM, hlinT]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [shadowChannel_smul, twoRateChannel_smul]
    congr 1
    by_cases hpq : p = q
    · subst hpq; exact hdiag_unit p
    · rw [hoff_diag p q hpq]
      -- twoRateChannel c_o c_d (matUnit p q) = c_o • matUnit p q
      have htr0 : (matUnit p q).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag, matUnit, Matrix.of_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hnot : ¬(x = p ∧ x = q) := fun ⟨h1, h2⟩ => hpq (h1.symm.trans h2)
        simp [hnot]
      ext i j
      simp only [twoRateChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        scalarPart, offDiagPart_apply, tracelessDiagPart, diagPart_apply, htr0,
        zero_div, zero_smul, sub_zero, zero_add]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬(i = p ∧ i = q) := fun ⟨h1, h2⟩ => hpq (h1.symm.trans h2)
        simp [matUnit, hnot]
      · simp [hij]
  -- Step 4: Nonnegativity, universal sum c_d + D c_o = 1, and fourth-moment identity
  have hco_nn : 0 ≤ c_o := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) ?_
    exact Finset.sum_nonneg fun b _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  -- Compute ensembleDiagFourthMoment μ U a for every a : Fin D
  have hfourth (a : Fin D) :
      ensembleDiagFourthMoment μ U a = 1 - ((D : ℝ) - 1) * c_o := by
    have hsum := sum_ensembleOffDiagOverlap_eq_one μ U hU a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ensembleOffDiagOverlap_self] at hsum
    have herase : (∑ q ∈ Finset.univ.erase a, ensembleOffDiagOverlap μ U a q) =
        ((D : ℝ) - 1) * c_o := by
      have hq (q : Fin D) (hqa : q ≠ a) : ensembleOffDiagOverlap μ U a q = c_o := by
        have h := congrFun (congrFun (hoff_diag a q hqa.symm) a) q
        rw [shadowChannel_matUnit_entry] at h
        have hre := congrArg Complex.re h
        simpa [matUnit] using hre
      have hc : (∑ q ∈ Finset.univ.erase a, ensembleOffDiagOverlap μ U a q) =
          ∑ _q ∈ Finset.univ.erase a, c_o :=
        Finset.sum_congr rfl fun q hqmem => hq q (Finset.mem_erase.mp hqmem).1
      rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
    linarith
  -- Cauchy-Schwarz: ∑_b |U_{b,a}|^4 ≥ 1/D, so ensembleDiagFourthMoment μ U a0 ≥ 1/D ⇒ c_d ≥ 0!
  have hfourth_ge : 1 / (D : ℝ) ≤ ensembleDiagFourthMoment μ U a0 := by
    have hcol (i : ι) : (∑ b : Fin D, Complex.normSq (U i b a0)) = 1 := by
      have h1 := congrFun (congrFun (hU i).2 a0) a0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have h2 : (∑ b : Fin D, (Complex.normSq (U i b a0) : ℂ)) = 1 := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simpa using congrArg Complex.re h2
    have hcs (i : ι) : 1 / (D : ℝ) ≤ ∑ b : Fin D, (Complex.normSq (U i b a0)) ^ 2 := by
      -- Direct Cauchy-Schwarz: 0 ≤ ∑_b (f b - 1/D)² = ∑_b (f b)² - 2/D + 1/D = ∑_b (f b)² - 1/D
      have hnn : 0 ≤ ∑ b : Fin D, (Complex.normSq (U i b a0) - 1 / (D : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun b _ => sq_nonneg _
      have hexp :
          (∑ b : Fin D, (Complex.normSq (U i b a0) - 1 / (D : ℝ)) ^ 2) =
          (∑ b : Fin D, (Complex.normSq (U i b a0)) ^ 2) - 1 / (D : ℝ) := by
        have hterm (b : Fin D) :
            (Complex.normSq (U i b a0) - 1 / (D : ℝ)) ^ 2 =
            (Complex.normSq (U i b a0)) ^ 2 - (2 / (D : ℝ)) * Complex.normSq (U i b a0) +
              (1 / (D : ℝ)) ^ 2 := by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol i,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hD0]
        ring
      linarith
    calc
      1 / (D : ℝ) = (∑ i : ι, μ.prob i) * (1 / (D : ℝ)) := by rw [μ.sum_one, one_mul]
      _ = ∑ i : ι, μ.prob i * (1 / (D : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : ι, μ.prob i * ∑ b : Fin D, (Complex.normSq (U i b a0)) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcs i) (μ.nonneg i)
  have hcd_nn : 0 ≤ c_d := by
    have h4 := hfourth a0
    have hle : 1 / (D : ℝ) ≤ 1 - ((D : ℝ) - 1) * c_o := h4 ▸ hfourth_ge
    have hmul := (div_le_iff₀ (by linarith : (0 : ℝ) < (D : ℝ))).mp hle
    -- 1 ≤ D - D(D-1) c_o ⇒ D(D-1) c_o ≤ D - 1 ⇒ D c_o ≤ 1
    have hstep : (D : ℝ) * c_o ≤ 1 := by nlinarith
    linarith [show c_d = 1 - (D : ℝ) * c_o from rfl]
  refine ⟨hchan, hco_nn, hcd_nn, by ring, by ring, ?_, ?_, ?_, ?_⟩
  · -- c_d = 1/(D+1) + D * lam
    dsimp only [c_d, lam]
    field_simp [hD1]
    ring
  · -- -(1/(D*(D+1))) ≤ lam
    dsimp only [lam]
    have hle : c_o ≤ 1 / (D : ℝ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < (D : ℝ))]
      linarith [show c_d = 1 - (D : ℝ) * c_o from rfl]
    have hdiff : -(1 / ((D : ℝ) * ((D : ℝ) + 1))) = 1 / ((D : ℝ) + 1) - 1 / (D : ℝ) := by
      field_simp [hD0, hD1]; ring
    linarith
  · -- lam ≤ 1/(D+1)
    dsimp only [lam]; linarith
  · intro a
    rw [hfourth a]
    dsimp only [lam]
    field_simp [hD1]
    ring

/-! ## Section 4: Appendix A Exact Finite-`D` `S₄` Weingarten Derivation (Eqs. (A1)–(A6)) -/

/-- The five conjugacy classes (cycle types) of the symmetric group `S₄`. -/
inductive CycleClass4 where
  | id       -- (1, 1, 1, 1) : 4 cycles
  | trans    -- (2, 1, 1)    : 3 cycles
  | dblTrans -- (2, 2)       : 2 cycles
  | threeCyc -- (3, 1)       : 2 cycles
  | fourCyc  -- (4)          : 1 cycle
  deriving DecidableEq, Repr

/-- Cycle-type classifier for `π ∈ S₄` using fixed-point and 2-cycle counts. -/
def cycleClass4 (π : Equiv.Perm (Fin 4)) : CycleClass4 :=
  let fix := (Finset.univ.filter fun x : Fin 4 => π x = x).card
  let two := (Finset.univ.filter fun x : Fin 4 => π x ≠ x ∧ π (π x) = x).card
  if fix = 4 then .id
  else if fix = 2 then .trans
  else if two = 4 then .dblTrans
  else if fix = 1 then .threeCyc
  else .fourCyc

/-- Number of disjoint cycles of `π ∈ S₄`. -/
def cycleCount4 (π : Equiv.Perm (Fin 4)) : ℕ :=
  match cycleClass4 π with
  | .id       => 4
  | .trans    => 3
  | .dblTrans => 2
  | .threeCyc => 2
  | .fourCyc  => 1

/-- Exact `S₄` Weingarten class function `Wg_D(π)` (Collins–Śniady / Appendix A Eq. (A2)). -/
def wg4 (D : ℂ) (π : Equiv.Perm (Fin 4)) : ℂ :=
  let denom := D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9)
  match cycleClass4 π with
  | .id       => (D ^ 4 - 8 * D ^ 2 + 6) / denom
  | .trans    => (-D ^ 3 + 4 * D) / denom
  | .dblTrans => (D ^ 2 + 6) / denom
  | .threeCyc => (2 * D ^ 2 - 3) / denom
  | .fourCyc  => (-5 * D) / denom

/-- Finite enumeration of the 5 `S₄` conjugacy classes. -/
instance : Fintype CycleClass4 where
  elems := {.id, .trans, .dblTrans, .threeCyc, .fourCyc}
  complete c := by cases c <;> simp

/-- Explicit value of `wg4 D` on each of the 5 conjugacy classes. -/
def wg4Val (D : ℂ) : CycleClass4 → ℂ
  | .id       => (D ^ 4 - 8 * D ^ 2 + 6) / (D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9))
  | .trans    => (-D ^ 3 + 4 * D) / (D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9))
  | .dblTrans => (D ^ 2 + 6) / (D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9))
  | .threeCyc => (2 * D ^ 2 - 3) / (D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9))
  | .fourCyc  => (-5 * D) / (D ^ 2 * (D ^ 2 - 1) * (D ^ 2 - 4) * (D ^ 2 - 9))

private theorem wg4_eq_wg4Val (D : ℂ) (π : Equiv.Perm (Fin 4)) :
    wg4 D π = wg4Val D (cycleClass4 π) := by
  unfold wg4 wg4Val
  cases cycleClass4 π <;> rfl

/-- Exact `S₄` Gram matrix entry `G_D(σ, τ) = D^{cycles(σ⁻¹ τ)}`. -/
def gram4 (D : ℂ) (σ τ : Equiv.Perm (Fin 4)) : ℂ :=
  D ^ (cycleCount4 (σ⁻¹ * τ))

private theorem sum_cycleClass4 {α : Type*} [AddCommMonoid α] (f : CycleClass4 → α) :
    (∑ c : CycleClass4, f c) = f .id + f .trans + f .dblTrans + f .threeCyc + f .fourCyc := by
  change ({CycleClass4.id, .trans, .dblTrans, .threeCyc, .fourCyc} : Finset CycleClass4).sum f = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  abel

private theorem cycleClass4_conj (h x : Equiv.Perm (Fin 4)) :
    cycleClass4 (h * x * h⁻¹) = cycleClass4 x := by
  have hfix :
      (Finset.univ.filter fun a : Fin 4 => (h * x * h⁻¹) a = a).card =
      (Finset.univ.filter fun a : Fin 4 => x a = a).card := by
    refine Finset.card_bij (fun a _ => h⁻¹ a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : h (x (h⁻¹ a)) = a := ha.2
      exact h.injective (h1.trans (by simp))
    · intro a₁ _ a₂ _ heq; exact h⁻¹.injective heq
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨h b, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change h (x (h⁻¹ (h b))) = h b
      simp [hb.2]
  have htwo :
      (Finset.univ.filter fun a : Fin 4 =>
        (h * x * h⁻¹) a ≠ a ∧ (h * x * h⁻¹) ((h * x * h⁻¹) a) = a).card =
      (Finset.univ.filter fun a : Fin 4 => x a ≠ a ∧ x (x a) = a).card := by
    refine Finset.card_bij (fun a _ => h⁻¹ a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro heq
        apply ha.2.1
        change h (x (h⁻¹ a)) = a
        rw [heq]; simp
      · have h2 : h (x (h⁻¹ (h (x (h⁻¹ a))))) = a := ha.2.2
        have hinv_self : h⁻¹ (h (x (h⁻¹ a))) = x (h⁻¹ a) := Equiv.symm_apply_apply h _
        rw [hinv_self] at h2
        exact h.injective (h2.trans (by simp))
    · intro a₁ _ a₂ _ heq; exact h⁻¹.injective heq
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨h b, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro heq
        apply hb.2.1
        change h (x (h⁻¹ (h b))) = h b at heq
        have hinv_self : h⁻¹ (h b) = b := Equiv.symm_apply_apply h b
        rw [hinv_self] at heq
        exact h.injective heq
      · change h (x (h⁻¹ (h (x (h⁻¹ (h b)))))) = h b
        simp [hb.2.2]
  unfold cycleClass4
  rw [hfix, htwo]

private theorem cycleCount4_conj (h x : Equiv.Perm (Fin 4)) :
    cycleCount4 (h * x * h⁻¹) = cycleCount4 x := by
  simp [cycleCount4, cycleClass4_conj]

private theorem wg4_conj (D : ℂ) (h x : Equiv.Perm (Fin 4)) :
    wg4 D (h * x * h⁻¹) = wg4 D x := by
  simp [wg4, cycleClass4_conj]

private def repId : Equiv.Perm (Fin 4) := 1
private def repTrans : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def repDblTrans : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def repThreeCyc : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
private def repFourCyc : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private theorem exists_conj_rep (g : Equiv.Perm (Fin 4)) :
    ∃ h : Equiv.Perm (Fin 4),
      h * g * h⁻¹ = repId ∨ h * g * h⁻¹ = repTrans ∨ h * g * h⁻¹ = repDblTrans ∨
      h * g * h⁻¹ = repThreeCyc ∨ h * g * h⁻¹ = repFourCyc := by
  decide +revert

private def gramWgCount (g : Equiv.Perm (Fin 4)) (k : Fin 5) (c : CycleClass4) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
    cycleCount4 π = k.1 ∧ cycleClass4 (π⁻¹ * g) = c).card

private theorem sum_gram_wg4_eq_counted (D : ℂ) (g : Equiv.Perm (Fin 4)) :
    (∑ π : Equiv.Perm (Fin 4), D ^ cycleCount4 π * wg4 D (π⁻¹ * g)) =
      ∑ k : Fin 5, ∑ c : CycleClass4, (gramWgCount g k c : ℂ) * (D ^ k.1 * wg4Val D c) := by
  have hlt : ∀ π : Equiv.Perm (Fin 4), cycleCount4 π < 5 := by decide
  have hprod :
      (∑ k : Fin 5, ∑ c : CycleClass4, (gramWgCount g k c : ℂ) * (D ^ k.1 * wg4Val D c)) =
      ∑ p : Fin 5 × CycleClass4, (gramWgCount g p.1 p.2 : ℂ) * (D ^ p.1.1 * wg4Val D p.2) :=
    (Fintype.sum_prod_type
      (fun p : Fin 5 × CycleClass4 => (gramWgCount g p.1 p.2 : ℂ) * (D ^ p.1.1 * wg4Val D p.2))).symm
  rw [hprod]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
    (t := (Finset.univ : Finset (Fin 5 × CycleClass4)))
    (g := fun π => (⟨cycleCount4 π, hlt π⟩, cycleClass4 (π⁻¹ * g)))
    (fun _ _ => Finset.mem_univ _)
    (fun π => D ^ cycleCount4 π * wg4 D (π⁻¹ * g))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun ⟨k, c⟩ _ => ?_
  have hcongr :
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) =>
          (⟨cycleCount4 π, hlt π⟩, cycleClass4 (π⁻¹ * g)) = (k, c)),
        D ^ cycleCount4 π * wg4 D (π⁻¹ * g)) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) =>
          cycleCount4 π = k.1 ∧ cycleClass4 (π⁻¹ * g) = c),
        (D ^ k.1 * wg4Val D c) := by
    refine Finset.sum_congr ?_ fun π hπ => ?_
    · ext π; simp [Prod.mk.injEq, Fin.ext_iff]
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
      rw [h1, wg4_eq_wg4Val, h2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem fin5_val_three : ((3 : Fin 5) : ℕ) = 3 := rfl
private theorem fin5_val_four : ((4 : Fin 5) : ℕ) = 4 := rfl

private theorem gram_wg4_repId (D : ℂ) (hD0 : D ≠ 0) (hD1 : D ^ 2 - 1 ≠ 0)
    (hD4 : D ^ 2 - 4 ≠ 0) (hD9 : D ^ 2 - 9 ≠ 0) :
    (∑ π : Equiv.Perm (Fin 4), D ^ cycleCount4 π * wg4 D (π⁻¹ * repId)) = 1 := by
  rw [sum_gram_wg4_eq_counted]
  have hcard : ∀ (k : Fin 5) (c : CycleClass4),
      gramWgCount repId k c =
        match k.1, c with
        | 4, .id       => 1
        | 3, .trans    => 6
        | 2, .dblTrans => 3
        | 2, .threeCyc => 8
        | 1, .fourCyc  => 6
        | _, _         => 0 := by decide
  simp_rw [hcard, Fin.sum_univ_five, sum_cycleClass4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three, fin5_val_four, wg4Val,
    Nat.cast_zero, zero_mul, add_zero, zero_add]
  field_simp [hD0, hD1, hD4, hD9]
  ring

private theorem gram_wg4_rep_zero (D : ℂ) (hD0 : D ≠ 0) (hD1 : D ^ 2 - 1 ≠ 0)
    (hD4 : D ^ 2 - 4 ≠ 0) (hD9 : D ^ 2 - 9 ≠ 0)
    (g : Equiv.Perm (Fin 4))
    (hg : g = repTrans ∨ g = repDblTrans ∨ g = repThreeCyc ∨ g = repFourCyc) :
    (∑ π : Equiv.Perm (Fin 4), D ^ cycleCount4 π * wg4 D (π⁻¹ * g)) = 0 := by
  rcases hg with rfl | rfl | rfl | rfl
  · rw [sum_gram_wg4_eq_counted]
    have hcard : ∀ (k : Fin 5) (c : CycleClass4),
        gramWgCount repTrans k c =
          match k.1, c with
          | 4, .trans    => 1
          | 3, .id       => 1
          | 3, .dblTrans => 1
          | 3, .threeCyc => 4
          | 2, .trans    => 5
          | 2, .fourCyc  => 6
          | 1, .dblTrans => 2
          | 1, .threeCyc => 4
          | _, _         => 0 := by decide
    simp_rw [hcard, Fin.sum_univ_five, sum_cycleClass4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three, fin5_val_four, wg4Val,
      Nat.cast_zero, zero_mul, add_zero, zero_add]
    field_simp [hD0, hD1, hD4, hD9]; ring
  · rw [sum_gram_wg4_eq_counted]
    have hcard : ∀ (k : Fin 5) (c : CycleClass4),
        gramWgCount repDblTrans k c =
          match k.1, c with
          | 4, .dblTrans => 1
          | 3, .trans    => 2
          | 3, .fourCyc  => 4
          | 2, .id       => 1
          | 2, .dblTrans => 2
          | 2, .threeCyc => 8
          | 1, .trans    => 4
          | 1, .fourCyc  => 2
          | _, _         => 0 := by decide
    simp_rw [hcard, Fin.sum_univ_five, sum_cycleClass4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three, fin5_val_four, wg4Val,
      Nat.cast_zero, zero_mul, add_zero, zero_add]
    field_simp [hD0, hD1, hD4, hD9]; ring
  · rw [sum_gram_wg4_eq_counted]
    have hcard : ∀ (k : Fin 5) (c : CycleClass4),
        gramWgCount repThreeCyc k c =
          match k.1, c with
          | 4, .threeCyc => 1
          | 3, .trans    => 3
          | 3, .fourCyc  => 3
          | 2, .id       => 1
          | 2, .dblTrans => 3
          | 2, .threeCyc => 7
          | 1, .trans    => 3
          | 1, .fourCyc  => 3
          | _, _         => 0 := by decide
    simp_rw [hcard, Fin.sum_univ_five, sum_cycleClass4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three, fin5_val_four, wg4Val,
      Nat.cast_zero, zero_mul, add_zero, zero_add]
    field_simp [hD0, hD1, hD4, hD9]; ring
  · rw [sum_gram_wg4_eq_counted]
    have hcard : ∀ (k : Fin 5) (c : CycleClass4),
        gramWgCount repFourCyc k c =
          match k.1, c with
          | 4, .fourCyc  => 1
          | 3, .dblTrans => 2
          | 3, .threeCyc => 4
          | 2, .trans    => 6
          | 2, .fourCyc  => 5
          | 1, .id       => 1
          | 1, .dblTrans => 1
          | 1, .threeCyc => 4
          | _, _         => 0 := by decide
    simp_rw [hcard, Fin.sum_univ_five, sum_cycleClass4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three, fin5_val_four, wg4Val,
      Nat.cast_zero, zero_mul, add_zero, zero_add]
    field_simp [hD0, hD1, hD4, hD9]; ring

/-- Appendix A exact `S₄` Weingarten inversion theorem: for all `D ≠ 0, ±1, ±2, ±3` and all
`σ, τ ∈ S₄`, `∑_{π ∈ S₄} G_D(σ, π) · Wg_D(π⁻¹ τ) = δ_{σ, τ}`. -/
theorem gram4_mul_wg4_eq_delta (D : ℂ) (hD0 : D ≠ 0) (hD1 : D ^ 2 - 1 ≠ 0)
    (hD4 : D ^ 2 - 4 ≠ 0) (hD9 : D ^ 2 - 9 ≠ 0) (σ τ : Equiv.Perm (Fin 4)) :
    (∑ π : Equiv.Perm (Fin 4), gram4 D σ π * wg4 D (π⁻¹ * τ)) = if σ = τ then 1 else 0 := by
  -- Reindex π' = σ⁻¹ * π so the sum depends only on g = σ⁻¹ * τ
  set g : Equiv.Perm (Fin 4) := σ⁻¹ * τ
  have hreindex :
      (∑ π : Equiv.Perm (Fin 4), gram4 D σ π * wg4 D (π⁻¹ * τ)) =
        ∑ π' : Equiv.Perm (Fin 4), D ^ cycleCount4 π' * wg4 D (π'⁻¹ * g) := by
    refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun π => ?_
    change gram4 D σ π * wg4 D (π⁻¹ * τ) =
      D ^ cycleCount4 (σ⁻¹ * π) * wg4 D ((σ⁻¹ * π)⁻¹ * (σ⁻¹ * τ))
    have hmul : (σ⁻¹ * π)⁻¹ * (σ⁻¹ * τ) = π⁻¹ * τ := by group
    rw [hmul]; rfl
  rw [hreindex]
  rcases exists_conj_rep g with ⟨h, hrep⟩
  have hconj :
      (∑ π' : Equiv.Perm (Fin 4), D ^ cycleCount4 π' * wg4 D (π'⁻¹ * g)) =
        ∑ π'' : Equiv.Perm (Fin 4), D ^ cycleCount4 π'' * wg4 D (π''⁻¹ * (h * g * h⁻¹)) := by
    refine Fintype.sum_equiv
      { toFun := fun x => h * x * h⁻¹
        invFun := fun x => h⁻¹ * x * h
        left_inv := fun x => by group
        right_inv := fun x => by group } _ _ fun x => ?_
    change D ^ cycleCount4 x * wg4 D (x⁻¹ * g) =
      D ^ cycleCount4 (h * x * h⁻¹) * wg4 D ((h * x * h⁻¹)⁻¹ * (h * g * h⁻¹))
    rw [cycleCount4_conj]
    have hmul : (h * x * h⁻¹)⁻¹ * (h * g * h⁻¹) = h * (x⁻¹ * g) * h⁻¹ := by group
    rw [hmul, wg4_conj]
  rw [hconj]
  by_cases hστ : σ = τ
  · subst hστ
    have hg1 : h * g * h⁻¹ = repId := by simp [g, repId]
    rw [ite_eq_left rfl, hg1]
    exact gram_wg4_repId D hD0 hD1 hD4 hD9
  · rw [ite_eq_right hστ]
    have hgne : h * g * h⁻¹ ≠ repId := by
      intro heq
      have hg1 : g = 1 := by
        calc
          g = h⁻¹ * (h * g * h⁻¹) * h := by group
          _ = h⁻¹ * 1 * h := by rw [heq]; rfl
          _ = 1 := by group
      exact hστ (inv_mul_eq_one.mp hg1)
    rcases hrep with hr | hr
    · exact absurd hr hgne
    · exact gram_wg4_rep_zero D hD0 hD1 hD4 hD9 (h * g * h⁻¹) hr

/-- The 4-element off-diagonal permutation set `B₄ = {σ ∈ S₄ | σ({0,1}) = {2,3}, σ({2,3}) = {0,1}}`
arising from `r = (b, b, 0, 0), r' = (0, 0, b, b)` (`b ≠ 0`) in Eq. (A2). -/
def offDiagRowPerms4 : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
    2 ≤ (σ 0).1 ∧ 2 ≤ (σ 1).1 ∧ (σ 2).1 < 2 ∧ (σ 3).1 < 2

/-- The 8 spectral power-sum monomials generated by `τ ∈ S₄` with exponents `(+1, +1, -1, -1)`. -/
inductive SpecMon4 where
  | d1       -- D
  | d2       -- D²
  | s1s1c    -- S₁ S₁*
  | ds1s1c   -- D S₁ S₁*
  | s1sqS1csq -- S₁² (S₁*)²
  | s1sqS2c  -- S₁² S₂*
  | s1csqS2  -- (S₁*)² S₂
  | s2s2c    -- S₂ S₂*
  deriving DecidableEq, Repr

instance : Fintype SpecMon4 where
  elems := {.d1, .d2, .s1s1c, .ds1s1c, .s1sqS1csq, .s1sqS2c, .s1csqS2, .s2s2c}
  complete m := by cases m <;> simp

/-- Classify the spectral power-sum monomial of `τ ∈ S₄` under weights `(+1, +1, -1, -1)` on
positions `(0, 1, 2, 3)`. -/
def specMon4 (τ : Equiv.Perm (Fin 4)) : SpecMon4 :=
  match cycleClass4 τ with
  | .id       => .s1sqS1csq
  | .fourCyc  => .d1
  | .threeCyc => .s1s1c
  | .dblTrans => if τ 0 = 1 then .s2s2c else .d2
  | .trans    =>
      if τ 0 = 1 then .s1csqS2
      else if τ 2 = 3 then .s1sqS2c
      else .ds1s1c

/-- Evaluate each `SpecMon4` monomial at `(D, S₁, S₁*, S₂, S₂*)`. -/
def evalSpecMon4 (D S1 S1c S2 S2c : ℂ) : SpecMon4 → ℂ
  | .d1        => D
  | .d2        => D ^ 2
  | .s1s1c     => S1 * S1c
  | .ds1s1c    => D * S1 * S1c
  | .s1sqS1csq => S1 ^ 2 * S1c ^ 2
  | .s1sqS2c   => S1 ^ 2 * S2c
  | .s1csqS2   => S1c ^ 2 * S2
  | .s2s2c     => S2 * S2c

/-- Exact tensor-index contraction `P_Λ(τ) = ∑_{c : Fin 4 → Fin D, c ∘ τ = c} z_{c 0} z_{c 1} z_{c 2}* z_{c 3}*`
for any unitary diagonal spectrum `z : Fin D → ℂ` (`z_n z_n* = 1`). -/
def spectralTensorSum {D : ℕ} (z : Fin D → ℂ) (τ : Equiv.Perm (Fin 4)) : ℂ :=
  ∑ c : Fin 4 → Fin D,
    if (∀ k : Fin 4, c (τ k) = c k) then
      z (c 0) * z (c 1) * star (z (c 2)) * star (z (c 3))
    else 0

/-- Orbit-equivalence test on `Fin 4` for `τ ∈ S₄`. -/
private def sameOrb4 (τ : Equiv.Perm (Fin 4)) (i j : Fin 4) : Bool :=
  (i == j) || (τ i == j) || (τ (τ i) == j) || (τ (τ (τ i)) == j)

private theorem fixed_iff_sameOrb4 {D : ℕ} (τ : Equiv.Perm (Fin 4)) (c : Fin 4 → Fin D) :
    (∀ k : Fin 4, c (τ k) = c k) ↔ (∀ i j : Fin 4, sameOrb4 τ i j = true → c i = c j) := by
  constructor
  · intro h i j hij
    have hstep : ∀ x : Fin 4, c (τ x) = c x := h
    have h2 : c (τ (τ i)) = c i := (hstep (τ i)).trans (hstep i)
    have h3 : c (τ (τ (τ i))) = c i := (hstep (τ (τ i))).trans h2
    simp only [sameOrb4, Bool.or_eq_true, beq_iff_eq] at hij
    rcases hij with ((rfl | rfl) | rfl) | rfl
    · rfl
    · exact (hstep i).symm
    · exact h2.symm
    · exact h3.symm
  · intro h k
    have hmem : sameOrb4 τ k (τ k) = true := by
      simp [sameOrb4]
    exact (h k (τ k) hmem).symm

/-- The 15 orbit partitions of `S₄`, classified together with `specMon4`. -/
private inductive OrbitPart4 where
  | id | all4
  | fix0 | fix1 | fix2 | fix3
  | p01_23 | p02_13 | p03_12
  | p01 | p23 | p02 | p03 | p12 | p13
  deriving DecidableEq

private def orbitPart4 (τ : Equiv.Perm (Fin 4)) : OrbitPart4 :=
  match cycleClass4 τ with
  | .id => .id
  | .fourCyc => .all4
  | .threeCyc =>
      if τ 0 = 0 then .fix0 else if τ 1 = 1 then .fix1 else if τ 2 = 2 then .fix2 else .fix3
  | .dblTrans =>
      if τ 0 = 1 then .p01_23 else if τ 0 = 2 then .p02_13 else .p03_12
  | .trans =>
      if τ 0 = 1 then .p01
      else if τ 2 = 3 then .p23
      else if τ 0 = 2 then .p02
      else if τ 0 = 3 then .p03
      else if τ 1 = 2 then .p12
      else .p13

private def orbitPartPred (p : OrbitPart4) (i j : Fin 4) : Bool :=
  match p with
  | .id     => i == j
  | .all4   => true
  | .fix0   => (i == j) || (i != 0 && j != 0)
  | .fix1   => (i == j) || (i != 1 && j != 1)
  | .fix2   => (i == j) || (i != 2 && j != 2)
  | .fix3   => (i == j) || (i != 3 && j != 3)
  | .p01_23 => (i == j) || (i == 0 && j == 1) || (i == 1 && j == 0) ||
                (i == 2 && j == 3) || (i == 3 && j == 2)
  | .p02_13 => (i == j) || (i == 0 && j == 2) || (i == 2 && j == 0) ||
                (i == 1 && j == 3) || (i == 3 && j == 1)
  | .p03_12 => (i == j) || (i == 0 && j == 3) || (i == 3 && j == 0) ||
                (i == 1 && j == 2) || (i == 2 && j == 1)
  | .p01    => (i == j) || (i == 0 && j == 1) || (i == 1 && j == 0)
  | .p23    => (i == j) || (i == 2 && j == 3) || (i == 3 && j == 2)
  | .p02    => (i == j) || (i == 0 && j == 2) || (i == 2 && j == 0)
  | .p03    => (i == j) || (i == 0 && j == 3) || (i == 3 && j == 0)
  | .p12    => (i == j) || (i == 1 && j == 2) || (i == 2 && j == 1)
  | .p13    => (i == j) || (i == 1 && j == 3) || (i == 3 && j == 1)

private def orbitPartMon : OrbitPart4 → SpecMon4
  | .id => .s1sqS1csq | .all4 => .d1
  | .fix0 | .fix1 | .fix2 | .fix3 => .s1s1c
  | .p01_23 => .s2s2c | .p02_13 | .p03_12 => .d2
  | .p01 => .s1csqS2 | .p23 => .s1sqS2c
  | .p02 | .p03 | .p12 | .p13 => .ds1s1c

private theorem sameOrb4_eq_orbitPartPred (τ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    sameOrb4 τ i j = orbitPartPred (orbitPart4 τ) i j := by
  decide +revert

private theorem specMon4_eq_orbitPartMon (τ : Equiv.Perm (Fin 4)) :
    specMon4 τ = orbitPartMon (orbitPart4 τ) := by
  decide +revert

/-- Helper tuple builder `Fin 4 → Fin D` with definitional evaluation on `0, 1, 2, 3`. -/
private def mk4 {D : ℕ} (a b c d : Fin D) : Fin 4 → Fin D
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Exact evaluation of `spectralTensorSum z τ` into the 8 spectral power-sum monomials for every
unitary diagonal spectrum `z : Fin D → ℂ` (`∀ n, z n * star (z n) = 1`) and every `τ ∈ S₄`. -/
theorem spectralTensorSum_eq_evalSpecMon4 {D : ℕ} (z : Fin D → ℂ)
    (hz : ∀ n : Fin D, z n * star (z n) = 1) (τ : Equiv.Perm (Fin 4)) :
    spectralTensorSum z τ =
      evalSpecMon4 (D : ℂ) (∑ n, z n) (∑ n, star (z n)) (∑ n, z n ^ 2) (∑ n, star (z n) ^ 2)
        (specMon4 τ) := by
  have h4 : ∀ f : (Fin 4 → Fin D) → ℂ,
      (∑ c : Fin 4 → Fin D, f c) =
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ d : Fin D, f (mk4 a b c d) := by
    intro f
    let e : (Fin D × Fin D × Fin D × Fin D) ≃ (Fin 4 → Fin D) :=
      { toFun := fun ⟨a, b, c, d⟩ => mk4 a b c d
        invFun := fun g => (g 0, g 1, g 2, g 3)
        left_inv := fun ⟨a, b, c, d⟩ => rfl
        right_inv := fun g => by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    rfl
  unfold spectralTensorSum
  have hpred : ∀ c : Fin 4 → Fin D,
      (∀ k : Fin 4, c (τ k) = c k) ↔
        (∀ i j : Fin 4, orbitPartPred (orbitPart4 τ) i j = true → c i = c j) := fun c => by
    rw [fixed_iff_sameOrb4]
    simp_rw [sameOrb4_eq_orbitPartPred]
  simp_rw [hpred, specMon4_eq_orbitPartMon]
  rw [h4]
  have hsum1 : (∑ _n : Fin D, (1 : ℂ)) = (D : ℂ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- Simplify each of the 15 orbit partition cases cleanly using definitional mk4 evaluation
  cases hpart : orbitPart4 τ
  · -- id: all 4 free
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .id i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ True := by
      simp [orbitPartPred]
    simp_rw [hiff, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4, sq, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · -- all4: b = a ∧ c = a ∧ d = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .all4 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (b = a ∧ c = a ∧ d = a) := by
      constructor
      · intro h; exact ⟨(h 0 1 rfl).symm, (h 0 2 rfl).symm, (h 0 3 rfl).symm⟩
      · rintro ⟨rfl, rfl, rfl⟩ i j _; fin_cases i <;> fin_cases j <;> rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a : Fin D) : z a * z a * star (z a) * star (z a) = 1 := by
      calc
        z a * z a * star (z a) * star (z a) = (z a * star (z a)) * (z a * star (z a)) := by ring
        _ = 1 := by rw [hz a, mul_one]
    simp_rw [ht, hsum1]
  · -- fix0: c = b ∧ d = b
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .fix0 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (c = b ∧ d = b) := by
      constructor
      · intro h; exact ⟨(h 1 2 rfl).symm, (h 1 3 rfl).symm⟩
      · rintro ⟨rfl, rfl⟩ i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b : Fin D) : z a * z b * star (z b) * star (z b) = z a * star (z b) := by
      calc
        z a * z b * star (z b) * star (z b) = z a * (z b * star (z b)) * star (z b) := by ring
        _ = z a * star (z b) := by rw [hz b]; ring
    simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
  · -- fix1: c = a ∧ d = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .fix1 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (c = a ∧ d = a) := by
      constructor
      · intro h; exact ⟨(h 0 2 rfl).symm, (h 0 3 rfl).symm⟩
      · rintro ⟨rfl, rfl⟩ i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b : Fin D) : z a * z b * star (z a) * star (z a) = star (z a) * z b := by
      calc
        z a * z b * star (z a) * star (z a) = (z a * star (z a)) * (star (z a) * z b) := by ring
        _ = star (z a) * z b := by rw [hz a, one_mul]
    simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · -- fix2: b = a ∧ d = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .fix2 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (b = a ∧ d = a) := by
      constructor
      · intro h; exact ⟨(h 0 1 rfl).symm, (h 0 3 rfl).symm⟩
      · rintro ⟨rfl, rfl⟩ i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a c : Fin D) : z a * z a * star (z c) * star (z a) = z a * star (z c) := by
      calc
        z a * z a * star (z c) * star (z a) = z a * (z a * star (z a)) * star (z c) := by ring
        _ = z a * star (z c) := by rw [hz a]; ring
    simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
  · -- fix3: b = a ∧ c = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .fix3 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (b = a ∧ c = a) := by
      constructor
      · intro h; exact ⟨(h 0 1 rfl).symm, (h 0 2 rfl).symm⟩
      · rintro ⟨rfl, rfl⟩ i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a d : Fin D) : z a * z a * star (z a) * star (z d) = z a * star (z d) := by
      calc
        z a * z a * star (z a) * star (z d) = z a * (z a * star (z a)) * star (z d) := by ring
        _ = z a * star (z d) := by rw [hz a]; ring
    simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
  · -- p01_23: b = a ∧ d = c
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p01_23 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (b = a ∧ d = c) := by
      constructor
      · intro h; exact ⟨(h 0 1 rfl).symm, (h 2 3 rfl).symm⟩
      · rintro ⟨rfl, rfl⟩ i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a c : Fin D) : z a * z a * star (z c) * star (z c) = z a ^ 2 * star (z c) ^ 2 := by ring
    simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
  · -- p02_13: c = a ∧ d = b
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p02_13 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (c = a ∧ d = b) := by
      constructor
      · intro h; exact ⟨(h 0 2 rfl).symm, (h 1 3 rfl).symm⟩
      · rintro ⟨rfl, rfl⟩ i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b : Fin D) : z a * z b * star (z a) * star (z b) = 1 := by
      calc
        z a * z b * star (z a) * star (z b) = (z a * star (z a)) * (z b * star (z b)) := by ring
        _ = 1 := by rw [hz a, hz b, mul_one]
    simp_rw [ht, hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  · -- p03_12: c = b ∧ d = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p03_12 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (c = b ∧ d = a) := by
      constructor
      · intro h; exact ⟨(h 1 2 rfl).symm, (h 0 3 rfl).symm⟩
      · rintro ⟨rfl, rfl⟩ i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b : Fin D) : z a * z b * star (z b) * star (z a) = 1 := by
      calc
        z a * z b * star (z b) * star (z a) = (z a * star (z a)) * (z b * star (z b)) := by ring
        _ = 1 := by rw [hz a, hz b, mul_one]
    simp_rw [ht, hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  · -- p01: b = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p01 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (b = a) := by
      constructor
      · intro h; exact (h 0 1 rfl).symm
      · rintro rfl i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a c d : Fin D) :
        z a * z a * star (z c) * star (z d) = z a ^ 2 * (star (z c) * star (z d)) := by ring
    simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · -- p23: d = c
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p23 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (d = c) := by
      constructor
      · intro h; exact (h 2 3 rfl).symm
      · rintro rfl i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b c : Fin D) :
        z a * z b * star (z c) * star (z c) = z a * (z b * star (z c) ^ 2) := by ring
    simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · -- p02: c = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p02 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (c = a) := by
      constructor
      · intro h; exact (h 0 2 rfl).symm
      · rintro rfl i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b d : Fin D) : z a * z b * star (z a) * star (z d) = z b * star (z d) := by
      calc
        z a * z b * star (z a) * star (z d) = (z a * star (z a)) * (z b * star (z d)) := by ring
        _ = z b * star (z d) := by rw [hz a, one_mul]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · -- p03: d = a
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p03 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (d = a) := by
      constructor
      · intro h; exact (h 0 3 rfl).symm
      · rintro rfl i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b c : Fin D) : z a * z b * star (z c) * star (z a) = z b * star (z c) := by
      calc
        z a * z b * star (z c) * star (z a) = (z a * star (z a)) * (z b * star (z c)) := by ring
        _ = z b * star (z c) := by rw [hz a, one_mul]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · -- p12: c = b
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p12 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (c = b) := by
      constructor
      · intro h; exact (h 1 2 rfl).symm
      · rintro rfl i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b d : Fin D) : z a * z b * star (z b) * star (z d) = z a * star (z d) := by
      calc
        z a * z b * star (z b) * star (z d) = (z b * star (z b)) * (z a * star (z d)) := by ring
        _ = z a * star (z d) := by rw [hz b, one_mul]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · -- p13: d = b
    have hiff (a b c d : Fin D) :
        (∀ i j : Fin 4, orbitPartPred .p13 i j = true →
          mk4 a b c d i = mk4 a b c d j) ↔ (d = b) := by
      constructor
      · intro h; exact (h 1 3 rfl).symm
      · rintro rfl i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [orbitPartMon, evalSpecMon4, mk4]
    have ht (a b c : Fin D) : z a * z b * star (z c) * star (z b) = z a * star (z c) := by
      calc
        z a * z b * star (z c) * star (z b) = (z b * star (z b)) * (z a * star (z c)) := by ring
        _ = z a * star (z c) := by rw [hz b, one_mul]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring

private def wg4SumCount (c : CycleClass4) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => cycleClass4 π = c).card

private def specMonCount (m : SpecMon4) : ℕ :=
  (Finset.univ.filter fun τ : Equiv.Perm (Fin 4) => specMon4 τ = m).card

private def offDiagPairCount (m : SpecMon4) (c : CycleClass4) : ℕ :=
  ((offDiagRowPerms4 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))).filter
    fun p => specMon4 p.2 = m ∧ cycleClass4 (p.1⁻¹ * p.2) = c).card

private theorem sum_specMon4 {α : Type*} [AddCommMonoid α] (f : SpecMon4 → α) :
    (∑ m : SpecMon4, f m) =
      f .d1 + f .d2 + f .s1s1c + f .ds1s1c + f .s1sqS1csq + f .s1sqS2c + f .s1csqS2 + f .s2s2c := by
  change ({SpecMon4.d1, .d2, .s1s1c, .ds1s1c, .s1sqS1csq, .s1sqS2c, .s1csqS2, .s2s2c} :
    Finset SpecMon4).sum f = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  abel

/-- Exact sum of `wg4 D` over all 24 elements of `S₄`:
`∑_{π ∈ S₄} Wg_D(π) = 1 / (D (D+1) (D+2) (D+3))`. -/
theorem sum_wg4_eq (D : ℂ) (hD0 : D ≠ 0) (hD1 : D ^ 2 - 1 ≠ 0)
    (hD4 : D ^ 2 - 4 ≠ 0) (hD9 : D ^ 2 - 9 ≠ 0) :
    (∑ π : Equiv.Perm (Fin 4), wg4 D π) = 1 / (D * (D + 1) * (D + 2) * (D + 3)) := by
  have hfib : (∑ π : Equiv.Perm (Fin 4), wg4 D π) =
      ∑ c : CycleClass4, (wg4SumCount c : ℂ) * wg4Val D c := by
    rw [(Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
      (t := (Finset.univ : Finset CycleClass4))
      (g := cycleClass4) (fun _ _ => Finset.mem_univ _) (fun π => wg4 D π)).symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : (∑ π ∈ Finset.univ.filter (fun π => cycleClass4 π = c), wg4 D π) =
        ∑ _π ∈ Finset.univ.filter (fun π => cycleClass4 π = c), wg4Val D c :=
      Finset.sum_congr rfl fun π hπ => by rw [wg4_eq_wg4Val, (Finset.mem_filter.mp hπ).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hfib]
  have hcnt : ∀ c : CycleClass4, wg4SumCount c =
      match c with | .id => 1 | .trans => 6 | .dblTrans => 3 | .threeCyc => 8 | .fourCyc => 6 := by
    decide
  simp_rw [hcnt, sum_cycleClass4]
  have h1 : D + 1 ≠ 0 := fun h => hD1 (by linear_combination (D - 1) * h)
  have h2 : D + 2 ≠ 0 := fun h => hD4 (by linear_combination (D - 2) * h)
  have h3 : D + 3 ≠ 0 := fun h => hD9 (by linear_combination (D - 3) * h)
  simp only [wg4Val]
  field_simp [hD0, hD1, hD4, hD9, h1, h2, h3]
  ring

/-- Appendix A Eqs. (A2)–(A6) exact symbolic finite-`D` 4-fold Weingarten contraction:
for all `D ≠ 0, ±1, ±2, ±3` and any complex power sums `(S₁, S₁*, S₂, S₂*)`,
`∑_{τ ∈ S₄} (∑_{σ ∈ S₄} Wg_D(σ⁻¹ τ) + (D - 1) ∑_{σ ∈ B₄} Wg_D(σ⁻¹ τ)) P(τ)`
equals IDENTICALLY
`2/(D+1) + ((D - 1) / (D² (D + 3) (D² - 1))) * ((S₁² + S₂)(S₁*² + S₂*) - 4 S₁ S₁*)`. -/
theorem weingarten_fourth_moment_exact (D S1 S1c S2 S2c : ℂ)
    (hD0 : D ≠ 0) (hD1 : D ^ 2 - 1 ≠ 0) (hD4 : D ^ 2 - 4 ≠ 0) (hD9 : D ^ 2 - 9 ≠ 0) :
    (∑ τ : Equiv.Perm (Fin 4),
      ((∑ σ : Equiv.Perm (Fin 4), wg4 D (σ⁻¹ * τ)) +
        (D - 1) * ∑ σ ∈ offDiagRowPerms4, wg4 D (σ⁻¹ * τ)) *
      evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) =
      2 / (D + 1) +
      ((D - 1) / (D ^ 2 * (D + 3) * (D ^ 2 - 1))) *
        ((S1 ^ 2 + S2) * (S1c ^ 2 + S2c) - 4 * S1 * S1c) := by
  -- Split into the full S₄ part and the (D-1) * B₄ part
  have hpart1 :
      (∑ τ : Equiv.Perm (Fin 4),
        (∑ σ : Equiv.Perm (Fin 4), wg4 D (σ⁻¹ * τ)) * evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) =
      (1 / (D * (D + 1) * (D + 2) * (D + 3))) *
        ∑ m : SpecMon4, (specMonCount m : ℂ) * evalSpecMon4 D S1 S1c S2 S2c m := by
    have hconst (τ : Equiv.Perm (Fin 4)) :
        (∑ σ : Equiv.Perm (Fin 4), wg4 D (σ⁻¹ * τ)) = 1 / (D * (D + 1) * (D + 2) * (D + 3)) := by
      have heq : (∑ σ : Equiv.Perm (Fin 4), wg4 D (σ⁻¹ * τ)) =
          ∑ π : Equiv.Perm (Fin 4), wg4 D π := by
        refine Fintype.sum_equiv
          { toFun := fun σ => σ⁻¹ * τ
            invFun := fun π => τ * π⁻¹
            left_inv := fun σ => by group
            right_inv := fun π => by group } _ _ (fun _ => rfl)
      rw [heq, sum_wg4_eq D hD0 hD1 hD4 hD9]
    simp_rw [hconst, ← Finset.mul_sum]
    congr 1
    rw [(Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
      (t := (Finset.univ : Finset SpecMon4))
      (g := specMon4) (fun _ _ => Finset.mem_univ _)
      (fun τ => evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ))).symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc :
        (∑ τ ∈ Finset.univ.filter (fun τ => specMon4 τ = m),
          evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) =
        ∑ _τ ∈ Finset.univ.filter (fun τ => specMon4 τ = m),
          evalSpecMon4 D S1 S1c S2 S2c m :=
      Finset.sum_congr rfl fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]; rfl
  have hpart2 :
      (∑ τ : Equiv.Perm (Fin 4),
        ((D - 1) * ∑ σ ∈ offDiagRowPerms4, wg4 D (σ⁻¹ * τ)) *
          evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) =
      (D - 1) * ∑ m : SpecMon4, (∑ c : CycleClass4, (offDiagPairCount m c : ℂ) * wg4Val D c) *
        evalSpecMon4 D S1 S1c S2 S2c m := by
    have h1 :
        (∑ τ : Equiv.Perm (Fin 4),
          ((D - 1) * ∑ σ ∈ offDiagRowPerms4, wg4 D (σ⁻¹ * τ)) *
            evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) =
        (D - 1) * ∑ p ∈ offDiagRowPerms4 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
          wg4 D (p.1⁻¹ * p.2) * evalSpecMon4 D S1 S1c S2 S2c (specMon4 p.2) := by
      rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [mul_assoc, Finset.sum_mul]
    rw [h1]; congr 1
    rw [(Finset.sum_fiberwise_of_maps_to
      (s := offDiagRowPerms4 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))))
      (t := (Finset.univ : Finset (SpecMon4 × CycleClass4)))
      (g := fun p => (specMon4 p.2, cycleClass4 (p.1⁻¹ * p.2)))
      (fun _ _ => Finset.mem_univ _)
      (fun p => wg4 D (p.1⁻¹ * p.2) * evalSpecMon4 D S1 S1c S2 S2c (specMon4 p.2))).symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc :
        (∑ p ∈ (offDiagRowPerms4 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))).filter
            (fun p => (specMon4 p.2, cycleClass4 (p.1⁻¹ * p.2)) = (m, c)),
          wg4 D (p.1⁻¹ * p.2) * evalSpecMon4 D S1 S1c S2 S2c (specMon4 p.2)) =
        ∑ _p ∈ (offDiagRowPerms4 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))).filter
            (fun p => specMon4 p.2 = m ∧ cycleClass4 (p.1⁻¹ * p.2) = c),
          (wg4Val D c * evalSpecMon4 D S1 S1c S2 S2c m) := by
      refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p; simp [Prod.mk.injEq]
      · rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
        rw [wg4_eq_wg4Val, h1, h2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_assoc]; rfl
  have hsplit :
      (∑ τ : Equiv.Perm (Fin 4),
        ((∑ σ : Equiv.Perm (Fin 4), wg4 D (σ⁻¹ * τ)) +
          (D - 1) * ∑ σ ∈ offDiagRowPerms4, wg4 D (σ⁻¹ * τ)) *
        evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) =
      (∑ τ : Equiv.Perm (Fin 4),
        (∑ σ : Equiv.Perm (Fin 4), wg4 D (σ⁻¹ * τ)) * evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) +
      (∑ τ : Equiv.Perm (Fin 4),
        ((D - 1) * ∑ σ ∈ offDiagRowPerms4, wg4 D (σ⁻¹ * τ)) *
          evalSpecMon4 D S1 S1c S2 S2c (specMon4 τ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit, hpart1, hpart2]
  have hmc : ∀ m : SpecMon4, specMonCount m =
      match m with
      | .d1 => 6 | .d2 => 2 | .s1s1c => 8 | .ds1s1c => 4
      | .s1sqS1csq => 1 | .s1sqS2c => 1 | .s1csqS2 => 1 | .s2s2c => 1 := by decide
  have hopc : ∀ (m : SpecMon4) (c : CycleClass4), offDiagPairCount m c =
      match m, c with
      | .d1, .id => 2 | .d1, .trans => 8 | .d1, .dblTrans => 2 | .d1, .threeCyc => 8 | .d1, .fourCyc => 4
      | .d2, .id => 2 | .d2, .trans => 4 | .d2, .dblTrans => 2
      | .s1s1c, .trans => 8 | .s1s1c, .threeCyc => 16 | .s1s1c, .fourCyc => 8
      | .ds1s1c, .trans => 4 | .ds1s1c, .threeCyc => 8 | .ds1s1c, .fourCyc => 4
      | .s1sqS1csq, .dblTrans => 2 | .s1sqS1csq, .fourCyc => 2
      | .s1sqS2c, .dblTrans => 2 | .s1sqS2c, .fourCyc => 2
      | .s1csqS2, .dblTrans => 2 | .s1csqS2, .fourCyc => 2
      | .s2s2c, .dblTrans => 2 | .s2s2c, .fourCyc => 2
      | _, _ => 0 := by decide
  simp_rw [hmc, hopc, sum_specMon4, sum_cycleClass4]
  have hDp1 : D + 1 ≠ 0 := fun h => hD1 (by linear_combination (D - 1) * h)
  have hDp2 : D + 2 ≠ 0 := fun h => hD4 (by linear_combination (D - 2) * h)
  have hDp3 : D + 3 ≠ 0 := fun h => hD9 (by linear_combination (D - 3) * h)
  simp only [wg4Val, evalSpecMon4, Nat.cast_zero, zero_mul, add_zero, zero_add]
  field_simp [hD0, hD1, hD4, hD9, hDp1, hDp2, hDp3]
  ring

/-- Appendix A exact specialization to any unitary diagonal spectrum `Λ = diag(z_1, …, z_D)`
(`z_n = e^{-i E_n t}`, `|z_n| = 1`): combines `spectralTensorSum_eq_evalSpecMon4` with
`weingarten_fourth_moment_exact`. -/
theorem weingarten_fourth_moment_spectrum {D : ℕ} (hD : 4 ≤ D) (z : Fin D → ℂ)
    (hz : ∀ n : Fin D, z n * star (z n) = 1) :
    let S1 : ℂ := ∑ n : Fin D, z n
    let S1c : ℂ := ∑ n : Fin D, star (z n)
    let S2 : ℂ := ∑ n : Fin D, z n ^ 2
    let S2c : ℂ := ∑ n : Fin D, star (z n) ^ 2
    (∑ τ : Equiv.Perm (Fin 4),
      ((∑ σ : Equiv.Perm (Fin 4), wg4 (D : ℂ) (σ⁻¹ * τ)) +
        ((D : ℂ) - 1) * ∑ σ ∈ offDiagRowPerms4, wg4 (D : ℂ) (σ⁻¹ * τ)) *
      spectralTensorSum z τ) =
      2 / ((D : ℂ) + 1) +
      (((D : ℂ) - 1) / ((D : ℂ) ^ 2 * ((D : ℂ) + 3) * ((D : ℂ) ^ 2 - 1))) *
        ((S1 ^ 2 + S2) * (S1c ^ 2 + S2c) - 4 * S1 * S1c) := by
  dsimp only
  simp_rw [spectralTensorSum_eq_evalSpecMon4 z hz]
  have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (D : ℝ) ≠ 0)
  have hD1 : (D : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast (by nlinarith : (D : ℝ) ^ 2 - 1 ≠ 0)
  have hD4 : (D : ℂ) ^ 2 - 4 ≠ 0 := by exact_mod_cast (by nlinarith : (D : ℝ) ^ 2 - 4 ≠ 0)
  have hD9 : (D : ℂ) ^ 2 - 9 ≠ 0 := by exact_mod_cast (by nlinarith : (D : ℝ) ^ 2 - 9 ≠ 0)
  exact weingarten_fourth_moment_exact (D : ℂ) _ _ _ _ hD0 hD1 hD4 hD9

/-! ## Section 5: Hamiltonian-Driven Channel, Reconstruction Inverse, t = 0 & t → ∞ (Eqs. (7)–(11)) -/

/-- Eq. (8) / (A6): Dimension-`D` dynamical parameter
`λ_D(r₁, r₂) = ((D r₁² + r₂)² - 4 r₁²) / ((D + 3)(D² - 1))`, evaluated at
`r₁ = r(t) = J₁(2t)/t` and `r₂ = r(2t)`. -/
def lambdaD (D : ℕ) (r1 r2 : ℝ) : ℝ :=
  (((D : ℝ) * r1 ^ 2 + r2) ^ 2 - 4 * r1 ^ 2) / (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1))

/-- Off-diagonal transmission rate `α_D(t)⁻¹ = 1/(D+1) - λ_D(t)` (Eqs. (7)–(8)). -/
def offRateD (D : ℕ) (r1 r2 : ℝ) : ℝ :=
  1 / ((D : ℝ) + 1) - lambdaD D r1 r2

/-- Traceless-diagonal transmission rate `β_D(t)⁻¹ = 1/(D+1) + D λ_D(t)` (Eqs. (7)–(8)). -/
def diagRateD (D : ℕ) (r1 r2 : ℝ) : ℝ :=
  1 / ((D : ℝ) + 1) + (D : ℝ) * lambdaD D r1 r2

/-- Eq. (8): Off-diagonal reconstruction multiplier `α_D(t) = (1/(D+1) - λ_D(t))⁻¹`. -/
def alphaD (D : ℕ) (r1 r2 : ℝ) : ℝ :=
  (offRateD D r1 r2)⁻¹

/-- Eq. (8): Traceless-diagonal reconstruction multiplier `β_D(t) = (1/(D+1) + D λ_D(t))⁻¹`. -/
def betaD (D : ℕ) (r1 r2 : ℝ) : ℝ :=
  (diagRateD D r1 r2)⁻¹

/-- Eq. (7): Leading-`D` GUE Hamiltonian-driven shadow channel
`M(ρ) = (Tr ρ / D) I + (1/α_D) ρ_o + (1/β_D) ρ_d`. -/
def hamChannel (D : ℕ) (r1 r2 : ℝ) (ρ : Operator D) : Operator D :=
  twoRateChannel (offRateD D r1 r2) (diagRateD D r1 r2) ρ

/-- Eq. (11): Hamiltonian-driven shadow reconstruction inverse
`M⁻¹(σ̂) = (Tr σ̂ / D) I + α_D σ̂_o + β_D σ̂_d`. -/
def hamRecon (D : ℕ) (r1 r2 : ℝ) (σ : Operator D) : Operator D :=
  twoRateChannel (alphaD D r1 r2) (betaD D r1 r2) σ

/-- Eq. (10): Unitary 2-design shadow channel `M_{2\text{-des}}(ρ) = (Tr ρ / D) I + (ρ_o + ρ_d)/(D+1)`. -/
def twoDesignShadowChannel (D : ℕ) (ρ : Operator D) : Operator D :=
  twoRateChannel (1 / ((D : ℝ) + 1)) (1 / ((D : ℝ) + 1)) ρ

/-- Appendix A → Eq. (8) exact match: under the leading-`D` GUE spectral form factor substitution
`S₁ = S₁* = D r₁`, `S₂ = S₂* = D r₂`, the exact `S₄` Weingarten fourth moment equals
`2/(D+1) + (D - 1) λ_D(r₁, r₂)`. -/
theorem weingarten_gue_factorized_lambda {D : ℕ} (hD : 4 ≤ D) (r1 r2 : ℝ) :
    (∑ τ : Equiv.Perm (Fin 4),
      ((∑ σ : Equiv.Perm (Fin 4), wg4 (D : ℂ) (σ⁻¹ * τ)) +
        ((D : ℂ) - 1) * ∑ σ ∈ offDiagRowPerms4, wg4 (D : ℂ) (σ⁻¹ * τ)) *
      evalSpecMon4 (D : ℂ) ((D : ℂ) * r1) ((D : ℂ) * r1) ((D : ℂ) * r2) ((D : ℂ) * r2)
        (specMon4 τ)) =
      ((2 / ((D : ℝ) + 1) + ((D : ℝ) - 1) * lambdaD D r1 r2 : ℝ) : ℂ) := by
  have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (D : ℝ) ≠ 0)
  have hD1 : (D : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast (by nlinarith : (D : ℝ) ^ 2 - 1 ≠ 0)
  have hD4 : (D : ℂ) ^ 2 - 4 ≠ 0 := by exact_mod_cast (by nlinarith : (D : ℝ) ^ 2 - 4 ≠ 0)
  have hD9 : (D : ℂ) ^ 2 - 9 ≠ 0 := by exact_mod_cast (by nlinarith : (D : ℝ) ^ 2 - 9 ≠ 0)
  rw [weingarten_fourth_moment_exact (D : ℂ) ((D : ℂ) * r1) ((D : ℂ) * r1)
    ((D : ℂ) * r2) ((D : ℂ) * r2) hD0 hD1 hD4 hD9]
  unfold lambdaD
  push_cast
  have hDp1 : (D : ℂ) + 1 ≠ 0 := fun h => hD1 (by linear_combination ((D : ℂ) - 1) * h)
  have hDp3 : (D : ℂ) + 3 ≠ 0 := fun h => hD9 (by linear_combination ((D : ℂ) - 3) * h)
  field_simp [hD0, hD1, hDp1, hDp3]

theorem diagRateD_add_mul_offRateD (D : ℕ) (r1 r2 : ℝ) :
    diagRateD D r1 r2 + (D : ℝ) * offRateD D r1 r2 = 1 := by
  unfold diagRateD offRateD
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hD1]
  ring

/-- Strict positivity of the off-diagonal rate `α_D(t)⁻¹ > 0` for all `2 ≤ D`, `|r₁| < 1`, `|r₂| ≤ 1`. -/
theorem offRateD_pos {D : ℕ} (hD : 2 ≤ D) {r1 r2 : ℝ} (hr1 : |r1| < 1) (hr2 : |r2| ≤ 1) :
    0 < offRateD D r1 r2 := by
  unfold offRateD lambdaD
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hr1_sq : r1 ^ 2 < 1 := by
    have h1 := sq_lt_sq.mpr (by simpa using hr1 : |r1| < |(1 : ℝ)|)
    simpa using h1
  have hr2_sq : r2 ^ 2 ≤ 1 := by
    have h2 := sq_le_sq.mpr (by simpa using hr2 : |r2| ≤ |(1 : ℝ)|)
    simpa using h2
  have hr12 : r1 ^ 2 * r2 < 1 := by
    have h2le : r2 ≤ 1 := (abs_le.mp hr2).2
    nlinarith [sq_nonneg r1]
  have hden1 : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hDp3 : (0 : ℝ) < (D : ℝ) + 3 := by linarith
  have hDsq : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith
  have hden2 : (0 : ℝ) < ((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1) := mul_pos hDp3 hDsq
  have hnum :
      (((D : ℝ) + 3) * ((D : ℝ) - 1)) - (((D : ℝ) * r1 ^ 2 + r2) ^ 2 - 4 * r1 ^ 2) =
        (1 - r1 ^ 2) * ((D : ℝ) ^ 2 * (1 + r1 ^ 2) - 4) +
        2 * (D : ℝ) * (1 - r1 ^ 2 * r2) + (1 - r2 ^ 2) := by ring
  have hpos_num : 0 < (((D : ℝ) + 3) * ((D : ℝ) - 1)) - (((D : ℝ) * r1 ^ 2 + r2) ^ 2 - 4 * r1 ^ 2) := by
    rw [hnum]
    have ht1 : 0 ≤ (1 - r1 ^ 2) * ((D : ℝ) ^ 2 * (1 + r1 ^ 2) - 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg r1])
    have ht2 : 0 < 2 * (D : ℝ) * (1 - r1 ^ 2 * r2) := by nlinarith
    have ht3 : 0 ≤ 1 - r2 ^ 2 := by linarith
    linarith
  have hrew :
      1 / ((D : ℝ) + 1) -
          (((D : ℝ) * r1 ^ 2 + r2) ^ 2 - 4 * r1 ^ 2) / (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1)) =
        ((((D : ℝ) + 3) * ((D : ℝ) - 1)) - (((D : ℝ) * r1 ^ 2 + r2) ^ 2 - 4 * r1 ^ 2)) /
          (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1)) := by
    field_simp [hden1.ne', hDp3.ne', hDsq.ne']
    ring
  rw [hrew]
  exact div_pos hpos_num hden2

/-- Strict positivity of the traceless-diagonal rate `β_D(t)⁻¹ > 0` for all `3 ≤ D` and `|r₁| < 1`. -/
theorem diagRateD_pos_of_ge_three {D : ℕ} (hD : 3 ≤ D) {r1 : ℝ} (hr1 : |r1| < 1) (r2 : ℝ) :
    0 < diagRateD D r1 r2 := by
  unfold diagRateD lambdaD
  have hDR : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hr1_sq : r1 ^ 2 < 1 := by
    have h1 := sq_lt_sq.mpr (by simpa using hr1 : |r1| < |(1 : ℝ)|)
    simpa using h1
  have hden1 : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hDp3 : (0 : ℝ) < (D : ℝ) + 3 := by linarith
  have hDsq : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith
  have hden2 : (0 : ℝ) < ((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1) := mul_pos hDp3 hDsq
  have hrew :
      1 / ((D : ℝ) + 1) +
          (D : ℝ) * ((((D : ℝ) * r1 ^ 2 + r2) ^ 2 - 4 * r1 ^ 2) /
            (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1))) =
        (((D : ℝ) + 3) * ((D : ℝ) - 1) - 4 * (D : ℝ) * r1 ^ 2 +
            (D : ℝ) * ((D : ℝ) * r1 ^ 2 + r2) ^ 2) /
          (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1)) := by
    field_simp [hden1.ne', hDp3.ne', hDsq.ne']
    ring
  rw [hrew]
  refine div_pos ?_ hden2
  have hsq : 0 ≤ (D : ℝ) * ((D : ℝ) * r1 ^ 2 + r2) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- Strict positivity of `β_D(t)⁻¹ > 0` for ALL `2 ≤ D` under the real-spectrum Cauchy–Schwarz
constraint `2 r(t)² - 1 ≤ r(2t)` (which holds for every real eigenvalue distribution since
`cos(2θ) = 2 cos²(θ) - 1`). -/
theorem diagRateD_pos_of_jensen {D : ℕ} (hD : 2 ≤ D) {r1 r2 : ℝ}
    (hr1 : |r1| ≤ 1) (hjensen : 2 * r1 ^ 2 - 1 ≤ r2) :
    0 < diagRateD D r1 r2 := by
  unfold diagRateD lambdaD
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hr1_sq : r1 ^ 2 ≤ 1 := by
    have h1 := sq_le_sq.mpr (by simpa using hr1 : |r1| ≤ |(1 : ℝ)|)
    simpa using h1
  have hden1 : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hDp3 : (0 : ℝ) < (D : ℝ) + 3 := by linarith
  have hDsq : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith
  have hden2 : (0 : ℝ) < ((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1) := mul_pos hDp3 hDsq
  have hrew :
      1 / ((D : ℝ) + 1) +
          (D : ℝ) * ((((D : ℝ) * r1 ^ 2 + r2) ^ 2 - 4 * r1 ^ 2) /
            (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1))) =
        (((D : ℝ) + 3) * ((D : ℝ) - 1) - 4 * (D : ℝ) * r1 ^ 2 +
            (D : ℝ) * ((D : ℝ) * r1 ^ 2 + r2) ^ 2) /
          (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1)) := by
    field_simp [hden1.ne', hDp3.ne', hDsq.ne']
    ring
  rw [hrew]
  refine div_pos ?_ hden2
  by_cases hD3 : (3 : ℝ) ≤ (D : ℝ)
  · have hsq : 0 ≤ (D : ℝ) * ((D : ℝ) * r1 ^ 2 + r2) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    by_cases hr1lt : r1 ^ 2 < 1
    · nlinarith
    · have hr1eq : r1 ^ 2 = 1 := le_antisymm hr1_sq (not_lt.mp hr1lt)
      have hr2ge : 1 ≤ r2 := by linarith [hjensen, hr1eq]
      have hbig : (D : ℝ) ^ 2 ≤ ((D : ℝ) * r1 ^ 2 + r2) ^ 2 := by
        rw [hr1eq, mul_one]; nlinarith
      nlinarith
  · -- D = 2: direct algebraic sum-of-squares bound
    have hD2 : D = 2 := by
      have : (D : ℝ) < 3 := not_le.mp hD3
      have : D < 3 := by exact_mod_cast this
      omega
    subst hD2
    push_cast
    -- Need 0 < 5 - 8 r1² + 2 (2 r1² + r2)² when r2 ≥ 2 r1² - 1
    by_cases h4 : 4 * r1 ^ 2 - 1 ≥ 0
    · have hge : 4 * r1 ^ 2 - 1 ≤ 2 * r1 ^ 2 + r2 := by linarith
      have hsq_ge : (4 * r1 ^ 2 - 1) ^ 2 ≤ (2 * r1 ^ 2 + r2) ^ 2 := by nlinarith
      have hquad : 5 - 8 * r1 ^ 2 + 2 * (4 * r1 ^ 2 - 1) ^ 2 =
          32 * (r1 ^ 2 - 3 / 8) ^ 2 + 5 / 2 := by ring
      nlinarith [sq_nonneg (r1 ^ 2 - 3 / 8)]
    · -- 4 r1² < 1 ⇒ 8 r1² < 2 ⇒ 5 - 8 r1² > 3
      have hsq : 0 ≤ 2 * (2 * r1 ^ 2 + r2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      linarith

/-- Eq. (11) left inverse: `M⁻¹(M(ρ)) = ρ` whenever both transmission rates are nonzero. -/
theorem hamRecon_hamChannel {D : ℕ} (hD : 0 < D) {r1 r2 : ℝ}
    (ho : offRateD D r1 r2 ≠ 0) (hd : diagRateD D r1 r2 ≠ 0) (ρ : Operator D) :
    hamRecon D r1 r2 (hamChannel D r1 r2 ρ) = ρ := by
  unfold hamRecon hamChannel alphaD betaD
  rw [twoRateChannel_comp hD, inv_mul_cancel₀ ho, inv_mul_cancel₀ hd, twoRateChannel_one_one]

/-- Eq. (11) right inverse: `M(M⁻¹(σ)) = σ` whenever both transmission rates are nonzero. -/
theorem hamChannel_hamRecon {D : ℕ} (hD : 0 < D) {r1 r2 : ℝ}
    (ho : offRateD D r1 r2 ≠ 0) (hd : diagRateD D r1 r2 ≠ 0) (σ : Operator D) :
    hamChannel D r1 r2 (hamRecon D r1 r2 σ) = σ := by
  unfold hamRecon hamChannel alphaD betaD
  rw [twoRateChannel_comp hD, mul_inv_cancel₀ ho, mul_inv_cancel₀ hd, twoRateChannel_one_one]

/-- Eq. (11) trace preservation: `Tr(M⁻¹(σ̂)) = Tr(σ̂)` (and hence `= 1` for every snapshot). -/
theorem trace_hamRecon {D : ℕ} (hD : 0 < D) (r1 r2 : ℝ) (σ : Operator D) :
    (hamRecon D r1 r2 σ).trace = σ.trace :=
  trace_twoRateChannel hD (alphaD D r1 r2) (betaD D r1 r2) σ

/-- Eq. (11) explicit form on unit-trace snapshots: `ρ̂ = (1/D) I + α_D σ̂_o + β_D σ̂_d`. -/
theorem hamRecon_eq_eleven {D : ℕ} (r1 r2 : ℝ) {σ : Operator D} (hTr : σ.trace = 1) :
    hamRecon D r1 r2 σ =
      ((1 : ℂ) / (D : ℂ)) • (1 : Operator D) +
      (alphaD D r1 r2 : ℂ) • offDiagPart σ +
      (betaD D r1 r2 : ℂ) • tracelessDiagPart σ := by
  simp [hamRecon, twoRateChannel, scalarPart, hTr]

/-! ### Zero-Time Limit (Eq. (9), Claim `c003`) & Arbitrary-Dimension Non-Invertibility -/

theorem lambdaD_zero_time {D : ℕ} (hD : 2 ≤ D) :
    lambdaD D 1 1 = 1 / ((D : ℝ) + 1) := by
  unfold lambdaD
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1 : (D : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (D : ℝ) + 3 ≠ 0 := by linarith
  have h3 : (D : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]
  ring

theorem offRateD_zero_time {D : ℕ} (hD : 2 ≤ D) :
    offRateD D 1 1 = 0 := by
  simp [offRateD, lambdaD_zero_time hD]

theorem diagRateD_zero_time {D : ℕ} (hD : 2 ≤ D) :
    diagRateD D 1 1 = 1 := by
  unfold diagRateD
  rw [lambdaD_zero_time hD]
  have h1 : (D : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1]
  ring

/-- Eq. (9): At `t = 0` (`r(0) = r(2·0) = 1`), the Hamiltonian-driven channel transmits only the
computational-basis diagonal part `M(ρ) = diag(ρ) = (1/D) I + ρ_d`. -/
theorem hamChannel_zero_time {D : ℕ} (hD : 2 ≤ D) (ρ : Operator D) :
    hamChannel D 1 1 ρ = diagPart ρ := by
  unfold hamChannel twoRateChannel
  rw [offRateD_zero_time hD, diagRateD_zero_time hD]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_one, one_smul,
    tracelessDiagPart]
  abel

/-- Explicit pair of `D`-dimensional (`2 ≤ D`) pure density operators with identical computational
diagonal (`1/2` on `|0⟩, |1⟩`) and opposite off-diagonal coherence (`±1/2`). -/
def coherenceWitnessState {D : ℕ} (_hD : 2 ≤ D) (sign : Bool) : Operator D :=
  let v : Fin D → ℂ := fun i =>
    if i.1 = 0 then 1 else if i.1 = 1 then (if sign then 1 else -1) else 0
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec v (star v)

theorem coherenceWitnessState_density {D : ℕ} (hD : 2 ≤ D) (sign : Bool) :
    IsDensityOperator (coherenceWitnessState hD sign) := by
  unfold coherenceWitnessState
  constructor
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul
      (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  · rw [Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply]
    let i0 : Fin D := ⟨0, by omega⟩
    let i1 : Fin D := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsum :
        (∑ i : Fin D,
          (if i.1 = 0 then (1 : ℂ) else if i.1 = 1 then (if sign then 1 else -1) else 0) *
          star (if i.1 = 0 then (1 : ℂ) else if i.1 = 1 then (if sign then 1 else -1) else 0)) = 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem]
      have hrest :
          (∑ x ∈ (Finset.univ.erase i0).erase i1,
            (if x.1 = 0 then (1 : ℂ) else if x.1 = 1 then (if sign then 1 else -1) else 0) *
            star (if x.1 = 0 then (1 : ℂ) else if x.1 = 1 then (if sign then 1 else -1) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have h0 : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
        have h1 : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
        simp [h0, h1]
      rw [hrest, add_zero]
      cases sign <;> norm_num [i0, i1]
    rw [hsum]
    norm_num

/-- Eq. (9) non-invertibility in EVERY finite dimension `2 ≤ D`: both the zero-time channel
`hamChannel D 1 1` and the exact zero-time Born readout `ZeroTimeReadout.record H 0` collapse
distinct `D`-dimensional density operators and therefore admit no decoder. -/
theorem zero_time_channel_and_record_no_inverse {D : ℕ} (hD : 2 ≤ D) :
    (¬ ∃ decode : Operator D → Operator D,
        ∀ ρ : Operator D, IsDensityOperator ρ → decode (hamChannel D 1 1 ρ) = ρ) ∧
    (∀ H : Operator D, ¬ ∃ decode : (Fin D → ℝ) → Operator D,
        ∀ ρ : Operator D, IsDensityOperator ρ → decode (record H 0 ρ) = ρ) := by
  let i0 : Fin D := ⟨0, by omega⟩
  let i1 : Fin D := ⟨1, by omega⟩
  have hne : coherenceWitnessState hD true ≠ coherenceWitnessState hD false := by
    intro heq
    have h01 := congrFun (congrFun heq i0) i1
    norm_num [coherenceWitnessState, Matrix.vecMulVec, Matrix.smul_apply, i0, i1] at h01
  have hdiag : diagPart (coherenceWitnessState hD true) =
      diagPart (coherenceWitnessState hD false) := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      by_cases hr0 : r.1 = 0
      · simp [diagPart_apply, coherenceWitnessState, Matrix.vecMulVec, hr0]
      · by_cases hr1 : r.1 = 1
        · simp [diagPart_apply, coherenceWitnessState, Matrix.vecMulVec, hr1]
        · simp [diagPart_apply, coherenceWitnessState, Matrix.vecMulVec, hr0, hr1]
    · simp [diagPart_apply, hrc]
  constructor
  · rintro ⟨decode, hdec⟩
    have h1 := hdec _ (coherenceWitnessState_density hD true)
    have h2 := hdec _ (coherenceWitnessState_density hD false)
    rw [hamChannel_zero_time hD] at h1 h2
    exact hne (h1.symm.trans ((congrArg decode hdiag).trans h2))
  · intro H
    rintro ⟨decode, hdec⟩
    have hrec : record H 0 (coherenceWitnessState hD true) =
        record H 0 (coherenceWitnessState hD false) := by
      rw [time_zero_diagonal, time_zero_diagonal]
      funext i
      have hi := congrFun (congrFun hdiag i) i
      simp only [diagPart_apply, ite_true] at hi
      exact congrArg Complex.re hi
    exact hne ((hdec _ (coherenceWitnessState_density hD true)).symm.trans
      ((congrArg decode hrec).trans (hdec _ (coherenceWitnessState_density hD false))))

/-- Direct reuse bridge to locked upstream `Qatlib.Papers.HuHamShad21.SourceStatements`:
recovers the exact one-qubit `ZeroTimeNoInverse` proposition from upstream. -/
theorem upstream_zero_time_no_inverse_bridge : ZeroTimeNoInverse :=
  zero_time_no_inverse_exact

/-! ### Long-Time Convergence to Unitary 2-Design Shadow Channel (Eq. (10), Claim `c004`) -/

theorem lambdaD_long_time (D : ℕ) : lambdaD D 0 0 = 0 := by
  simp [lambdaD]

theorem offRateD_long_time (D : ℕ) : offRateD D 0 0 = 1 / ((D : ℝ) + 1) := by
  simp [offRateD, lambdaD_long_time]

theorem diagRateD_long_time (D : ℕ) : diagRateD D 0 0 = 1 / ((D : ℝ) + 1) := by
  simp [diagRateD, lambdaD_long_time]

theorem alphaD_long_time (D : ℕ) : alphaD D 0 0 = (D : ℝ) + 1 := by
  simp [alphaD, offRateD_long_time]

theorem betaD_long_time (D : ℕ) : betaD D 0 0 = (D : ℝ) + 1 := by
  simp [betaD, diagRateD_long_time]

/-- Eq. (10): At `r₁ = r₂ = 0`, `hamChannel` equals the unitary 2-design shadow channel
`(ρ + Tr(ρ) I) / (D + 1)`, and `hamRecon` equals `(D + 1) σ - Tr(σ) I`. -/
theorem hamChannel_and_recon_long_time_twoDesign {D : ℕ} (hD : 0 < D) (ρ σ : Operator D) :
    hamChannel D 0 0 ρ = twoDesignShadowChannel D ρ ∧
    twoDesignShadowChannel D ρ =
      ((1 : ℂ) / ((D : ℂ) + 1)) • (ρ + ρ.trace • (1 : Operator D)) ∧
    hamRecon D 0 0 σ = (((D : ℝ) + 1 : ℂ)) • σ - σ.trace • (1 : Operator D) := by
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hD1 : (D : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (D : ℝ) + 1 ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · simp [hamChannel, twoDesignShadowChannel, offRateD_long_time, diagRateD_long_time]
  · unfold twoDesignShadowChannel twoRateChannel
    have hsum : offDiagPart ρ + tracelessDiagPart ρ = ρ - scalarPart ρ :=
      eq_sub_of_add_eq' (by rw [← add_assoc]; exact operator_three_sector_decomp ρ)
    have hrew :
        scalarPart ρ + ((1 / ((D : ℝ) + 1) : ℝ) : ℂ) • offDiagPart ρ +
            ((1 / ((D : ℝ) + 1) : ℝ) : ℂ) • tracelessDiagPart ρ =
          scalarPart ρ + ((1 : ℂ) / ((D : ℂ) + 1)) • (ρ - scalarPart ρ) := by
      rw [add_assoc, ← smul_add, hsum]
      push_cast; rfl
    rw [hrew, smul_sub, scalarPart, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, mul_one]; field_simp [hD0, hD1]; ring
    · simp only [ite_eq_right hij, mul_zero, add_zero, zero_add]; ring
  · unfold hamRecon twoRateChannel
    rw [alphaD_long_time, betaD_long_time]
    have hsum : offDiagPart σ + tracelessDiagPart σ = σ - scalarPart σ :=
      eq_sub_of_add_eq' (by rw [← add_assoc]; exact operator_three_sector_decomp σ)
    have hrew :
        scalarPart σ + (((D : ℝ) + 1 : ℝ) : ℂ) • offDiagPart σ +
            (((D : ℝ) + 1 : ℝ) : ℂ) • tracelessDiagPart σ =
          scalarPart σ + (((D : ℝ) + 1 : ℂ)) • (σ - scalarPart σ) := by
      rw [add_assoc, ← smul_add, hsum]
      push_cast; rfl
    rw [hrew, smul_sub, scalarPart, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, mul_one]; push_cast; field_simp [hD0]; ring
    · simp only [ite_eq_right hij, mul_zero, sub_zero, zero_add]

/-- Eq. (10) rigorous asymptotic limit (`Filter.Tendsto`): for ANY autocorrelation decay function
`r : ℝ → ℝ` with `r(t) → 0` as `t → +∞` (such as `r(t) = J₁(2t)/t ~ t^{-3/2}`),
`λ_D(r(t), r(2t)) → 0`, `α_D(t)⁻¹ → (D+1)⁻¹`, `β_D(t)⁻¹ → (D+1)⁻¹`, and every matrix entry of
`hamChannel D (r t) (r (2 * t)) ρ` converges to `twoDesignShadowChannel D ρ`. -/
theorem tendsto_hamChannel_twoDesign {D : ℕ} {r : ℝ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds 0)) (ρ : Operator D) :
    Filter.Tendsto (fun t => lambdaD D (r t) (r (2 * t))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => offRateD D (r t) (r (2 * t))) Filter.atTop (nhds (1 / ((D : ℝ) + 1))) ∧
    Filter.Tendsto (fun t => diagRateD D (r t) (r (2 * t))) Filter.atTop (nhds (1 / ((D : ℝ) + 1))) ∧
    ∀ i j : Fin D,
      Filter.Tendsto (fun t => hamChannel D (r t) (r (2 * t)) ρ i j)
        Filter.atTop (nhds (twoDesignShadowChannel D ρ i j)) := by
  have hr2 : Filter.Tendsto (fun t => r (2 * t)) Filter.atTop (nhds 0) :=
    hr.comp (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlam : Filter.Tendsto (fun t => lambdaD D (r t) (r (2 * t))) Filter.atTop (nhds 0) := by
    unfold lambdaD
    have hsq : Filter.Tendsto (fun t => r t ^ 2) Filter.atTop (nhds 0) := by
      simpa using hr.pow 2
    have hnum : Filter.Tendsto (fun t => ((D : ℝ) * r t ^ 2 + r (2 * t)) ^ 2 - 4 * r t ^ 2)
        Filter.atTop (nhds 0) := by
      have h1 := ((hsq.const_mul (D : ℝ)).add hr2).pow 2
      have h2 := hsq.const_mul (4 : ℝ)
      simpa using h1.sub h2
    simpa using hnum.div_const (((D : ℝ) + 3) * ((D : ℝ) ^ 2 - 1))
  have hoff : Filter.Tendsto (fun t => offRateD D (r t) (r (2 * t))) Filter.atTop
      (nhds (1 / ((D : ℝ) + 1))) := by
    unfold offRateD
    simpa using tendsto_const_nhds.sub hlam
  have hdiag : Filter.Tendsto (fun t => diagRateD D (r t) (r (2 * t))) Filter.atTop
      (nhds (1 / ((D : ℝ) + 1))) := by
    unfold diagRateD
    simpa using tendsto_const_nhds.add (hlam.const_mul (D : ℝ))
  refine ⟨hlam, hoff, hdiag, fun i j => ?_⟩
  unfold hamChannel twoDesignShadowChannel twoRateChannel
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hoffC : Filter.Tendsto (fun t => (offRateD D (r t) (r (2 * t)) : ℂ)) Filter.atTop
      (nhds ((1 / ((D : ℝ) + 1) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hoff
  have hdiagC : Filter.Tendsto (fun t => (diagRateD D (r t) (r (2 * t)) : ℂ)) Filter.atTop
      (nhds ((1 / ((D : ℝ) + 1) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hdiag
  exact (tendsto_const_nhds.add (hoffC.mul tendsto_const_nhds)).add
    (hdiagC.mul tendsto_const_nhds)

end QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction

