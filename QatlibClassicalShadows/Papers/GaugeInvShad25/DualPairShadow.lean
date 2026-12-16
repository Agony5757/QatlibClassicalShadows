/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic.Module

/-!
# Pairwise shadow channel of the Global Dual Pairs protocol

[GaugeInvShad25], Sec. 3.1.4, Eqs. (17)-(22), constructs the classical-shadow channel of
the Global Dual Pairs protocol for Z2 lattice gauge theory at the level of one pair of
dual Ising qubits: the randomizing unitary is block diagonal in the two Z-parity sectors
of Eq. (20) and is drawn from a 2-design on each sector, followed by a computational-basis
measurement whose Born outcomes are averaged into the channel. The resulting averaged
channel has the closed form of Eq. (21) and acts diagonally on two-qubit Pauli strings
with the coefficients of Eq. (22), which is what makes the channel inversion of
Eq. (23) and the unbiasedness of the shadow estimator possible on the gauge-invariant
(parity-preserving) sector.

This module proves that exact pair-level content. The four-dimensional pair Hilbert
space is indexed by `Fin 2 ⊕ Fin 2`: `Sum.inl i` is the even-parity basis state `|ii⟩`
and `Sum.inr i` the odd-parity state `|i, 1-i⟩`, so the Z-parity sectors of Eq. (20) are
the two matrix blocks. The 2-design requirement on each sector is realized by the uniform
ensemble over the three Pauli axes `Z, X, Y`, which carries the second moment of the
Haar ensemble on a qubit; the average over the nine (even-axis, odd-axis) draws is
computed exactly, so no unproved moment assumption enters.

## Main statements

* `dual_pairs_channel_eq`: Eq. (21) — the axis-averaged pair channel equals the closed
  sector form `ρ ↦ (1/3)(ΠₑρΠₑ + Tr(ΠₑρΠₑ)Πₑ + ΠₒρΠₒ + Tr(ΠₒρΠₒ)Πₒ)`.
* `dual_pairs_channel_pauli_string`: Eq. (22) — the channel acts on the sixteen
  two-qubit Pauli strings with the exact coefficients `1`, `1/3`, `0` classified by the
  paper (`II` and `ZZ` eigenvalue one, `IZ`, `ZI` and the four `X`/`Y` strings eigenvalue
  one third, the eight parity-flipping strings eigenvalue zero).
* `dual_pairs_channel_inverse` and `dual_pairs_estimator_unbiased`: the inverse channel
  of Eq. (23) on the parity-preserving sector, and the unbiasedness in expectation over
  the nine randomizing draws and their Born outcomes of the shadow estimator for every
  gauge-invariant pair observable.

## References

* [Bringewatt et al., 2026][GaugeInvShad25]
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Concepts.ChannelTheory.Stinespring

namespace Qatlib.Papers.GaugeInvShad25.DualPairShadow

/-! ### Pauli letters and the sector indexing -/

/-- The four Pauli letters of a single qubit indexed by `0 = I, 1 = X, 2 = Y, 3 = Z`. -/
def pauliLetter : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun l => if l = 1 then pauliX else if l = 2 then pauliY else if l = 3 then pauliZ else 1

/-- The letter `0` is the identity. -/
@[simp] theorem pauliLetter_zero : pauliLetter 0 = 1 := rfl

/-- The letter `1` is Pauli X. -/
@[simp] theorem pauliLetter_one : pauliLetter 1 = pauliX := rfl

/-- The letter `2` is Pauli Y. -/
@[simp] theorem pauliLetter_two : pauliLetter 2 = pauliY := rfl

/-- The letter `3` is Pauli Z. -/
@[simp] theorem pauliLetter_three : pauliLetter 3 = pauliZ := rfl

/-- Pauli X is an involution. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli Y is an involution. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli Z is an involution. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The single-qubit trace as the sum of the diagonal entries. -/
theorem trace2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace X = X 0 0 + X 1 1 := by
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- The trace of the zero operator. -/
theorem trace_zero2 : Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp

/-- The trace of a scalar multiple of the identity. -/
theorem trace_smul_one (c : ℂ) :
    Matrix.trace (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 * c := by
  simp
  ring

/-- The opposite bit of a two-element index. -/
def flipb : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0

/-- Flipping twice returns the original bit. -/
@[simp] theorem flipb_flipb (i : Fin 2) : flipb (flipb i) = i := by
  fin_cases i <;> rfl

/-- Operators on the two-qubit pair, indexed by the parity sector and the label within
it: `Sum.inl i` is the even-parity basis state `|ii⟩` and `Sum.inr i` the odd-parity
basis state `|i, 1-i⟩` of the dual pair. -/
abbrev MSector := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-- The operator that is block diagonal in the two Z-parity sectors, with even-sector
block `A` and odd-sector block `B`. -/
def blockDiag (A B : Matrix (Fin 2) (Fin 2) ℂ) : MSector :=
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inr i, Sum.inr j => B i j
    | _, _ => 0

/-- The even-even entry of a block diagonal operator is the entry of `A`. -/
@[simp] theorem blockDiag_inl_inl (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    blockDiag A B (Sum.inl i) (Sum.inl j) = A i j := rfl

/-- The odd-odd entry of a block diagonal operator is the entry of `B`. -/
@[simp] theorem blockDiag_inr_inr (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    blockDiag A B (Sum.inr i) (Sum.inr j) = B i j := rfl

/-- The even-odd entries of a block diagonal operator vanish. -/
@[simp] theorem blockDiag_inl_inr (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    blockDiag A B (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- The odd-even entries of a block diagonal operator vanish. -/
@[simp] theorem blockDiag_inr_inl (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    blockDiag A B (Sum.inr i) (Sum.inl j) = 0 := rfl

/-- Block diagonal operators add blockwise. -/
theorem blockDiag_add (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag A B + blockDiag C D = blockDiag (A + C) (B + D) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.add_apply]

/-- Block diagonal operators scale blockwise. -/
theorem smul_blockDiag (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockDiag A B = blockDiag (c • A) (c • B) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.smul_apply]

/-- The identity on the pair is block diagonal with identity blocks. -/
theorem blockDiag_one : blockDiag (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.one_apply]

/-- Joining the two half-filled block diagonals gives the full block diagonal. -/
theorem blockDiag_add_split (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag A 0 + blockDiag 0 B = blockDiag A B := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.add_apply]

/-- Block diagonal operators subtract blockwise. -/
theorem blockDiag_sub (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag A B - blockDiag C D = blockDiag (A - C) (B - D) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.sub_apply]

/-- Block diagonal operators multiply blockwise. -/
theorem blockDiag_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag A B * blockDiag C D = blockDiag (A * C) (B * D) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- The trace of a block diagonal operator is the sum of the block traces. -/
theorem blockDiag_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (blockDiag A B) = Matrix.trace A + Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  simp

/-! ### The Z-parity sectors and their projectors -/

/-- The Z-parity operator of the pair: `+1` on the even states `|00⟩, |11⟩` and `-1` on
the odd states `|01⟩, |10⟩`, the sector indexing of `Z ⊗ Z`. -/
def parityOp : MSector := blockDiag 1 (-1)

/-- The projector onto the even Z-parity sector, `(1 + Z ⊗ Z)/2` in the pair basis. -/
noncomputable def evenProj : MSector := (1 / 2 : ℂ) • (1 + parityOp)

/-- The projector onto the odd Z-parity sector, `(1 - Z ⊗ Z)/2` in the pair basis. -/
noncomputable def oddProj : MSector := (1 / 2 : ℂ) • (1 - parityOp)

/-- The even projector is block diagonal with identity and zero blocks. -/
theorem evenProj_eq : evenProj = blockDiag 1 0 := by
  simp only [evenProj, parityOp, ← blockDiag_one, blockDiag_add, smul_blockDiag]
  congr 1 <;> module

/-- The odd projector is block diagonal with zero and identity blocks. -/
theorem oddProj_eq : oddProj = blockDiag 0 1 := by
  simp only [oddProj, parityOp, ← blockDiag_one, blockDiag_sub, smul_blockDiag]
  congr 1 <;> module

/-- The even-sector block of a pair operator. -/
def evenBlock (ρ : MSector) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ρ (Sum.inl i) (Sum.inl j)

/-- The odd-sector block of a pair operator. -/
def oddBlock (ρ : MSector) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ρ (Sum.inr i) (Sum.inr j)

/-- The even block of a block diagonal operator is its first block. -/
@[simp] theorem evenBlock_blockDiag (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    evenBlock (blockDiag A B) = A := by
  ext i j; simp [evenBlock]

/-- The odd block of a block diagonal operator is its second block. -/
@[simp] theorem oddBlock_blockDiag (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    oddBlock (blockDiag A B) = B := by
  ext i j; simp [oddBlock]

/-- The operator keeping only the even rows of `ρ`, the intermediate form of left
projection onto the even sector. -/
def evenRows (ρ : MSector) : MSector :=
  Matrix.of fun x y =>
    match x with
    | Sum.inl i => ρ (Sum.inl i) y
    | Sum.inr _ => 0

/-- The operator keeping only the odd rows of `ρ`. -/
def oddRows (ρ : MSector) : MSector :=
  Matrix.of fun x y =>
    match x with
    | Sum.inr i => ρ (Sum.inr i) y
    | Sum.inl _ => 0

/-- Left projection by the even projector keeps the even rows and kills the odd rows. -/
theorem blockDiag_one_zero_mul (ρ : MSector) :
    blockDiag (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 * ρ = evenRows ρ := by
  ext x y
  rcases x with i | i <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type, evenRows,
      Matrix.of_apply]

/-- Left projection by the odd projector keeps the odd rows and kills the even rows. -/
theorem blockDiag_zero_one_mul (ρ : MSector) :
    blockDiag (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 * ρ = oddRows ρ := by
  ext x y
  rcases x with i | i <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type, oddRows,
      Matrix.of_apply]

/-- Right projection of the even rows keeps exactly the even-even block. -/
theorem evenRows_mul (ρ : MSector) :
    evenRows ρ * blockDiag (1 : Matrix (Fin 2) (Fin 2) ℂ) 0
      = blockDiag (evenBlock ρ) 0 := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type, evenRows, evenBlock,
      Matrix.of_apply]

/-- Right projection of the odd rows keeps exactly the odd-odd block. -/
theorem oddRows_mul (ρ : MSector) :
    oddRows ρ * blockDiag (0 : Matrix (Fin 2) (Fin 2) ℂ) 1
      = blockDiag 0 (oddBlock ρ) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type, oddRows, oddBlock,
      Matrix.of_apply]

/-- Two-sided projection by the even projector extracts the even-sector block. -/
theorem blockDiag_one_zero_mul_mul (ρ : MSector) :
    blockDiag (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 * ρ
      * blockDiag (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 = blockDiag (evenBlock ρ) 0 := by
  rw [blockDiag_one_zero_mul, evenRows_mul]

/-- Two-sided projection by the odd projector extracts the odd-sector block. -/
theorem blockDiag_zero_one_mul_mul (ρ : MSector) :
    blockDiag (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 * ρ
      * blockDiag (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 = blockDiag 0 (oddBlock ρ) := by
  rw [blockDiag_zero_one_mul, oddRows_mul]

/-- Two-sided projection by the even projector of Eq. (21) extracts the even block. -/
theorem evenProj_mul_mul (ρ : MSector) :
    evenProj * ρ * evenProj = blockDiag (evenBlock ρ) 0 := by
  rw [evenProj_eq]; exact blockDiag_one_zero_mul_mul ρ

/-- Two-sided projection by the odd projector of Eq. (21) extracts the odd block. -/
theorem oddProj_mul_mul (ρ : MSector) :
    oddProj * ρ * oddProj = blockDiag 0 (oddBlock ρ) := by
  rw [oddProj_eq]; exact blockDiag_zero_one_mul_mul ρ

/-! ### The symmetry-respecting randomizing axes -/

/-- The Pauli axis randomizing one parity sector: `0 = Z, 1 = X, 2 = Y`. -/
def axisLetter : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun a => if a = 0 then pauliZ else if a = 1 then pauliX else pauliY

/-- Axis zero is the Pauli Z axis. -/
@[simp] theorem axisLetter_zero : axisLetter 0 = pauliZ := rfl

/-- Axis one is the Pauli X axis. -/
@[simp] theorem axisLetter_one : axisLetter 1 = pauliX := rfl

/-- Axis two is the Pauli Y axis. -/
@[simp] theorem axisLetter_two : axisLetter 2 = pauliY := rfl

/-- The symmetry-respecting two-qubit axis operator: `Z ⊗ I`, `X ⊗ X`, `Y ⊗ X` in the
pair's computational basis for axes `0, 1, 2`. Each restricts to the corresponding
Pauli operator on both parity sectors, so conjugating by it dephases each sector in
that sector's Pauli axis. -/
def blockAxis (a : Fin 3) : MSector := blockDiag (axisLetter a) (axisLetter a)

/-- Every block axis is an involution, hence a Hermitian unitary eigenbasis operator. -/
theorem blockAxis_mul_self (a : Fin 3) : blockAxis a * blockAxis a = 1 := by
  fin_cases a <;>
    simp [blockAxis, axisLetter, blockDiag_mul, pauliZ_mul_self, pauliX_mul_self,
      pauliY_mul_self, blockDiag_one]

/-- Dephasing of one qubit block in the ±1 eigenbasis of the Pauli letter `τ`: the
measurement channel of the rotated computational-basis measurement, with the Born
outcome probabilities averaged into the dephasing. -/
noncomputable def blockDephase (τ A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (A + τ * A * τ)

/-- Dephasing of the pair in the eigenbasis of the sector-preserving involution `σ`. -/
noncomputable def axisDephase (σ X : MSector) : MSector := (1 / 2 : ℂ) • (X + σ * X * σ)

/-- Dephasing by a block diagonal involution acts blockwise on block diagonal
operators. -/
theorem axisDephase_blockDiag (P Q X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    axisDephase (blockDiag P Q) (blockDiag X Y)
      = blockDiag (blockDephase P X) (blockDephase Q Y) := by
  simp only [axisDephase, blockDephase, blockDiag_mul, ← blockDiag_add, ← smul_blockDiag]

/-- One draw of the Global Dual Pairs randomization: the even sector is measured in
Pauli axis `a` and the odd sector in Pauli axis `b`, which is the measurement channel
of the parity-respecting random unitary `U[ij] = U_odd ⊕ U_even` of Eq. (12) followed by
the computational-basis measurement of Eq. (19), with Born outcomes averaged. -/
noncomputable def pairMeasurementChannel (a b : Fin 3) (ρ : MSector) : MSector :=
  axisDephase (blockAxis a) (evenProj * ρ * evenProj)
    + axisDephase (blockAxis b) (oddProj * ρ * oddProj)

/-- The per-draw channel dephases the two sector blocks in their independent Pauli
axes. -/
theorem pairMeasurementChannel_eq (a b : Fin 3) (ρ : MSector) :
    pairMeasurementChannel a b ρ
      = blockDiag (blockDephase (axisLetter a) (evenBlock ρ))
                  (blockDephase (axisLetter b) (oddBlock ρ)) := by
  simp only [pairMeasurementChannel, evenProj_eq, oddProj_eq, blockDiag_one_zero_mul_mul,
    blockDiag_zero_one_mul_mul, blockAxis, axisDephase_blockDiag]
  have h0 : ∀ τ : Matrix (Fin 2) (Fin 2) ℂ, blockDephase τ 0 = 0 := by
    intro τ; simp [blockDephase, mul_zero]
  simp only [h0, blockDiag_add_split]

/-! ### The Pauli twirl on one sector -/

/-- The three Pauli conjugations of a single-qubit operator sum to the trace part minus
the operator, the second-moment identity behind Eq. (21). -/
theorem pauli_twirl (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliZ * A * pauliZ + pauliX * A * pauliX + pauliY * A * pauliY
      = (2 : ℂ) • (Matrix.trace A • (1 : Matrix (Fin 2) (Fin 2) ℂ)) - A := by
  have px00 : pauliX 0 0 = 0 := rfl
  have px01 : pauliX 0 1 = 1 := rfl
  have px10 : pauliX 1 0 = 1 := rfl
  have px11 : pauliX 1 1 = 0 := rfl
  have py00 : pauliY 0 0 = 0 := rfl
  have py01 : pauliY 0 1 = -(Complex.I) := rfl
  have py10 : pauliY 1 0 = Complex.I := rfl
  have py11 : pauliY 1 1 = 0 := rfl
  have pz00 : pauliZ 0 0 = 1 := rfl
  have pz01 : pauliZ 0 1 = 0 := rfl
  have pz10 : pauliZ 1 0 = 0 := rfl
  have pz11 : pauliZ 1 1 = -1 := rfl
  have he : Matrix.trace A = A 0 0 + A 1 1 := trace2 A
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, px00, px01, px10, px11, py00, py01, py10,
      py11, pz00, pz01, pz10, pz11]
  all_goals try ring_nf
  all_goals try simp only [Complex.I_sq]
  all_goals ring

/-- Averaging the axis dephasing of one sector over the three Pauli axes gives the
closed sector channel of Eq. (21): the block plus its trace times the identity, over
three. -/
theorem sum_blockDephase (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin 3, blockDephase (axisLetter a) A
      = A + Matrix.trace A • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hits : ∑ a : Fin 3, blockDephase (axisLetter a) A
      = (1 / 2 : ℂ) • (A + pauliZ * A * pauliZ)
        + (1 / 2 : ℂ) • (A + pauliX * A * pauliX)
        + (1 / 2 : ℂ) • (A + pauliY * A * pauliY) := by
    simp [Fin.sum_univ_three, blockDephase, axisLetter]
  rw [hits]
  have hstep : (1 / 2 : ℂ) • (A + pauliZ * A * pauliZ)
      + (1 / 2 : ℂ) • (A + pauliX * A * pauliX)
      + (1 / 2 : ℂ) • (A + pauliY * A * pauliY)
      = (3 / 2 : ℂ) • A
        + (1 / 2 : ℂ) • (pauliZ * A * pauliZ + pauliX * A * pauliX + pauliY * A * pauliY) := by
    module
  rw [hstep, pauli_twirl]
  module

/-! ### The averaged pair channel and its closed form -/

/-- The Global Dual Pairs pair channel: the uniform average over the nine
(even-axis, odd-axis) randomizing draws. -/
noncomputable def dualPairsEnsembleChannel (ρ : MSector) : MSector :=
  (1 / 9 : ℂ) • ∑ a, ∑ b, pairMeasurementChannel a b ρ

/-- The closed form of the averaged pair channel on the two sector blocks. -/
noncomputable def dualPairsChannel (ρ : MSector) : MSector :=
  (1 / 3 : ℂ) • (evenProj * ρ * evenProj
    + Matrix.trace (evenProj * ρ * evenProj) • evenProj
    + oddProj * ρ * oddProj
    + Matrix.trace (oddProj * ρ * oddProj) • oddProj)

/-- Averaging the sector channels over the nine axis draws factorizes per sector. -/
theorem ensemble_sum_blocks (f g : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (1 / 9 : ℂ) • ∑ a, ∑ b, blockDiag (f a) (g b)
      = blockDiag ((1 / 3 : ℂ) • ∑ a, f a) ((1 / 3 : ℂ) • ∑ a, g a) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [blockDiag_inl_inl, blockDiag_inr_inr, blockDiag_inl_inr, blockDiag_inr_inl,
      Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply] <;>
    module

/-- The axis-averaged pair channel in sector block form: each block plus its trace,
over three. -/
theorem dualPairsEnsembleChannel_eq_blocks (ρ : MSector) :
    dualPairsEnsembleChannel ρ
      = blockDiag ((1 / 3 : ℂ) • (evenBlock ρ + Matrix.trace (evenBlock ρ)
          • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
        ((1 / 3 : ℂ) • (oddBlock ρ + Matrix.trace (oddBlock ρ)
          • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  simp only [dualPairsEnsembleChannel, pairMeasurementChannel_eq]
  rw [ensemble_sum_blocks, sum_blockDephase, sum_blockDephase]

/-- The closed channel of Eq. (21) in sector block form: each block plus its trace,
over three. -/
theorem dualPairsChannel_eq_blocks (ρ : MSector) :
    dualPairsChannel ρ
      = blockDiag ((1 / 3 : ℂ) • (evenBlock ρ + Matrix.trace (evenBlock ρ)
          • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
        ((1 / 3 : ℂ) • (oddBlock ρ + Matrix.trace (oddBlock ρ)
          • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [dualPairsChannel, evenProj_eq, oddProj_eq, blockDiag_one_zero_mul_mul,
      blockDiag_zero_one_mul_mul, blockDiag_trace, trace_zero2, smul_blockDiag,
      blockDiag_inl_inl, blockDiag_inr_inr, blockDiag_inl_inr, blockDiag_inr_inl,
      Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.one_apply,
      smul_eq_mul, smul_zero, mul_zero, mul_add, add_zero, zero_add,
      evenBlock, oddBlock, Matrix.of_apply]

/-- Eq. (21): the axis-averaged pair channel of the Global Dual Pairs protocol equals
the closed sector form of the paper. -/
theorem dual_pairs_channel_eq (ρ : MSector) :
    dualPairsEnsembleChannel ρ = dualPairsChannel ρ :=
  (dualPairsEnsembleChannel_eq_blocks ρ).trans (dualPairsChannel_eq_blocks ρ).symm

/-! ### The diagonal action on two-qubit Pauli strings -/

/-- The two-qubit Pauli string with letters `pauliLetter i` and `pauliLetter j` on the
two qubits of the pair, expressed in the sector indexing: the restriction to the even
sector is the entrywise product of the letters and the restriction to the odd sector
the entrywise product with both letter arguments flipped. -/
def pairPauliString (i j : Fin 4) : MSector :=
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => pauliLetter i a b * pauliLetter j a b
    | Sum.inr a, Sum.inr b => pauliLetter i a b * pauliLetter j (flipb a) (flipb b)
    | Sum.inl a, Sum.inr b => pauliLetter i a b * pauliLetter j a (flipb b)
    | Sum.inr a, Sum.inl b => pauliLetter i a b * pauliLetter j (flipb a) b

/-- The channel eigenvalue of the two-qubit Pauli string with letters `(i, j)` of
Eq. (22): `1` for `II` and `ZZ`, `1/3` for `IZ`, `ZI` and the four strings with both
letters in `{X, Y}`, and `0` for the eight strings with exactly one letter in `{X, Y}`,
which flip the Z parity. -/
noncomputable def pairLetterCoefficient (i j : Fin 4) : ℂ :=
  if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ ((i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2)) then 1 / 3
  else 0

/-- The `(I, I)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one, the `II` string. -/
theorem channel_string_00 : dualPairsChannel (pairPauliString 0 0)
    = pairLetterCoefficient 0 0 • pairPauliString 0 0 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.of_apply, flipb]
    <;> norm_num
/-- The `(I, X)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `IX` string. -/
theorem channel_string_01 : dualPairsChannel (pairPauliString 0 1)
    = pairLetterCoefficient 0 1 • pairPauliString 0 1 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliX]
/-- The `(I, Y)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `IY` string. -/
theorem channel_string_02 : dualPairsChannel (pairPauliString 0 2)
    = pairLetterCoefficient 0 2 • pairPauliString 0 2 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliY]
/-- The `(I, Z)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one third, the `IZ` string. -/
theorem channel_string_03 : dualPairsChannel (pairPauliString 0 3)
    = pairLetterCoefficient 0 3 • pairPauliString 0 3 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, flipb,
      pauliZ]
/-- The `(X, I)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `XI` string. -/
theorem channel_string_10 : dualPairsChannel (pairPauliString 1 0)
    = pairLetterCoefficient 1 0 • pairPauliString 1 0 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliX]
/-- The `(X, X)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one third, the `XX` string. -/
theorem channel_string_11 : dualPairsChannel (pairPauliString 1 1)
    = pairLetterCoefficient 1 1 • pairPauliString 1 1 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliX]
/-- The `(X, Y)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one third, the `XY` string. -/
theorem channel_string_12 : dualPairsChannel (pairPauliString 1 2)
    = pairLetterCoefficient 1 2 • pairPauliString 1 2 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliX, pauliY]
/-- The `(X, Z)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `XZ` string. -/
theorem channel_string_13 : dualPairsChannel (pairPauliString 1 3)
    = pairLetterCoefficient 1 3 • pairPauliString 1 3 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliX,
      pauliZ]
/-- The `(Y, I)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `YI` string. -/
theorem channel_string_20 : dualPairsChannel (pairPauliString 2 0)
    = pairLetterCoefficient 2 0 • pairPauliString 2 0 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliY]
/-- The `(Y, X)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one third, the `YX` string. -/
theorem channel_string_21 : dualPairsChannel (pairPauliString 2 1)
    = pairLetterCoefficient 2 1 • pairPauliString 2 1 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliX, pauliY]
/-- The `(Y, Y)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one third, the `YY` string. -/
theorem channel_string_22 : dualPairsChannel (pairPauliString 2 2)
    = pairLetterCoefficient 2 2 • pairPauliString 2 2 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliY]
/-- The `(Y, Z)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `YZ` string. -/
theorem channel_string_23 : dualPairsChannel (pairPauliString 2 3)
    = pairLetterCoefficient 2 3 • pairPauliString 2 3 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliY,
      pauliZ]
/-- The `(Z, I)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one third, the `ZI` string. -/
theorem channel_string_30 : dualPairsChannel (pairPauliString 3 0)
    = pairLetterCoefficient 3 0 • pairPauliString 3 0 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, flipb,
      pauliZ]
/-- The `(Z, X)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `ZX` string. -/
theorem channel_string_31 : dualPairsChannel (pairPauliString 3 1)
    = pairLetterCoefficient 3 1 • pairPauliString 3 1 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliX,
      pauliZ]
/-- The `(Z, Y)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue zero, the parity-flipping `ZY` string. -/
theorem channel_string_32 : dualPairsChannel (pairPauliString 3 2)
    = pairLetterCoefficient 3 2 • pairPauliString 3 2 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, flipb, pauliY,
      pauliZ]
/-- The `(Z, Z)` case of the diagonal action of Eq. (22):
the closed pair channel acts on the string with eigenvalue one, the `ZZ` string. -/
theorem channel_string_33 : dualPairsChannel (pairPauliString 3 3)
    = pairLetterCoefficient 3 3 • pairPauliString 3 3 := by
  rw [dualPairsChannel_eq_blocks]
  ext x y
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, pairPauliString, pauliLetter, pairLetterCoefficient, evenBlock,
      oddBlock, trace2, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.of_apply, flipb,
      pauliZ]
    <;> norm_num

/-- Eq. (22): the closed pair channel acts diagonally on the sixteen two-qubit Pauli
strings with the coefficients classified by the paper. -/
theorem dual_pairs_channel_pauli_string (i j : Fin 4) :
    dualPairsChannel (pairPauliString i j)
      = pairLetterCoefficient i j • pairPauliString i j := by
  fin_cases i <;> fin_cases j
  · exact channel_string_00
  · exact channel_string_01
  · exact channel_string_02
  · exact channel_string_03
  · exact channel_string_10
  · exact channel_string_11
  · exact channel_string_12
  · exact channel_string_13
  · exact channel_string_20
  · exact channel_string_21
  · exact channel_string_22
  · exact channel_string_23
  · exact channel_string_30
  · exact channel_string_31
  · exact channel_string_32
  · exact channel_string_33

/-! ### Channel inversion and unbiasedness on the gauge-invariant sector -/

/-- The observable preserves the two Z-parity sectors, the pair-level form of the
paper's gauge invariance condition that observables have an even number of `X` and `Y`
letters. -/
def IsParityPreserving (O : MSector) : Prop :=
  O = evenProj * O * evenProj + oddProj * O * oddProj

/-- Block diagonal operators preserve the parity sectors. -/
theorem isParityPreserving_blockDiag (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    IsParityPreserving (blockDiag A B) := by
  simp only [IsParityPreserving, evenProj_eq, oddProj_eq, blockDiag_one_zero_mul_mul,
    blockDiag_zero_one_mul_mul, evenBlock_blockDiag, oddBlock_blockDiag]
  rw [blockDiag_add_split]

/-- A parity-preserving operator is the block diagonal assembly of its sector blocks. -/
theorem IsParityPreserving.eq_blockDiag {O : MSector} (hO : IsParityPreserving O) :
    O = blockDiag (evenBlock O) (oddBlock O) := by
  refine Eq.trans hO ?_
  rw [evenProj_eq, oddProj_eq, blockDiag_one_zero_mul_mul, blockDiag_zero_one_mul_mul,
    blockDiag_add_split]

/-- The inverse of the closed pair channel on the gauge-invariant sector, the pair
level of Eq. (23): each sector block is rescaled by the inverse of its channel
eigenvalue, with the trace part of the channel undone by the trace subtraction. -/
noncomputable def dualPairsInverse (O : MSector) : MSector :=
  blockDiag ((3 : ℂ) • evenBlock O - Matrix.trace (evenBlock O)
      • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ((3 : ℂ) • oddBlock O - Matrix.trace (oddBlock O)
      • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- The trace of one inverse sector block: the channel eigenvalue of the trace part. -/
theorem trace_inverse_block (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace ((3 : ℂ) • A - Matrix.trace A • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = Matrix.trace A := by
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_smul_one]
  ring

/-- Eq. (23) at pair level: the inverse map undoes the closed channel on every
gauge-invariant pair observable. -/
theorem dual_pairs_channel_inverse (O : MSector) (hO : IsParityPreserving O) :
    dualPairsChannel (dualPairsInverse O) = O := by
  refine Eq.trans ?_ hO.eq_blockDiag.symm
  rw [dualPairsChannel_eq_blocks]
  have hA : evenBlock (dualPairsInverse O)
      = (3 : ℂ) • evenBlock O - Matrix.trace (evenBlock O)
        • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hB : oddBlock (dualPairsInverse O)
      = (3 : ℂ) • oddBlock O - Matrix.trace (oddBlock O)
        • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hA, hB, trace_inverse_block, trace_inverse_block]
  congr 1 <;> module

/-- The trace of a block diagonal operator times an arbitrary operator splits into the
sector blocks. -/
theorem trace_blockDiag_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) (ρ : MSector) :
    Matrix.trace (blockDiag X Y * ρ)
      = Matrix.trace (X * evenBlock ρ) + Matrix.trace (Y * oddBlock ρ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    blockDiag_inl_inl, blockDiag_inl_inr, blockDiag_inr_inr,
    blockDiag_inr_inl, zero_mul, Finset.sum_const_zero, add_zero, zero_add, evenBlock,
    oddBlock, Matrix.of_apply]

/-- The closed pair channel is self-adjoint for the Hilbert-Schmidt trace pairing. -/
theorem trace_channel_adjoint (ρ O : MSector) :
    Matrix.trace (O * dualPairsChannel ρ) = Matrix.trace (dualPairsChannel O * ρ) := by
  have key : ∀ A P : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (((1 / 3 : ℂ) • (P + Matrix.trace P
          • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * A)
        = Matrix.trace (((1 / 3 : ℂ) • (A + Matrix.trace A
          • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * P) := by
    intro A P
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Matrix.one_mul]
    rw [Matrix.trace_mul_comm A P]
    ring
  rw [dualPairsChannel_eq_blocks, dualPairsChannel_eq_blocks, Matrix.trace_mul_comm,
    trace_blockDiag_mul, trace_blockDiag_mul]
  rw [key (evenBlock O) (evenBlock ρ), key (oddBlock O) (oddBlock ρ)]

/-- The shadow estimator of the Global Dual Pairs protocol is unbiased on every
gauge-invariant pair observable: averaging the estimator trace over the nine
randomizing draws and their Born outcomes recovers the exact expectation value. -/
theorem dual_pairs_estimator_unbiased (ρ O : MSector) (hO : IsParityPreserving O) :
    (1 / 9 : ℂ) • ∑ a, ∑ b,
      Matrix.trace (dualPairsInverse O * pairMeasurementChannel a b ρ)
      = Matrix.trace (O * ρ) := by
  have h2 : Matrix.trace (dualPairsInverse O * ∑ a, ∑ b, pairMeasurementChannel a b ρ)
      = ∑ a, ∑ b,
      Matrix.trace (dualPairsInverse O * pairMeasurementChannel a b ρ) := by
    simp only [Matrix.mul_sum, Matrix.trace_sum]
  have hens : dualPairsEnsembleChannel ρ
      = (1 / 9 : ℂ) • ∑ a, ∑ b, pairMeasurementChannel a b ρ := rfl
  calc (1 / 9 : ℂ) • ∑ a, ∑ b,
        Matrix.trace (dualPairsInverse O * pairMeasurementChannel a b ρ)
      = (1 / 9 : ℂ) * Matrix.trace (dualPairsInverse O
          * ∑ a, ∑ b, pairMeasurementChannel a b ρ) := by
        rw [← h2, smul_eq_mul]
    _ = Matrix.trace (dualPairsInverse O * dualPairsEnsembleChannel ρ) := by
        rw [hens, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    _ = Matrix.trace (dualPairsInverse O * dualPairsChannel ρ) := by
        rw [dual_pairs_channel_eq]
    _ = Matrix.trace (dualPairsChannel (dualPairsInverse O) * ρ) :=
        trace_channel_adjoint ρ (dualPairsInverse O)
    _ = Matrix.trace (O * ρ) := by
        rw [dual_pairs_channel_inverse O hO]

end Qatlib.Papers.GaugeInvShad25.DualPairShadow
