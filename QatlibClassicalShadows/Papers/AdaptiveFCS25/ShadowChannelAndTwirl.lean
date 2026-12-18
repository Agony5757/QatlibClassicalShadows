/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Shadow channel, matchgate twirl, PTM tensor reduction, and faithful `P_N` walk

This module formalizes the operator-algebraic and tensor-network foundations of
[Bian and Wu, 2025](https://arxiv.org/abs/2501.09574v1) ("Adaptive-depth
randomized measurement for fermionic observables", arXiv:2501.09574v1):

* **Matchgate twirl & Lemma 1 (Sec. II, Eqs. (5)–(7); App. D, Eq. (D2), Table I)**:
  Exact two-qubit matchgate second-moment twirl `matchgateTwirl2` on all 16
  two-qubit Pauli operators (`1, 4, 6, 4, 1 = C(4, k)` cardinality sectors),
  idempotence `T² = T`, symmetry, stochasticity, general-`n` binomial weights
  and global FCS eigenvalues `fcsAlpha n k = C(n, k/2) / C(2n, k)`, multinomial
  weights for `E^(3)` (Eq. (7)), and exact Majorana adjoint/phase sign
  cancellation (Eqs. (D7), (D12)–(D14)).
* **Depth-`d` shadow channel diagonalization, unbiasedness, and state-averaged
  variance (Sec. III.A, Eqs. (8)–(11); Apps. B–C)**:
  Symplectic Pauli commutation algebra establishing the repaired sign-flip lemma
  (App. B, Eq. (B4)) alongside the empty-set counterexample to the asymmetric
  printed Eq. (B4); computational-basis bitflip absorption (Eqs. (B2)–(B3));
  Majorana eigenoperator diagonalization `M_d(γ_S) = α_{S,d} γ_S` (Eq. (9));
  unbiasedness (Eq. (10)); state-averaged second moment and variance bound
  `E_ρ[Var[v]] ≤ 1 / α_{S,d}` (Eq. (11), Eqs. (C1)–(C4)); and Chebyshev sample
  complexity `M ≥ 1 / (α_{S,d} ε² δ)`.
* **PTM normalization & Erratum `e001` (Eqs. (12)–(14); App. D, Lemma 2,
  Eqs. (D1), (D4), (D10)–(D16), Table I caption)**:
  Exact Hilbert–Schmidt PTM normalization proving `α_{S,d} = 2^n ⟨⟨0,0| E[U^⊗2]
  |P_S,P_S⟩⟩`, refuting both Lemma 2 / Eq. (D1) (`2^(2n)` factor, yielding
  `4/3 > 1` at `n = 2, d = 1`) and Eqs. (12), (14), (D16) (`1` factor, yielding
  `1/12 ≠ 1/3`), plus the Table I caption typo `T^{XY}_{YZ} = 0 ≠ 1/6`, and the
  `2^{O(d)}` MPO bond-dimension cut bound for brickwork contraction.
* **Polynomial representation `P_N`, exact Table II derivation, global-FCS
  stationary distribution, Erratum `e006`, and repaired Lemma 3 (App. E,
  Eqs. (E1)–(E20), (E28)–(E31), Lemma 3, Table II)**:
  Exact even/odd brickwork layer projections on symmetric quadratic polynomials
  `P_{2N}`, normalized embedding `phiNorm : P_N → P_{2N}`, all-`N` invariance
  and exact derivation of all five cases of Table II, exact global-FCS
  stationary distribution `π_N` with `α_∞ = 1 / (4N - 1) = 1 / (2n - 1)`,
  refutation of Lemma 3's `lim_{t → ∞} B^t(φ(y)) ≠ 0` proof step via the `N = 2`
  eigen-polynomial `y = Y_{00} - Y_{11}` with `B^t(y) = 2^{-t} y → 0`, and a
  brand-new all-`N` proof that `B_{P_N}` is strictly positive definite in the
  weighted Hilbert–Schmidt inner product and hence every power `B_{P_N}^t` is
  injective (faithfulness of `P_N` for all `N ≥ 1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate

namespace Qatlib.Papers.AdaptiveFCS25.ShadowChannelAndTwirl

/-! ## Section 1: Two-qubit Pauli / Majorana matchgate twirl (Lemma 1 & Table I) -/

/-- Single-qubit Pauli labels `{I, X, Y, Z}`. -/
inductive Pauli1 : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := by intro x; cases x <;> simp

/-- Two-qubit Pauli labels `Pauli1 × Pauli1` (16 elements). -/
abbrev Pauli2 := Pauli1 × Pauli1

/-- Jordan–Wigner Majorana cardinality `|S| ∈ {0,1,2,3,4}` of each two-qubit
Pauli operator on qubits `(1, 2)` under `γ₁ = XI, γ₂ = YI, γ₃ = ZX, γ₄ = ZY`. -/
def pauli2Card : Pauli2 → ℕ
  | (.I, .I) => 0
  | (.X, .I) | (.Y, .I) | (.Z, .X) | (.Z, .Y) => 1
  | (.Z, .I) | (.I, .Z) | (.X, .X) | (.X, .Y) | (.Y, .X) | (.Y, .Y) => 2
  | (.I, .X) | (.I, .Y) | (.X, .Z) | (.Y, .Z) => 3
  | (.Z, .Z) => 4

/-- Sector sizes of the two-qubit Majorana cardinality partition match
`C(4, k) = 1, 4, 6, 4, 1`. -/
theorem pauli2Card_sector_size (k : ℕ) (hk : k ≤ 4) :
    (Finset.univ.filter fun p : Pauli2 => pauli2Card p = k).card = Nat.choose 4 k := by
  interval_cases k <;> decide

/-- Fourth-order two-qubit matchgate twirl tensor `T^{σ₁σ₂}_{σ₃σ₄}` of
Eq. (13), Eq. (D2), and Table I: equals `1 / C(4, k)` when input and output
share Majorana cardinality `k`, and `0` otherwise. -/
def matchgateTwirl2 (out inp : Pauli2) : ℝ :=
  if pauli2Card out = pauli2Card inp then (Nat.choose 4 (pauli2Card inp) : ℝ)⁻¹ else 0

theorem matchgateTwirl2_nonneg (p q : Pauli2) : 0 ≤ matchgateTwirl2 p q := by
  unfold matchgateTwirl2
  split_ifs
  · positivity
  · exact le_rfl

theorem matchgateTwirl2_symm (p q : Pauli2) :
    matchgateTwirl2 p q = matchgateTwirl2 q p := by
  unfold matchgateTwirl2
  by_cases h : pauli2Card p = pauli2Card q
  · simp [h]
  · have h' : pauli2Card q ≠ pauli2Card p := Ne.symm h
    simp [h, h']

/-- Every column of the two-qubit matchgate twirl `T` sums to `1` (Table I). -/
theorem matchgateTwirl2_col_sum (q : Pauli2) :
    ∑ p : Pauli2, matchgateTwirl2 p q = 1 := by
  unfold matchgateTwirl2
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hle : pauli2Card q ≤ 4 := by
    rcases q with ⟨a, b⟩
    cases a <;> cases b <;> decide
  rw [pauli2Card_sector_size (pauli2Card q) hle]
  have hpos : (0 : ℝ) < (Nat.choose 4 (pauli2Card q) : ℝ) := by
    exact_mod_cast Nat.choose_pos hle
  exact mul_inv_cancel₀ hpos.ne'

/-- Every row of `T` sums to `1` (doubly stochastic). -/
theorem matchgateTwirl2_row_sum (p : Pauli2) :
    ∑ q : Pauli2, matchgateTwirl2 p q = 1 := by
  simpa [matchgateTwirl2_symm] using matchgateTwirl2_col_sum p

/-- Projection property `T² = T` of the two-qubit matchgate twirl (App. E,
Eq. (E1)). -/
theorem matchgateTwirl2_idempotent (p r : Pauli2) :
    ∑ q : Pauli2, matchgateTwirl2 p q * matchgateTwirl2 q r = matchgateTwirl2 p r := by
  by_cases hpr : pauli2Card p = pauli2Card r
  · have hsum :
        ∑ q : Pauli2, matchgateTwirl2 p q * matchgateTwirl2 q r =
          (Nat.choose 4 (pauli2Card r) : ℝ)⁻¹ * ∑ q : Pauli2, matchgateTwirl2 q r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold matchgateTwirl2
      by_cases hqr : pauli2Card q = pauli2Card r
      · have hpq : pauli2Card p = pauli2Card q := hpr.trans hqr.symm
        simp [hpq, hqr]
      · have hpq : pauli2Card p ≠ pauli2Card q := fun h => hqr (h.symm.trans hpr)
        simp [hpq, hqr]
    rw [hsum, matchgateTwirl2_col_sum, mul_one]
    simp [matchgateTwirl2, hpr]
  · have hzero :
        ∑ q : Pauli2, matchgateTwirl2 p q * matchgateTwirl2 q r = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      unfold matchgateTwirl2
      by_cases hpq : pauli2Card p = pauli2Card q
      · have hqr : pauli2Card q ≠ pauli2Card r := fun h => hpr (hpq.trans h)
        simp [hpq, hqr]
      · simp [hpq]
    rw [hzero]
    simp [matchgateTwirl2, hpr]

/-- Concrete Table I values for all five cardinality sectors (`1, 1/4, 1/6, 1/4, 1`). -/
theorem matchgateTwirl2_tableI_sectors :
    matchgateTwirl2 (.I, .I) (.I, .I) = 1 ∧
    matchgateTwirl2 (.X, .I) (.Z, .Y) = 1 / 4 ∧
    matchgateTwirl2 (.X, .Y) (.Z, .I) = 1 / 6 ∧
    matchgateTwirl2 (.I, .X) (.Y, .Z) = 1 / 4 ∧
    matchgateTwirl2 (.Z, .Z) (.Z, .Z) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [matchgateTwirl2, pauli2Card, Nat.choose]

/-- **Erratum `e001` (Table I caption typo)**: The caption of Table I (p. 14)
asserts `T^{XY}_{YZ} = 1/6`, whereas `XY` has Majorana cardinality `2` and `YZ`
has Majorana cardinality `3`, so `T^{XY}_{YZ} = 0` (consistent with the blank
entry in Table I itself and Eq. (D2)). -/
theorem erratum_e001_tableI_caption_refutation :
    matchgateTwirl2 (.X, .Y) (.Y, .Z) = 0 ∧
    matchgateTwirl2 (.X, .Y) (.Y, .Z) ≠ 1 / 6 := by
  have h : matchgateTwirl2 (.X, .Y) (.Y, .Z) = 0 := by
    simp [matchgateTwirl2, pauli2Card]
  exact ⟨h, by rw [h]; norm_num⟩

/-! ### Majorana adjoint & Jordan–Wigner phase signs (App. D, Eqs. (D7), (D12)–(D14)) -/

/-- Sign `(-1)^{k(k-1)/2}` in `γ_S† = (-1)^{|S|(|S|-1)/2} γ_S` (Eq. (D7)). -/
def majoranaAdjointSign (k : ℕ) : ℝ := (-1 : ℝ) ^ (k * (k - 1) / 2)

/-- Sign `(-1)^{⌊k/2⌋}` in `|γ_S, γ_S⟩⟩ = (-1)^{⌊|S|/2⌋} |P_S, P_S⟩⟩` (Eq. (D12)). -/
def majoranaPauliSqSign (k : ℕ) : ℝ := (-1 : ℝ) ^ (k / 2)

/-- Exact sign cancellation `(-1)^{k(k-1)/2} (-1)^{⌊k/2⌋} = 1` of Eqs. (D13)–(D14)
for every cardinality `k : ℕ`. -/
theorem majorana_adjoint_pauli_sign_cancel (k : ℕ) :
    majoranaAdjointSign k * majoranaPauliSqSign k = 1 := by
  unfold majoranaAdjointSign majoranaPauliSqSign
  rw [← pow_add]
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (q + q) * (q + q - 1) / 2 + (q + q) / 2 = q * (q + q) := by
      cases q with
      | zero => simp
      | succ m =>
        have hsub : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
        have hmul : (m + 1 + (m + 1)) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
        have hdiv2 : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
        rw [hsub, hmul, Nat.mul_div_right _ (by omega), hdiv2]
        ring
    rw [h1]
    have hev : Even (q * (q + q)) := ⟨q * q, by ring⟩
    exact hev.neg_one_pow
  · have h1 : (2 * q + 1) * (2 * q + 1 - 1) / 2 + (2 * q + 1) / 2 = 2 * q * (q + 1) := by
      have hsub : 2 * q + 1 - 1 = 2 * q := by omega
      have hmul : (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) := by ring
      have hdiv : (2 * q + 1) / 2 = q := by omega
      rw [hsub, hmul, Nat.mul_div_right _ (by omega), hdiv]
      ring
    rw [h1]
    have hev : Even (2 * q * (q + 1)) := ⟨q * (q + 1), by ring⟩
    exact hev.neg_one_pow

/-! ### General-`n` Lemma 1 matchgate moments (`E^(1)`, `E^(2)`, `E^(3)`) -/

/-- General-`n` second-moment twirl weight `C(2n, k)⁻¹` of Lemma 1 Eq. (6). -/
def twirl2Weight (n k : ℕ) : ℝ := (Nat.choose (2 * n) k : ℝ)⁻¹

/-- Exact `E^(2)` superoperator matrix on the doubled Majorana basis
`Finset (Fin (2*n))` from Lemma 1 Eq. (6). -/
def matchgateTwirl2N (n : ℕ) (S S' : Finset (Fin (2 * n))) : ℝ :=
  if S.card = S'.card then twirl2Weight n S'.card else 0

/-- Sector cardinality `|{S ⊆ Fin (2n) : |S| = k}| = C(2n, k)`. -/
theorem card_powersetCard_majorana (n k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin (2 * n)) => S.card = k).card =
      Nat.choose (2 * n) k := by
  have hEq :
      (Finset.univ.filter fun S : Finset (Fin (2 * n)) => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin (2 * n))) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Lemma 1 Eq. (6): the `n`-qubit matchgate second-moment twirl `E^(2)` is a
doubly-stochastic orthogonal projection on the doubled Majorana basis. -/
theorem matchgateTwirl2N_col_sum (n : ℕ) (S' : Finset (Fin (2 * n))) :
    ∑ S : Finset (Fin (2 * n)), matchgateTwirl2N n S S' = 1 := by
  unfold matchgateTwirl2N twirl2Weight
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_powersetCard_majorana]
  have hle : S'.card ≤ 2 * n := by
    simpa using Finset.card_le_univ S'
  have hpos : (0 : ℝ) < (Nat.choose (2 * n) S'.card : ℝ) := by
    exact_mod_cast Nat.choose_pos hle
  exact mul_inv_cancel₀ hpos.ne'

theorem matchgateTwirl2N_idempotent (n : ℕ) (S₁ S₃ : Finset (Fin (2 * n))) :
    ∑ S₂ : Finset (Fin (2 * n)), matchgateTwirl2N n S₁ S₂ * matchgateTwirl2N n S₂ S₃ =
      matchgateTwirl2N n S₁ S₃ := by
  by_cases h13 : S₁.card = S₃.card
  · have hsum :
        ∑ S₂ : Finset (Fin (2 * n)), matchgateTwirl2N n S₁ S₂ * matchgateTwirl2N n S₂ S₃ =
          twirl2Weight n S₃.card * ∑ S₂ : Finset (Fin (2 * n)), matchgateTwirl2N n S₂ S₃ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₂ _ => ?_
      unfold matchgateTwirl2N
      by_cases h23 : S₂.card = S₃.card
      · have h12 : S₁.card = S₂.card := h13.trans h23.symm
        simp [h12, h23]
      · have h12 : S₁.card ≠ S₂.card := fun h => h23 (h.symm.trans h13)
        simp [h12, h23]
    rw [hsum, matchgateTwirl2N_col_sum, mul_one]
    simp [matchgateTwirl2N, h13]
  · have hzero :
        ∑ S₂ : Finset (Fin (2 * n)), matchgateTwirl2N n S₁ S₂ * matchgateTwirl2N n S₂ S₃ = 0 := by
      refine Finset.sum_eq_zero fun S₂ _ => ?_
      unfold matchgateTwirl2N
      by_cases h12 : S₁.card = S₂.card
      · have h23 : S₂.card ≠ S₃.card := fun h => h13 (h12.trans h)
        simp [h12, h23]
      · simp [h12]
    rw [hzero]
    simp [matchgateTwirl2N, h13]

/-- Global FCS shadow eigenvalue `α_{S, FCS} = C(n, k/2) / C(2n, k)` for an
even `k`-local Majorana string on `n` qubits (from Lemma 1 Eq. (6) contracted
with the `C(n, k/2)` Pauli-`Z` strings of Majorana cardinality `k`). -/
def fcsAlpha (n k : ℕ) : ℝ :=
  (Nat.choose n (k / 2) : ℝ) / (Nat.choose (2 * n) k : ℝ)

/-- For 2-local Majorana strings (`k = 2`), global FCS gives
`α_{S, FCS} = 1 / (2n - 1)`. -/
theorem fcsAlpha_two_local (n : ℕ) (hn : 1 ≤ n) :
    fcsAlpha n 2 = 1 / (2 * (n : ℝ) - 1) := by
  unfold fcsAlpha
  have h1 : (2 : ℕ) / 2 = 1 := rfl
  rw [h1, Nat.choose_one_right, Nat.choose_two_right]
  have h2n : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
    have : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [h2n]
  have hcast : ((n * (2 * n - 1) : ℕ) : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, h2n1]

/-- Multinomial normalization count of the third-moment matchgate invariant
`|R(k₁, k₂, k₃)⟩⟩` in Lemma 1 Eq. (7): the number of ordered disjoint triples
`(A, B, C)` of subsets of `Fin (2n)` with cardinalities `(k₁, k₂, k₃)` is
`C(2n, k₁) * C(2n - k₁, k₂) * C(2n - k₁ - k₂, k₃)`, matching the multinomial
coefficient `(2n)! / (k₁! k₂! k₃! (2n - k₁ - k₂ - k₃)!)`. -/
def multinomialTripleCount (m k1 k2 k3 : ℕ) : ℕ :=
  Nat.choose m k1 * Nat.choose (m - k1) k2 * Nat.choose (m - k1 - k2) k3

theorem multinomialTripleCount_mul_factorials (m k1 k2 k3 : ℕ) (h : k1 + k2 + k3 ≤ m) :
    multinomialTripleCount m k1 k2 k3 *
      (Nat.factorial k1 * Nat.factorial k2 * Nat.factorial k3 *
        Nat.factorial (m - k1 - k2 - k3)) = Nat.factorial m := by
  unfold multinomialTripleCount
  have h1 : k1 ≤ m := by omega
  have h2 : k2 ≤ m - k1 := by omega
  have h3 : k3 ≤ m - k1 - k2 := by omega
  have e1 := Nat.choose_mul_factorial_mul_factorial h1
  have e2 := Nat.choose_mul_factorial_mul_factorial h2
  have e3 := Nat.choose_mul_factorial_mul_factorial h3
  calc
    Nat.choose m k1 * Nat.choose (m - k1) k2 * Nat.choose (m - k1 - k2) k3 *
        (Nat.factorial k1 * Nat.factorial k2 * Nat.factorial k3 *
          Nat.factorial (m - k1 - k2 - k3))
      = Nat.choose m k1 * Nat.factorial k1 *
          (Nat.choose (m - k1) k2 * Nat.factorial k2 *
            (Nat.choose (m - k1 - k2) k3 * Nat.factorial k3 *
              Nat.factorial (m - k1 - k2 - k3))) := by ring
    _ = Nat.choose m k1 * Nat.factorial k1 *
          (Nat.choose (m - k1) k2 * Nat.factorial k2 *
            Nat.factorial (m - k1 - k2)) := by rw [e3]
    _ = Nat.choose m k1 * Nat.factorial k1 * Nat.factorial (m - k1) := by rw [e2]
    _ = Nat.factorial m := e1

theorem multinomialTripleCount_pos (m k1 k2 k3 : ℕ) (h : k1 + k2 + k3 ≤ m) :
    0 < multinomialTripleCount m k1 k2 k3 := by
  unfold multinomialTripleCount
  exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    (Nat.choose_pos (by omega))

/-! ## Section 2: Symplectic Pauli commutation & Shadow Channel (Apps. B–C) -/

/-- Binary symplectic label `Fin n → Bool × Bool` for an `n`-qubit Pauli string
(up to phase), where `(x_k, z_k)` encodes `I = (F,F), X = (T,F), Z = (F,T),
Y = (T,T)`. Every single-qubit Pauli product belongs to the depth-1 matchgate
group `M_n`. -/
abbrev PauliLabel (n : ℕ) := Fin n → Bool × Bool

/-- Symplectic inner product of two `n`-qubit Pauli labels: `false` iff the
corresponding Pauli strings commute, `true` iff they anticommute. -/
def pauliSymplecticInner {n : ℕ} (p q : PauliLabel n) : Bool :=
  (List.finRange n).foldl
    (fun acc k => acc ^^ (((p k).1 && (q k).2) ^^ ((p k).2 && (q k).1))) false

/-- Single-qubit Pauli label supported on qubit `k` with `(x, z)` bits. -/
def singleQubitPauli {n : ℕ} (k : Fin n) (x z : Bool) : PauliLabel n :=
  fun j => if j = k then (x, z) else (false, false)

private theorem foldl_xor_single {n : ℕ} (f : Fin n → Bool) (k : Fin n)
    (hf : ∀ j, j ≠ k → f j = false) :
    (List.finRange n).foldl (fun acc j => acc ^^ f j) false = f k := by
  have hgen : ∀ (l : List (Fin n)) (init : Bool),
      l.Nodup →
      l.foldl (fun acc j => acc ^^ f j) init =
        if k ∈ l then init ^^ f k else init := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a t ih =>
      intro init hnd
      rcases List.nodup_cons.mp hnd with ⟨ha_not, ht_nd⟩
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih _ ht_nd]
      by_cases hak : k = a
      · subst hak
        simp [ha_not]
      · have hfa : f a = false := hf a (Ne.symm hak)
        simp [hak, hfa]
  have h := hgen (List.finRange n) false (List.nodup_finRange n)
  simpa [List.mem_finRange] using h

/-- The symplectic inner product with a single-qubit Pauli supported at `k`
reads off the single site `k`. -/
theorem pauliSymplecticInner_single {n : ℕ} (p : PauliLabel n) (k : Fin n) (x z : Bool) :
    pauliSymplecticInner p (singleQubitPauli k x z) =
      (((p k).1 && z) ^^ ((p k).2 && x)) := by
  unfold pauliSymplecticInner
  have h := foldl_xor_single
    (fun j => ((p j).1 && (singleQubitPauli k x z j).2) ^^
              ((p j).2 && (singleQubitPauli k x z j).1)) k (by
      intro j hj
      simp [singleQubitPauli, hj])
  simpa [singleQubitPauli] using h

/-- Every non-identity `n`-qubit Pauli string anticommutes with a single-qubit
Pauli (a depth-1 matchgate). -/
theorem exists_single_pauli_anticommute {n : ℕ} {p : PauliLabel n}
    (hp : p ≠ fun _ => (false, false)) :
    ∃ (k : Fin n) (x z : Bool),
      pauliSymplecticInner p (singleQubitPauli k x z) = true := by
  have hex : ∃ k : Fin n, p k ≠ (false, false) := by
    by_contra h
    push Not at h
    exact hp (funext h)
  rcases hex with ⟨k, hk⟩
  rcases hpk : p k with ⟨px, pz⟩
  cases px <;> cases pz
  · exfalso; exact hk hpk
  · exact ⟨k, true, false, by rw [pauliSymplecticInner_single, hpk]; rfl⟩
  · exact ⟨k, false, true, by rw [pauliSymplecticInner_single, hpk]; rfl⟩
  · exact ⟨k, true, false, by rw [pauliSymplecticInner_single, hpk]; rfl⟩

/-- **Repaired App. B Eq. (B4)**: For any two distinct Pauli / Majorana labels
`p ≠ q`, there exists a single-qubit Pauli `r` (hence a depth-1 matchgate)
having opposite commutation signs with `p` and `q`, which produces the `-1`
factor in Eq. (B7) and kills off-diagonal shadow-channel matrix elements. -/
theorem pauli_b4_repaired {n : ℕ} {p q : PauliLabel n} (hpq : p ≠ q) :
    ∃ r : PauliLabel n, pauliSymplecticInner p r ≠ pauliSymplecticInner q r := by
  have hex : ∃ k : Fin n, p k ≠ q k := by
    by_contra h
    push Not at h
    exact hpq (funext h)
  rcases hex with ⟨k, hk⟩
  rcases hpk : p k with ⟨px, pz⟩
  rcases hqk : q k with ⟨qx, qz⟩
  by_cases hx : px ≠ qx
  · refine ⟨singleQubitPauli k false true, ?_⟩
    rw [pauliSymplecticInner_single, pauliSymplecticInner_single, hpk, hqk]
    cases px <;> cases qx <;> simp_all
  · have hz : pz ≠ qz := by
      intro heq
      apply hk
      rw [hpk, hqk]
      exact Prod.ext (by simpa using hx) heq
    refine ⟨singleQubitPauli k true false, ?_⟩
    rw [pauliSymplecticInner_single, pauliSymplecticInner_single, hpk, hqk]
    cases pz <;> cases qz <;> simp_all

/-- Literal asymmetric Eq. (B4) fails when `q` is the identity label (`S' = ∅`,
`γ_∅ = I`) since no Pauli anticommutes with `I`; the symmetric form
`pauli_b4_repaired` (which still yields `-1` in Eq. (B7)) repairs this edge case. -/
theorem pauli_b4_empty_identity_cannot_anticommute {n : ℕ} (r : PauliLabel n) :
    pauliSymplecticInner (fun _ => (false, false)) r = false := by
  unfold pauliSymplecticInner
  have h : ∀ (l : List (Fin n)),
      l.foldl (fun acc (k : Fin n) =>
        acc ^^ ((false && (r k).2) ^^ (false && (r k).1))) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih => simp
  exact h (List.finRange n)

/-! ### Exact finite-ensemble shadow channel diagonalization & variance (Apps. B–C) -/

/-- Computational-basis rank-1 projector `|b⟩⟨b|` on `Matrix α α ℂ`. -/
def ketBra {α : Type*} [DecidableEq α] (b : α) : Matrix α α ℂ :=
  Matrix.of fun i j => if i = b ∧ j = b then 1 else 0

theorem ketBra_conjTranspose {α : Type*} [DecidableEq α] (b : α) :
    (ketBra b)ᴴ = ketBra b := by
  ext i j
  simp only [ketBra, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hi : i = b <;> by_cases hj : j = b <;> simp [hi, hj]

theorem trace_mul_ketBra {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (b : α) :
    Matrix.trace (A * ketBra b) = A b b := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketBra, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Finite-ensemble classical shadow channel of Eq. (8) / Eq. (B2):
`M_d(A) = (1 / M) ∑_{m} ∑_{b} ⟨b| U_m A U_m† |b⟩ U_m† |b⟩⟨b| U_m`. -/
noncomputable def shadowChannel {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (A : Matrix α α ℂ) : Matrix α α ℂ :=
  ((M : ℂ)⁻¹) • ∑ m : Fin M, ∑ b : α,
    ((U m * A * (U m)ᴴ) b b) • ((U m)ᴴ * ketBra b * U m)

theorem shadowChannel_add {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (A B : Matrix α α ℂ) :
    shadowChannel U (A + B) = shadowChannel U A + shadowChannel U B := by
  unfold shadowChannel
  rw [← smul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_smul]

theorem shadowChannel_smul {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (c : ℂ) (A : Matrix α α ℂ) :
    shadowChannel U (c • A) = c • shadowChannel U A := by
  unfold shadowChannel
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_assoc]

/-- Trace inner product `Tr(Bᴴ * M_d(A))` of the shadow channel (App. B, Eq. (B5)). -/
theorem trace_conjTranspose_shadowChannel {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (A B : Matrix α α ℂ) :
    Matrix.trace (Bᴴ * shadowChannel U A) =
      (M : ℂ)⁻¹ * ∑ m : Fin M, ∑ b : α,
        (U m * A * (U m)ᴴ) b b * (U m * Bᴴ * (U m)ᴴ) b b := by
  unfold shadowChannel
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  calc
    Matrix.trace (Bᴴ * ((U m)ᴴ * ketBra b * U m))
      = Matrix.trace (Bᴴ * (U m)ᴴ * ketBra b * U m) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (U m * (Bᴴ * (U m)ᴴ * ketBra b)) := Matrix.trace_mul_comm _ (U m)
    _ = Matrix.trace ((U m * Bᴴ * (U m)ᴴ) * ketBra b) := by simp [Matrix.mul_assoc]
    _ = (U m * Bᴴ * (U m)ᴴ) b b := trace_mul_ketBra _ b

/-- **Computational-basis bitflip absorption (App. B, Eqs. (B2)–(B3))**:
If for every computational basis state `b : α` there exists a unitary `X_b`
sending `|b₀⟩ ↦ |b⟩` (i.e. `X_b * ketBra b₀ * X_bᴴ = ketBra b`) under which
the ensemble `U` is left-invariant (`U (π m) = X_bᴴ * U m`), then all `|α|`
computational-basis terms collapse to `|α|` times the `|b₀⟩` vacuum term. -/
theorem shadowChannel_absorb_bitflips {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α)
    (hbit : ∀ b : α, ∃ (X : Matrix α α ℂ) (perm : Fin M ≃ Fin M),
      X * ketBra b0 * Xᴴ = ketBra b ∧
      (∀ m, U (perm m) = Xᴴ * U m))
    (A : Matrix α α ℂ) :
    shadowChannel U A =
      ((Fintype.card α : ℂ) * (M : ℂ)⁻¹) • ∑ m : Fin M,
        ((U m * A * (U m)ᴴ) b0 b0) • ((U m)ᴴ * ketBra b0 * U m) := by
  unfold shadowChannel
  rw [Finset.sum_comm]
  have hterm : ∀ b : α,
      ∑ m : Fin M, ((U m * A * (U m)ᴴ) b b) • ((U m)ᴴ * ketBra b * U m) =
      ∑ m : Fin M, ((U m * A * (U m)ᴴ) b0 b0) • ((U m)ᴴ * ketBra b0 * U m) := by
    intro b
    rcases hbit b with ⟨X, perm, hXket, hUperm⟩
    conv_rhs => rw [← Equiv.sum_comp perm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdiag : (U (perm m) * A * (U (perm m))ᴴ) b0 b0 = (U m * A * (U m)ᴴ) b b := by
      rw [← trace_mul_ketBra (U (perm m) * A * (U (perm m))ᴴ) b0,
          ← trace_mul_ketBra (U m * A * (U m)ᴴ) b,
          hUperm m, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Matrix.trace (Xᴴ * U m * A * ((U m)ᴴ * X) * ketBra b0)
          = Matrix.trace (Xᴴ * (U m * A * (U m)ᴴ * (X * ketBra b0))) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((U m * A * (U m)ᴴ * (X * ketBra b0)) * Xᴴ) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((U m * A * (U m)ᴴ) * (X * ketBra b0 * Xᴴ)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((U m * A * (U m)ᴴ) * ketBra b) := by rw [hXket]
    have hproj : (U (perm m))ᴴ * ketBra b0 * U (perm m) = (U m)ᴴ * ketBra b * U m := by
      rw [hUperm m, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hXket]
      simp [Matrix.mul_assoc]
    rw [hdiag, hproj]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul, mul_comm]

/-- **Off-diagonal vanishing by Pauli sign-flip invariance (App. B, Eqs. (B5)–(B7))**:
If the ensemble `U` is right-invariant under a unitary `P` satisfying
`P * A * Pᴴ = sA • A` and `P * Bᴴ * Pᴴ = sB • Bᴴ` with `sA * sB = -1`, then
`Tr(Bᴴ * M_d(A)) = 0`. -/
theorem shadowChannel_offdiag_zero {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (A B P : Matrix α α ℂ)
    (perm : Fin M ≃ Fin M) (sA sB : ℂ)
    (hU : ∀ m, U (perm m) = U m * P)
    (hA : P * A * Pᴴ = sA • A)
    (hB : P * Bᴴ * Pᴴ = sB • Bᴴ)
    (hsign : sA * sB = -1) :
    Matrix.trace (Bᴴ * shadowChannel U A) = 0 := by
  have hEq : Matrix.trace (Bᴴ * shadowChannel U A) =
      -Matrix.trace (Bᴴ * shadowChannel U A) := by
    rw [trace_conjTranspose_shadowChannel]
    conv_lhs => rw [← Equiv.sum_comp perm]
    have hsum :
        ∑ m : Fin M, ∑ b : α,
          (U (perm m) * A * (U (perm m))ᴴ) b b * (U (perm m) * Bᴴ * (U (perm m))ᴴ) b b =
        (sA * sB) * ∑ m : Fin M, ∑ b : α,
          (U m * A * (U m)ᴴ) b b * (U m * Bᴴ * (U m)ᴴ) b b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hU m, Matrix.conjTranspose_mul]
      have h1 : U m * P * A * (Pᴴ * (U m)ᴴ) = sA • (U m * A * (U m)ᴴ) := by
        calc
          U m * P * A * (Pᴴ * (U m)ᴴ) = U m * (P * A * Pᴴ) * (U m)ᴴ := by
            simp [Matrix.mul_assoc]
          _ = U m * (sA • A) * (U m)ᴴ := by rw [hA]
          _ = sA • (U m * A * (U m)ᴴ) := by simp
      have h2 : U m * P * Bᴴ * (Pᴴ * (U m)ᴴ) = sB • (U m * Bᴴ * (U m)ᴴ) := by
        calc
          U m * P * Bᴴ * (Pᴴ * (U m)ᴴ) = U m * (P * Bᴴ * Pᴴ) * (U m)ᴴ := by
            simp [Matrix.mul_assoc]
          _ = U m * (sB • Bᴴ) * (U m)ᴴ := by rw [hB]
          _ = sB • (U m * Bᴴ * (U m)ᴴ) := by simp
      rw [h1, h2, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsum, hsign]
    ring
  have h2 : (2 : ℂ) * Matrix.trace (Bᴴ * shadowChannel U A) = 0 := by
    linear_combination hEq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Real shadow eigenvalue `α_{S,d} := (1 / M) ∑_m |⟨b₀| U_m γ_S U_m† |b₀⟩|²`
of Eq. (9) for a finite brickwork matchgate ensemble `U`. -/
noncomputable def shadowEigenvalue {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α) (G : Matrix α α ℂ) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ m : Fin M, ‖(U m * G * (U m)ᴴ) b0 b0‖ ^ 2

theorem shadowEigenvalue_nonneg {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α) (G : Matrix α α ℂ) :
    0 ≤ shadowEigenvalue U b0 G := by
  unfold shadowEigenvalue
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Diagonal shadow-channel trace identity (App. B, Eq. (9))**:
Under computational-basis bitflip invariance, `(1 / |α|) Tr(Gᴴ M_d(G)) = α(G)`. -/
theorem shadowChannel_diag_trace_eq_eigenvalue {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α)
    (hbit : ∀ b : α, ∃ (X : Matrix α α ℂ) (perm : Fin M ≃ Fin M),
      X * ketBra b0 * Xᴴ = ketBra b ∧ (∀ m, U (perm m) = Xᴴ * U m))
    (G : Matrix α α ℂ) :
    ((Fintype.card α : ℂ)⁻¹) * Matrix.trace (Gᴴ * shadowChannel U G) =
      (shadowEigenvalue U b0 G : ℂ) := by
  rw [shadowChannel_absorb_bitflips U b0 hbit G]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  unfold shadowEigenvalue
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr : Matrix.trace (Gᴴ * ((U m)ᴴ * ketBra b0 * U m)) =
      (U m * Gᴴ * (U m)ᴴ) b0 b0 := by
    calc
      Matrix.trace (Gᴴ * ((U m)ᴴ * ketBra b0 * U m))
        = Matrix.trace ((Gᴴ * (U m)ᴴ * ketBra b0) * U m) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (U m * (Gᴴ * (U m)ᴴ * ketBra b0)) := Matrix.trace_mul_comm _ (U m)
      _ = Matrix.trace ((U m * Gᴴ * (U m)ᴴ) * ketBra b0) := by simp [Matrix.mul_assoc]
      _ = (U m * Gᴴ * (U m)ᴴ) b0 b0 := trace_mul_ketBra _ b0
  rw [htr]
  have hconj : (U m * Gᴴ * (U m)ᴴ) b0 b0 = starRingEnd ℂ ((U m * G * (U m)ᴴ) b0 b0) := by
    have hmat : (U m * G * (U m)ᴴ)ᴴ = U m * Gᴴ * (U m)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hmat, Matrix.conjTranspose_apply]
    rfl
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- **Majorana diagonalization of the depth-`d` shadow channel (Sec. III.A,
Eq. (9); App. B)**: Given an orthogonal operator basis `{E_S}` satisfying
`Tr(E_S'ᴴ E_S) = |α| δ_{S',S}`, bitflip invariance and Pauli sign-flip
invariance for every distinct pair `S ≠ S'` imply `M_d(E_S) = α_{S,d} E_S`. -/
theorem shadowChannel_majorana_eigen {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α) (E : β → Matrix α α ℂ)
    (hbasis : ∀ A : Matrix α α ℂ,
      A = ∑ S : β, (((Fintype.card α : ℂ)⁻¹ * Matrix.trace ((E S)ᴴ * A)) • E S))
    (hbit : ∀ b : α, ∃ (X : Matrix α α ℂ) (perm : Fin M ≃ Fin M),
      X * ketBra b0 * Xᴴ = ketBra b ∧ (∀ m, U (perm m) = Xᴴ * U m))
    (hoff : ∀ S S' : β, S' ≠ S → Matrix.trace ((E S')ᴴ * shadowChannel U (E S)) = 0)
    (S : β) :
    shadowChannel U (E S) = (shadowEigenvalue U b0 (E S) : ℂ) • E S := by
  conv_lhs => rw [hbasis (shadowChannel U (E S))]
  rw [Finset.sum_eq_single S]
  · rw [shadowChannel_diag_trace_eq_eigenvalue U b0 hbit (E S)]
  · intro S' _ hne
    rw [hoff S S' hne, mul_zero, zero_smul]
  · intro hnot; exact absurd (Finset.mem_univ S) hnot

/-- Single-shot ADFCS estimator `v(m, b) = α_{S,d}⁻¹ ⟨b| U_m γ_S U_m† |b⟩`
(with `M_d⁻¹(γ_S) = α_{S,d}⁻¹ γ_S`, Eqs. (10)–(11) & App. C). -/
noncomputable def adfcsEstimator {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α) (G : Matrix α α ℂ) (m : Fin M) (b : α) : ℂ :=
  ((shadowEigenvalue U b0 G : ℂ)⁻¹) * (U m * G * (U m)ᴴ) b b

/-- **Unbiasedness of the ADFCS estimator (Sec. III.A, Eq. (10))**:
When `M_d(G) = α G` with `α ≠ 0`, averaging `v(m, b)` over the uniform random
circuit `m` and Born outcome `b` (probability `⟨b| U_m ρ U_m† |b⟩`) recovers
`Tr(ρ G)` exactly. -/
theorem adfcsEstimator_unbiased {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α) (G ρ : Matrix α α ℂ)
    (heig : shadowChannel U G = (shadowEigenvalue U b0 G : ℂ) • G)
    (hα : shadowEigenvalue U b0 G ≠ 0) :
    (M : ℂ)⁻¹ * ∑ m : Fin M, ∑ b : α,
      (U m * ρ * (U m)ᴴ) b b * adfcsEstimator U b0 G m b = Matrix.trace (ρ * G) := by
  have htr : Matrix.trace (ρ * shadowChannel U G) =
      (M : ℂ)⁻¹ * ∑ m : Fin M, ∑ b : α,
        (U m * G * (U m)ᴴ) b b * (U m * ρ * (U m)ᴴ) b b := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      trace_conjTranspose_shadowChannel U G ρᴴ
  unfold adfcsEstimator
  have hfactor :
      (M : ℂ)⁻¹ * ∑ m : Fin M, ∑ b : α,
        (U m * ρ * (U m)ᴴ) b b *
          ((shadowEigenvalue U b0 G : ℂ)⁻¹ * (U m * G * (U m)ᴴ) b b) =
      (shadowEigenvalue U b0 G : ℂ)⁻¹ *
        ((M : ℂ)⁻¹ * ∑ m : Fin M, ∑ b : α,
          (U m * G * (U m)ᴴ) b b * (U m * ρ * (U m)ᴴ) b b) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hfactor, ← htr, heig, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
  have hαC : (shadowEigenvalue U b0 G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [inv_mul_cancel₀ hαC, one_mul]

/-- **State-averaged second moment & variance bound (Sec. III.A, Eq. (11);
App. C, Eqs. (C1)–(C4))**: For any state distribution whose average state is
maximally mixed (`E_ρ[ρ] = |α|⁻¹ I`, where `U_m (|α|⁻¹ I) U_m† = |α|⁻¹ I`),
the state-averaged expected squared magnitude equals `1 / α_{S,d}` exactly,
so `E_ρ[Var[v]] ≤ E_ρ[E[|v|²]] = 1 / α_{S,d}` (with equality whenever
`Tr(ρ G) = 0`). -/
theorem adfcsEstimator_state_avg_second_moment {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {M : ℕ}
    (U : Fin M → Matrix α α ℂ) (b0 : α) (G : Matrix α α ℂ)
    (hbit : ∀ b : α, ∃ (X : Matrix α α ℂ) (perm : Fin M ≃ Fin M),
      X * ketBra b0 * Xᴴ = ketBra b ∧ (∀ m, U (perm m) = Xᴴ * U m))
    (hα : 0 < shadowEigenvalue U b0 G) :
    (Fintype.card α : ℝ)⁻¹ * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∑ b : α,
      ‖adfcsEstimator U b0 G m b‖ ^ 2) = (shadowEigenvalue U b0 G)⁻¹ := by
  have hcol : ∀ b : α,
      ∑ m : Fin M, ‖(U m * G * (U m)ᴴ) b b‖ ^ 2 =
      ∑ m : Fin M, ‖(U m * G * (U m)ᴴ) b0 b0‖ ^ 2 := by
    intro b
    rcases hbit b with ⟨X, perm, hXket, hUperm⟩
    conv_rhs => rw [← Equiv.sum_comp perm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdiag : (U (perm m) * G * (U (perm m))ᴴ) b0 b0 = (U m * G * (U m)ᴴ) b b := by
      rw [← trace_mul_ketBra (U (perm m) * G * (U (perm m))ᴴ) b0,
          ← trace_mul_ketBra (U m * G * (U m)ᴴ) b,
          hUperm m, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Matrix.trace (Xᴴ * U m * G * ((U m)ᴴ * X) * ketBra b0)
          = Matrix.trace (Xᴴ * (U m * G * (U m)ᴴ * (X * ketBra b0))) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((U m * G * (U m)ᴴ * (X * ketBra b0)) * Xᴴ) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((U m * G * (U m)ᴴ) * (X * ketBra b0 * Xᴴ)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((U m * G * (U m)ᴴ) * ketBra b) := by rw [hXket]
    rw [hdiag]
  have hnorm : ∀ m b,
      ‖adfcsEstimator U b0 G m b‖ ^ 2 =
        (shadowEigenvalue U b0 G)⁻¹ ^ 2 * ‖(U m * G * (U m)ᴴ) b b‖ ^ 2 := by
    intro m b
    unfold adfcsEstimator
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hα0 : shadowEigenvalue U b0 G ≠ 0 := hα.ne'
  have hsum :
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖(U m * G * (U m)ᴴ) b0 b0‖ ^ 2 =
        shadowEigenvalue U b0 G := rfl
  calc
    (Fintype.card α : ℝ)⁻¹ *
        ((M : ℝ)⁻¹ * ((shadowEigenvalue U b0 G)⁻¹ ^ 2 *
          ((Fintype.card α : ℝ) * ∑ m : Fin M, ‖(U m * G * (U m)ᴴ) b0 b0‖ ^ 2)))
      = ((Fintype.card α : ℝ)⁻¹ * (Fintype.card α : ℝ)) *
          ((shadowEigenvalue U b0 G)⁻¹ ^ 2 *
            ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖(U m * G * (U m)ᴴ) b0 b0‖ ^ 2)) := by ring
    _ = 1 * ((shadowEigenvalue U b0 G)⁻¹ ^ 2 * shadowEigenvalue U b0 G) := by
          rw [inv_mul_cancel₀ hd, hsum]
    _ = (shadowEigenvalue U b0 G)⁻¹ := by field_simp [hα0]

/-- Variance bound `Var[v] = E[|v|²] - |E[v]|² ≤ E[|v|²] = 1 / α_{S,d}` (Eq. (11)),
with equality when `Tr(ρ γ_S) = 0`. -/
theorem adfcs_variance_le_inv_alpha (α secondMoment meanSq : ℝ)
    (h2 : secondMoment = α⁻¹) (hm : 0 ≤ meanSq) :
    secondMoment - meanSq ≤ α⁻¹ := by
  linarith

/-- **Chebyshev sample-complexity bound (Sec. III.A, p. 5 & Theorem 1)**:
For any finite empirical-mean distribution with variance at most `V / N_shots`
where `V ≤ 1 / α`, choosing `N_shots ≥ 1 / (α ε² δ)` makes the probability of
error `≥ ε` at most `δ`. -/
theorem adfcs_chebyshev_sample_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw_nonneg : ∀ ω, 0 ≤ w ω)
    (x : Ω → ℝ) (μ α ε δ : ℝ) (Nshots : ℕ)
    (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ)
    (hvar : ∑ ω : Ω, w ω * (x ω - μ) ^ 2 ≤ α⁻¹ / (Nshots : ℝ))
    (hN : (1 : ℝ) / (α * ε ^ 2 * δ) ≤ (Nshots : ℝ)) :
    ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |x ω - μ|), w ω ≤ δ := by
  have hNpos : (0 : ℝ) < (Nshots : ℝ) := by
    have hpos : (0 : ℝ) < 1 / (α * ε ^ 2 * δ) := by positivity
    linarith
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  have hmarkov :
      ε ^ 2 * ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |x ω - μ|), w ω ≤
        ∑ ω : Ω, w ω * (x ω - μ) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |x ω - μ|), ε ^ 2 * w ω
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |x ω - μ|), w ω * (x ω - μ) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hge : ε ≤ |x ω - μ| := (Finset.mem_filter.mp hω).2
          have hsq : ε ^ 2 ≤ (x ω - μ) ^ 2 := by
            rw [← sq_abs (x ω - μ)]
            nlinarith [hge]
          nlinarith [hw_nonneg ω]
      _ ≤ ∑ ω : Ω, w ω * (x ω - μ) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro ω _ _
          exact mul_nonneg (hw_nonneg ω) (sq_nonneg _)
  have hbound : α⁻¹ / (Nshots : ℝ) ≤ ε ^ 2 * δ := by
    rw [div_le_iff₀ hNpos]
    have hmul := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ α * ε ^ 2 * δ)
    have h1 : (α * ε ^ 2 * δ) * (1 / (α * ε ^ 2 * δ)) = 1 := by
      field_simp [hα.ne', hε.ne', hδ.ne']
    rw [h1] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
    have h2 : α⁻¹ * (α * ε ^ 2 * δ * (Nshots : ℝ)) = ε ^ 2 * δ * (Nshots : ℝ) := by
      field_simp [hα.ne']
    nlinarith [h2]
  have htot : ε ^ 2 * ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |x ω - μ|), w ω ≤ ε ^ 2 * δ :=
    le_trans hmarkov (le_trans hvar hbound)
  exact le_of_mul_le_mul_left htot hε2

/-! ## Section 3: PTM normalization, Erratum `e001`, and MPO bond dimension -/

/-- Normalized PTM Hilbert–Schmidt inner product `⟨⟨A|B⟩⟩ = Tr(A†B) / √(Tr(A†A)Tr(B†B))`
as defined in Sec. II (p. 3). -/
noncomputable def ptmInner {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) : ℂ :=
  Matrix.trace (Aᴴ * B) /
    (Real.sqrt ((Matrix.trace (Aᴴ * A)).re * (Matrix.trace (Bᴴ * B)).re) : ℂ)

/-- **Repaired Lemma 2 (PTM normalization)**: For any `n`-qubit unitary `U` on
dimension `2^n` and any Pauli operator `P` (`Pᴴ P = I`, so `Tr(Pᴴ P) = 2^n`),
since `|0⟩⟨0|` has unit Hilbert–Schmidt norm `Tr((|0⟩⟨0|)²) = 1`, we have
`|⟨⟨0| U |P⟩⟩|² = 2^{-n} |⟨0| U P U† |0⟩|²`, so the true conversion factor is
`2^n` (NOT `2^(2n)` as in Lemma 2 / Eqs. (D1),(D10),(D15), and NOT `1` as in
Eqs. (12),(14),(D16)). -/
theorem ptm_vacuum_pauli_contraction {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (hcard : Fintype.card α = 2 ^ n)
    (b0 : α) (U P : Matrix α α ℂ)
    (hU : Uᴴ * U = 1) (hP : Pᴴ * P = 1) :
    (2 : ℝ) ^ n * ‖ptmInner (ketBra b0) (U * P * Uᴴ)‖ ^ 2 =
      ‖(U * P * Uᴴ) b0 b0‖ ^ 2 := by
  have htr0 : Matrix.trace ((ketBra b0)ᴴ * ketBra b0) = 1 := by
    rw [ketBra_conjTranspose, trace_mul_ketBra]
    simp [ketBra]
  have htrP : Matrix.trace ((U * P * Uᴴ)ᴴ * (U * P * Uᴴ)) = (2 ^ n : ℂ) := by
    have hmul : (U * P * Uᴴ)ᴴ * (U * P * Uᴴ) = U * (Pᴴ * (Uᴴ * U) * P) * Uᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, hU, Matrix.mul_one, hP, Matrix.mul_one]
    calc
      Matrix.trace (U * Uᴴ) = Matrix.trace (Uᴴ * U) := Matrix.trace_mul_comm U Uᴴ
      _ = Matrix.trace (1 : Matrix α α ℂ) := by rw [hU]
      _ = (Fintype.card α : ℂ) := by simp [Matrix.trace]
      _ = (2 ^ n : ℂ) := by rw [hcard]; push_cast; rfl
  have hnum : Matrix.trace ((ketBra b0)ᴴ * (U * P * Uᴴ)) = (U * P * Uᴴ) b0 b0 := by
    rw [ketBra_conjTranspose, Matrix.trace_mul_comm, trace_mul_ketBra]
  unfold ptmInner
  rw [htr0, htrP, hnum]
  have hre : (1 : ℂ).re * (2 ^ n : ℂ).re = (2 : ℝ) ^ n := by
    rw [show (2 ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
        Complex.one_re, Complex.ofReal_re, one_mul]
  rw [hre, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (by positivity)]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

/-- **Erratum `e001` (Lemma 2 & Eqs. (12), (14), (D1), (D4), (D15)–(D16))**:
For `n = 2`, depth `d = 1` (one Haar-random two-qubit matchgate), and 2-local
Majorana string `S = {1, 2}` (`P_S = ZI`), the true shadow eigenvalue is
`α_{S,1} = T^{ZI}_{ZI} + T^{IZ}_{ZI} = 1/6 + 1/6 = 1/3`, while the normalized
PTM contraction `⟨⟨0,0| E[U^⊗2] |P_S, P_S⟩⟩` equals `2^{-2} * (1/3) = 1/12`.
Consequently:
1. Eqs. (12), (14), and (D16) (factor `1`) give `1/12 ≠ 1/3`;
2. Lemma 2 and Eqs. (D1), (D10), (D11), (D15) (factor `2^{2n} = 16`) give
   `16 * (1/12) = 4/3 ≠ 1/3` (even exceeding `1`);
3. The repaired factor `2^n = 4` recovers `4 * (1/12) = 1/3 = α_{S,1}` exactly. -/
theorem erratum_e001_lemma2_and_eqD16_refutation :
    let α_exact : ℝ := matchgateTwirl2 (.Z, .I) (.Z, .I) + matchgateTwirl2 (.I, .Z) (.Z, .I)
    let ptm_contraction : ℝ := α_exact / (2 : ℝ) ^ 2
    α_exact = 1 / 3 ∧
    ptm_contraction = 1 / 12 ∧
    ptm_contraction ≠ α_exact ∧
    ((2 : ℝ) ^ (2 * 2) * ptm_contraction = 4 / 3 ∧
     (2 : ℝ) ^ (2 * 2) * ptm_contraction ≠ α_exact ∧
     1 < (2 : ℝ) ^ (2 * 2) * ptm_contraction) ∧
    (2 : ℝ) ^ 2 * ptm_contraction = α_exact := by
  have h1 : matchgateTwirl2 (.Z, .I) (.Z, .I) = 1 / 6 := by
    simp [matchgateTwirl2, pauli2Card, Nat.choose]
  have h2 : matchgateTwirl2 (.I, .Z) (.Z, .I) = 1 / 6 := by
    simp [matchgateTwirl2, pauli2Card, Nat.choose]
  dsimp only
  rw [h1, h2]
  refine ⟨by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- **MPO bond dimension of depth-`d` brickwork contraction (Sec. III.B, Eq. (14))**:
Across any spatial bipartition of a 1D brickwork circuit of depth `d`, at most
`d` two-qubit gates cross the cut, so representing `C` as an MPO over a local
wire space of dimension `D` (`D = 4` on the doubled-Pauli diagonal subspace
`Γ'_n`, or `D = 16` on full 2-copy Paulis) has bond dimension at most `D^d`,
i.e. `2^{2d}` (or `2^{4d}`), witnessing `2^{O(d)}`. -/
def brickworkMpoBondDim (localDim depth : ℕ) : ℕ := localDim ^ depth

theorem brickworkMpoBondDim_pauli_diag (d : ℕ) :
    brickworkMpoBondDim 4 d = 2 ^ (2 * d) := by
  unfold brickworkMpoBondDim
  rw [pow_mul]
  norm_num

theorem brickworkMpoBondDim_two_copy_full (d : ℕ) :
    brickworkMpoBondDim 16 d = 2 ^ (4 * d) := by
  unfold brickworkMpoBondDim
  rw [pow_mul]
  norm_num

/-! ## Section 4: Exact polynomial reduction `P_{2N} ⊇ φ(P_N)`, Table II, and Lemma 3 -/

/-- Weighted Hilbert–Schmidt inner product on symmetric `m × m` quadratic
polynomial coefficient matrices `X`, matching the Pauli-basis inner product of
`|ψ_{aa}⟩⟩` (norm² `1`) and `|ψ_{ab}⟩⟩` (`a < b`, norm² `1/4`, split evenly
across `(a,b)` and `(b,a)` so each entry carries weight `1/2`). -/
def polyInner {m : ℕ} (X Y : Fin m → Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, (if a = b then (1 : ℝ) else 1 / 2) * X a b * Y a b

theorem polyInner_self_nonneg {m : ℕ} (X : Fin m → Fin m → ℝ) :
    0 ≤ polyInner X X := by
  unfold polyInner
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hw : (0 : ℝ) ≤ if a = b then 1 else 1 / 2 := by split_ifs <;> norm_num
  have : (if a = b then (1 : ℝ) else 1 / 2) * X a b * X a b =
      (if a = b then (1 : ℝ) else 1 / 2) * (X a b) ^ 2 := by ring
  rw [this]
  exact mul_nonneg hw (sq_nonneg _)

theorem polyInner_self_eq_zero_iff {m : ℕ} (X : Fin m → Fin m → ℝ) :
    polyInner X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext a b
    have hnonneg : ∀ a' : Fin m,
        0 ≤ ∑ b' : Fin m, (if a' = b' then (1 : ℝ) else 1 / 2) * X a' b' * X a' b' := by
      intro a'
      refine Finset.sum_nonneg fun b' _ => ?_
      have hw : (0 : ℝ) ≤ if a' = b' then 1 else 1 / 2 := by split_ifs <;> norm_num
      have hsq : (if a' = b' then (1 : ℝ) else 1 / 2) * X a' b' * X a' b' =
          (if a' = b' then (1 : ℝ) else 1 / 2) * (X a' b') ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg hw (sq_nonneg _)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => hnonneg a')).mp h a (Finset.mem_univ a)
    have hnonneg_b : ∀ b' : Fin m,
        0 ≤ (if a = b' then (1 : ℝ) else 1 / 2) * X a b' * X a b' := by
      intro b'
      have hw : (0 : ℝ) ≤ if a = b' then 1 else 1 / 2 := by split_ifs <;> norm_num
      have hsq : (if a = b' then (1 : ℝ) else 1 / 2) * X a b' * X a b' =
          (if a = b' then (1 : ℝ) else 1 / 2) * (X a b') ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg hw (sq_nonneg _)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hnonneg_b b')).mp ha b (Finset.mem_univ b)
    have hw : (0 : ℝ) < if a = b then 1 else 1 / 2 := by split_ifs <;> norm_num
    have hsq : (if a = b then (1 : ℝ) else 1 / 2) * (X a b) ^ 2 = 0 := by linarith
    have hx2 : (X a b) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hw.ne'
    exact sq_eq_zero_iff.mp hx2
  · intro h
    subst h
    simp [polyInner]

/-- Even-layer block index `blkEven (a) = a / 2` partitioning `Fin (2N)` into
`N` adjacent pairs `{2i, 2i+1}`. -/
def blkEven (N : ℕ) (a : Fin (2 * N)) : Fin N :=
  ⟨a.val / 2, by omega⟩

/-- Odd-layer block index `blkOdd (a) = (a + 1) / 2` partitioning `Fin (2N)`
into boundary singleton `{0}`, `N - 1` interior pairs `{2k+1, 2k+2}`, and
boundary singleton `{2N - 1}`. -/
def blkOdd (N : ℕ) (a : Fin (2 * N)) : Fin (N + 1) :=
  ⟨(a.val + 1) / 2, by omega⟩

/-- General block-pair matchgate twirl operator on symmetric `m × m` quadratic
polynomials induced by any partition `blk : Fin m → Fin B` into blocks of size
`1` or `2`:
* Within a size-1 block (`|fiber| = 1`): identity.
* Within a size-2 block (`|fiber| = 2`): projects total block mass `M` onto
  `(1/6, 1/3, 1/3, 1/6)` (matching Table I on `{ZI, IZ, XX, XY, YX, YY}`).
* Between distinct blocks `blk a ≠ blk b`: averages uniformly over
  `fiber (blk a) × fiber (blk b)` (matching Table I weight `1/4` on each
  cardinality-1 / cardinality-3 pair). -/
def blockAvgPoly {m B : ℕ} (blk : Fin m → Fin B)
    (X : Fin m → Fin m → ℝ) (a b : Fin m) : ℝ :=
  let Fa := Finset.univ.filter fun u : Fin m => blk u = blk a
  let Fb := Finset.univ.filter fun v : Fin m => blk v = blk b
  let mass := ∑ u ∈ Fa, ∑ v ∈ Fb, X u v
  if blk a = blk b then
    if Fa.card = 1 then mass
    else (if a = b then (1 : ℝ) / 6 else 1 / 3) * mass
  else
    mass / ((Fa.card : ℝ) * (Fb.card : ℝ))

/-- Exact even-layer operator `T^(e)` on `P_{2N}`. -/
def evenLayerPoly (N : ℕ) : (Fin (2 * N) → Fin (2 * N) → ℝ) → (Fin (2 * N) → Fin (2 * N) → ℝ) :=
  blockAvgPoly (blkEven N)

/-- Exact odd-layer operator `T^(o)` on `P_{2N}`. -/
def oddLayerPoly (N : ℕ) : (Fin (2 * N) → Fin (2 * N) → ℝ) → (Fin (2 * N) → Fin (2 * N) → ℝ) :=
  blockAvgPoly (blkOdd N)

/-- Normalized linear embedding `phiNorm : P_N → P_{2N}` (the exact image of
`T^(e)` on `P_{2N}`): maps `Y_{ii}` to `(1/6) x_{2i}² + (4/6) x_{2i} x_{2i+1} +
(1/6) x_{2i+1}²` and `Y_{ij}` (`i ≠ j`) to `(1/4)(x_{2i} + x_{2i+1})(x_{2j} + x_{2j+1})`. -/
def phiNorm (N : ℕ) (P : Fin N → Fin N → ℝ) (a b : Fin (2 * N)) : ℝ :=
  let i := blkEven N a
  let j := blkEven N b
  if i = j then
    (if a = b then (1 : ℝ) / 6 else 1 / 3) * P i i
  else
    (1 / 4) * P i j

private theorem blkEven_fiber_card (N : ℕ) (i : Fin N) :
    (Finset.univ.filter fun u : Fin (2 * N) => blkEven N u = i).card = 2 := by
  let u0 : Fin (2 * N) := ⟨2 * i.val, by omega⟩
  let u1 : Fin (2 * N) := ⟨2 * i.val + 1, by omega⟩
  have hEq : (Finset.univ.filter fun u : Fin (2 * N) => blkEven N u = i) = {u0, u1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, blkEven, u0, u1]
    omega
  rw [hEq, Finset.card_pair]
  simp [Fin.ext_iff, u0, u1]

private theorem blkEven_fiber_sum (N : ℕ) (i : Fin N) (f : Fin (2 * N) → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkEven N u = i), f u =
      f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩ := by
  let u0 : Fin (2 * N) := ⟨2 * i.val, by omega⟩
  let u1 : Fin (2 * N) := ⟨2 * i.val + 1, by omega⟩
  have hEq : (Finset.univ.filter fun u : Fin (2 * N) => blkEven N u = i) = {u0, u1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, blkEven, u0, u1]
    omega
  rw [hEq, Finset.sum_pair]
  simp [Fin.ext_iff, u0, u1]

/-- `phiNorm N` is injective on `P_N` (witnessing `φ(P_N) ≅ P_N`). -/
theorem phiNorm_injective (N : ℕ) : Function.Injective (phiNorm N) := by
  intro P Q hPQ
  ext i j
  have hval := congr_fun (congr_fun hPQ ⟨2 * i.val, by omega⟩) ⟨2 * j.val, by omega⟩
  have hi : blkEven N ⟨2 * i.val, by omega⟩ = i := by ext; simp [blkEven]
  have hj : blkEven N ⟨2 * j.val, by omega⟩ = j := by ext; simp [blkEven]
  by_cases hij : i = j
  · subst hij
    simp [phiNorm, hi] at hval
    linarith
  · simp [phiNorm, hi, hj, hij] at hval
    linarith

/-- The even layer `T^(e)` acts as the identity on `phiNorm N P`, and its image
on EVERY `X ∈ P_{2N}` lies in `range (phiNorm N)` (explicitly projecting onto
block sums `P_{ij} = ∑_{u ∈ B_i, v ∈ B_j} X_{uv}`). -/
theorem evenLayerPoly_eq_phiNorm_of_blockSum (N : ℕ) (X : Fin (2 * N) → Fin (2 * N) → ℝ) :
    evenLayerPoly N X = phiNorm N (fun i j =>
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkEven N u = i),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkEven N v = j), X u v) := by
  ext a b
  unfold evenLayerPoly blockAvgPoly phiNorm
  have hca : (Finset.univ.filter fun u : Fin (2 * N) => blkEven N u = blkEven N a).card = 2 :=
    blkEven_fiber_card N (blkEven N a)
  have hcb : (Finset.univ.filter fun v : Fin (2 * N) => blkEven N v = blkEven N b).card = 2 :=
    blkEven_fiber_card N (blkEven N b)
  by_cases h : blkEven N a = blkEven N b
  · simp [h, hcb]
  · simp only [h, ↓reduceIte, hca, hcb]
    ring

theorem evenLayerPoly_phiNorm (N : ℕ) (P : Fin N → Fin N → ℝ) :
    evenLayerPoly N (phiNorm N P) = phiNorm N P := by
  rw [evenLayerPoly_eq_phiNorm_of_blockSum]
  congr 1
  ext i j
  rw [blkEven_fiber_sum]
  simp_rw [blkEven_fiber_sum]
  have hi0 : blkEven N ⟨2 * i.val, by omega⟩ = i := by ext; simp [blkEven]
  have hi1 : blkEven N ⟨2 * i.val + 1, by omega⟩ = i := by ext; simp [blkEven]; omega
  have hj0 : blkEven N ⟨2 * j.val, by omega⟩ = j := by ext; simp [blkEven]
  have hj1 : blkEven N ⟨2 * j.val + 1, by omega⟩ = j := by ext; simp [blkEven]; omega
  by_cases hij : i = j
  · subst hij
    have hne01 : (⟨2 * i.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hne10 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * i.val, by omega⟩ :=
      hne01.symm
    simp only [phiNorm, hi0, hi1, ↓reduceIte, hne01, hne10]
    ring
  · simp only [phiNorm, hi0, hi1, hj0, hj1, hij, ↓reduceIte]
    ring

/-- **Exact symmetry and idempotence of `blockAvgPoly` in `polyInner`** for ANY
partition into blocks of size `1` or `2`. This simultaneously establishes
`T^(e) = (T^(e))† = (T^(e))²` and `T^(o) = (T^(o))† = (T^(o))²`! -/
private theorem blockAvgPoly_fiber_weight_sum {m B : ℕ} (blk : Fin m → Fin B)
    (hsize : ∀ c : Fin B, (Finset.univ.filter fun u : Fin m => blk u = c).card = 1 ∨
                          (Finset.univ.filter fun u : Fin m => blk u = c).card = 2)
    (c1 c2 : Fin B) :
    let F1 := Finset.univ.filter fun u : Fin m => blk u = c1
    let F2 := Finset.univ.filter fun v : Fin m => blk v = c2
    ∀ (X Y : Fin m → Fin m → ℝ),
      ∑ a ∈ F1, ∑ b ∈ F2,
        (if a = b then (1 : ℝ) else 1 / 2) * blockAvgPoly blk X a b * Y a b =
      (if c1 = c2 then
        (if F1.card = 1 then (1 : ℝ) else 1 / 6)
      else
        1 / (2 * (F1.card : ℝ) * (F2.card : ℝ))) *
      (∑ u ∈ F1, ∑ v ∈ F2, X u v) * (∑ a ∈ F1, ∑ b ∈ F2, Y a b) := by
  intro F1 F2 X Y
  by_cases hc : c1 = c2
  · subst hc
    dsimp only [F1, F2]
    rcases hsize c1 with h1 | h2
    · obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
      have hbu0 : blk u0 = c1 := by
        have hmem : u0 ∈ Finset.univ.filter (fun u : Fin m => blk u = c1) := by
          rw [hu0]; exact Finset.mem_singleton_self u0
        exact (Finset.mem_filter.mp hmem).2
      simp only [hu0, Finset.sum_singleton, ↓reduceIte, blockAvgPoly, hbu0]
      simp
    · obtain ⟨u0, u1, hne, hu01⟩ := Finset.card_eq_two.mp h2
      have hbu0 : blk u0 = c1 := by
        have hmem : u0 ∈ Finset.univ.filter (fun u : Fin m => blk u = c1) := by
          rw [hu01]; simp
        exact (Finset.mem_filter.mp hmem).2
      have hbu1 : blk u1 = c1 := by
        have hmem : u1 ∈ Finset.univ.filter (fun u : Fin m => blk u = c1) := by
          rw [hu01]; simp
        exact (Finset.mem_filter.mp hmem).2
      have hcard : ({u0, u1} : Finset (Fin m)).card = 2 := Finset.card_pair hne
      simp only [hu01, Finset.sum_pair hne, ↓reduceIte, hcard, Nat.reduceEqDiff,
        blockAvgPoly, hbu0, hbu1, hne, Ne.symm hne]
      ring
  · have hne_ab : ∀ a ∈ F1, ∀ b ∈ F2, a ≠ b := by
      intro a ha b hb hab
      subst hab
      exact hc ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have hval : ∀ a ∈ F1, ∀ b ∈ F2,
        (if a = b then (1 : ℝ) else 1 / 2) * blockAvgPoly blk X a b * Y a b =
        (1 / (2 * (F1.card : ℝ) * (F2.card : ℝ)) * (∑ u ∈ F1, ∑ v ∈ F2, X u v)) * Y a b := by
      intro a ha b hb
      have hba : blk a = c1 := (Finset.mem_filter.mp ha).2
      have hbb : blk b = c2 := (Finset.mem_filter.mp hb).2
      have hnab : a ≠ b := hne_ab a ha b hb
      simp only [hnab, ↓reduceIte, blockAvgPoly, hba, hbb, hc]
      ring
    calc
      ∑ a ∈ F1, ∑ b ∈ F2,
          (if a = b then (1 : ℝ) else 1 / 2) * blockAvgPoly blk X a b * Y a b
        = ∑ a ∈ F1, ∑ b ∈ F2,
            (1 / (2 * (F1.card : ℝ) * (F2.card : ℝ)) * (∑ u ∈ F1, ∑ v ∈ F2, X u v)) * Y a b := by
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hval a ha b hb
      _ = (1 / (2 * (F1.card : ℝ) * (F2.card : ℝ)) * (∑ u ∈ F1, ∑ v ∈ F2, X u v)) *
            ∑ a ∈ F1, ∑ b ∈ F2, Y a b := by
          simp_rw [← Finset.mul_sum]
      _ = (if c1 = c2 then (if F1.card = 1 then (1 : ℝ) else 1 / 6)
            else 1 / (2 * (F1.card : ℝ) * (F2.card : ℝ))) *
            (∑ u ∈ F1, ∑ v ∈ F2, X u v) * (∑ a ∈ F1, ∑ b ∈ F2, Y a b) := by
          simp [hc, mul_assoc]

/-- Self-adjointness `⟨T X, Y⟩_w = ⟨X, T Y⟩_w` of any 1-or-2-block matchgate
twirl layer `blockAvgPoly`. -/
theorem blockAvgPoly_selfAdjoint {m B : ℕ} (blk : Fin m → Fin B)
    (hsize : ∀ c : Fin B, (Finset.univ.filter fun u : Fin m => blk u = c).card = 1 ∨
                          (Finset.univ.filter fun u : Fin m => blk u = c).card = 2)
    (X Y : Fin m → Fin m → ℝ) :
    polyInner (blockAvgPoly blk X) Y = polyInner X (blockAvgPoly blk Y) := by
  have hsplit : ∀ (A B' : Fin m → Fin m → ℝ),
      polyInner A B' =
        ∑ c1 : Fin B, ∑ c2 : Fin B,
          ∑ a ∈ Finset.univ.filter (fun u => blk u = c1),
          ∑ b ∈ Finset.univ.filter (fun v => blk v = c2),
            (if a = b then (1 : ℝ) else 1 / 2) * A a b * B' a b := by
    intro A B'
    unfold polyInner
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ Finset.univ.filter (fun u => blk u = c1),
        ∑ b : Fin m, (if a = b then (1 : ℝ) else 1 / 2) * A a b * B' a b =
        ∑ c2 : Fin B, ∑ b ∈ Finset.univ.filter (fun v => blk v = c2),
          (if a = b then (1 : ℝ) else 1 / 2) * A a b * B' a b := by
      intro a _
      exact (Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
        (f := fun b => (if a = b then (1 : ℝ) else 1 / 2) * A a b * B' a b)).symm
    rw [Finset.sum_comm]
    calc
      ∑ a ∈ Finset.univ.filter (fun u => blk u = c1),
          ∑ b : Fin m, (if a = b then (1 : ℝ) else 1 / 2) * A a b * B' a b
        = ∑ a ∈ Finset.univ.filter (fun u => blk u = c1),
            ∑ c2 : Fin B, ∑ b ∈ Finset.univ.filter (fun v => blk v = c2),
              (if a = b then (1 : ℝ) else 1 / 2) * A a b * B' a b :=
          Finset.sum_congr rfl hinner
      _ = ∑ c2 : Fin B, ∑ a ∈ Finset.univ.filter (fun u => blk u = c1),
            ∑ b ∈ Finset.univ.filter (fun v => blk v = c2),
              (if a = b then (1 : ℝ) else 1 / 2) * A a b * B' a b :=
          Finset.sum_comm
  rw [hsplit (blockAvgPoly blk X) Y, hsplit X (blockAvgPoly blk Y)]
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
  have h1 := blockAvgPoly_fiber_weight_sum blk hsize c1 c2 X Y
  have h2 := blockAvgPoly_fiber_weight_sum blk hsize c1 c2 Y X
  have hcomm :
      ∑ a ∈ Finset.univ.filter (fun u => blk u = c1),
      ∑ b ∈ Finset.univ.filter (fun v => blk v = c2),
        (if a = b then (1 : ℝ) else 1 / 2) * X a b * blockAvgPoly blk Y a b =
      ∑ a ∈ Finset.univ.filter (fun u => blk u = c1),
      ∑ b ∈ Finset.univ.filter (fun v => blk v = c2),
        (if a = b then (1 : ℝ) else 1 / 2) * blockAvgPoly blk Y a b * X a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, hcomm, h2]
  ring

/-- Idempotence `T(T X) = T X` of any 1-or-2-block matchgate twirl layer. -/
theorem blockAvgPoly_idempotent {m B : ℕ} (blk : Fin m → Fin B)
    (hsize : ∀ c : Fin B, (Finset.univ.filter fun u : Fin m => blk u = c).card = 1 ∨
                          (Finset.univ.filter fun u : Fin m => blk u = c).card = 2)
    (X : Fin m → Fin m → ℝ) :
    blockAvgPoly blk (blockAvgPoly blk X) = blockAvgPoly blk X := by
  have hmass : ∀ (c1 c2 : Fin B),
      let F1 := Finset.univ.filter fun u : Fin m => blk u = c1
      let F2 := Finset.univ.filter fun v : Fin m => blk v = c2
      ∑ u ∈ F1, ∑ v ∈ F2, blockAvgPoly blk X u v = ∑ u ∈ F1, ∑ v ∈ F2, X u v := by
    intro c1 c2 F1 F2
    by_cases hc : c1 = c2
    · subst hc
      dsimp only [F1, F2]
      rcases hsize c1 with h1 | h2
      · obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
        have hbu0 : blk u0 = c1 := by
          have hmem : u0 ∈ Finset.univ.filter (fun u : Fin m => blk u = c1) := by
            rw [hu0]; simp
          exact (Finset.mem_filter.mp hmem).2
        simp [hu0, blockAvgPoly, hbu0]
      · obtain ⟨u0, u1, hne, hu01⟩ := Finset.card_eq_two.mp h2
        have hbu0 : blk u0 = c1 := by
          have hmem : u0 ∈ Finset.univ.filter (fun u : Fin m => blk u = c1) := by
            rw [hu01]; simp
          exact (Finset.mem_filter.mp hmem).2
        have hbu1 : blk u1 = c1 := by
          have hmem : u1 ∈ Finset.univ.filter (fun u : Fin m => blk u = c1) := by
            rw [hu01]; simp
          exact (Finset.mem_filter.mp hmem).2
        have hcard : ({u0, u1} : Finset (Fin m)).card = 2 := Finset.card_pair hne
        simp only [hu01, Finset.sum_pair hne, blockAvgPoly, hbu0, hbu1, hcard,
          Nat.reduceEqDiff, ↓reduceIte, hne, Ne.symm hne]
        ring
    · have hF1pos : (F1.card : ℝ) ≠ 0 := by
        rcases hsize c1 with h1 | h2 <;> [rw [show F1.card = 1 from h1]; rw [show F1.card = 2 from h2]] <;> norm_num
      have hF2pos : (F2.card : ℝ) ≠ 0 := by
        rcases hsize c2 with h1 | h2 <;> [rw [show F2.card = 1 from h1]; rw [show F2.card = 2 from h2]] <;> norm_num
      have hconst : ∀ u ∈ F1, ∀ v ∈ F2,
          blockAvgPoly blk X u v = (∑ a ∈ F1, ∑ b ∈ F2, X a b) / ((F1.card : ℝ) * (F2.card : ℝ)) := by
        intro u hu v hv
        have hbu : blk u = c1 := (Finset.mem_filter.mp hu).2
        have hbv : blk v = c2 := (Finset.mem_filter.mp hv).2
        simp [blockAvgPoly, hbu, hbv, hc, F1, F2]
      calc
        ∑ u ∈ F1, ∑ v ∈ F2, blockAvgPoly blk X u v
          = ∑ u ∈ F1, ∑ v ∈ F2, (∑ a ∈ F1, ∑ b ∈ F2, X a b) / ((F1.card : ℝ) * (F2.card : ℝ)) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hconst u hu v hv
        _ = (F1.card : ℝ) * ((F2.card : ℝ) * ((∑ a ∈ F1, ∑ b ∈ F2, X a b) / ((F1.card : ℝ) * (F2.card : ℝ)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ a ∈ F1, ∑ b ∈ F2, X a b := by field_simp [hF1pos, hF2pos]
  ext a b
  have hL : blockAvgPoly blk (blockAvgPoly blk X) a b =
      (let Fa := Finset.univ.filter fun u : Fin m => blk u = blk a
       let Fb := Finset.univ.filter fun v : Fin m => blk v = blk b
       let mass := ∑ u ∈ Fa, ∑ v ∈ Fb, blockAvgPoly blk X u v
       if blk a = blk b then
         if Fa.card = 1 then mass
         else (if a = b then (1 : ℝ) / 6 else 1 / 3) * mass
       else mass / ((Fa.card : ℝ) * (Fb.card : ℝ))) := rfl
  rw [hL]
  dsimp only
  rw [hmass (blk a) (blk b)]
  rfl

/-- Exact odd-layer fiber cardinality: boundary blocks `0` and `N` have size `1`,
interior blocks `1, …, N-1` have size `2`. -/
private theorem blkOdd_fiber_card (N : ℕ) (hN : 1 ≤ N) (c : Fin (N + 1)) :
    (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = c).card =
      if c.val = 0 ∨ c.val = N then 1 else 2 := by
  by_cases h0 : c.val = 0
  · have hEq : (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = c) =
        {⟨0, by omega⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, blkOdd]
      omega
    rw [hEq, Finset.card_singleton]
    simp [h0]
  · by_cases htop : c.val = N
    · have hEq : (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = c) =
          {⟨2 * N - 1, by omega⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, blkOdd]
        omega
      rw [hEq, Finset.card_singleton]
      simp [htop]
    · let u0 : Fin (2 * N) := ⟨2 * c.val - 1, by omega⟩
      let u1 : Fin (2 * N) := ⟨2 * c.val, by omega⟩
      have hEq : (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = c) = {u0, u1} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, blkOdd, u0, u1]
        omega
      rw [hEq, Finset.card_pair]
      · simp [h0, htop]
      · simp [Fin.ext_iff, u0, u1]; omega

private theorem blkOdd_fiber_size_one_or_two (N : ℕ) (hN : 1 ≤ N) (c : Fin (N + 1)) :
    (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = c).card = 1 ∨
    (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = c).card = 2 := by
  rw [blkOdd_fiber_card N hN c]
  split_ifs <;> simp

private theorem blkEven_fiber_size_one_or_two (N : ℕ) (c : Fin N) :
    (Finset.univ.filter fun u : Fin (2 * N) => blkEven N u = c).card = 1 ∨
    (Finset.univ.filter fun u : Fin (2 * N) => blkEven N u = c).card = 2 :=
  Or.inr (blkEven_fiber_card N c)

/-! ### Exact Table II operator on `P_N` and derivation from `T^(e) T^(o)` -/

/-- One-step 1D SLRW weight `L(i → μ)` on `Fin N` (Eq. (E16)), directly matching
`SlrwSpectrum.slrwStep`. -/
def slrwWeight1D (N : ℕ) (i μ : Fin N) : ℝ :=
  (if μ.val + 1 = i.val then (1 : ℝ) / 4 else 0) +
  (if μ.val = i.val then 1 / 2 else 0) +
  (if μ.val = i.val + 1 then 1 / 4 else 0) +
  (if i.val = 0 ∧ μ.val = 0 then 1 / 4 else 0) +
  (if i.val + 1 = N ∧ μ.val + 1 = N then 1 / 4 else 0)

/-- Independent 2D SLRW transition `(L × L)(P)` on symmetric matrices `P : Fin N → Fin N → ℝ`. -/
def slrw2Step (N : ℕ) (P : Fin N → Fin N → ℝ) (μ ν : Fin N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, slrwWeight1D N i μ * slrwWeight1D N j ν * P i j

/-- Exact Table II remainder kernel `R_tableII(i, j → μ, ν)` on ordered site pairs
`(i, j) ↦ (μ, ν)` for `N ≥ 2` (symmetric in `(μ, ν)` and zero for `|i - j| ≥ 2`
or `N ≤ 1`). -/
def tableIIRemKernel (N : ℕ) (i j μ ν : Fin N) : ℝ :=
  if N ≤ 1 then 0
  else if i = j then
    if i.val = 0 then
      (if μ.val = 0 ∧ ν.val = 0 then -5 / 144 else 0) +
      (if (μ.val = 0 ∧ ν.val = 1) ∨ (μ.val = 1 ∧ ν.val = 0) then 5 / 144 else 0) +
      (if μ.val = 1 ∧ ν.val = 1 then -5 / 144 else 0)
    else if i.val + 1 = N then
      (if μ.val + 1 = N ∧ ν.val + 1 = N then -5 / 144 else 0) +
      (if (μ.val + 2 = N ∧ ν.val + 1 = N) ∨ (μ.val + 1 = N ∧ ν.val + 2 = N) then 5 / 144 else 0) +
      (if μ.val + 2 = N ∧ ν.val + 2 = N then -5 / 144 else 0)
    else
      (if μ.val + 1 = i.val ∧ ν.val + 1 = i.val then -5 / 144 else 0) +
      (if (μ.val + 1 = i.val ∧ ν.val = i.val) ∨ (μ.val = i.val ∧ ν.val + 1 = i.val) then 1 / 72 else 0) +
      (if (μ.val + 1 = i.val ∧ ν.val = i.val + 1) ∨ (μ.val = i.val + 1 ∧ ν.val + 1 = i.val) then 1 / 48 else 0) +
      (if μ.val = i.val ∧ ν.val = i.val then -1 / 36 else 0) +
      (if (μ.val = i.val ∧ ν.val = i.val + 1) ∨ (μ.val = i.val + 1 ∧ ν.val = i.val) then 1 / 72 else 0) +
      (if μ.val = i.val + 1 ∧ ν.val = i.val + 1 then -5 / 144 else 0)
  else if i.val + 1 = j.val then
    (if μ = i ∧ ν = i then -1 / 48 else 0) +
    (if (μ = i ∧ ν = j) ∨ (μ = j ∧ ν = i) then 1 / 48 else 0) +
    (if μ = j ∧ ν = j then -1 / 48 else 0)
  else if j.val + 1 = i.val then
    (if μ = j ∧ ν = j then -1 / 48 else 0) +
    (if (μ = j ∧ ν = i) ∨ (μ = i ∧ ν = j) then 1 / 48 else 0) +
    (if μ = i ∧ ν = i then -1 / 48 else 0)
  else 0

/-- Table II remainder operator on `P_N`. -/
def tableIIRemStep (N : ℕ) (P : Fin N → Fin N → ℝ) (μ ν : Fin N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, tableIIRemKernel N i j μ ν * P i j

/-- Exact brickwork transition operator `B_{P_N} = L × L + R_tableII` on `P_N`
(Table II, p. 19). -/
def brickworkPN (N : ℕ) (P : Fin N → Fin N → ℝ) (μ ν : Fin N) : ℝ :=
  slrw2Step N P μ ν + tableIIRemStep N P μ ν

/-- Direct coordinate reduction `φ' ∘ T^(e) ∘ T^(o) ∘ φ` on `P_N` obtained from
`evenLayerPoly N (oddLayerPoly N (phiNorm N P))`. -/
def brickworkPNDirect (N : ℕ) (P : Fin N → Fin N → ℝ) (μ ν : Fin N) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkEven N u = μ),
  ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkEven N v = ν),
    oddLayerPoly N (phiNorm N P) u v

/-- **Invariance of `φ(P_N)` under `B = T^(e) T^(o)` (App. E, Eq. (E7))**:
For EVERY `N ≥ 1` and EVERY `P ∈ P_N`,
`T^(e) (T^(o) (phiNorm N P)) = phiNorm N (brickworkPNDirect N P)`. -/
theorem brickwork_preserves_phiNorm (N : ℕ) (P : Fin N → Fin N → ℝ) :
    evenLayerPoly N (oddLayerPoly N (phiNorm N P)) =
      phiNorm N (brickworkPNDirect N P) :=
  evenLayerPoly_eq_phiNorm_of_blockSum N (oddLayerPoly N (phiNorm N P))

/-- Exact odd-layer block mass `∑_{a ∈ F_odd(c1)} ∑_{b ∈ F_odd(c2)} phiNorm N P a b`
expressed directly in terms of `P`. -/
private def oddPhiMass (N : ℕ) (P : Fin N → Fin N → ℝ) (c1 c2 : Fin (N + 1)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    (if i = j then
      (if c1.val = i.val ∧ c2.val = i.val then (1 : ℝ) / 6 else 0) +
      (if c1.val = i.val ∧ c2.val = i.val + 1 then 1 / 3 else 0) +
      (if c1.val = i.val + 1 ∧ c2.val = i.val then 1 / 3 else 0) +
      (if c1.val = i.val + 1 ∧ c2.val = i.val + 1 then 1 / 6 else 0)
    else
      (if (c1.val = i.val ∨ c1.val = i.val + 1) ∧
          (c2.val = j.val ∨ c2.val = j.val + 1) then (1 : ℝ) / 4 else 0)) * P i j

private theorem oddPhiMass_eq_sum (N : ℕ) (_hN : 1 ≤ N) (P : Fin N → Fin N → ℝ)
    (c1 c2 : Fin (N + 1)) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
    ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
      phiNorm N P u v = oddPhiMass N P c1 c2 := by
  have hphi_split : ∀ u v : Fin (2 * N),
      phiNorm N P u v =
      ∑ i : Fin N, ∑ j : Fin N,
        (if blkEven N u = i ∧ blkEven N v = j then
          (if i = j then (if u = v then (1 : ℝ) / 6 else 1 / 3) else 1 / 4) * P i j
        else 0) := by
    intro u v
    rw [Finset.sum_eq_single (blkEven N u)]
    · rw [Finset.sum_eq_single (blkEven N v)]
      · unfold phiNorm
        by_cases he : blkEven N u = blkEven N v
        · simp [he]
        · simp [he]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hphi_split]
  have hpull :
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
      ∑ i : Fin N, ∑ j : Fin N,
        (if blkEven N u = i ∧ blkEven N v = j then
          (if i = j then (if u = v then (1 : ℝ) / 6 else 1 / 3) else 1 / 4) * P i j
        else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
        (if blkEven N u = i ∧ blkEven N v = j then
          (if i = j then (if u = v then (1 : ℝ) / 6 else 1 / 3) else 1 / 4) * P i j
        else 0) := by
    calc
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
      ∑ i : Fin N, ∑ j : Fin N, _
        = ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
          ∑ i : Fin N,
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
          ∑ j : Fin N, _ := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ i : Fin N,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
          ∑ j : Fin N, _ := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2), _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
            ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
            ∑ j : Fin N, _
              = ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
                ∑ j : Fin N,
                ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2), _ := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
  rw [hpull]
  unfold oddPhiMass
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hrestrict :
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2),
        (if blkEven N u = i ∧ blkEven N v = j then
          (if i = j then (if u = v then (1 : ℝ) / 6 else 1 / 3) else 1 / 4) * P i j
        else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkEven N u = i),
      ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkEven N v = j),
        (if blkOdd N u = c1 ∧ blkOdd N v = c2 then
          (if i = j then (if u = v then (1 : ℝ) / 6 else 1 / 3) else 1 / 4) * P i j
        else 0) := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases ho1 : blkOdd N u = c1 <;> by_cases he1 : blkEven N u = i
    · simp only [ho1, he1, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases ho2 : blkOdd N v = c2 <;> by_cases he2 : blkEven N v = j <;> simp [ho2, he2]
    · simp [ho1, he1]
    · simp [ho1, he1]
    · simp [ho1, he1]
  rw [hrestrict, blkEven_fiber_sum]
  simp_rw [blkEven_fiber_sum]
  have hu0 : blkOdd N ⟨2 * i.val, by omega⟩ = ⟨i.val, by omega⟩ := by ext; simp [blkOdd]; omega
  have hu1 : blkOdd N ⟨2 * i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by ext; simp [blkOdd]; omega
  have hv0 : blkOdd N ⟨2 * j.val, by omega⟩ = ⟨j.val, by omega⟩ := by ext; simp [blkOdd]; omega
  have hv1 : blkOdd N ⟨2 * j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ := by ext; simp [blkOdd]; omega
  rw [hu0, hu1, hv0, hv1]
  have heq_c1_i : ((⟨i.val, by omega⟩ : Fin (N + 1)) = c1 ↔ c1.val = i.val) := by
    simp [Fin.ext_iff, eq_comm]
  have heq_c1_i1 : ((⟨i.val + 1, by omega⟩ : Fin (N + 1)) = c1 ↔ c1.val = i.val + 1) := by
    simp [Fin.ext_iff, eq_comm]
  have heq_c2_j : ((⟨j.val, by omega⟩ : Fin (N + 1)) = c2 ↔ c2.val = j.val) := by
    simp [Fin.ext_iff, eq_comm]
  have heq_c2_j1 : ((⟨j.val + 1, by omega⟩ : Fin (N + 1)) = c2 ↔ c2.val = j.val + 1) := by
    simp [Fin.ext_iff, eq_comm]
  simp only [heq_c1_i, heq_c1_i1, heq_c2_j, heq_c2_j1]
  by_cases hij : i = j
  · subst hij
    have h01 : (⟨2 * i.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have h10 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * i.val, by omega⟩ := h01.symm
    simp only [↓reduceIte, h01, h10]
    split_ifs <;> ring
  · simp only [hij, ↓reduceIte]
    by_cases h1 : c1.val = i.val <;> by_cases h2 : c1.val = i.val + 1 <;>
      by_cases h3 : c2.val = j.val <;> by_cases h4 : c2.val = j.val + 1
    all_goals first | omega | simp [h1, h2, h3, h4]

/-- Single odd-block weight factor `oddBlockFactor N c1 c2 sameUV` for
evaluating `oddLayerPoly N (phiNorm N P) u v`. -/
private def oddBlockFactor (N c1 c2 : ℕ) (sameUV : Bool) : ℝ :=
  if c1 = c2 then
    if c1 = 0 ∨ c1 = N then 1 else if sameUV then 1 / 6 else 1 / 3
  else
    1 / ((if c1 = 0 ∨ c1 = N then (1 : ℝ) else 2) *
         (if c2 = 0 ∨ c2 = N then (1 : ℝ) else 2))

private def phiBlockMass (i j c1 c2 : ℕ) : ℝ :=
  if i = j then
    (if c1 = i ∧ c2 = i then (1 : ℝ) / 6 else 0) +
    (if c1 = i ∧ c2 = i + 1 then 1 / 3 else 0) +
    (if c1 = i + 1 ∧ c2 = i then 1 / 3 else 0) +
    (if c1 = i + 1 ∧ c2 = i + 1 then 1 / 6 else 0)
  else
    if (c1 = i ∨ c1 = i + 1) ∧ (c2 = j ∨ c2 = j + 1) then 1 / 4 else 0

/-- 1D SLRW transition weight expressed directly on natural indices. -/
private def slrwW (N i μ : ℕ) : ℝ :=
  (if μ + 1 = i then (1 : ℝ) / 4 else 0) +
  (if μ = i then 1 / 2 else 0) +
  (if μ = i + 1 then 1 / 4 else 0) +
  (if i = 0 ∧ μ = 0 then 1 / 4 else 0) +
  (if i + 1 = N ∧ μ + 1 = N then 1 / 4 else 0)

/-- Table II remainder kernel expressed directly on natural indices. -/
private def remW (N i j μ ν : ℕ) : ℝ :=
  if N ≤ 1 then 0
  else if i = j then
    if i = 0 then
      (if μ = 0 ∧ ν = 0 then -5 / 144 else 0) +
      (if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then 5 / 144 else 0) +
      (if μ = 1 ∧ ν = 1 then -5 / 144 else 0)
    else if i + 1 = N then
      (if μ + 1 = N ∧ ν + 1 = N then -5 / 144 else 0) +
      (if (μ + 2 = N ∧ ν + 1 = N) ∨ (μ + 1 = N ∧ ν + 2 = N) then 5 / 144 else 0) +
      (if μ + 2 = N ∧ ν + 2 = N then -5 / 144 else 0)
    else
      (if μ + 1 = i ∧ ν + 1 = i then -5 / 144 else 0) +
      (if (μ + 1 = i ∧ ν = i) ∨ (μ = i ∧ ν + 1 = i) then 1 / 72 else 0) +
      (if (μ + 1 = i ∧ ν = i + 1) ∨ (μ = i + 1 ∧ ν + 1 = i) then 1 / 48 else 0) +
      (if μ = i ∧ ν = i then -1 / 36 else 0) +
      (if (μ = i ∧ ν = i + 1) ∨ (μ = i + 1 ∧ ν = i) then 1 / 72 else 0) +
      (if μ = i + 1 ∧ ν = i + 1 then -5 / 144 else 0)
  else if i + 1 = j then
    (if μ = i ∧ ν = i then -1 / 48 else 0) +
    (if (μ = i ∧ ν = j) ∨ (μ = j ∧ ν = i) then 1 / 48 else 0) +
    (if μ = j ∧ ν = j then -1 / 48 else 0)
  else if j + 1 = i then
    (if μ = j ∧ ν = j then -1 / 48 else 0) +
    (if (μ = j ∧ ν = i) ∨ (μ = i ∧ ν = j) then 1 / 48 else 0) +
    (if μ = i ∧ ν = i then -1 / 48 else 0)
  else 0

/-- Exact 1D factor identity: for `|i - j| ≥ 2` (or off the odd-block collision
locus), the 4-term odd-block sum factors as `slrwW N i μ * slrwW N j ν`. -/
private theorem oddBlock_unif_eq_slrwW (N i μ : ℕ) (hi : i < N) (hμ : μ < N) :
    (1 / (if μ = 0 ∨ μ = N then (1 : ℝ) else 2)) * (if μ = i ∨ μ = i + 1 then 1 / 2 else 0) +
    (1 / (if μ + 1 = 0 ∨ μ + 1 = N then (1 : ℝ) else 2)) * (if μ + 1 = i ∨ μ + 1 = i + 1 then 1 / 2 else 0) =
      slrwW N i μ := by
  unfold slrwW
  by_cases h1 : μ + 1 = i
  · have hμ_ne : μ ≠ i ∧ μ ≠ i + 1 := by omega
    have hi0 : i ≠ 0 := by omega
    have hiN : i ≠ N := by omega
    simp [h1, hμ_ne.1, hμ_ne.2, hi0, hiN]
    norm_num
  · by_cases h2 : μ = i
    · subst h2
      have hμN : μ ≠ N := by omega
      by_cases h0 : μ = 0
      · subst h0
        by_cases h1N : 1 = N
        · subst h1N; simp; norm_num
        · simp [h1N]; norm_num
      · by_cases htop : μ + 1 = N
        · have hNne : N ≠ μ := by omega
          simp [h0, htop, hμN, hNne]; norm_num
        · simp [h0, htop, hμN]; norm_num
    · by_cases h3 : μ = i + 1
      · subst h3
        have h1ne : i + 1 + 1 ≠ i := by omega
        have hiN : i + 1 ≠ N := by omega
        simp [h1ne, hiN]
        norm_num
      · have h0 : ¬(i = 0 ∧ μ = 0) := by omega
        have htop : ¬(i + 1 = N ∧ μ + 1 = N) := by omega
        simp [h1, h2, h3, h0, htop]

/-- Purely arithmetic all-`N` kernel equality behind Table II. -/
private theorem tableII_kernel_nat_eq (N i j μ ν : ℕ) (hN : 1 ≤ N)
    (hi : i < N) (hj : j < N) (hμ : μ < N) (hν : ν < N) :
    oddBlockFactor N μ ν (decide (μ = ν)) * phiBlockMass i j μ ν +
    oddBlockFactor N μ (ν + 1) false * phiBlockMass i j μ (ν + 1) +
    (oddBlockFactor N (μ + 1) ν false * phiBlockMass i j (μ + 1) ν +
     oddBlockFactor N (μ + 1) (ν + 1) (decide (μ = ν)) * phiBlockMass i j (μ + 1) (ν + 1)) =
      slrwW N i μ * slrwW N j ν + remW N i j μ ν := by
  -- Helper: difference between oddBlockFactor and the uniform factor 1/(s(c1)*s(c2))
  -- is ONLY nonzero when c1 = c2 and 0 < c1 < N!
  have hodd_diff : ∀ c1 c2 : ℕ, ∀ sameUV : Bool,
      oddBlockFactor N c1 c2 sameUV =
        1 / ((if c1 = 0 ∨ c1 = N then (1 : ℝ) else 2) *
             (if c2 = 0 ∨ c2 = N then (1 : ℝ) else 2)) +
        (if c1 = c2 ∧ ¬(c1 = 0 ∨ c1 = N) then (if sameUV then -(1 : ℝ) / 12 else 1 / 12) else 0) := by
    intro c1 c2 sameUV
    unfold oddBlockFactor
    by_cases h12 : c1 = c2
    · subst h12
      by_cases hb : c1 = 0 ∨ c1 = N
      · simp [hb]
      · cases sameUV <;> simp [hb] <;> norm_num
    · simp [h12]
  -- Case 1: |i - j| ≥ 2 (or i ≠ j and not adjacent) -> phiBlockMass is product and c1 ≠ c2 on support!
  by_cases hsep : i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i
  · rcases hsep with ⟨hij, hij1, hji1⟩
    have hrem : remW N i j μ ν = 0 := by
      unfold remW
      by_cases hN1 : N ≤ 1 <;> simp [hN1, hij, hij1, hji1]
    rw [hrem, add_zero]
    -- On the support of phiBlockMass i j c1 c2, c1 ∈ {i, i+1} and c2 ∈ {j, j+1}, so c1 ≠ c2!
    have hterm : ∀ c1 c2 : ℕ, ∀ s : Bool,
        oddBlockFactor N c1 c2 s * phiBlockMass i j c1 c2 =
        (1 / (if c1 = 0 ∨ c1 = N then (1 : ℝ) else 2)) * (if c1 = i ∨ c1 = i + 1 then 1 / 2 else 0) *
        ((1 / (if c2 = 0 ∨ c2 = N then (1 : ℝ) else 2)) * (if c2 = j ∨ c2 = j + 1 then 1 / 2 else 0)) := by
      intro c1 c2 s
      rw [hodd_diff]
      unfold phiBlockMass
      simp only [hij, ↓reduceIte]
      by_cases h1 : c1 = i ∨ c1 = i + 1
      · by_cases h2 : c2 = j ∨ c2 = j + 1
        · have hne : c1 ≠ c2 := by omega
          simp only [h1, h2, and_self, hne, false_and, ↓reduceIte, add_zero]
          ring
        · simp [h1, h2]
      · simp [h1]
    rw [hterm μ ν _, hterm μ (ν + 1) _, hterm (μ + 1) ν _, hterm (μ + 1) (ν + 1) _]
    rw [← oddBlock_unif_eq_slrwW N i μ hi hμ, ← oddBlock_unif_eq_slrwW N j ν hj hν]
    ring
  · -- Case 2: |i - j| ≤ 1. First handle far (μ, ν): if |μ - i| ≥ 2 or |ν - j| ≥ 2, both sides are 0!
    by_cases hfar : ¬(μ + 1 = i ∨ μ = i ∨ μ = i + 1) ∨ ¬(ν + 1 = j ∨ ν = j ∨ ν = j + 1)
    · have hpm0 : ∀ c1 c2 : ℕ, (c1 = μ ∨ c1 = μ + 1) → (c2 = ν ∨ c2 = ν + 1) →
          phiBlockMass i j c1 c2 = 0 := by
        intro c1 c2 hc1 hc2
        unfold phiBlockMass
        rcases hfar with hm | hn <;> (by_cases hij : i = j <;> simp only [hij, ↓reduceIte])
        · have h1 : c1 ≠ j := by omega
          have h2 : c1 ≠ j + 1 := by omega
          simp [h1, h2]
        · have h1 : ¬(c1 = i ∨ c1 = i + 1) := by omega
          simp [h1]
        · have h1 : c2 ≠ j := by omega
          have h2 : c2 ≠ j + 1 := by omega
          simp [h1, h2]
        · have h1 : ¬(c2 = j ∨ c2 = j + 1) := by omega
          simp [h1]
      rw [hpm0 μ ν (Or.inl rfl) (Or.inl rfl), hpm0 μ (ν + 1) (Or.inl rfl) (Or.inr rfl),
          hpm0 (μ + 1) ν (Or.inr rfl) (Or.inl rfl), hpm0 (μ + 1) (ν + 1) (Or.inr rfl) (Or.inr rfl)]
      have hL0 : slrwW N i μ * slrwW N j ν = 0 := by
        rcases hfar with hm | hn
        · have : slrwW N i μ = 0 := by unfold slrwW; split_ifs <;> first | omega | norm_num
          rw [this, zero_mul]
        · have : slrwW N j ν = 0 := by unfold slrwW; split_ifs <;> first | omega | norm_num
          rw [this, mul_zero]
      have hR0 : remW N i j μ ν = 0 := by
        unfold remW
        rcases hfar with hm | hn <;>
        · by_cases hN1 : N ≤ 1
          · simp [hN1]
          · by_cases hij : i = j
            · subst hij
              by_cases hi0 : i = 0
              · subst hi0; simp only [hN1, ↓reduceIte]; split_ifs <;> first | omega | norm_num
              · by_cases hiN : i + 1 = N
                · simp only [hN1, hi0, hiN, ↓reduceIte]; split_ifs <;> first | omega | norm_num
                · simp only [hN1, hi0, hiN, ↓reduceIte]; split_ifs <;> first | omega | norm_num
            · by_cases hij1 : i + 1 = j
              · simp only [hN1, hij, hij1, ↓reduceIte]; split_ifs <;> first | omega | norm_num
              · by_cases hji1 : j + 1 = i
                · simp only [hN1, hij, hij1, hji1, ↓reduceIte]; split_ifs <;> first | omega | norm_num
                · simp [hN1, hij, hij1, hji1]
      rw [hL0, hR0]; ring
    · -- Now |i - j| ≤ 1 AND |μ - i| ≤ 1 AND |ν - j| ≤ 1!
      -- Use the exact uniform decomposition + explicit finite correction (ZERO blowup!).
      push Not at hfar
      rcases hfar with ⟨hm, hn⟩
      by_cases hN1 : N ≤ 1
      · have h1 : N = 1 := by omega
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        have hμ0 : μ = 0 := by omega
        have hν0 : ν = 0 := by omega
        subst h1 hi0 hj0 hμ0 hν0
        simp [oddBlockFactor, phiBlockMass, slrwW, remW]
        norm_num
      · have hN2 : 2 ≤ N := by omega
        -- Case 2a: i + 1 = j (adjacent, i < j)
        by_cases hij1 : i + 1 = j
        · have hij : i ≠ j := by omega
          have hji1 : j + 1 ≠ i := by omega
          -- On support of phiBlockMass i j c1 c2, the ONLY diagonal collision is c1 = c2 = i + 1 = j (which satisfies 0 < j < N)!
          have hterm : ∀ c1 c2 : ℕ, ∀ s : Bool,
              oddBlockFactor N c1 c2 s * phiBlockMass i j c1 c2 =
              (1 / (if c1 = 0 ∨ c1 = N then (1 : ℝ) else 2)) * (if c1 = i ∨ c1 = i + 1 then 1 / 2 else 0) *
              ((1 / (if c2 = 0 ∨ c2 = N then (1 : ℝ) else 2)) * (if c2 = j ∨ c2 = j + 1 then 1 / 2 else 0)) +
              (if c1 = j ∧ c2 = j then (if s then -(1 : ℝ) / 48 else 1 / 48) else 0) := by
            intro c1 c2 s
            rw [hodd_diff]
            unfold phiBlockMass
            simp only [hij, ↓reduceIte]
            by_cases h1 : c1 = i ∨ c1 = i + 1
            · by_cases h2 : c2 = j ∨ c2 = j + 1
              · by_cases hcol : c1 = j ∧ c2 = j
                · have hj0 : ¬(j = 0 ∨ j = N) := by omega
                  have hij_or : j = i ∨ j = i + 1 := Or.inr hij1.symm
                  rw [hcol.1, hcol.2]
                  cases s <;> simp [hj0, hij_or] <;> ring
                · have hne12 : c1 ≠ c2 := by omega
                  simp only [h1, h2, and_self, hcol, hne12, false_and, ↓reduceIte, add_zero]
                  ring
              · have hcol : ¬(c1 = j ∧ c2 = j) := by omega
                simp [h1, h2, hcol]
            · have hcol : ¬(c1 = j ∧ c2 = j) := by omega
              simp [h1, hcol]
          rw [hterm μ ν _, hterm μ (ν + 1) _, hterm (μ + 1) ν _, hterm (μ + 1) (ν + 1) _]
          have hL :
              ((1 / (if μ = 0 ∨ μ = N then (1 : ℝ) else 2)) * (if μ = i ∨ μ = i + 1 then 1 / 2 else 0) *
                ((1 / (if ν = 0 ∨ ν = N then (1 : ℝ) else 2)) * (if ν = j ∨ ν = j + 1 then 1 / 2 else 0))) +
              ((1 / (if μ = 0 ∨ μ = N then (1 : ℝ) else 2)) * (if μ = i ∨ μ = i + 1 then 1 / 2 else 0) *
                ((1 / (if ν + 1 = 0 ∨ ν + 1 = N then (1 : ℝ) else 2)) * (if ν + 1 = j ∨ ν + 1 = j + 1 then 1 / 2 else 0))) +
              (((1 / (if μ + 1 = 0 ∨ μ + 1 = N then (1 : ℝ) else 2)) * (if μ + 1 = i ∨ μ + 1 = i + 1 then 1 / 2 else 0) *
                ((1 / (if ν = 0 ∨ ν = N then (1 : ℝ) else 2)) * (if ν = j ∨ ν = j + 1 then 1 / 2 else 0))) +
               ((1 / (if μ + 1 = 0 ∨ μ + 1 = N then (1 : ℝ) else 2)) * (if μ + 1 = i ∨ μ + 1 = i + 1 then 1 / 2 else 0) *
                ((1 / (if ν + 1 = 0 ∨ ν + 1 = N then (1 : ℝ) else 2)) * (if ν + 1 = j ∨ ν + 1 = j + 1 then 1 / 2 else 0)))) =
              slrwW N i μ * slrwW N j ν := by
            rw [← oddBlock_unif_eq_slrwW N i μ hi hμ, ← oddBlock_unif_eq_slrwW N j ν hj hν]
            ring
          have hR :
              (if μ = j ∧ ν = j then (if decide (μ = ν) then -(1 : ℝ) / 48 else 1 / 48) else 0) +
              (if μ = j ∧ ν + 1 = j then (1 : ℝ) / 48 else 0) +
              ((if μ + 1 = j ∧ ν = j then (1 : ℝ) / 48 else 0) +
               (if μ + 1 = j ∧ ν + 1 = j then (if decide (μ = ν) then -(1 : ℝ) / 48 else 1 / 48) else 0)) =
              remW N i j μ ν := by
            unfold remW
            simp only [hN1, hij, hij1, ↓reduceIte]
            by_cases hμj : μ = j <;> by_cases hμi : μ = i <;>
              by_cases hνj : ν = j <;> by_cases hνi : ν = i
            all_goals first | omega | (
              have h1 : (μ + 1 = j ↔ μ = i) := by omega
              have h2 : (ν + 1 = j ↔ ν = i) := by omega
              simp only [h1, h2, hμj, hμi, hνj, hνi, hij, hij.symm, hij1, ↓reduceIte,
                decide_true, decide_eq_true_eq]
              try norm_num)
          simp only [Bool.false_eq_true, ↓reduceIte]
          linarith
        -- Case 2b: j + 1 = i (adjacent, j < i)
        · by_cases hji1 : j + 1 = i
          · have hij : i ≠ j := by omega
            have hterm : ∀ c1 c2 : ℕ, ∀ s : Bool,
                oddBlockFactor N c1 c2 s * phiBlockMass i j c1 c2 =
                (1 / (if c1 = 0 ∨ c1 = N then (1 : ℝ) else 2)) * (if c1 = i ∨ c1 = i + 1 then 1 / 2 else 0) *
                ((1 / (if c2 = 0 ∨ c2 = N then (1 : ℝ) else 2)) * (if c2 = j ∨ c2 = j + 1 then 1 / 2 else 0)) +
                (if c1 = i ∧ c2 = i then (if s then -(1 : ℝ) / 48 else 1 / 48) else 0) := by
              intro c1 c2 s
              rw [hodd_diff]
              unfold phiBlockMass
              simp only [hij, ↓reduceIte]
              by_cases h1 : c1 = i ∨ c1 = i + 1
              · by_cases h2 : c2 = j ∨ c2 = j + 1
                · by_cases hcol : c1 = i ∧ c2 = i
                  · have hi0 : ¬(i = 0 ∨ i = N) := by omega
                    have hji_or : i = j ∨ i = j + 1 := Or.inr hji1.symm
                    rw [hcol.1, hcol.2]
                    cases s <;> simp [hi0, hji_or] <;> ring
                  · have hne12 : c1 ≠ c2 := by omega
                    simp only [h1, h2, and_self, hcol, hne12, false_and, ↓reduceIte, add_zero]
                    ring
                · have hcol : ¬(c1 = i ∧ c2 = i) := by omega
                  simp [h1, h2, hcol]
              · have hcol : ¬(c1 = i ∧ c2 = i) := by omega
                simp [h1, hcol]
            rw [hterm μ ν _, hterm μ (ν + 1) _, hterm (μ + 1) ν _, hterm (μ + 1) (ν + 1) _]
            have hL :
                ((1 / (if μ = 0 ∨ μ = N then (1 : ℝ) else 2)) * (if μ = i ∨ μ = i + 1 then 1 / 2 else 0) *
                  ((1 / (if ν = 0 ∨ ν = N then (1 : ℝ) else 2)) * (if ν = j ∨ ν = j + 1 then 1 / 2 else 0))) +
                ((1 / (if μ = 0 ∨ μ = N then (1 : ℝ) else 2)) * (if μ = i ∨ μ = i + 1 then 1 / 2 else 0) *
                  ((1 / (if ν + 1 = 0 ∨ ν + 1 = N then (1 : ℝ) else 2)) * (if ν + 1 = j ∨ ν + 1 = j + 1 then 1 / 2 else 0))) +
                (((1 / (if μ + 1 = 0 ∨ μ + 1 = N then (1 : ℝ) else 2)) * (if μ + 1 = i ∨ μ + 1 = i + 1 then 1 / 2 else 0) *
                  ((1 / (if ν = 0 ∨ ν = N then (1 : ℝ) else 2)) * (if ν = j ∨ ν = j + 1 then 1 / 2 else 0))) +
                 ((1 / (if μ + 1 = 0 ∨ μ + 1 = N then (1 : ℝ) else 2)) * (if μ + 1 = i ∨ μ + 1 = i + 1 then 1 / 2 else 0) *
                  ((1 / (if ν + 1 = 0 ∨ ν + 1 = N then (1 : ℝ) else 2)) * (if ν + 1 = j ∨ ν + 1 = j + 1 then 1 / 2 else 0)))) =
                slrwW N i μ * slrwW N j ν := by
              rw [← oddBlock_unif_eq_slrwW N i μ hi hμ, ← oddBlock_unif_eq_slrwW N j ν hj hν]
              ring
            have hR :
                (if μ = i ∧ ν = i then (if decide (μ = ν) then -(1 : ℝ) / 48 else 1 / 48) else 0) +
                (if μ = i ∧ ν + 1 = i then (1 : ℝ) / 48 else 0) +
                ((if μ + 1 = i ∧ ν = i then (1 : ℝ) / 48 else 0) +
                 (if μ + 1 = i ∧ ν + 1 = i then (if decide (μ = ν) then -(1 : ℝ) / 48 else 1 / 48) else 0)) =
                remW N i j μ ν := by
              unfold remW
              simp only [hN1, hij, hij1, hji1, ↓reduceIte]
              by_cases hμj : μ = j <;> by_cases hμi : μ = i <;>
                by_cases hνj : ν = j <;> by_cases hνi : ν = i
              all_goals first | omega | (
                have h1 : (μ + 1 = i ↔ μ = j) := by omega
                have h2 : (ν + 1 = i ↔ ν = j) := by omega
                simp only [h1, h2, hμj, hμi, hνj, hνi, hij, hij.symm, hji1, ↓reduceIte,
                  decide_true, decide_eq_true_eq]
                try norm_num)
            simp only [Bool.false_eq_true, ↓reduceIte]
            linarith
          -- Case 2c: i = j (diagonal!)
          · have hij : i = j := by omega
            subst hij
            -- Split i = 0, i + 1 = N, or interior 0 < i ∧ i + 1 < N!
            -- Notice: phiBlockMass i i c1 c2 = (if c1 ∈ {i,i+1} ∧ c2 ∈ {i,i+1} then 1/4 else 0) +
            --   (-1/12 on (i,i) and (i+1,i+1), +1/12 on (i,i+1) and (i+1,i))!
            -- Even cleaner: directly evaluate all 3 cases (left boundary, right boundary, interior) by exact offset!
            by_cases hi0 : i = 0
            · subst hi0
              -- μ, ν ∈ {0, 1} since hm, hn!
              have hμ01 : μ = 0 ∨ μ = 1 := by omega
              have hν01 : ν = 0 ∨ ν = 1 := by omega
              rcases hμ01 with rfl | rfl <;> rcases hν01 with rfl | rfl <;>
                (by_cases hN2' : N = 2
                 · subst hN2'; simp [oddBlockFactor, phiBlockMass, slrwW, remW]; norm_num
                 · have h2lt : 2 < N := by omega
                   have h0ne : (0 : ℕ) ≠ N := by omega
                   have h1ne : (1 : ℕ) ≠ N := by omega
                   have h2ne : (2 : ℕ) ≠ N := by omega
                   simp [oddBlockFactor, phiBlockMass, slrwW, remW, hN1, h0ne, h1ne, h2ne]; norm_num)
            · by_cases hiN : i + 1 = N
              · have hN_ne_i : N ≠ i := by omega
                have hi_ne_N : i ≠ N := by omega
                have hμ_cases : μ + 2 = N ∨ μ + 1 = N := by omega
                have hν_cases : ν + 2 = N ∨ ν + 1 = N := by omega
                rcases hμ_cases with hμ2 | hμ1 <;> rcases hν_cases with hν2 | hν1
                · have hμν : μ = ν := by omega
                  subst hμν
                  have hμ_i : μ + 1 = i := by omega
                  have hμ_ne_i : μ ≠ i := by omega
                  have hμ_ne_i1 : μ ≠ i + 1 := by omega
                  have hμ1_ne_N : μ + 1 ≠ N := by omega
                  have h1 : oddBlockFactor N μ μ (decide (μ = μ)) * phiBlockMass i i μ μ = 0 := by
                    simp [phiBlockMass, hμ_ne_i, hμ_ne_i1]
                  have h2 : oddBlockFactor N μ (μ + 1) false * phiBlockMass i i μ (μ + 1) = 0 := by
                    simp [phiBlockMass, hμ_ne_i, hμ_ne_i1]
                  have h3 : oddBlockFactor N (μ + 1) μ false * phiBlockMass i i (μ + 1) μ = 0 := by
                    simp [phiBlockMass, hμ_ne_i, hμ_ne_i1]
                  have h4 : oddBlockFactor N (μ + 1) (μ + 1) (decide (μ = μ)) *
                      phiBlockMass i i (μ + 1) (μ + 1) = 1 / 36 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hi0, hi_ne_N]
                    norm_num
                  have hL : slrwW N i μ = 1 / 4 := by
                    unfold slrwW
                    simp [hμ_i, hμ_ne_i, hμ_ne_i1, hi0, hi_ne_N]
                  have hR : remW N i i μ μ = -5 / 144 := by
                    unfold remW
                    simp [hN1, hi0, hiN, hμ2, hμ1_ne_N]
                  rw [h1, h2, h3, h4, hL, hR]; norm_num
                · have hμ_i : μ + 1 = i := by omega
                  have hν_i : ν = i := by omega
                  have hμ_ne_i : μ ≠ i := by omega
                  have hμ_ne_i1 : μ ≠ i + 1 := by omega
                  have hμ1_ne_N : μ + 1 ≠ N := by omega
                  have hν2_ne_N : ν + 2 ≠ N := by omega
                  have h1 : oddBlockFactor N μ ν (decide (μ = ν)) * phiBlockMass i i μ ν = 0 := by
                    simp [phiBlockMass, hμ_ne_i, hμ_ne_i1]
                  have h2 : oddBlockFactor N μ (ν + 1) false * phiBlockMass i i μ (ν + 1) = 0 := by
                    simp [phiBlockMass, hμ_ne_i, hμ_ne_i1]
                  have h3 : oddBlockFactor N (μ + 1) ν false * phiBlockMass i i (μ + 1) ν = 1 / 18 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hi0, hi_ne_N]
                    norm_num
                  have h4 : oddBlockFactor N (μ + 1) (ν + 1) (decide (μ = ν)) *
                      phiBlockMass i i (μ + 1) (ν + 1) = 1 / 6 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have hL1 : slrwW N i μ = 1 / 4 := by
                    unfold slrwW
                    simp [hμ_i, hμ_ne_i, hμ_ne_i1, hi0, hi_ne_N]
                  have hL2 : slrwW N i ν = 3 / 4 := by
                    unfold slrwW
                    simp [hν_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have hR : remW N i i μ ν = 5 / 144 := by
                    unfold remW
                    simp [hN1, hi0, hiN, hμ2, hν1, hμ1_ne_N, hν2_ne_N]
                  rw [h1, h2, h3, h4, hL1, hL2, hR]; norm_num
                · have hν_i : ν + 1 = i := by omega
                  have hμ_i : μ = i := by omega
                  have hν_ne_i : ν ≠ i := by omega
                  have hν_ne_i1 : ν ≠ i + 1 := by omega
                  have hν1_ne_N : ν + 1 ≠ N := by omega
                  have hμ2_ne_N : μ + 2 ≠ N := by omega
                  have h1 : oddBlockFactor N μ ν (decide (μ = ν)) * phiBlockMass i i μ ν = 0 := by
                    simp [phiBlockMass, hν_ne_i, hν_ne_i1]
                  have h2 : oddBlockFactor N μ (ν + 1) false * phiBlockMass i i μ (ν + 1) = 1 / 18 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hi0, hi_ne_N]
                    norm_num
                  have h3 : oddBlockFactor N (μ + 1) ν false * phiBlockMass i i (μ + 1) ν = 0 := by
                    simp [phiBlockMass, hν_ne_i, hν_ne_i1]
                  have h4 : oddBlockFactor N (μ + 1) (ν + 1) (decide (μ = ν)) *
                      phiBlockMass i i (μ + 1) (ν + 1) = 1 / 6 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have hL1 : slrwW N i μ = 3 / 4 := by
                    unfold slrwW
                    simp [hμ_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have hL2 : slrwW N i ν = 1 / 4 := by
                    unfold slrwW
                    simp [hν_i, hν_ne_i, hν_ne_i1, hi0, hi_ne_N]
                  have hR : remW N i i μ ν = 5 / 144 := by
                    unfold remW
                    simp [hN1, hi0, hiN, hμ1, hν2, hν1_ne_N, hμ2_ne_N]
                  rw [h1, h2, h3, h4, hL1, hL2, hR]; norm_num
                · have hμ_i : μ = i := by omega
                  have hν_i : ν = i := by omega
                  have hi2_ne_N : i + 2 ≠ N := by omega
                  have h1 : oddBlockFactor N μ ν (decide (μ = ν)) * phiBlockMass i i μ ν = 1 / 36 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hi0, hi_ne_N]
                    norm_num
                  have h2 : oddBlockFactor N μ (ν + 1) false * phiBlockMass i i μ (ν + 1) = 1 / 6 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have h3 : oddBlockFactor N (μ + 1) ν false * phiBlockMass i i (μ + 1) ν = 1 / 6 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have h4 : oddBlockFactor N (μ + 1) (ν + 1) (decide (μ = ν)) *
                      phiBlockMass i i (μ + 1) (ν + 1) = 1 / 6 := by
                    unfold oddBlockFactor phiBlockMass
                    simp [hμ_i, hν_i, hiN, hN_ne_i]
                  have hL1 : slrwW N i μ = 3 / 4 := by
                    unfold slrwW
                    simp [hμ_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have hL2 : slrwW N i ν = 3 / 4 := by
                    unfold slrwW
                    simp [hν_i, hi0, hiN, hi_ne_N, hN_ne_i]
                    norm_num
                  have hR : remW N i i μ ν = -5 / 144 := by
                    unfold remW
                    simp [hN1, hi0, hiN, hμ_i, hν_i, hi2_ne_N]
                  rw [h1, h2, h3, h4, hL1, hL2, hR]; norm_num
              · -- Interior diagonal: 0 < i and i + 1 < N!
                have hi_in : ¬(i = 0 ∨ i = N) := by omega
                have hterm_int : ∀ c1 c2 : ℕ, ∀ s : Bool,
                    oddBlockFactor N c1 c2 s * phiBlockMass i i c1 c2 =
                    (if c1 = i ∧ c2 = i then (if s then (1 : ℝ) / 36 else 1 / 18) else 0) +
                    (if c1 = i ∧ c2 = i + 1 then 1 / 12 else 0) +
                    (if c1 = i + 1 ∧ c2 = i then 1 / 12 else 0) +
                    (if c1 = i + 1 ∧ c2 = i + 1 then (if s then 1 / 36 else 1 / 18) else 0) := by
                  intro c1 c2 s
                  unfold oddBlockFactor phiBlockMass
                  by_cases h1 : c1 = i
                  · subst h1
                    by_cases h2 : c2 = c1
                    · subst h2; cases s <;> simp [hi_in] <;> norm_num
                    · by_cases h2' : c2 = c1 + 1
                      · subst h2'; simp [hi_in, hiN]; norm_num
                      · simp [h2, h2']
                  · by_cases h1' : c1 = i + 1
                    · subst h1'
                      by_cases h2 : c2 = i
                      · subst h2; simp [hi_in, hiN]; norm_num
                      · by_cases h2' : c2 = i + 1
                        · subst h2'; cases s <;> simp [hiN] <;> norm_num
                        · simp [h2, h2']
                    · simp [h1, h1']
                rw [hterm_int μ ν _, hterm_int μ (ν + 1) _,
                    hterm_int (μ + 1) ν _, hterm_int (μ + 1) (ν + 1) _]
                unfold slrwW remW
                obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
                have hm' : μ = k ∨ μ = k + 1 ∨ μ = k + 2 := by omega
                have hn' : ν = k ∨ ν = k + 1 ∨ ν = k + 2 := by omega
                have hne2 : ∀ m : ℕ, m ≠ m + 1 + 1 := fun m => by omega
                have hne2' : ∀ m : ℕ, m + 1 + 1 ≠ m := fun m => by omega
                simp only [hN1, hi0, hiN, false_and, ↓reduceIte]
                rcases hm' with rfl | rfl | rfl <;> rcases hn' with rfl | rfl | rfl <;>
                  (simp [hne2, hne2']; norm_num)

/-- **Exact all-`N` derivation of Table II from `T^(e) T^(o)`** (App. E,
Table II, p. 19): for EVERY lattice size `N ≥ 1` and EVERY `P ∈ P_N`, the
reduced brickwork operator `brickworkPNDirect N P = φ' ∘ T^(e) ∘ T^(o) ∘ φ (P)`
equals `slrw2Step N P + tableIIRemStep N P = brickworkPN N P`. -/
theorem brickworkPNDirect_eq_tableII (N : ℕ) (hN : 1 ≤ N) (P : Fin N → Fin N → ℝ) :
    brickworkPNDirect N P = brickworkPN N P := by
  ext μ ν
  unfold brickworkPNDirect
  rw [blkEven_fiber_sum]
  simp_rw [blkEven_fiber_sum]
  let u0 : Fin (2 * N) := ⟨2 * μ.val, by omega⟩
  let u1 : Fin (2 * N) := ⟨2 * μ.val + 1, by omega⟩
  let v0 : Fin (2 * N) := ⟨2 * ν.val, by omega⟩
  let v1 : Fin (2 * N) := ⟨2 * ν.val + 1, by omega⟩
  have hbu0 : blkOdd N u0 = ⟨μ.val, by omega⟩ := by ext; simp [blkOdd, u0]; omega
  have hbu1 : blkOdd N u1 = ⟨μ.val + 1, by omega⟩ := by ext; simp [blkOdd, u1]; omega
  have hbv0 : blkOdd N v0 = ⟨ν.val, by omega⟩ := by ext; simp [blkOdd, v0]; omega
  have hbv1 : blkOdd N v1 = ⟨ν.val + 1, by omega⟩ := by ext; simp [blkOdd, v1]; omega
  have heval : ∀ (u v : Fin (2 * N)),
      oddLayerPoly N (phiNorm N P) u v =
      oddBlockFactor N (blkOdd N u).val (blkOdd N v).val (decide (u = v)) *
        oddPhiMass N P (blkOdd N u) (blkOdd N v) := by
    intro u v
    unfold oddLayerPoly blockAvgPoly oddBlockFactor
    dsimp only
    rw [oddPhiMass_eq_sum N hN P (blkOdd N u) (blkOdd N v)]
    rw [blkOdd_fiber_card N hN (blkOdd N u), blkOdd_fiber_card N hN (blkOdd N v)]
    have heq : (blkOdd N u = blkOdd N v ↔ (blkOdd N u).val = (blkOdd N v).val) := Fin.ext_iff
    by_cases hc : blkOdd N u = blkOdd N v
    · rw [hc]
      by_cases hb : (blkOdd N v).val = 0 ∨ (blkOdd N v).val = N
      · simp only [hb, ↓reduceIte, one_mul]
      · simp only [hb, ↓reduceIte]
        by_cases huv : u = v <;> simp [huv]
    · have hcv : (blkOdd N u).val ≠ (blkOdd N v).val := fun h => hc (heq.mpr h)
      simp only [hc, hcv, ↓reduceIte, div_eq_inv_mul]
      split_ifs <;> ring
  change oddLayerPoly N (phiNorm N P) u0 v0 + oddLayerPoly N (phiNorm N P) u0 v1 +
      (oddLayerPoly N (phiNorm N P) u1 v0 + oddLayerPoly N (phiNorm N P) u1 v1) =
      brickworkPN N P μ ν
  rw [heval u0 v0, heval u0 v1, heval u1 v0, heval u1 v1, hbu0, hbu1, hbv0, hbv1]
  have hd00 : decide (u0 = v0) = decide (μ.val = ν.val) := by
    simp [Fin.ext_iff, u0, v0]
  have hd01 : decide (u0 = v1) = false := by
    simp [Fin.ext_iff, u0, v1]; omega
  have hd10 : decide (u1 = v0) = false := by
    simp [Fin.ext_iff, u1, v0]; omega
  have hd11 : decide (u1 = v1) = decide (μ.val = ν.val) := by
    simp [Fin.ext_iff, u1, v1]
  rw [hd00, hd01, hd10, hd11]
  unfold oddPhiMass brickworkPN slrw2Step tableIIRemStep
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hpm : ∀ c1 c2 : ℕ,
      (if i = j then
        (if c1 = i.val ∧ c2 = i.val then (1 : ℝ) / 6 else 0) +
        (if c1 = i.val ∧ c2 = i.val + 1 then 1 / 3 else 0) +
        (if c1 = i.val + 1 ∧ c2 = i.val then 1 / 3 else 0) +
        (if c1 = i.val + 1 ∧ c2 = i.val + 1 then 1 / 6 else 0)
      else
        if (c1 = i.val ∨ c1 = i.val + 1) ∧
           (c2 = j.val ∨ c2 = j.val + 1) then (1 : ℝ) / 4 else 0) =
      phiBlockMass i.val j.val c1 c2 := by
    intro c1 c2
    unfold phiBlockMass
    simp only [Fin.ext_iff]
  rw [hpm, hpm, hpm, hpm]
  have hsw : slrwWeight1D N i μ = slrwW N i.val μ.val ∧ slrwWeight1D N j ν = slrwW N j.val ν.val := by
    constructor <;> rfl
  have hrw : tableIIRemKernel N i j μ ν = remW N i.val j.val μ.val ν.val := by
    unfold tableIIRemKernel remW
    simp only [Fin.ext_iff]
  rw [hsw.1, hsw.2, hrw]
  have hnat := tableII_kernel_nat_eq N i.val j.val μ.val ν.val hN i.isLt j.isLt μ.isLt ν.isLt
  have hpull_p :
      oddBlockFactor N μ.val ν.val (decide (μ.val = ν.val)) * (phiBlockMass i.val j.val μ.val ν.val * P i j) +
      oddBlockFactor N μ.val (ν.val + 1) false * (phiBlockMass i.val j.val μ.val (ν.val + 1) * P i j) +
      (oddBlockFactor N (μ.val + 1) ν.val false * (phiBlockMass i.val j.val (μ.val + 1) ν.val * P i j) +
       oddBlockFactor N (μ.val + 1) (ν.val + 1) (decide (μ.val = ν.val)) *
         (phiBlockMass i.val j.val (μ.val + 1) (ν.val + 1) * P i j)) =
      (oddBlockFactor N μ.val ν.val (decide (μ.val = ν.val)) * phiBlockMass i.val j.val μ.val ν.val +
       oddBlockFactor N μ.val (ν.val + 1) false * phiBlockMass i.val j.val μ.val (ν.val + 1) +
       (oddBlockFactor N (μ.val + 1) ν.val false * phiBlockMass i.val j.val (μ.val + 1) ν.val +
        oddBlockFactor N (μ.val + 1) (ν.val + 1) (decide (μ.val = ν.val)) *
          phiBlockMass i.val j.val (μ.val + 1) (ν.val + 1))) * P i j := by ring
  rw [hpull_p, hnat]
  ring

theorem brickworkPNDirect_eq_tableII_N2 (P : Fin 2 → Fin 2 → ℝ) :
    brickworkPNDirect 2 P = brickworkPN 2 P :=
  brickworkPNDirect_eq_tableII 2 (by omega) P

/-- **Table II remainder has zero column sum for every `N` and `(i, j)`**
(probability conservation `∑_{μ,ν} R_tableII(i, j → μ, ν) = 0`, Eq. (G10)). -/
theorem tableIIRemKernel_sum_zero (N : ℕ) (i j : Fin N) :
    ∑ μ : Fin N, ∑ ν : Fin N, tableIIRemKernel N i j μ ν = 0 := by
  have hpt : ∀ (p q : Fin N) (c : ℝ),
      ∑ μ : Fin N, ∑ ν : Fin N, (if μ = p ∧ ν = q then c else 0) = c := by
    intro p q c
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro ν _ hν; simp [hν]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro μ _ hμ; simp [hμ]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hor : ∀ (p q : Fin N) (_hpq : p ≠ q) (c : ℝ),
      ∑ μ : Fin N, ∑ ν : Fin N, (if (μ = p ∧ ν = q) ∨ (μ = q ∧ ν = p) then c else 0) = 2 * c := by
    intro p q hpq c
    have hsplit : ∀ μ ν : Fin N,
        (if (μ = p ∧ ν = q) ∨ (μ = q ∧ ν = p) then c else 0) =
        (if μ = p ∧ ν = q then c else 0) + (if μ = q ∧ ν = p then c else 0) := by
      intro μ ν
      by_cases h1 : μ = p ∧ ν = q
      · rcases h1 with ⟨rfl, rfl⟩; simp [hpq]
      · by_cases h2 : μ = q ∧ ν = p
        · rcases h2 with ⟨rfl, rfl⟩; simp [hpq.symm]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, hpt]
    ring
  unfold tableIIRemKernel
  split_ifs with hN hij hi0 hiN hij1 hji1
  · simp
  · have h2 : 2 ≤ N := by omega
    let a0 : Fin N := ⟨0, by omega⟩
    let a1 : Fin N := ⟨1, by omega⟩
    have e0 : ∀ x : Fin N, (x.val = 0 ↔ x = a0) := fun x => by simp [Fin.ext_iff, a0]
    have e1 : ∀ x : Fin N, (x.val = 1 ↔ x = a1) := fun x => by simp [Fin.ext_iff, a1]
    have hne : a0 ≠ a1 := by simp [Fin.ext_iff, a0, a1]
    simp only [e0, e1]
    simp_rw [Finset.sum_add_distrib, hpt, hor a0 a1 hne]
    ring
  · have h2 : 2 ≤ N := by omega
    let aN1 : Fin N := ⟨N - 1, by omega⟩
    let aN2 : Fin N := ⟨N - 2, by omega⟩
    have e1 : ∀ x : Fin N, (x.val + 1 = N ↔ x = aN1) := fun x => by simp [Fin.ext_iff, aN1]; omega
    have e2 : ∀ x : Fin N, (x.val + 2 = N ↔ x = aN2) := fun x => by simp [Fin.ext_iff, aN2]; omega
    have hne : aN2 ≠ aN1 := by simp [Fin.ext_iff, aN1, aN2]; omega
    simp only [e1, e2]
    simp_rw [Finset.sum_add_distrib, hpt, hor aN2 aN1 hne]
    ring
  · have hlt : 0 < i.val := by omega
    have hgt : i.val + 1 < N := by omega
    let am : Fin N := ⟨i.val - 1, by omega⟩
    let a0 : Fin N := i
    let ap : Fin N := ⟨i.val + 1, by omega⟩
    have em : ∀ x : Fin N, (x.val + 1 = i.val ↔ x = am) := fun x => by simp [Fin.ext_iff, am]; omega
    have e0 : ∀ x : Fin N, (x.val = i.val ↔ x = a0) := fun x => by simp [Fin.ext_iff, a0]
    have ep : ∀ x : Fin N, (x.val = i.val + 1 ↔ x = ap) := fun x => by simp [Fin.ext_iff, ap]
    have hma0 : am ≠ a0 := by simp [Fin.ext_iff, am, a0]; omega
    have hmap : am ≠ ap := by simp [Fin.ext_iff, am, ap]
    have ha0p : a0 ≠ ap := by simp [Fin.ext_iff, a0, ap]
    simp only [em, e0, ep]
    simp_rw [Finset.sum_add_distrib, hpt, hor am a0 hma0, hor am ap hmap, hor a0 ap ha0p]
    ring
  · simp_rw [Finset.sum_add_distrib, hpt, hor i j hij]
    ring
  · simp_rw [Finset.sum_add_distrib, hpt, hor j i (Ne.symm hij)]
    ring
  · simp

/-! ### Exact global-FCS stationary distribution `π_N` of `B_{P_N}` -/

/-- Exact stationary distribution of the brickwork walk `B_{P_N}` on `P_N`:
`π_N(i, i) = 3 / (N(4N - 1))` and `π_N(i, j) = 4 / (N(4N - 1))` for `i ≠ j`,
corresponding to the uniform distribution over all `C(4N, 2) = 2N(4N - 1)`
two-local Majorana strings (`6` per diagonal brick, `16` per unordered pair
of distinct bricks). -/
def fcsStationary (N : ℕ) (i j : Fin N) : ℝ :=
  (if i = j then (3 : ℝ) else 4) / ((N : ℝ) * (4 * (N : ℝ) - 1))

theorem fcsStationary_sum_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ i : Fin N, ∑ j : Fin N, fcsStationary N i j = 1 := by
  unfold fcsStationary
  have hrow : ∀ i : Fin N,
      ∑ j : Fin N, (if i = j then (3 : ℝ) else 4) = 4 * (N : ℝ) - 1 := by
    intro i
    have hsplit : ∀ j : Fin N, (if i = j then (3 : ℝ) else 4) = 4 + (if i = j then -1 else 0) := by
      intro j; split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hrow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h4N : 4 * (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_inv_cancel₀ (mul_ne_zero hN0 h4N)

/-- The stationary diagonal shadow coefficient `(1/3) ∑_i π_N(i, i)` equals the
exact global FCS eigenvalue `1 / (4N - 1) = 1 / (2n - 1) = fcsAlpha (2N) 2`. -/
theorem fcsStationary_alpha_eq_global_fcs (N : ℕ) (hN : 1 ≤ N) :
    (1 / 3) * ∑ i : Fin N, fcsStationary N i i = fcsAlpha (2 * N) 2 := by
  rw [fcsAlpha_two_local (2 * N) (by omega)]
  unfold fcsStationary
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h4N : 4 * (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  push_cast
  field_simp [hN0, h4N]
  ring

/-- `phiNorm N (fcsStationary N)` is the exact constant-proportional Pauli
vector (all `Z_a` have entry `1/(2N(4N-1))`, all `ψ_{ab}` have entry
`1/(N(4N-1))`), so `oddLayerPoly N` and hence `brickworkPNDirect N` leave
`fcsStationary N` **strictly invariant for every `N ≥ 1`**! -/
theorem phiNorm_fcsStationary_entry (N : ℕ) (a b : Fin (2 * N)) :
    phiNorm N (fcsStationary N) a b =
      (if a = b then (1 : ℝ) / 2 else 1) / ((N : ℝ) * (4 * (N : ℝ) - 1)) := by
  unfold phiNorm fcsStationary
  by_cases hblk : blkEven N a = blkEven N b
  · simp only [hblk, ↓reduceIte]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; ring
    · simp only [hab, ↓reduceIte]; ring
  · have hab : a ≠ b := fun h => hblk (by rw [h])
    simp only [hblk, hab, ↓reduceIte]
    ring

theorem oddLayerPoly_phiNorm_fcsStationary (N : ℕ) (hN : 1 ≤ N) :
    oddLayerPoly N (phiNorm N (fcsStationary N)) = phiNorm N (fcsStationary N) := by
  ext a b
  rw [phiNorm_fcsStationary_entry]
  unfold oddLayerPoly blockAvgPoly
  simp_rw [phiNorm_fcsStationary_entry]
  set D : ℝ := (N : ℝ) * (4 * (N : ℝ) - 1)
  by_cases hc : blkOdd N a = blkOdd N b
  · rcases blkOdd_fiber_size_one_or_two N hN (blkOdd N b) with h1 | h2
    · obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
      have ha : a = u0 := Finset.mem_singleton.mp (hu0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hc⟩)
      have hb : b = u0 := Finset.mem_singleton.mp (hu0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩)
      subst ha; subst hb
      simp [hu0]
    · obtain ⟨u0, u1, hne, hu01⟩ := Finset.card_eq_two.mp h2
      have hcard : ({u0, u1} : Finset (Fin (2 * N))).card = 2 := Finset.card_pair hne
      simp only [hc, ↓reduceIte, hu01, hcard, Nat.reduceEqDiff, Finset.sum_pair hne, hne, Ne.symm hne]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]; ring
      · simp only [hab, ↓reduceIte]; ring
  · have hab : a ≠ b := fun h => hc (by rw [h])
    have hdisj : ∀ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = blkOdd N a),
        ∀ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = blkOdd N b), u ≠ v := by
      intro u hu v hv huv
      subst huv
      exact hc ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
    have hsum :
        ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = blkOdd N a),
        ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = blkOdd N b),
          (if u = v then (1 : ℝ) / 2 else 1) / D =
        ((Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = blkOdd N a).card : ℝ) *
        ((Finset.univ.filter fun v : Fin (2 * N) => blkOdd N v = blkOdd N b).card : ℝ) * (1 / D) := by
      have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = blkOdd N a),
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = blkOdd N b),
            (if u = v then (1 : ℝ) / 2 else 1) / D =
          ((Finset.univ.filter fun v : Fin (2 * N) => blkOdd N v = blkOdd N b).card : ℝ) * (1 / D) := by
        intro u hu
        calc
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = blkOdd N b),
              (if u = v then (1 : ℝ) / 2 else 1) / D
            = ∑ _v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = blkOdd N b), (1 / D) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              simp [hdisj u hu v hv]
          _ = ((Finset.univ.filter fun v : Fin (2 * N) => blkOdd N v = blkOdd N b).card : ℝ) * (1 / D) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hca : ((Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = blkOdd N a).card : ℝ) ≠ 0 := by
      rcases blkOdd_fiber_size_one_or_two N hN (blkOdd N a) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num
    have hcb : ((Finset.univ.filter fun v : Fin (2 * N) => blkOdd N v = blkOdd N b).card : ℝ) ≠ 0 := by
      rcases blkOdd_fiber_size_one_or_two N hN (blkOdd N b) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num
    simp only [hc, hab, ↓reduceIte]
    rw [hsum]
    field_simp [hca, hcb]

/-- **Exact global-FCS stationarity of `B_{P_N}` for every `N ≥ 1`**:
`brickworkPNDirect N (fcsStationary N) = fcsStationary N`. -/
theorem brickworkPNDirect_stationary_fcs (N : ℕ) (hN : 1 ≤ N) :
    brickworkPNDirect N (fcsStationary N) = fcsStationary N := by
  apply phiNorm_injective N
  rw [← brickwork_preserves_phiNorm, oddLayerPoly_phiNorm_fcsStationary N hN,
      evenLayerPoly_phiNorm]

/-! ### Erratum `e006` (Lemma 3 broken proof step) & Repaired All-`N` Lemma 3 -/

/-- Counterexample polynomial `y = Y_{00} - Y_{11} ∈ P_2` for `N = 2`. -/
def lemma3CounterexampleY : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

theorem lemma3CounterexampleY_ne_zero : lemma3CounterexampleY ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [lemma3CounterexampleY] at h00

theorem brickworkPN_N2_eigen_half :
    brickworkPN 2 lemma3CounterexampleY = (1 / 2 : ℝ) • lemma3CounterexampleY := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
  · simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      lemma3CounterexampleY, Fin.sum_univ_two]
    norm_num

theorem brickworkPN_N2_iter_eigen_half (t : ℕ) :
    (brickworkPN 2)^[t] lemma3CounterexampleY = ((1 / 2 : ℝ) ^ t) • lemma3CounterexampleY := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have hlin : ∀ (c : ℝ) (P : Fin 2 → Fin 2 → ℝ),
        brickworkPN 2 (c • P) = c • brickworkPN 2 P := by
      intro c P
      ext μ ν
      simp only [brickworkPN, slrw2Step, tableIIRemStep, Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, brickworkPN_N2_eigen_half, smul_smul, pow_succ]

/-- **Erratum `e006` (Invalid proof of Lemma 3, p. 17)**:
The proof of Lemma 3 argues by contradiction that for any nonzero `y ∈ P_N`,
"the infinite application of `B_{P_n}` to `φ(y)` yields a non-zero polynomial".
In fact, for `N = 2` and the nonzero symmetric polynomial `y = Y_{00} - Y_{11}`
(`φ(y) ≠ 0`), `B_{P_2}^t(y) = (1/2)^t • y → 0` as `t → ∞` (so infinite
application of `B` vanishes on every mean-zero element of `P_N`). -/
theorem erratum_e006_lemma3_proof_refutation :
    phiNorm 2 lemma3CounterexampleY ≠ 0 ∧
    (∀ t : ℕ, (brickworkPNDirect 2)^[t] lemma3CounterexampleY =
      ((1 / 2 : ℝ) ^ t) • lemma3CounterexampleY) ∧
    (∀ i j : Fin 2,
      Filter.Tendsto (fun t => ((brickworkPNDirect 2)^[t] lemma3CounterexampleY) i j)
        Filter.atTop (nhds 0)) := by
  have heq : brickworkPNDirect 2 = brickworkPN 2 := funext brickworkPNDirect_eq_tableII_N2
  have hphi : phiNorm 2 lemma3CounterexampleY ≠ 0 := by
    intro h
    have h0 : phiNorm 2 0 = 0 := by ext a b; simp [phiNorm]
    exact lemma3CounterexampleY_ne_zero (phiNorm_injective 2 (h.trans h0.symm))
  have hiter : ∀ t : ℕ, (brickworkPNDirect 2)^[t] lemma3CounterexampleY =
      ((1 / 2 : ℝ) ^ t) • lemma3CounterexampleY := by
    intro t; rw [heq]; exact brickworkPN_N2_iter_eigen_half t
  refine ⟨hphi, hiter, fun i j => ?_⟩
  simp_rw [hiter, Pi.smul_apply, smul_eq_mul]
  have ht : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ht.mul_const (lemma3CounterexampleY i j)

/-! ### Brand-new all-`N` proof of Lemma 3 (faithfulness of `P_N`) -/

private theorem blkOdd_fiber_sum_zero (N : ℕ) (hN : 1 ≤ N) (f : Fin (2 * N) → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = ⟨0, by omega⟩), f u =
      f ⟨0, by omega⟩ := by
  have hEq : (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = ⟨0, by omega⟩) =
      {⟨0, by omega⟩} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, blkOdd]
    omega
  rw [hEq, Finset.sum_singleton]

private theorem blkOdd_fiber_sum_mid (N : ℕ) (c : ℕ) (hc1 : 1 ≤ c) (hcN : c < N)
    (f : Fin (2 * N) → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = ⟨c, by omega⟩), f u =
      f ⟨2 * c - 1, by omega⟩ + f ⟨2 * c, by omega⟩ := by
  let u0 : Fin (2 * N) := ⟨2 * c - 1, by omega⟩
  let u1 : Fin (2 * N) := ⟨2 * c, by omega⟩
  have hEq : (Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = ⟨c, by omega⟩) = {u0, u1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, blkOdd, u0, u1]
    omega
  rw [hEq, Finset.sum_pair]
  simp [Fin.ext_iff, u0, u1]; omega

private theorem oddLayerPoly_eq_zero_imp_blockSum_zero (N : ℕ) (hN : 1 ≤ N)
    (X : Fin (2 * N) → Fin (2 * N) → ℝ)
    (hX : oddLayerPoly N X = 0) (c1 c2 : Fin (N + 1)) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * N) => blkOdd N u = c1),
    ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * N) => blkOdd N v = c2), X u v = 0 := by
  have hex1 : ∃ a : Fin (2 * N), blkOdd N a = c1 := by
    by_cases h : c1.val = N
    · exact ⟨⟨2 * N - 1, by omega⟩, by ext; simp [blkOdd]; omega⟩
    · exact ⟨⟨2 * c1.val, by omega⟩, by ext; simp [blkOdd]; omega⟩
  have hex2 : ∃ b : Fin (2 * N), blkOdd N b = c2 := by
    by_cases h : c2.val = N
    · exact ⟨⟨2 * N - 1, by omega⟩, by ext; simp [blkOdd]; omega⟩
    · exact ⟨⟨2 * c2.val, by omega⟩, by ext; simp [blkOdd]; omega⟩
  rcases hex1 with ⟨a, rfl⟩
  rcases hex2 with ⟨b, rfl⟩
  have hab := congr_fun (congr_fun hX a) b
  unfold oddLayerPoly blockAvgPoly at hab
  by_cases hc : blkOdd N a = blkOdd N b
  · rcases blkOdd_fiber_size_one_or_two N hN (blkOdd N b) with h1 | h2
    · simpa [hc, h1] using hab
    · simp only [hc, ↓reduceIte, h2, Nat.reduceEqDiff, Pi.zero_apply] at hab
      have hnz : (if a = b then (1 : ℝ) / 6 else 1 / 3) ≠ 0 := by split_ifs <;> norm_num
      simpa [hc] using (mul_eq_zero.mp hab).resolve_left hnz
  · simp only [hc, ↓reduceIte, Pi.zero_apply] at hab
    have hca : ((Finset.univ.filter fun u : Fin (2 * N) => blkOdd N u = blkOdd N a).card : ℝ) ≠ 0 := by
      rcases blkOdd_fiber_size_one_or_two N hN (blkOdd N a) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num
    have hcb : ((Finset.univ.filter fun v : Fin (2 * N) => blkOdd N v = blkOdd N b).card : ℝ) ≠ 0 := by
      rcases blkOdd_fiber_size_one_or_two N hN (blkOdd N b) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num
    exact (div_eq_zero_iff.mp hab).resolve_right (mul_ne_zero hca hcb)

/-- **Triangular kernel triviality `ker(T^(o)) ∩ φ(P_N) = {0}` for ALL `N ≥ 1`**:
Because `T^(o)` leaves boundary qubit `0` uncoupled, vanishing of all odd-block
sums forces `P i j = 0` by immediate lexicographic induction on `(i, j)`. -/
theorem oddLayerPoly_phiNorm_injective (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Fin N → ℝ) (hP : oddLayerPoly N (phiNorm N P) = 0) :
    P = 0 := by
  have hblk := oddLayerPoly_eq_zero_imp_blockSum_zero N hN (phiNorm N P) hP
  have hzero : ∀ (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N), P ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih_i =>
      intro hi j
      induction j using Nat.strong_induction_on with
      | h j ih_j =>
        intro hj
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hj0 : j = 0
          · subst hj0
            have h00 := hblk ⟨0, by omega⟩ ⟨0, by omega⟩
            rw [blkOdd_fiber_sum_zero N hN] at h00
            rw [blkOdd_fiber_sum_zero N hN] at h00
            have hb0 : blkEven N ⟨0, by omega⟩ = ⟨0, hi⟩ := by ext; simp [blkEven]
            simp only [phiNorm, hb0, ↓reduceIte] at h00
            linarith
          · have h0j := hblk ⟨0, by omega⟩ ⟨j, by omega⟩
            rw [blkOdd_fiber_sum_zero N hN, blkOdd_fiber_sum_mid N j (by omega) hj] at h0j
            have hb0 : blkEven N ⟨0, by omega⟩ = ⟨0, hi⟩ := by ext; simp [blkEven]
            have hbj_prev : blkEven N ⟨2 * j - 1, by omega⟩ = ⟨j - 1, by omega⟩ := by
              ext; simp [blkEven]; omega
            have hbj_cur : blkEven N ⟨2 * j, by omega⟩ = ⟨j, hj⟩ := by
              ext; simp [blkEven]
            have hprev : P ⟨0, hi⟩ ⟨j - 1, by omega⟩ = 0 := ih_j (j - 1) (by omega) (by omega)
            have hne_cur : (⟨0, hi⟩ : Fin N) ≠ ⟨j, hj⟩ := by simp [Fin.ext_iff]; omega
            have h1 : phiNorm N P ⟨0, by omega⟩ ⟨2 * j - 1, by omega⟩ = 0 := by
              unfold phiNorm
              rw [hb0, hbj_prev]
              by_cases hj1 : (⟨0, hi⟩ : Fin N) = ⟨j - 1, by omega⟩
              · rw [hj1] at hprev
                simp [hj1, hprev]
              · simp [hj1, hprev]
            have h2 : phiNorm N P ⟨0, by omega⟩ ⟨2 * j, by omega⟩ =
                (1 / 4) * P ⟨0, hi⟩ ⟨j, hj⟩ := by
              unfold phiNorm
              rw [hb0, hbj_cur]
              simp [hne_cur]
            rw [h1, h2] at h0j
            linarith
        · by_cases hj0 : j = 0
          · subst hj0
            have hi0' := hblk ⟨i, by omega⟩ ⟨0, by omega⟩
            rw [blkOdd_fiber_sum_mid N i (by omega) hi] at hi0'
            simp_rw [blkOdd_fiber_sum_zero N hN] at hi0'
            have hb0 : blkEven N ⟨0, by omega⟩ = ⟨0, hj⟩ := by ext; simp [blkEven]
            have hbi_prev : blkEven N ⟨2 * i - 1, by omega⟩ = ⟨i - 1, by omega⟩ := by
              ext; simp [blkEven]; omega
            have hbi_cur : blkEven N ⟨2 * i, by omega⟩ = ⟨i, hi⟩ := by
              ext; simp [blkEven]
            have hprev : P ⟨i - 1, by omega⟩ ⟨0, hj⟩ = 0 := ih_i (i - 1) (by omega) (by omega) 0 hj
            have hne_cur : (⟨i, hi⟩ : Fin N) ≠ ⟨0, hj⟩ := by simp [Fin.ext_iff]; omega
            have h1 : phiNorm N P ⟨2 * i - 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
              unfold phiNorm
              rw [hbi_prev, hb0]
              by_cases hi1 : (⟨i - 1, by omega⟩ : Fin N) = ⟨0, hj⟩
              · have h00 : P ⟨0, hj⟩ ⟨0, hj⟩ = 0 := by
                  simpa [hi1] using hprev
                simp [hi1, h00]
              · simp [hi1, hprev]
            have h2 : phiNorm N P ⟨2 * i, by omega⟩ ⟨0, by omega⟩ =
                (1 / 4) * P ⟨i, hi⟩ ⟨0, hj⟩ := by
              unfold phiNorm
              rw [hbi_cur, hb0]
              simp [hne_cur]
            rw [h1, h2] at hi0'
            linarith
          · have hij := hblk ⟨i, by omega⟩ ⟨j, by omega⟩
            rw [blkOdd_fiber_sum_mid N i (by omega) hi] at hij
            simp_rw [blkOdd_fiber_sum_mid N j (by omega) hj] at hij
            have hbi_prev : blkEven N ⟨2 * i - 1, by omega⟩ = ⟨i - 1, by omega⟩ := by
              ext; simp [blkEven]; omega
            have hbi_cur : blkEven N ⟨2 * i, by omega⟩ = ⟨i, hi⟩ := by
              ext; simp [blkEven]
            have hbj_prev : blkEven N ⟨2 * j - 1, by omega⟩ = ⟨j - 1, by omega⟩ := by
              ext; simp [blkEven]; omega
            have hbj_cur : blkEven N ⟨2 * j, by omega⟩ = ⟨j, hj⟩ := by
              ext; simp [blkEven]
            have hpp : P ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ = 0 :=
              ih_i (i - 1) (by omega) (by omega) (j - 1) (by omega)
            have hpc : P ⟨i - 1, by omega⟩ ⟨j, hj⟩ = 0 :=
              ih_i (i - 1) (by omega) (by omega) j hj
            have hcp : P ⟨i, hi⟩ ⟨j - 1, by omega⟩ = 0 :=
              ih_j (j - 1) (by omega) (by omega)
            have ht1 : phiNorm N P ⟨2 * i - 1, by omega⟩ ⟨2 * j - 1, by omega⟩ = 0 := by
              unfold phiNorm
              rw [hbi_prev, hbj_prev]
              by_cases he : (⟨i - 1, by omega⟩ : Fin N) = ⟨j - 1, by omega⟩
              · rw [he] at hpp; simp [he, hpp]
              · simp [he, hpp]
            have ht2 : phiNorm N P ⟨2 * i - 1, by omega⟩ ⟨2 * j, by omega⟩ = 0 := by
              unfold phiNorm
              rw [hbi_prev, hbj_cur]
              by_cases he : (⟨i - 1, by omega⟩ : Fin N) = ⟨j, hj⟩
              · rw [he] at hpc; simp [he, hpc]
              · simp [he, hpc]
            have ht3 : phiNorm N P ⟨2 * i, by omega⟩ ⟨2 * j - 1, by omega⟩ = 0 := by
              unfold phiNorm
              rw [hbi_cur, hbj_prev]
              by_cases he : (⟨i, hi⟩ : Fin N) = ⟨j - 1, by omega⟩
              · rw [he] at hcp; simp [he, hcp]
              · simp [he, hcp]
            rw [ht1, ht2, ht3] at hij
            unfold phiNorm at hij
            rw [hbi_cur, hbj_cur] at hij
            by_cases heij : (⟨i, hi⟩ : Fin N) = ⟨j, hj⟩
            · have h2eq : (⟨2 * i, by omega⟩ : Fin (2 * N)) = ⟨2 * j, by omega⟩ := by
                have hval : i = j := congrArg Fin.val heij
                subst hval; rfl
              simp only [heij, h2eq, ↓reduceIte] at hij
              have : P ⟨j, hj⟩ ⟨j, hj⟩ = 0 := by linarith
              simpa [heij] using this
            · simp only [heij, ↓reduceIte] at hij
              linarith
  ext i j
  exact hzero i.val i.isLt j.val j.isLt

/-- **Repaired Lemma 3 (strict positive definiteness & all-`N` faithfulness of `P_N`)**:
For every `N ≥ 1` and every nonzero `P ∈ P_N`,
`⟨phiNorm N P, phiNorm N (brickworkPNDirect N P)⟩_w = ‖T^(o)(phiNorm N P)‖_w² > 0`.
Consequently `brickworkPNDirect N` is injective, and every power
`(brickworkPNDirect N)^[t]` (`t : ℕ`) is injective — proving Lemma 3's
faithfulness statement without the flawed `t → ∞` argument of p. 17. -/
theorem lemma3_brickwork_posDef (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Fin N → ℝ) (hP : P ≠ 0) :
    0 < polyInner (phiNorm N P) (phiNorm N (brickworkPNDirect N P)) := by
  rw [← brickwork_preserves_phiNorm]
  have h1 :
      polyInner (phiNorm N P) (evenLayerPoly N (oddLayerPoly N (phiNorm N P))) =
      polyInner (evenLayerPoly N (phiNorm N P)) (oddLayerPoly N (phiNorm N P)) :=
    (blockAvgPoly_selfAdjoint (blkEven N) (blkEven_fiber_size_one_or_two N) _ _).symm
  rw [h1, evenLayerPoly_phiNorm]
  have h2 :
      polyInner (phiNorm N P) (oddLayerPoly N (phiNorm N P)) =
      polyInner (oddLayerPoly N (phiNorm N P)) (oddLayerPoly N (phiNorm N P)) := by
    calc
      polyInner (phiNorm N P) (oddLayerPoly N (phiNorm N P))
        = polyInner (phiNorm N P) (oddLayerPoly N (oddLayerPoly N (phiNorm N P))) := by
          unfold oddLayerPoly
          rw [blockAvgPoly_idempotent (blkOdd N) (blkOdd_fiber_size_one_or_two N hN)]
      _ = polyInner (oddLayerPoly N (phiNorm N P)) (oddLayerPoly N (phiNorm N P)) :=
          (blockAvgPoly_selfAdjoint (blkOdd N) (blkOdd_fiber_size_one_or_two N hN) _ _).symm
  rw [h2]
  have hnn := polyInner_self_nonneg (oddLayerPoly N (phiNorm N P))
  refine lt_of_le_of_ne hnn fun heq => ?_
  have h0 : oddLayerPoly N (phiNorm N P) = 0 :=
    (polyInner_self_eq_zero_iff _).mp heq.symm
  exact hP (oddLayerPoly_phiNorm_injective N hN P h0)

theorem lemma3_faithfulness_repaired (N : ℕ) (hN : 1 ≤ N) (t : ℕ) :
    Function.Injective ((brickworkPNDirect N)^[t]) := by
  have hlin : ∀ P Q : Fin N → Fin N → ℝ,
      brickworkPNDirect N (P - Q) = brickworkPNDirect N P - brickworkPNDirect N Q := by
    intro P Q
    have hphi : phiNorm N (P - Q) = phiNorm N P - phiNorm N Q := by
      ext a b; simp only [Pi.sub_apply, phiNorm]; split_ifs <;> ring
    have hodd : ∀ X Y : Fin (2 * N) → Fin (2 * N) → ℝ,
        oddLayerPoly N (X - Y) = oddLayerPoly N X - oddLayerPoly N Y := by
      intro X Y; ext a b
      unfold oddLayerPoly blockAvgPoly
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      split_ifs <;> ring
    ext μ ν
    unfold brickworkPNDirect
    rw [hphi, hodd]
    simp [Finset.sum_sub_distrib]
  have hinj1 : Function.Injective (brickworkPNDirect N) := by
    intro P Q hPQ
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hpos := lemma3_brickwork_posDef N hN (P - Q) hsub_ne
    have hsub_zero : brickworkPNDirect N (P - Q) = 0 := by
      rw [hlin, hPQ, sub_self]
    have hphi0 : phiNorm N (0 : Fin N → Fin N → ℝ) = 0 := by ext a b; simp [phiNorm]
    rw [hsub_zero, hphi0] at hpos
    simp [polyInner] at hpos
  exact hinj1.iterate t

end Qatlib.Papers.AdaptiveFCS25.ShadowChannelAndTwirl
