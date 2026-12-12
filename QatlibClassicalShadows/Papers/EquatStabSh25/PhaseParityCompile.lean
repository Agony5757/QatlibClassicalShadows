module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Appendix C prefix-parity compilation of equatorial stabilizer phases

[EquatStabSh25], Appendix C Eqs. (C1)–(C6), compiles any long-range CZ and
local diagonal phase layer into `ZMod 4` phase weights indexed by the
`n (n + 1) / 2` contiguous interval parities `[j, k] = x_j ⊕ ⋯ ⊕ x_{k-1} = y_j ⊕ y_k`
with prefix parities `y_k = x_0 ⊕ ⋯ ⊕ x_{k-1}` (`y_0 = 0`).

Each selected `CZ_{μ,ν}` edge expands into at most six interval-parity terms via
`(-1)^((a ⊕ b)(c ⊕ d)) = i^(2(a ⊕ b) + 2(c ⊕ d) + (a ⊕ c) + (a ⊕ d) + (b ⊕ c) + (b ⊕ d))`,
giving exact `O(n²)` classical compilation updates and `n (n + 1) / 2` phase-table slots.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

namespace QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParityCompile

/-- An ordered pair of prefix-parity gap indices `0 ≤ a < b ≤ n`, indexing the
contiguous interval parity `y_a ⊕ y_b = x_a ⊕ ⋯ ⊕ x_{b-1}`. -/
abbrev GapPair (n : ℕ) := { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 }

/-- Exact number of interval-parity slots: `(n + 1).choose 2 = n (n + 1) / 2`. -/
theorem gapPair_card (n : ℕ) : Fintype.card (GapPair n) = (n + 1).choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Exact closed form `n (n + 1) / 2` for the phase-table memory size. -/
theorem gapPair_card_eq_mul_div (n : ℕ) : Fintype.card (GapPair n) = n * (n + 1) / 2 := by
  rw [gapPair_card, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- Convert a Boolean bit to `ZMod 2`. -/
def bitZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert a Boolean bit to `ZMod 4`. -/
def bitZ4 (b : Bool) : ZMod 4 := if b then 1 else 0

/-- Quarter-turn phase `i^u` for `u : ZMod 4`. -/
def iPow (u : ZMod 4) : ℂ := Complex.I ^ u.val

theorem iPow_zero : iPow 0 = 1 := by
  simp [iPow]

private theorem iPow_one : iPow 1 = Complex.I := by
  have h : (1 : ZMod 4).val = 1 := rfl
  rw [iPow, h, pow_one]

private theorem iPow_two : iPow 2 = -1 := by
  have h : (2 : ZMod 4).val = 2 := rfl
  rw [iPow, h, Complex.I_sq]

private theorem iPow_three : iPow 3 = -Complex.I := by
  have h : (3 : ZMod 4).val = 3 := rfl
  rw [iPow, h, pow_succ, Complex.I_sq]
  ring

theorem iPow_add (u v : ZMod 4) : iPow (u + v) = iPow u * iPow v := by
  have hmod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
    have hk := (Nat.div_add_mod k 4).symm
    have h4 : Complex.I ^ 4 = 1 := by
      have : (4 : ℕ) = 2 + 2 := rfl
      rw [this, pow_add, Complex.I_sq]
      norm_num
    nth_rw 2 [hk]
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  rw [iPow, ZMod.val_add, hmod, pow_add, iPow, iPow]

theorem iPow_sum {α : Type} (s : Finset α) (f : α → ZMod 4) :
    iPow (∑ a ∈ s, f a) = ∏ a ∈ s, iPow (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]

/-- Prefix parity `y_k = x_0 ⊕ ⋯ ⊕ x_{k-1}` in `ZMod 2` (Eq. (C2), with `y_0 = 0`). -/
def prefixParityZ2 {n : ℕ} (x : Fin n → Bool) (k : Fin (n + 1)) : ZMod 2 :=
  ∑ i : Fin n, if i.val < k.val then bitZ2 (x i) else 0

/-- Boolean prefix parity `y_k` (Eq. (C2)). -/
def prefixParity {n : ℕ} (x : Fin n → Bool) (k : Fin (n + 1)) : Bool :=
  decide (prefixParityZ2 x k = 1)

theorem bitZ2_xor (a b : Bool) : bitZ2 (xor a b) = bitZ2 a + bitZ2 b := by
  cases a <;> cases b <;> decide

private theorem bitZ2_decide (z : ZMod 2) : bitZ2 (decide (z = 1)) = z := by
  fin_cases z
  · change bitZ2 (decide ((0 : ZMod 2) = 1)) = 0; decide
  · change bitZ2 (decide ((1 : ZMod 2) = 1)) = 1; decide

private theorem decide_bitZ2 (b : Bool) : decide (bitZ2 b = 1) = b := by
  cases b <;> decide

theorem bitZ2_prefixParity {n : ℕ} (x : Fin n → Bool) (k : Fin (n + 1)) :
    bitZ2 (prefixParity x k) = prefixParityZ2 x k :=
  bitZ2_decide (prefixParityZ2 x k)

/-- Boundary condition `y_0 = 0` (Appendix C, Eq. (C4)). -/
theorem prefixParity_zero {n : ℕ} (x : Fin n → Bool) :
    prefixParity x 0 = false := by
  simp [prefixParity, prefixParityZ2]

/-- Prefix-parity recurrence `y_{i+1} = y_i ⊕ x_i`. -/
theorem prefixParity_succ {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    prefixParity x i.succ = xor (prefixParity x i.castSucc) (x i) := by
  have hz : prefixParityZ2 x i.succ = prefixParityZ2 x i.castSucc + bitZ2 (x i) := by
    simp only [prefixParityZ2, Fin.val_succ, Fin.val_castSucc]
    have hsplit : ∀ j : Fin n,
        (if j.val < i.val + 1 then bitZ2 (x j) else 0) =
          (if j.val < i.val then bitZ2 (x j) else 0) + (if j = i then bitZ2 (x j) else 0) := by
      intro j
      by_cases hlt : j.val < i.val
      · have hne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        have hlt1 : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt1, hne]
      · by_cases heq : j = i
        · subst heq
          simp
        · have hnot : ¬ j.val < i.val + 1 := by
            intro h
            have hle : j.val ≤ i.val := Nat.lt_succ_iff.mp h
            have hgt : i.val ≤ j.val := Nat.le_of_not_lt hlt
            exact heq (Fin.ext (Nat.le_antisymm hle hgt))
          simp [hlt, heq, hnot]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  rw [← decide_bitZ2 (xor (prefixParity x i.castSucc) (x i)), bitZ2_xor, bitZ2_prefixParity,
    ← hz, prefixParity]

/-- Appendix C Eq. (C3): each input bit is recovered as the difference of adjacent prefix parities,
`x_i = y_i ⊕ y_{i+1}` (with `y_0 = 0`, so `x_0 = y_1`). -/
theorem bit_from_prefixParity {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    x i = xor (prefixParity x i.castSucc) (prefixParity x i.succ) := by
  rw [prefixParity_succ]
  cases prefixParity x i.castSucc <;> cases x i <;> rfl

/-- Contiguous interval parity `[a, b) = y_a ⊕ y_b = x_a ⊕ ⋯ ⊕ x_{b-1}`. -/
def intervalParity {n : ℕ} (x : Fin n → Bool) (p : GapPair n) : Bool :=
  xor (prefixParity x p.val.1) (prefixParity x p.val.2)

/-- `intervalParity x ⟨(a, b), _⟩` equals the modulo-2 sum of `x_i` over `a ≤ i < b`. -/
theorem intervalParity_eq_sum {n : ℕ} (x : Fin n → Bool) (p : GapPair n) :
    bitZ2 (intervalParity x p) =
      ∑ i : Fin n, if p.val.1.val ≤ i.val ∧ i.val < p.val.2.val then bitZ2 (x i) else 0 := by
  rw [intervalParity, bitZ2_xor, bitZ2_prefixParity, bitZ2_prefixParity]
  simp only [prefixParityZ2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : p.val.1.val < p.val.2.val := p.property
  by_cases h1 : i.val < p.val.1.val
  · have h2 : i.val < p.val.2.val := lt_trans h1 hlt
    have hnot : ¬ p.val.1.val ≤ i.val := not_le.mpr h1
    simp only [h1, h2, hnot, false_and, ↓reduceIte]
    cases x i <;> decide
  · have hge : p.val.1.val ≤ i.val := le_of_not_gt h1
    by_cases h2 : i.val < p.val.2.val
    · simp [h1, h2, hge]
    · simp [h1, h2, hge]

/-- Appendix C (before Eq. (C4)): `(-1)^(u v) = i^(3u + 3v + (u ⊕ v))`. -/
theorem cz_mod4_identity (u v : Bool) :
    (if u && v then (-1 : ℂ) else 1) =
      iPow (3 * bitZ4 u + 3 * bitZ4 v + bitZ4 (xor u v)) := by
  cases u <;> cases v
  · exact (show (3 * bitZ4 false + 3 * bitZ4 false + bitZ4 false : ZMod 4) = 0 by decide) ▸ iPow_zero.symm
  · exact (show (3 * bitZ4 false + 3 * bitZ4 true + bitZ4 true : ZMod 4) = 0 by decide) ▸ iPow_zero.symm
  · exact (show (3 * bitZ4 true + 3 * bitZ4 false + bitZ4 true : ZMod 4) = 0 by decide) ▸ iPow_zero.symm
  · exact (show (3 * bitZ4 true + 3 * bitZ4 true + bitZ4 false : ZMod 4) = 2 by decide) ▸ iPow_two.symm

/-- Appendix C Eq. (C5): 3-variable XOR modulo-4 phase decomposition. -/
theorem xor3_mod4_identity (a b c : Bool) :
    iPow (bitZ4 (xor (xor a b) c)) =
      iPow (3 * bitZ4 a + 3 * bitZ4 b + 3 * bitZ4 c +
        3 * bitZ4 (xor a b) + 3 * bitZ4 (xor a c) + 3 * bitZ4 (xor b c)) := by
  refine congrArg iPow ?_
  cases a <;> cases b <;> cases c <;> decide

/-- 4-variable XOR modulo-4 phase decomposition into six pairwise XOR terms. -/
theorem xor4_mod4_identity (a b c d : Bool) :
    iPow (bitZ4 (xor (xor a b) (xor c d))) =
      iPow (3 * bitZ4 (xor a b) + 3 * bitZ4 (xor c d) +
        bitZ4 (xor a c) + bitZ4 (xor a d) + bitZ4 (xor b c) + bitZ4 (xor b d)) := by
  refine congrArg iPow ?_
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Appendix C Eq. (C6): exact 6-term pairwise-XOR expansion of a single CZ gate in the
prefix-parity basis, valid uniformly for all `a, b, c, d : Bool`. -/
theorem cz_prefix_expansion (a b c d : Bool) :
    (if xor a b && xor c d then (-1 : ℂ) else 1) =
      iPow (2 * bitZ4 (xor a b) + 2 * bitZ4 (xor c d) +
        bitZ4 (xor a c) + bitZ4 (xor a d) + bitZ4 (xor b c) + bitZ4 (xor b d)) := by
  rw [cz_mod4_identity (xor a b) (xor c d), iPow_add, xor4_mod4_identity, ← iPow_add]
  refine congrArg iPow ?_
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Helper adding weight `w` to the unique unordered gap pair `{u, v}` when `u ≠ v`. -/
def slotDelta {n : ℕ} (u v : Fin (n + 1)) (w : ZMod 4) (p : GapPair n) : ZMod 4 :=
  if (p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u) then w else 0

private theorem slotDelta_sum {n : ℕ} (u v : Fin (n + 1)) (w : ZMod 4) (x : Fin n → Bool) :
    (∑ p : GapPair n, slotDelta u v w p * bitZ4 (intervalParity x p)) =
      w * bitZ4 (xor (prefixParity x u) (prefixParity x v)) := by
  by_cases huv : u = v
  · subst huv
    have h0 : ∀ p : GapPair n, slotDelta u u w p = 0 := by
      intro p
      have hne : p.val.1 ≠ p.val.2 := p.property.ne
      simp only [slotDelta, or_self]
      split_ifs with h
      · exact False.elim (hne (h.1.trans h.2.symm))
      · rfl
    simp [h0, bitZ4]
  · rcases lt_or_gt_of_ne huv with hlt | hgt
    · let q : GapPair n := ⟨(u, v), hlt⟩
      rw [Finset.sum_eq_single q]
      · simp [q, slotDelta, intervalParity]
      · intro p _ hp
        have hcond : ¬ ((p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hp (Subtype.ext (Prod.ext h1 h2))
          · exact absurd (h1 ▸ h2 ▸ p.property) (not_lt_of_gt hlt)
        simp [slotDelta, hcond]
      · simp
    · let q : GapPair n := ⟨(v, u), hgt⟩
      rw [Finset.sum_eq_single q]
      · have hcomm : xor (prefixParity x v) (prefixParity x u) =
            xor (prefixParity x u) (prefixParity x v) := Bool.xor_comm _ _
        simp [q, slotDelta, intervalParity, hcomm]
      · intro p _ hp
        have hcond : ¬ ((p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd (h1 ▸ h2 ▸ p.property) (not_lt_of_gt hgt)
          · exact hp (Subtype.ext (Prod.ext h1 h2))
        simp [slotDelta, hcond]
      · simp

/-- Single-edge `ZMod 4` slot weights produced by compiling `CZ_{μ,ν}` via Eq. (C6). -/
def edgeSlotWeight {n : ℕ} (e : Edge n) (p : GapPair n) : ZMod 4 :=
  let a := e.val.1.castSucc
  let b := e.val.1.succ
  let c := e.val.2.castSucc
  let d := e.val.2.succ
  slotDelta a b 2 p + slotDelta c d 2 p +
    slotDelta a c 1 p + slotDelta a d 1 p + slotDelta b c 1 p + slotDelta b d 1 p

/-- Compiling a single long-range `CZ` edge reproduces its exact phase on all `x : Fin n → Bool`. -/
theorem edgeSlotWeight_phase {n : ℕ} (e : Edge n) (x : Fin n → Bool) :
    ((czSign e x : ℝ) : ℂ) =
      ∏ p : GapPair n, iPow (edgeSlotWeight e p * bitZ4 (intervalParity x p)) := by
  rw [← iPow_sum]
  simp only [edgeSlotWeight, add_mul, Finset.sum_add_distrib, slotDelta_sum, one_mul]
  rw [← cz_prefix_expansion, ← bit_from_prefixParity x e.val.1, ← bit_from_prefixParity x e.val.2]
  simp only [czSign]
  split_ifs <;> simp

/-- Each compiled `CZ` edge touches at most 6 interval-parity slots (constant work per edge). -/
theorem edgeSlotWeight_support_le_six {n : ℕ} (e : Edge n) :
    (Finset.univ.filter fun p : GapPair n => edgeSlotWeight e p ≠ 0).card ≤ 6 := by
  let a := e.val.1.castSucc
  let b := e.val.1.succ
  let c := e.val.2.castSucc
  let d := e.val.2.succ
  have hsub : (Finset.univ.filter fun p : GapPair n => edgeSlotWeight e p ≠ 0) ⊆
      (Finset.univ.filter fun p : GapPair n => slotDelta a b 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta c d 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta a c 1 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta a d 1 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta b c 1 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta b d 1 p ≠ 0) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
    by_contra h
    push Not at h
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact hp (by simp [edgeSlotWeight, a, b, c, d, h1, h2, h3, h4, h5, h6])
  have hdelta (u v : Fin (n + 1)) (w : ZMod 4) :
      (Finset.univ.filter fun p : GapPair n => slotDelta u v w p ≠ 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotDelta, ne_eq,
      ite_eq_right_iff, not_forall] at hp hq
    rcases hp.1 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rcases hq.1 with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · exact Subtype.ext (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
      · exact False.elim (not_lt_of_gt (hp1 ▸ hp2 ▸ p.property) (hq1 ▸ hq2 ▸ q.property))
    · rcases hq.1 with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · exact False.elim (not_lt_of_gt (hq1 ▸ hq2 ▸ q.property) (hp1 ▸ hp2 ▸ p.property))
      · exact Subtype.ext (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  have hle := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le
    ((Finset.univ.filter fun p : GapPair n => slotDelta a b 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta c d 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta a c 1 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta a d 1 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta b c 1 p ≠ 0))
    (Finset.univ.filter fun p : GapPair n => slotDelta b d 1 p ≠ 0)
  have hu2 := Finset.card_union_le
    ((Finset.univ.filter fun p : GapPair n => slotDelta a b 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta c d 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta a c 1 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta a d 1 p ≠ 0))
    (Finset.univ.filter fun p : GapPair n => slotDelta b c 1 p ≠ 0)
  have hu3 := Finset.card_union_le
    ((Finset.univ.filter fun p : GapPair n => slotDelta a b 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta c d 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta a c 1 p ≠ 0))
    (Finset.univ.filter fun p : GapPair n => slotDelta a d 1 p ≠ 0)
  have hu4 := Finset.card_union_le
    ((Finset.univ.filter fun p : GapPair n => slotDelta a b 2 p ≠ 0) ∪
      (Finset.univ.filter fun p : GapPair n => slotDelta c d 2 p ≠ 0))
    (Finset.univ.filter fun p : GapPair n => slotDelta a c 1 p ≠ 0)
  have hu5 := Finset.card_union_le
    (Finset.univ.filter fun p : GapPair n => slotDelta a b 2 p ≠ 0)
    (Finset.univ.filter fun p : GapPair n => slotDelta c d 2 p ≠ 0)
  have h1 := hdelta a b 2
  have h2 := hdelta c d 2
  have h3 := hdelta a c 1
  have h4 := hdelta a d 1
  have h5 := hdelta b c 1
  have h6 := hdelta b d 1
  omega

/-- Single-qubit conjugate local phase exponent in `ZMod 4` matching `localPhase`. -/
def localPhaseExp (zeroHigh low : Bool) : ZMod 4 :=
  if zeroHigh then (if low then 3 else 0) else (if low then 1 else 2)

theorem localPhase_eq_iPow (h l z : Bool) :
    localPhase h l z = iPow (localPhaseExp h l * bitZ4 z) := by
  cases h <;> cases l <;> cases z <;>
    simp [localPhase, localPhaseExp, bitZ4, iPow_zero, iPow_one, iPow_two, iPow_three]

/-- Full Appendix C compiler: maps any complex equatorial seed `s` to `ZMod 4` phase
weights on the `n (n + 1) / 2` contiguous interval-parity slots. -/
def compileComplexSeed {n : ℕ} (s : ComplexSeed (Fin n)) (p : GapPair n) : ZMod 4 :=
  (∑ i : Fin n, slotDelta i.castSucc i.succ (localPhaseExp (s.1 (.inl i)) (s.2 i)) p) +
    ∑ e : Edge n, if s.1 (.inr e) = false then edgeSlotWeight e p else 0

/-- Appendix C Eq. (C1) for the full complex equatorial conjugate phase layer:
the compiled interval-parity phase product equals `(complexPhase s x)*` for all `x`. -/
theorem compileComplexSeed_phase {n : ℕ} (s : ComplexSeed (Fin n)) (x : Fin n → Bool) :
    (starRingEnd ℂ) (complexPhase s x) =
      ∏ p : GapPair n, iPow (compileComplexSeed s p * bitZ4 (intervalParity x p)) := by
  rw [complex_schedule_phase, cz_schedule_product]
  have hdiag : (∏ i : Fin n, localPhase (s.1 (.inl i)) (s.2 i) (x i)) =
      iPow (∑ p : GapPair n,
        (∑ i : Fin n, slotDelta i.castSucc i.succ (localPhaseExp (s.1 (.inl i)) (s.2 i)) p) *
          bitZ4 (intervalParity x p)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, iPow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [slotDelta_sum, ← bit_from_prefixParity x i, localPhase_eq_iPow]
  have hedge : ((∏ e : Edge n, if s.1 (.inr e) = false then czSign e x else 1 : ℝ) : ℂ) =
      iPow (∑ p : GapPair n,
        (∑ e : Edge n, if s.1 (.inr e) = false then edgeSlotWeight e p else 0) *
          bitZ4 (intervalParity x p)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, iPow_sum, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases hs : s.1 (.inr e) = false
    · simp only [hs, ↓reduceIte]
      rw [edgeSlotWeight_phase, ← iPow_sum]
    · simp [hs, iPow_zero]
  rw [hdiag, hedge, ← iPow_add, ← Finset.sum_add_distrib, iPow_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [compileComplexSeed, add_mul]

/-- Appendix C Eq. (C1) specialized to the real equatorial phase layer (`RESPOVM`). -/
theorem compileRealSeed_phase {n : ℕ} (s : PhaseCoefficients (Fin n) → Bool) (x : Fin n → Bool) :
    (phaseSign (liftPhase s true) x : ℂ) =
      ∏ p : GapPair n, iPow (compileComplexSeed (realSetting s) p * bitZ4 (intervalParity x p)) := by
  have hreal : (starRingEnd ℂ) (complexPhase (realSetting s) x) =
      (phaseSign (liftPhase s true) x : ℂ) := by
    have hvec := real_setting_vector s x
    have hpos : (0 : ℝ) < Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hne : ((Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [complexPhaseVector, realPhaseVector, Pi.smul_apply, smul_eq_mul, sign_bits,
      Complex.ofReal_mul, Complex.ofReal_inv] at hvec
    have hvec' : complexPhase (realSetting s) x / (Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℂ) =
        (phaseSign (liftPhase s true) x : ℂ) / (Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℂ) := by
      rw [hvec, div_eq_inv_mul]
    have hph : complexPhase (realSetting s) x = (phaseSign (liftPhase s true) x : ℂ) :=
      (div_left_inj' hne).mp hvec'
    rw [hph, Complex.conj_ofReal]
  rw [← hreal]
  exact compileComplexSeed_phase (realSetting s) x

/-- Number of elementary `ZMod 4` slot-addition operations performed by the Appendix C
compiler: one per qubit diagonal plus at most 6 per selected `CZ` edge. -/
def compileSlotUpdates {n : ℕ} (s : ComplexSeed (Fin n)) : ℕ :=
  n + ∑ e : Edge n,
    if s.1 (.inr e) = false then
      (Finset.univ.filter fun p : GapPair n => edgeSlotWeight e p ≠ 0).card
    else 0

/-- Appendix C classical compilation bound: at most `n + 6 * n.choose 2` slot updates
(`≤ 3 n²`), proving `O(n²)` classical compilation time per sample. -/
theorem compile_updates_le {n : ℕ} (s : ComplexSeed (Fin n)) :
    compileSlotUpdates s ≤ n + 6 * n.choose 2 := by
  have hsum : (∑ e : Edge n,
      if s.1 (.inr e) = false then
        (Finset.univ.filter fun p : GapPair n => edgeSlotWeight e p ≠ 0).card
      else 0) ≤ ∑ _e : Edge n, 6 := by
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs
    · exact edgeSlotWeight_support_le_six e
    · exact Nat.zero_le 6
  have hcard : (∑ _e : Edge n, 6) = 6 * n.choose 2 := by
    rw [Finset.sum_const, Finset.card_univ, edge_card, smul_eq_mul, mul_comm]
  unfold compileSlotUpdates
  omega

/-- Coarse quadratic bound `compileSlotUpdates s ≤ 3 * n ^ 2` for every `n`. -/
theorem compile_updates_quadratic {n : ℕ} (s : ComplexSeed (Fin n)) :
    compileSlotUpdates s ≤ 3 * n ^ 2 := by
  have h1 := compile_updates_le s
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have h3 : n + 6 * n.choose 2 ≤ 3 * n ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
        have h2' : 2 * (m + 1).choose 2 = (m + 1) * m := by
          simpa using h2
        have hm : 6 * (m + 1).choose 2 = 3 * ((m + 1) * m) := by linarith
        rw [hm]
        nlinarith
  exact le_trans h1 h3

end QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParityCompile
