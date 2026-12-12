/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Open-boundary exponential bounds and brickwork vs. local-Clifford comparison thresholds

Formalizes [BrickShad23], §4 and Appendix D (Eqs. (40), (76)–(82), and Fig. 6):
1. Two-sided exponential bounds for the inverse open-boundary frame factor
   `0.3 · 2^m < Σ_ob(m)⁻¹ < 0.6 · 2.1^m` for all even `m = 2(k + 2) ≥ 4` (Eq. (77)),
   together with the single-block and general-partition upper bounds
   `Σ_ob(2l + 2)⁻¹ ≤ 2.2 · 4.4^l` and `∏_{l ∈ part_BW} Σ_ob(2l + 2)⁻¹ ≤ 2.2^{|part_BW|} · 4.4^{|ṽ|}`
   (Eqs. (78)–(79)), extended uniformly to both full-support and non-full-support periodic words.
2. §4 full-support vs. local-Clifford comparison (`Σ_pb(n)⁻¹ < 2.1^{n+1} < 3^n` for all even `n ≥ 2`,
   exceeding one order of magnitude for all even `n ≥ 8`, and exact ratio check at `n = 20`),
   and half-support comparison (`3^{n/2} < (7/4)^n < 0.8 · 2^n ≤ Σ_pb(n)⁻¹` and
   `3^{m/2} < Σ_ob(m)⁻¹`).
3. Single-block advantage thresholds Eq. (81) (`|supp_LC| > 0.68 n + 0.12` for periodic,
   `|supp_LC| ≥ 0.68 m` for open, and `|supp_LC| ≥ 0.68(n + 1)` from §4).
4. General multi-block threshold Eq. (40) / Eq. (82):
   `|supp_LC(v)| ≥ 0.8 |part_BW(v)| + 1.4 |ṽ|` implies brickwork inverse frame bound
   `≤ 3^{|supp_LC(v)|}`, plus concrete verification of the 18-qubit Fig. 6 observables.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Papers.BrickShad23.TraceRecurrence
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame

namespace QatlibClassicalShadows.Papers.BrickShad23.ComparisonThresholds

/-! ### Run-length sum and cyclic brickwork partition -/

private theorem oneRunsAux_sum (acc : ℕ) (bs : List Bool) :
    (oneRunsAux acc bs).sum = acc + bs.count true := by
  induction bs generalizing acc with
  | nil =>
    unfold oneRunsAux
    split_ifs with h0
    · simp [h0]
    · simp
  | cons b bs ih =>
    cases b
    · unfold oneRunsAux
      split_ifs with h0
      · simp [h0, ih 0]
      · simp [ih 0]
    · unfold oneRunsAux
      rw [ih (acc + 1), List.count_cons_self]
      omega

/-- The sum of run lengths `∑_{l ∈ part_BW} l` equals the brick-support Hamming weight `|ṽ|`. -/
theorem oneRuns_sum_eq_count (bits : List Bool) :
    (oneRuns bits).sum = bits.count true := by
  simpa [oneRuns] using oneRunsAux_sum 0 bits

/-- Rotate a cyclic brick-support list so that its first `false` entry is cut at the seam,
exposing the open list of contiguous active runs. -/
def rotateAtFalse (bits : List Bool) : List Bool :=
  let idx := bits.idxOf false
  bits.drop (idx + 1) ++ bits.take idx

/-- Cyclic partition `part_BW` of a periodic brick-support bitstring: `[bits.length]` if all
bricks are active, `[]` if `bits` is empty, and `oneRuns (rotateAtFalse bits)` otherwise. -/
def periodicPart (bits : List Bool) : List ℕ :=
  if false ∈ bits then oneRuns (rotateAtFalse bits)
  else if bits.isEmpty then [] else [bits.length]

private theorem list_split_idxOf_false {bits : List Bool} (hf : false ∈ bits) :
    bits = bits.take (bits.idxOf false) ++ false :: bits.drop (bits.idxOf false + 1) := by
  set idx := bits.idxOf false
  have hlt : idx < bits.length := List.idxOf_lt_length_iff.mpr hf
  have hget : bits[idx]'hlt = false := List.getElem_idxOf hlt
  have hdrop : bits.drop idx = bits[idx]'hlt :: bits.drop (idx + 1) :=
    List.drop_eq_getElem_cons hlt
  calc
    bits = bits.take idx ++ bits.drop idx := (List.take_append_drop idx bits).symm
    _ = bits.take idx ++ false :: bits.drop (idx + 1) := by rw [hdrop, hget]

/-- Rotating at a `false` brick preserves the number of active bricks `|ṽ|`. -/
theorem rotateAtFalse_count_true {bits : List Bool} (hf : false ∈ bits) :
    (rotateAtFalse bits).count true = bits.count true := by
  have hsplit := list_split_idxOf_false hf
  conv_rhs => rw [hsplit]
  simp only [rotateAtFalse, List.count_append, List.count_cons_of_ne (by decide : false ≠ true)]
  omega

/-- The sum of entries in `periodicPart bits` equals the active-brick Hamming weight `|ṽ|`. -/
theorem periodicPart_sum_eq_count (bits : List Bool) :
    (periodicPart bits).sum = bits.count true := by
  unfold periodicPart
  split_ifs with hf hemp
  · rw [oneRuns_sum_eq_count, rotateAtFalse_count_true hf]
  · simp [List.isEmpty_iff.mp hemp]
  · have hall : ∀ b ∈ bits, b = true := by
      intro b hb
      cases b
      · exact absurd hb hf
      · rfl
    have hrep : bits = List.replicate bits.length true :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    conv_rhs => rw [hrep]
    simp

/-- For any periodic bitstring containing at least one inactive brick, the periodic chain trace
equals `openRunProduct (rotateAtFalse bits)`. -/
theorem chainMatrix_trace_eq_openRunProduct_rotate {bits : List Bool} (hf : false ∈ bits) :
    (chainMatrix bits).trace = openRunProduct (rotateAtFalse bits) := by
  have hne : bits ≠ [] := by
    intro h
    simp [h] at hf
  have hsplit := list_split_idxOf_false hf
  exact (periodic_chain_dichotomy bits hne).2.2 _ _ hsplit

/-! ### Appendix D Eqs. (76)–(79): open-boundary and multi-block inverse bounds -/

private theorem sqrt41_bounds :
    (32 / 5 : ℝ) < Real.sqrt 41 ∧ Real.sqrt 41 < (13 / 2 : ℝ) := by
  have hsq : (Real.sqrt 41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 41 := Real.sqrt_nonneg _
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 41 + 32 / 5 by positivity)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 41 + 13 / 2 by positivity)]

private theorem root_a_gt_5_22 : (5 / 22 : ℝ) < (5 + Real.sqrt 41) / 50 := by
  have hsq : (Real.sqrt 41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 41 := Real.sqrt_nonneg _
  have h11 : (70 : ℝ) < 11 * Real.sqrt 41 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 11 * Real.sqrt 41 + 70 by positivity)]
  linarith

/-- Appendix D Eqs. (76)–(77) and single-block Eq. (79) for every open-boundary block length
`m = 2 * (k + 2) ≥ 4`:
1. `0.3 · 2^m < Σ_ob(m)⁻¹`
2. `Σ_ob(m)⁻¹ < 0.6 · 2.1^m`
3. `Σ_ob(m)⁻¹ ≤ 2.2 · 4.4^{k + 1}` -/
theorem open_inverse_bounds (k : ℕ) :
    (3 / 10 : ℝ) * 2 ^ (2 * (k + 2)) < (openFactor k)⁻¹ ∧
      (openFactor k)⁻¹ < (3 / 5 : ℝ) * (21 / 10 : ℝ) ^ (2 * (k + 2)) ∧
      (openFactor k)⁻¹ ≤ (11 / 5 : ℝ) * (22 / 5 : ℝ) ^ (k + 1) := by
  set a : ℝ := (5 + Real.sqrt 41) / 50
  set b : ℝ := (5 - Real.sqrt 41) / 50
  set c : ℝ := 5 * (25 - 3 * Real.sqrt 41) / (2 * Real.sqrt 41)
  set d : ℝ := 5 * (25 + 3 * Real.sqrt 41) / (2 * Real.sqrt 41)
  have ⟨hslo, hshi⟩ := sqrt41_bounds
  have hspos : 0 < Real.sqrt 41 := by linarith
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_nonpos : b ≤ 0 := by dsimp [b]; linarith
  have habs_b : |b| = (Real.sqrt 41 - 5) / 50 := by
    rw [abs_of_nonpos hb_nonpos]; dsimp [b]; ring
  have hba : |b| ≤ a := by rw [habs_b]; dsimp [a]; linarith
  have hc_pos : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hd_pos : 0 < d := by
    dsimp [d]
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hof : ∀ j : ℕ, openFactor j = c * a ^ (j + 2) - d * b ^ (j + 2) := by
    intro j
    rw [openFactor_eq]
    dsimp [a, b, c, d]
    ring
  have h0_eq : c * a ^ 2 - d * b ^ 2 = 13 / 125 := by
    have h0 := hof 0
    rw [open_n4_concrete_values.2.2.1] at h0
    simpa using h0.symm
  have hpow_le : |b| ^ k ≤ a ^ k := pow_le_pow_left₀ (abs_nonneg b) hba k
  have hterm_le : b ^ (k + 2) ≤ |b| ^ 2 * a ^ k := by
    calc
      b ^ (k + 2) ≤ |b ^ (k + 2)| := le_abs_self _
      _ = |b| ^ (k + 2) := abs_pow b (k + 2)
      _ = |b| ^ 2 * |b| ^ k := by rw [pow_add, mul_comm]
      _ ≤ |b| ^ 2 * a ^ k := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
  have hterm_ge : -(|b| ^ 2 * a ^ k) ≤ b ^ (k + 2) := by
    calc
      -(|b| ^ 2 * a ^ k) ≤ -(|b| ^ 2 * |b| ^ k) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
      _ = -|b ^ (k + 2)| := by rw [abs_pow, pow_add, mul_comm]
      _ ≤ b ^ (k + 2) := neg_abs_le _
  have hb_sq : |b| ^ 2 = b ^ 2 := sq_abs b
  have hlower_of : (13 / 125 : ℝ) * a ^ k ≤ openFactor k := by
    rw [hof k]
    have hmul : d * b ^ (k + 2) ≤ d * (b ^ 2 * a ^ k) := by
      rw [← hb_sq]
      exact mul_le_mul_of_nonneg_left hterm_le hd_pos.le
    calc
      (13 / 125 : ℝ) * a ^ k = (c * a ^ 2 - d * b ^ 2) * a ^ k := by rw [h0_eq]
      _ = c * a ^ (k + 2) - d * (b ^ 2 * a ^ k) := by rw [pow_add]; ring
      _ ≤ c * a ^ (k + 2) - d * b ^ (k + 2) := by linarith
  have hupper_of : openFactor k ≤ (c * a ^ 2 + d * b ^ 2) * a ^ k := by
    rw [hof k]
    have hmul : -(d * (b ^ 2 * a ^ k)) ≤ d * b ^ (k + 2) := by
      rw [← hb_sq]
      have := mul_le_mul_of_nonneg_left hterm_ge hd_pos.le
      linarith
    calc
      c * a ^ (k + 2) - d * b ^ (k + 2)
          ≤ c * a ^ (k + 2) + d * (b ^ 2 * a ^ k) := by linarith
      _ = (c * a ^ 2 + d * b ^ 2) * a ^ k := by rw [pow_add]; ring
  have hc_lt : c < 5 / 2 := by
    dsimp [c]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hd_lt : d < 18 := by
    dsimp [d]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have ha_lt : a < 1 / 4 := by dsimp [a]; linarith
  have hb_abs_lt : |b| < 3 / 100 := by rw [habs_b]; linarith
  have hcoef_lt : c * a ^ 2 + d * b ^ 2 < 10 / 48 := by
    have hca : c * a ^ 2 < (5 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 := by
      have ha2 : a ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hdb : d * b ^ 2 < 18 * (3 / 100 : ℝ) ^ 2 := by
      have hb2 : b ^ 2 < (3 / 100 : ℝ) ^ 2 := by
        rw [← hb_sq]
        nlinarith [abs_nonneg b]
      nlinarith
    linarith
  have hpos := openFactor_pos k
  have ha_ge_22 : (5 / 22 : ℝ) ≤ a := root_a_gt_5_22.le
  have ha_ge_21 : (10 / 21 : ℝ) ^ 2 ≤ a := by dsimp [a]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hlt : openFactor k < (10 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) := by
      calc
        openFactor k ≤ (c * a ^ 2 + d * b ^ 2) * a ^ k := hupper_of
        _ < (10 / 48 : ℝ) * a ^ k := mul_lt_mul_of_pos_right hcoef_lt (pow_pos ha_pos k)
        _ ≤ (10 / 48 : ℝ) * (1 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le ha_lt.le k) (by norm_num)
        _ = (10 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) := by rw [pow_add]; norm_num; ring
    calc
      (3 / 10 : ℝ) * 2 ^ (2 * (k + 2))
          = ((10 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 2))⁻¹ := by
        rw [pow_mul, mul_inv, ← inv_pow]
        norm_num
      _ < (openFactor k)⁻¹ := inv_strictAnti₀ hpos hlt
  · have hge : (13 / 125 : ℝ) * ((10 / 21 : ℝ) ^ 2) ^ k ≤ openFactor k :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_ge_21 k)
        (by norm_num)).trans hlower_of
    have hinv_le : (openFactor k)⁻¹ ≤ ((13 / 125 : ℝ) * ((10 / 21 : ℝ) ^ 2) ^ k)⁻¹ :=
      inv_anti₀ (by positivity) hge
    calc
      (openFactor k)⁻¹ ≤ (125 / 13 : ℝ) * (441 / 100 : ℝ) ^ k := by
        refine hinv_le.trans_eq ?_
        rw [mul_inv, ← inv_pow]
        norm_num
      _ < (3 / 5 : ℝ) * (21 / 10 : ℝ) ^ (2 * (k + 2)) := by
        have hrw : (21 / 10 : ℝ) ^ (2 * (k + 2)) = (441 / 100 : ℝ) ^ 2 * (441 / 100 : ℝ) ^ k := by
          rw [pow_mul, pow_add]
          norm_num
          ring
        rw [hrw]
        have hpos_pow : (0 : ℝ) < (441 / 100 : ℝ) ^ k := by positivity
        nlinarith
  · have hge : (13 / 125 : ℝ) * (5 / 22 : ℝ) ^ k ≤ openFactor k :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_ge_22 k)
        (by norm_num)).trans hlower_of
    have hinv_le : (openFactor k)⁻¹ ≤ ((13 / 125 : ℝ) * (5 / 22 : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (by positivity) hge
    calc
      (openFactor k)⁻¹ ≤ (125 / 13 : ℝ) * (22 / 5 : ℝ) ^ k := by
        refine hinv_le.trans_eq ?_
        rw [mul_inv, ← inv_pow]
        norm_num
      _ ≤ (11 / 5 : ℝ) * (22 / 5 : ℝ) ^ (k + 1) := by
        rw [pow_succ']
        have hpos_pow : (0 : ℝ) < (22 / 5 : ℝ) ^ k := by positivity
        nlinarith

/-- Strict positivity of every open run product `∏_{l ∈ oneRuns bits} Σ_ob(2l + 2)`. -/
theorem openRunProduct_pos (bits : List Bool) : 0 < openRunProduct bits := by
  rw [← openChainVal_idle_eq_runProduct]
  exact openChainVal_pos false false bits

/-- Appendix D Eqs. (78)–(79): for any open brick-support bitstring `bits`,
`(openRunProduct bits)⁻¹ ≤ 2.2^{|part_BW|} · 4.4^{|ṽ|}`. -/
theorem openRunProduct_inv_le (bits : List Bool) :
    (openRunProduct bits)⁻¹ ≤
      (11 / 5 : ℝ) ^ (oneRuns bits).length * (22 / 5 : ℝ) ^ (bits.count true) := by
  rw [← oneRuns_sum_eq_count bits]
  have hpos := oneRuns_pos bits
  unfold openRunProduct
  generalize oneRuns bits = rs at hpos ⊢
  induction rs with
  | nil => simp
  | cons l ls ih =>
    have hl : 0 < l := hpos l (by simp)
    have hls : ∀ x ∈ ls, 0 < x := fun x hx => hpos x (by simp [hx])
    have hih := ih hls
    have hblk := (open_inverse_bounds (l - 1)).2.2
    have hl1 : l - 1 + 1 = l := by omega
    rw [hl1] at hblk
    simp only [List.map_cons, List.prod_cons, mul_inv, List.length_cons, List.sum_cons,
      pow_succ', pow_add]
    have hprod_pos : 0 ≤ ((ls.map fun x => openFactor (x - 1)).prod)⁻¹ := by
      have hp : 0 < (ls.map fun x => openFactor (x - 1)).prod := by
        apply List.prod_pos
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
        exact openFactor_pos (x - 1)
      exact (inv_pos.mpr hp).le
    calc
      (openFactor (l - 1))⁻¹ * ((ls.map fun x => openFactor (x - 1)).prod)⁻¹
          ≤ ((11 / 5 : ℝ) * (22 / 5 : ℝ) ^ l) *
            ((11 / 5 : ℝ) ^ ls.length * (22 / 5 : ℝ) ^ ls.sum) :=
        mul_le_mul hblk hih hprod_pos (by positivity)
      _ = (11 / 5 : ℝ) * (11 / 5 : ℝ) ^ ls.length *
            ((22 / 5 : ℝ) ^ l * (22 / 5 : ℝ) ^ ls.sum) := by ring

/-- The single-block `2.2 · 4.4^{k + 1}` upper bound also dominates the periodic full-support
inverse factor `Σ_pb(2(k + 1))⁻¹`. -/
theorem periodicFactor_inv_le_22_44 (k : ℕ) :
    (periodicFactor k)⁻¹ ≤ (11 / 5 : ℝ) * (22 / 5 : ℝ) ^ (k + 1) := by
  set a : ℝ := (5 + Real.sqrt 41) / 50
  set b : ℝ := (5 - Real.sqrt 41) / 50
  have ⟨hslo, hshi⟩ := sqrt41_bounds
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_nonpos : b ≤ 0 := by dsimp [b]; linarith
  have hr : |b| ≤ a / 6 := by rw [abs_of_nonpos hb_nonpos]; dsimp [a, b]; linarith
  have hp : |b ^ (k + 1)| ≤ a ^ (k + 1) / 6 := by
    rw [abs_pow]
    calc
      |b| ^ (k + 1) ≤ (a / 6) ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) hr _
      _ = (1 / 6 : ℝ) ^ (k + 1) * a ^ (k + 1) := by rw [show a / 6 = (1 / 6 : ℝ) * a by ring, mul_pow]
      _ ≤ (1 / 6 : ℝ) * a ^ (k + 1) := by
        rw [pow_succ]
        gcongr
        simpa using (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num) (n := k))
      _ = a ^ (k + 1) / 6 := by ring
  have hlo : (5 / 6 : ℝ) * a ^ (k + 1) ≤ periodicFactor k := by
    rw [periodic_factor_eq]
    change _ ≤ a ^ (k + 1) + b ^ (k + 1)
    linarith [neg_abs_le (b ^ (k + 1))]
  have ha_ge : (5 / 22 : ℝ) ≤ a := root_a_gt_5_22.le
  have hge : (5 / 6 : ℝ) * (5 / 22 : ℝ) ^ (k + 1) ≤ periodicFactor k :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_ge _) (by norm_num)).trans hlo
  calc
    (periodicFactor k)⁻¹ ≤ ((5 / 6 : ℝ) * (5 / 22 : ℝ) ^ (k + 1))⁻¹ :=
      inv_anti₀ (by positivity) hge
    _ = (6 / 5 : ℝ) * (22 / 5 : ℝ) ^ (k + 1) := by
      rw [mul_inv, ← inv_pow]
      norm_num
    _ ≤ (11 / 5 : ℝ) * (22 / 5 : ℝ) ^ (k + 1) := by
      have hpos : (0 : ℝ) < (22 / 5 : ℝ) ^ (k + 1) := by positivity
      nlinarith

/-- Unified Appendix D Eq. (79) upper bound for ANY nonempty periodic brick-support bitstring
(both full support and non-full support):
`((chainMatrix bits).trace)⁻¹ ≤ 2.2^{|part_BW|} · 4.4^{|ṽ|}`. -/
theorem periodic_chain_inv_le_eq79 (bits : List Bool) (hne : bits ≠ []) :
    ((chainMatrix bits).trace)⁻¹ ≤
      (11 / 5 : ℝ) ^ (periodicPart bits).length * (22 / 5 : ℝ) ^ (bits.count true) := by
  by_cases hf : false ∈ bits
  · rw [chainMatrix_trace_eq_openRunProduct_rotate hf]
    have hpart : periodicPart bits = oneRuns (rotateAtFalse bits) := by
      simp [periodicPart, hf]
    rw [hpart, ← rotateAtFalse_count_true hf]
    exact openRunProduct_inv_le (rotateAtFalse bits)
  · have hall : ∀ b ∈ bits, b = true := by
      intro b hb
      cases b
      · exact absurd hb hf
      · rfl
    have htr := (periodic_chain_dichotomy bits hne).2.1 hall
    have hlen_pos : 0 < bits.length := List.length_pos_iff.mpr hne
    have hrep : bits = List.replicate bits.length true := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hcnt : bits.count true = bits.length := by
      conv_lhs => rw [hrep]
      simp
    have hemp : bits.isEmpty = false := by
      cases bits with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    have hpart : periodicPart bits = [bits.length] := by
      simp [periodicPart, hf, hemp]
    rw [htr, hpart, hcnt]
    simp only [List.length_singleton, pow_one]
    have hk : bits.length - 1 + 1 = bits.length := by omega
    simpa [hk] using periodicFactor_inv_le_22_44 (bits.length - 1)

/-! ### §4 Full-support and half-support comparisons against Local Cliffords -/

/-- §4 (p. 11) full-support advantage: for every even qubit number `n = 2(k + 1) ≥ 2`,
`Σ_pb(n)⁻¹ ≤ (6/5) · 2.1^n < 3^n` (and `Σ_pb(n)⁻¹ < 2.1^{n+1} < 3^n` for all even `n ≥ 4`,
since `2.1^3 = 9.261 > 9 = 3^2` at `n = 2`). -/
theorem full_support_bw_lt_lc (k : ℕ) :
    (periodicFactor k)⁻¹ < (21 / 10 : ℝ) ^ (2 * (k + 1) + 1) ∧
      (periodicFactor k)⁻¹ < (3 : ℝ) ^ (2 * (k + 1)) := by
  have hup := (periodic_inverse_bounds k).2.2
  constructor
  · calc
      (periodicFactor k)⁻¹ ≤ (6 / 5 : ℝ) * (21 / 10 : ℝ) ^ (2 * (k + 1)) := hup
      _ < (21 / 10 : ℝ) * (21 / 10 : ℝ) ^ (2 * (k + 1)) := by
        have hpos : (0 : ℝ) < (21 / 10 : ℝ) ^ (2 * (k + 1)) := by positivity
        nlinarith
      _ = (21 / 10 : ℝ) ^ (2 * (k + 1) + 1) := by rw [pow_succ']
  · have h65 : ∀ j : ℕ, (6 / 5 : ℝ) * (21 / 10 : ℝ) ^ (2 * (j + 1)) < (3 : ℝ) ^ (2 * (j + 1)) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        have h1 : 2 * (j + 1 + 1) = 2 * (j + 1) + 2 := by omega
        rw [h1, pow_add, pow_add]
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * (j + 1)) := by positivity
        calc
          (6 / 5 : ℝ) * ((21 / 10 : ℝ) ^ (2 * (j + 1)) * (21 / 10 : ℝ) ^ 2)
              = ((6 / 5 : ℝ) * (21 / 10 : ℝ) ^ (2 * (j + 1))) * (21 / 10 : ℝ) ^ 2 := by ring
          _ < (3 : ℝ) ^ (2 * (j + 1)) * (21 / 10 : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right ih (by norm_num)
          _ < (3 : ℝ) ^ (2 * (j + 1)) * (3 : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_left (by norm_num) h3pos
    exact hup.trans_lt (h65 k)

/-- §4 (p. 11) intermediate bound `2.1^{n + 1} < 3^n` holds for all even `n = 2(k + 1) ≥ 4` (`k ≥ 1`). -/
theorem full_support_21_pow_lt_lc {k : ℕ} (hk : 1 ≤ k) :
    (21 / 10 : ℝ) ^ (2 * (k + 1) + 1) < (3 : ℝ) ^ (2 * (k + 1)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h1 : 2 * (k + 1 + 1) + 1 = (2 * (k + 1) + 1) + 2 := by omega
    have h2 : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
    rw [h1, h2, pow_add (21 / 10 : ℝ) (2 * (k + 1) + 1) 2, pow_add (3 : ℝ) (2 * (k + 1)) 2]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * (k + 1)) := by positivity
    calc
      (21 / 10 : ℝ) ^ (2 * (k + 1) + 1) * (21 / 10 : ℝ) ^ 2
          < (3 : ℝ) ^ (2 * (k + 1)) * (21 / 10 : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right ih (by norm_num)
      _ < (3 : ℝ) ^ (2 * (k + 1)) * (3 : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_left (by norm_num) h3pos

/-- §4 (p. 11): for every even `n = 2(k + 1) ≥ 8` (`k ≥ 3`), full-support brickwork reduces the
inverse-frame variance bound by more than one full order of magnitude relative to local Cliffords. -/
theorem full_support_order_of_magnitude_ge8 (k : ℕ) (hk : 3 ≤ k) :
    (periodicFactor k)⁻¹ * 10 < (3 : ℝ) ^ (2 * (k + 1)) := by
  have hup := (periodic_inverse_bounds k).2.2
  have hstep : ∀ j : ℕ, 3 ≤ j →
      (12 : ℝ) * (441 / 100 : ℝ) ^ (j + 1) < (9 : ℝ) ^ (j + 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j _ ih =>
      rw [pow_succ, pow_succ]
      have hpos : (0 : ℝ) < (9 : ℝ) ^ (j + 1) := by positivity
      calc
        (12 : ℝ) * ((441 / 100 : ℝ) ^ (j + 1) * (441 / 100 : ℝ))
            = ((12 : ℝ) * (441 / 100 : ℝ) ^ (j + 1)) * (441 / 100 : ℝ) := by ring
        _ < (9 : ℝ) ^ (j + 1) * (441 / 100 : ℝ) := by
          exact mul_lt_mul_of_pos_right ih (by norm_num)
        _ < (9 : ℝ) ^ (j + 1) * 9 := by
          exact mul_lt_mul_of_pos_left (by norm_num) hpos
  have hbase : (12 : ℝ) * (441 / 100 : ℝ) ^ (k + 1) < (9 : ℝ) ^ (k + 1) := hstep k hk
  calc
    (periodicFactor k)⁻¹ * 10
        ≤ (6 / 5 : ℝ) * (21 / 10 : ℝ) ^ (2 * (k + 1)) * 10 := by linarith
    _ = (12 : ℝ) * (441 / 100 : ℝ) ^ (k + 1) := by
      rw [pow_mul]
      norm_num
      ring
    _ < (9 : ℝ) ^ (k + 1) := hbase
    _ = (3 : ℝ) ^ (2 * (k + 1)) := by rw [pow_mul]; norm_num

/-- Exact quantitative ratio check at `n = 20` (`k = 9`): `Σ_pb(20)⁻¹ / 3^20 ∈ (7 × 10⁻⁴, 8 × 10⁻⁴)`
(specifically `≈ 7.534 × 10⁻⁴`, clarifying the narrative order-of-magnitude remark in §4 p. 11). -/
theorem full_support_n20_ratio :
    (7 / 10000 : ℝ) < (periodicFactor 9)⁻¹ / (3 : ℝ) ^ 20 ∧
      (periodicFactor 9)⁻¹ / (3 : ℝ) ^ 20 < (8 / 10000 : ℝ) := by
  have hval : periodicFactor 9 = (2247765826445770752 : ℝ) / (300 : ℝ) ^ 10 := by
    unfold periodicFactor
    have htr : periodicTrace 9 = 2247765826445770752 := by
      norm_num [periodicTrace, periodicAux]
    rw [htr]
  rw [hval]
  constructor <;> norm_num

/-- §4 (p. 11) half-support comparison for periodic brickwork: for every even `n = 2(k + 1) ≥ 2`,
`3^{n/2} < (7/4)^n < 0.8 · 2^n ≤ Σ_pb(n)⁻¹`. -/
theorem half_support_lc_lt_bw (k : ℕ) :
    (3 : ℝ) ^ (k + 1) < (7 / 4 : ℝ) ^ (2 * (k + 1)) ∧
      (7 / 4 : ℝ) ^ (2 * (k + 1)) < (4 / 5 : ℝ) * 2 ^ (2 * (k + 1)) ∧
      (4 / 5 : ℝ) * 2 ^ (2 * (k + 1)) ≤ (periodicFactor k)⁻¹ := by
  refine ⟨?_, ?_, (periodic_inverse_bounds k).2.1⟩
  · rw [pow_mul]
    exact pow_lt_pow_left₀ (by norm_num : (3 : ℝ) < (7 / 4 : ℝ) ^ 2) (by positivity) (Nat.succ_ne_zero k)
  · induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      rw [h1, pow_add, pow_add]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (k + 1)) := by positivity
      calc
        (7 / 4 : ℝ) ^ (2 * (k + 1)) * (7 / 4 : ℝ) ^ 2
            < ((4 / 5 : ℝ) * 2 ^ (2 * (k + 1))) * (7 / 4 : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right ih (by norm_num)
        _ < ((4 / 5 : ℝ) * 2 ^ (2 * (k + 1))) * 2 ^ 2 := by nlinarith
        _ = (4 / 5 : ℝ) * (2 ^ (2 * (k + 1)) * 2 ^ 2) := by ring

/-- §4 (p. 11) half-support comparison for open-boundary brickwork: for every even `m = 2(k + 2) ≥ 4`,
`3^{m/2} < Σ_ob(m)⁻¹`. -/
theorem half_support_lc_lt_open (k : ℕ) :
    (3 : ℝ) ^ (k + 2) < (openFactor k)⁻¹ := by
  match k with
  | 0 =>
    rw [open_n4_concrete_values.2.2.1]
    norm_num
  | 1 =>
    have h1 : openFactor 1 = 17 / 625 := by
      norm_num [openFactor, openTrace, openAux]
    rw [h1]
    norm_num
  | 2 =>
    have h2 : openFactor 2 = 477 / 78125 := by
      norm_num [openFactor, openTrace, openAux]
    rw [h2]
    norm_num
  | k + 3 =>
    have hlo := (open_inverse_bounds (k + 3)).1
    have hcmp : ∀ j : ℕ, (3 : ℝ) ^ (j + 5) < (3 / 10 : ℝ) * 2 ^ (2 * (j + 5)) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        have h1 : 2 * (j + 1 + 5) = 2 * (j + 5) + 2 := by omega
        have h2 : j + 1 + 5 = (j + 5) + 1 := by omega
        rw [h2, pow_succ (3 : ℝ) (j + 5), h1, pow_add (2 : ℝ) (2 * (j + 5)) 2]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (j + 5)) := by positivity
        calc
          (3 : ℝ) ^ (j + 5) * 3 < ((3 / 10 : ℝ) * 2 ^ (2 * (j + 5))) * 3 := by linarith
          _ < (3 / 10 : ℝ) * (2 ^ (2 * (j + 5)) * 2 ^ 2) := by nlinarith
    exact (hcmp k).trans hlo

/-! ### Appendix D Eqs. (80)–(82) & §4 Eq. (40): advantage thresholds over Local Cliffords -/

private theorem periodic_tighter_inv_ge1 {k : ℕ} (hk : 1 ≤ k) :
    (periodicFactor k)⁻¹ ≤ (36 / 35 : ℝ) * (441 / 100 : ℝ) ^ (k + 1) := by
  set a : ℝ := (5 + Real.sqrt 41) / 50
  set b : ℝ := (5 - Real.sqrt 41) / 50
  have ⟨hslo, hshi⟩ := sqrt41_bounds
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_nonpos : b ≤ 0 := by dsimp [b]; linarith
  have hr : |b| ≤ a / 6 := by rw [abs_of_nonpos hb_nonpos]; dsimp [a, b]; linarith
  have hp : |b ^ (k + 1)| ≤ a ^ (k + 1) / 36 := by
    rw [abs_pow]
    have hsub : (1 / 6 : ℝ) ^ (k + 1) ≤ 1 / 36 := by
      have hk2 : 2 ≤ k + 1 := by omega
      calc
        (1 / 6 : ℝ) ^ (k + 1) ≤ (1 / 6 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
        _ = 1 / 36 := by norm_num
    calc
      |b| ^ (k + 1) ≤ (a / 6) ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) hr _
      _ = (1 / 6 : ℝ) ^ (k + 1) * a ^ (k + 1) := by rw [show a / 6 = (1 / 6 : ℝ) * a by ring, mul_pow]
      _ ≤ (1 / 36 : ℝ) * a ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hsub (pow_nonneg ha_pos.le _)
      _ = a ^ (k + 1) / 36 := by ring
  have hlo : (35 / 36 : ℝ) * a ^ (k + 1) ≤ periodicFactor k := by
    rw [periodic_factor_eq]
    change _ ≤ a ^ (k + 1) + b ^ (k + 1)
    linarith [neg_abs_le (b ^ (k + 1))]
  have ha_ge : (100 / 441 : ℝ) ≤ a := by dsimp [a]; linarith
  have hge : (35 / 36 : ℝ) * (100 / 441 : ℝ) ^ (k + 1) ≤ periodicFactor k :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_ge _) (by norm_num)).trans hlo
  calc
    (periodicFactor k)⁻¹ ≤ ((35 / 36 : ℝ) * (100 / 441 : ℝ) ^ (k + 1))⁻¹ :=
      inv_anti₀ (by positivity) hge
    _ = (36 / 35 : ℝ) * (441 / 100 : ℝ) ^ (k + 1) := by
      rw [mul_inv, ← inv_pow]
      norm_num

/-- Appendix D Eq. (81) for periodic brickwork (`n = 2(k + 1)`):
if `|supp_LC| > 0.68 n + 0.12`, then `Σ_pb(n)⁻¹ < 3^{|supp_LC|}`. -/
theorem single_block_threshold_periodic_eq81 (k w : ℕ)
    (hw : (68 / 100 : ℝ) * (2 * (k + 1)) + 12 / 100 < (w : ℝ)) :
    (periodicFactor k)⁻¹ < (3 : ℝ) ^ w := by
  cases k with
  | zero =>
    have hw2 : 2 ≤ w := by
      have : (1 : ℝ) < (w : ℝ) := by linarith
      exact_mod_cast (show 1 < w by exact_mod_cast this)
    have hpf0 : periodicFactor 0 = 1 / 5 := by
      norm_num [periodicFactor, periodicTrace, periodicAux]
    rw [hpf0]
    have hpow : (3 : ℝ) ^ 2 ≤ (3 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw2
    linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
  | succ k' =>
    have hinv := periodic_tighter_inv_ge1 (k := k' + 1) (by omega)
    have hnat : 34 * (k' + 2) + 3 ≤ 25 * w := by
      have hreal : (34 * (k' + 2) + 3 : ℝ) < (25 * w : ℝ) := by
        push_cast at hw ⊢
        linarith
      have hnat_lt : 34 * (k' + 2) + 3 < 25 * w := by exact_mod_cast hreal
      omega
    have h25 : ((periodicFactor (k' + 1))⁻¹) ^ 25 < ((3 : ℝ) ^ w) ^ 25 := by
      have hpos : 0 ≤ (periodicFactor (k' + 1))⁻¹ :=
        (inv_pos.mpr (periodic_inverse_bounds (k' + 1)).1).le
      have hcoef : (36 / 35 : ℝ) ^ 25 < (3 : ℝ) ^ 3 := by norm_num
      have hrate : (441 / 100 : ℝ) ^ 25 < (3 : ℝ) ^ 34 := by norm_num
      calc
        ((periodicFactor (k' + 1))⁻¹) ^ 25
            ≤ ((36 / 35 : ℝ) * (441 / 100 : ℝ) ^ (k' + 2)) ^ 25 :=
          pow_le_pow_left₀ hpos hinv 25
        _ = (36 / 35 : ℝ) ^ 25 * ((441 / 100 : ℝ) ^ 25) ^ (k' + 2) := by
          rw [mul_pow, ← pow_mul, mul_comm (k' + 2) 25, pow_mul]
        _ < (3 : ℝ) ^ 3 * ((3 : ℝ) ^ 34) ^ (k' + 2) := by
          have hpow_le : ((441 / 100 : ℝ) ^ 25) ^ (k' + 2) ≤ ((3 : ℝ) ^ 34) ^ (k' + 2) :=
            pow_le_pow_left₀ (by positivity) hrate.le _
          exact (mul_lt_mul_of_pos_right hcoef (by positivity)).trans_le
            (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        _ = (3 : ℝ) ^ (34 * (k' + 2) + 3) := by rw [← pow_mul, ← pow_add, add_comm]
        _ ≤ (3 : ℝ) ^ (25 * w) := pow_le_pow_right₀ (by norm_num) hnat
        _ = ((3 : ℝ) ^ w) ^ 25 := by rw [mul_comm, pow_mul]
    exact lt_of_pow_lt_pow_left₀ 25 (by positivity) h25

/-- §4 (p. 11) threshold for periodic brickwork: `|supp_LC| ≥ 0.68(n + 1)` guarantees
`Σ_pb(n)⁻¹ < 3^{|supp_LC|}`. -/
theorem single_block_threshold_periodic (k w : ℕ)
    (hw : (68 / 100 : ℝ) * (2 * (k + 1) + 1) ≤ (w : ℝ)) :
    (periodicFactor k)⁻¹ < (3 : ℝ) ^ w :=
  single_block_threshold_periodic_eq81 k w (by linarith)

/-- Appendix D Eq. (81) open-boundary threshold (matching the remark that the constant term is
negative for open boundaries): `|supp_LC| ≥ 0.68 m` guarantees `Σ_ob(m)⁻¹ < 3^{|supp_LC|}` for
every `m = 2(k + 2) ≥ 4`. -/
theorem single_block_threshold_open (k w : ℕ)
    (hw : (68 / 100 : ℝ) * (2 * (k + 2)) ≤ (w : ℝ)) :
    (openFactor k)⁻¹ < (3 : ℝ) ^ w := by
  have hup := (open_inverse_bounds k).2.1
  have hnat : 34 * (k + 2) ≤ 25 * w := by
    have hreal : (34 * (k + 2) : ℝ) ≤ (25 * w : ℝ) := by linarith
    exact_mod_cast hreal
  have h25 : ((openFactor k)⁻¹) ^ 25 < ((3 : ℝ) ^ w) ^ 25 := by
    have hpos : 0 ≤ (openFactor k)⁻¹ := (inv_pos.mpr (openFactor_pos k)).le
    have hrate : (441 / 100 : ℝ) ^ 25 < (3 : ℝ) ^ 34 := by norm_num
    have hlt1 : (openFactor k)⁻¹ < (441 / 100 : ℝ) ^ (k + 2) := by
      calc
        (openFactor k)⁻¹ < (3 / 5 : ℝ) * (21 / 10 : ℝ) ^ (2 * (k + 2)) := hup
        _ = (3 / 5 : ℝ) * (441 / 100 : ℝ) ^ (k + 2) := by rw [pow_mul]; norm_num
        _ < (441 / 100 : ℝ) ^ (k + 2) := by
          have hp : (0 : ℝ) < (441 / 100 : ℝ) ^ (k + 2) := by positivity
          nlinarith
    calc
      ((openFactor k)⁻¹) ^ 25
          < ((441 / 100 : ℝ) ^ (k + 2)) ^ 25 :=
        pow_lt_pow_left₀ hlt1 hpos (by norm_num)
      _ = ((441 / 100 : ℝ) ^ 25) ^ (k + 2) := by rw [← pow_mul, mul_comm, pow_mul]
      _ < ((3 : ℝ) ^ 34) ^ (k + 2) :=
        pow_lt_pow_left₀ hrate (by positivity) (Nat.succ_ne_zero _)
      _ = (3 : ℝ) ^ (34 * (k + 2)) := by rw [← pow_mul]
      _ ≤ (3 : ℝ) ^ (25 * w) := pow_le_pow_right₀ (by norm_num) hnat
      _ = ((3 : ℝ) ^ w) ^ 25 := by rw [mul_comm, pow_mul]
  exact lt_of_pow_lt_pow_left₀ 25 (by positivity) h25

private theorem pow5_threshold {p s w : ℕ}
    (hw : (4 / 5 : ℝ) * (p : ℝ) + (7 / 5 : ℝ) * (s : ℝ) ≤ (w : ℝ)) :
    (11 / 5 : ℝ) ^ p * (22 / 5 : ℝ) ^ s ≤ (3 : ℝ) ^ w := by
  have hnat : 4 * p + 7 * s ≤ 5 * w := by
    have hreal : (4 * p + 7 * s : ℝ) ≤ (5 * w : ℝ) := by linarith
    exact_mod_cast hreal
  have h5 : ((11 / 5 : ℝ) ^ p * (22 / 5 : ℝ) ^ s) ^ 5 ≤ ((3 : ℝ) ^ w) ^ 5 := by
    calc
      ((11 / 5 : ℝ) ^ p * (22 / 5 : ℝ) ^ s) ^ 5
          = ((11 / 5 : ℝ) ^ 5) ^ p * ((22 / 5 : ℝ) ^ 5) ^ s := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p 5, mul_comm s 5, pow_mul, pow_mul]
      _ ≤ ((3 : ℝ) ^ 4) ^ p * ((3 : ℝ) ^ 7) ^ s := by
        exact mul_le_mul
          (pow_le_pow_left₀ (by positivity) (by norm_num : (11 / 5 : ℝ) ^ 5 ≤ (3 : ℝ) ^ 4) p)
          (pow_le_pow_left₀ (by positivity) (by norm_num : (22 / 5 : ℝ) ^ 5 ≤ (3 : ℝ) ^ 7) s)
          (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (4 * p + 7 * s) := by rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ (3 : ℝ) ^ (5 * w) := pow_le_pow_right₀ (by norm_num) hnat
      _ = ((3 : ℝ) ^ w) ^ 5 := by rw [mul_comm, pow_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h5

/-- §4 Eq. (40) & Appendix D Eq. (82) for any open brick-support bitstring `bits`:
`|supp_LC| ≥ 0.8 |part_BW| + 1.4 |ṽ|` implies `(openRunProduct bits)⁻¹ ≤ 3^{|supp_LC|}`. -/
theorem general_threshold_open_eq40 (bits : List Bool) (w : ℕ)
    (hw : (4 / 5 : ℝ) * ((oneRuns bits).length : ℝ) +
      (7 / 5 : ℝ) * ((bits.count true : ℕ) : ℝ) ≤ (w : ℝ)) :
    (openRunProduct bits)⁻¹ ≤ (3 : ℝ) ^ w :=
  (openRunProduct_inv_le bits).trans (pow5_threshold hw)

/-- §4 Eq. (40) & Appendix D Eq. (82) directly on an arbitrary `2(k + 1)`-qubit Pauli word `v`,
comparing the exact periodic brickwork inverse frame eigenvalue against the exact Local Clifford
inverse frame eigenvalue `3^{|supp_LC(v)|}` (Appendix A.1 Eq. (48)). -/
theorem general_threshold_periodic_eq40 {k : ℕ} (v : PauliWord (2 * (k + 1)))
    (hw : (4 / 5 : ℝ) * ((periodicPart (periodicSupportBits v)).length : ℝ) +
      (7 / 5 : ℝ) * (((periodicSupportBits v).count true : ℕ) : ℝ) ≤ (pauliWeight v : ℝ)) :
    ((chainMatrix (periodicSupportBits v)).trace)⁻¹ ≤ (3 : ℝ) ^ (pauliWeight v) := by
  have hne : periodicSupportBits v ≠ [] := by
    simp [periodicSupportBits]
  exact (periodic_chain_inv_le_eq79 (periodicSupportBits v) hne).trans (pow5_threshold hw)

/-- Concrete verification of §4 Fig. 6 (`n = 18`, `part_BW = (2, 3, 1)`, `|part_BW| = 3`,
`|ṽ| = 6`):
- Exact brickwork inverse frame factor lies in `(57898, 57899)` (paper Fig. 6: `≈ 58 · 10³`).
- For `v₁` (`|supp_LC(v₁)| = 9`), Eq. (40) fails (`9 < 10.8`) and LC wins (`3⁹ = 19683 < 57898`).
- For `v₂` (`|supp_LC(v₂)| = 11`), Eq. (40) holds (`10.8 ≤ 11`) and BW wins (`57899 < 177147 = 3¹¹`). -/
theorem fig6_n18_comparison :
    let bits : List Bool := [true, true, false, true, true, true, false, true, false]
    oneRuns bits = [2, 3, 1] ∧
      bits.count true = 6 ∧
      (57898 : ℝ) < (openRunProduct bits)⁻¹ ∧
      (openRunProduct bits)⁻¹ < (57899 : ℝ) ∧
      (3 : ℝ) ^ 9 < (openRunProduct bits)⁻¹ ∧
      (openRunProduct bits)⁻¹ ≤ (3 : ℝ) ^ 11 ∧
      (9 : ℝ) < (4 / 5 : ℝ) * ((oneRuns bits).length : ℝ) +
        (7 / 5 : ℝ) * ((bits.count true : ℕ) : ℝ) ∧
      (4 / 5 : ℝ) * ((oneRuns bits).length : ℝ) +
        (7 / 5 : ℝ) * ((bits.count true : ℕ) : ℝ) ≤ (11 : ℝ) := by
  dsimp only
  have hruns : oneRuns [true, true, false, true, true, true, false, true, false] = [2, 3, 1] := by
    decide
  have hcnt : ([true, true, false, true, true, true, false, true, false] : List Bool).count true = 6 := by
    decide
  have hprod : openRunProduct [true, true, false, true, true, true, false, true, false] =
      openFactor 1 * openFactor 2 * openFactor 0 := by
    unfold openRunProduct
    rw [hruns]
    simp [mul_assoc]
  have hval : openFactor 1 * openFactor 2 * openFactor 0 =
      (17 / 625 : ℝ) * (477 / 78125 : ℝ) * (13 / 125 : ℝ) := by
    have h0 := open_n4_concrete_values.2.2.1
    have h1 : openFactor 1 = 17 / 625 := by norm_num [openFactor, openTrace, openAux]
    have h2 : openFactor 2 = 477 / 78125 := by norm_num [openFactor, openTrace, openAux]
    rw [h0, h1, h2]
  refine ⟨hruns, hcnt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprod, hval]; norm_num
  · rw [hprod, hval]; norm_num
  · rw [hprod, hval]; norm_num
  · exact general_threshold_open_eq40 _ 11 (by rw [hruns, hcnt]; norm_num)
  · rw [hruns, hcnt]; norm_num
  · rw [hruns, hcnt]; norm_num

end QatlibClassicalShadows.Papers.BrickShad23.ComparisonThresholds
