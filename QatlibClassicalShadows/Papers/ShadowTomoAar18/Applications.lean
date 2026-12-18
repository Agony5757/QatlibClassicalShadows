/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Applications of shadow tomography: circuit counting and parameter substitution

This module formalizes the application layer of [ShadowTomoAar18] (`1711.01053v2`, Scott
Aaronson, "Shadow Tomography of Quantum States"):

* **Part 1 (Corollary 6's counting observation, §2, p. 8)**: for a fixed finite gate set of `G`
  gates of arity at most `k`, the number of circuits with at most `p` gates on `n` qubits is at
  most `(n + p)^{(k+1)p+1}` whenever `G ≤ n + p`. This is the paper's `(n + p)^{O(p(n))}` with an
  explicit exponent; the side condition `G ≤ n + p` is the "fixed finite gate set" assumption made
  explicit (it holds for every fixed `G` once `n` is large enough).
* **Part 2 (the count in logarithmic form)**: the same bound after taking `log₂`, which is the
  shape the copy ledger consumes, plus two elementary `log₂` estimates used in the composition.
* **Part 3 (Corollary 7, §2, p. 9)**: Theorem 2's copy ledger as an explicit black box, and the
  substitution `M = 2^m`, `D = 2^d` giving the `d · m⁴` bill-copy bound for private-key quantum
  money.

Theorem 2 (§1.1, p. 3) states `k = Õ(log(1/δ)/ε⁴ · log⁴M · log D)` copies, where `Õ` suppresses a
`poly(log log M, log log D, log(1/ε))` factor. That factor is kept explicit as `R ≥ 1` in
`ShadowLedger`, so no asymptotic suppression is hidden inside a hypothesis. The §5 derivation
yields the weaker exponent `ε⁵`; the printed `ε⁴` uses the online-learning improvement of [8] and
is part of the black box, not something this module proves.
-/

namespace QatlibClassicalShadows.Papers.ShadowTomoAar18.Applications

open scoped BigOperators

/-! ### Part 1: circuits with at most `p` gates -/

/-- A gate slot: one of `G` gates applied to an ordered `k`-tuple of the `n` qubits. -/
abbrev GateSlot (G n k : ℕ) := Fin G × (Fin k → Fin n)

/-- Circuits with exactly `p` gate slots. Giving every slot exactly `k` qubit indices (repetition
allowed) only overcounts circuits of arity at most `k`, which is what an upper bound needs. -/
abbrev Circuit (G n k p : ℕ) := Fin p → GateSlot G n k

theorem card_gateSlot (G n k : ℕ) : Fintype.card (GateSlot G n k) = G * n ^ k := by
  show Fintype.card (Fin G × (Fin k → Fin n)) = G * n ^ k
  rw [Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin]

theorem card_circuit (G n k p : ℕ) : Fintype.card (Circuit G n k p) = (G * n ^ k) ^ p := by
  show Fintype.card (Fin p → GateSlot G n k) = (G * n ^ k) ^ p
  rw [Fintype.card_fun, card_gateSlot]
  simp only [Fintype.card_fin]

/-- The number of circuits with at most `p` gate slots, counted length by length. -/
def circuitCount (G n k p : ℕ) : ℕ := ∑ p' ∈ Finset.range (p + 1), (G * n ^ k) ^ p'

theorem circuitCount_le_max (G n k p : ℕ) (h : 1 ≤ G * n ^ k) :
    circuitCount G n k p ≤ (p + 1) * (G * n ^ k) ^ p := by
  have hterm : ∀ p' ∈ Finset.range (p + 1), (G * n ^ k) ^ p' ≤ (G * n ^ k) ^ p := by
    intro p' hp'
    exact pow_le_pow_right₀ h (Nat.le_of_lt_succ (Finset.mem_range.mp hp'))
  calc circuitCount G n k p = ∑ p' ∈ Finset.range (p + 1), (G * n ^ k) ^ p' := rfl
    _ ≤ ∑ _p' ∈ Finset.range (p + 1), (G * n ^ k) ^ p := Finset.sum_le_sum hterm
    _ = (p + 1) * (G * n ^ k) ^ p := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num

/-- Corollary 6's counting observation with an explicit exponent: for `G` gates of arity at most
`k` and `G ≤ n + p`, the number of circuits with at most `p` gates on `n` qubits is at most
`(n + p)^{(k+1)p+1}`. -/
theorem circuitCount_le_add_pow {G n k p : ℕ} (hn : 1 ≤ n) (hG : 1 ≤ G) (hGp : G ≤ n + p) :
    circuitCount G n k p ≤ (n + p) ^ ((k + 1) * p + 1) := by
  have hbase : 1 ≤ G * n ^ k := by nlinarith [(one_le_pow₀ hn : 1 ≤ n ^ k), hG]
  have hnp : n ≤ n + p := Nat.le_add_right n p
  have hnk : n ^ k ≤ (n + p) ^ k := pow_le_pow_left₀ (by omega) hnp k
  have hGnk : G * n ^ k ≤ (n + p) * (n + p) ^ k :=
    mul_le_mul hGp hnk (by positivity) (by omega)
  calc circuitCount G n k p ≤ (p + 1) * (G * n ^ k) ^ p := circuitCount_le_max G n k p hbase
    _ ≤ (n + p) * ((n + p) * (n + p) ^ k) ^ p := by
        have hpp : p + 1 ≤ n + p := by omega
        have hpow : (G * n ^ k) ^ p ≤ ((n + p) * (n + p) ^ k) ^ p :=
          pow_le_pow_left₀ (by positivity) hGnk p
        exact mul_le_mul hpp hpow (by positivity) (by omega)
    _ = (n + p) ^ ((k + 1) * p + 1) := by
        have h1 : (n + p) * (n + p) ^ k = (n + p) ^ (k + 1) := (pow_succ' (n + p) k).symm
        rw [h1, ← pow_mul, pow_succ']

/-! ### Part 2: the count in logarithmic form -/

theorem logb_circuitCount_le {G n k p : ℕ} (hn : 1 ≤ n) (hG : 1 ≤ G) (hGp : G ≤ n + p) :
    Real.logb 2 (circuitCount G n k p) ≤ (((k : ℝ) + 1) * p + 1) * Real.logb 2 (n + p) := by
  have hnpos : 0 < n := by omega
  have hGpos : 0 < G := by omega
  have hcc : 0 < circuitCount G n k p := by
    unfold circuitCount
    exact Finset.sum_pos (fun p' _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega))
  have hcard : (circuitCount G n k p : ℝ) ≤ ((n : ℝ) + p) ^ ((k + 1) * p + 1) := by
    exact_mod_cast circuitCount_le_add_pow hn hG hGp
  calc Real.logb 2 (circuitCount G n k p)
      ≤ Real.logb 2 (((n : ℝ) + p) ^ ((k + 1) * p + 1)) := by
        exact Real.logb_le_logb_of_le (b := 2) (hb := by norm_num) (by exact_mod_cast hcc) hcard
    _ = (((k + 1) * p + 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + p) := by rw [Real.logb_pow]
    _ = (((k : ℝ) + 1) * p + 1) * Real.logb 2 ((n : ℝ) + p) := by norm_cast

/-- `log₂` of a power of two. -/
theorem logb_two_pow (e : ℕ) : Real.logb 2 (2 ^ e) = (e : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- `log₂ 2 = 1` and `log 2 ≥ 1/2` give `log₂ x ≤ 2x` for `x ≥ 1`. -/
theorem logb_two_le_linear {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * x := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1 : ℝ) / 2) (by norm_num)
    rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    norm_num at h ⊢
    linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
  have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hstep : Real.log x / Real.log 2 ≤ 2 * (x - 1) := by
    rw [div_le_iff₀ hlog2pos]
    have hnum : 0 ≤ x - 1 := by linarith
    have hprod : (x - 1) * (1 / 2 : ℝ) ≤ (x - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 hnum
    nlinarith
  calc Real.logb 2 x = Real.log x / Real.log 2 := rfl
    _ ≤ 2 * (x - 1) := hstep
    _ ≤ 2 * x := by linarith

/-! ### Part 3: Theorem 2's copy ledger as a black box, and Corollary 7 -/

/-- Theorem 2's copy budget as an explicit black box: `k = Õ(log(1/δ)/ε⁴ · log⁴M · log D)`.
The factor `R ≥ 1` is the `poly(log log M, log log D, log(1/ε))` factor that the paper's `Õ`
suppresses; keeping it explicit means the hypothesis hides no asymptotic assertion. -/
structure ShadowLedger (M D : ℕ) (ε δ : ℝ) where
  copies : ℕ
  C : ℝ
  R : ℝ
  hC : 0 < C
  hR : 1 ≤ R
  budget : (copies : ℝ) ≤ C * R * Real.log (1 / δ) * (Real.logb 2 M) ^ 4 * Real.logb 2 D / ε ^ 4

/-- Corollary 7 (§2, p. 9): with `M = 2^m` verification keys and `D = 2^d`-dimensional bills, the
ledger's `log D · log⁴M` becomes `d · m⁴`. -/
theorem corollary7_bill_copies {m d : ℕ} {ε δ : ℝ} (L : ShadowLedger (2 ^ m) (2 ^ d) ε δ) :
    (L.copies : ℝ) ≤ L.C * L.R * Real.log (1 / δ) * (m : ℝ) ^ 4 * (d : ℝ) / ε ^ 4 := by
  have h := L.budget
  push_cast at h
  rw [logb_two_pow, logb_two_pow] at h
  exact h

/-! ### Part 4: Corollary 6's composition with an explicit exponent -/

/-- The counting bound fed into the ledger: `log₂` of the number of size-`n^j` circuits is at most
`4(k + 2) · n^{2j}`. -/
theorem logb_circuitCount_poly {G k j n : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (hG : 1 ≤ G) (hGp : G ≤ n + n ^ j) :
    Real.logb 2 (circuitCount G n k (n ^ j)) ≤ 4 * ((k : ℝ) + 2) * ((n : ℝ) ^ j) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hcount := logb_circuitCount_le (G := G) (n := n) (k := k) (p := n ^ j) (by omega) hG hGp
  push_cast at hcount
  have hnpj : (n : ℝ) ≤ (n : ℝ) ^ j := by
    have h := pow_le_pow_right₀ hn1 (show 1 ≤ j by exact_mod_cast hj)
    simpa using h
  have hlognp : Real.logb 2 ((n : ℝ) + (n : ℝ) ^ j) ≤ 4 * (n : ℝ) ^ j := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ j := by nlinarith
    have h2 := logb_two_le_linear h1
    nlinarith
  have hk1 : (((k : ℝ) + 1) * (n : ℝ) ^ j + 1) ≤ ((k : ℝ) + 2) * (n : ℝ) ^ j := by
    have hp1 : (1 : ℝ) ≤ (n : ℝ) ^ j := by linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith
  have hfactor : (((k : ℝ) + 1) * (n : ℝ) ^ j + 1) * Real.logb 2 ((n : ℝ) + (n : ℝ) ^ j) ≤
      ((k : ℝ) + 2) * (n : ℝ) ^ j * (4 * (n : ℝ) ^ j) := by
    have h1 : 0 ≤ ((k : ℝ) + 1) * (n : ℝ) ^ j + 1 := by positivity
    have h2 : 0 ≤ Real.logb 2 ((n : ℝ) + (n : ℝ) ^ j) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    calc (((k : ℝ) + 1) * (n : ℝ) ^ j + 1) * Real.logb 2 ((n : ℝ) + (n : ℝ) ^ j)
        ≤ (((k : ℝ) + 1) * (n : ℝ) ^ j + 1) * (4 * (n : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hlognp h1
      _ ≤ ((k : ℝ) + 2) * (n : ℝ) ^ j * (4 * (n : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
  have hmain : Real.logb 2 (circuitCount G n k (n ^ j)) ≤
      ((k : ℝ) + 2) * (n : ℝ) ^ j * (4 * (n : ℝ) ^ j) := le_trans hcount hfactor
  have hring : ((k : ℝ) + 2) * (n : ℝ) ^ j * (4 * (n : ℝ) ^ j) =
      4 * ((k : ℝ) + 2) * ((n : ℝ) ^ j) ^ 2 := by ring
  exact hring ▸ hmain

/-- Corollary 6 (§2, p. 8), composition with the ledger: for size-`n^j` circuits on `n ≥ 2` qubits,
the copy count is at most `256 (k+2)⁴ · C R log(1/δ) · n^{8j+1}/ε⁴`. -/
theorem corollary6_copies_poly {G k j n : ℕ} {ε δ : ℝ}
    (hn : 2 ≤ n) (hj : 1 ≤ j) (hG : 1 ≤ G) (hGp : G ≤ n + n ^ j)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (L : ShadowLedger (circuitCount G n k (n ^ j)) (2 ^ n) ε δ) :
    (L.copies : ℝ) ≤ L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4) *
      (n : ℝ) ^ (8 * j + 1) / ε ^ 4 := by
  have h := L.budget
  push_cast at h
  rw [logb_two_pow] at h
  have hlogM : Real.logb 2 (circuitCount G n k (n ^ j)) ≤ 4 * ((k : ℝ) + 2) * ((n : ℝ) ^ j) ^ 2 :=
    logb_circuitCount_poly hn hj hG hGp
  have hlogMnn : 0 ≤ Real.logb 2 (circuitCount G n k (n ^ j)) := by
    apply Real.logb_nonneg (by norm_num)
    have hmem : (0 : ℕ) ∈ Finset.range (n ^ j + 1) := Finset.mem_range.mpr (by omega)
    have hs := Finset.single_le_sum (f := fun p' => (G * n ^ k) ^ p')
      (fun p' _ => Nat.zero_le _) hmem
    have h1 : 1 ≤ circuitCount G n k (n ^ j) := by
      have : (G * n ^ k) ^ 0 ≤ circuitCount G n k (n ^ j) := hs
      simpa using this
    exact_mod_cast h1
  have hpow : (Real.logb 2 (circuitCount G n k (n ^ j))) ^ 4 ≤
      (4 * ((k : ℝ) + 2) * ((n : ℝ) ^ j) ^ 2) ^ 4 :=
    pow_le_pow_left₀ hlogMnn hlogM 4
  have hnorm : (4 * ((k : ℝ) + 2) * ((n : ℝ) ^ j) ^ 2) ^ 4 =
      256 * ((k : ℝ) + 2) ^ 4 * (n : ℝ) ^ (8 * j) := by
    have h1 : (4 * ((k : ℝ) + 2) * ((n : ℝ) ^ j) ^ 2) ^ 4 =
        4 ^ 4 * ((k : ℝ) + 2) ^ 4 * (((n : ℝ) ^ j) ^ 2) ^ 4 := by
      rw [mul_pow, mul_pow]
    have h2 : (((n : ℝ) ^ j) ^ 2) ^ 4 = (n : ℝ) ^ (8 * j) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h1, h2]
    norm_num
  have hbound : (Real.logb 2 (circuitCount G n k (n ^ j))) ^ 4 ≤
      256 * ((k : ℝ) + 2) ^ 4 * (n : ℝ) ^ (8 * j) := hnorm ▸ hpow
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ]; linarith)
  have hCnn : 0 ≤ L.C * L.R * Real.log (1 / δ) := by
    have hR0 : 0 ≤ L.R := by linarith [L.hR]
    exact mul_nonneg (mul_nonneg L.hC.le hR0) hlogδ
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hε4 : (0 : ℝ) < ε ^ 4 := by positivity
  calc (L.copies : ℝ) ≤ L.C * L.R * Real.log (1 / δ) *
        (Real.logb 2 (circuitCount G n k (n ^ j))) ^ 4 * (n : ℝ) / ε ^ 4 := h
    _ ≤ L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4 * (n : ℝ) ^ (8 * j)) *
        (n : ℝ) / ε ^ 4 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hCnn) hnpos.le) hε4.le
    _ = L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4) * (n : ℝ) ^ (8 * j + 1) /
        ε ^ 4 := by rw [pow_succ]; ring

/-- `n^{e+1}/ε⁴ ≤ (n/ε)^{e+5}` for `1 ≤ n` and `0 < ε ≤ 1`. -/
theorem div_eps_le_ratio_pow {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 1 ≤ n) (e : ℕ) :
    (n : ℝ) ^ (e + 1) / ε ^ 4 ≤ ((n : ℝ) / ε) ^ (e + 5) := by
  have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (1 : ℝ) ≤ (n : ℝ) / ε := (le_div_iff₀ hε).mpr (by nlinarith)
  have hne' : (n : ℝ) ≤ (n : ℝ) / ε := (le_div_iff₀ hε).mpr (by nlinarith)
  have hstep_a : (n : ℝ) ^ (e + 1) * (1 / ε) ^ 4 ≤ ((n : ℝ) / ε) ^ (e + 1) * (1 / ε) ^ 4 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hne' _) (by positivity)
  have hstep_b : ((n : ℝ) / ε) ^ (e + 1) * (1 / ε) ^ 4 ≤
      ((n : ℝ) / ε) ^ (e + 1) * ((n : ℝ) / ε) ^ 4 := by
    have h1e : (1 : ℝ) / ε ≤ (n : ℝ) / ε := div_le_div_of_nonneg_right hnn hε.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1e 4) (by positivity)
  calc (n : ℝ) ^ (e + 1) / ε ^ 4 = (n : ℝ) ^ (e + 1) * (1 / ε) ^ 4 := by
        rw [div_eq_mul_inv, ← inv_pow, ← one_div]
    _ ≤ ((n : ℝ) / ε) ^ (e + 1) * (1 / ε) ^ 4 := hstep_a
    _ ≤ ((n : ℝ) / ε) ^ (e + 1) * ((n : ℝ) / ε) ^ 4 := hstep_b
    _ = ((n : ℝ) / ε) ^ (e + 5) := by rw [← pow_add]

/-- Corollary 6 (§2, p. 8), final form: the copy count is at most
`256 (k+2)⁴ · C R log(1/δ) · (n/ε)^{8j+5}`, an explicit-exponent version of the paper's
`(n/ε)^{O(1)}`. The factor `R` is Theorem 2's suppressed polylog factor, which is itself
polylogarithmic in `n` and `1/ε` and is what the asymptotic statement absorbs into the exponent. -/
theorem corollary6_copies_ratio {G k j n : ℕ} {ε δ : ℝ}
    (hn : 2 ≤ n) (hj : 1 ≤ j) (hG : 1 ≤ G) (hGp : G ≤ n + n ^ j)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (L : ShadowLedger (circuitCount G n k (n ^ j)) (2 ^ n) ε δ) :
    (L.copies : ℝ) ≤ L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4) *
      ((n : ℝ) / ε) ^ (8 * j + 5) := by
  have h := corollary6_copies_poly hn hj hG hGp hε hδ hδ1 L
  have hpow := div_eps_le_ratio_pow hε hε1 (by omega : 1 ≤ n) (8 * j)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ]; linarith)
  have hCnn : 0 ≤ L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4) := by
    have hR0 : 0 ≤ L.R := by linarith [L.hR]
    exact mul_nonneg (mul_nonneg (mul_nonneg L.hC.le hR0) hlogδ) (by positivity)
  calc (L.copies : ℝ) ≤ L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4) *
        (n : ℝ) ^ (8 * j + 1) / ε ^ 4 := h
    _ = L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4) *
        ((n : ℝ) ^ (8 * j + 1) / ε ^ 4) := by ring
    _ ≤ L.C * L.R * Real.log (1 / δ) * (256 * ((k : ℝ) + 2) ^ 4) * ((n : ℝ) / ε) ^ (8 * j + 5) :=
        mul_le_mul_of_nonneg_left hpow hCnn

/-! ### Part 5: the §2 reduction structure and the §7 conditional statements -/

/-- A private-key quantum money interface (§2, pp. 9–10): `2^m` keys, one verification functional
per key, and a genuine bill. -/
structure MoneyScheme (m : ℕ) where
  State : Type
  verify : Fin (2 ^ m) → State → ℝ
  verify_range : ∀ k s, verify k s ∈ Set.Icc (0 : ℝ) 1
  bill : State

/-- Theorem 8's brute-force search is not vacuous: a state matching the genuine bill's acceptance
probabilities to within any `ε ≥ 0` exists (the bill itself). The *construction* of such a state in
`exp(d, m)` time by semidefinite programming is the algorithmic content and stays an interface. -/
theorem money_tradeoff_witness {m : ℕ} (S : MoneyScheme m) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ σ : S.State, ∀ k, |S.verify k σ - S.verify k S.bill| ≤ ε :=
  ⟨S.bill, fun k => by simpa using hε⟩

/-- Corollary 9's piracy target (§2, p. 11): a state whose acceptance behaviour matches the original
program's on every input exists. Producing it by brute-force search in `2^{n^{O(1)}}` time is the
algorithmic interface. -/
theorem pirate_witness {X State : Type*} (accept : X → State → ℝ) (ρ : State) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ σ : State, ∀ x, |accept x σ - accept x ρ| ≤ ε :=
  ⟨ρ, fun x => by simpa using hε⟩

/-- Corollary 10's advice-reuse statement (§2, p. 11), at the level of acceptance probabilities:
every one of the `2^n` inputs — including promise-violating ones — gets its acceptance probability
approximated to within `ε`, i.e. the complete truth table is approximated entry by entry. -/
def AdviceTruthTable {n : ℕ} (acc : Fin (2 ^ n) → ℝ) (ε : ℝ) : Prop :=
  ∃ est : Fin (2 ^ n) → ℝ, ∀ x, |est x - acc x| ≤ ε

theorem advice_truth_table_of_estimates {n : ℕ} {acc : Fin (2 ^ n) → ℝ} {ε : ℝ}
    (est : Fin (2 ^ n) → ℝ) (h : ∀ x, |est x - acc x| ≤ ε) : AdviceTruthTable acc ε := ⟨est, h⟩

/-- Hyperefficient shadow tomography (§7, p. 25): the procedure outputs a *classical* description
`description` and a decoder with `|decode i - acc i| ≤ ε` for every measurement. `sizeBound` is the
`poly(log M, log D)` description-size bound from the paper's definition; `acc i` plays the role of
`Tr(E_i ρ)`. -/
structure HyperefficientST {M : ℕ} (acc : Fin M → ℝ) (ε : ℝ) where
  description : List Bool
  sizeBound : ℝ
  size_le : (description.length : ℝ) ≤ sizeBound
  decode : Fin M → ℝ
  accurate : ∀ i, |decode i - acc i| ≤ ε

/-- Proposition 21 (§7, p. 26): the classical description is exactly classical advice reproducing
every acceptance probability, so quantum advice can be simulated by classical advice
(`BQP/qpoly = BQP/poly`). The complexity-class equality itself is outside this repository's scope;
this is the implication's content at the level of acceptance probabilities. -/
theorem proposition21_classical_advice {M : ℕ} {acc : Fin M → ℝ} {ε : ℝ}
    (h : HyperefficientST acc ε) :
    ∃ (s : List Bool) (b : ℝ) (decode : Fin M → ℝ),
      (s.length : ℝ) ≤ b ∧ ∀ i, |decode i - acc i| ≤ ε :=
  ⟨h.description, h.sizeBound, h.decode, h.size_le, h.accurate⟩

/-- Proposition 22 (§7, p. 26): the same classical description is freely copyable and reproduces
the software's input/output behaviour, so quantum copy-protected software is impossible. The
complexity-theoretic conclusion is registered, not formalized here. -/
theorem proposition22_software_piracy {M : ℕ} {acc : Fin M → ℝ} {ε : ℝ}
    (h : HyperefficientST acc ε) :
    ∃ (_s : List Bool) (decode : Fin M → ℝ), ∀ i, |decode i - acc i| ≤ ε :=
  ⟨h.description, h.decode, h.accurate⟩

end QatlibClassicalShadows.Papers.ShadowTomoAar18.Applications
