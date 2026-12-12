module

public import QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit copy complexity for both equatorial protocols -/

@[expose] public noncomputable section

set_option autoImplicit false

open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence

namespace QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget

private theorem block_count_le {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    2 * (medianHalfWidth M δ : ℝ) + 1 ≤ 6 * Real.logb 4 (2 * (M : ℝ) / δ) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : 1 ≤ (M : ℝ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hl : 0 ≤ Real.logb 4 ((M : ℝ) / δ) := Real.logb_nonneg (by norm_num) hr
  have htwo : Real.logb 4 2 = 1 / 2 := by
    have hp := Real.logb_pow 4 2 2
    norm_num [Real.logb_self_eq_one (show (1 : ℝ) < 4 by norm_num)] at hp
    linarith
  rw [mul_div_assoc, Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (M : ℝ) / δ ≠ 0),
    htwo, medianHalfWidth]
  linarith only [Nat.ceil_lt_add_one hl, hl]

/-- With all ceiling terms included, the physical copy count grows logarithmically
in the number of observables divided by the permitted failure probability. -/
theorem paired_budget_le {M : ℕ} (hM : 0 < M) {v ε δ : ℝ} (hv : 0 ≤ v)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    (pairedCopyBudget M v ε δ : ℝ) ≤
      12 * Real.logb 4 (2 * (M : ℝ) / δ) * (1 + 16 * v / ε ^ 2) := by
  have ha : 0 ≤ 16 * v / ε ^ 2 := by positivity
  have hsize : (medianBlockSize v ε : ℝ) ≤ 1 + 16 * v / ε ^ 2 := by
    rw [medianBlockSize, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith only [Nat.ceil_lt_add_one ha])
  have hn := block_count_le hM hδ hd
  have hlog : 0 ≤ 6 * Real.logb 4 (2 * (M : ℝ) / δ) := le_trans (by positivity) hn
  have h := mul_le_mul hn hsize (Nat.cast_nonneg _) hlog
  simp only [pairedCopyBudget, medianShotBudget, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_one]
  linarith only [h]

/-- Once the variance budget is at least the squared tolerance, the usual
inverse-square logarithmic bound absorbs the one-shot rounding term. -/
theorem paired_budget_rate {M : ℕ} (hM : 0 < M) {v ε δ : ℝ} (hε : 0 < ε)
    (hv : ε ^ 2 ≤ v) (hδ : 0 < δ) (hd : δ ≤ 1) :
    (pairedCopyBudget M v ε δ : ℝ) ≤
      204 * (v / ε ^ 2) * Real.logb 4 (2 * (M : ℝ) / δ) := by
  have hl := block_count_le hM hδ hd
  have hn : 0 ≤ Real.logb 4 (2 * (M : ℝ) / δ) := by
    linarith only [hl, Nat.cast_nonneg (α := ℝ) (medianHalfWidth M δ)]
  have hv' : 1 ≤ v / ε ^ 2 := (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr (by simpa)
  refine (paired_budget_le hM ((sq_nonneg ε).trans hv) hδ hd).trans ?_
  rw [mul_div_assoc 16 v]
  nlinarith only [mul_le_mul_of_nonneg_right hv' hn]

end QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget
