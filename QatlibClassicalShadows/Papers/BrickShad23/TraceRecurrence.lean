/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Open and periodic brickwork trace recurrences

The scalar recurrences of [BrickShad23], Eqs. (31) and (35), determine the
two trace expressions in Eqs. (38) and (39). In each case the active
two-dimensional recurrence uses the roots (6(5 pm sqrt{41})).
-/

namespace Qatlib.Papers.BrickShad23.TraceRecurrence

/-- The three periodic auxiliary traces at (2(k+1)) sites, Eqs. (31) and (32). -/
def periodicAux : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 60, 24)
  | k + 1 =>
    let t := periodicAux k
    (24 * t.2.2, 24 * t.2.2 + 60 * t.2.1, 24 * t.1 + 60 * t.2.2)

/-- The periodic trace is the sum of the first and second auxiliary traces. -/
def periodicTrace (k : ℕ) : ℝ := (periodicAux k).1 + (periodicAux k).2.1

/-- The open auxiliary traces at (2(k+2)) sites, Eqs. (35) and (36). -/
def openAux : ℕ → ℝ × ℝ
  | 0 => (48, 216)
  | k + 1 =>
    let t := openAux k
    (24 * t.2, 24 * t.1 + 60 * t.2)

/-- The open trace is the weighted sum in Eq. (37). -/
def openTrace (k : ℕ) : ℝ := 4 * (openAux k).1 + 2 * (openAux k).2

/-- The initial periodic data force a relation removing the extra eigenvalue 60. -/
theorem periodic_balance (k : ℕ) :
    (periodicAux k).2.1 = (periodicAux k).1 + (5 / 2 : ℝ) * (periodicAux k).2.2 := by
  induction k with
  | zero => norm_num [periodicAux]
  | succ k ih =>
    simp only [periodicAux]
    rw [ih]
    ring

/-- The periodic scalar trace satisfies the characteristic recurrence. -/
theorem periodic_recur (k : ℕ) :
    periodicTrace (k + 2) = 60 * periodicTrace (k + 1) + 576 * periodicTrace k := by
  simp only [periodicTrace, periodicAux]
  rw [periodic_balance k]
  ring

/-- The open scalar trace satisfies the same characteristic recurrence. -/
theorem open_recur (k : ℕ) :
    openTrace (k + 2) = 60 * openTrace (k + 1) + 576 * openTrace k := by
  simp only [openTrace, openAux]
  ring

/-- The positive characteristic root. -/
noncomputable def positiveRoot : ℝ := 6 * (5 + Real.sqrt 41)

/-- The negative characteristic root, with the alternating sign absorbed. -/
noncomputable def negativeRoot : ℝ := 6 * (5 - Real.sqrt 41)

private theorem sqrt_sq_41 : (Real.sqrt 41) ^ 2 = 41 :=
  Real.sq_sqrt (by norm_num)

private theorem positive_root_sq : positiveRoot ^ 2 = 60 * positiveRoot + 576 := by
  unfold positiveRoot
  nlinarith only [sqrt_sq_41]

private theorem negative_root_sq : negativeRoot ^ 2 = 60 * negativeRoot + 576 := by
  unfold negativeRoot
  nlinarith only [sqrt_sq_41]

private theorem power_recur {x : ℝ} (root : x ^ 2 = 60 * x + 576) (n : ℕ) :
    x ^ (n + 2) = 60 * x ^ (n + 1) + 576 * x ^ n := by
  rw [pow_add x n 2, root, pow_succ x n]
  ring

private theorem recurrence_eq (left right : ℕ → ℝ) (zero : left 0 = right 0)
    (one : left 1 = right 1)
    (hLeft : ∀ k, left (k + 2) = 60 * left (k + 1) + 576 * left k)
    (hRight : ∀ k, right (k + 2) = 60 * right (k + 1) + 576 * right k) :
    ∀ k, left k = right k := by
  intro k
  have paired (n : ℕ) : left n = right n ∧ left (n + 1) = right (n + 1) := by
    induction n with
    | zero => exact ⟨zero, one⟩
    | succ n ih => exact ⟨ih.2, by rw [hLeft n, hRight n, ih.1, ih.2]⟩
  exact (paired k).1

/-- The periodic closed form (38), with its sign absorbed into the negative root. -/
theorem periodic_formula (k : ℕ) :
    periodicTrace k = positiveRoot ^ (k + 1) + negativeRoot ^ (k + 1) := by
  let formula : ℕ → ℝ := fun j => positiveRoot ^ (j + 1) + negativeRoot ^ (j + 1)
  refine recurrence_eq periodicTrace formula ?_ ?_ periodic_recur ?_ k
  · norm_num [periodicTrace, periodicAux, formula, positiveRoot, negativeRoot]
    ring
  · change periodicTrace 1 = positiveRoot ^ 2 + negativeRoot ^ 2
    rw [positive_root_sq, negative_root_sq]
    norm_num [periodicTrace, periodicAux, positiveRoot, negativeRoot]
    ring
  · intro n
    have p := power_recur positive_root_sq (n + 1)
    have q := power_recur negative_root_sq (n + 1)
    change positiveRoot ^ (n + 1 + 2) + negativeRoot ^ (n + 1 + 2) =
      60 * (positiveRoot ^ (n + 1 + 1) + negativeRoot ^ (n + 1 + 1)) +
        576 * (positiveRoot ^ (n + 1) + negativeRoot ^ (n + 1))
    rw [p,q]
    ring

/-- The open closed expression (39), with the alternating sign absorbed. -/
noncomputable def openFormula (k : ℕ) : ℝ :=
  ((25 - 3 * Real.sqrt 41) * positiveRoot ^ (k + 2) -
    (25 + 3 * Real.sqrt 41) * negativeRoot ^ (k + 2)) / (6 * Real.sqrt 41)

private theorem open_formula_recur (k : ℕ) :
    openFormula (k + 2) = 60 * openFormula (k + 1) + 576 * openFormula k := by
  have p := power_recur positive_root_sq (k + 2)
  have q := power_recur negative_root_sq (k + 2)
  unfold openFormula
  change ((25 - 3 * Real.sqrt 41) * positiveRoot ^ (k + 2 + 2) -
    (25 + 3 * Real.sqrt 41) * negativeRoot ^ (k + 2 + 2)) / (6 * Real.sqrt 41) = _
  rw [p, q]
  ring

/-- The printed open closed form gives every open trace for at least four sites. -/
theorem open_formula (k : ℕ) : openTrace k = openFormula k := by
  have hpos : 0 < Real.sqrt 41 := Real.sqrt_pos.2 (by norm_num)
  have hdenom : (6 * Real.sqrt 41 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hpos.ne'
  refine recurrence_eq openTrace openFormula ?_ ?_ open_recur open_formula_recur k
  · unfold openFormula
    norm_num only [Nat.zero_add]
    rw [positive_root_sq, negative_root_sq]
    apply (eq_div_iff hdenom).2
    norm_num [openTrace, openAux, positiveRoot, negativeRoot]
    ring
  · unfold openFormula
    norm_num only [Nat.reduceAdd]
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ positiveRoot 2, pow_succ negativeRoot 2,
      positive_root_sq, negative_root_sq]
    apply (eq_div_iff hdenom).2
    norm_num [openTrace, openAux, positiveRoot, negativeRoot]
    nlinarith only [sqrt_sq_41, congrArg (fun x : ℝ => x * Real.sqrt 41) sqrt_sq_41]

end Qatlib.Papers.BrickShad23.TraceRecurrence
