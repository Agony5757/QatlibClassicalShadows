/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two-site outcomes of the operator-relaxation update

Supplement §S2.A of arXiv:2212.11963v3 groups phase-free nonidentity Pauli
labels into two single-active classes and one double-active class.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.RelaxShadow23.TwoSiteCounts

/-- Encode two phase-free one-qubit Pauli labels by the low and high pairs of bits. -/
def support (label : Nat) : Nat :=
  2 * (if label % 4 = 0 then 0 else 1) + (if label / 4 = 0 then 0 else 1)

/-- All two-qubit Pauli labels except the identity. -/
def nonidentityLabels : List Nat := (List.range 16).filter (· != 0)

/-- Count the nonidentity labels in the given support class. -/
def supportCount (kind : Nat) : Nat :=
  (nonidentityLabels.filter fun label => support label == kind).length

/-- The four support classes have the counts used in the qubit kernel. -/
theorem two_qubit_counts :
    nonidentityLabels.length = 15 ∧ supportCount 0 = 0 ∧
      supportCount 1 = 3 ∧ supportCount 2 = 3 ∧ supportCount 3 = 9 := by
  decide

/-- Normalize nonidentity label weights to get the probabilities in Eq. (S14). -/
def supportWeight (kind : Nat) : ℚ :=
  (supportCount kind : ℚ) / nonidentityLabels.length

/-- Each one-active support has probability 1/5, and two-active support has 3/5. -/
theorem support_weights :
    supportWeight 1 = 1 / 5 ∧ supportWeight 2 = 1 / 5 ∧ supportWeight 3 = 3 / 5 := by
  obtain ⟨length, _, first, second, both⟩ := two_qubit_counts
  norm_num [supportWeight, length, first, second, both]

/-- In the one-gate qubit case, the generating function at one third agrees
with the directly diagonal probability. -/
theorem one_gate_weight_moment :
    (supportWeight 1 + supportWeight 2) * (1 / 3) + supportWeight 3 * (1 / 9) = 1 / 5 := by
  obtain ⟨first, second, both⟩ := support_weights
  norm_num [first, second, both]

/-- Cancel the shared traceless count in the general local-dimension expression. -/
theorem single_active_ratio (q : ℚ) (h₁ : q ^ 2 - 1 ≠ 0) (h₂ : q ^ 2 + 1 ≠ 0) :
    (q ^ 2 - 1) / (q ^ 4 - 1) = 1 / (q ^ 2 + 1) := by
  rw [show q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) by ring]
  field_simp [h₁, h₂]

end Qatlib.Papers.RelaxShadow23.TwoSiteCounts
