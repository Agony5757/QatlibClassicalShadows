/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Diagonal and full locally biased Pauli costs

At two qubits set H = 3 XI + 4 XZ + 5 ZI, with the reference state |00⟩.
Hadfield et al., arXiv:2006.15788v1, pp.6–7, (14)–(18).

See [HadfieldLoc20].
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.HadfieldShad20.MainResults.DiagonalCost

/-- Diagonal cost for first-qubit probabilities X = p, Z = t, and second-qubit Z = q.
The three summands are the three Pauli monomials, including both sites of XZ. -/
noncomputable def diagonal (p t q : ℝ) : ℝ := 3^2/p + 4^2/(p*q) + 5^2/t

/-- At q=1, measure the first bit in X with probability p, otherwise in Z.
The complete outcomes with nonzero Born weight are (X,+), (X,−), (Z,+);
qubit two is in the +1 Z-eigenstate throughout. -/
noncomputable def recordMean (p : ℝ) (score : ℝ → ℝ) : ℝ :=
  (p/2)*score ((3+4)/p) + (p/2)*score (-(3+4)/p) + (1-p)*score (5/(1-p))

/-- For every feasible supported distribution, the diagonal bound is at least 100.
The first-site Y weight and unused probabilities of the second site may be positive. -/
theorem diagonal_lower (p t q : ℝ) (hp : 0 < p) (ht : 0 < t) (hq : 0 < q)
    (hpt : p+t ≤ 1) (hq1 : q ≤ 1) : 100 ≤ diagonal p t q := by
  have hprod : p*q ≤ p := by nlinarith
  have hs : 16/p ≤ 16/(p*q) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hp hq) hprod
  have ham : 100 ≤ (25:ℝ)/p+25/t := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos hp ht)).mp
    field_simp [hp.ne',ht.ne']
    nlinarith [sq_nonneg (p-t),mul_nonneg
      (show 0≤p+t by positivity) (sub_nonneg.mpr hpt)]
  unfold diagonal
  norm_num
  calc
    100 ≤ 25/p+25/t := ham
    _ = 9/p+16/p+25/t := by ring
    _ ≤ 9/p+16/(p*q)+25/t := by linarith

/-- The diagonal minimizer is feasible and has a strictly worse actual second moment
(and hence variance, since both means are 5) than a different feasible choice. -/
theorem distinct_minimizers :
    diagonal (1/2) (1/2) 1 = 100 ∧
    recordMean (1/2) id = 5 ∧ recordMean (7/12) id = 5 ∧
    recordMean (1/2) (fun y => y^2) = 148 ∧
    recordMean (7/12) (fun y => y^2) = 144 ∧
    recordMean (7/12) (fun y => y^2) / 3 < recordMean (1/2) (fun y => y^2) / 3 := by
  norm_num [diagonal,recordMean]

end Qatlib.Papers.HadfieldShad20.MainResults.DiagonalCost
