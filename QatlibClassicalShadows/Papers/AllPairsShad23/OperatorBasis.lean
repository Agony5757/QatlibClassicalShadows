/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.AllPairsShad23.PairSector
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Central

/-!
# Number-conserving operator basis

Supplement §I of [AllPairsShad23] (`arXiv:2311.09291v2`) introduces the local
operator alphabet `I, Z, a†, a`.  This module proves its exact Hilbert–Schmidt
orthogonality, the induced orthogonality of every finite tensor string, and the
central-binomial form of the number-sector operator dimension.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

namespace Qatlib.Papers.AllPairsShad23.OperatorBasis

/-- Local letters in the number-conserving operator alphabet. -/
inductive NcLetter : Type
  | I | Z | raise | lower
  deriving DecidableEq, Repr

/-- Dagger on the local alphabet. -/
def letterDagger : NcLetter → NcLetter
  | .I => .I
  | .Z => .Z
  | .raise => .lower
  | .lower => .raise

/-- Matrix representation of the local operator alphabet on one hard-core site. -/
def letterMat : NcLetter → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .Z => !![1, 0; 0, -1]
  | .raise => !![0, 0; 1, 0]
  | .lower => !![0, 1; 0, 0]

/-- Normalized local Hilbert–Schmidt inner product. -/
noncomputable def letterInner (x y : NcLetter) : ℂ :=
  (1 / 2 : ℂ) * Matrix.trace (letterMat (letterDagger x) * letterMat y)

/-- The diagonal weight of the unnormalised ladder operators in the local alphabet. -/
noncomputable def letterWeight : NcLetter → ℂ
  | .I | .Z => 1
  | .raise | .lower => 1 / 2

/-- The local alphabet is orthogonal under `Tr(X†Y)/2`.  The ladder letters have
weight `1/2`, while identity and `Z` have weight one. -/
theorem letterInner_eq (x y : NcLetter) :
    letterInner x y = if x = y then letterWeight x else 0 := by
  unfold letterInner
  cases x <;> cases y <;>
    norm_num [letterMat, letterDagger, letterWeight, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The nonzero squared norm of a tensor string in the normalized Hilbert–Schmidt
inner product. -/
noncomputable def stringWeight {V : ℕ} (S : Fin V → NcLetter) : ℂ :=
  ∏ i : Fin V, letterWeight (S i)

/-- Normalized Hilbert–Schmidt inner product of two tensor-product operator strings. -/
noncomputable def stringInner {V : ℕ} (S T : Fin V → NcLetter) : ℂ :=
  ∏ i : Fin V, letterInner (S i) (T i)

/-- Every pair of distinct finite tensor strings is orthogonal; a string paired with
itself returns its explicit nonzero weight. -/
theorem stringInner_eq {V : ℕ} (S T : Fin V → NcLetter) :
    stringInner S T = if S = T then stringWeight S else 0 := by
  unfold stringInner
  simp_rw [letterInner_eq]
  by_cases hST : S = T
  · subst T
    simp [stringWeight]
  · rw [ite_eq_right hST]
    have hex : ∃ i : Fin V, S i ≠ T i := by
      by_contra hall
      push Not at hall
      exact hST (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Every tensor string has nonzero norm, so orthogonality also certifies linear
independence of the string family. -/
theorem stringWeight_ne_zero {V : ℕ} (S : Fin V → NcLetter) : stringWeight S ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases S i <;> norm_num [letterWeight]

/-- The sum of squared number-sector dimensions is the central binomial coefficient. -/
theorem number_sector_dimension_sum (V : ℕ) :
    (∑ N ∈ Finset.range (V + 1), (Nat.choose V N) ^ 2) = Nat.centralBinom V :=
  Nat.sum_range_choose_sq V

/-- Equivalently, the total number-conserving operator dimension is `choose (2V) V`. -/
theorem number_sector_dimension_choose (V : ℕ) :
    (∑ N ∈ Finset.range (V + 1), (Nat.choose V N) ^ 2) = (2 * V).choose V := by
  rw [number_sector_dimension_sum, Nat.centralBinom_eq_two_mul_choose]

end Qatlib.Papers.AllPairsShad23.OperatorBasis
