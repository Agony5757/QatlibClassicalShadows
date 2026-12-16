/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Bayesian tomography parameter and thinning budgets

[BayesianShad20], Picture 1 and Appendix A. The pure
parameter vector has complex entries. The reported mixed parameterization
uses a square array of complex entries and one real weight per column.
The thinning schedule counts transitions of the chain whose samples enter
the estimator. Mixing and runtime are empirical in the source.
-/

@[expose] public section

namespace Qatlib.Papers.BayesianShad20.RunBudget

/-- Index of a real or imaginary component of the pure Gaussian vector. -/
abbrev PureCoordinate (d : ℕ) := Fin d × Bool

/-- Index of a real weight or of a real or imaginary component of a mixed-state array. -/
abbrev MixedCoordinate (d : ℕ) := Fin d ⊕ (Bool × Fin d × Fin d)

/-- Unpack the real coordinates of the Gaussian vector before normalization. -/
def pureInput {d : ℕ} (u : PureCoordinate d → ℝ) : Fin d → ℂ :=
  fun i => ⟨u (i, false), u (i, true)⟩

/-- Unpack the source's mixed-state inputs into weights and complex columns. -/
def mixedInput {d : ℕ} (u : MixedCoordinate d → ℝ) :
    (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℂ :=
  (fun j => u (.inl j),
    Matrix.of fun i j => ⟨u (.inr (false, i, j)), u (.inr (true, i, j))⟩)

/-- No coordinate is discarded when the real vector is unpacked into the complex pure input. -/
theorem pure_input_injective (d : ℕ) :
    Function.Injective (pureInput (d := d)) := by
  intro u v h
  funext a
  rcases a with ⟨i, b⟩
  cases b
  · exact congrArg (fun x : Fin d → ℂ => (x i).re) h
  · exact congrArg (fun x : Fin d → ℂ => (x i).im) h

/-- The real coordinate budgets for the source's pure and mixed parameterizations. -/
theorem parameter_counts (d : ℕ) :
    Fintype.card (PureCoordinate d) = 2 * d ∧
    Fintype.card (MixedCoordinate d) = 2 * d ^ 2 + d := by
  simp [pow_two, Nat.mul_comm, Nat.add_comm]

/-- The positive-time indices retained after each consecutive block of transitions. -/
def retainedTimes (stride retained : ℕ) : List ℕ :=
  (List.range retained).map (fun j => (j + 1) * stride)

/-- The schedule produces the requested number of estimator inputs. -/
theorem retained_count (stride retained : ℕ) :
    (retainedTimes stride retained).length = retained := by
  simp [retainedTimes]

/-- The retained input at index j comes from transition (j + 1) T. -/
theorem retained_step (stride retained : ℕ) (j : Fin retained) :
    (retainedTimes stride retained)[j.val]'(by rw [retained_count]; exact j.isLt) =
      (j.val + 1) * stride := by
  simp [retainedTimes]

/-- The last retained input is taken after exactly R T transitions. -/
theorem terminal_step (stride retained : ℕ) :
    (retainedTimes stride (retained + 1))[retained]'(by simp [retainedTimes]) =
      (retained + 1) * stride :=
  retained_step stride (retained + 1) ⟨retained, Nat.lt_succ_self _⟩

end Qatlib.Papers.BayesianShad20.RunBudget
