/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Std

/-!
# Single-shot grouped Pauli measurements
Hadfield et al., arXiv:2006.15788v1, Appendix A.2, Algorithm 4 and Eq. (31).
For a qubit in its zero state, sample the singleton Pauli groups X and Z with
equal probability. All entries of these genuine spectral projectors are rational.

See [HadfieldLoc20].
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.Papers.HadfieldShad20.MainResults.GroupedExamples

/-- A real rational two-by-two matrix indexed by the computational basis. -/
abbrev M := Bool → Bool → Rat

/-- Matrix product in the two-dimensional register. -/
def mul (A B : M) : M := fun i j => A i false * B false j + A i true * B true j

/-- Trace of the computational-basis matrix. -/
def tr (A : M) : Rat := A false false + A true true

/-- Density of the computational zero state. -/
def rho : M := fun i j => if !i && !j then 1 else 0

/-- The observable X on the false branch and Z on the true branch. -/
def pauli (group : Bool) : M := fun i j =>
  if group then (if i = j then (if i then -1 else 1) else 0) else (if i = j then 0 else 1)

/-- The two spectral projectors (I±P)/2. -/
def effect (group negative : Bool) : M := fun i j =>
  ((if i = j then 1 else 0) + (if negative then -1 else 1) * pauli group i j) / 2

/-- Joint outcome probability from the random group and its measured Born trace. -/
def prob (group negative : Bool) : Rat := tr (mul rho (effect group negative)) / 2

/-- One term with coefficient one and inverse group probability two. -/
def estimate (negative : Bool) : Rat := if negative then -2 else 2

/-- Expectation in the joint distribution. -/
def expectation (f : Bool → Bool → Rat) : Rat :=
  prob false false * f false false + prob false true * f false true +
  prob true false * f true false + prob true true * f true true

/-- The right side of Eq. (31) contributed by a singleton group. -/
def groupTerm (g : Bool) : Rat :=
  (tr (mul rho (mul (pauli g) (pauli g))) - tr (mul rho (pauli g)) ^ 2) / (1/2)

/-- The Born law is normalized with probabilities 1/4, 1/4, 1/2 and 0. -/
theorem actual_born_law :
    prob false false = 1/4 ∧ prob false true = 1/4 ∧
    prob true false = 1/2 ∧ prob true true = 0 ∧ expectation (fun _ _ => 1) = 1 := by decide +kernel

/-- The random group's single-shot estimator has variance three; the proposed
within-group expression gives two. Both groups have strictly positive probability. -/
theorem grouped_variance_counterexample :
    let avg := expectation (fun _ s => estimate s)
    let m₂ := expectation (fun _ s => estimate s ^ 2)
    avg = 1 ∧ m₂ = 4 ∧ m₂ - avg^2 = 3 ∧ groupTerm false + groupTerm true = 2 ∧
      m₂ - avg^2 ≠ groupTerm false + groupTerm true := by decide +kernel

end Qatlib.Papers.HadfieldShad20.MainResults.GroupedExamples

namespace Qatlib.Papers.HadfieldShad20.MainResults.GroupedExamples

/-- Eigenvalue of a computational Z readout. -/
def eigenZ (bit : Bool) : Rat := if bit then -1 else 1

/-- Diagonal entry of ZI or IZ on the two-qubit computational basis. -/
def diagonalTerm (left : Bool) (a b : Bool) : Rat := eigenZ (if left then a else b)

/-- Density of the two-qubit basis state |01⟩ on the measured diagonal. -/
def prob01 (a b : Bool) : Rat := if !a && b then 1 else 0

/-- Trace of the product of either two diagonal terms in the specified state. -/
def pairTrace (p q : Bool) : Rat :=
  [false,true].foldl (fun a i => a + [false,true].foldl
    (fun acc j => acc + prob01 i j * diagonalTerm p i j * diagonalTerm q i j) 0) 0

/-- The exact number of nonidentity sites in the product of ZI and IZ. -/
def supportSize (p q : Bool) : Nat := if p = q then 0 else 2

/-- Sum over the four ordered term pairs in the single compatible group. -/
def sumPairs (f : Bool → Bool → Rat) : Rat :=
  f false false + f false true + f true false + f true true

/-- In the one-group |01⟩ example the sole observed record gives zero energy.
The repeated trace in Eq. (30) gives four, while one global trace per pair gives zero. -/
theorem repeated_trace_counterexample :
    prob01 false true = 1 ∧
    diagonalTerm false false true + diagonalTerm true false true = 0 ∧
    pairTrace true false = -1 ∧
    sumPairs (fun p q => pairTrace p q ^ supportSize p q) = 4 ∧ sumPairs pairTrace = 0 := by decide +kernel

end Qatlib.Papers.HadfieldShad20.MainResults.GroupedExamples
