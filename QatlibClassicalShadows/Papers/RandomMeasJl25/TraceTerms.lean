/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

/-!
# Trace-product enumeration in RandomMeas.jl

The [publication-tag implementation](https://github.com/bvermersch/RandomMeas.jl/blob/2ad866d0ce912dc91a9c47daa500a6cbdc836d0d/src/AbstractShadows.jl#L215-L242)
pairs each ordered tuple of distinct settings with one Cartesian tuple of readout labels.
The resulting cardinality counts trace-product calls. Averaging readouts first and settings
second gives the same scalar average as dividing their joint sum by that cardinality.
The comparison uses the printed count expressions near Eq. (2) on physical page 6 of the
[fixed edition](https://arxiv.org/pdf/2509.12749v3#page=6).
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.RandomMeasJl25.TraceTerms

set_option autoImplicit false
set_option warningAsError true

/-- An ordered distinct-setting tuple paired with one readout label for each slot. -/
abbrev TraceTerm (N M k : ℕ) :=
  (Fin k ↪ Fin N) × (Fin k → Fin M)

/-- Number of summands evaluated by the two nested enumeration loops. -/
def traceCallCount (N M k : ℕ) : ℕ :=
  Fintype.card (TraceTerm N M k)

/-- There are a falling factorial of setting tuples and a power of readout tuples. -/
theorem trace_call_count (N M k : ℕ) :
    traceCallCount N M k = N.descFactorial k * M ^ k := by
  simp [traceCallCount, TraceTerm]

/-- Each setting tuple contributes one term when the input consists of batch means. -/
theorem batch_trace_call_count (B k : ℕ) :
    traceCallCount B 1 k = B.descFactorial k := by
  simp [trace_call_count]

/-- Average over readouts for each setting tuple and then over the setting tuples. -/
def nestedMean {N M k : ℕ} (f : TraceTerm N M k → ℝ) : ℝ :=
  (∑ r : Fin k ↪ Fin N, (∑ m : Fin k → Fin M, f (r, m)) / ↑(M ^ k)) /
    ↑(N.descFactorial k)

/-- Average the trace-product scores over the full product of the two index types. -/
def flatMean {N M k : ℕ} (f : TraceTerm N M k → ℝ) : ℝ :=
  (∑ t : TraceTerm N M k, f t) / ↑(traceCallCount N M k)

/-- The implementation's two finite averages equal the flat arithmetic average. -/
theorem nested_mean_eq {N M k : ℕ} (f : TraceTerm N M k → ℝ) :
    nestedMean f = flatMean f := by
  simp only [nestedMean, flatMean, Finset.sum_div, trace_call_count, Nat.cast_mul,
    Fintype.sum_prod_type, div_div, mul_comm ((M ^ k : ℕ) : ℝ) (N.descFactorial k : ℝ)]

/-- The general count and averaging theorem for a nonempty trace-moment enumeration. -/
def TraceEnumerationLaw : Prop :=
  ∀ (N M k : ℕ), traceCallCount N M k = N.descFactorial k * M ^ k ∧
    (k ≤ N → 0 < M → 0 < traceCallCount N M k ∧
      ∀ f : TraceTerm N M k → ℝ, nestedMean f = flatMean f)

/-- Admissible orders and a positive readout count give a nonempty correctly averaged sum. -/
theorem trace_enumeration : TraceEnumerationLaw := by
  intro N M k
  refine ⟨trace_call_count N M k, fun hk hm => ⟨?_, nested_mean_eq⟩⟩
  rw [trace_call_count]
  exact Nat.mul_pos (Nat.descFactorial_pos.mpr hk) (Nat.pow_pos hm)

/-- The quantity printed for the number of summands in the exact-evaluation paragraph. -/
def printedTermCount (N M k : ℕ) : ℝ :=
  ((N - k).factorial : ℝ) / (N.factorial : ℝ) * (M : ℝ) ^ k

/-- Four settings and three readouts at order two give 108 calls, while the printed
expression evaluates to three quarters. -/
theorem direct_count_witness :
    traceCallCount 4 3 2 = 108 ∧ printedTermCount 4 3 2 = 3 / 4 := by
  norm_num [trace_call_count, printedTermCount, Nat.descFactorial_succ, Nat.factorial]

/-- Eight setting shadows give 56 ordered pairs. Four batch shadows give twelve,
while the displayed expression with the original setting count gives one fifty-sixth. -/
theorem batch_count_witness :
    traceCallCount 8 1 2 = 56 ∧ traceCallCount 4 1 2 = 12 ∧
    printedTermCount 8 1 2 = 1 / 56 := by
  norm_num [batch_trace_call_count, printedTermCount, Nat.descFactorial_succ, Nat.factorial]

end Qatlib.Papers.RandomMeasJl25.TraceTerms
end
