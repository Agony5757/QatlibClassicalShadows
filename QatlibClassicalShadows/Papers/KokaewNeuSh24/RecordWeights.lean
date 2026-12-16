/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Shadow-weighted cross-entropy on three Pauli records

The support is the five positive-probability states for uniform-axis Pauli
measurement of |0⟩. The code keeps the observed support of Eq. (7) and the
ordered, independent sampling law of the manuscript.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Qatlib.Papers.KokaewNeuSh24.RecordWeights

/-- The ordered outcome labels are X+, X−, Y+, Y−, Z+. -/
abbrev Outcome := Fin 5

/-- Conditional outcome probabilities times the uniform one-third axis weight. -/
def bornWeight (measured : Outcome) : ℚ :=
  if measured = 4 then 1 / 3 else 1 / 6

/-- Group opposite Pauli kets by measuring axis. -/
def axis (measured : Outcome) : Nat :=
  measured.val / 2

/-- The squared overlap of two Pauli outcome kets. -/
def overlap (query measured : Outcome) : ℚ :=
  if axis query = axis measured then
    if query = measured then 1 else 0
  else 1 / 2

/-- An ordered tape of three independently drawn measurement records. -/
abbrev Tape := Outcome × Outcome × Outcome

/-- The full positive-probability outcome space for the fixed input. -/
def outcomes : List Outcome := List.finRange 5

/-- Enumerate the Cartesian product of the three independent shot spaces. -/
def tapes : List Tape :=
  outcomes.flatMap fun a => outcomes.flatMap fun b => outcomes.map fun c => (a, b, c)

/-- The exact Born probability of an ordered tape. -/
def tapeProb (tape : Tape) : ℚ :=
  bornWeight tape.1 * bornWeight tape.2.1 * bornWeight tape.2.2

/-- The measured kets, retaining order and multiplicity for the inverse map. -/
def records (tape : Tape) : List Outcome :=
  [tape.1, tape.2.1, tape.2.2]

/-- Equation (7)'s shadow weight, multiplied by the common tape length. -/
def rawWeight (tape : Tape) (query : Outcome) : ℚ :=
  let score := (records tape).foldl (fun total entry => total + (3 * overlap query entry - 1)) 0
  if score < 0 then -score else score

/-- The normalization sum uses only the distinct observed records. -/
def totalWeight (tape : Tape) : ℚ :=
  (records tape).eraseDups.foldl (fun total entry => total + rawWeight tape entry) 0

/-- Unobserved kets have zero normalized weight in the empirical support. -/
def shadowProbability (tape : Tape) (query : Outcome) : ℚ :=
  if (records tape).contains query then rawWeight tape query / totalWeight tape else 0

/-- The empirical frequency uses all three records with multiplicity. -/
def empiricalProbability (tape : Tape) (query : Outcome) : ℚ :=
  ((records tape).count query : ℚ) / 3

/-- Average a tape statistic over the actual independent three-shot distribution. -/
def mean (value : Tape → ℚ) : ℚ :=
  tapes.foldl (fun total tape => total + tapeProb tape * value tape) 0

/-- There are 125 tapes in the support of the three records. -/
theorem tape_count : tapes.length = 125 := by decide +kernel

/-- The product Born law has total probability one. -/
theorem tape_law_normalized : mean (fun _ => 1) = 1 := by decide +kernel

/-- Every observed support used by Eq. (7) has positive total weight in this example. -/
theorem positive_support : tapes.all (fun tape => decide (0 < totalWeight tape)) = true := by
  decide +kernel

/-- The expected empirical frequency of Z+ is its true Born weight. -/
theorem mean_empirical_z : mean (fun tape => empiricalProbability tape 4) = 1 / 3 := by
  decide +kernel

/-- The normalized observed-support weights give a different mean of 31/90 on Z+. -/
theorem mean_shadow_z : mean (fun tape => shadowProbability tape 4) = 31 / 90 := by
  decide +kernel

end Qatlib.Papers.KokaewNeuSh24.RecordWeights
