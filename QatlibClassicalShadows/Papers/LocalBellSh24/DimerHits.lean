/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ExpLearnHuang21.QuantumMemory.BellPauli
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite coverage of paired Bell readout

[LocalBellSh24], Sec. 2.2, Eqs. (8)–(10)
([arXiv:2305.10723v3](https://arxiv.org/abs/2305.10723v3)). The three nonidentity
axes are indexed by `Fin 3`. Each relative setting assigns a different axis
on the right to each axis on the left. We count the hits of uniformly chosen
relative settings for fixed dimers. For the canonical setting we identify
the signed observable using the ordinary CNOT and Hadamard readout theorem.
-/

@[expose] public section

namespace Qatlib.Papers.LocalBellSh24.DimerHits

open scoped BigOperators
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Foundations.PureStateMath

/-- The six possible relative matchings of the three Pauli axes. Axis signs
affect the scores but do not affect which axis pairs are visible. -/
def axisMatching (setting : Fin 6) (a : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
    : Fin 6 → Fin 3 → Fin 3) setting a

/-- Each matching assigns one different right-hand axis to each left-hand axis. -/
theorem axis_matching_bijective (setting : Fin 6) : Function.Bijective (axisMatching setting) := by
  fin_cases setting <;> decide

/-- The two Pauli letters attached to a dimer. `none` encodes the identity. -/
abbrev DimerLetters := Option (Fin 3) × Option (Fin 3)

/-- The identity is visible in every setting, both nonidentity letters are
visible when matched, and a single nonidentity letter is never visible. -/
def hit (setting : Fin 6) : DimerLetters → ℝ
  | (none, none) => 1
  | (some a, some b) => if axisMatching setting a = b then 1 else 0
  | _ => 0

/-- Uniform average of the hit indicator on a dimer. -/
noncomputable def hitMass (letters : DimerLetters) : ℝ :=
  ∑ s : Fin 6, hit s letters / 6

/-- The single-dimer hit masses in Eq. (8), in the finite axis setting model. -/
theorem dimer_hit_mass (left right : Option (Fin 3)) :
    hitMass (left, right) =
      match left, right with
      | none, none => 1
      | some _, some _ => 1 / 3
      | _, _ => 0 := by
  rcases left with _ | a <;> rcases right with _ | b
  · norm_num [hitMass, hit, Fin.sum_univ_succ]
  · norm_num [hitMass, hit, Fin.sum_univ_succ]
  · norm_num [hitMass, hit, Fin.sum_univ_succ]
  · fin_cases a <;> fin_cases b <;> norm_num [hitMass, hit, axisMatching, Fin.sum_univ_succ]

/-- Independent relative settings across the fixed dimers have a hit exactly
when every dimer is hit. The displayed expression is the uniform average
formed directly from the full setting record. -/
noncomputable def coveringHitMass {m : ℕ} (letters : Fin m → DimerLetters) : ℝ :=
  ∑ settings : Fin m → Fin 6, ∏ i : Fin m, hit (settings i) (letters i) / 6

/-- The whole-covering average factors into the dimer averages. -/
theorem covering_hit_mass_factorization {m : ℕ} (letters : Fin m → DimerLetters) :
    coveringHitMass letters = ∏ i, hitMass (letters i) := by
  exact (Fintype.prod_sum (fun i : Fin m => fun s : Fin 6 => hit s (letters i) / 6)).symm

/-- A Pauli word with a lone nonidentity on any dimer is missed at every full
setting and has zero hit mass. -/
theorem covering_hit_mass_eq_zero {m : ℕ} (letters : Fin m → DimerLetters)
    (i : Fin m) (h : (letters i).1.isSome ≠ (letters i).2.isSome) :
    coveringHitMass letters = 0 := by
  rw [covering_hit_mass_factorization]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  generalize letters i = pair at h ⊢
  obtain ⟨left, right⟩ := pair
  cases left <;> cases right
  · exact (h rfl).elim
  · exact dimer_hit_mass _ _
  · exact dimer_hit_mass _ _
  · exact (h rfl).elim

/-- A compatible word supported on both sites of exactly `q` dimers
has hit mass `(1 / 3) ^ q`. Each such dimer contributes two sites to the
source's Pauli weight, so `q = k / 2`. -/
theorem compatible_covering_hit_mass {m : ℕ} (letters : Fin m → DimerLetters)
    (h : ∀ i, (letters i).1.isSome = (letters i).2.isSome) :
    coveringHitMass letters =
      (1 / 3 : ℝ) ^ (Finset.univ.filter fun i => (letters i).1.isSome).card := by
  have localMass (i : Fin m) :
      hitMass (letters i) = if (letters i).1.isSome then (1 / 3 : ℝ) else 1 := by
    have hi := h i
    generalize letters i = pair at hi ⊢
    obtain ⟨left, right⟩ := pair
    cases left <;> cases right <;> simp_all [dimer_hit_mass]
  rw [covering_hit_mass_factorization]
  simp_rw [localMass]
  rw [← Finset.prod_filter, Finset.prod_const]

/-- The compatible alphabet at a dimer consists of the double identity
and the nine ordered pairs of nonidentity axes. -/
abbrev CompatibleLetters := Option (Fin 3 × Fin 3)

/-- The compatible Pauli letters on `m` fixed dimers have cardinality
`10 ^ m`, including the empty covering. -/
theorem compatible_word_count (m : ℕ) : Fintype.card (Fin m → CompatibleLetters) = 10 ^ m := by
  simp [Fintype.card_pi]

/-- For a standard Bell setting, the sign observable for axis `p` comes from
the recorded CNOT/Hadamard outputs. The operator is evaluated on the two
sites themselves, so this equality does not require two copies of any state. -/
theorem canonical_dimer_pullback (p : Pauli1) (x y : Bool × Bool) :
    ((∑ z, homBell z x * Qatlib.Papers.ExpLearnHuang21.bellPauliSign p z * homBell z y : ℝ) : ℂ) =
      pauli1Matrix p (boolEquivFin2 x.1) (boolEquivFin2 y.1) *
      pauli1Matrix p (boolEquivFin2 x.2) (boolEquivFin2 y.2) :=
  Qatlib.Papers.ExpLearnHuang21.bell_sign_pullback p x y

/-- For half-density support, the two dimer eigenvalue factors give the
reciprocal eighth power of the risk ratio relative to Pauli readout. For
the entangled interior, this product is strictly below one, ruling out the
claimed strict advantage at equality in the density threshold. -/
theorem half_density_comparison (b : ℝ) (hb : 0 < b) (h₁ : b < 1) :
    0 < (3 - 2 * b) * b ^ 2 ∧ (3 - 2 * b) * b ^ 2 < 1 := by
  constructor
  · have hpos : 0 < 3 - 2 * b := by linarith
    positivity
  · have hgap : 0 < (1 - b) ^ 2 * (1 + 2 * b) := by
      have hp : 0 < 1 - b := sub_pos.mpr h₁
      positivity
    have heq : 1 - (3 - 2 * b) * b ^ 2 = (1 - b) ^ 2 * (1 + 2 * b) := by ring
    linarith

/-- At density one half and segment length eight, Eq. (16) has exponents
one and two. Its value strictly exceeds the Pauli value `3 ^ 4 = 81`
for every entangled interior setting. -/
theorem half_density_eight_site_no_gain (b : ℝ) (hb : 0 < b) (h₁ : b < 1) :
    (81 : ℝ) < (((3 - 2 * b) / 9) * (b / 3) ^ 2)⁻¹ := by
  have hpos : 0 < 3 - 2 * b := by linarith
  have hden : 0 < ((3 - 2 * b) / 9) * (b / 3) ^ 2 := by positivity
  rw [← one_div]
  apply (lt_div_iff₀ hden).mpr
  calc
    81 * (((3 - 2 * b) / 9) * (b / 3) ^ 2) = (3 - 2 * b) * b ^ 2 := by ring
    _ < 1 := (half_density_comparison b hb h₁).2

end Qatlib.Papers.LocalBellSh24.DimerHits
