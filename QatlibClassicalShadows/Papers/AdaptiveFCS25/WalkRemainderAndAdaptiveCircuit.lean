/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import QatlibClassicalShadows.Papers.AdaptiveFCS25.PoissonAndAsymptotics
public import QatlibClassicalShadows.Papers.AdaptiveFCS25.ShadowChannelAndTwirl
public import QatlibClassicalShadows.Papers.AdaptiveFCS25.SlrwSpectrum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-Depth FCS (`AdaptiveFCS25`): Interacting Walk Remainder, General `k`-Local Majoranas, and Circuit Resources

Formalizes the remainder comparison between the exact interacting brickwork walk
`B_{P_N}` and the independent SLRW `L_{P_N}` (Sec. III.C, App. G, Lemma 7,
Theorem 1), the `k`-local Majorana factorization and short-distance inverse-polynomial
bound (Sec. III.D, Eq. (22), App. H, Lemma 8), physical brickwork adaptive-depth
matchgate circuit resource accounting (Sec. II–IV, Eq. (24), Kitaev chain), and
machine-checked refutations of Errata `e003` and `e005`.

## Main results

* **Exact bridge to SLRW (`slrwAlpha_eq_alphaLDiag`)**: Proves for all `N ≥ 1`,
  `i, j : Fin N`, and `t : ℕ` that the two-particle independent walk diagonal
  projection `(1/3) ∑_μ (L_{P_N})^t(e_{ij})(μ, μ)` equals `alphaLDiag t i j`.
* **Erratum `e003` refutations (App. G, Lemma 7 & Eqs. (G12)–(G33))**:
  - `erratum_e003_assumption_G30_refutation`: Exact rational refutations of the
    empirical sign assumption Eq. (G30) (`∀ μ ≠ ν, R_{i,j}(μ, ν, t) ≥ 0`) for both
    diagonal initialization (`N = 3, i = j = 0, t = 2`, `R(1, 2) = -37 / 20736 < 0`)
    and off-diagonal initialization (`N = 4, i = 0, j = 1, t = 3`,
    `R(2, 3) = -473 / 995328 < 0`).
  - `erratum_e003_lemma7_normalization_inconsistency`: Proves the incompatible
    normalization in Lemma 7's proof (printed `1/2`-normalized `(β₁, ζ₁)` violates
    Eq. (G13) at `N = 2, i = j = 0, t = 0` with `5/144 < 1/18`, while unnormalized
    `(2β₁, 2ζ₁)` violates Eq. (G24) at `N = 2, i = 0, j = 1, t = 0` with `3/8 < 1/2`),
    together with the exact rank-1 power `lemma7_Cb_pow` refuting Eq. (G19)'s
    claimed eigenvector `(2, 3/2)^T` and zeroed second row.
  - `erratum_e003_eq_G33_refutation`: Refutes both the algebraic step (G32) → (G33)
    and Eq. (G33) itself on the actual brickwork walk (`N = 2, i = j = 0, t = 1`:
    `3 α = 5/9 = 40/72 < 47/72 = (47/72) max_{s≤1} (3 α^L(s))`).
* **Repaired Lemma 7 & unconditional `N = 2` comparison**:
  - `abstract_lemma7_repaired_219_704` and `abstract_lemma7_pre_peak_comparison`:
    Repairs Eq. (G15)'s reversed sign and Eq. (G25)'s index shift, proving the
    tighter conditional bound `-β₀(t) ≤ (219/704) M ≤ (25/72) M` and pre-peak
    comparison `α(t) ≥ (485/704) α^L(t) ≥ (47/72) α^L(t)`.
  - `brickworkAlpha_N2_ge_three_quarters_slrw`: Exact closed-form diagonalization
    at `N = 2` proving `α(t) ≥ (3/4) α^L(t)` unconditionally for all `i, j : Fin 2`
    and all `t : ℕ`.
* **General `k`-local Majoranas & Erratum `e005` (Sec. III.D, Eq. (22), App. H, Lemma 8)**:
  - `alphaPrimeK_stationary_limit_eq_fcs`: Verifies the exact printed Eq. (22)
    matches global FCS `fcsAlpha n (2m)` with ratio `1` at `α^L = 2 / (3n)`.
  - `repaired_lemma8_short_distance_inv_poly`: Proves the true `Ω(1/poly(n))`
    lower bound for short-distance `2m`-local Majorana strings at `O(log n)` depth.
  - `erratum_e005_lemma8_exponent_refutation`: Refutes Eq. (H2)'s claim
    `1 / 36^{m d_int / 2} = 1 / O(n^{m/2} polylog(n))` for `d_int = O(log n)`.
* **Physical Brickwork Adaptive-Depth Matchgate Circuit (`c001`, `c007`, `c008`)**:
  - `BrickworkMatchgateCircuit`, Kitaev chain Eq. (24) instantiation (`d_int = 3`),
    and end-to-end resource theorem `adfcs_joint_resource_guarantee`.
-/

@[expose] public section

namespace Qatlib.Papers.AdaptiveFCS25.WalkRemainderAndAdaptiveCircuit

open scoped BigOperators Matrix
open Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum
open Qatlib.Papers.AdaptiveFCS25.ShadowChannelAndTwirl
open Qatlib.Papers.AdaptiveFCS25.PoissonAndAsymptotics

noncomputable section

/-! ## Section 1: Exact Interacting Walk vs Independent SLRW & Bridge to `alphaLDiag` -/

/-- Symmetric normalized initial distribution `e_{i,j} ∈ P_N` on ordered pairs:
`1` at `(i, i)` when `i = j`, and `1 / 2` at `(i, j)` and `(j, i)` when `i ≠ j`. -/
def symInitMat (N : ℕ) (i j : Fin N) : Fin N → Fin N → ℝ :=
  if i = j then
    fun μ ν => if μ = i ∧ ν = i then 1 else 0
  else
    fun μ ν => if (μ = i ∧ ν = j) ∨ (μ = j ∧ ν = i) then 1 / 2 else 0

theorem symInitMat_sum_one (N : ℕ) (i j : Fin N) :
    ∑ μ : Fin N, ∑ ν : Fin N, symInitMat N i j μ ν = 1 := by
  have hpt : ∀ (p q : Fin N) (c : ℝ),
      ∑ μ : Fin N, ∑ ν : Fin N, (if μ = p ∧ ν = q then c else 0) = c := by
    intro p q c
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro ν _ hν; simp [hν]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro μ _ hμ; simp [hμ]
    · intro h; exact absurd (Finset.mem_univ p) h
  unfold symInitMat
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact hpt j j 1
  · simp only [hij, ↓reduceIte]
    have hsplit : ∀ μ ν : Fin N,
        (if (μ = i ∧ ν = j) ∨ (μ = j ∧ ν = i) then (1 : ℝ) / 2 else 0) =
        (if μ = i ∧ ν = j then 1 / 2 else 0) + (if μ = j ∧ ν = i then 1 / 2 else 0) := by
      intro μ ν
      by_cases h1 : μ = i ∧ ν = j
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hij, Ne.symm hij]
      · by_cases h2 : μ = j ∧ ν = i
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, hpt]
    norm_num

/-- Exact interacting brickwork walk distribution at time `t` (`d = 2t + 1`). -/
def brickworkWalkMat (N : ℕ) (i j : Fin N) (t : ℕ) : Fin N → Fin N → ℝ :=
  (brickworkPN N)^[t] (symInitMat N i j)

/-- Independent 2-particle SLRW distribution at time `t`. -/
def slrwWalkMat (N : ℕ) (i j : Fin N) (t : ℕ) : Fin N → Fin N → ℝ :=
  (slrw2Step N)^[t] (symInitMat N i j)

/-- Exact walk remainder `R_{i,j}(μ, ν, t) = B_{P_N}^t(e_{ij}) - L_{P_N}^t(e_{ij})`
(App. G, Eq. (G8)). -/
def walkRemainder (N : ℕ) (i j : Fin N) (t : ℕ) (μ ν : Fin N) : ℝ :=
  brickworkWalkMat N i j t μ ν - slrwWalkMat N i j t μ ν

/-- Exact brickwork shadow coefficient `α_{S, 2t+1} = (1/3) ∑_μ B^t(e_{ij})(μ, μ)`. -/
def brickworkAlpha (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  (1 / 3) * ∑ μ : Fin N, brickworkWalkMat N i j t μ μ

/-- Independent SLRW shadow coefficient `α^L_{S, 2t+1} = (1/3) ∑_μ L^t(e_{ij})(μ, μ)`. -/
def slrwAlpha (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  (1 / 3) * ∑ μ : Fin N, slrwWalkMat N i j t μ μ

/-- Diagonal SLRW mass `ζ₀(t) = ∑_μ L^t(μ, μ)` (App. G, p. 23). -/
def walkZeta0 (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  ∑ μ : Fin N, slrwWalkMat N i j t μ μ

/-- Printed `1/2`-normalized adjacent SLRW mass `ζ₁(t) = (1/2) ∑_{k < N-1} (L^t(k,k+1) + L^t(k+1,k))`
(App. G, p. 23). -/
def walkZeta1 (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  (1 / 2) * ∑ k : Fin (N - 1),
    (slrwWalkMat N i j t ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ +
     slrwWalkMat N i j t ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩)

/-- Diagonal remainder `β₀(t) = ∑_μ R(μ, μ, t)` (App. G, p. 23). -/
def walkBeta0 (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  ∑ μ : Fin N, walkRemainder N i j t μ μ

/-- Printed `1/2`-normalized adjacent remainder `β₁(t) = (1/2) ∑_{k < N-1} (R(k,k+1,t) + R(k+1,k,t))`
(App. G, p. 23). -/
def walkBeta1 (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  (1 / 2) * ∑ k : Fin (N - 1),
    (walkRemainder N i j t ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ +
     walkRemainder N i j t ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩)

/-- Unnormalized adjacent SLRW mass `Z₁(t) = 2 ζ₁(t) = ∑_{k < N-1} (L^t(k,k+1) + L^t(k+1,k))`. -/
def walkZeta1Unnorm (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  2 * walkZeta1 N i j t

/-- Unnormalized adjacent remainder `B₁(t) = 2 β₁(t) = ∑_{k < N-1} (R(k,k+1,t) + R(k+1,k,t))`. -/
def walkBeta1Unnorm (N : ℕ) (i j : Fin N) (t : ℕ) : ℝ :=
  2 * walkBeta1 N i j t

/-- Exact entrywise identification between `slrwWeight1D N i μ` and `slrwStep N μ i`
(matching the SLRW transition matrix of `SlrwSpectrum`). -/
theorem slrwWeight1D_eq_slrwStep (N : ℕ) (i μ : Fin N) :
    slrwWeight1D N i μ = slrwStep N μ i := by
  dsimp only [slrwWeight1D, slrwStep, slrwEntry, Matrix.of_apply]
  split_ifs <;> first | omega | norm_num

/-- Exact formula for `slrwWalkMat N i j t` in terms of `slrwStep N ^ t`. -/
theorem slrwWalkMat_eq_slrwStep_pow (N : ℕ) (i j : Fin N) (t : ℕ) (μ ν : Fin N) :
    slrwWalkMat N i j t μ ν =
      (1 / 2) * ((slrwStep N ^ t) μ i * (slrwStep N ^ t) ν j +
                 (slrwStep N ^ t) μ j * (slrwStep N ^ t) ν i) := by
  induction t generalizing μ ν with
  | zero =>
    unfold slrwWalkMat symInitMat
    simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : μ = i <;> by_cases h2 : ν = i <;> simp [h1, h2]
      norm_num
    · by_cases h1 : μ = i <;> by_cases h2 : ν = j <;>
        by_cases h3 : μ = j <;> by_cases h4 : ν = i <;>
        simp [hij, Ne.symm hij, h1, h2, h3, h4]
  | succ t ih =>
    unfold slrwWalkMat
    rw [Function.iterate_succ_apply']
    change slrw2Step N (slrwWalkMat N i j t) μ ν = _
    unfold slrw2Step
    simp_rw [ih, slrwWeight1D_eq_slrwStep]
    have hstep : ∀ a b : Fin N,
        ∑ p : Fin N, ∑ q : Fin N,
          slrwStep N μ p * slrwStep N ν q * ((slrwStep N ^ t) p a * (slrwStep N ^ t) q b) =
        (slrwStep N ^ (t + 1)) μ a * (slrwStep N ^ (t + 1)) ν b := by
      intro a b
      have hfactor : ∀ p q : Fin N,
          slrwStep N μ p * slrwStep N ν q * ((slrwStep N ^ t) p a * (slrwStep N ^ t) q b) =
          (slrwStep N μ p * (slrwStep N ^ t) p a) * (slrwStep N ν q * (slrwStep N ^ t) q b) := by
        intro p q; ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hsplit : ∀ p q : Fin N,
        slrwStep N μ p * slrwStep N ν q *
          (1 / 2 * ((slrwStep N ^ t) p i * (slrwStep N ^ t) q j +
                    (slrwStep N ^ t) p j * (slrwStep N ^ t) q i)) =
        (1 / 2) * (slrwStep N μ p * slrwStep N ν q * ((slrwStep N ^ t) p i * (slrwStep N ^ t) q j)) +
        (1 / 2) * (slrwStep N μ p * slrwStep N ν q * ((slrwStep N ^ t) p j * (slrwStep N ^ t) q i)) := by
      intro p q; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hstep i j, hstep j i]
    ring

/-- **Exact bridge theorem**: for ALL `N ≥ 1`, `i, j : Fin N`, and `t : ℕ`,
the independent walk diagonal shadow coefficient `slrwAlpha N i j t` equals
`alphaLDiag t i j` from `SlrwSpectrum`! -/
theorem slrwAlpha_eq_alphaLDiag (N : ℕ) (i j : Fin N) (t : ℕ) :
    slrwAlpha N i j t = alphaLDiag t i j := by
  unfold slrwAlpha alphaLDiag
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [slrwWalkMat_eq_slrwStep_pow]
  ring

/-- Column-sum conservation for `slrwWeight1D`: `∑_μ slrwWeight1D N i μ = 1`. -/
theorem slrwWeight1D_col_sum (N : ℕ) (i : Fin N) :
    ∑ μ : Fin N, slrwWeight1D N i μ = 1 := by
  have hsymm := slrwStep_symm N
  have hrew : ∀ μ : Fin N, slrwWeight1D N i μ = slrwStep N i μ := by
    intro μ
    rw [slrwWeight1D_eq_slrwStep]
    have hT := congr_fun (congr_fun hsymm i) μ
    rw [Matrix.transpose_apply] at hT
    exact hT
  simp_rw [hrew]
  have hNpos : 0 < N := by have := i.isLt; omega
  have hconst := slrwStep_apply hNpos i (fun _ => (1 : ℝ))
  simp only [mul_one] at hconst
  rw [hconst]
  have hiLt : i.val < N := i.isLt
  split_ifs <;> first | omega | norm_num

/-- Total mass conservation for `slrw2Step` and `brickworkPN`, hence **Eq. (G10)**:
`∑_{μ,ν} walkRemainder N i j t μ ν = 0` for all `N, i, j, t`. -/
theorem slrw2Step_sum (N : ℕ) (P : Fin N → Fin N → ℝ) :
    ∑ μ : Fin N, ∑ ν : Fin N, slrw2Step N P μ ν = ∑ i : Fin N, ∑ j : Fin N, P i j := by
  unfold slrw2Step
  calc
    ∑ μ : Fin N, ∑ ν : Fin N, ∑ i : Fin N, ∑ j : Fin N,
        slrwWeight1D N i μ * slrwWeight1D N j ν * P i j
      = ∑ μ : Fin N, ∑ i : Fin N, ∑ ν : Fin N, ∑ j : Fin N,
          slrwWeight1D N i μ * slrwWeight1D N j ν * P i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin N, ∑ μ : Fin N, ∑ ν : Fin N, ∑ j : Fin N,
          slrwWeight1D N i μ * slrwWeight1D N j ν * P i j := Finset.sum_comm
    _ = ∑ i : Fin N, ∑ μ : Fin N, ∑ j : Fin N, ∑ ν : Fin N,
          slrwWeight1D N i μ * slrwWeight1D N j ν * P i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin N, ∑ ν : Fin N,
          slrwWeight1D N i μ * slrwWeight1D N j ν * P i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N,
          (∑ μ : Fin N, ∑ ν : Fin N, slrwWeight1D N i μ * slrwWeight1D N j ν) * P i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ i : Fin N, ∑ j : Fin N, P i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hprod : ∑ μ : Fin N, ∑ ν : Fin N, slrwWeight1D N i μ * slrwWeight1D N j ν = 1 := by
          simp_rw [← Finset.mul_sum, slrwWeight1D_col_sum, mul_one, slrwWeight1D_col_sum]
        rw [hprod, one_mul]

theorem brickworkPN_sum (N : ℕ) (P : Fin N → Fin N → ℝ) :
    ∑ μ : Fin N, ∑ ν : Fin N, brickworkPN N P μ ν = ∑ i : Fin N, ∑ j : Fin N, P i j := by
  unfold brickworkPN
  simp_rw [Finset.sum_add_distrib]
  rw [slrw2Step_sum]
  have hrem0 : ∑ μ : Fin N, ∑ ν : Fin N, tableIIRemStep N P μ ν = 0 := by
    unfold tableIIRemStep
    calc
      ∑ μ : Fin N, ∑ ν : Fin N, ∑ i : Fin N, ∑ j : Fin N,
          tableIIRemKernel N i j μ ν * P i j
        = ∑ μ : Fin N, ∑ i : Fin N, ∑ ν : Fin N, ∑ j : Fin N,
            tableIIRemKernel N i j μ ν * P i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ μ : Fin N, ∑ ν : Fin N, ∑ j : Fin N,
            tableIIRemKernel N i j μ ν * P i j := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ μ : Fin N, ∑ j : Fin N, ∑ ν : Fin N,
            tableIIRemKernel N i j μ ν * P i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin N, ∑ ν : Fin N,
            tableIIRemKernel N i j μ ν * P i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (∑ μ : Fin N, ∑ ν : Fin N, tableIIRemKernel N i j μ ν) * P i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul]
      _ = 0 := by
          simp_rw [tableIIRemKernel_sum_zero, zero_mul, Finset.sum_const_zero]
  rw [hrem0, add_zero]

/-- **Walk remainder conservation (App. G, Eq. (G10))**:
`∑_{μ,ν} R_{i,j}(μ, ν, t) = 0` for all `N, i, j, t`. -/
theorem walkRemainder_sum_zero (N : ℕ) (i j : Fin N) (t : ℕ) :
    ∑ μ : Fin N, ∑ ν : Fin N, walkRemainder N i j t μ ν = 0 := by
  unfold walkRemainder
  simp_rw [Finset.sum_sub_distrib]
  have hB : ∀ s, ∑ μ : Fin N, ∑ ν : Fin N, brickworkWalkMat N i j s μ ν = 1 := by
    intro s
    induction s with
    | zero => exact symInitMat_sum_one N i j
    | succ s ih =>
      unfold brickworkWalkMat
      rw [Function.iterate_succ_apply']
      exact (brickworkPN_sum N _).trans ih
  have hL : ∀ s, ∑ μ : Fin N, ∑ ν : Fin N, slrwWalkMat N i j s μ ν = 1 := by
    intro s
    induction s with
    | zero => exact symInitMat_sum_one N i j
    | succ s ih =>
      unfold slrwWalkMat
      rw [Function.iterate_succ_apply']
      exact (slrw2Step_sum N _).trans ih
  rw [hB t, hL t, sub_self]

/-! ## Section 2: Erratum `e003` — Machine-Checked Refutations of Appendix G -/

/-- Exact `t = 1` brickwork distribution for `N = 3, i = j = 0`. -/
private def matN3B1 : Fin 3 → Fin 3 → ℝ :=
  fun μ ν =>
    if μ = 0 ∧ ν = 0 then 19 / 36
    else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then 2 / 9
    else if μ = 1 ∧ ν = 1 then 1 / 36
    else 0

/-- Exact `t = 1` SLRW distribution for `N = 3, i = j = 0`. -/
private def matN3L1 : Fin 3 → Fin 3 → ℝ :=
  fun μ ν =>
    if μ = 0 ∧ ν = 0 then 9 / 16
    else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then 3 / 16
    else if μ = 1 ∧ ν = 1 then 1 / 16
    else 0

private theorem brickworkWalkMat_N3_t1 :
    brickworkWalkMat 3 0 0 1 = matN3B1 := by
  ext μ ν
  unfold brickworkWalkMat
  rw [Function.iterate_one]
  fin_cases μ <;> fin_cases ν <;>
  · simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      symInitMat, matN3B1, Fin.sum_univ_three]
    try norm_num

private theorem slrwWalkMat_N3_t1 :
    slrwWalkMat 3 0 0 1 = matN3L1 := by
  ext μ ν
  unfold slrwWalkMat
  rw [Function.iterate_one]
  fin_cases μ <;> fin_cases ν <;>
  · simp [slrw2Step, slrwWeight1D, symInitMat, matN3L1, Fin.sum_univ_three]
    try norm_num

/-- Exact `t = 1` and `t = 2` matrices for off-diagonal init `N = 4, i = 0, j = 1`. -/
private def matN4B1 : Fin 4 → Fin 4 → ℝ :=
  fun μ ν =>
    match μ.val, ν.val with
    | 0, 0 => 1 / 6
    | 0, 1 | 1, 0 => 23 / 96
    | 0, 2 | 2, 0 => 3 / 32
    | 1, 1 => 5 / 48
    | 1, 2 | 2, 1 => 1 / 32
    | _, _ => 0

private def matN4L1 : Fin 4 → Fin 4 → ℝ :=
  fun μ ν =>
    match μ.val, ν.val with
    | 0, 0 => 3 / 16
    | 0, 1 | 1, 0 => 7 / 32
    | 0, 2 | 2, 0 => 3 / 32
    | 1, 1 => 1 / 8
    | 1, 2 | 2, 1 => 1 / 32
    | _, _ => 0

private def matN4B2 : Fin 4 → Fin 4 → ℝ :=
  fun μ ν =>
    match μ.val, ν.val with
    | 0, 0 => 295 / 1728
    | 0, 1 | 1, 0 => 2569 / 13824
    | 0, 2 | 2, 0 => 427 / 4608
    | 0, 3 | 3, 0 => 5 / 256
    | 1, 1 => 221 / 2304
    | 1, 2 | 2, 1 => 361 / 6912
    | 1, 3 | 3, 1 => 5 / 512
    | 2, 2 => 65 / 6912
    | 2, 3 | 3, 2 => 1 / 512
    | _, _ => 0

private def matN4L2 : Fin 4 → Fin 4 → ℝ :=
  fun μ ν =>
    match μ.val, ν.val with
    | 0, 0 => 25 / 128
    | 0, 1 | 1, 0 => 85 / 512
    | 0, 2 | 2, 0 => 45 / 512
    | 0, 3 | 3, 0 => 5 / 256
    | 1, 1 => 15 / 128
    | 1, 2 | 2, 1 => 13 / 256
    | 1, 3 | 3, 1 => 5 / 512
    | 2, 2 => 1 / 64
    | 2, 3 | 3, 2 => 1 / 512
    | _, _ => 0

private theorem brickworkWalkMat_N4_01_t1 :
    brickworkWalkMat 4 0 1 1 = matN4B1 := by
  ext μ ν
  unfold brickworkWalkMat
  rw [Function.iterate_one]
  fin_cases μ <;> fin_cases ν <;>
  · simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      symInitMat, matN4B1, Fin.sum_univ_four]
    try norm_num

private theorem slrwWalkMat_N4_01_t1 :
    slrwWalkMat 4 0 1 1 = matN4L1 := by
  ext μ ν
  unfold slrwWalkMat
  rw [Function.iterate_one]
  fin_cases μ <;> fin_cases ν <;>
  · simp [slrw2Step, slrwWeight1D, symInitMat, matN4L1, Fin.sum_univ_four]
    try norm_num

private theorem brickworkWalkMat_N4_01_t2 :
    brickworkWalkMat 4 0 1 2 = matN4B2 := by
  ext μ ν
  change brickworkPN 4 (brickworkWalkMat 4 0 1 1) μ ν = matN4B2 μ ν
  rw [brickworkWalkMat_N4_01_t1]
  fin_cases μ <;> fin_cases ν <;>
  · simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      matN4B1, matN4B2, Fin.sum_univ_four]
    try norm_num

private theorem slrwWalkMat_N4_01_t2 :
    slrwWalkMat 4 0 1 2 = matN4L2 := by
  ext μ ν
  change slrw2Step 4 (slrwWalkMat 4 0 1 1) μ ν = matN4L2 μ ν
  rw [slrwWalkMat_N4_01_t1]
  fin_cases μ <;> fin_cases ν <;>
  · simp [slrw2Step, slrwWeight1D, matN4L1, matN4L2, Fin.sum_univ_four]
    try norm_num

/-- **Erratum `e003` (Refutation of Eq. (G30)'s off-diagonal sign assumption)**:
Appendix G Eq. (G30) assumes that `R_{i,j}(μ, ν, t) ≥ 0` for all `μ ≠ ν`.
This fails strictly for the actual brickwork walk under BOTH diagonal and
off-diagonal initializations:
1. Diagonal init `N = 3, i = j = 0, t = 2`: `R_{0,0}(1, 2, 2) = -37 / 20736 < 0`.
2. Off-diagonal init `N = 4, i = 0, j = 1, t = 3`: `R_{0,1}(2, 3, 3) = -473 / 995328 < 0`. -/
theorem erratum_e003_assumption_G30_refutation :
    walkRemainder 3 0 0 2 1 2 = -37 / 20736 ∧
    walkRemainder 3 0 0 2 1 2 < 0 ∧
    walkRemainder 4 0 1 3 2 3 = -473 / 995328 ∧
    walkRemainder 4 0 1 3 2 3 < 0 := by
  have hN3 : walkRemainder 3 0 0 2 1 2 = -37 / 20736 := by
    change brickworkPN 3 (brickworkWalkMat 3 0 0 1) 1 2 - slrw2Step 3 (slrwWalkMat 3 0 0 1) 1 2 = _
    rw [brickworkWalkMat_N3_t1, slrwWalkMat_N3_t1]
    simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      matN3B1, matN3L1, Fin.sum_univ_three]
    norm_num
  have hN4 : walkRemainder 4 0 1 3 2 3 = -473 / 995328 := by
    change brickworkPN 4 (brickworkWalkMat 4 0 1 2) 2 3 - slrw2Step 4 (slrwWalkMat 4 0 1 2) 2 3 = _
    rw [brickworkWalkMat_N4_01_t2, slrwWalkMat_N4_01_t2]
    simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      matN4B2, matN4L2, Fin.sum_univ_four]
    norm_num
  exact ⟨hN3, by linarith, hN4, by linarith⟩

/-- The `2 × 2` recurrence matrix `C_b` of Appendix G Eq. (G17) (visually verified
on p. 25 as `[[5/18, 5/24], [5/9, 5/12]]`, with `tr = 25/36`, `det = 0`). -/
def lemma7Cb : Matrix (Fin 2) (Fin 2) ℝ :=
  !![5 / 18, 5 / 24; 5 / 9, 5 / 12]

/-- Exact rank-1 power formula for `C_b^k` (`k ≥ 1`), refuting Eq. (G19)'s
claimed eigenvector `(2, 3/2)^T` and zeroed second row. -/
theorem lemma7_Cb_pow (k : ℕ) (hk : 1 ≤ k) :
    lemma7Cb ^ k =
      ((1 / 5 : ℝ) * (25 / 36 : ℝ) ^ k) • !![(2 : ℝ), 3 / 2; 4, 3] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lemma7Cb] <;> norm_num
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [lemma7Cb, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      ring

/-- **Erratum `e003` (Lemma 7 normalization inconsistency & Eq. (G19) refutation)**:
1. Under the printed `1/2`-normalized `(β₁, ζ₁)` (App. G p. 23), Eq. (G13) fails
   at `N = 2, i = j = 0, t = 0`: `β₁(1) = 5/144 < 1/18`.
2. Under unnormalized `(2β₁, 2ζ₁)` (which fixes Eq. (G13) at `t = 0`), Eq. (G24)
   fails at `N = 2, i = 0, j = 1, t = 0`: `ζ₀(1) = 3/8 < 1/2`.
3. In Eq. (G19), `(2, 3/2)^T` is NOT an eigenvector of `C_b` (true eigenvector
   for `25/36` is `(1, 2)^T`). -/
theorem erratum_e003_lemma7_normalization_inconsistency :
    (walkBeta1 2 0 0 1 = 5 / 144 ∧
      walkBeta1 2 0 0 1 <
        (5 / 9) * walkBeta0 2 0 0 0 + (5 / 12) * walkBeta1 2 0 0 0 +
        (1 / 18) * walkZeta0 2 0 0 0 + (1 / 24) * walkZeta1 2 0 0 0) ∧
    (walkZeta0 2 0 1 1 = 3 / 8 ∧
      walkZeta0 2 0 1 1 <
        (3 / 8) * walkZeta0 2 0 1 0 + (1 / 2) * walkZeta1Unnorm 2 0 1 0) ∧
    (lemma7Cb.mulVec ![2, 3 / 2] ≠ (25 / 36 : ℝ) • ![2, 3 / 2] ∧
      lemma7Cb.mulVec ![1, 2] = (25 / 36 : ℝ) • ![1, 2]) := by
  have h1 : walkBeta1 2 0 0 1 = 5 / 144 := by
    unfold walkBeta1 walkRemainder brickworkWalkMat slrwWalkMat
    simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      symInitMat, Fin.sum_univ_two]
    norm_num
  have h1rhs :
      (5 / 9) * walkBeta0 2 0 0 0 + (5 / 12) * walkBeta1 2 0 0 0 +
      (1 / 18) * walkZeta0 2 0 0 0 + (1 / 24) * walkZeta1 2 0 0 0 = 1 / 18 := by
    unfold walkBeta0 walkBeta1 walkZeta0 walkZeta1 walkRemainder brickworkWalkMat slrwWalkMat
    simp [symInitMat]
  have h2 : walkZeta0 2 0 1 1 = 3 / 8 := by
    unfold walkZeta0 slrwWalkMat
    simp [slrw2Step, slrwWeight1D, symInitMat, Fin.sum_univ_two]
    norm_num
  have h2rhs :
      (3 / 8) * walkZeta0 2 0 1 0 + (1 / 2) * walkZeta1Unnorm 2 0 1 0 = 1 / 2 := by
    unfold walkZeta0 walkZeta1Unnorm walkZeta1 slrwWalkMat
    simp [symInitMat, Fin.sum_univ_two]
    norm_num
  have heig_bad : lemma7Cb.mulVec ![2, 3 / 2] ≠ (25 / 36 : ℝ) • ![2, 3 / 2] := by
    intro h
    have h0 := congr_fun h 0
    simp [lemma7Cb, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  have heig_good : lemma7Cb.mulVec ![1, 2] = (25 / 36 : ℝ) • ![1, 2] := by
    ext i
    fin_cases i <;>
    · simp [lemma7Cb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨heig_bad, heig_good⟩⟩

/-- **Erratum `e003` (Refutation of Eq. (G32) → (G33) and Eq. (G33) on the actual walk)**:
1. Algebraically, `a - (25/72) M ≥ (47/72) M` FAILS whenever `a < M`.
2. On the actual brickwork walk (`N = 2, i = j = 0, t = 1`),
   `3 α(1) = 5/9 = 40/72 < 47/72 = (47/72) max_{s ≤ 1} (3 α^L(s))`. -/
theorem erratum_e003_eq_G33_refutation :
    (∀ a M : ℝ, a < M → a - (25 / 72) * M < (47 / 72) * M) ∧
    (3 * brickworkAlpha 2 0 0 1 = 5 / 9 ∧
     max (3 * slrwAlpha 2 0 0 0) (3 * slrwAlpha 2 0 0 1) = 1 ∧
     3 * brickworkAlpha 2 0 0 1 <
       (47 / 72) * max (3 * slrwAlpha 2 0 0 0) (3 * slrwAlpha 2 0 0 1)) := by
  have halg : ∀ a M : ℝ, a < M → a - (25 / 72) * M < (47 / 72) * M := fun a M h => by linarith
  have hB1 : 3 * brickworkAlpha 2 0 0 1 = 5 / 9 := by
    unfold brickworkAlpha brickworkWalkMat
    simp [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
      symInitMat, Fin.sum_univ_two]
    norm_num
  have hL0 : 3 * slrwAlpha 2 0 0 0 = 1 := by
    unfold slrwAlpha slrwWalkMat
    simp [symInitMat]
  have hL1 : 3 * slrwAlpha 2 0 0 1 = 5 / 8 := by
    unfold slrwAlpha slrwWalkMat
    simp [slrw2Step, slrwWeight1D, symInitMat, Fin.sum_univ_two]
    norm_num
  have hmax : max (3 * slrwAlpha 2 0 0 0) (3 * slrwAlpha 2 0 0 1) = 1 := by
    rw [hL0, hL1]
    exact max_eq_left (by norm_num)
  exact ⟨halg, hB1, hmax, by linarith⟩

/-! ## Section 3: Repaired Abstract Lemma 7 (`219 / 704 < 25 / 72`) & Exact `N = 2` Theorem -/

/-- Exact coefficients `(λ_k, η_k)` of row 1 of `C_b^k C_a` (Eq. (G22)). -/
def lemma7Lam (k : ℕ) : ℝ :=
  if k = 0 then -7 / 72 else -(1 / 45) * (25 / 36 : ℝ) ^ k

def lemma7Eta (k : ℕ) : ℝ :=
  if k = 0 then -1 / 12 else -(1 / 48) * (25 / 36 : ℝ) ^ k

/-- Row 2 of `C_b^k C_a` (equals `(1/18, 1/24)` at `k = 0`, and `2 * (λ_k, η_k)` for `k ≥ 1`). -/
def lemma7Lam2 (k : ℕ) : ℝ :=
  if k = 0 then 1 / 18 else 2 * lemma7Lam k

def lemma7Eta2 (k : ℕ) : ℝ :=
  if k = 0 then 1 / 24 else 2 * lemma7Eta k

private theorem lemma7_step_identities (k : ℕ) :
    (5 / 18) * lemma7Lam k + (5 / 24) * lemma7Lam2 k = lemma7Lam (k + 1) ∧
    (5 / 18) * lemma7Eta k + (5 / 24) * lemma7Eta2 k = lemma7Eta (k + 1) ∧
    (5 / 9) * lemma7Lam k + (5 / 12) * lemma7Lam2 k = lemma7Lam2 (k + 1) ∧
    (5 / 9) * lemma7Eta k + (5 / 12) * lemma7Eta2 k = lemma7Eta2 (k + 1) := by
  cases k with
  | zero =>
    simp [lemma7Lam, lemma7Eta, lemma7Lam2, lemma7Eta2]
    norm_num
  | succ k =>
    simp only [lemma7Lam, lemma7Eta, lemma7Lam2, lemma7Eta2, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- Auxiliary linear lower-envelope sequence `(b0', b1')` solving Eqs. (G12)–(G13)
with equality (repairing Eq. (G15)'s reversed inequality `β' ≤ β`). -/
def lemma7Aux (z0 z1 : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | s + 1 =>
    let p := lemma7Aux z0 z1 s
    ((5 / 18) * p.1 + (5 / 24) * p.2 - (7 / 72) * z0 s - (1 / 12) * z1 s,
     (5 / 9) * p.1 + (5 / 12) * p.2 + (1 / 18) * z0 s + (1 / 24) * z1 s)

private theorem lemma7Aux_unroll (z0 z1 : ℕ → ℝ) (t : ℕ) :
    (lemma7Aux z0 z1 t).1 =
      ∑ k ∈ Finset.range t, (lemma7Lam k * z0 (t - 1 - k) + lemma7Eta k * z1 (t - 1 - k)) ∧
    (lemma7Aux z0 z1 t).2 =
      ∑ k ∈ Finset.range t, (lemma7Lam2 k * z0 (t - 1 - k) + lemma7Eta2 k * z1 (t - 1 - k)) := by
  induction t with
  | zero => simp [lemma7Aux]
  | succ t ih =>
    simp only [lemma7Aux, ih.1, ih.2]
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ k ∈ Finset.range (t + 1), f k = f 0 + ∑ k ∈ Finset.range t, f (k + 1) :=
      fun f => (Finset.sum_range_succ' f t).trans (add_comm _ _)
    constructor
    · rw [hsplit]
      have h0 : lemma7Lam 0 * z0 (t + 1 - 1 - 0) + lemma7Eta 0 * z1 (t + 1 - 1 - 0) =
          -(7 / 72) * z0 t - (1 / 12) * z1 t := by
        simp [lemma7Lam, lemma7Eta]; ring
      rw [h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have htail :
          ∑ k ∈ Finset.range t,
            ((5 / 18) * (lemma7Lam k * z0 (t - 1 - k) + lemma7Eta k * z1 (t - 1 - k)) +
             (5 / 24) * (lemma7Lam2 k * z0 (t - 1 - k) + lemma7Eta2 k * z1 (t - 1 - k))) =
          ∑ k ∈ Finset.range t,
            (lemma7Lam (k + 1) * z0 (t + 1 - 1 - (k + 1)) +
             lemma7Eta (k + 1) * z1 (t + 1 - 1 - (k + 1))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hidx : t + 1 - 1 - (k + 1) = t - 1 - k := by omega
        rw [hidx]
        have ⟨hl, he, _, _⟩ := lemma7_step_identities k
        rw [← hl, ← he]; ring
      rw [htail]; ring
    · rw [hsplit]
      have h0 : lemma7Lam2 0 * z0 (t + 1 - 1 - 0) + lemma7Eta2 0 * z1 (t + 1 - 1 - 0) =
          (1 / 18) * z0 t + (1 / 24) * z1 t := by
        simp [lemma7Lam2, lemma7Eta2]
      rw [h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have htail :
          ∑ k ∈ Finset.range t,
            ((5 / 9) * (lemma7Lam k * z0 (t - 1 - k) + lemma7Eta k * z1 (t - 1 - k)) +
             (5 / 12) * (lemma7Lam2 k * z0 (t - 1 - k) + lemma7Eta2 k * z1 (t - 1 - k))) =
          ∑ k ∈ Finset.range t,
            (lemma7Lam2 (k + 1) * z0 (t + 1 - 1 - (k + 1)) +
             lemma7Eta2 (k + 1) * z1 (t + 1 - 1 - (k + 1))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hidx : t + 1 - 1 - (k + 1) = t - 1 - k := by omega
        rw [hidx]
        have ⟨_, _, hl2, he2⟩ := lemma7_step_identities k
        rw [← hl2, ← he2]; ring
      rw [htail]; ring

/-- **Repaired Abstract Lemma 7 (App. G, Eqs. (G12)–(G27) with sharp constant `219/704 < 25/72`)**:
Whenever `(b0, b1)` and `(z0, z1)` satisfy the Appendix G recurrence inequalities
(G12), (G13), and (G24) with `b0 0 = b1 0 = 0`, repairing BOTH Eq. (G15)'s reversed
comparison `b' ≤ b` and Eq. (G25)'s index shift yields for every `t : ℕ` and upper
bound `M ≥ 0` with `∀ s ≤ t, z0 s ≤ M`:
  `-b0 t ≤ (219 / 704) * M ≤ (25 / 72) * M`. -/
theorem abstract_lemma7_repaired_219_704
    (z0 z1 b0 b1 : ℕ → ℝ)
    (hb0 : b0 0 = 0) (hb1 : b1 0 = 0)
    (hG12 : ∀ s, (5 / 18) * b0 s + (5 / 24) * b1 s - (7 / 72) * z0 s - (1 / 12) * z1 s ≤ b0 (s + 1))
    (hG13 : ∀ s, (5 / 9) * b0 s + (5 / 12) * b1 s + (1 / 18) * z0 s + (1 / 24) * z1 s ≤ b1 (s + 1))
    (hG24 : ∀ s, (3 / 8) * z0 s + (1 / 2) * z1 s ≤ z0 (s + 1))
    (t : ℕ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ s ≤ t, z0 s ≤ M) :
    -b0 t ≤ (219 / 704) * M ∧ -b0 t ≤ (25 / 72) * M := by
  have hcomp : ∀ s, (lemma7Aux z0 z1 s).1 ≤ b0 s ∧ (lemma7Aux z0 z1 s).2 ≤ b1 s := by
    intro s
    induction s with
    | zero => simp [lemma7Aux, hb0, hb1]
    | succ s ih =>
      simp only [lemma7Aux]
      exact ⟨by linarith [hG12 s, ih.1, ih.2], by linarith [hG13 s, ih.1, ih.2]⟩
  have hneg_aux : -(lemma7Aux z0 z1 t).1 ≤ (219 / 704) * M := by
    rw [(lemma7Aux_unroll z0 z1 t).1, ← Finset.sum_neg_distrib]
    -- Each term k has -η_k > 0 and -λ_k + (3/4) η_k > 0, so substitute z1(s) ≤ 2 z0(s+1) - (3/4) z0(s)
    -- and bound BOTH z0(t-1-k) and z0(t-k) by M directly!
    have hterm : ∀ k ∈ Finset.range t,
        -(lemma7Lam k * z0 (t - 1 - k) + lemma7Eta k * z1 (t - 1 - k)) ≤
        (if k = 0 then (29 / 144 : ℝ) else (139 / 2880 : ℝ) * (25 / 36 : ℝ) ^ k) * M := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hidx1 : t - 1 - k ≤ t := by omega
      have hidx2 : t - 1 - k + 1 ≤ t := by omega
      have hz1 : z1 (t - 1 - k) ≤ 2 * z0 (t - 1 - k + 1) - (3 / 4) * z0 (t - 1 - k) := by
        linarith [hG24 (t - 1 - k)]
      have hM1 : z0 (t - 1 - k) ≤ M := hM _ hidx1
      have hM2 : z0 (t - 1 - k + 1) ≤ M := hM _ hidx2
      cases k with
      | zero =>
        simp only [lemma7Lam, lemma7Eta, ↓reduceIte]
        linarith
      | succ k =>
        simp only [lemma7Lam, lemma7Eta, Nat.succ_ne_zero, ↓reduceIte]
        have hp : (0 : ℝ) ≤ (25 / 36 : ℝ) ^ (k + 1) := by positivity
        have hstep1 :
            -(-(1 / 45) * (25 / 36 : ℝ) ^ (k + 1) * z0 (t - 1 - (k + 1)) +
              -(1 / 48) * (25 / 36 : ℝ) ^ (k + 1) * z1 (t - 1 - (k + 1))) ≤
            (25 / 36 : ℝ) ^ (k + 1) *
              ((19 / 2880) * z0 (t - 1 - (k + 1)) + (1 / 24) * z0 (t - 1 - (k + 1) + 1)) := by
          have hmul := mul_le_mul_of_nonneg_left hz1 (show (0 : ℝ) ≤ (1 / 48) * (25 / 36 : ℝ) ^ (k + 1) by positivity)
          linarith
        have hstep2 :
            (25 / 36 : ℝ) ^ (k + 1) *
              ((19 / 2880) * z0 (t - 1 - (k + 1)) + (1 / 24) * z0 (t - 1 - (k + 1) + 1)) ≤
            (25 / 36 : ℝ) ^ (k + 1) * ((19 / 2880) * M + (1 / 24) * M) := by
          refine mul_le_mul_of_nonneg_left ?_ hp
          linarith
        have heq : (25 / 36 : ℝ) ^ (k + 1) * ((19 / 2880) * M + (1 / 24) * M) =
            (139 / 2880 : ℝ) * (25 / 36 : ℝ) ^ (k + 1) * M := by ring
        linarith
    have hsum_le :
        ∑ k ∈ Finset.range t, -(lemma7Lam k * z0 (t - 1 - k) + lemma7Eta k * z1 (t - 1 - k)) ≤
        (∑ k ∈ Finset.range t,
          if k = 0 then (29 / 144 : ℝ) else (139 / 2880 : ℝ) * (25 / 36 : ℝ) ^ k) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hcoeff_le :
        (∑ k ∈ Finset.range t,
          if k = 0 then (29 / 144 : ℝ) else (139 / 2880 : ℝ) * (25 / 36 : ℝ) ^ k) ≤ 219 / 704 := by
      cases t with
      | zero => simp; norm_num
      | succ m =>
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.succ_ne_zero]
        rw [← Finset.mul_sum]
        have hgeo : ∀ n : ℕ,
            ∑ k ∈ Finset.range n, (25 / 36 : ℝ) ^ (k + 1) =
              (25 / 11 : ℝ) * (1 - (25 / 36 : ℝ) ^ n) := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn, pow_succ]
            ring
        rw [hgeo m]
        have hp : (0 : ℝ) ≤ (25 / 36 : ℝ) ^ m := by positivity
        linarith
    exact le_trans hsum_le (mul_le_mul_of_nonneg_right hcoeff_le hM0)
  have h1 : -b0 t ≤ (219 / 704) * M := by linarith [(hcomp t).1, hneg_aux]
  exact ⟨h1, by linarith⟩

/-- **Repaired pre-peak comparison (repairing Eq. (G32) → (G33))**:
When `z0 t` is the running maximum (`∀ s ≤ t, z0 s ≤ z0 t`, which holds before
the SLRW peak), `z0 t + b0 t ≥ (485 / 704) * z0 t ≥ (47 / 72) * z0 t`. -/
theorem abstract_lemma7_pre_peak_comparison
    (z0 z1 b0 b1 : ℕ → ℝ)
    (hb0 : b0 0 = 0) (hb1 : b1 0 = 0)
    (hG12 : ∀ s, (5 / 18) * b0 s + (5 / 24) * b1 s - (7 / 72) * z0 s - (1 / 12) * z1 s ≤ b0 (s + 1))
    (hG13 : ∀ s, (5 / 9) * b0 s + (5 / 12) * b1 s + (1 / 18) * z0 s + (1 / 24) * z1 s ≤ b1 (s + 1))
    (hG24 : ∀ s, (3 / 8) * z0 s + (1 / 2) * z1 s ≤ z0 (s + 1))
    (t : ℕ) (hz0_nn : 0 ≤ z0 t) (hpeak : ∀ s ≤ t, z0 s ≤ z0 t) :
    (485 / 704) * z0 t ≤ z0 t + b0 t ∧ (47 / 72) * z0 t ≤ z0 t + b0 t := by
  have ⟨h1, h2⟩ := abstract_lemma7_repaired_219_704 z0 z1 b0 b1 hb0 hb1 hG12 hG13 hG24 t (z0 t) hz0_nn hpeak
  exact ⟨by linarith, by linarith⟩

/-! ### Exact unconditional `N = 2` diagonalization & all-`t` walk comparison -/

private theorem brickworkPN_N2_diag_recurrence (P : Fin 2 → Fin 2 → ℝ) :
    let D := P 0 0 + P 1 1
    let O := P 0 1 + P 1 0
    brickworkPN 2 P 0 0 + brickworkPN 2 P 1 1 = (5 / 9) * D + (1 / 3) * O ∧
    brickworkPN 2 P 0 1 + brickworkPN 2 P 1 0 = (4 / 9) * D + (2 / 3) * O := by
  dsimp only
  simp only [brickworkPN, slrw2Step, tableIIRemStep, slrwWeight1D, tableIIRemKernel,
    Fin.sum_univ_two]
  norm_num
  constructor <;> ring

private theorem slrw2Step_N2_diag_recurrence (P : Fin 2 → Fin 2 → ℝ) :
    let D := P 0 0 + P 1 1
    let O := P 0 1 + P 1 0
    slrw2Step 2 P 0 0 + slrw2Step 2 P 1 1 = (5 / 8) * D + (3 / 8) * O ∧
    slrw2Step 2 P 0 1 + slrw2Step 2 P 1 0 = (3 / 8) * D + (5 / 8) * O := by
  dsimp only
  simp only [slrw2Step, slrwWeight1D, Fin.sum_univ_two]
  norm_num
  constructor <;> ring

/-- Exact closed form for `3 * brickworkAlpha 2 i j t` at `N = 2` for ALL `i, j, t`:
`3 α_t = 3/7 + (D_0 - 3/7) * (2/9)^t`, converging to `3/7` (i.e. `α_∞ = 1/7 = 1/(2n-1)`). -/
theorem brickworkAlpha_N2_closed_form (i j : Fin 2) (t : ℕ) :
    3 * brickworkAlpha 2 i j t =
      3 / 7 + ((if i = j then (1 : ℝ) else 0) - 3 / 7) * (2 / 9 : ℝ) ^ t := by
  have hsum : ∀ s : ℕ,
      brickworkWalkMat 2 i j s 0 0 + brickworkWalkMat 2 i j s 1 1 =
        3 / 7 + ((if i = j then (1 : ℝ) else 0) - 3 / 7) * (2 / 9 : ℝ) ^ s ∧
      brickworkWalkMat 2 i j s 0 1 + brickworkWalkMat 2 i j s 1 0 =
        4 / 7 - ((if i = j then (1 : ℝ) else 0) - 3 / 7) * (2 / 9 : ℝ) ^ s := by
    intro s
    induction s with
    | zero =>
      unfold brickworkWalkMat symInitMat
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    | succ s ih =>
      unfold brickworkWalkMat
      rw [Function.iterate_succ_apply']
      have ⟨hD, hO⟩ := brickworkPN_N2_diag_recurrence (brickworkWalkMat 2 i j s)
      change brickworkPN 2 (brickworkWalkMat 2 i j s) 0 0 +
          brickworkPN 2 (brickworkWalkMat 2 i j s) 1 1 = _ ∧
        brickworkPN 2 (brickworkWalkMat 2 i j s) 0 1 +
          brickworkPN 2 (brickworkWalkMat 2 i j s) 1 0 = _
      rw [hD, hO, ih.1, ih.2, pow_succ]
      constructor <;> ring
  unfold brickworkAlpha
  rw [Fin.sum_univ_two, (hsum t).1]
  ring

/-- Exact closed form for `3 * slrwAlpha 2 i j t` at `N = 2` for ALL `i, j, t`:
`3 α^L_t = 1/2 + (D_0 - 1/2) * (1/4)^t`. -/
theorem slrwAlpha_N2_closed_form (i j : Fin 2) (t : ℕ) :
    3 * slrwAlpha 2 i j t =
      1 / 2 + ((if i = j then (1 : ℝ) else 0) - 1 / 2) * (1 / 4 : ℝ) ^ t := by
  have hsum : ∀ s : ℕ,
      slrwWalkMat 2 i j s 0 0 + slrwWalkMat 2 i j s 1 1 =
        1 / 2 + ((if i = j then (1 : ℝ) else 0) - 1 / 2) * (1 / 4 : ℝ) ^ s ∧
      slrwWalkMat 2 i j s 0 1 + slrwWalkMat 2 i j s 1 0 =
        1 / 2 - ((if i = j then (1 : ℝ) else 0) - 1 / 2) * (1 / 4 : ℝ) ^ s := by
    intro s
    induction s with
    | zero =>
      unfold slrwWalkMat symInitMat
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    | succ s ih =>
      unfold slrwWalkMat
      rw [Function.iterate_succ_apply']
      have ⟨hD, hO⟩ := slrw2Step_N2_diag_recurrence (slrwWalkMat 2 i j s)
      change slrw2Step 2 (slrwWalkMat 2 i j s) 0 0 +
          slrw2Step 2 (slrwWalkMat 2 i j s) 1 1 = _ ∧
        slrw2Step 2 (slrwWalkMat 2 i j s) 0 1 +
          slrw2Step 2 (slrwWalkMat 2 i j s) 1 0 = _
      rw [hD, hO, ih.1, ih.2, pow_succ]
      constructor <;> ring
  unfold slrwAlpha
  rw [Fin.sum_univ_two, (hsum t).1]
  ring

/-- **Unconditional exact walk comparison at `N = 2` (without Eq. (G30))**:
For EVERY `i, j : Fin 2` and EVERY depth step `t : ℕ`,
`brickworkAlpha 2 i j t ≥ (3 / 4) * slrwAlpha 2 i j t` (and hence `≥ (47 / 72) * alphaLDiag t i j`). -/
theorem brickworkAlpha_N2_ge_three_quarters_slrw (i j : Fin 2) (t : ℕ) :
    (3 / 4) * slrwAlpha 2 i j t ≤ brickworkAlpha 2 i j t ∧
    (47 / 72) * alphaLDiag t i j ≤ brickworkAlpha 2 i j t := by
  have hB := brickworkAlpha_N2_closed_form i j t
  have hL := slrwAlpha_N2_closed_form i j t
  have hbridge := slrwAlpha_eq_alphaLDiag 2 i j t
  have h3 : (3 / 4) * (3 * slrwAlpha 2 i j t) ≤ 3 * brickworkAlpha 2 i j t := by
    rw [hB, hL]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      rcases t with _ | _ | t'
      · norm_num
      · norm_num
      · have h1 : (0 : ℝ) ≤ (2 / 9 : ℝ) ^ (t' + 2) := by positivity
        have h2 : (1 / 4 : ℝ) ^ (t' + 2) ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [pow_add]
          have : (1 / 4 : ℝ) ^ t' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        linarith
    · simp only [hij, ↓reduceIte]
      have hpow : (2 / 9 : ℝ) ^ t ≤ (1 / 4 : ℝ) ^ t :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) t
      have h1 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ t := by positivity
      have h2 : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  have hL_nn : 0 ≤ slrwAlpha 2 i j t := by
    have : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ t := by positivity
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at hL; linarith
    · simp only [hij, ↓reduceIte] at hL; linarith
  refine ⟨by linarith, ?_⟩
  rw [← hbridge]
  linarith

/-! ## Section 4: General `k`-Local Majoranas (Eq. (22)), Lemma 8, & Erratum `e005` -/

/-- Odd double factorial `(2m - 1)!!` (`1, 1, 3, 15, 105, ...`), which counts
perfect matchings (pairings) `|Par(S)|` of a `2m`-element Majorana index set `S`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFact m

theorem oddDoubleFact_pos (m : ℕ) : 0 < oddDoubleFact m := by
  induction m with
  | zero => simp [oddDoubleFact]
  | succ m ih =>
    unfold oddDoubleFact
    exact Nat.mul_pos (by omega) ih

/-- **Exact visually-verified Eq. (22) (Sec. III.D, p. 8)**:
For `k = 2m`-local Majorana operator `γ_S`, the SLRW pairing approximation is
`α'_{S, d} = (1 / (2m - 1)!!) * (3n / 2)^m * (C(n, m) / C(2n, 2m)) * ∑_{Λ ∈ Par(S)} ∏_{(i,j) ∈ Λ} α^L_{i,j,d}`. -/
noncomputable def alphaPrimeK (n m : ℕ) (pairSum : ℝ) : ℝ :=
  (1 / (oddDoubleFact m : ℝ)) *
    ((3 * (n : ℝ) / 2) ^ m) *
    ((Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ)) *
    pairSum

/-- **Exact global-FCS limit of Eq. (22)**: When every 2-local factor reaches its
stationary value `α^L_{i,j} = 2 / (3n)` (so `∑_{Λ ∈ Par(S)} ∏ α^L = (2m - 1)!! * (2 / (3n))^m`),
`alphaPrimeK n m pairSum` equals the exact global FCS eigenvalue `fcsAlpha n (2 * m)`
with ratio `1`. -/
theorem alphaPrimeK_stationary_limit_eq_fcs (n m : ℕ) (hn : 1 ≤ n) :
    alphaPrimeK n m ((oddDoubleFact m : ℝ) * (2 / (3 * (n : ℝ))) ^ m) =
      fcsAlpha n (2 * m) := by
  unfold alphaPrimeK fcsAlpha
  have hodd : (oddDoubleFact m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDoubleFact_pos m).ne'
  have h3n : 3 * (n : ℝ) ≠ 0 := by positivity
  have hmul_pow : ((3 * (n : ℝ) / 2) ^ m) * ((2 / (3 * (n : ℝ))) ^ m) = 1 := by
    rw [← mul_pow]
    have h1 : (3 * (n : ℝ) / 2) * (2 / (3 * (n : ℝ))) = 1 := by field_simp [h3n]
    rw [h1, one_pow]
  have hdiv : 2 * m / 2 = m := by omega
  simp only [hdiv]
  calc
    1 / (oddDoubleFact m : ℝ) * (3 * (n : ℝ) / 2) ^ m *
        ((Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ)) *
        ((oddDoubleFact m : ℝ) * (2 / (3 * (n : ℝ))) ^ m)
      = ((1 / (oddDoubleFact m : ℝ)) * (oddDoubleFact m : ℝ)) *
        ((3 * (n : ℝ) / 2) ^ m * (2 / (3 * (n : ℝ))) ^ m) *
        ((Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ)) := by ring
    _ = (Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ) := by
        rw [one_div_mul_cancel hodd, hmul_pow, one_mul, one_mul]

/-- **Repaired Lemma 8 (short-distance `2m`-local inverse-polynomial lower bound,
Sec. III.D & App. H)**:
If a `2m`-local Majorana operator `γ_S` has nearest-neighbor pairing distance
requiring `t ≤ c * log n + 1` brickwork layers (`c > 0`, `n ≥ 2`), and each
layer contracts the surviving diagonal branch by at most `36^{-m}`, then
  `α_{S, 2t+1} ≥ 36^{-m t} ≥ 36^{-m} * n^{-(m * c * log 36)} = Ω(1 / poly(n))`. -/
theorem repaired_lemma8_short_distance_inv_poly
    {n m t : ℕ} (hn : 2 ≤ n) {c : ℝ} (_hc : 0 < c)
    (ht : (t : ℝ) ≤ c * Real.log (n : ℝ) + 1)
    {alpha : ℝ} (halpha : (1 / (36 : ℝ)) ^ (m * t) ≤ alpha) :
    (1 / (36 : ℝ) ^ m) * ((n : ℝ) ^ (-( (m : ℝ) * c * Real.log 36))) ≤ alpha := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h36 : (0 : ℝ) < (36 : ℝ) := by norm_num
  have hlog36 : 0 < Real.log 36 := Real.log_pos (by norm_num)
  have h1 : (1 / (36 : ℝ) ^ m) * ((n : ℝ) ^ (-((m : ℝ) * c * Real.log 36))) =
      Real.exp (-((m : ℝ) * (c * Real.log (n : ℝ) + 1) * Real.log 36)) := by
    rw [Real.rpow_def_of_pos hn_pos, one_div, ← Real.rpow_natCast (36 : ℝ) m,
        ← Real.rpow_neg h36.le, Real.rpow_def_of_pos h36, ← Real.exp_add]
    congr 1; ring
  have h2 : (1 / (36 : ℝ)) ^ (m * t) = Real.exp (-((m : ℝ) * (t : ℝ) * Real.log 36)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast (36 : ℝ) (m * t),
        ← Real.rpow_neg h36.le, Real.rpow_def_of_pos h36]
    congr 1; push_cast; ring
  have hexp :
      -((m : ℝ) * (c * Real.log (n : ℝ) + 1) * Real.log 36) ≤
      -((m : ℝ) * (t : ℝ) * Real.log 36) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul : (m : ℝ) * (t : ℝ) * Real.log 36 ≤
        (m : ℝ) * (c * Real.log (n : ℝ) + 1) * Real.log 36 := by
      have h1' : (m : ℝ) * (t : ℝ) ≤ (m : ℝ) * (c * Real.log (n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left ht hm0
      exact mul_le_mul_of_nonneg_right h1' hlog36.le
    linarith
  calc
    (1 / (36 : ℝ) ^ m) * ((n : ℝ) ^ (-((m : ℝ) * c * Real.log 36)))
      = Real.exp (-((m : ℝ) * (c * Real.log (n : ℝ) + 1) * Real.log 36)) := h1
    _ ≤ Real.exp (-((m : ℝ) * (t : ℝ) * Real.log 36)) := Real.exp_le_exp.mpr hexp
    _ = (1 / (36 : ℝ)) ^ (m * t) := h2.symm
    _ ≤ alpha := halpha

/-- **Erratum `e005` (Refutation of Appendix H, Lemma 8, Eq. (H2))**:
Appendix H Eq. (H2) claims that for `d_int(S) = O(log n)` the branch-survival
bound `1 / 36^{k d_int(S) / 2}` satisfies `1 / O(n^{k/2} polylog(n))`.
In fact, since `Real.log 36 > 3.5 > 1`, for EVERY `k ≥ 1`, EVERY coefficient
`c > 1 / Real.log 36` (in particular `c = 1`, i.e., `d_int(n) = log n`), EVERY
constant `M > 0`, and EVERY polylog exponent `r : ℕ`, there exists `n ≥ 3` such that
  `36^{k * (c * log n) / 2} > M * n^{k / 2} * (log n)^r`
(so `1 / 36^{k d_int / 2}` is strictly smaller than `1 / (M n^{k/2} (log n)^r)`). -/
theorem erratum_e005_lemma8_exponent_refutation
    (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c * Real.log 36)
    (M : ℝ) (hM : 0 < M) (r : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧
      M * (n : ℝ) ^ ((k : ℝ) / 2) * (Real.log (n : ℝ)) ^ r <
        (36 : ℝ) ^ ((k : ℝ) * (c * Real.log (n : ℝ)) / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set delta : ℝ := (k : ℝ) * (c * Real.log 36 - 1) / 2
  have hdelta : 0 < delta := by
    have : 0 < c * Real.log 36 - 1 := by linarith
    positivity
  -- Pick integer p ≥ 1 so that r / p ≤ delta / 2, i.e., p = ⌈2 * (r + 1) / delta⌉₊ + 1
  set p : ℕ := Nat.ceil (2 * ((r : ℝ) + 1) / delta) + 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hrp : (r : ℝ) / (p : ℝ) ≤ delta / 2 := by
    have hp_ge : 2 * ((r : ℝ) + 1) / delta ≤ (p : ℝ) := by
      have h1 : 2 * ((r : ℝ) + 1) / delta ≤ (Nat.ceil (2 * ((r : ℝ) + 1) / delta) : ℝ) :=
        Nat.le_ceil _
      have h2 : (p : ℝ) = (Nat.ceil (2 * ((r : ℝ) + 1) / delta) : ℝ) + 1 := by simp [p]
      linarith
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hp_ge hdelta.le
    rw [mul_div_cancel₀ _ hdelta.ne'] at hmul
    linarith
  -- Choose n ≥ 3 large enough that n^(delta / 2) > M * p^r
  -- Equivalently, (delta / 2) * log n > log (M * p^r + 1), or simply n > exp (2 * (M * p^r + 1) / delta)!
  set B : ℝ := M * (p : ℝ) ^ r + 1
  have hB_pos : 0 < B := by positivity
  set n : ℕ := Nat.ceil (Real.exp (2 * B / delta)) + 3
  refine ⟨n, by omega, ?_⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  -- Step 1: exact identity 36^(k * c * log n / 2) = n^(k / 2) * n^delta
  have h36_eq :
      (36 : ℝ) ^ ((k : ℝ) * (c * Real.log (n : ℝ)) / 2) =
        (n : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ) ^ delta := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 36),
        Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
    congr 1
    simp only [delta]
    ring
  -- Step 2: (log n)^r ≤ p^r * n^(r/p) ≤ p^r * n^(delta / 2)
  have hlog_rpow : Real.log (n : ℝ) ≤ (p : ℝ) * (n : ℝ) ^ (1 / (p : ℝ)) := by
    have hy : 0 < (n : ℝ) ^ (1 / (p : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have h1 : Real.log ((n : ℝ) ^ (1 / (p : ℝ))) ≤ (n : ℝ) ^ (1 / (p : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hy
    rw [Real.log_rpow hn_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
    rw [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at hmul
    linarith
  have hlog_pow : (Real.log (n : ℝ)) ^ r ≤ (p : ℝ) ^ r * (n : ℝ) ^ (delta / 2) := by
    calc
      (Real.log (n : ℝ)) ^ r ≤ ((p : ℝ) * (n : ℝ) ^ (1 / (p : ℝ))) ^ r :=
        pow_le_pow_left₀ hlog_pos.le hlog_rpow r
      _ = (p : ℝ) ^ r * ((n : ℝ) ^ (1 / (p : ℝ))) ^ r := mul_pow _ _ _
      _ = (p : ℝ) ^ r * (n : ℝ) ^ ((r : ℝ) / (p : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (p : ℝ))) r, ← Real.rpow_mul hn_pos.le]
          congr 2; ring
      _ ≤ (p : ℝ) ^ r * (n : ℝ) ^ (delta / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hrp) (by positivity)
  -- Step 3: M * p^r < B < n^(delta / 2)
  have hB_lt : B < (n : ℝ) ^ (delta / 2) := by
    have hn_gt : Real.exp (2 * B / delta) < (n : ℝ) := by
      have hc1 : Real.exp (2 * B / delta) ≤ (Nat.ceil (Real.exp (2 * B / delta)) : ℝ) := Nat.le_ceil _
      have hc2 : (n : ℝ) = (Nat.ceil (Real.exp (2 * B / delta)) : ℝ) + 3 := by simp [n]
      linarith
    have hlog_gt : 2 * B / delta < Real.log (n : ℝ) := by
      rw [← Real.log_exp (2 * B / delta)]
      exact Real.log_lt_log (Real.exp_pos _) hn_gt
    have hexp_gt : B < (delta / 2) * Real.log (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hlog_gt (show 0 < delta / 2 by positivity)
      have hcancel : delta / 2 * (2 * B / delta) = B := by field_simp [hdelta.ne']
      linarith
    rw [Real.rpow_def_of_pos hn_pos]
    have h2 : (delta / 2) * Real.log (n : ℝ) < Real.exp ((delta / 2) * Real.log (n : ℝ)) := by
      linarith [Real.add_one_le_exp ((delta / 2) * Real.log (n : ℝ))]
    have hcomm : Real.log (n : ℝ) * (delta / 2) = (delta / 2) * Real.log (n : ℝ) := mul_comm _ _
    rw [hcomm]
    linarith
  have hMlog_lt : M * (Real.log (n : ℝ)) ^ r < (n : ℝ) ^ delta := by
    have hsplit : (n : ℝ) ^ delta = (n : ℝ) ^ (delta / 2) * (n : ℝ) ^ (delta / 2) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    rw [hsplit]
    have hnd_pos : 0 < (n : ℝ) ^ (delta / 2) := Real.rpow_pos_of_pos hn_pos _
    calc
      M * (Real.log (n : ℝ)) ^ r ≤ M * ((p : ℝ) ^ r * (n : ℝ) ^ (delta / 2)) :=
        mul_le_mul_of_nonneg_left hlog_pow hM.le
      _ = (M * (p : ℝ) ^ r) * (n : ℝ) ^ (delta / 2) := by ring
      _ < B * (n : ℝ) ^ (delta / 2) := by
        refine mul_lt_mul_of_pos_right ?_ hnd_pos
        simp only [B]; linarith
      _ < (n : ℝ) ^ (delta / 2) * (n : ℝ) ^ (delta / 2) :=
        mul_lt_mul_of_pos_right hB_lt hnd_pos
  -- Combine with (n : ℝ)^(k / 2) > 0
  rw [h36_eq]
  have hnk_pos : 0 < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hfinal := mul_lt_mul_of_pos_left hMlog_lt hnk_pos
  linarith

/-- Concrete instantiation of **Erratum `e005`** at `c = 1` (`d_int(n) = log n`):
since `log 36 > 1`, `1 / 36^{k log(n) / 2}` fails `1 / O(n^{k/2} (log n)^r)`
for EVERY `k ≥ 1`, `M > 0`, and `r : ℕ`. -/
theorem erratum_e005_concrete_log_n (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (hM : 0 < M) (r : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧
      M * (n : ℝ) ^ ((k : ℝ) / 2) * (Real.log (n : ℝ)) ^ r <
        (36 : ℝ) ^ ((k : ℝ) * Real.log (n : ℝ) / 2) := by
  have hlog36 : 1 < 1 * Real.log (36 : ℝ) := by
    rw [one_mul]
    have h1 : Real.exp 1 < (36 : ℝ) := by
      have he : Real.exp 1 < 3 := by
        -- e < 3 since Real.exp_one_lt_d9 : exp 1 < 2.7182818286
        linarith [Real.exp_one_lt_d9]
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h1
  simpa only [one_mul] using erratum_e005_lemma8_exponent_refutation k hk hlog36 M hM r

/-! ## Section 5: Physical Brickwork Matchgate Circuit & End-to-End Resource Accounting -/

/-- Explicit physical brickwork adaptive-depth matchgate circuit on `n = 2N`
qubits with depth `d` alternating even layers (`N` nearest-neighbor two-qubit
matchgates) and odd layers (`N - 1` nearest-neighbor two-qubit matchgates). -/
structure BrickworkMatchgateCircuit where
  /-- Number of even-layer bricks `N` (total qubit count `n = 2N`). -/
  numBricks : ℕ
  /-- Nonempty lattice (`N ≥ 1`). -/
  hBricks : 1 ≤ numBricks
  /-- Circuit depth `d` (number of matchgate layers). -/
  depth : ℕ

/-- Total qubit count `n = 2N`. -/
def BrickworkMatchgateCircuit.numQubits (C : BrickworkMatchgateCircuit) : ℕ :=
  2 * C.numBricks

/-- Number of even layers in a depth-`d` brickwork circuit (`⌈d / 2⌉ = (d + 1) / 2`). -/
def BrickworkMatchgateCircuit.evenLayers (C : BrickworkMatchgateCircuit) : ℕ :=
  (C.depth + 1) / 2

/-- Number of odd layers in a depth-`d` brickwork circuit (`⌊d / 2⌋ = d / 2`). -/
def BrickworkMatchgateCircuit.oddLayers (C : BrickworkMatchgateCircuit) : ℕ :=
  C.depth / 2

/-- Exact two-qubit nearest-neighbor matchgate count of `C` (Sec. II.B, Eq. (21)):
`N` gates per even layer and `N - 1` gates per odd layer. -/
def BrickworkMatchgateCircuit.twoQubitMatchgateCount (C : BrickworkMatchgateCircuit) : ℕ :=
  C.evenLayers * C.numBricks + C.oddLayers * (C.numBricks - 1)

/-- For odd depth `d = 2t + 1`, the brickwork gate count equals `(2t + 1) N - t`
(and is bounded above by `d * N = d * n / 2`). -/
theorem BrickworkMatchgateCircuit.gateCount_odd_depth (N t : ℕ) (hN : 1 ≤ N) :
    let C : BrickworkMatchgateCircuit := ⟨N, hN, 2 * t + 1⟩
    C.twoQubitMatchgateCount = (2 * t + 1) * N - t ∧
    C.twoQubitMatchgateCount ≤ C.depth * C.numBricks := by
  dsimp only [BrickworkMatchgateCircuit.twoQubitMatchgateCount,
    BrickworkMatchgateCircuit.evenLayers, BrickworkMatchgateCircuit.oddLayers]
  have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  rw [h1, h2]
  have hsub : t * (N - 1) = t * N - t := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hle : t ≤ t * N := Nat.le_mul_of_pos_right t (by omega)
  have hadd : (t + 1) * N + t * (N - 1) = (2 * t + 1) * N - t := by
    rw [hsub]
    have hexp : (t + 1) * N + t * N = (2 * t + 1) * N := by ring
    omega
  refine ⟨hadd, ?_⟩
  rw [hadd]
  exact Nat.sub_le _ _

/-- Concrete Kitaev chain (Sec. IV.A, Eq. (24)) interaction distance:
every two-local Majorana term in `H_K` acts on at most two adjacent qubits
(4 Majorana modes, `d_int(H_K) = 3`), so a depth-3 brickwork circuit (`t = 1`,
gate count `3N - 1 = (3/2)n - 1`) suffices vs global FCS `n(n-1)/2 = Ω(n²)`! -/
theorem kitaev_chain_depth3_gate_saving (N : ℕ) (hN : 4 ≤ N) :
    let C : BrickworkMatchgateCircuit := ⟨N, by omega, 3⟩
    C.twoQubitMatchgateCount = 3 * N - 1 ∧
    C.twoQubitMatchgateCount < C.numQubits * (C.numQubits - 1) / 2 := by
  dsimp only
  have hgc := (BrickworkMatchgateCircuit.gateCount_odd_depth N 1 (by omega)).1
  have hnum : (⟨N, by omega, 3⟩ : BrickworkMatchgateCircuit).numQubits = 2 * N := rfl
  refine ⟨by simpa using hgc, ?_⟩
  rw [hgc, hnum]
  -- Need 3N - 1 < 2N * (2N - 1) / 2 = N * (2N - 1) for N ≥ 4
  have hdiv : 2 * N * (2 * N - 1) / 2 = N * (2 * N - 1) := by
    rw [show 2 * N * (2 * N - 1) = 2 * (N * (2 * N - 1)) by ring]
    exact Nat.mul_div_right _ (by norm_num)
  rw [hdiv]
  have hge : 4 * N ≤ N * (2 * N - 1) := by
    have : 4 ≤ 2 * N - 1 := by omega
    calc
      4 * N = N * 4 := Nat.mul_comm 4 N
      _ ≤ N * (2 * N - 1) := Nat.mul_le_mul_left N this
  omega

private theorem var_div_eps_sq_le_delta {alpha eps delta varM M : ℝ}
    (halpha : 0 < alpha) (heps : 0 < eps) (hdelta : 0 < delta) (hM : 0 < M)
    (hinv : 1 / (alpha * eps ^ 2 * delta) ≤ M) (hvar : varM ≤ 1 / (M * alpha)) :
    varM / eps ^ 2 ≤ delta := by
  rw [div_le_iff₀ (sq_pos_of_pos heps)]
  have h1 : 1 ≤ M * (alpha * eps ^ 2 * delta) :=
    (div_le_iff₀ (by positivity)).mp hinv
  have h2 : 1 / (M * alpha) ≤ delta * eps ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact le_trans hvar h2

/-- **End-to-end joint resource accounting for Adaptive-Depth FCS (`c001`, `c007`, `c008`)**:
Couples the physical brickwork circuit `C` (depth `d = 2t + 1`, two-qubit matchgate
count `(2t + 1) N - t`), exact unbiasedness & variance bound `1 / α_{S, d}` of the
shadow estimator (`adfcs_chebyshev_sample_bound`), and sample complexity
`M = ⌈1 / (α ε² δ)⌉` across three rigorous regimes:
1. **Repaired quadratic-depth regime** (`t ≥ (N - 1)²`): SLRW achieves
   `α^L ≥ 1 / (6 e N) = 1 / (3 e n)`, so under walk comparison `α ≥ c α^L`
   (`c > 0`), `M = ⌈3 e n / (c ε² δ)⌉ = O(n / (ε² δ))` copies suffice at depth
   `d = O(d_int²)` and gate count `≤ d * N`.
2. **Unconditional `N = 2` regime** (`n = 4` qubits): WITHOUT any unproved
   assumption Eq. (G30), `brickworkAlpha 2 i j t ≥ (3/4) alphaLDiag t i j` holds
   for all `i, j : Fin 2` and all `t : ℕ`, giving explicit unconditional sample
   upper bound `M ≥ 4 / (3 * alphaLDiag t i j * ε² * δ)`.
3. **Short-distance `2m`-local regime** (`t ≤ c * log n + 1`): branch survival
   `α ≥ 36^{-m t}` yields `α ≥ 36^{-m} n^{-m c log 36}`, so `poly(n) / (ε² δ)`
   copies suffice at logarithmic circuit depth `d = O(log n)`. -/
theorem adfcs_joint_resource_guarantee
    (N t : ℕ) (hN : 1 ≤ N)
    (eps delta : ℝ) (heps : 0 < eps) (hdelta : 0 < delta) :
    let C : BrickworkMatchgateCircuit := ⟨N, hN, 2 * t + 1⟩
    -- (A) Exact brickwork two-qubit matchgate count
    (C.twoQubitMatchgateCount = (2 * t + 1) * N - t ∧
     C.twoQubitMatchgateCount ≤ (2 * t + 1) * N) ∧
    -- (B) Repaired quadratic-depth 2-local regime: O(√t / (ε² δ)) = O(d_int / (ε² δ)) samples when t ≥ a²
    (∀ (i j : Fin N) (c alpha : ℝ),
      0 < t →
      0 < c →
      ((i.val : ℝ) - (j.val : ℝ)) ^ 2 ≤ (t : ℝ) →
      24 / (Real.pi * (t : ℝ) * Real.sqrt (t : ℝ)) +
        2 * Real.exp (-2 * (t : ℝ)) +
        (2 / (N : ℝ) + 6 * Real.sqrt 2 / (Real.pi * Real.sqrt (t : ℝ))) *
          Real.exp (-(Real.pi ^ 2 * (t : ℝ) / 2)) ≤
        Real.exp (-1 / 2) / (2 * Real.sqrt (2 * Real.pi * (t : ℝ))) →
      c * alphaLDiag t i j ≤ alpha →
      ∀ (varM : ℝ) (M : ℕ),
        0 < (M : ℝ) →
        varM ≤ 1 / ((M : ℝ) * alpha) →
        (6 * Real.exp (1 / 2) * Real.sqrt (2 * Real.pi * (t : ℝ))) / (c * eps ^ 2 * delta) ≤ (M : ℝ) →
        varM / eps ^ 2 ≤ delta) ∧
    -- (C) Unconditional N = 2 walk comparison bound for every i, j, t
    (∀ (i j : Fin 2) (varM : ℝ) (M : ℕ),
      0 < alphaLDiag t i j →
      0 < (M : ℝ) →
      varM ≤ 1 / ((M : ℝ) * brickworkAlpha 2 i j t) →
      4 / (3 * alphaLDiag t i j * eps ^ 2 * delta) ≤ (M : ℝ) →
      varM / eps ^ 2 ≤ delta) ∧
    -- (D) Short-distance 2m-local O(log n)-depth poly(n) sample bound
    (∀ (m : ℕ) (c alpha : ℝ),
      2 ≤ C.numQubits →
      0 < c →
      (t : ℝ) ≤ c * Real.log (C.numQubits : ℝ) + 1 →
      (1 / (36 : ℝ)) ^ (m * t) ≤ alpha →
      ∀ (varM : ℝ) (M : ℕ),
        0 < (M : ℝ) →
        varM ≤ 1 / ((M : ℝ) * alpha) →
        ((36 : ℝ) ^ m * (C.numQubits : ℝ) ^ ((m : ℝ) * c * Real.log 36)) / (eps ^ 2 * delta) ≤ (M : ℝ) →
        varM / eps ^ 2 ≤ delta) := by
  set C : BrickworkMatchgateCircuit := ⟨N, hN, 2 * t + 1⟩
  refine ⟨BrickworkMatchgateCircuit.gateCount_odd_depth N t hN, ?_, ?_, ?_⟩
  · intro i j c alpha ht_pos hc ht_quad herr hcomp varM M hMpos hvar hM_ge
    have htposR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have hquad := repaired_theorem1_quadratic_depth_fcs_scaling N (by omega) i j t ht_pos ht_quad herr
    have halpha_lb : c * (Real.exp (-1 / 2) / (6 * Real.sqrt (2 * Real.pi * (t : ℝ)))) ≤ alpha :=
      le_trans (mul_le_mul_of_nonneg_left hquad hc.le) hcomp
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (t : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have halpha_pos : 0 < alpha :=
      lt_of_lt_of_le (by positivity) halpha_lb
    have hexp_inv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.exp_neg]
    have hinv : 1 / (alpha * eps ^ 2 * delta) ≤ (M : ℝ) := by
      calc
        1 / (alpha * eps ^ 2 * delta)
          ≤ 1 / ((c * (Real.exp (-1 / 2) / (6 * Real.sqrt (2 * Real.pi * (t : ℝ))))) *
              eps ^ 2 * delta) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right halpha_lb (sq_nonneg eps)) hdelta.le
        _ = (6 * Real.exp (1 / 2) * Real.sqrt (2 * Real.pi * (t : ℝ))) / (c * eps ^ 2 * delta) := by
            rw [hexp_inv]
            field_simp [hc.ne', heps.ne', hdelta.ne', (Real.exp_pos (1 / 2)).ne', hsq_pos.ne']
        _ ≤ (M : ℝ) := hM_ge
    exact var_div_eps_sq_le_delta halpha_pos heps hdelta hMpos hinv hvar
  · intro i j varM M hLpos hMpos hvar hM_ge
    have ⟨hcomp, _⟩ := brickworkAlpha_N2_ge_three_quarters_slrw i j t
    rw [slrwAlpha_eq_alphaLDiag] at hcomp
    have hBpos : 0 < brickworkAlpha 2 i j t := lt_of_lt_of_le (by positivity) hcomp
    have hinv : 1 / (brickworkAlpha 2 i j t * eps ^ 2 * delta) ≤ (M : ℝ) := by
      calc
        1 / (brickworkAlpha 2 i j t * eps ^ 2 * delta)
          ≤ 1 / (((3 / 4) * alphaLDiag t i j) * eps ^ 2 * delta) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcomp (sq_nonneg eps)) hdelta.le
        _ = 4 / (3 * alphaLDiag t i j * eps ^ 2 * delta) := by
            field_simp [hLpos.ne', heps.ne', hdelta.ne']
        _ ≤ (M : ℝ) := hM_ge
    exact var_div_eps_sq_le_delta hBpos heps hdelta hMpos hinv hvar
  · intro m c alpha hn2 hc ht_log hbranch varM M hMpos hvar hM_ge
    have hlb := repaired_lemma8_short_distance_inv_poly hn2 hc ht_log hbranch
    have hnum_pos : (0 : ℝ) < (C.numQubits : ℝ) := by exact_mod_cast (by omega : 0 < C.numQubits)
    have hlb_pos : 0 < (1 / (36 : ℝ) ^ m) * ((C.numQubits : ℝ) ^ (-((m : ℝ) * c * Real.log 36))) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hnum_pos _)
    have halpha_pos : 0 < alpha := lt_of_lt_of_le hlb_pos hlb
    have hinv : 1 / (alpha * eps ^ 2 * delta) ≤ (M : ℝ) := by
      calc
        1 / (alpha * eps ^ 2 * delta)
          ≤ 1 / (((1 / (36 : ℝ) ^ m) * ((C.numQubits : ℝ) ^ (-((m : ℝ) * c * Real.log 36)))) *
              eps ^ 2 * delta) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlb (sq_nonneg eps)) hdelta.le
        _ = ((36 : ℝ) ^ m * (C.numQubits : ℝ) ^ ((m : ℝ) * c * Real.log 36)) / (eps ^ 2 * delta) := by
            rw [Real.rpow_neg hnum_pos.le]
            have hrpow_ne : (C.numQubits : ℝ) ^ ((m : ℝ) * c * Real.log 36) ≠ 0 :=
              (Real.rpow_pos_of_pos hnum_pos _).ne'
            have h36_ne : (36 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hrpow_ne, h36_ne, heps.ne', hdelta.ne']
        _ ≤ (M : ℝ) := hM_ge
    exact var_div_eps_sq_le_delta halpha_pos heps hdelta hMpos hinv hvar

end

end Qatlib.Papers.AdaptiveFCS25.WalkRemainderAndAdaptiveCircuit
