/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The symmetric lazy random walk of adaptive-depth fermionic shadows

[Bian and Wu, 2025](https://arxiv.org/abs/2501.09574v1) reduce the brickwork
tensor contraction that governs the variance of the adaptive-depth fermionic
classical shadow (ADFCS) for 2-local Majorana strings to a symmetric lazy
random walk (SLRW) on a one-dimensional lattice of `N = n/2` sites (their
Eq. (E16)), and evaluate its propagator with the cosine (DCT-II) modes of the
half-integer grid (the analytical solution quoted as Eq. (E22) in the paper).
This module formalizes that walk exactly:

* `slrwStep`: the one-step transition matrix, with probability `1/4` to move
  left or right, `1/2` to stay, and boundary moves reflected back onto the
  endpoint sites.
* `slrwStep_symm` and `slrwStep_column_sum`: the step is a symmetric,
  doubly stochastic kernel, so it is the transition matrix of a genuine
  Markov chain with the uniform distribution stationary.
* `slrw_propagator`: the exact closed form of the `t`-step transition
  probability of Eq. (E22), obtained from the cosine eigenbasis.
* `alphaLDiag` and `alphaL_formula`: the diagonal-site mass of two
  independent walks, i.e. the SLRW part `α^L` of the shadow coefficient of
  Eqs. (E29)–(E31), in the exact spectral form of the paper's Lemma 6
  (Eqs. (F12) and (F21)).

Sites are numbered `0, …, N-1`: the paper's 1-based site `μ` is the Lean site
`μ - 1`, so its `cos (π k (μ - 1/2) / N)` becomes
`cosMode N k μ = cos (π k (μ + 1/2) / N)` here, and its per-step decay factor
`cos ^ 2 (π k / 2N)` becomes `slrwLambda N k`.

-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

noncomputable section

namespace Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

/-! ### The cosine modes and the half-integer Dirichlet sum -/

/-- The cosine mode `k` on the shifted site coordinate `x = μ + 1/2` for a
lattice of `N` sites; for `k < N` these are the eigenvectors of `slrwStep`. -/
def modeCos (N k : ℕ) (x : ℝ) : ℝ :=
  Real.cos (Real.pi * (k : ℝ) * x / (N : ℝ))

/-- The cosine mode `k` at the site `μ` (paper Eq. (E22): the vector
`cos (π k (μ - 1/2) / N)` under 1-based numbering). -/
def cosMode (N k : ℕ) (μ : ℕ) : ℝ :=
  modeCos N k ((μ : ℝ) + 1 / 2)

/-- The eigenvalue `(1 + cos (π k / N)) / 2 = cos (π k / 2N) ^ 2` of mode `k`
(paper Eq. (E22): the per-step decay factor `cos ^ 2 (π k / 2N)`). -/
def slrwLambda (N k : ℕ) : ℝ :=
  (1 + Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) / 2

/-- The eigenvalue is the squared cosine of the paper's half frequency. -/
theorem slrwLambda_eq (N k : ℕ) :
    slrwLambda N k = Real.cos (Real.pi * (k : ℝ) / (2 * N)) ^ 2 := by
  have h := Real.cos_two_mul (Real.pi * (k : ℝ) / (2 * N))
  have e : 2 * (Real.pi * (k : ℝ) / (2 * N)) = Real.pi * (k : ℝ) / (N : ℝ) := by
    field_simp
  rw [e] at h
  unfold slrwLambda
  linear_combination (1 / 2) * h

private theorem sin_pi_nat (k : ℕ) : Real.sin (Real.pi * (k : ℝ)) = 0 := by
  rw [Real.sin_eq_zero_iff]
  exact ⟨(k : ℤ), by push_cast; ring⟩

private theorem sin_pi_int (j : ℤ) : Real.sin (Real.pi * (j : ℝ)) = 0 := by
  rw [Real.sin_eq_zero_iff]
  exact ⟨j, by ring⟩

/-- The half-integer cosine sum (a Dirichlet kernel), multiplied through by
`sin (φ/2)` to stay valid for every `φ`:
`sin (φ/2) * ∑ m < N, cos (φ (m + 1/2)) = sin (N φ) / 2`. This is the sum
behind the orthogonality of the cosine modes. -/
theorem cos_half_sum (φ : ℝ) (N : ℕ) :
    Real.sin (φ / 2) * ∑ m ∈ Finset.range N, Real.cos (φ * (m + 1 / 2)) =
      Real.sin (N * φ) / 2 := by
  cases N with
  | zero => simp
  | succ M =>
    have h := Real.sin_mul_sum_cos (M + 1) φ (φ / 2)
    push_cast at h ⊢
    have hcos : ((M : ℝ) + 1 - 1) * φ / 2 + φ / 2 = ((M : ℝ) + 1) * φ / 2 := by ring
    rw [hcos] at h
    have hterm : ∑ i ∈ Finset.range (M + 1), Real.cos (φ * (i + 1 / 2)) =
        ∑ i ∈ Finset.range (M + 1), Real.cos (φ * (i : ℝ) + φ / 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ring
    rw [hterm]
    have h2 : Real.sin (((M : ℝ) + 1) * φ) =
        2 * Real.sin (((M : ℝ) + 1) * φ / 2) * Real.cos (((M : ℝ) + 1) * φ / 2) := by
      have h3 := Real.sin_two_mul (((M : ℝ) + 1) * φ / 2)
      rw [show 2 * (((M : ℝ) + 1) * φ / 2) = ((M : ℝ) + 1) * φ from by ring] at h3
      exact h3
    rw [h2]
    linear_combination h

/-- The mode sum in Dirichlet form, multiplied through by its weight:
`sin (π x / (2N)) * ∑ m < N, cos (π x (m + 1/2) / N) = sin (π x) / 2`. -/
theorem cos_mode_dirichlet {N : ℕ} (hN : 0 < N) {x : ℝ} :
    Real.sin (Real.pi * x / (2 * N)) *
      ∑ m ∈ Finset.range N, Real.cos (Real.pi * x * ((m : ℝ) + 1 / 2) / (N : ℝ)) =
      Real.sin (Real.pi * x) / 2 := by
  have hN' : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  have e2 : (Real.pi * x / (N : ℝ)) / 2 = Real.pi * x / (2 * N) := by
    field_simp
  rw [← e2]
  have hterm : ∑ m ∈ Finset.range N, Real.cos (Real.pi * x * ((m : ℝ) + 1 / 2) / (N : ℝ)) =
      ∑ m ∈ Finset.range N, Real.cos ((Real.pi * x / (N : ℝ)) * ((m : ℝ) + 1 / 2)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ring
  rw [hterm]
  have h := cos_half_sum (Real.pi * x / (N : ℝ)) N
  have e1 : N * (Real.pi * x / (N : ℝ)) = Real.pi * x := by
    field_simp
  rw [e1] at h
  exact h

private theorem sin_pi_div_ne_zero {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (hlt : d < 2 * N) :
    Real.sin (Real.pi * (d : ℝ) / (2 * (N : ℝ))) ≠ 0 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlt2 : (d : ℝ) < 2 * (N : ℝ) := by
    have hlt' : (d : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) from by
      rw [Nat.cast_mul, Nat.cast_ofNat]] at hlt'
    exact hlt'
  have h1 : 0 < Real.pi * (d : ℝ) / (2 * (N : ℝ)) := by
    have hN2 : 0 < 2 * (N : ℝ) := by linarith
    exact div_pos (mul_pos Real.pi_pos hd') hN2
  have h2 : Real.pi * (d : ℝ) / (2 * (N : ℝ)) < Real.pi := by
    have hN2 : 0 < 2 * (N : ℝ) := by linarith
    rw [div_lt_iff₀ hN2]
    exact mul_lt_mul_of_pos_left hlt2 Real.pi_pos
  exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

/-- The mode sum vanishes for an integer frequency `x` whose half-frequency
sine weight is nonzero. -/
private theorem mode_sum_eq_zero {N : ℕ} (hN : 0 < N) {x : ℝ} (j : ℤ)
    (hx : (j : ℝ) = x) (hx0 : Real.sin (Real.pi * x / (2 * N)) ≠ 0) :
    ∑ m ∈ Finset.range N, Real.cos (Real.pi * x * ((m : ℝ) + 1 / 2) / (N : ℝ)) = 0 := by
  have h := cos_mode_dirichlet hN (x := x)
  rw [← hx] at h hx0 ⊢
  rw [sin_pi_int j] at h
  norm_num at h
  rcases h with h1 | h2
  · exact absurd h1 hx0
  · exact h2

end Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

namespace Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

/-! ### Orthogonality of the modes -/

/-- The squared norm of mode `k` over the sites: `N` for the constant mode
`k = 0` and `N / 2` otherwise. -/
theorem cos_mode_norm {N : ℕ} (hN : 0 < N) (k : ℕ) (hk : k < N) :
    ∑ m ∈ Finset.range N, cosMode N k m * cosMode N k m =
      if k = 0 then (N : ℝ) else (N : ℝ) / 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hone : ∀ m ∈ Finset.range N, cosMode N 0 m * cosMode N 0 m = 1 := by
      intro m _
      unfold cosMode modeCos
      norm_num
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range]
    simp
  · rw [ite_eq_right hk0]
    have hk' : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hkpos : 0 < (k : ℝ) := by
      have hkpos' : 0 < k := by omega
      exact_mod_cast hkpos'
    have hne : Real.sin (Real.pi * ((2 * k : ℕ) : ℝ) / (2 * N)) ≠ 0 := by
      have he : Real.pi * ((2 * k : ℕ) : ℝ) / (2 * N) = Real.pi * (k : ℝ) / (N : ℝ) := by
        push_cast
        field_simp
      rw [he]
      have h1 : 0 < Real.pi * (k : ℝ) / (N : ℝ) :=
        div_pos (mul_pos Real.pi_pos hkpos) hN'
      have h2 : Real.pi * (k : ℝ) / (N : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hN']
        exact mul_lt_mul_of_pos_left hk' Real.pi_pos
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    have hterm : ∀ m ∈ Finset.range N,
        cosMode N k m * cosMode N k m =
          (1 / 2) * (Real.cos (Real.pi * ((2 * k : ℕ) : ℝ) * ((m : ℝ) + 1 / 2) / (N : ℝ)) + 1) := by
      intro m _
      have h := Real.cos_sq (Real.pi * (k : ℝ) * ((m : ℝ) + 1 / 2) / (N : ℝ))
      rw [show 2 * (Real.pi * (k : ℝ) * ((m : ℝ) + 1 / 2) / (N : ℝ))
            = Real.pi * ((2 * k : ℕ) : ℝ) * ((m : ℝ) + 1 / 2) / (N : ℝ) from by
          rw [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) from by
            rw [Nat.cast_mul, Nat.cast_ofNat]]
          ring] at h
      unfold cosMode modeCos
      linear_combination h
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hz : ∑ m ∈ Finset.range N,
        Real.cos (Real.pi * ((2 * k : ℕ) : ℝ) * ((m : ℝ) + 1 / 2) / (N : ℝ)) = 0 := by
      exact mode_sum_eq_zero hN ((2 * k : ℕ) : ℤ) (by push_cast; ring) hne
    have hNsum : ∑ m ∈ Finset.range N, (1 : ℝ) = (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hz, hNsum]
    ring

/-- Distinct cosine modes are orthogonal on the sites. -/
theorem cos_mode_orth {N : ℕ} (hN : 0 < N) {k k' : ℕ} (hk : k < N) (hk' : k' < N)
    (hne : k ≠ k') :
    ∑ m ∈ Finset.range N, cosMode N k m * cosMode N k' m = 0 := by
  have hne1 : Real.sin (Real.pi * ((k : ℝ) - (k' : ℝ)) / (2 * N)) ≠ 0 := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · rw [show Real.pi * ((k : ℝ) - (k' : ℝ)) / (2 * N)
            = -(Real.pi * ((k' - k : ℕ) : ℝ) / (2 * N)) from by
          rw [Nat.cast_sub (by omega : k ≤ k')]
          ring, Real.sin_neg]
      exact neg_ne_zero.mpr (sin_pi_div_ne_zero (by omega) hN (by omega))
    · exact absurd heq hne
    · rw [show Real.pi * ((k : ℝ) - (k' : ℝ)) / (2 * N)
            = Real.pi * ((k - k' : ℕ) : ℝ) / (2 * N) from by
          rw [Nat.cast_sub (by omega : k' ≤ k)]]
      exact sin_pi_div_ne_zero (by omega) hN (by omega)
  have hne2 : Real.sin (Real.pi * ((k : ℝ) + (k' : ℝ)) / (2 * N)) ≠ 0 := by
    rw [show Real.pi * ((k : ℝ) + (k' : ℝ)) / (2 * N)
        = Real.pi * ((k + k' : ℕ) : ℝ) / (2 * N) from by
        push_cast
        ring]
    exact sin_pi_div_ne_zero (by omega) hN (by omega)
  have h2 : ∀ m ∈ Finset.range N,
      cosMode N k m * cosMode N k' m =
        (1 / 2) * (Real.cos (Real.pi * ((k : ℝ) - (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ))
          + Real.cos (Real.pi * ((k : ℝ) + (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ))) := by
    intro m _
    have h := Real.cos_add_cos
      (Real.pi * ((k : ℝ) + (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ))
      (Real.pi * ((k : ℝ) - (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ))
    rw [show (Real.pi * ((k : ℝ) + (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ)
          + Real.pi * ((k : ℝ) - (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ)) / 2
        = Real.pi * (k : ℝ) * ((m : ℝ) + 1 / 2) / (N : ℝ) from by ring,
        show (Real.pi * ((k : ℝ) + (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ)
          - Real.pi * ((k : ℝ) - (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ)) / 2
        = Real.pi * (k' : ℝ) * ((m : ℝ) + 1 / 2) / (N : ℝ) from by ring] at h
    unfold cosMode modeCos
    linear_combination (-1 / 2) * h
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hz1 : ∑ m ∈ Finset.range N,
      Real.cos (Real.pi * ((k : ℝ) - (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ)) = 0 := by
    exact mode_sum_eq_zero hN ((k : ℤ) - (k' : ℤ)) (by push_cast; ring) hne1
  have hz2 : ∑ m ∈ Finset.range N,
      Real.cos (Real.pi * ((k : ℝ) + (k' : ℝ)) * ((m : ℝ) + 1 / 2) / (N : ℝ)) = 0 := by
    exact mode_sum_eq_zero hN ((k : ℤ) + (k' : ℤ)) (by push_cast; ring) hne2
  rw [hz1, hz2]
  ring

end Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

namespace Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

/-! ### Products of modes and the integer-frequency sum -/

/-- The product of two cosine mode values of one mode index, from
`2 cos x cos y = cos (x - y) + cos (x + y)`: on the half-integer grid the
frequencies `a - b` and `a + b + 1` are integers. -/
theorem cos_mode_mul (N k a b : ℕ) :
    cosMode N k a * cosMode N k b =
      (1 / 2) * (Real.cos (Real.pi * (k : ℝ) * ((a : ℝ) - (b : ℝ)) / (N : ℝ))
        + Real.cos (Real.pi * (k : ℝ) * ((a : ℝ) + (b : ℝ) + 1) / (N : ℝ))) := by
  have h := Real.two_mul_cos_mul_cos
    (Real.pi * (k : ℝ) * ((a : ℝ) + 1 / 2) / (N : ℝ))
    (Real.pi * (k : ℝ) * ((b : ℝ) + 1 / 2) / (N : ℝ))
  rw [show Real.pi * (k : ℝ) * ((a : ℝ) + 1 / 2) / (N : ℝ)
          - Real.pi * (k : ℝ) * ((b : ℝ) + 1 / 2) / (N : ℝ)
        = Real.pi * (k : ℝ) * ((a : ℝ) - (b : ℝ)) / (N : ℝ) from by ring,
      show Real.pi * (k : ℝ) * ((a : ℝ) + 1 / 2) / (N : ℝ)
          + Real.pi * (k : ℝ) * ((b : ℝ) + 1 / 2) / (N : ℝ)
        = Real.pi * (k : ℝ) * ((a : ℝ) + (b : ℝ) + 1) / (N : ℝ) from by ring] at h
  unfold cosMode modeCos
  linear_combination (1 / 2) * h

private theorem emod_2N_eq_zero_iff_eq_zero {N : ℕ} (_hN : 0 < N) {m : ℤ}
    (hm : -(2 * (N : ℤ)) < m) (hm' : m < 2 * (N : ℤ)) :
    m % (2 * (N : ℤ)) = 0 ↔ m = 0 := by
  constructor
  · intro h
    by_cases hm0 : 0 ≤ m
    · exact (Int.emod_eq_of_lt hm0 hm').symm.trans h
    · have h1 : (m + 2 * (N : ℤ)) % (2 * (N : ℤ)) = 0 := by
        rw [Int.add_emod, Int.emod_self, add_zero, h, Int.zero_emod]
      have hlt : 0 ≤ m + 2 * (N : ℤ) ∧ m + 2 * (N : ℤ) < 2 * (N : ℤ) := by omega
      have h2 : m + 2 * (N : ℤ) = 0 := (Int.emod_eq_of_lt hlt.1 hlt.2).symm.trans h1
      omega
  · intro h
    rw [h, Int.zero_emod]

/-- The integer-frequency cosine sum over the mode index: summing
`cos (π k m / N)` over `k = 0, …, N-1` yields `N` when `m` is a multiple of
`2N`, `0` when `m` is even, and `1` when `m` is odd. -/
theorem cos_int_freq_sum {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ k ∈ Finset.range N, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) =
      if m % (2 * (N : ℤ)) = 0 then (N : ℝ)
      else if m % 2 = 0 then 0 else 1 := by
  have hN' : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  have h2N : (2 * (N : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hN'
  by_cases hmd : m % (2 * (N : ℤ)) = 0
  · rw [ite_eq_left hmd]
    obtain ⟨j, hj⟩ := Int.dvd_iff_emod_eq_zero.mpr hmd
    have hterm : ∀ k ∈ Finset.range N,
        Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) = 1 := by
      intro k _
      rw [Real.cos_eq_one_iff]
      refine ⟨(k : ℤ) * j, ?_⟩
      rw [show (m : ℝ) = 2 * (N : ℝ) * (j : ℝ) from by exact_mod_cast hj]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · rw [ite_eq_right hmd]
    have hsin : Real.sin (Real.pi * (m : ℝ) / (2 * (N : ℝ))) ≠ 0 := by
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨j, hj⟩ := hs
      have h1 : (j : ℝ) * Real.pi * (2 * (N : ℝ)) = Real.pi * (m : ℝ) := by
        rw [hj, div_mul_cancel₀ _ h2N]
      have h3 : (2 * (N : ℝ)) * (j : ℝ) = (m : ℝ) := by
        have h2 : Real.pi * (2 * (N : ℝ) * (j : ℝ)) = Real.pi * (m : ℝ) := by
          linear_combination h1
        exact mul_left_cancel₀ Real.pi_ne_zero h2
      exact hmd (Int.dvd_iff_emod_eq_zero.mp ⟨j, by exact_mod_cast h3.symm⟩)
    have hsum := Real.sin_mul_sum_cos N (Real.pi * (m : ℝ) / (N : ℝ)) 0
    simp only [add_zero] at hsum
    have hterm : ∑ k ∈ Finset.range N, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) =
        ∑ k ∈ Finset.range N, Real.cos ((Real.pi * (m : ℝ) / (N : ℝ)) * (k : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      ring
    rw [← hterm] at hsum
    have e2 : (Real.pi * (m : ℝ) / (N : ℝ)) / 2 = Real.pi * (m : ℝ) / (2 * (N : ℝ)) := by
      field_simp
    rw [e2] at hsum
    have e1 : (N : ℝ) * (Real.pi * (m : ℝ) / (N : ℝ)) / 2 = Real.pi * (m : ℝ) / 2 := by
      field_simp
    have e3 : ((N : ℝ) - 1) * (Real.pi * (m : ℝ) / (N : ℝ)) / 2
        = Real.pi * (m : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
      field_simp
    rw [e1, e3] at hsum
    have h2 := Real.two_mul_sin_mul_cos (Real.pi * (m : ℝ) / 2)
        (Real.pi * (m : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ)))
    rw [show Real.pi * (m : ℝ) / 2 - Real.pi * (m : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ))
          = Real.pi * (m : ℝ) / (2 * (N : ℝ)) from by field_simp; ring,
        show Real.pi * (m : ℝ) / 2 + Real.pi * (m : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ))
          = (m : ℝ) * Real.pi - Real.pi * (m : ℝ) / (2 * (N : ℝ)) from by field_simp; ring] at h2
    rw [Real.sin_int_mul_pi_sub] at h2
    have hkey : 2 * Real.sin (Real.pi * (m : ℝ) / (2 * (N : ℝ)))
        * ∑ k ∈ Finset.range N, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) =
        (1 - (-1 : ℝ) ^ m) * Real.sin (Real.pi * (m : ℝ) / (2 * (N : ℝ))) := by
      linear_combination 2 * hsum + h2
    rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [ite_eq_left (show (j + j) % 2 = 0 by omega)]
      rw [show (-1 : ℝ) ^ (j + j) = 1 from Even.neg_one_zpow (⟨j, by ring⟩ : Even (j + j))] at hkey
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin) ?_
      rw [hkey]
      ring
    · rw [ite_eq_right (show ¬((2 * j + 1) % 2 = 0) by omega)]
      rw [show (-1 : ℝ) ^ (2 * j + 1) = -1 from by
          rw [neg_one_zpow_eq_ite, ite_eq_right (by rintro ⟨k, hk⟩; omega)]] at hkey
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin) ?_
      rw [hkey]
      ring

end Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

namespace Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

open scoped Matrix

/-! ### The one-step transition matrix -/

/-- The raw entry of the step matrix at sites `a`, `b`: `1/4` when the sites
are neighbors, `1/2` on the diagonal, plus `1/4` reflection weights at both
endpoints. -/
def slrwEntry (N a b : ℕ) : ℝ :=
  (if a + 1 = b ∨ b + 1 = a then 1 / 4 else 0)
    + (if a = b then 1 / 2 else 0)
    + (if a = 0 ∧ b = 0 then 1 / 4 else 0)
    + (if a + 1 = N ∧ b = a then 1 / 4 else 0)

/-- The one-step transition matrix of the symmetric lazy random walk of
Eq. (E16): probability `1/4` to move left or right, `1/2` to stay, with
moves off the lattice reflected back onto the endpoint sites. -/
def slrwStep (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun μ ν =>
  slrwEntry N μ.val ν.val

/-- The raw entry is symmetric in its two site arguments. -/
private theorem slrwEntry_symm (N a b : ℕ) : slrwEntry N a b = slrwEntry N b a := by
  by_cases hab : a = b
  · rw [← hab]
  · unfold slrwEntry
    rw [ite_eq_right hab,
      ite_eq_right (fun h : b = a => hab h.symm),
      ite_eq_right (fun h : a = 0 ∧ b = 0 => hab (h.1.trans h.2.symm)),
      ite_eq_right (fun h : b = 0 ∧ a = 0 => hab (h.1.trans h.2.symm).symm),
      ite_eq_right (fun h : a + 1 = N ∧ b = a => hab h.2.symm),
      ite_eq_right (fun h : b + 1 = N ∧ a = b => hab h.2)]
    by_cases h1 : a + 1 = b ∨ b + 1 = a
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · rw [ite_eq_right h1, ite_eq_right (fun h : b + 1 = a ∨ a + 1 = b => h1 h.symm)]

/-- The step matrix is symmetric: the walk is a symmetric random walk. -/
theorem slrwStep_symm (N : ℕ) : (slrwStep N)ᵀ = slrwStep N := by
  ext μ ν
  simp only [Matrix.transpose_apply, slrwStep, Matrix.of_apply]
  exact slrwEntry_symm N ν.val μ.val

/-- The step acts on a site function `g` by averaging the left and right
neighbor with the stay and reflection weights. -/
theorem slrwStep_apply {N : ℕ} (hN : 0 < N) (μ : Fin N) (g : ℕ → ℝ) :
    ∑ ν : Fin N, slrwStep N μ ν * g ν.val =
      (if 0 < μ.val then 1 / 4 * g (μ.val - 1) else 0)
      + 1 / 2 * g μ.val
      + (if μ.val + 1 < N then 1 / 4 * g (μ.val + 1) else 0)
      + (if μ.val = 0 then 1 / 4 * g 0 else 0)
      + (if μ.val + 1 = N then 1 / 4 * g μ.val else 0) := by
  have hentry : ∀ ν : Fin N, slrwStep N μ ν * g ν.val =
      (if μ.val + 1 = ν.val ∨ ν.val + 1 = μ.val then 1 / 4 else 0) * g ν.val
      + (if μ.val = ν.val then 1 / 2 else 0) * g ν.val
      + (if μ.val = 0 ∧ ν.val = 0 then 1 / 4 else 0) * g ν.val
      + (if μ.val + 1 = N ∧ ν.val = μ.val then 1 / 4 else 0) * g ν.val := by
    intro ν
    simp only [slrwStep, Matrix.of_apply, slrwEntry]
    ring
  rw [Finset.sum_congr rfl (fun ν _ => hentry ν), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  -- the neighbor part: split the disjunction, then two single extractions
  have hsplit : ∀ ν : Fin N,
      (if μ.val + 1 = ν.val ∨ ν.val + 1 = μ.val then 1 / 4 else 0) * g ν.val =
        (if μ.val + 1 = ν.val then 1 / 4 else 0) * g ν.val
        + (if ν.val + 1 = μ.val then 1 / 4 else 0) * g ν.val := by
    intro ν
    by_cases h1 : μ.val + 1 = ν.val
    · by_cases h2 : ν.val + 1 = μ.val
      · exact absurd h1 (by omega)
      · rw [ite_eq_left (show μ.val + 1 = ν.val ∨ ν.val + 1 = μ.val from Or.inl h1),
          ite_eq_left h1, ite_eq_right h2]
        ring
    · by_cases h2 : ν.val + 1 = μ.val
      · rw [ite_eq_left (show μ.val + 1 = ν.val ∨ ν.val + 1 = μ.val from Or.inr h2),
          ite_eq_right h1, ite_eq_left h2]
        ring
      · rw [ite_eq_right (show ¬(μ.val + 1 = ν.val ∨ ν.val + 1 = μ.val) from by omega),
          ite_eq_right h1, ite_eq_right h2]
        ring
  have hsumR : ∑ ν : Fin N, (if μ.val + 1 = ν.val then 1 / 4 else 0) * g ν.val =
      (if μ.val + 1 < N then 1 / 4 * g (μ.val + 1) else 0) := by
    by_cases hμ1 : μ.val + 1 < N
    · rw [ite_eq_left hμ1]
      have hz : ∀ ν ∈ (Finset.univ : Finset (Fin N)), ν ≠ (⟨μ.val + 1, hμ1⟩ : Fin N) →
          (if μ.val + 1 = ν.val then 1 / 4 else 0) * g ν.val = 0 := by
        intro ν _ hne
        rw [ite_eq_right (fun hc => hne (Fin.val_inj.mp
            (show ν.val = (⟨μ.val + 1, hμ1⟩ : Fin N).val from hc.symm))), zero_mul]
      rw [Finset.sum_eq_single_of_mem (⟨μ.val + 1, hμ1⟩ : Fin N) (Finset.mem_univ _) hz]
      simp
    · rw [ite_eq_right hμ1]
      refine Finset.sum_eq_zero fun ν _ => ?_
      have hν : ¬(μ.val + 1 = ν.val) := by
        have := ν.isLt
        omega
      rw [ite_eq_right hν, zero_mul]
  have hsumL : ∑ ν : Fin N, (if ν.val + 1 = μ.val then 1 / 4 else 0) * g ν.val =
      (if 0 < μ.val then 1 / 4 * g (μ.val - 1) else 0) := by
    by_cases hμ0 : 0 < μ.val
    · rw [ite_eq_left hμ0]
      have hz : ∀ ν ∈ (Finset.univ : Finset (Fin N)), ν ≠ (⟨μ.val - 1, by omega⟩ : Fin N) →
          (if ν.val + 1 = μ.val then 1 / 4 else 0) * g ν.val = 0 := by
        intro ν _ hne
        rw [ite_eq_right (fun hc => hne (Fin.val_inj.mp
            (show ν.val = μ.val - 1 from by omega))), zero_mul]
      rw [Finset.sum_eq_single_of_mem (⟨μ.val - 1, by omega⟩ : Fin N) (Finset.mem_univ _) hz]
      show (if μ.val - 1 + 1 = μ.val then 1 / 4 else 0) * g (μ.val - 1)
          = 1 / 4 * g (μ.val - 1)
      rw [ite_eq_left (show μ.val - 1 + 1 = μ.val from by omega)]
    · rw [ite_eq_right (show ¬(0 < μ.val) by omega)]
      refine Finset.sum_eq_zero fun ν _ => ?_
      have hν : ¬(ν.val + 1 = μ.val) := by omega
      rw [ite_eq_right hν, zero_mul]
  have hS2 : ∑ ν : Fin N, (if μ.val = ν.val then 1 / 2 else 0) * g ν.val
      = 1 / 2 * g μ.val := by
    have hz : ∀ ν ∈ (Finset.univ : Finset (Fin N)), ν ≠ μ →
        (if μ.val = ν.val then 1 / 2 else 0) * g ν.val = 0 := by
      intro ν _ hne
      rw [ite_eq_right (fun hc => hne (Fin.val_inj.mp hc.symm)), zero_mul]
    rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ _) hz]
    simp
  have hS3 : ∑ ν : Fin N, (if μ.val = 0 ∧ ν.val = 0 then 1 / 4 else 0) * g ν.val =
      (if μ.val = 0 then 1 / 4 * g 0 else 0) := by
    by_cases hμ0 : μ.val = 0
    · rw [ite_eq_left hμ0]
      have hz : ∀ ν ∈ (Finset.univ : Finset (Fin N)), ν ≠ (⟨0, hN⟩ : Fin N) →
          (if μ.val = 0 ∧ ν.val = 0 then 1 / 4 else 0) * g ν.val = 0 := by
        intro ν _ hne
        rw [ite_eq_right (fun hc => hne (Fin.val_inj.mp
            (show ν.val = (⟨0, hN⟩ : Fin N).val from hc.2))), zero_mul]
      rw [Finset.sum_eq_single_of_mem (⟨0, hN⟩ : Fin N) (Finset.mem_univ _) hz]
      rw [ite_eq_left (show μ.val = 0 ∧ (⟨0, hN⟩ : Fin N).val = 0 from ⟨hμ0, rfl⟩)]
    · rw [ite_eq_right hμ0]
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [ite_eq_right (fun hc => hμ0 hc.1), zero_mul]
  have hS4 : ∑ ν : Fin N, (if μ.val + 1 = N ∧ ν.val = μ.val then 1 / 4 else 0) * g ν.val =
      (if μ.val + 1 = N then 1 / 4 * g μ.val else 0) := by
    by_cases hμN : μ.val + 1 = N
    · rw [ite_eq_left hμN]
      have hsimp' : ∀ ν : Fin N,
          (if μ.val + 1 = N ∧ ν.val = μ.val then 1 / 4 else 0) * g ν.val
            = (if ν.val = μ.val then 1 / 4 else 0) * g ν.val :=
        fun ν => congrArg (fun x => x * g ν.val)
          (show (if μ.val + 1 = N ∧ ν.val = μ.val then 1 / 4 else 0)
            = (if ν.val = μ.val then 1 / 4 else 0) from by simp [hμN])
      rw [Finset.sum_congr rfl (fun ν _ => hsimp' ν)]
      have hz : ∀ ν ∈ (Finset.univ : Finset (Fin N)), ν ≠ μ →
          (if ν.val = μ.val then 1 / 4 else 0) * g ν.val = 0 := by
        intro ν _ hne
        rw [ite_eq_right (fun hc => hne (Fin.val_inj.mp hc)), zero_mul]
      rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ _) hz]
      simp
    · rw [ite_eq_right hμN]
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [ite_eq_right (fun hc => hμN hc.1), zero_mul]
  rw [Finset.sum_congr rfl (fun ν _ => hsplit ν), Finset.sum_add_distrib, hsumR, hsumL, hS2, hS3, hS4]
  ring

/-- Every row of the step matrix sums to one: the walk is a Markov chain. -/
theorem slrwStep_row_sum {N : ℕ} (hN : 0 < N) (μ : Fin N) :
    ∑ ν : Fin N, slrwStep N μ ν = 1 := by
  have h := slrwStep_apply hN μ (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  by_cases hμ0 : μ.val = 0
  · by_cases hμ1 : μ.val + 1 < N
    · rw [ite_eq_right (show ¬(0 < μ.val) by omega), ite_eq_left hμ1,
        ite_eq_left hμ0, ite_eq_right (show ¬(μ.val + 1 = N) by omega)]
      norm_num
    · rw [ite_eq_right (show ¬(0 < μ.val) by omega), ite_eq_right hμ1,
        ite_eq_left hμ0, ite_eq_left (show μ.val + 1 = N by omega)]
      norm_num
  · by_cases hμ1 : μ.val + 1 < N
    · rw [ite_eq_left (show 0 < μ.val by omega), ite_eq_left hμ1,
        ite_eq_right hμ0, ite_eq_right (show ¬(μ.val + 1 = N) by omega)]
      norm_num
    · rw [ite_eq_left (show 0 < μ.val by omega), ite_eq_right hμ1,
        ite_eq_right hμ0, ite_eq_left (show μ.val + 1 = N by omega)]
      norm_num

/-- Every column of the step matrix sums to one: the uniform distribution is
stationary, so the walk is doubly stochastic. -/
theorem slrwStep_column_sum {N : ℕ} (hN : 0 < N) (i : Fin N) :
    ∑ ν : Fin N, slrwStep N ν i = 1 := by
  have hsymm : ∀ ν : Fin N, slrwStep N ν i = slrwStep N i ν := fun ν => by
    rw [← Matrix.transpose_apply (slrwStep N) i ν, slrwStep_symm]
  rw [Finset.sum_congr rfl (fun ν _ => by rw [hsymm ν])]
  exact slrwStep_row_sum hN i

/-- The cosine modes are eigenvectors of the step: the mode-`k` component
decays by `slrwLambda N k` per step (the eigenvalue of Eq. (E22)). -/
theorem slrwStep_eigen {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) (i : Fin N) :
    ∑ ν : Fin N, slrwStep N ν i * cosMode N k ν.val = slrwLambda N k * cosMode N k i.val := by
  have hN' : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  have hsymm : ∀ ν : Fin N, slrwStep N ν i = slrwStep N i ν := fun ν => by
    rw [← Matrix.transpose_apply (slrwStep N) i ν, slrwStep_symm]
  rw [Finset.sum_congr rfl (fun ν _ => by rw [hsymm ν])]
  simp only [slrwStep_apply hN i (fun m => cosMode N k m)]
  by_cases hi0 : i.val = 0
  · by_cases hi1 : i.val + 1 < N
    · rw [ite_eq_right (show ¬(0 < i.val) by omega), ite_eq_left hi1,
        ite_eq_left hi0, ite_eq_right (show ¬(i.val + 1 = N) by omega)]
      rw [hi0]
      have h := Real.cos_add_cos (3 * Real.pi * (k : ℝ) / (2 * N))
        (Real.pi * (k : ℝ) / (2 * N))
      rw [show (3 * Real.pi * (k : ℝ) / (2 * N) + Real.pi * (k : ℝ) / (2 * N)) / 2
            = Real.pi * (k : ℝ) / N from by field_simp; norm_num,
          show (3 * Real.pi * (k : ℝ) / (2 * N) - Real.pi * (k : ℝ) / (2 * N)) / 2
            = Real.pi * (k : ℝ) / (2 * N) from by field_simp; norm_num] at h
      unfold cosMode modeCos slrwLambda
      rw [show Real.pi * (k : ℝ) * (((0 : ℕ) : ℝ) + 1 / 2) / (N : ℝ)
            = Real.pi * (k : ℝ) / (2 * N) from by norm_num; field_simp,
          show Real.pi * (k : ℝ) * ((((0 : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ)
            = 3 * Real.pi * (k : ℝ) / (2 * N) from by norm_num; field_simp]
      linear_combination (1 / 4) * h
    · rw [ite_eq_right (show ¬(0 < i.val) by omega), ite_eq_right hi1,
        ite_eq_left hi0, ite_eq_left (show i.val + 1 = N by omega)]
      rw [hi0]
      have hk0 : k = 0 := by omega
      rw [hk0]
      unfold cosMode modeCos slrwLambda
      norm_num
  · by_cases hi1 : i.val + 1 < N
    · rw [ite_eq_left (show 0 < i.val by omega), ite_eq_left hi1,
        ite_eq_right hi0, ite_eq_right (show ¬(i.val + 1 = N) by omega)]
      have hc1 : (((i.val : ℕ) + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; ring
      have hcm : (((i.val : ℕ) - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
      have h := Real.cos_add_cos
        (Real.pi * (k : ℝ) * ((((i.val : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ))
        (Real.pi * (k : ℝ) * ((((i.val : ℕ) - 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ))
      rw [hc1, hcm] at h
      rw [show (Real.pi * (k : ℝ) * ((i.val : ℝ) + 1 + 1 / 2) / (N : ℝ)
              + Real.pi * (k : ℝ) * ((i.val : ℝ) - 1 + 1 / 2) / (N : ℝ)) / 2
            = Real.pi * (k : ℝ) * ((i.val : ℝ) + 1 / 2) / (N : ℝ) from by ring,
          show (Real.pi * (k : ℝ) * ((i.val : ℝ) + 1 + 1 / 2) / (N : ℝ)
              - Real.pi * (k : ℝ) * ((i.val : ℝ) - 1 + 1 / 2) / (N : ℝ)) / 2
            = Real.pi * (k : ℝ) / (N : ℝ) from by ring] at h
      unfold cosMode modeCos slrwLambda
      rw [hc1, hcm]
      linear_combination (1 / 4) * h
    · rw [ite_eq_left (show 0 < i.val by omega), ite_eq_right hi1,
        ite_eq_right hi0, ite_eq_left (show i.val + 1 = N by omega)]
      have hiN' : (i.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show i.val + 1 = N by omega)
      have hc := Real.cos_int_mul_pi_sub (Real.pi * (k : ℝ) / (2 * N)) (k : ℤ)
      have hc2 := Real.cos_int_mul_pi_sub (3 * Real.pi * (k : ℝ) / (2 * N)) (k : ℤ)
      rw [show ((k : ℤ) : ℝ) * Real.pi = (k : ℝ) * Real.pi from by push_cast; rfl] at hc hc2
      unfold cosMode modeCos slrwLambda
      rw [show Real.pi * (k : ℝ) * ((i.val : ℝ) + 1 / 2) / (N : ℝ)
            = (k : ℝ) * Real.pi - Real.pi * (k : ℝ) / (2 * N) from by
              rw [show (i.val : ℝ) + 1 / 2 = (N : ℝ) - 1 / 2 from by linarith]
              field_simp,
          show Real.pi * (k : ℝ) * ((((i.val : ℕ) - 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ)
            = (k : ℝ) * Real.pi - 3 * Real.pi * (k : ℝ) / (2 * N) from by
              rw [show (((i.val : ℕ) - 1 : ℕ) : ℝ) + 1 / 2 = (N : ℝ) - 3 / 2 from by
                  rw [Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]; linarith]
              field_simp]
      rw [hc, hc2]
      have h := Real.cos_add_cos (3 * Real.pi * (k : ℝ) / (2 * N))
        (Real.pi * (k : ℝ) / (2 * N))
      rw [show (3 * Real.pi * (k : ℝ) / (2 * N) + Real.pi * (k : ℝ) / (2 * N)) / 2
            = Real.pi * (k : ℝ) / N from by field_simp; norm_num,
          show (3 * Real.pi * (k : ℝ) / (2 * N) - Real.pi * (k : ℝ) / (2 * N)) / 2
            = Real.pi * (k : ℝ) / (2 * N) from by field_simp; norm_num] at h
      linear_combination ((1 / 4) * (-1 : ℝ) ^ (k : ℤ)) * h

end Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

namespace Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

/-! ### Completeness of the cosine basis -/

/-- The cosine modes form a complete basis on the sites: rescaling the
`k = 1, …, N-1` mode products by `2 / N` and adding the constant mode `1 / N`
reproduces the Kronecker delta (the DCT-II orthogonality behind Eq. (E22)). -/
theorem slrw_mode_complete {N : ℕ} (hN : 0 < N) (μ i : Fin N) :
    1 / (N : ℝ) + (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N,
        cosMode N k μ.val * cosMode N k i.val = if μ = i then 1 else 0 := by
  have hN' : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  have h0m : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hIco : Finset.Ico 1 N = (Finset.range N).erase 0 := by
    rw [Finset.range_eq_Ico]
    exact Nat.Ico_succ_left_eq_erase_Ico (a := 0) (b := N)
  have htrc : ∀ m : ℤ, ∑ k ∈ Finset.Ico 1 N, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ))
      = (∑ k ∈ Finset.range N, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ))) - 1 := by
    intro m
    have h1 : ∑ k ∈ Finset.Ico 1 N, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ))
        + Real.cos (Real.pi * ((0 : ℕ) : ℝ) * (m : ℝ) / (N : ℝ))
        = ∑ k ∈ Finset.range N, Real.cos (Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) := by
      rw [hIco]
      exact Finset.sum_erase_add (Finset.range N) _ h0m
    rw [show Real.cos (Real.pi * ((0 : ℕ) : ℝ) * (m : ℝ) / (N : ℝ)) = 1 from by norm_num] at h1
    linarith
  have hsum : ∑ k ∈ Finset.Ico 1 N, cosMode N k μ.val * cosMode N k i.val =
      (1 / 2) * ((∑ k ∈ Finset.range N,
          Real.cos (Real.pi * (k : ℝ) * (((μ.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) / (N : ℝ)))
        + (∑ k ∈ Finset.range N,
          Real.cos (Real.pi * (k : ℝ) * (((μ.val : ℤ) + (i.val : ℤ) + 1 : ℤ) : ℝ) / (N : ℝ))) - 2) := by
    have hprod : ∀ k ∈ Finset.Ico 1 N, cosMode N k μ.val * cosMode N k i.val =
        (1 / 2) * (Real.cos (Real.pi * (k : ℝ) * (((μ.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) / (N : ℝ))
          + Real.cos (Real.pi * (k : ℝ) * (((μ.val : ℤ) + (i.val : ℤ) + 1 : ℤ) : ℝ) / (N : ℝ))) := by
      intro k _
      rw [cos_mode_mul N k μ.val i.val,
        show (μ.val : ℝ) - (i.val : ℝ) = (((μ.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) from by
          push_cast; ring,
        show (μ.val : ℝ) + (i.val : ℝ) + 1 = (((μ.val : ℤ) + (i.val : ℤ) + 1 : ℤ) : ℝ) from by
          push_cast; ring]
    rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, Finset.sum_add_distrib,
        htrc ((μ.val : ℤ) - (i.val : ℤ)), htrc ((μ.val : ℤ) + (i.val : ℤ) + 1)]
    ring
  rw [hsum, cos_int_freq_sum hN ((μ.val : ℤ) - (i.val : ℤ)),
      cos_int_freq_sum hN ((μ.val : ℤ) + (i.val : ℤ) + 1)]
  have hμlt := μ.isLt
  have hilt := i.isLt
  have hmodd : ((μ.val : ℤ) - (i.val : ℤ)) + ((μ.val : ℤ) + (i.val : ℤ) + 1)
      = 2 * (μ.val : ℤ) + 1 := by ring
  by_cases hμi : μ = i
  · subst hμi
    rw [ite_eq_left rfl]
    have hm1z : ((μ.val : ℤ) - (μ.val : ℤ)) % (2 * (N : ℤ)) = 0 := by
      rw [sub_self, Int.zero_emod]
    have hm2nd : ¬ (((μ.val : ℤ) + (μ.val : ℤ) + 1) % (2 * (N : ℤ)) = 0) := by
      intro h
      have hd : (2 * (N : ℤ)) ∣ ((μ.val : ℤ) + (μ.val : ℤ) + 1) :=
        Int.dvd_iff_emod_eq_zero.mpr h
      have hd2 : (2 : ℤ) ∣ ((μ.val : ℤ) + (μ.val : ℤ) + 1) :=
        dvd_trans (⟨(N : ℤ), rfl⟩ : (2 : ℤ) ∣ 2 * (N : ℤ)) hd
      exact absurd (Int.dvd_iff_emod_eq_zero.mp hd2) (by omega)
    have hm2o : ¬ (((μ.val : ℤ) + (μ.val : ℤ) + 1) % 2 = 0) := by omega
    rw [ite_eq_left hm1z, ite_eq_right hm2nd, ite_eq_right hm2o]
    field_simp
    ring
  · rw [ite_eq_right hμi]
    have hm1nd : ¬ (((μ.val : ℤ) - (i.val : ℤ)) % (2 * (N : ℤ)) = 0) := by
      intro h
      have hm1 : ((μ.val : ℤ) - (i.val : ℤ)) = 0 :=
        (emod_2N_eq_zero_iff_eq_zero hN (by omega) (by omega)).mp h
      exact hμi (Fin.val_inj.mp (by omega))
    have hm2nd : ¬ (((μ.val : ℤ) + (i.val : ℤ) + 1) % (2 * (N : ℤ)) = 0) := by
      intro h
      have hm2 : ((μ.val : ℤ) + (i.val : ℤ) + 1) = 0 :=
        (emod_2N_eq_zero_iff_eq_zero hN (by omega) (by omega)).mp h
      omega
    by_cases hm1e : ((μ.val : ℤ) - (i.val : ℤ)) % 2 = 0
    · rw [ite_eq_right hm1nd, ite_eq_left hm1e, ite_eq_right hm2nd,
        ite_eq_right (show ¬(((μ.val : ℤ) + (i.val : ℤ) + 1) % 2 = 0) by omega)]
      field_simp
      ring
    · rw [ite_eq_right hm1nd, ite_eq_right hm1e, ite_eq_right hm2nd,
        ite_eq_left (show (((μ.val : ℤ) + (i.val : ℤ) + 1) % 2 = 0) by omega)]
      field_simp
      ring

end Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

namespace Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum

open scoped Matrix

/-! ### The propagator and the diagonal collision mass -/

/-- The closed-form propagator of Eq. (E22): the `t`-step transition matrix
expanded in the cosine eigenbasis with per-step decay `slrwLambda N k`. -/
def slrwProp (N t : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun μ i =>
  1 / (N : ℝ) + ∑ k ∈ Finset.Ico 1 N,
    (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t

/-- The `t`-step transition matrix of the walk equals the spectral expansion
of Eq. (E22). -/
theorem slrw_propagator {N : ℕ} (hN : 0 < N) (t : ℕ) :
    slrwStep N ^ t = slrwProp N t := by
  induction t with
  | zero =>
    ext μ i
    rw [pow_zero, Matrix.one_apply]
    simp only [slrwProp, Matrix.of_apply, pow_zero, mul_one]
    have hreg : (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N, cosMode N k μ.val * cosMode N k i.val
        = ∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← hreg, ← slrw_mode_complete hN μ i]
  | succ t ih =>
    ext μ i
    rw [pow_succ, Matrix.mul_apply, ih]
    simp only [slrwProp, Matrix.of_apply]
    have hsplit : ∀ ν : Fin N,
        (1 / (N : ℝ) + ∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k ν.val * (slrwLambda N k) ^ t) * slrwStep N ν i =
        (1 / (N : ℝ)) * slrwStep N ν i + (∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k ν.val * (slrwLambda N k) ^ t) * slrwStep N ν i := by
      intro ν
      rw [add_mul]
    rw [Finset.sum_congr rfl (fun ν _ => hsplit ν), Finset.sum_add_distrib,
      ← Finset.mul_sum, slrwStep_column_sum hN i, mul_one]
    have hsplit2 : ∀ ν : Fin N,
        (∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k ν.val * (slrwLambda N k) ^ t) * slrwStep N ν i =
        ∑ k ∈ Finset.Ico 1 N, ((2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k ν.val * (slrwLambda N k) ^ t) * slrwStep N ν i := by
      intro ν
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun ν _ => hsplit2 ν), Finset.sum_comm]
    have hlast : ∀ k ∈ Finset.Ico 1 N,
        ∑ ν : Fin N, ((2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k ν.val * (slrwLambda N k) ^ t)
            * slrwStep N ν i
        = (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ (t + 1) := by
      intro k hk
      have hk1 := Finset.mem_Ico.mp hk
      have hreg : ∀ ν : Fin N,
          ((2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k ν.val * (slrwLambda N k) ^ t)
            * slrwStep N ν i
          = (2 / (N : ℝ)) * cosMode N k μ.val * (slrwLambda N k) ^ t
            * (slrwStep N ν i * cosMode N k ν.val) := fun ν => by ring
      rw [Finset.sum_congr rfl (fun ν _ => hreg ν), ← Finset.mul_sum,
        slrwStep_eigen hN hk1.2 i, pow_succ]
      ring
    rw [Finset.sum_congr rfl (fun k hk => hlast k hk)]
/-- Entrywise form of `slrw_propagator`: the `t`-step transition probability
from `μ` to `i` (Eq. (E22)). -/
theorem slrw_propagator_apply {N : ℕ} (hN : 0 < N) (t : ℕ) (μ i : Fin N) :
    (slrwStep N ^ t) μ i = 1 / (N : ℝ) + ∑ k ∈ Finset.Ico 1 N,
      (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t := by
  rw [slrw_propagator hN t]
  rfl

private theorem mode_sum_zero {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) (hk' : k < N) :
    ∑ μ : Fin N, cosMode N k μ.val = 0 := by
  have hne : Real.sin (Real.pi * (k : ℝ) / (2 * N)) ≠ 0 := by
    have he : Real.pi * (k : ℝ) / (2 * N) = Real.pi * (k : ℝ) / (2 * (N : ℝ)) := by
      field_simp
    rw [he]
    exact sin_pi_div_ne_zero hk hN (by omega)
  rw [Fin.sum_univ_eq_sum_range]
  unfold cosMode modeCos
  exact mode_sum_eq_zero hN (k : ℤ) (by push_cast; ring) hne

private theorem mode_norm_univ {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) (hk' : k < N) :
    ∑ μ : Fin N, cosMode N k μ.val * cosMode N k μ.val = (N : ℝ) / 2 := by
  have h := cos_mode_norm hN k hk'
  rw [ite_eq_right (show ¬(k = 0) by omega)] at h
  rw [show ∑ μ : Fin N, cosMode N k μ.val * cosMode N k μ.val
      = ∑ i ∈ Finset.range N, cosMode N k i * cosMode N k i from
        Fin.sum_univ_eq_sum_range (fun x => cosMode N k x * cosMode N k x) N]
  exact h

private theorem cos_mode_orth_univ {N : ℕ} (hN : 0 < N) {k k' : ℕ} (hk : k < N) (hk' : k' < N)
    (hne : k ≠ k') :
    ∑ μ : Fin N, cosMode N k μ.val * cosMode N k' μ.val = 0 := by
  rw [show ∑ μ : Fin N, cosMode N k μ.val * cosMode N k' μ.val
      = ∑ i ∈ Finset.range N, cosMode N k i * cosMode N k' i from
        Fin.sum_univ_eq_sum_range (fun x => cosMode N k x * cosMode N k' x) N]
  exact cos_mode_orth hN hk hk' hne

/-- The SLRW part of the shadow coefficient: the mass that two independent
`t`-step walks put on coinciding sites, i.e. the `α^L` of Eqs. (E29)–(E31)
(the prefactor `1 / 3` is the weight of the diagonal term in the fermionic
expectation). -/
def alphaLDiag {N : ℕ} (t : ℕ) (i j : Fin N) : ℝ :=
  (1 / 3) * ∑ μ : Fin N, (slrwStep N ^ t) μ i * (slrwStep N ^ t) μ j

private theorem sum_mul_mode_zero {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) (hk' : k < N)
    (c : ℝ) :
    ∑ μ : Fin N, c * cosMode N k μ.val = 0 := by
  have h : ∑ μ : Fin N, cosMode N k μ.val = 0 := mode_sum_zero hN hk hk'
  rw [← Finset.mul_sum, h, mul_zero]

/-- The exact spectral form of `3 * α^L` (Lemma 6, Eqs. (F12) and (F21)): the
diagonal collision mass is `1 / N` plus a sum of oscillating terms with decay
`slrwLambda N k ^ (2 * t)`. -/
theorem alphaL_formula {N : ℕ} (hN : 0 < N) (t : ℕ) (i j : Fin N) :
    3 * alphaLDiag t i j = 1 / (N : ℝ) + ∑ k ∈ Finset.Ico 1 N, (1 / (N : ℝ))
      * (Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ))
        + Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) + (j.val : ℝ) + 1) / (N : ℝ)))
      * (slrwLambda N k) ^ (2 * t) := by
  have hN' : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  have h3 : 3 * alphaLDiag t i j
      = ∑ μ : Fin N, (slrwStep N ^ t) μ i * (slrwStep N ^ t) μ j := by
    unfold alphaLDiag
    ring
  rw [h3]
  simp only [slrw_propagator_apply hN t]
  have hsplit : ∀ μ : Fin N,
      (1 / (N : ℝ) + ∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
        * (1 / (N : ℝ) + ∑ l ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t) =
      (1 / (N : ℝ)) * (1 / (N : ℝ))
        + (1 / (N : ℝ)) * ∑ l ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t
        + (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t
        + (∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
          * (∑ l ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t) := by
    intro μ
    ring
  rw [Finset.sum_congr rfl (fun μ _ => hsplit μ), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hP1 : ∑ μ : Fin N, (1 / (N : ℝ)) * (1 / (N : ℝ)) = 1 / (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hP2 : ∑ μ : Fin N, (1 / (N : ℝ)) * ∑ l ∈ Finset.Ico 1 N,
      (2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t = 0 := by
    have hstep1 : ∀ μ : Fin N,
        (1 / (N : ℝ)) * ∑ l ∈ Finset.Ico 1 N,
          (2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t
        = (1 / (N : ℝ)) * ∑ l ∈ Finset.Ico 1 N,
          ((2 / (N : ℝ)) * cosMode N l j.val * (slrwLambda N l) ^ t) * cosMode N l μ.val := by
      intro μ
      refine congrArg ((1 / (N : ℝ)) * ·) ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [Finset.sum_congr rfl (fun μ _ => hstep1 μ), ← Finset.mul_sum, Finset.sum_comm]
    have hzero : ∀ l ∈ Finset.Ico 1 N,
        ∑ μ : Fin N, ((2 / (N : ℝ)) * cosMode N l j.val * (slrwLambda N l) ^ t)
            * cosMode N l μ.val = 0 := fun l hl =>
      sum_mul_mode_zero hN (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2 _
    rw [Finset.sum_congr rfl (fun l hl => hzero l hl)]
    simp
  have hP3 : ∑ μ : Fin N, (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N,
      (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t = 0 := by
    have hstep1 : ∀ μ : Fin N,
        (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N,
          (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t
        = (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N,
          ((2 / (N : ℝ)) * cosMode N k i.val * (slrwLambda N k) ^ t) * cosMode N k μ.val := by
      intro μ
      refine congrArg ((1 / (N : ℝ)) * ·) ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [Finset.sum_congr rfl (fun μ _ => hstep1 μ), ← Finset.mul_sum, Finset.sum_comm]
    have hzero : ∀ k ∈ Finset.Ico 1 N,
        ∑ μ : Fin N, ((2 / (N : ℝ)) * cosMode N k i.val * (slrwLambda N k) ^ t)
            * cosMode N k μ.val = 0 := fun k hk =>
      sum_mul_mode_zero hN (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 _
    rw [Finset.sum_congr rfl (fun k hk => hzero k hk)]
    simp
  have hP4 : ∑ μ : Fin N, (∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
      * (∑ l ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t) =
    ∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * ((2 / (N : ℝ)) * ((N : ℝ) / 2))
      * (cosMode N k i.val * cosMode N k j.val)
      * (slrwLambda N k) ^ t * (slrwLambda N k) ^ t := by
    have hmul : ∀ μ : Fin N,
        (∑ k ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
          * (∑ l ∈ Finset.Ico 1 N, (2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t) =
        ∑ k ∈ Finset.Ico 1 N, ∑ l ∈ Finset.Ico 1 N,
          ((2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
            * ((2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t) := by
      intro μ
      rw [Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl (fun μ _ => hmul μ), Finset.sum_comm]
    have hlast : ∀ k ∈ Finset.Ico 1 N,
        ∑ μ : Fin N, ∑ l ∈ Finset.Ico 1 N,
          ((2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
            * ((2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t)
        = (2 / (N : ℝ)) * ((2 / (N : ℝ)) * ((N : ℝ) / 2))
          * (cosMode N k i.val * cosMode N k j.val)
          * (slrwLambda N k) ^ t * (slrwLambda N k) ^ t := by
      intro k hk
      rw [Finset.sum_comm]
      have hreg : ∀ l ∈ Finset.Ico 1 N,
          ∑ μ : Fin N, ((2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
            * ((2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t)
          = ((2 / (N : ℝ)) * cosMode N k i.val * (slrwLambda N k) ^ t)
            * ((2 / (N : ℝ)) * cosMode N l j.val * (slrwLambda N l) ^ t)
            * (if k = l then (N : ℝ) / 2 else 0) := by
        intro l hl
        have hterm : ∀ μ : Fin N,
            ((2 / (N : ℝ)) * cosMode N k μ.val * cosMode N k i.val * (slrwLambda N k) ^ t)
              * ((2 / (N : ℝ)) * cosMode N l μ.val * cosMode N l j.val * (slrwLambda N l) ^ t)
            = (((2 / (N : ℝ)) * cosMode N k i.val * (slrwLambda N k) ^ t)
              * ((2 / (N : ℝ)) * cosMode N l j.val * (slrwLambda N l) ^ t))
              * (cosMode N k μ.val * cosMode N l μ.val) := fun μ => by ring
        rw [Finset.sum_congr rfl (fun μ _ => hterm μ), ← Finset.mul_sum]
        have hkl : ∑ μ : Fin N, cosMode N k μ.val * cosMode N l μ.val
            = if k = l then (N : ℝ) / 2 else 0 := by
          by_cases hkl' : k = l
          · subst hkl'
            rw [ite_eq_left rfl]
            exact mode_norm_univ hN (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
          · rw [ite_eq_right hkl']
            exact cos_mode_orth_univ hN (Finset.mem_Ico.mp hk).2 (Finset.mem_Ico.mp hl).2 hkl'
        rw [hkl]
      rw [Finset.sum_congr rfl (fun l hl => hreg l hl)]
      have hz : ∀ l ∈ Finset.Ico 1 N, l ≠ k →
          ((2 / (N : ℝ)) * cosMode N k i.val * (slrwLambda N k) ^ t)
            * ((2 / (N : ℝ)) * cosMode N l j.val * (slrwLambda N l) ^ t)
            * (if k = l then (N : ℝ) / 2 else 0) = 0 := by
        intro l _ hne
        rw [ite_eq_right (fun hc => hne hc.symm), mul_zero]
      rw [Finset.sum_eq_single_of_mem k hk hz, ite_eq_left rfl]
      ring
    rw [Finset.sum_congr rfl (fun k hk => hlast k hk)]
  rw [hP1, hP2, hP3, hP4]
  have hpow : ∀ k ∈ Finset.Ico 1 N,
      (1 / (N : ℝ)) * (Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ))
        + Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) + (j.val : ℝ) + 1) / (N : ℝ)))
      * (slrwLambda N k) ^ (2 * t)
      = (1 / (N : ℝ)) * (Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ))
        + Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) + (j.val : ℝ) + 1) / (N : ℝ)))
      * ((slrwLambda N k) ^ t * (slrwLambda N k) ^ t) :=
    fun k _ => congrArg
      (fun x => (1 / (N : ℝ)) * (Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ))
        + Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) + (j.val : ℝ) + 1) / (N : ℝ))) * x)
      ((congrArg (fun n => (slrwLambda N k) ^ n) (show 2 * t = t + t from by omega)).trans
        (pow_add (slrwLambda N k) t t))
  rw [Finset.sum_congr rfl (fun k hk => hpow k hk)]
  simp only [add_zero]
  congr 1
  have hterm : ∀ k ∈ Finset.Ico 1 N,
      (2 / (N : ℝ)) * ((2 / (N : ℝ)) * ((N : ℝ) / 2)) * (cosMode N k i.val * cosMode N k j.val)
        * (slrwLambda N k) ^ t * (slrwLambda N k) ^ t
      = (1 / (N : ℝ)) * (Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ))
        + Real.cos (Real.pi * (k : ℝ) * ((i.val : ℝ) + (j.val : ℝ) + 1) / (N : ℝ)))
        * ((slrwLambda N k) ^ t * (slrwLambda N k) ^ t) := by
    intro k _
    rw [cos_mode_mul N k i.val j.val]
    field_simp
  rw [Finset.sum_congr rfl (fun k hk => hterm k hk)]

end Qatlib.Papers.AdaptiveFCS25.SlrwSpectrum
