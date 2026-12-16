/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QWalkDiff01.MainResults.TimeAverage
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Continuous time average of the evolving density in the energy basis

[TimeAvgShad22], Sec. II, Eq. (1)
([arXiv:2211.01259v3](https://arxiv.org/abs/2211.01259v3)). Evolving a pure state under a
Hamiltonian with energy eigenbasis `|Eₖ⟩` phases each ket coefficient by `exp (-i Eₖ t)`, so
the density entry of two basis indices oscillates at their energy difference. The normalized
continuous time average of an oscillatory entry vanishes in the long-time limit, while every
entry of one degenerate energy block is constant and survives the average unchanged. This
module proves the entrywise limit of Eq. (1), the exact retention of the degenerate blocks,
and the projector-sum form `ω = ∑ₙ Pₙ |ψ(0)⟩⟨ψ(0)| Pₙ` of the limiting equilibrium matrix
with the paper's `Pₙ = ∑_{k∈n} |Eₖ⟩⟨Eₖ|`.

## Main statements

* `densityEntry_limit`: the entrywise content of Eq. (1); the time-averaged density entry
  tends to `blockEntry`, which keeps the initial entry exactly inside a degenerate energy
  block and vanishes between different blocks.
* `equilibriumMatrix_apply`: the entries of the equilibrium matrix `ω` written as the sum of
  block-projected initial entries agree with `blockEntry`, identifying the limit with the
  projector-sum form of Eq. (1).

## References

* [Gyawali et al., 2023][TimeAvgShad22]
-/

@[expose] public section

set_option autoImplicit false
open Filter Topology
open ComplexConjugate

noncomputable section

namespace Qatlib.Papers.TimeAvgShad22.SpectralAverage

variable {ι : Type*}

/-! ### The averaged spectral phase -/

/-- The normalized continuous time average `T⁻¹ ∫₀ᵀ exp (i ω t) dt` of one spectral phase. -/
def phaseAverage (ω T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (((ω : ℝ) : ℂ) * Complex.I * t)

/-- A positive averaging window leaves the zero-frequency phase average equal to one. -/
theorem phaseAverage_one (T : ℝ) (hT : 0 < T) : phaseAverage 0 T = 1 := by
  have hz : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp [phaseAverage, intervalIntegral.integral_const, hz]

/-- The exact finite-window closed form of a nonzero-frequency phase average. -/
theorem phaseAverage_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    phaseAverage ω T = (Complex.exp (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ)) - 1) /
        (((ω : ℝ) : ℂ) * Complex.I) * (T : ℂ)⁻¹ := by
  have hz : ((ω : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  have hint : ∫ t in (0 : ℝ)..T, Complex.exp (((ω : ℝ) : ℂ) * Complex.I * t)
      = (Complex.exp (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ)) - 1) /
        (((ω : ℝ) : ℂ) * Complex.I) := by
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := T) hz
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    exact h
  unfold phaseAverage
  rw [hint]
  ring

/-- The phase average tends to one at zero frequency and to zero at nonzero frequency. -/
theorem phaseAverage_tendsto (ω : ℝ) :
    Tendsto (fun T : ℝ => phaseAverage ω T) atTop (𝓝 (if ω = 0 then (1 : ℂ) else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    rw [ite_eq_left rfl]
    have heq : (fun T : ℝ => phaseAverage 0 T) =ᶠ[atTop] fun _ => (1 : ℂ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact phaseAverage_one T hT
    exact tendsto_const_nhds.congr' heq.symm
  · rw [ite_eq_right hω, tendsto_zero_iff_norm_tendsto_zero]
    have hz : ((ω : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
    have hpos : 0 < ‖((ω : ℝ) : ℂ) * Complex.I‖ := norm_pos_iff.mpr hz
    have bound (T : ℝ) :
        ‖phaseAverage ω T‖ ≤ (2 / ‖((ω : ℝ) : ℂ) * Complex.I‖) * |(T : ℝ)⁻¹| := by
      have phase_norm : ‖Complex.exp (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ))‖ = 1 := by
        rw [show (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ)) = ((ω * T : ℝ) : ℂ) * Complex.I by
          push_cast
          ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have num : ‖Complex.exp (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ)) - 1‖ ≤ 2 := by
        calc
          ‖Complex.exp (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ)) - 1‖
              ≤ ‖Complex.exp (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ))‖ + ‖(1 : ℂ)‖ :=
                norm_sub_le _ _
          _ = 2 := by
              rw [phase_norm, norm_one]
              ring
      rw [phaseAverage_of_ne_zero hω, norm_mul, norm_div, ← Complex.ofReal_inv,
        Complex.norm_real]
      have hdiv : ‖Complex.exp (((ω : ℝ) : ℂ) * Complex.I * (T : ℝ)) - 1‖ /
          ‖((ω : ℝ) : ℂ) * Complex.I‖ ≤ 2 / ‖((ω : ℝ) : ℂ) * Complex.I‖ := by
        rw [div_le_div_iff_of_pos_right hpos]
        exact num
      exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    refine squeeze_zero (fun T => norm_nonneg _) bound ?_
    have hinv : Tendsto (fun T : ℝ => |(T : ℝ)⁻¹|) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).norm
    simpa using (tendsto_const_nhds (x := (2 : ℝ) / ‖((ω : ℝ) : ℂ) * Complex.I‖)).mul hinv

/-! ### The evolving density entry in the energy basis -/

/-- The evolved ket coefficient `c i * exp (-i E i t)` in the energy basis. -/
def evolvedCoeff (E : ι → ℝ) (c : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  c i * Complex.exp (-(((E i * t : ℝ)) : ℂ) * Complex.I)

/-- The pure-state density entry `ρᵢⱼ (t)` of the evolving ket in the energy basis. -/
def densityEntry (E : ι → ℝ) (c : ι → ℂ) (t : ℝ) (i j : ι) : ℂ :=
  evolvedCoeff E c t i * conj (evolvedCoeff E c t j)

/-- The initial density entry is the evolving entry at time zero. -/
theorem densityEntry_zero (E : ι → ℝ) (c : ι → ℂ) (i j : ι) :
    densityEntry E c 0 i j = c i * conj (c j) := by
  simp [densityEntry, evolvedCoeff]

/-- The evolving density entry oscillates at the energy difference of its two indices. -/
theorem densityEntry_eq (E : ι → ℝ) (c : ι → ℂ) (t : ℝ) (i j : ι) :
    densityEntry E c t i j = (c i * conj (c j)) *
      Complex.exp (((E j - E i : ℝ) : ℂ) * Complex.I * t) := by
  have hphase : ((((E j - E i) * t : ℝ)) : ℂ) * Complex.I =
      ((E j - E i : ℝ) : ℂ) * Complex.I * t := by
    push_cast
    ring
  calc
    densityEntry E c t i j = (c i * conj (c j)) *
        (Complex.exp (-(((E i * t : ℝ)) : ℂ) * Complex.I) *
          conj (Complex.exp (-(((E j * t : ℝ)) : ℂ) * Complex.I))) := by
      simp only [densityEntry, evolvedCoeff, map_mul]
      ring
    _ = (c i * conj (c j)) *
        Complex.exp (((((E j - E i) * t : ℝ)) : ℂ) * Complex.I) := by
        rw [Qatlib.Papers.QWalkDiff01.MainResults.exp_mul_conj_exp]
    _ = (c i * conj (c j)) *
        Complex.exp (((E j - E i : ℝ) : ℂ) * Complex.I * t) := by
        rw [hphase]

/-- The normalized continuous time average of one density entry. -/
def timeAveragedEntry (E : ι → ℝ) (c : ι → ℂ) (T : ℝ) (i j : ι) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, densityEntry E c t i j

/-- The finite-window average factors into the initial entry and one phase average. -/
theorem timeAveragedEntry_eq (E : ι → ℝ) (c : ι → ℂ) (T : ℝ) (i j : ι) :
    timeAveragedEntry E c T i j = (c i * conj (c j)) * phaseAverage (E j - E i) T := by
  unfold timeAveragedEntry
  rw [intervalIntegral.integral_congr (fun t _ => densityEntry_eq E c t i j),
    intervalIntegral.integral_const_mul]
  unfold phaseAverage
  ring

/-! ### The limit and the degenerate blocks -/

/-- The equilibrium entry: the initial entry kept exactly inside one degenerate energy
block, and zero between different blocks. -/
def blockEntry (E : ι → ℝ) (c : ι → ℂ) (i j : ι) : ℂ :=
  if E i = E j then c i * conj (c j) else 0

/-- Entrywise Eq. (1): the continuously time-averaged density entry converges to the
equilibrium entry. -/
theorem densityEntry_limit (E : ι → ℝ) (c : ι → ℂ) (i j : ι) :
    Tendsto (fun T : ℝ => timeAveragedEntry E c T i j) atTop (𝓝 (blockEntry E c i j)) := by
  rw [tendsto_congr' (Eventually.of_forall (fun T => timeAveragedEntry_eq E c T i j))]
  have h := (tendsto_const_nhds (x := c i * conj (c j))).mul (phaseAverage_tendsto (E j - E i))
  by_cases he : E i = E j
  · have hω : E j - E i = 0 := sub_eq_zero.mpr he.symm
    have hval : (c i * conj (c j)) * (if E j - E i = 0 then (1 : ℂ) else 0)
        = c i * conj (c j) := by
      rw [hω, ite_eq_left rfl, mul_one]
    have hlim := h
    rw [hval] at hlim
    unfold blockEntry
    rw [ite_eq_left he]
    exact hlim
  · have hne : E j - E i ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hval : (c i * conj (c j)) * (if E j - E i = 0 then (1 : ℂ) else 0) = 0 := by
      rw [ite_eq_right hne, mul_zero]
    have hlim := h
    rw [hval] at hlim
    unfold blockEntry
    rw [ite_eq_right he]
    exact hlim

/-! ### Exact retention of the degenerate blocks -/

/-- Inside one degenerate energy block the equilibrium entry is exactly the initial entry. -/
theorem blockEntry_eq_densityEntry_zero (E : ι → ℝ) (c : ι → ℂ) (i j : ι) (h : E i = E j) :
    blockEntry E c i j = densityEntry E c 0 i j := by
  rw [densityEntry_zero]
  unfold blockEntry
  rw [ite_eq_left h]

/-- Between different energy blocks the equilibrium entry vanishes. -/
theorem blockEntry_eq_zero (E : ι → ℝ) (c : ι → ℂ) (i j : ι) (h : E i ≠ E j) :
    blockEntry E c i j = 0 := by
  unfold blockEntry
  rw [ite_eq_right h]

/-- The diagonal equilibrium entries are the initial populations. -/
theorem blockEntry_diag (E : ι → ℝ) (c : ι → ℂ) (i : ι) :
    blockEntry E c i i = c i * conj (c i) := by
  unfold blockEntry
  rw [ite_eq_left rfl]

/-- The diagonal equilibrium entry is real, with real part the squared coefficient
magnitude. -/
theorem blockEntry_diag_re (E : ι → ℝ) (c : ι → ℂ) (i : ι) :
    (blockEntry E c i i).re = ‖c i‖ ^ 2 := by
  rw [blockEntry_diag, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The diagonal equilibrium entry has vanishing imaginary part. -/
theorem blockEntry_diag_im_zero (E : ι → ℝ) (c : ι → ℂ) (i : ι) :
    (blockEntry E c i i).im = 0 := by
  rw [blockEntry_diag, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The equilibrium matrix is Hermitian. -/
theorem blockEntry_conj (E : ι → ℝ) (c : ι → ℂ) (i j : ι) :
    conj (blockEntry E c i j) = blockEntry E c j i := by
  unfold blockEntry
  by_cases h : E i = E j
  · rw [ite_eq_left h, ite_eq_left h.symm, map_mul, Complex.conj_conj]
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

/-- The total population is preserved: the real diagonal of the equilibrium matrix sums to
the squared norm of the initial ket. -/
theorem blockEntry_sum_diag [Fintype ι] (E : ι → ℝ) (c : ι → ℂ) :
    ∑ i, (blockEntry E c i i).re = ∑ i, ‖c i‖ ^ 2 :=
  Finset.sum_congr rfl (fun i _ => blockEntry_diag_re E c i)

/-! ### The projector-sum form of the equilibrium matrix -/

/-- The initial pure-state density matrix `|ψ(0)⟩⟨ψ(0)|` in the energy basis. -/
def initialDensity (c : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => c i * conj (c j)

/-- The projector `Pₑ = ∑_{E k = e} |Eₖ⟩⟨Eₖ|` onto the degenerate eigenspace of energy `e`,
in the energy basis. -/
def blockProjector [DecidableEq ι] (E : ι → ℝ) (e : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if E i = e then (1 : ℂ) else 0

/-- The equilibrium matrix `ω = ∑ₙ Pₙ |ψ(0)⟩⟨ψ(0)| Pₙ` of Eq. (1), summed over the realized
energies. -/
def equilibriumMatrix [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (c : ι → ℂ) : Matrix ι ι ℂ :=
  ∑ e ∈ Finset.image E Finset.univ,
    blockProjector E e * initialDensity c * blockProjector E e

/-- Sandwiching by the energy-block projector keeps exactly the entries whose two indices
lie in the same degenerate block. -/
theorem blockProjector_sandwich_apply [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (e : ℝ)
    (M : Matrix ι ι ℂ) (i j : ι) :
    (blockProjector E e * M * blockProjector E e) i j =
      (if E i = e then (1 : ℂ) else 0) * M i j * (if E j = e then (1 : ℂ) else 0) := by
  have hstep : blockProjector E e * M * blockProjector E e
      = Matrix.of fun i j =>
          (if E i = e then (1 : ℂ) else 0) * M i j * (if E j = e then (1 : ℂ) else 0) := by
    simp only [blockProjector]
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [hstep]
  simp only [Matrix.of_apply]

/-- Entrywise form of the equilibrium matrix of Eq. (1): the `ω` entries are the block
entries, so the time-averaged limit is exactly the projector-sum equilibrium matrix. -/
theorem equilibriumMatrix_apply [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (c : ι → ℂ)
    (i j : ι) :
    equilibriumMatrix E c i j = blockEntry E c i j := by
  simp only [equilibriumMatrix, Matrix.sum_apply, blockProjector_sandwich_apply,
    initialDensity, Matrix.of_apply]
  by_cases he : E i = E j
  · unfold blockEntry
    rw [ite_eq_left he]
    rw [Finset.sum_eq_single (E i)]
    · rw [ite_eq_left rfl, ite_eq_left he.symm, one_mul, mul_one]
    · intro e _ hne
      rw [ite_eq_right (Ne.symm hne)]
      simp only [zero_mul]
    · intro hi
      exact absurd (Finset.mem_image_of_mem E (Finset.mem_univ i)) hi
  · unfold blockEntry
    rw [ite_eq_right he]
    refine Finset.sum_eq_zero ?_
    intro e _
    by_cases h1 : E i = e
    · have h2 : ¬ E j = e := fun h2 => he (by rw [h1, h2])
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1]
      simp only [zero_mul]

end Qatlib.Papers.TimeAvgShad22.SpectralAverage
