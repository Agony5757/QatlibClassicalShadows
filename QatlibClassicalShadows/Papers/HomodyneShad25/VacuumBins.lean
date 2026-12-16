/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# Vacuum mass of bounded homodyne bins

The vacuum specialization of [YangEtAl2025], Eq. (8), is the same Gaussian
at every local oscillator phase. When the bin endpoints are all finite,
the sum of the displayed bin probabilities is below one. Equation (4)
requires a complete set of outcomes, which calls for an outcome accounting
for the omitted mass or a separate conditional measurement model.

## References

* [Yang et al., 2025][YangEtAl2025]
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators
namespace Qatlib.Papers.HomodyneShad25.VacuumBins

noncomputable section

/-- The numerator of the vacuum quadrature density in Eq. (8). -/
def vacuumGaussian (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2))

/-- The vacuum probability of the quadrature bin with the given endpoints. -/
def vacuumBinMass (a b : ℝ) : ℝ :=
  (∫ x in a..b, vacuumGaussian x) / Real.sqrt Real.pi

/-- The vacuum Gaussian is integrable over the full quadrature axis. -/
theorem gauss_intg : Integrable vacuumGaussian := by
  unfold vacuumGaussian
  simpa only [neg_mul, one_mul] using
    (integrable_exp_neg_mul_sq (b := 1) (by norm_num))

/-- The vacuum Gaussian has the normalization used in Eq. (8). -/
theorem gauss_integral :
    (∫ x : ℝ, vacuumGaussian x) = Real.sqrt Real.pi := by
  simpa only [vacuumGaussian, neg_mul, one_mul, div_one] using integral_gaussian 1

/-- The interval expression evaluates the physical half-open bin. -/
theorem bin_eq_halfopen {a b : ℝ} (ordered : a ≤ b) :
    vacuumBinMass a b = (∫ x in Ico a b, vacuumGaussian x) / Real.sqrt Real.pi := by
  rw [vacuumBinMass, intervalIntegral.integral_of_le ordered, integral_Ico_eq_integral_Ioc]

/-- Every finite right endpoint omits a positive amount of vacuum probability. -/
theorem window_mass_lt {a b : ℝ} (ordered : a ≤ b) :
    vacuumBinMass a b < 1 := by
  have continuity : Continuous vacuumGaussian := by
    unfold vacuumGaussian
    fun_prop
  have hpos : 0 < ∫ x in b..(b + 1), vacuumGaussian x := by
    apply intervalIntegral.integral_pos (by linarith) continuity.continuousOn
    · exact fun x _ => (Real.exp_pos (-(x ^ 2))).le
    · exact ⟨b, ⟨le_rfl, by linarith⟩, Real.exp_pos _⟩
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals
      (gauss_intg.intervalIntegrable (a := a) (b := b))
      (gauss_intg.intervalIntegrable (a := b) (b := b + 1))
  have hle : (∫ x in a..(b + 1), vacuumGaussian x) ≤ ∫ x : ℝ, vacuumGaussian x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral gauss_intg
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (-(x ^ 2))).le)
  rw [gauss_integral] at hle
  unfold vacuumBinMass
  apply (div_lt_one (Real.sqrt_pos.2 Real.pi_pos)).2
  linarith [hadd, hle, hpos]

/-- Finitely many adjacent bounded quadrature bins omit a positive vacuum tail. -/
theorem bin_mass_lt (bins : ℕ) (x : ℕ → ℝ)
    (ordered : x 0 ≤ x bins) :
    (∑ i ∈ Finset.range bins, vacuumBinMass (x i) (x (i + 1))) < 1 := by
  simp only [vacuumBinMass, ← Finset.sum_div]
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => gauss_intg.intervalIntegrable (a := x i) (b := x (i + 1)))]
  exact window_mass_lt ordered

/-- Averaging uniformly over a positive number of phases still leaves the vacuum deficit. -/
theorem phase_mass_lt (phases bins : ℕ) (x : ℕ → ℝ)
    (nonzero : phases ≠ 0) (ordered : x 0 ≤ x bins) :
    (∑ _ : Fin phases, ∑ i ∈ Finset.range bins,
      vacuumBinMass (x i) (x (i + 1)) / (phases : ℝ)) < 1 := by
  have hphase : (phases : ℝ) ≠ 0 := by exact_mod_cast nonzero
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hphase]
  exact bin_mass_lt bins x ordered

/-- Finite half-open bins at finitely many uniformly chosen phases have total vacuum mass below one. -/
def VacuumTailLaw : Prop :=
  ∀ (phases bins : ℕ) (x : ℕ → ℝ), phases ≠ 0 → Monotone x →
    (∑ _ : Fin phases, ∑ i ∈ Finset.range bins,
      ((∫ q in Ico (x i) (x (i + 1)), vacuumGaussian q) / Real.sqrt Real.pi) /
        (phases : ℝ)) < 1

/-- Specialize the Hermite-Gaussian vacuum density to the finite bins of Eq. (8). -/
theorem vacuum_tail_law : VacuumTailLaw := by
  intro phases bins x nonzero monotone
  have heq : (∑ _ : Fin phases, ∑ i ∈ Finset.range bins,
      ((∫ q in Ico (x i) (x (i + 1)), vacuumGaussian q) / Real.sqrt Real.pi) /
        (phases : ℝ)) =
      ∑ _ : Fin phases, ∑ i ∈ Finset.range bins,
        vacuumBinMass (x i) (x (i + 1)) / (phases : ℝ) := by
    apply Finset.sum_congr rfl
    intro _ _
    apply Finset.sum_congr rfl
    intro i _
    rw [bin_eq_halfopen (monotone (Nat.le_succ i))]
  rw [heq]
  exact phase_mass_lt phases bins x nonzero (monotone (Nat.zero_le bins))

end
end Qatlib.Papers.HomodyneShad25.VacuumBins
