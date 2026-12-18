/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import QatlibClassicalShadows.Papers.TensorXZ25.RandomXZCompleteness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective MPS manifold geometry, MLE asymptotic theory, and errata analysis

This module formalizes the mathematical theory of Appendix B of [TensorXZ25]
(`arXiv:2406.00193v4`) — Lemma 4 (Eqs. (B52)–(B54), (B58)), Corollary 1 & Fact 2
(Eqs. (B39)–(B40)), Proposition 1 (Eqs. (B47)–(B50)), Corollary 2 & Lemma 3
(Eqs. (B44), (B51)), and Theorem 2 (Eqs. (B1), (B55)–(B78)) — delivering both
machine-checked refutations of the confirmed source errata (`e001`–`e004`) and
exact repaired positive theorems.

## Contents

* **Part A — Lemma 4 & Fubini–Study geometry (`c005`)**: first-principles proof of
  `arccos |⟨γ(0)|γ(1)⟩| ≤ ∫₀¹ √⟨γ̇|γ̇⟩_g dt` for every `C¹` unit-norm curve in `ℂ^d`,
  yielding both Lemma 4 (`1 - |⟨ψ|ϕ⟩| ≤ L(γ)`, Eq. (B52) and constant-speed Eq. (B58))
  and the sharper quadratic bound `1 - |⟨ψ|ϕ⟩| ≤ L(γ)² / 2`.
* **Part B — Fact 2 & Corollary 1 (`c007`) and Erratum `e002`**: counterexamples
  showing unbounded blow-up of `ω((U, b), [ψ])` at zero-probability points on the
  full-rank `χ = 2` MPS manifold `M̃` and the spurious `1 / |S|` factor in Eq. (B40),
  together with the repaired zero-expectation score theorem on the strictly positive locus.
* **Part C — Proposition 1 (`c008`) and Erratum `e003`**: counterexamples proving
  that finite-`N` NLL minimizers and stationary points fail to exist on the open
  non-compact full-rank `n = 2, χ = 2` MPS manifold `M̃`, that `U_XZ` is not complete
  on complex pure states, and that Eqs. (B47) and (B49) differ by `log |U|`, together
  with Gibbs' unique-minimizer theorem and compact-domain MLE consistency in probability.
* **Part D — Lemma 3 & Corollary 2 (`c006`) and Erratum `e001`**: counterexamples
  refuting the paper's asymptotic covariance formula `Σ = (H†)⁻¹ Γ H` (1D Gaussian
  mismatch, scale non-invariance, and 2×2 non-symmetry), together with the repaired
  sandwich covariance `Σ = H⁻¹ Γ (Hᵀ)⁻¹` and its exact properties.
* **Part E — Theorem 2 (`c004`) and Erratum `e004`**: exact `n`-qubit complex GHZ
  (`χ_max = 2`) Fisher-information calculation (`I_Pauli = 4 (2/3)^n`, `I_XZ = 4 · 2^{-n}`)
  proving exponential growth `‖g Σ‖_∞ ≥ (1/4)(3/2)^n` that refutes `n`-uniform
  `O(√(n χ_max² / (N δ)))` scaling, together with repaired explicit-`Tr(g Σ)`
  asymptotic bounds (both `N^{-1/2}` and sharpened `N^{-1}` rates), the exact real
  full-support regime `I = 4 g`, and the `O(n χ_max²)` MPS parameter-count bound.

## References

* [Teng, Samajdar, Van Kirk, Wilde, Sachdev, Eisert, Sweke and Najafi, 2025][TensorXZ25]
  ([arXiv:2406.00193v4](https://arxiv.org/abs/2406.00193v4))
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.TensorXZ25.ManifoldMLEAndBounds

open Qatlib.Papers.TensorXZ25.RandomXZCompleteness

/-! ### Part A: Fubini–Study geometry and Lemma 4 (`c005`) -/

/-- Hermitian inner product `⟨ψ | φ⟩ = ∑_i ψ_i* φ_i` on `ℂ^d`. -/
def cInner {d : ℕ} (ψ φ : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, star (ψ i) * φ i

/-- Squared Euclidean norm `‖ψ‖² = ∑_i |ψ_i|²` on `ℂ^d`. -/
noncomputable def cNormSq {d : ℕ} (ψ : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ‖ψ i‖ ^ 2

/-- Real Fubini–Study inner product `Re(⟨v|w⟩ - ⟨v|ψ⟩⟨ψ|w⟩)` (Appendix B.3 Def. 11, Eq. (B25)). -/
def fubiniStudyInner {d : ℕ} (ψ v w : Fin d → ℂ) : ℝ :=
  (cInner v w - cInner v ψ * cInner ψ w).re

/-- Squared Fubini–Study velocity norm `⟨v | v⟩_g = Re(⟨v|v⟩ - |⟨ψ|v⟩|²)`. -/
def fubiniStudyNormSq {d : ℕ} (ψ v : Fin d → ℂ) : ℝ :=
  fubiniStudyInner ψ v v

theorem cInner_conj {d : ℕ} (ψ φ : Fin d → ℂ) :
    star (cInner ψ φ) = cInner φ ψ := by
  unfold cInner
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]

theorem cInner_self {d : ℕ} (ψ : Fin d → ℂ) :
    cInner ψ ψ = (cNormSq ψ : ℂ) := by
  unfold cInner cNormSq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem cNormSq_nonneg {d : ℕ} (ψ : Fin d → ℂ) : 0 ≤ cNormSq ψ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Orthogonal decomposition `‖v - ⟨ψ|v⟩ ψ‖² = ‖v‖² - |⟨ψ|v⟩|²` for any unit vector `ψ`. -/
theorem cNormSq_sub_proj {d : ℕ} (ψ v : Fin d → ℂ) (hψ : cNormSq ψ = 1) :
    cNormSq (fun i => v i - cInner ψ v * ψ i) = cNormSq v - ‖cInner ψ v‖ ^ 2 := by
  have hre : ((cNormSq (fun i => v i - cInner ψ v * ψ i) : ℝ) : ℂ) =
      ((cNormSq v - ‖cInner ψ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← cInner_self]
    unfold cInner
    have hexp :
        (∑ i : Fin d, star (v i - cInner ψ v * ψ i) * (v i - cInner ψ v * ψ i)) =
        cInner v v - cInner ψ v * cInner v ψ - star (cInner ψ v) * cInner ψ v +
          (star (cInner ψ v) * cInner ψ v) * cInner ψ ψ := by
      unfold cInner
      simp only [star_sub, star_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin d, star (v i) * (cInner ψ v * ψ i)) =
          cInner ψ v * ∑ i : Fin d, star (v i) * ψ i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      have h2 : (∑ i : Fin d, star (ψ i) * star (cInner ψ v) * v i) =
          star (cInner ψ v) * ∑ i : Fin d, star (ψ i) * v i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      have h3 : (∑ i : Fin d, star (ψ i) * star (cInner ψ v) * (cInner ψ v * ψ i)) =
          star (cInner ψ v) * cInner ψ v * ∑ i : Fin d, star (ψ i) * ψ i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      simp only [cInner] at h1 h2 h3
      rw [h1, h2, h3]
      ring
    change (∑ i : Fin d, star (v i - cInner ψ v * ψ i) * (v i - cInner ψ v * ψ i)) = _
    rw [hexp, cInner_self v, cInner_self ψ, hψ, ← cInner_conj ψ v]
    have hns : star (cInner ψ v) * cInner ψ v = ((‖cInner ψ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hns2 : cInner ψ v * star (cInner ψ v) = ((‖cInner ψ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns, hns2]
    change (cNormSq v : ℂ) - (‖cInner ψ v‖ ^ 2 : ℝ) -
        (‖cInner ψ v‖ ^ 2 : ℝ) + (‖cInner ψ v‖ ^ 2 : ℝ) * (1 : ℝ) =
      ((cNormSq v - ‖cInner ψ v‖ ^ 2 : ℝ) : ℂ)
    push_cast
    ring
  exact_mod_cast hre

/-- Cauchy–Schwarz inequality `‖⟨ψ | φ⟩‖ ≤ 1` for unit vectors `ψ, φ`. -/
theorem norm_cInner_le_one {d : ℕ} (ψ φ : Fin d → ℂ)
    (hψ : cNormSq ψ = 1) (hφ : cNormSq φ = 1) :
    ‖cInner ψ φ‖ ≤ 1 := by
  have hsq : ‖cInner ψ φ‖ ^ 2 ≤ 1 := by
    have hnn := cNormSq_nonneg (fun i => φ i - cInner ψ φ * ψ i)
    rw [cNormSq_sub_proj ψ φ hψ, hφ] at hnn
    linarith
  nlinarith [norm_nonneg (cInner ψ φ)]

/-- General Cauchy–Schwarz inequality `‖⟨v | w⟩‖² ≤ ‖v‖² ‖w‖²`. -/
theorem norm_cInner_sq_le {d : ℕ} (v w : Fin d → ℂ) :
    ‖cInner v w‖ ^ 2 ≤ cNormSq v * cNormSq w := by
  by_cases hv : cNormSq v = 0
  · have hv0 : ∀ i, v i = 0 := by
      intro i
      have hle : ‖v i‖ ^ 2 ≤ cNormSq v :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
      rw [hv] at hle
      have : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
      exact norm_eq_zero.mp this
    have hc0 : cInner v w = 0 := by unfold cInner; simp [hv0]
    simp [hc0, hv]
  · have hvpos : 0 < cNormSq v := lt_of_le_of_ne (cNormSq_nonneg v) (Ne.symm hv)
    let u : Fin d → ℂ := fun i => ((1 / Real.sqrt (cNormSq v) : ℝ) : ℂ) * v i
    have hu : cNormSq u = 1 := by
      unfold cNormSq u
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
        (one_div_pos.mpr (Real.sqrt_pos.mpr hvpos)), mul_pow, ← Finset.mul_sum]
      change (1 / Real.sqrt (cNormSq v)) ^ 2 * cNormSq v = 1
      rw [one_div_pow, Real.sq_sqrt hvpos.le]
      field_simp [hvpos.ne']
    have hnn := cNormSq_nonneg (fun i => w i - cInner u w * u i)
    rw [cNormSq_sub_proj u w hu] at hnn
    have hcu : cInner u w = ((1 / Real.sqrt (cNormSq v) : ℝ) : ℂ) * cInner v w := by
      unfold cInner u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hcu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hvpos)), mul_pow, one_div_pow,
      Real.sq_sqrt hvpos.le, one_div] at hnn
    have hmul : ‖cInner v w‖ ^ 2 / cNormSq v ≤ cNormSq w := by
      have : (cNormSq v)⁻¹ * ‖cInner v w‖ ^ 2 ≤ cNormSq w := by linarith
      simpa [div_eq_inv_mul] using this
    simpa [mul_comm] using (div_le_iff₀ hvpos).mp hmul

/-- Explicit formula `⟨v | v⟩_g = ‖v‖² - |⟨ψ|v⟩|²`. -/
theorem fubiniStudyNormSq_eq_sub {d : ℕ} (ψ v : Fin d → ℂ) :
    fubiniStudyNormSq ψ v = cNormSq v - ‖cInner ψ v‖ ^ 2 := by
  unfold fubiniStudyNormSq fubiniStudyInner
  rw [cInner_self v, ← cInner_conj ψ v, mul_comm (star (cInner ψ v)), Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  norm_cast

/-- Nonnegativity and orthogonal-projection form of the Fubini–Study squared speed. -/
theorem fubiniStudyNormSq_eq_perp {d : ℕ} (ψ v : Fin d → ℂ) (hψ : cNormSq ψ = 1) :
    fubiniStudyNormSq ψ v = cNormSq (fun i => v i - cInner ψ v * ψ i) := by
  rw [fubiniStudyNormSq_eq_sub, cNormSq_sub_proj ψ v hψ]

theorem fubiniStudyNormSq_nonneg {d : ℕ} (ψ v : Fin d → ℂ) (hψ : cNormSq ψ = 1) :
    0 ≤ fubiniStudyNormSq ψ v := by
  rw [fubiniStudyNormSq_eq_perp ψ v hψ]
  exact cNormSq_nonneg _

/-- Gauge invariance of the Fubini–Study metric under `|v⟩ ↦ |v⟩ + α |ψ⟩` (Def. 10–11). -/
theorem fubiniStudyNormSq_gauge_inv {d : ℕ} (ψ v : Fin d → ℂ) (α : ℂ) (hψ : cNormSq ψ = 1) :
    fubiniStudyNormSq ψ (fun i => v i + α * ψ i) = fubiniStudyNormSq ψ v := by
  rw [fubiniStudyNormSq_eq_perp ψ _ hψ, fubiniStudyNormSq_eq_perp ψ v hψ]
  congr 1
  funext i
  have hc : cInner ψ (fun j => v j + α * ψ j) = cInner ψ v + α := by
    unfold cInner
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    have h2 : (∑ j : Fin d, star (ψ j) * (α * ψ j)) = α * cInner ψ ψ := by
      unfold cInner; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h2, cInner_self ψ, hψ]
    simp
  rw [hc]
  ring

/-- Elementary trigonometric bound `1 - cos θ ≤ θ² / 2` for all `θ : ℝ`. -/
theorem one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 / 2 - (1 - Real.cos x) := by
    intro x hx
    let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - Real.cos t)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t - Real.sin t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hp := (hasDerivAt_pow 2 t).div_const 2
        convert hp using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1
        ring
      exact h1.sub h2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hderiv t ht0).deriv]
        linarith [Real.sin_le ht0]
    have h0 : g 0 = 0 := by simp [g]
    have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simp [g] at h0 hle
    linarith
  rcases le_total 0 θ with h | h
  · linarith [hnonneg θ h]
  · have h2 := hnonneg (-θ) (by linarith)
    rw [Real.cos_neg, neg_sq] at h2
    linarith

/-- Sharper infidelity–angle bound: `1 - x ≤ (arccos x)² / 2` for `x ∈ [0, 1]`. -/
theorem one_sub_le_half_arccos_sq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ≤ (Real.arccos x) ^ 2 / 2 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos (by linarith) hx1
  simpa [hcos] using one_sub_cos_le_half_sq (Real.arccos x)

/-- Infidelity–angle bound used in Lemma 4 Eq. (B53): `1 - x ≤ arccos x` for `x ∈ [0, 1]`. -/
theorem one_sub_le_arccos (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ≤ Real.arccos x := by
  have hsq := one_sub_le_half_arccos_sq x hx0 hx1
  have ha0 : 0 ≤ Real.arccos x := Real.arccos_nonneg x
  have ha1 : Real.arccos x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx0
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  nlinarith

/-- Derivative of `t ↦ cInner (γ 0) (γ t)` along a differentiable curve `γ`. -/
private lemma hasDerivAt_cInner_right {d : ℕ} (ψ : Fin d → ℂ)
    (γ γ' : ℝ → Fin d → ℂ) (t : ℝ)
    (hderiv : ∀ i : Fin d, HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t) :
    HasDerivAt (fun s : ℝ => cInner ψ (γ s)) (cInner ψ (γ' t)) t := by
  unfold cInner
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun s : ℝ => star (ψ i) * γ s i) (star (ψ i) * γ' t i) t := fun i _ =>
    (hderiv i).const_mul (star (ψ i))
  simpa using HasDerivAt.fun_sum hterm

/-- Derivative of `t ↦ ‖cInner ψ (γ t)‖²` equals `2 Re(conj(⟨ψ|γ(t)⟩) ⟨ψ|γ'(t)⟩)`. -/
private lemma hasDerivAt_norm_cInner_sq {d : ℕ} (ψ : Fin d → ℂ)
    (γ γ' : ℝ → Fin d → ℂ) (t : ℝ)
    (hderiv : ∀ i : Fin d, HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t) :
    HasDerivAt (fun s : ℝ => ‖cInner ψ (γ s)‖ ^ 2)
      (2 * (star (cInner ψ (γ t)) * cInner ψ (γ' t)).re) t := by
  have hu := hasDerivAt_cInner_right ψ γ γ' t hderiv
  have hre : HasDerivAt (fun s : ℝ => (cInner ψ (γ s)).re) (cInner ψ (γ' t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him : HasDerivAt (fun s : ℝ => (cInner ψ (γ s)).im) (cInner ψ (γ' t)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hsq : (fun s : ℝ => ‖cInner ψ (γ s)‖ ^ 2) =
      fun s : ℝ => (cInner ψ (γ s)).re ^ 2 + (cInner ψ (γ s)).im ^ 2 := by
    funext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Along a unit-norm curve `‖γ(t)‖² = 1`, `Re(⟨γ(t) | γ'(t)⟩) = 0`. -/
private lemma unit_curve_inner_re_zero {d : ℕ} (γ γ' : ℝ → Fin d → ℂ)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, cNormSq (γ t) = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (cInner (γ t) (γ' t)).re = 0 := by
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have hd_norm : HasDerivAt (fun s : ℝ => cNormSq (γ s))
      (2 * (cInner (γ t) (γ' t)).re) t := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt (fun s : ℝ => ‖γ s i‖ ^ 2)
          (2 * (star (γ t i) * γ' t i).re) t := by
      intro i _
      have hi := hderiv t htIcc i
      have hre : HasDerivAt (fun s : ℝ => (γ s i).re) (γ' t i).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
      have him : HasDerivAt (fun s : ℝ => (γ s i).im) (γ' t i).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hi
      have hsq : (fun s : ℝ => ‖γ s i‖ ^ 2) =
          fun s : ℝ => (γ s i).re ^ 2 + (γ s i).im ^ 2 := by
        funext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq]
      convert (hre.pow 2).add (him.pow 2) using 1
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    · rfl
    · unfold cInner
      rw [Complex.re_sum, Finset.mul_sum]
  have hconst : HasDerivAt (fun s : ℝ => cNormSq (γ s)) 0 t := by
    have hnhds : (fun s : ℝ => cNormSq (γ s)) =ᶠ[nhds t] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hunit s (Set.Ioo_subset_Icc_self hs)
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hnhds
  have heq := hd_norm.unique hconst
  linarith

/-- Key differential inequality for Fubini–Study arc length:
`|(d/dt) |⟨ψ | γ(t)⟩|²| ≤ 2 |⟨ψ | γ(t)⟩| √(1 - |⟨ψ | γ(t)⟩|²) √(⟨γ'(t)|γ'(t)⟩_g)`. -/
private lemma overlap_sq_deriv_bound {d : ℕ} (ψ : Fin d → ℂ) (hψ : cNormSq ψ = 1)
    (γ γ' : ℝ → Fin d → ℂ)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, cNormSq (γ t) = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |2 * (star (cInner ψ (γ t)) * cInner ψ (γ' t)).re| ≤
      2 * ‖cInner ψ (γ t)‖ * Real.sqrt (1 - ‖cInner ψ (γ t)‖ ^ 2) *
        Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) := by
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have hγ : cNormSq (γ t) = 1 := hunit t htIcc
  let u : ℂ := cInner ψ (γ t)
  let c : ℂ := cInner (γ t) (γ' t)
  let vperp : Fin d → ℂ := fun i => γ' t i - c * γ t i
  let wperp : Fin d → ℂ := fun i => ψ i - cInner (γ t) ψ * γ t i
  have hcre : c.re = 0 := unit_curve_inner_re_zero γ γ' hunit hderiv ht
  have hdecomp : cInner ψ (γ' t) = c * u + cInner wperp vperp := by
    have hperp_γ : cInner (γ t) vperp = 0 := by
      unfold cInner vperp
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h2 : (∑ i : Fin d, star (γ t i) * (c * γ t i)) = c * cInner (γ t) (γ t) := by
        unfold cInner; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h2, cInner_self (γ t), hγ]
      simp [c, cInner]
    have hwv : cInner wperp vperp = cInner ψ vperp := by
      unfold cInner wperp
      simp only [star_sub, star_mul, sub_mul, Finset.sum_sub_distrib]
      have h2 : (∑ i : Fin d, star (γ t i) * star (cInner (γ t) ψ) * vperp i) =
          star (cInner (γ t) ψ) * cInner (γ t) vperp := by
        unfold cInner; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h2, hperp_γ, mul_zero, sub_zero]
    rw [hwv]
    unfold cInner vperp u
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h2 : (∑ i : Fin d, star (ψ i) * (c * γ t i)) = c * ∑ i : Fin d, star (ψ i) * γ t i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h2]
    unfold cInner
    ring
  have hpure : (star u * (c * u)).re = 0 := by
    have heq : star u * (c * u) = c * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm (star u) c, mul_assoc, mul_comm (star u),
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hcre]
    ring
  have hre_eq : (star u * cInner ψ (γ' t)).re = (star u * cInner wperp vperp).re := by
    rw [hdecomp, mul_add, Complex.add_re, hpure, zero_add]
  have hw_norm : cNormSq wperp = 1 - ‖u‖ ^ 2 := by
    have hc : ‖cInner (γ t) ψ‖ = ‖u‖ := by
      rw [← cInner_conj ψ (γ t), norm_star]
    rw [cNormSq_sub_proj (γ t) ψ hγ, hψ, hc]
  have hv_norm : cNormSq vperp = fubiniStudyNormSq (γ t) (γ' t) :=
    (fubiniStudyNormSq_eq_perp (γ t) (γ' t) hγ).symm
  have hcs : ‖cInner wperp vperp‖ ≤
      Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) := by
    have hsq := norm_cInner_sq_le wperp vperp
    rw [hw_norm, hv_norm] at hsq
    have h1 : 0 ≤ 1 - ‖u‖ ^ 2 := by
      have := norm_cInner_le_one ψ (γ t) hψ hγ
      nlinarith [norm_nonneg u]
    have h2 : 0 ≤ fubiniStudyNormSq (γ t) (γ' t) := fubiniStudyNormSq_nonneg (γ t) (γ' t) hγ
    have hprod : (Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))) ^ 2 =
        (1 - ‖u‖ ^ 2) * fubiniStudyNormSq (γ t) (γ' t) := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hprod_nonneg : 0 ≤ Real.sqrt (1 - ‖u‖ ^ 2) *
        Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (cInner wperp vperp)]
  have hre_le : |(star u * cInner wperp vperp).re| ≤ ‖u‖ * ‖cInner wperp vperp‖ := by
    calc
      |(star u * cInner wperp vperp).re| ≤ ‖star u * cInner wperp vperp‖ :=
        Complex.abs_re_le_norm _
      _ = ‖u‖ * ‖cInner wperp vperp‖ := by rw [norm_mul, norm_star]
  calc
    |2 * (star u * cInner ψ (γ' t)).re|
      = 2 * |(star u * cInner wperp vperp).re| := by rw [hre_eq, abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 2 * (‖u‖ * ‖cInner wperp vperp‖) := by linarith
    _ ≤ 2 * (‖u‖ * (Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)))) := by
        have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
        nlinarith
    _ = 2 * ‖u‖ * Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) := by
        ring

/-- **First-principles Fubini–Study variational bound (Appendix B.3 Lemma 1 & Def. 12)**:
for any `C¹` unit-norm curve `γ : [0, 1] → ℂ^d`, the Fubini–Study angle between its
endpoints is bounded above by its Fubini–Study arc length
`arccos |⟨γ(0) | γ(1)⟩| ≤ ∫₀¹ √⟨γ'(t) | γ'(t)⟩_g dt`. -/
theorem fubiniStudy_dist_le_curve_length {d : ℕ} (γ γ' : ℝ → Fin d → ℂ)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, cNormSq (γ t) = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t)
    (hcont : ContinuousOn (fun t => Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))) (Set.Icc 0 1)) :
    Real.arccos ‖cInner (γ 0) (γ 1)‖ ≤
      ∫ t in (0 : ℝ)..1, Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) := by
  have hψ : cNormSq (γ 0) = 1 := hunit 0 ⟨le_refl 0, zero_le_one⟩
  have hspeed : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Real.arccos (Real.sqrt ((1 - ε) * ‖cInner (γ 0) (γ 1)‖ ^ 2 + ε / 2)) -
        Real.arccos (Real.sqrt ((1 - ε) * 1 + ε / 2)) ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) := by
    intro ε hε0 hε1
    let q : ℝ → ℝ := fun t => (1 - ε) * ‖cInner (γ 0) (γ t)‖ ^ 2 + ε / 2
    let h : ℝ → ℝ := fun t => Real.arccos (Real.sqrt (q t))
    let spd : ℝ → ℝ := fun t => Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))
    let F : ℝ → ℝ := fun t => h t - ∫ s in (0 : ℝ)..t, spd s
    have hq_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ε / 2 ≤ q t ∧ q t ≤ 1 - ε / 2 := by
      intro t ht
      have hu1 : ‖cInner (γ 0) (γ t)‖ ^ 2 ≤ 1 := by
        have := norm_cInner_le_one (γ 0) (γ t) hψ (hunit t ht)
        nlinarith [norm_nonneg (cInner (γ 0) (γ t))]
      have hu0 : 0 ≤ ‖cInner (γ 0) (γ t)‖ ^ 2 := sq_nonneg _
      constructor <;> dsimp [q] <;> nlinarith
    have hq_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt q ((1 - ε) * (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)) t := by
      intro t ht
      have h1 := hasDerivAt_norm_cInner_sq (γ 0) γ γ' t (hderiv t ht)
      simpa [q] using (h1.const_mul (1 - ε)).add_const (ε / 2)
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt h
          (-((1 - ε) * (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)) /
            (2 * Real.sqrt (q t) * Real.sqrt (1 - q t))) t := by
      intro t ht
      have hb := hq_bounds t ht
      have hqpos : 0 < q t := by linarith
      have h1mq : 0 < 1 - q t := by linarith
      have hsqrt_lt : Real.sqrt (q t) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      have hsqrt_gt : -1 < Real.sqrt (q t) := by
        linarith [Real.sqrt_nonneg (q t)]
      have hd_sqrt : HasDerivAt (fun s => Real.sqrt (q s))
          (((1 - ε) * (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)) /
            (2 * Real.sqrt (q t))) t := by
        have := (hq_deriv t ht).sqrt hqpos.ne'
        simpa [div_eq_mul_inv] using this
      have hd_arccos := (Real.hasDerivAt_arccos hsqrt_gt.ne' hsqrt_lt.ne).comp t hd_sqrt
      convert hd_arccos using 1
      · rfl
      · rw [Real.sq_sqrt hqpos.le]
        ring
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
        fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
      have hint_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, spd s) (Set.Icc 0 1) := by
        have hint : IntervalIntegrable spd MeasureTheory.volume 0 1 :=
          hcont.intervalIntegrable_of_Icc zero_le_one
        have hcont_u : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, spd s) (Set.uIcc 0 1) :=
          intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
        rwa [Set.uIcc_of_le zero_le_one] at hcont_u
      exact hh_cont.sub hint_cont
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F
          (-((1 - ε) * (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)) /
            (2 * Real.sqrt (q t) * Real.sqrt (1 - q t)) - spd t) t := by
      intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      have h1 := hh_deriv t htIcc
      have hint_t : IntervalIntegrable spd MeasureTheory.volume 0 t :=
        (hcont.mono (Set.Icc_subset_Icc_right htIcc.2)).intervalIntegrable_of_Icc htIcc.1
      have hmeas : StronglyMeasurableAtFilter spd (nhds t) MeasureTheory.volume := by
        rw [← nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds ht.1 ht.2)]
        exact (hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo t
      have hct : ContinuousAt spd t :=
        hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have h2 := intervalIntegral.integral_hasDerivAt_right hint_t hmeas hct
      exact h1.sub h2
    have hF_anti : AntitoneOn F (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hF_cont
      · intro t ht
        rw [interior_Icc] at ht
        exact (hF_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hF_deriv t ht).deriv]
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
        have hb := hq_bounds t htIcc
        have hqpos : 0 < q t := by linarith
        have h1mq : 0 < 1 - q t := by linarith
        have hden_pos : 0 < 2 * Real.sqrt (q t) * Real.sqrt (1 - q t) := by positivity
        have hbd := overlap_sq_deriv_bound (γ 0) hψ γ γ' hunit hderiv ht
        have h1me : 0 < 1 - ε := by linarith
        have hu_le : (1 - ε) * ‖cInner (γ 0) (γ t)‖ ^ 2 ≤ q t := by
          change (1 - ε) * ‖cInner (γ 0) (γ t)‖ ^ 2 ≤ (1 - ε) * ‖cInner (γ 0) (γ t)‖ ^ 2 + ε / 2
          linarith
        have h1mu_le : (1 - ε) * (1 - ‖cInner (γ 0) (γ t)‖ ^ 2) ≤ 1 - q t := by
          change (1 - ε) * (1 - ‖cInner (γ 0) (γ t)‖ ^ 2) ≤
            1 - ((1 - ε) * ‖cInner (γ 0) (γ t)‖ ^ 2 + ε / 2)
          linarith
        have h1mu_nn : 0 ≤ 1 - ‖cInner (γ 0) (γ t)‖ ^ 2 := by
          have := norm_cInner_le_one (γ 0) (γ t) hψ (hunit t htIcc)
          nlinarith [norm_nonneg (cInner (γ 0) (γ t))]
        have hsqrt1 : Real.sqrt (1 - ε) * ‖cInner (γ 0) (γ t)‖ ≤ Real.sqrt (q t) := by
          calc
            Real.sqrt (1 - ε) * ‖cInner (γ 0) (γ t)‖
              = Real.sqrt ((1 - ε) * ‖cInner (γ 0) (γ t)‖ ^ 2) := by
                  rw [Real.sqrt_mul h1me.le, Real.sqrt_sq (norm_nonneg _)]
            _ ≤ Real.sqrt (q t) := Real.sqrt_le_sqrt hu_le
        have hsqrt2 : Real.sqrt (1 - ε) * Real.sqrt (1 - ‖cInner (γ 0) (γ t)‖ ^ 2) ≤
            Real.sqrt (1 - q t) := by
          calc
            Real.sqrt (1 - ε) * Real.sqrt (1 - ‖cInner (γ 0) (γ t)‖ ^ 2)
              = Real.sqrt ((1 - ε) * (1 - ‖cInner (γ 0) (γ t)‖ ^ 2)) :=
                  (Real.sqrt_mul h1me.le _).symm
            _ ≤ Real.sqrt (1 - q t) := Real.sqrt_le_sqrt h1mu_le
        have hprod_ge : (1 - ε) * ‖cInner (γ 0) (γ t)‖ * Real.sqrt (1 - ‖cInner (γ 0) (γ t)‖ ^ 2) ≤
            Real.sqrt (q t) * Real.sqrt (1 - q t) := by
          have hmul := mul_le_mul hsqrt1 hsqrt2 (by positivity) (Real.sqrt_nonneg _)
          calc
            (1 - ε) * ‖cInner (γ 0) (γ t)‖ * Real.sqrt (1 - ‖cInner (γ 0) (γ t)‖ ^ 2)
              = (Real.sqrt (1 - ε) * Real.sqrt (1 - ε)) * ‖cInner (γ 0) (γ t)‖ *
                  Real.sqrt (1 - ‖cInner (γ 0) (γ t)‖ ^ 2) := by
                  rw [Real.mul_self_sqrt h1me.le]
            _ = (Real.sqrt (1 - ε) * ‖cInner (γ 0) (γ t)‖) *
                  (Real.sqrt (1 - ε) * Real.sqrt (1 - ‖cInner (γ 0) (γ t)‖ ^ 2)) := by ring
            _ ≤ Real.sqrt (q t) * Real.sqrt (1 - q t) := hmul
        have hnum_le : -((1 - ε) * (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)) ≤
            2 * Real.sqrt (q t) * Real.sqrt (1 - q t) * spd t := by
          have habs := neg_le_abs
            (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)
          have hspd_nn : 0 ≤ spd t := Real.sqrt_nonneg _
          have h1 : -((1 - ε) * (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)) ≤
              (1 - ε) * (2 * ‖cInner (γ 0) (γ t)‖ * Real.sqrt (1 - ‖cInner (γ 0) (γ t)‖ ^ 2) *
                spd t) := by nlinarith
          nlinarith
        have hdiv_le : -((1 - ε) * (2 * (star (cInner (γ 0) (γ t)) * cInner (γ 0) (γ' t)).re)) /
            (2 * Real.sqrt (q t) * Real.sqrt (1 - q t)) ≤ spd t :=
          (div_le_iff₀ hden_pos).mpr (by linarith)
        linarith
    have hF_le : F 1 ≤ F 0 :=
      hF_anti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
    have h0_eq : ‖cInner (γ 0) (γ 0)‖ ^ 2 = 1 := by
      rw [cInner_self (γ 0), hψ]; simp
    have hint0 : (∫ s in (0 : ℝ)..0, spd s) = 0 := intervalIntegral.integral_same
    dsimp only [F, h, q] at hF_le
    rw [h0_eq, hint0, sub_zero] at hF_le
    linarith
  -- Pass to the limit ε_k = 1 / (k + 4) → 0⁺.
  let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 4)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds 0) := by
    convert tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 3) using 1 <;>
      first | exact inferInstance | (funext k; dsimp [seq]; push_cast; ring)
  have hlim_lhs : Filter.Tendsto
      (fun k : ℕ =>
        Real.arccos (Real.sqrt ((1 - seq k) * ‖cInner (γ 0) (γ 1)‖ ^ 2 + seq k / 2)) -
        Real.arccos (Real.sqrt ((1 - seq k) * 1 + seq k / 2)))
      Filter.atTop (nhds (Real.arccos ‖cInner (γ 0) (γ 1)‖)) := by
    have h1 : Filter.Tendsto
        (fun k : ℕ => Real.arccos (Real.sqrt ((1 - seq k) * ‖cInner (γ 0) (γ 1)‖ ^ 2 + seq k / 2)))
        Filter.atTop (nhds (Real.arccos (Real.sqrt ((1 - 0) * ‖cInner (γ 0) (γ 1)‖ ^ 2 + 0 / 2)))) :=
      (Real.continuous_arccos.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        (((tendsto_const_nhds.sub hseq_tendsto).mul tendsto_const_nhds).add
          (hseq_tendsto.div_const 2))
    have h2 : Filter.Tendsto
        (fun k : ℕ => Real.arccos (Real.sqrt ((1 - seq k) * 1 + seq k / 2)))
        Filter.atTop (nhds (Real.arccos (Real.sqrt ((1 - 0) * 1 + 0 / 2)))) :=
      (Real.continuous_arccos.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        (((tendsto_const_nhds.sub hseq_tendsto).mul tendsto_const_nhds).add
          (hseq_tendsto.div_const 2))
    have hsub := h1.sub h2
    convert hsub using 1
    simp [Real.sqrt_sq (norm_nonneg _)]
  refine le_of_tendsto hlim_lhs (Filter.Eventually.of_forall fun k => ?_)
  have hk0 : 0 < seq k := by
    dsimp [seq]; positivity
  have hk1 : seq k < 1 / 2 := by
    dsimp [seq]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact hspeed (seq k) hk0 hk1

/-- **Appendix B.6, Lemma 4 (Eqs. (B52), (B54))**:
the infidelity `1 - |⟨γ(0) | γ(1)⟩|` between the endpoints of any `C¹` unit-norm
curve `γ : [0, 1] → ℂ^d` is bounded above by its Fubini–Study curve length. -/
theorem lemma4_infidelity_le_curve_length {d : ℕ} (γ γ' : ℝ → Fin d → ℂ)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, cNormSq (γ t) = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t)
    (hcont : ContinuousOn (fun t => Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))) (Set.Icc 0 1)) :
    1 - ‖cInner (γ 0) (γ 1)‖ ≤
      ∫ t in (0 : ℝ)..1, Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) := by
  have h1 := one_sub_le_arccos ‖cInner (γ 0) (γ 1)‖ (norm_nonneg _)
    (norm_cInner_le_one (γ 0) (γ 1) (hunit 0 ⟨le_refl 0, zero_le_one⟩)
      (hunit 1 ⟨zero_le_one, le_refl 1⟩))
  exact le_trans h1 (fubiniStudy_dist_le_curve_length γ γ' hunit hderiv hcont)

/-- **Appendix B.6, Lemma 4 + Fact 1 (Eq. (B58))**:
for a constant-speed geodesic (`⟨γ̇(t)|γ̇(t)⟩_g = c` for all `t ∈ [0, 1]`),
`1 - |⟨γ(0) | γ(1)⟩| ≤ √c`. -/
theorem lemma4_infidelity_le_const_speed {d : ℕ} (γ γ' : ℝ → Fin d → ℂ) (c : ℝ)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, cNormSq (γ t) = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t)
    (hspeed : ∀ t ∈ Set.Icc (0 : ℝ) 1, fubiniStudyNormSq (γ t) (γ' t) = c) :
    1 - ‖cInner (γ 0) (γ 1)‖ ≤ Real.sqrt c := by
  have hcont : ContinuousOn (fun t => Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))) (Set.Icc 0 1) := by
    refine ContinuousOn.congr (f := fun _ => Real.sqrt c) continuousOn_const ?_
    intro t ht
    change Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) = Real.sqrt c
    rw [hspeed t ht]
  have hle := lemma4_infidelity_le_curve_length γ γ' hunit hderiv hcont
  have hint : (∫ t in (0 : ℝ)..1, Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))) = Real.sqrt c := by
    have hcongr : Set.EqOn (fun t => Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)))
        (fun _ => Real.sqrt c) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      change Real.sqrt (fubiniStudyNormSq (γ t) (γ' t)) = Real.sqrt c
      rw [hspeed t ht]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp
  rwa [hint] at hle

/-- **Sharpened quadratic Lemma 4**: using `1 - cos d ≤ d² / 2` instead of `1 - cos d ≤ d`,
the infidelity is bounded by half the *squared* curve length (giving `O(1/N)` scaling
for asymptotically normal estimators rather than `O(1/√N)`). -/
theorem lemma4_infidelity_le_half_sq_curve_length {d : ℕ} (γ γ' : ℝ → Fin d → ℂ)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, cNormSq (γ t) = 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => γ s i) (γ' t i) t)
    (hcont : ContinuousOn (fun t => Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))) (Set.Icc 0 1)) :
    1 - ‖cInner (γ 0) (γ 1)‖ ≤
      (1 / 2) * (∫ t in (0 : ℝ)..1, Real.sqrt (fubiniStudyNormSq (γ t) (γ' t))) ^ 2 := by
  have h1 := one_sub_le_half_arccos_sq ‖cInner (γ 0) (γ 1)‖ (norm_nonneg _)
    (norm_cInner_le_one (γ 0) (γ 1) (hunit 0 ⟨le_refl 0, zero_le_one⟩)
      (hunit 1 ⟨zero_le_one, le_refl 1⟩))
  have h2 := fubiniStudy_dist_le_curve_length γ γ' hunit hderiv hcont
  have hnn : 0 ≤ Real.arccos ‖cInner (γ 0) (γ 1)‖ := Real.arccos_nonneg _
  nlinarith

/-! ### Part B: Fact 2, Corollary 1 (`c007`), and Erratum `e002` -/

/-- Smooth 1-parameter curve on the `n = 2, χ = 2` full-rank projective MPS manifold `M̃`
passing through the Bell state `(|00⟩ + |11⟩)/√2` at `t = 0`:
`|ψ(t)⟩ = cos(t) (|00⟩ + |11⟩)/√2 + sin(t) |01⟩`. -/
noncomputable def bellCurve (t : ℝ) : Fin 4 → ℂ :=
  ![((Real.cos t / Real.sqrt 2 : ℝ) : ℂ), (Real.sin t : ℂ), 0,
    ((Real.cos t / Real.sqrt 2 : ℝ) : ℂ)]

/-- Predicate characterizing unit-norm 2-qubit full-rank (`χ = 2`, Schmidt rank 2)
MPS vectors (`ad - bc ≠ 0`, Appendix B.4 Def. 13). -/
def isFullRankMPS2 (ψ : Fin 4 → ℂ) : Prop :=
  cNormSq ψ = 1 ∧ ψ 0 * ψ 3 - ψ 1 * ψ 2 ≠ 0

/-- **Erratum `e002` (part 1 — Corollary 1 boundary blow-up on `M̃`, PDF p. 25)**:
along the smooth full-rank `χ = 2` MPS curve `bellCurve t ∈ M̃` (`|t| < π/2`),
the `Z`-basis outcome `(I⊗I, 01)` has probability `(1/4) sin² t` vanishing at `t = 0`,
and its estimating-form component `- (d/dt) log p(t) = -2 cos t / sin t` diverges to
`∞` as `t → 0⁺`, refuting differentiability of `ω((U, b), [ψ])` on `M̃` and Fact 2's
`y log y → 0` justification. -/
theorem erratum_e002_estimating_form_blowup_on_mps_manifold :
    (∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), isFullRankMPS2 (bellCurve t)) ∧
      ‖bellCurve 0 1‖ ^ 2 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun s => -Real.log ((1 / 4 : ℝ) * ‖bellCurve s 1‖ ^ 2))
          (-2 * Real.cos t / Real.sin t) t) ∧
      (∀ M : ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), |(-2 * Real.cos t / Real.sin t)| > M) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfull : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), isFullRankMPS2 (bellCurve t) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · unfold cNormSq bellCurve
      rw [Fin.sum_univ_four]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Complex.norm_real, norm_zero, Real.norm_eq_abs, sq_abs]
      have hdiv : (Real.cos t / Real.sqrt 2) ^ 2 = (Real.cos t) ^ 2 / 2 := by
        rw [div_pow, hsq2]
      rw [hdiv]
      linarith [Real.sin_sq_add_cos_sq t]
    · unfold bellCurve
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        mul_zero, sub_zero]
      have hcos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
      have hpos : Real.cos t / Real.sqrt 2 ≠ 0 := div_ne_zero hcos (by positivity)
      exact mul_ne_zero (by exact_mod_cast hpos) (by exact_mod_cast hpos)
  have hzero : ‖bellCurve 0 1‖ ^ 2 = 0 := by simp [bellCurve]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun s => -Real.log ((1 / 4 : ℝ) * ‖bellCurve s 1‖ ^ 2))
        (-2 * Real.cos t / Real.sin t) t := by
    intro t ht
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have heq : (fun s => -Real.log ((1 / 4 : ℝ) * ‖bellCurve s 1‖ ^ 2)) =
        fun s => -Real.log ((1 / 4 : ℝ) * (Real.sin s) ^ 2) := by
      funext s
      simp only [bellCurve, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [heq]
    have hinner : HasDerivAt (fun s => (1 / 4 : ℝ) * (Real.sin s) ^ 2)
        ((1 / 4 : ℝ) * (2 * Real.sin t * Real.cos t)) t := by
      have hd := (Real.hasDerivAt_sin t).pow 2
      convert hd.const_mul (1 / 4 : ℝ) using 1
      ring
    have hpos : (1 / 4 : ℝ) * (Real.sin t) ^ 2 ≠ 0 := by positivity
    have hlog := (hinner.log hpos).neg
    convert hlog using 1
    field_simp [hsin.ne']
  have hunb : ∀ M : ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      |(-2 * Real.cos t / Real.sin t)| > M := by
    intro M
    let t : ℝ := min (Real.pi / 4) (1 / (max M 0 + 2))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le1 : t ≤ Real.pi / 4 := min_le_left _ _
    have ht_le2 : t ≤ 1 / (max M 0 + 2) := min_le_right _ _
    have ht_lt : t < Real.pi / 2 := by linarith [Real.pi_pos]
    refine ⟨t, ⟨ht_pos, ht_lt⟩, ?_⟩
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have hsin_le : Real.sin t ≤ t := Real.sin_le ht_pos.le
    have hcos_ge : 1 / 2 ≤ Real.cos t := by
      have hpi4 : Real.cos (Real.pi / 4) ≤ Real.cos t :=
        Real.antitoneOn_cos ⟨ht_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ ht_le1
      rw [Real.cos_pi_div_four] at hpi4
      have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hval_ge : 2 * Real.cos t / Real.sin t ≥ 1 / t := by
      rw [ge_iff_le, div_le_div_iff₀ ht_pos hsin_pos]
      nlinarith
    have hinv_gt : 1 / t > M := by
      have h1 : max M 0 + 2 ≤ 1 / t := by
        rw [le_div_iff₀ ht_pos]
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < max M 0 + 2)).mp ht_le2
        linarith
      linarith [le_max_left M 0]
    have habs : |(-2 * Real.cos t / Real.sin t)| = 2 * Real.cos t / Real.sin t := by
      have hpos : 0 < 2 * Real.cos t / Real.sin t := by positivity
      rw [show -2 * Real.cos t / Real.sin t = -(2 * Real.cos t / Real.sin t) by ring,
        abs_neg, abs_of_pos hpos]
    linarith
  exact ⟨hfull, hzero, hderiv, hunb⟩

/-- **Erratum `e002` (part 2 — Fact 2 Eq. (B40) spurious `1/|S|` factor, PDF p. 24)**:
Eq. (B40) inserts `1/|S|` into `E_{x ~ P_θ}[ω(x, θ)]` and asserts `(1/|S|) ∑_{x ∈ S} P_θ[x] = 1`,
which is false for every finite sample space with `|S| ≥ 2`. -/
theorem erratum_e002_fact2_spurious_cardinality_factor {S : Type*} [Fintype S]
    (hcard : 2 ≤ Fintype.card S) (P : S → ℝ) (hsum : ∑ x : S, P x = 1) :
    (1 / (Fintype.card S : ℝ)) * (∑ x : S, P x) ≠ 1 := by
  rw [hsum, mul_one]
  have hge : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (Fintype.card S : ℝ) := by linarith
  intro h
  have := (div_eq_one_iff_eq hpos.ne').mp h
  linarith

/-- **Repaired Fact 2 & Corollary 1 (`c007`)**:
on the strictly positive-probability locus (`∀ x, P 0 x > 0`), the negative log-likelihood
directional derivative `ω(x) = -(d/dt)|_{t=0} log P_t(x)` is well-defined and satisfies
the exact score identity `∑_x P_0(x) ω(x) = 0` (without any spurious `1/|S|` factor). -/
theorem repaired_fact2_score_expectation_zero {S : Type*} [Fintype S]
    (P : ℝ → S → ℝ) (P' : S → ℝ)
    (hsum : ∀ t : ℝ, ∑ x : S, P t x = 1)
    (hpos : ∀ x : S, 0 < P 0 x)
    (hderiv : ∀ x : S, HasDerivAt (fun t => P t x) (P' x) 0) :
    (∀ x : S, HasDerivAt (fun t => -Real.log (P t x)) (-(P' x / P 0 x)) 0) ∧
      ∑ x : S, P 0 x * (-(P' x / P 0 x)) = 0 := by
  constructor
  · intro x
    exact ((hderiv x).log (hpos x).ne').neg
  · have hsum_deriv : HasDerivAt (fun t => ∑ x : S, P t x) (∑ x : S, P' x) 0 := by
      simpa using HasDerivAt.fun_sum (fun x (_ : x ∈ Finset.univ) => hderiv x)
    have hconst_deriv : HasDerivAt (fun t => ∑ x : S, P t x) 0 0 := by
      have : (fun t => ∑ x : S, P t x) = fun _ => (1 : ℝ) := funext hsum
      rw [this]; exact hasDerivAt_const 0 (1 : ℝ)
    have hsum_zero : ∑ x : S, P' x = 0 := hsum_deriv.unique hconst_deriv
    have hsimp : ∀ x : S, P 0 x * (-(P' x / P 0 x)) = -P' x := by
      intro x; have hx := (hpos x).ne'; field_simp [hx]
    simp_rw [hsimp, Finset.sum_neg_distrib, hsum_zero, neg_zero]

/-- Ray-invariant projective probability `|⟨u|ψ⟩|² / ‖ψ‖²` is unchanged under nonzero
complex rescaling `|ψ⟩ ↦ c |ψ⟩` (needed to make Corollary 1 well-defined on projective rays). -/
theorem projective_born_prob_scale_invariant {d : ℕ} (u ψ : Fin d → ℂ) (c : ℂ) (hc : c ≠ 0) :
    ‖cInner u (fun i => c * ψ i)‖ ^ 2 / cNormSq (fun i => c * ψ i) =
      ‖cInner u ψ‖ ^ 2 / cNormSq ψ := by
  have h1 : cInner u (fun i => c * ψ i) = c * cInner u ψ := by
    unfold cInner; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have h2 : cNormSq (fun i => c * ψ i) = ‖c‖ ^ 2 * cNormSq ψ := by
    unfold cNormSq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [norm_mul, mul_pow]
  rw [h1, h2, norm_mul, mul_pow]
  have hcn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  exact mul_div_mul_left (‖cInner u ψ‖ ^ 2) (cNormSq ψ) hcn

/-! ### Part C: Proposition 1 (`c008`) and Erratum `e003` -/

/-- **Erratum `e003` (part 1 — Non-existence of finite-`N` NLL minimizers on `M̃`, PDF p. 26)**:
for `n = 2, χ = 2`, the full-rank MPS manifold `M̃` excludes product states (Schmidt rank 1),
such as `|00⟩ = (I⊗I)† |00⟩`. Thus for `N = 1` sample `(I⊗I, 00)` (and for any `N ≥ 1` on the
positive-probability constant-sample event), `-log |⟨00|ψ⟩|²` has infimum `0` on `M̃` yet is
strictly positive on every `ψ ∈ M̃`, so NO minimizer exists in `M̃`. -/
theorem erratum_e003_no_nll_minimizer_on_full_rank_mps :
    (∀ ψ : Fin 4 → ℂ, isFullRankMPS2 ψ → ‖ψ 0‖ ^ 2 < 1) ∧
      (∀ ψ : Fin 4 → ℂ, isFullRankMPS2 ψ → ψ 0 ≠ 0 → 0 < -Real.log (‖ψ 0‖ ^ 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ ψ : Fin 4 → ℂ, isFullRankMPS2 ψ ∧ ψ 0 ≠ 0 ∧
        -Real.log (‖ψ 0‖ ^ 2) < ε) ∧
      ¬ ∃ ψ : Fin 4 → ℂ, isFullRankMPS2 ψ ∧ ψ 0 ≠ 0 ∧
        ∀ φ : Fin 4 → ℂ, isFullRankMPS2 φ → φ 0 ≠ 0 →
          -Real.log (‖ψ 0‖ ^ 2) ≤ -Real.log (‖φ 0‖ ^ 2) := by
  have hlt1 : ∀ ψ : Fin 4 → ℂ, isFullRankMPS2 ψ → ‖ψ 0‖ ^ 2 < 1 := by
    intro ψ ⟨hnorm, hdet⟩
    unfold cNormSq at hnorm
    rw [Fin.sum_univ_four] at hnorm
    by_contra hge
    push Not at hge
    have h1 : ‖ψ 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ 1‖, sq_nonneg ‖ψ 2‖, sq_nonneg ‖ψ 3‖]
    have h2 : ‖ψ 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ 1‖, sq_nonneg ‖ψ 2‖, sq_nonneg ‖ψ 3‖]
    have h3 : ‖ψ 3‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ 1‖, sq_nonneg ‖ψ 2‖, sq_nonneg ‖ψ 3‖]
    have hψ1 : ψ 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ 1)])
    have hψ3 : ψ 3 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ 3)])
    apply hdet
    simp [hψ1, hψ3]
  have hpos : ∀ ψ : Fin 4 → ℂ, isFullRankMPS2 ψ → ψ 0 ≠ 0 → 0 < -Real.log (‖ψ 0‖ ^ 2) := by
    intro ψ hfull h0
    have hlt := hlt1 ψ hfull
    have hsqpos : 0 < ‖ψ 0‖ ^ 2 := by positivity
    have hlog : Real.log (‖ψ 0‖ ^ 2) < 0 := Real.log_neg hsqpos hlt
    linarith
  have hinf : ∀ ε : ℝ, 0 < ε → ∃ ψ : Fin 4 → ℂ, isFullRankMPS2 ψ ∧ ψ 0 ≠ 0 ∧
      -Real.log (‖ψ 0‖ ^ 2) < ε := by
    intro ε hε
    let p : ℝ := (1 + Real.exp (-ε)) / 2
    have hexp_lt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-ε) := Real.exp_pos _
    have hp_gt : Real.exp (-ε) < p := by dsimp [p]; linarith
    have hp_lt : p < 1 := by dsimp [p]; linarith
    have hp_pos : 0 < p := lt_trans hexp_pos hp_gt
    let ψ : Fin 4 → ℂ := ![(Real.sqrt p : ℂ), 0, 0, (Real.sqrt (1 - p) : ℂ)]
    refine ⟨ψ, ⟨?_, ?_⟩, ?_, ?_⟩
    · unfold cNormSq ψ
      rw [Fin.sum_univ_four]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Complex.norm_real, norm_zero, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp_pos.le,
        Real.sq_sqrt (by linarith : 0 ≤ 1 - p)]
      ring
    · unfold ψ
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        mul_zero, sub_zero]
      have h1 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      have h2 : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      exact mul_ne_zero (by exact_mod_cast h1) (by exact_mod_cast h2)
    · unfold ψ
      simp only [Matrix.cons_val_zero]
      have h1 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      exact_mod_cast h1
    · have hnorm0 : ‖ψ 0‖ ^ 2 = p := by
        simp [ψ, Real.sq_sqrt hp_pos.le]
      rw [hnorm0]
      have hlog : -ε < Real.log p := by
        rw [← Real.log_exp (-ε)]
        exact Real.log_lt_log hexp_pos hp_gt
      linarith
  refine ⟨hlt1, hpos, hinf, ?_⟩
  rintro ⟨ψ, hfull, h0, hmin⟩
  have hv := hpos ψ hfull h0
  rcases hinf (-Real.log (‖ψ 0‖ ^ 2)) hv with ⟨φ, hφfull, hφ0, hφlt⟩
  linarith [hmin φ hφfull hφ0]

/-- **Erratum `e003` (part 2 — Non-existence of stationary points `ω = 0` on `M̃`)**:
at EVERY `ψ ∈ M̃` with `ψ 0 ≠ 0`, moving along the smooth unit-norm curve in `M̃`
toward `|00⟩` strictly decreases `-log |⟨00|ψ⟩|²` with nonzero directional derivative
`-2 √(1 - |ψ₀|²) / |ψ₀| < 0`, refuting `∑_{i=1}^N ω((U_i, b_i), [ψ̂^(N)]) = 0` in Proposition 1. -/
theorem erratum_e003_no_stationary_point_on_full_rank_mps (ψ : Fin 4 → ℂ)
    (hfull : isFullRankMPS2 ψ) (h0 : ψ 0 ≠ 0) :
    let r : ℝ := ‖ψ 0‖
    ∃ (γ : ℝ → Fin 4 → ℂ),
      γ 0 = ψ ∧
      (∀ t, cNormSq (γ t) = 1) ∧
      HasDerivAt (fun t => -Real.log (‖γ t 0‖ ^ 2)) (-2 * Real.sqrt (1 - r ^ 2) / r) 0 ∧
      -2 * Real.sqrt (1 - r ^ 2) / r < 0 := by
  intro r
  have hr_pos : 0 < r := norm_pos_iff.mpr h0
  have hr_sq_lt : r ^ 2 < 1 := erratum_e003_no_nll_minimizer_on_full_rank_mps.1 ψ hfull
  have h1mr_pos : 0 < 1 - r ^ 2 := by linarith
  let s : ℝ := Real.sqrt (1 - r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mr_pos
  have hs_sq : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1mr_pos.le
  -- Unit vector `u` aligned in phase with `ψ 0` on coordinate 0: `u = (ψ 0 / ‖ψ 0‖) |00⟩`.
  let phase : ℂ := ψ 0 / (r : ℂ)
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp [phase]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      div_self hr_pos.ne']
  let u : Fin 4 → ℂ := ![phase, 0, 0, 0]
  have hu_norm : cNormSq u = 1 := by
    unfold cNormSq u; rw [Fin.sum_univ_four]; simp [hphase_norm]
  have hinner_ψu : cInner ψ u = (r : ℂ) := by
    unfold cInner u
    rw [Fin.sum_univ_four]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      mul_zero, add_zero]
    dsimp [phase]
    rw [mul_div_assoc', mul_comm (starRingEnd ℂ (ψ 0)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    push_cast
    field_simp [hrc]
    rfl
  -- Unit tangent vector `w = (u - r ψ) / s`, orthogonal to `ψ`.
  let w : Fin 4 → ℂ := fun i => ((1 / s : ℝ) : ℂ) * (u i - (r : ℂ) * ψ i)
  have hw_norm : cNormSq w = 1 := by
    have hsub := cNormSq_sub_proj ψ u hfull.1
    rw [hinner_ψu, hu_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hsub
    unfold cNormSq w
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hs_pos), mul_pow, ← Finset.mul_sum]
    change (1 / s) ^ 2 * cNormSq (fun i => u i - (r : ℂ) * ψ i) = 1
    rw [hsub, one_div_pow, hs_sq]
    field_simp [h1mr_pos.ne']
  have hψw_zero : cInner ψ w = 0 := by
    unfold cInner w
    have hfac : (∑ i : Fin 4, star (ψ i) * (((1 / s : ℝ) : ℂ) * (u i - (r : ℂ) * ψ i))) =
        ((1 / s : ℝ) : ℂ) * (cInner ψ u - (r : ℂ) * cInner ψ ψ) := by
      unfold cInner
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
    rw [hfac, hinner_ψu, cInner_self ψ, hfull.1]
    simp
  let γ : ℝ → Fin 4 → ℂ := fun t i => (Real.cos t : ℂ) * ψ i + (Real.sin t : ℂ) * w i
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · funext i; simp [γ]
  · intro t
    have hc : ((cNormSq (γ t) : ℝ) : ℂ) = 1 := by
      rw [← cInner_self]
      unfold cInner γ
      have hexp :
          (∑ i : Fin 4, star ((Real.cos t : ℂ) * ψ i + (Real.sin t : ℂ) * w i) *
            ((Real.cos t : ℂ) * ψ i + (Real.sin t : ℂ) * w i)) =
          (Real.cos t : ℂ) ^ 2 * cInner ψ ψ + (Real.sin t : ℂ) ^ 2 * cInner w w +
            (Real.cos t : ℂ) * (Real.sin t : ℂ) * (cInner ψ w + cInner w ψ) := by
        unfold cInner
        simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
          add_mul, mul_add, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin 4, star (ψ i) * (Real.cos t : ℂ) * ((Real.cos t : ℂ) * ψ i)) =
            (Real.cos t : ℂ) ^ 2 * ∑ i : Fin 4, star (ψ i) * ψ i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        have h2 : (∑ i : Fin 4, star (w i) * (Real.sin t : ℂ) * ((Real.sin t : ℂ) * w i)) =
            (Real.sin t : ℂ) ^ 2 * ∑ i : Fin 4, star (w i) * w i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        have h3 : (∑ i : Fin 4, star (ψ i) * (Real.cos t : ℂ) * ((Real.sin t : ℂ) * w i)) =
            (Real.cos t : ℂ) * (Real.sin t : ℂ) * ∑ i : Fin 4, star (ψ i) * w i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        have h4 : (∑ i : Fin 4, star (w i) * (Real.sin t : ℂ) * ((Real.cos t : ℂ) * ψ i)) =
            (Real.cos t : ℂ) * (Real.sin t : ℂ) * ∑ i : Fin 4, star (w i) * ψ i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        simp only [Complex.star_def] at h1 h2 h3 h4
        linear_combination h1 + h2 + h3 + h4
      have hwψ : cInner w ψ = 0 := by rw [← cInner_conj ψ w, hψw_zero, star_zero]
      rw [hexp, cInner_self ψ, cInner_self w, hfull.1, hw_norm, hψw_zero, hwψ]
      simp only [Complex.ofReal_one, mul_one, add_zero, mul_zero]
      have hsc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq t
      exact hsc
    exact_mod_cast hc
  · -- Compute `‖γ t 0‖² = (r cos t + s sin t)²` explicitly!
    have hγ0 : ∀ t : ℝ, ‖γ t 0‖ ^ 2 = (r * Real.cos t + s * Real.sin t) ^ 2 := by
      intro t
      have hψ0_eq : ψ 0 = (r : ℂ) * phase := by
        dsimp [phase]
        have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        field_simp [hrc]
      have hw0 : w 0 = (s : ℂ) * phase := by
        dsimp [w, u]
        rw [hψ0_eq]
        have hssq : (s : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by exact_mod_cast hs_sq
        have hs_inv : ((1 / s : ℝ) : ℂ) * (s : ℂ) = 1 := by
          exact_mod_cast one_div_mul_cancel hs_pos.ne'
        linear_combination -((1 / s : ℝ) : ℂ) * phase * hssq + (s : ℂ) * phase * hs_inv
      have hcomb : γ t 0 = ((r * Real.cos t + s * Real.sin t : ℝ) : ℂ) * phase := by
        dsimp [γ]
        rw [hψ0_eq, hw0]
        push_cast
        ring
      rw [hcomb, norm_mul, hphase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hγ0]
    have hlin : HasDerivAt (fun t => r * Real.cos t + s * Real.sin t) s 0 := by
      have h1 := (Real.hasDerivAt_cos 0).const_mul r
      have h2 := (Real.hasDerivAt_sin 0).const_mul s
      convert h1.add h2 using 1
      simp
    have hsq : HasDerivAt (fun t => (r * Real.cos t + s * Real.sin t) ^ 2) (2 * r * s) 0 := by
      convert hlin.pow 2 using 1
      simp
    have hr0 : (r * Real.cos 0 + s * Real.sin 0) ^ 2 ≠ 0 := by
      simp [hr_pos.ne']
    have hlog := (hsq.log hr0).neg
    convert hlog using 1
    simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero]
    field_simp [hr_pos.ne']
    rfl
  · exact div_neg_of_neg_of_pos (by linarith) hr_pos

/-- **Erratum `e003` (part 3 — `U_XZ` is NOT tomographically complete on complex pure states)**:
the 1-qubit states `|+i⟩ = (|0⟩ + i|1⟩)/√2` and `|-i⟩ = (|0⟩ - i|1⟩)/√2` have distinct
density matrices `|+i⟩⟨+i| ≠ |-i⟩⟨-i|`, yet identical `Z`- and `X`-basis probabilities `1/2`. -/
theorem erratum_e003_xz_not_complete_on_complex_states :
    let ψp : Bool → ℂ := fun b => if b then Complex.I / (Real.sqrt 2 : ℂ) else 1 / (Real.sqrt 2 : ℂ)
    let ψm : Bool → ℂ := fun b => if b then -Complex.I / (Real.sqrt 2 : ℂ) else 1 / (Real.sqrt 2 : ℂ)
    ψp false * star (ψp true) ≠ ψm false * star (ψm true) ∧
      (∀ a b : Bool,
        ‖∑ x : Bool, ((xzGate a b x : ℝ) : ℂ) * ψp x‖ ^ 2 =
        ‖∑ x : Bool, ((xzGate a b x : ℝ) : ℂ) * ψm x‖ ^ 2) := by
  intro ψp ψm
  have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  constructor
  · intro heq
    have him := congrArg Complex.im heq
    simp only [ψp, ψm, Bool.false_eq_true, ↓reduceIte, Complex.star_def, map_div₀, map_neg,
      Complex.conj_I, Complex.conj_ofReal] at him
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hre : (1 / (Real.sqrt 2 : ℂ) * (-Complex.I / (Real.sqrt 2 : ℂ))).im = -(1 / 2) := by
      have : (1 / (Real.sqrt 2 : ℂ) * (-Complex.I / (Real.sqrt 2 : ℂ))) =
          (-(1 / 2 : ℝ) : ℂ) * Complex.I := by
        have hsqc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq
        field_simp [hrt]; simp only [hsqc]; ring_nf; norm_num
      rw [this]; simp [Complex.mul_im]
    have hre2 : (1 / (Real.sqrt 2 : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ))).im = 1 / 2 := by
      have : (1 / (Real.sqrt 2 : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ))) =
          ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        have hsqc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq
        field_simp [hrt]; simp only [hsqc]; ring_nf; norm_num
      rw [this]; simp [Complex.mul_im]
    rw [neg_neg] at him
    rw [hre, hre2] at him
    norm_num at him
  · intro a b
    have hconj : ∀ a b : Bool,
        star (∑ x : Bool, ((xzGate a b x : ℝ) : ℂ) * ψp x) =
          ∑ x : Bool, ((xzGate a b x : ℝ) : ℂ) * ψm x := by
      intro a b
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      cases x <;> simp [ψp, ψm] <;> ring
    rw [← hconj a b, norm_star]

/-- **Erratum `e003` (part 4 — `log |U|` shift between Eq. (B47) and Eq. (B49))**:
for `|U| ≥ 2`, adding `/|U|` inside `log` in Eq. (B49) increases the population NLL
by `log |U| > 0` relative to the limit of Eq. (B47). -/
theorem erratum_e003_eq_B47_B49_log_shift {S : Type*} [Fintype S]
    (Ucard : ℕ) (hU : 2 ≤ Ucard) (p q : S → ℝ) (hpsum : ∑ x : S, p x = 1)
    (hq : ∀ x : S, 0 < q x) :
    -(∑ x : S, p x * Real.log (q x / (Ucard : ℝ))) =
      -(∑ x : S, p x * Real.log (q x)) + Real.log (Ucard : ℝ) ∧
      0 < Real.log (Ucard : ℝ) := by
  have hUpos : (0 : ℝ) < (Ucard : ℝ) := by exact_mod_cast (by omega : 0 < Ucard)
  have hUgt1 : (1 : ℝ) < (Ucard : ℝ) := by exact_mod_cast (by omega : 1 < Ucard)
  constructor
  · have hsplit : ∀ x : S, p x * Real.log (q x / (Ucard : ℝ)) =
        p x * Real.log (q x) - p x * Real.log (Ucard : ℝ) := by
      intro x
      rw [Real.log_div (hq x).ne' hUpos.ne']
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hpsum, one_mul]
    ring
  · exact Real.log_pos hUgt1

/-- **Gibbs' inequality / unique population minimizer (Appendix B.6 Footnote 6 & Eq. (B50))**:
for probability distributions `p, q` on a finite space `S` with `∀ x, 0 < q x`,
the cross-entropy `H(p, q) = -∑ p_x log q_x` satisfies `H(p, p) ≤ H(p, q)`, with
equality iff `p = q`. -/
theorem gibbs_cross_entropy_unique_minimizer {S : Type*} [Fintype S]
    (p q : S → ℝ)
    (hp_nn : ∀ x : S, 0 ≤ p x) (hp_sum : ∑ x : S, p x = 1)
    (hq_pos : ∀ x : S, 0 < q x) (hq_sum : ∑ x : S, q x = 1) :
    -(∑ x : S, p x * Real.log (p x)) ≤ -(∑ x : S, p x * Real.log (q x)) ∧
      ((-(∑ x : S, p x * Real.log (p x)) = -(∑ x : S, p x * Real.log (q x))) ↔
        ∀ x : S, p x = q x) := by
  have hterm : ∀ x : S, p x * Real.log (q x) - p x * Real.log (p x) ≤ q x - p x := by
    intro x
    by_cases hpx : p x = 0
    · rw [hpx]; simp [(hq_pos x).le]
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp_nn x) (Ne.symm hpx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos x) hpx_pos)
      rw [Real.log_div (hq_pos x).ne' hpx_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
      have hrhs : p x * (q x / p x - 1) = q x - p x := by
        field_simp [hpx_pos.ne']
      linarith
  have hsum_le : ∑ x : S, (p x * Real.log (q x) - p x * Real.log (p x)) ≤ 0 := by
    calc
      ∑ x : S, (p x * Real.log (q x) - p x * Real.log (p x))
        ≤ ∑ x : S, (q x - p x) := Finset.sum_le_sum (fun x _ => hterm x)
      _ = (∑ x : S, q x) - (∑ x : S, p x) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hq_sum, hp_sum, sub_self]
  rw [Finset.sum_sub_distrib] at hsum_le
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hdiff_zero : ∑ x : S, ((q x - p x) - (p x * Real.log (q x) - p x * Real.log (p x))) = 0 := by
      simp only [Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self, zero_sub]
      linarith
    have heach_zero : ∀ x : S, (q x - p x) - (p x * Real.log (q x) - p x * Real.log (p x)) = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by linarith [hterm y])).mp hdiff_zero
        x (Finset.mem_univ x)
    intro x
    have hx := heach_zero x
    by_cases hpx : p x = 0
    · rw [hpx] at hx
      simp only [zero_mul, sub_zero, sub_self] at hx
      linarith
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp_nn x) (Ne.symm hpx)
      have hlog_eq : Real.log (q x / p x) = q x / p x - 1 := by
        rw [Real.log_div (hq_pos x).ne' hpx_pos.ne']
        have hmul : p x * (Real.log (q x) - Real.log (p x)) = p x * (q x / p x - 1) := by
          have : p x * (q x / p x - 1) = q x - p x := by field_simp [hpx_pos.ne']
          linarith
        exact mul_left_cancel₀ hpx_pos.ne' hmul
      have hratio : q x / p x = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (div_pos (hq_pos x) hpx_pos) hne
        linarith
      exact ((div_eq_one_iff_eq hpx_pos.ne').mp hratio).symm
  · intro h
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [h x]

/-- **Repaired Proposition 1 (`c008` — Compact-domain M-estimator existence & consistency)**:
on any compact subset `K` of a metric space where a continuous population NLL `L` has a
unique global minimizer `θ₀ ∈ K`:
1. Every continuous empirical loss `L_N` attains a global minimizer `θ̂_N ∈ K`.
2. Any sequence of empirical minimizers `θ̂_N ∈ K` converges in probability to `θ₀`
   whenever `sup_{θ ∈ K} |L_N(ω, θ) - L(θ)| →^p 0`. -/
theorem repaired_proposition1_compact_mle_consistency
    {Θ Ω : Type*} [MetricSpace Θ] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (K : Set Θ) (hK : IsCompact K) (θ₀ : Θ) (hθ₀ : θ₀ ∈ K)
    (L : Θ → ℝ) (hL_cont : ContinuousOn L K)
    (hL_uniq : ∀ θ ∈ K, θ ≠ θ₀ → L θ₀ < L θ)
    (LN : ℕ → Ω → Θ → ℝ)
    (θhat : ℕ → Ω → Θ)
    (hθhat_mem : ∀ N ω, θhat N ω ∈ K)
    (hθhat_min : ∀ N ω, ∀ θ ∈ K, LN N ω (θhat N ω) ≤ LN N ω θ)
    (hUlln : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun N => μ {ω | ∃ θ ∈ K, |LN N ω θ - L θ| ≥ ε})
        Filter.atTop (nhds 0)) :
    (∀ (f : Θ → ℝ), ContinuousOn f K → ∃ θ ∈ K, IsMinOn f K θ) ∧
      (∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun N => μ {ω | dist (θhat N ω) θ₀ ≥ δ}) Filter.atTop (nhds 0)) := by
  constructor
  · intro f hf
    exact hK.exists_isMinOn ⟨θ₀, hθ₀⟩ hf
  · intro δ hδ
    let A : Set Θ := K ∩ {θ | dist θ θ₀ ≥ δ}
    have hA_closed : IsClosed {θ : Θ | dist θ θ₀ ≥ δ} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hA_compact : IsCompact A := hK.inter_right hA_closed
    by_cases hA_ne : A.Nonempty
    · obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ := hA_compact.exists_isMinOn hA_ne
        (hL_cont.mono Set.inter_subset_left)
      have hθ₁_ne : θ₁ ≠ θ₀ := by
        intro heq
        have hge : dist θ₁ θ₀ ≥ δ := hθ₁_mem.2
        rw [heq, dist_self] at hge
        linarith
      let η : ℝ := L θ₁ - L θ₀
      have hη_pos : 0 < η := sub_pos.mpr (hL_uniq θ₁ hθ₁_mem.1 hθ₁_ne)
      have hsub : ∀ N : ℕ, {ω | dist (θhat N ω) θ₀ ≥ δ} ⊆
          {ω | ∃ θ ∈ K, |LN N ω θ - L θ| ≥ η / 2} := by
        intro N ω hdist
        by_contra hnot
        have h1 : |LN N ω (θhat N ω) - L (θhat N ω)| < η / 2 := by
          by_contra hge
          exact hnot ⟨θhat N ω, hθhat_mem N ω, not_lt.mp hge⟩
        have h2 : |LN N ω θ₀ - L θ₀| < η / 2 := by
          by_contra hge
          exact hnot ⟨θ₀, hθ₀, not_lt.mp hge⟩
        have hmin_le : LN N ω (θhat N ω) ≤ LN N ω θ₀ := hθhat_min N ω θ₀ hθ₀
        have hL_ge : L θ₁ ≤ L (θhat N ω) := hθ₁_min ⟨hθhat_mem N ω, hdist⟩
        have habs1 := abs_lt.mp h1
        have habs2 := abs_lt.mp h2
        linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (f := fun N => μ {ω | dist (θhat N ω) θ₀ ≥ δ})
        (g := fun _ : ℕ => (0 : ENNReal))
        (h := fun N => μ {ω | ∃ θ ∈ K, |LN N ω θ - L θ| ≥ η / 2})
        tendsto_const_nhds (hUlln (η / 2) (by linarith))
        (Filter.Eventually.of_forall fun _ => bot_le)
        (Filter.Eventually.of_forall fun N => MeasureTheory.measure_mono (hsub N))
    · have hempty : ∀ N : ℕ, {ω | dist (θhat N ω) θ₀ ≥ δ} = ∅ := by
        intro N
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hdist
        exact hA_ne ⟨θhat N ω, hθhat_mem N ω, hdist⟩
      simp_rw [hempty, MeasureTheory.measure_empty]
      exact tendsto_const_nhds

/-! ### Part D: Lemma 3, Corollary 2 (`c006`), and Erratum `e001` -/

/-- The true M-estimation sandwich covariance matrix `Σ = H⁻¹ Γ (Hᵀ)⁻¹`. -/
noncomputable def sandwichCov {r : ℕ} (H Γ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  H⁻¹ * Γ * (H.transpose)⁻¹

/-- The paper's stated covariance formula `Σ_paper = (Hᵀ)⁻¹ Γ H`
(Appendix B.5 Eq. (B44), Appendix B.6 Eq. (B51)). -/
noncomputable def paperCovFormula {r : ℕ} (H Γ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (H.transpose)⁻¹ * Γ * H

/-- **Erratum `e001` (part 1 — 1D Gaussian counterexample, Eqs. (B2)–(B4) vs (B44)/(B51))**:
for the paper's own 1D Gaussian MLE with `σ = 2` (`H = Γ = 1/σ² = 1/4`), the true
asymptotic variance is `H⁻¹ Γ H⁻¹ = σ² = 4`, whereas the paper's formula
`(Hᵀ)⁻¹ Γ H` yields `1/4 ≠ 4`. -/
theorem erratum_e001_scalar_covariance_mismatch :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => (1 / 4 : ℝ))
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => (1 / 4 : ℝ))
    sandwichCov H Γ 0 0 = 4 ∧
      paperCovFormula H Γ 0 0 = 1 / 4 ∧
      paperCovFormula H Γ ≠ sandwichCov H Γ := by
  intro H Γ
  have hdet : H.det = 1 / 4 := by simp [H]
  have hinv : H⁻¹ = Matrix.of (fun _ _ => (4 : ℝ)) := by
    have hmul : Matrix.of (fun _ _ : Fin 1 => (4 : ℝ)) * H = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [H, Matrix.mul_apply]
    exact Matrix.inv_eq_left_inv hmul
  have htr : H.transpose = H := by ext i j; fin_cases i; fin_cases j; rfl
  have hs : sandwichCov H Γ 0 0 = 4 := by
    unfold sandwichCov
    rw [htr, hinv]
    simp [Γ, Matrix.mul_apply]
  have hp : paperCovFormula H Γ 0 0 = 1 / 4 := by
    unfold paperCovFormula
    rw [htr, hinv]
    simp [H, Γ, Matrix.mul_apply]
  refine ⟨hs, hp, ?_⟩
  intro heq
  have := congrArg (fun M => M 0 0) heq
  rw [hs, hp] at this
  norm_num at this

/-- **Erratum `e001` (part 2 — Scale non-invariance under `ω ↦ c ω`)**:
rescaling the estimating form `ω ↦ c ω` (`c = 2`) scales `H ↦ c H` and `Γ ↦ c² Γ` without
changing the MLE estimator `∑ ω = 0`, yet `paperCovFormula` multiplies by `c² = 4 ≠ 1`. -/
theorem erratum_e001_not_scale_invariant :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    sandwichCov ((2 : ℝ) • H) ((4 : ℝ) • Γ) = sandwichCov H Γ ∧
      paperCovFormula ((2 : ℝ) • H) ((4 : ℝ) • Γ) ≠ paperCovFormula H Γ := by
  intro H Γ
  have hinv2 : ((2 : ℝ) • H)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i; fin_cases j; simp [H, Matrix.mul_apply]
  have hinv1 : H⁻¹ = 1 := by
    apply Matrix.inv_eq_left_inv; simp [H]
  have htr2 : ((2 : ℝ) • H).transpose = (2 : ℝ) • H := by
    ext i j; fin_cases i; fin_cases j; simp [H]
  have htr1 : H.transpose = H := by
    ext i j; fin_cases i; fin_cases j; simp [H]
  constructor
  · unfold sandwichCov
    rw [htr2, htr1, hinv2, hinv1]
    ext i j; fin_cases i; fin_cases j; simp [Γ, Matrix.mul_apply]
    norm_num
  · intro heq
    have h00 := congrArg (fun M => M 0 0) heq
    unfold paperCovFormula at h00
    rw [htr2, htr1, hinv2, hinv1] at h00
    simp [H, Γ, Matrix.mul_apply] at h00

/-- **Erratum `e001` (part 3 — Non-symmetry in `r = 2`)**:
for symmetric positive-definite `H = diag(1, 2)` and `Γ = [[2, 1], [1, 2]]`,
the paper's `(Hᵀ)⁻¹ Γ H` has `(0, 1)` entry `2` and `(1, 0)` entry `1/2`, so it is
not even symmetric and cannot be a covariance matrix. -/
theorem erratum_e001_non_symmetric_2x2 :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 2]
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
    H.transpose = H ∧
      Γ.transpose = Γ ∧
      paperCovFormula H Γ 0 1 = 2 ∧
      paperCovFormula H Γ 1 0 = 1 / 2 ∧
      (paperCovFormula H Γ).transpose ≠ paperCovFormula H Γ := by
  intro H Γ
  have hHtr : H.transpose = H := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hΓtr : Γ.transpose = Γ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
  have hHinv : H⁻¹ = !![(1 : ℝ), 0; 0, 1 / 2] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : paperCovFormula H Γ 0 1 = 2 := by
    unfold paperCovFormula
    rw [hHtr, hHinv]
    simp [H, Γ, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : paperCovFormula H Γ 1 0 = 1 / 2 := by
    unfold paperCovFormula
    rw [hHtr, hHinv]
    simp [H, Γ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hHtr, hΓtr, h01, h10, ?_⟩
  intro heq
  have h := congrArg (fun M => M 0 1) heq
  simp only [Matrix.transpose_apply] at h
  rw [h10, h01] at h
  norm_num at h

/-- **Repaired Corollary 2 / Lemma 3 (`c006` — Sandwich covariance structural properties)**:
the true sandwich covariance `Σ = H⁻¹ Γ (Hᵀ)⁻¹` is symmetric (when `Γ` is symmetric),
positive semidefinite (when `Γ` is PSD), invariant under rescaling `(H, Γ) ↦ (c H, c² Γ)`,
and collapses to `H⁻¹` under Bartlett's Fisher-information identity `Γ = H = Hᵀ`. -/
theorem repaired_sandwich_covariance_properties {r : ℕ}
    (H Γ : Matrix (Fin r) (Fin r) ℝ) (hH : IsUnit H.det) :
    (Γ.transpose = Γ → (sandwichCov H Γ).transpose = sandwichCov H Γ) ∧
      ((∀ v : Fin r → ℝ, 0 ≤ dotProduct v (Γ.mulVec v)) →
        ∀ v : Fin r → ℝ, 0 ≤ dotProduct v ((sandwichCov H Γ).mulVec v)) ∧
      (∀ c : ℝ, c ≠ 0 → sandwichCov (c • H) ((c ^ 2) • Γ) = sandwichCov H Γ) ∧
      (H.transpose = H → sandwichCov H H = H⁻¹) := by
  have hHtr_inv : (H.transpose)⁻¹ = (H⁻¹).transpose := (Matrix.transpose_nonsing_inv H).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hΓ
    unfold sandwichCov
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hHtr_inv, Matrix.transpose_transpose, hΓ,
      Matrix.mul_assoc]
  · intro hpsd v
    unfold sandwichCov
    simp only [hHtr_inv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have hdot : dotProduct v (H⁻¹.mulVec (Γ.mulVec ((H⁻¹).transpose.mulVec v))) =
        dotProduct ((H⁻¹).transpose.mulVec v) (Γ.mulVec ((H⁻¹).transpose.mulVec v)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hdot]
    exact hpsd _
  · intro c hc
    have hinv_c : (c • H)⁻¹ = c⁻¹ • H⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        Matrix.nonsing_inv_mul H hH]
    have hinv_ct : (c • H.transpose)⁻¹ = c⁻¹ • (H.transpose)⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        Matrix.nonsing_inv_mul H.transpose (by simpa using hH)]
    unfold sandwichCov
    rw [Matrix.transpose_smul, hinv_c, hinv_ct, hHtr_inv,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hc]
  · intro hHsym
    unfold sandwichCov
    rw [hHsym, Matrix.nonsing_inv_mul H hH, Matrix.one_mul]

/-- **Repaired Corollary 2 (`c006` — Linearized covariance & trace expectation identity)**:
for a finite-sample score vector `Z : ι → Fin r → ℝ` with probability weights `w` and
covariance `Γ_{a,b} = ∑_k w_k Z_{k,a} Z_{k,b}`, the linearized parameter deviation
`Δ_k = -H⁻¹ Z_k` has exact covariance `Σ = H⁻¹ Γ (Hᵀ)⁻¹` and expected metric norm
`∑_k w_k (Δ_kᵀ g Δ_k) = Tr(g Σ)` (Eqs. (B64)–(B66) with the corrected `Σ`). -/
theorem repaired_corollary2_linearized_covariance {r : ℕ} {ι : Type*} [Fintype ι]
    (H g : Matrix (Fin r) (Fin r) ℝ) (w : ι → ℝ) (Z : ι → Fin r → ℝ) :
    let Γ : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun a b => ∑ k : ι, w k * (Z k a * Z k b))
    let Δ : ι → Fin r → ℝ := fun k => -(H⁻¹.mulVec (Z k))
    (∀ a b : Fin r, ∑ k : ι, w k * (Δ k a * Δ k b) = sandwichCov H Γ a b) ∧
      ∑ k : ι, w k * dotProduct (Δ k) (g.mulVec (Δ k)) =
        Matrix.trace (g * sandwichCov H Γ) := by
  intro Γ Δ
  have hcov : ∀ a b : Fin r, ∑ k : ι, w k * (Δ k a * Δ k b) = sandwichCov H Γ a b := by
    intro a b
    unfold sandwichCov
    rw [← Matrix.transpose_nonsing_inv]
    simp only [Δ, Pi.neg_apply, neg_mul_neg, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Γ, Matrix.of_apply]
    trans ∑ k : ι, ∑ c : Fin r, ∑ d : Fin r,
        w k * (H⁻¹ a c * Z k c * (H⁻¹ b d * Z k d))
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum, Finset.mul_sum]
    · trans ∑ d : Fin r, ∑ c : Fin r, H⁻¹ a c * (∑ k : ι, w k * (Z k c * Z k d)) * H⁻¹ b d
      · rw [Finset.sum_comm]
        trans ∑ c : Fin r, ∑ d : Fin r, ∑ k : ι,
            w k * (H⁻¹ a c * Z k c * (H⁻¹ b d * Z k d))
        · apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d _
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
      · apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_mul]
  refine ⟨hcov, ?_⟩
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [← hcov]
  trans ∑ a : Fin r, ∑ b : Fin r, g a b * ∑ k : ι, w k * (Δ k b * Δ k a)
  · trans ∑ k : ι, ∑ a : Fin r, ∑ b : Fin r, w k * (Δ k a * (g a b * Δ k b))
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

/-! ### Part E: Theorem 2 (`c004`), Erratum `e004`, and Repaired Bounds -/

/-- Single-qubit Pauli measurement basis label (`0 = Z`, `1 = X`, `2 = Y`). -/
abbrev PauliBasis (n : ℕ) := Fin n → Fin 3

/-- Single-qubit Pauli rotation entry `⟨out | U_a | inp⟩` for `a ∈ {Z, X, Y}`.
The `Z` and `X` rotations are `I` and `H`; the `Y` rotation uses convenient row and column
phases while representing the same two rank-one `Y`-outcome projectors. -/
noncomputable def pauliGate (a : Fin 3) (out inp : Bool) : ℂ :=
  if a = 0 then
    if out = inp then 1 else 0
  else if a = 1 then
    ((if out && inp then (-1 : ℝ) else 1) / Real.sqrt 2 : ℝ)
  else
    let base : ℂ := if out && inp then -Complex.I else if inp then Complex.I else 1
    base / (Real.sqrt 2 : ℂ)

/-- Complex `n`-qubit GHZ phase curve (full-rank `χ_max = 2` MPS in `M̃`):
`|ϕ_n(t)⟩ = (|0^n⟩ + e^{i (π/4 - 2t)} |1^n⟩) / √2`. -/
noncomputable def ghzPhase (n : ℕ) (t : ℝ) (b : Bitstring n) : ℂ :=
  if b = (fun _ => false) then
    1 / (Real.sqrt 2 : ℂ)
  else if b = (fun _ => true) then
    Complex.exp (Complex.I * ((Real.pi / 4 - 2 * t : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)
  else 0

/-- Derivative `|ϕ̇_n(0)⟩ = -i √2 e^{i π/4} |1^n⟩` of `ghzPhase n t` at `t = 0`. -/
noncomputable def ghzPhaseDeriv (n : ℕ) (b : Bitstring n) : ℂ :=
  if b = (fun _ => true) then
    (-2 * Complex.I) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)
  else 0

/-- Classical Fisher information of the `n`-qubit complex GHZ phase direction at `t = 0`
in a single Pauli basis `a : PauliBasis n`. -/
noncomputable def ghzBasisFisher (n : ℕ) (a : PauliBasis n) : ℝ :=
  ∑ b : Bitstring n,
    let u0 : ℂ := ∏ i : Fin n, pauliGate (a i) (b i) false
    let u1 : ℂ := ∏ i : Fin n, pauliGate (a i) (b i) true
    let phase : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    let amp : ℂ := (u0 + phase * u1) / (Real.sqrt 2 : ℂ)
    let damp : ℂ := (-2 * Complex.I * phase * u1) / (Real.sqrt 2 : ℂ)
    let p : ℝ := ‖amp‖ ^ 2
    let dp : ℝ := 2 * (star amp * damp).re
    if p = 0 then 0 else dp ^ 2 / p

/-- Average classical Fisher information of `ghzPhase n` under uniform random-Pauli (`3^n` bases). -/
noncomputable def ghzPauliFisher (n : ℕ) : ℝ :=
  (1 / (3 : ℝ) ^ n) * ∑ a : PauliBasis n, ghzBasisFisher n a

/-- Average classical Fisher information of `ghzPhase n` under uniform random-XZ (`2^n` bases). -/
noncomputable def ghzXZFisher (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ a : XZBasis n,
    ghzBasisFisher n (fun i => if a i then 1 else 0)

/-- For `n ≥ 1`, `ghzPhase n 0` is unit-norm and `ghzPhaseDeriv n` has unit Fubini–Study speed `1`. -/
theorem ghzPhase_fubiniStudy_speed_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ b : Bitstring n, ‖ghzPhase n 0 b‖ ^ 2) = 1 ∧
      ((∑ b : Bitstring n, star (ghzPhaseDeriv n b) * ghzPhaseDeriv n b) -
        (∑ b : Bitstring n, star (ghzPhaseDeriv n b) * ghzPhase n 0 b) *
          (∑ b : Bitstring n, star (ghzPhase n 0 b) * ghzPhaseDeriv n b)).re = 1 := by
  let b0 : Bitstring n := fun _ => false
  let b1 : Bitstring n := fun _ => true
  have hne : b0 ≠ b1 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    exact Bool.false_ne_true this
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hexp_norm : ‖Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ = 1 := by
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
  have hexp_norm' : ‖Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))‖ = 1 := by
    convert hexp_norm using 1
    push_cast
    ring
  have h1 : (∑ b : Bitstring n, ‖ghzPhase n 0 b‖ ^ 2) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({b0, b1} : Finset _))]
    · rw [Finset.sum_pair hne]
      simp only [ghzPhase, b0, b1, ↓reduceIte, hne.symm, norm_div, norm_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        one_div_pow, hsq2]
      norm_num [hexp_norm']
    · intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      push Not at hb
      simp [ghzPhase, b0, b1, hb.1, hb.2]
  have hdd : (∑ b : Bitstring n, star (ghzPhaseDeriv n b) * ghzPhaseDeriv n b) = 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({b1} : Finset _))]
    · rw [Finset.sum_singleton]
      simp only [ghzPhaseDeriv, b1, ↓reduceIte]
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, norm_mul, norm_mul,
        norm_neg, Complex.norm_I, hexp_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, hsq2]
      norm_num
    · intro b _ hb
      simp only [Finset.mem_singleton] at hb
      simp [ghzPhaseDeriv, b1, hb]
  have hd0 : (∑ b : Bitstring n, star (ghzPhaseDeriv n b) * ghzPhase n 0 b) = Complex.I := by
    rw [← Finset.sum_subset (Finset.subset_univ ({b1} : Finset _))]
    · rw [Finset.sum_singleton]
      simp only [ghzPhaseDeriv, ghzPhase, b1, b0, ↓reduceIte, hne.symm,
        star_div₀, star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofNat]
      have hexp_mul : (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hexp_norm]
        norm_num
      have hsq2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
      field_simp [hrt]
      ring_nf
      simp only [hsq2c]
      have harg : ((Real.pi * (1 / 4) : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, hexp_mul]
      ring
    · intro b _ hb
      simp only [Finset.mem_singleton] at hb
      simp [ghzPhaseDeriv, b1, hb]
  have h0d : (∑ b : Bitstring n, star (ghzPhase n 0 b) * ghzPhaseDeriv n b) = -Complex.I := by
    have hconj : star (∑ b : Bitstring n, star (ghzPhaseDeriv n b) * ghzPhase n 0 b) =
        ∑ b : Bitstring n, star (ghzPhase n 0 b) * ghzPhaseDeriv n b := by
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [star_mul, star_star, mul_comm]
    rw [← hconj, hd0]
    simp
  refine ⟨h1, ?_⟩
  rw [hdd, hd0, h0d]
  norm_num

/-- Single-basis Fisher information of `ghzPhase n` for `n ≥ 1`:
equals `0` if any site is measured in `Z` (`a i = 0`), and equals `4` if every site is
measured in `X` or `Y` (`∀ i, a i ≠ 0`). -/
theorem ghzBasisFisher_eq {n : ℕ} (hn : 1 ≤ n) (a : PauliBasis n) :
    ghzBasisFisher n a = if ∀ i : Fin n, a i ≠ 0 then 4 else 0 := by
  by_cases hall : ∀ i : Fin n, a i ≠ 0
  · rw [ite_eq_left hall]
    unfold ghzBasisFisher
    let s : Fin n → Bool → ℂ := fun i bi =>
      if a i = 1 then (if bi then -1 else 1) else (if bi then -Complex.I else Complex.I)
    let phase : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    have hs_pow4 : ∀ (i : Fin n) (bi : Bool), s i bi ^ 4 = 1 := by
      intro i bi
      dsimp [s]
      split_ifs <;> simp [pow_succ]
    have hs_norm : ∀ (i : Fin n) (bi : Bool), ‖s i bi‖ = 1 := by
      intro i bi
      dsimp [s]
      split_ifs <;> simp
    have hphase_norm : ‖phase‖ = 1 := by
      simpa [phase, mul_comm] using Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
    have hphase_pow4 : phase ^ 4 = -1 := by
      dsimp [phase]
      rw [← Complex.exp_nat_mul]
      have harg : (4 : ℂ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      convert (congrArg Complex.exp harg).trans Complex.exp_pi_mul_I using 1
    have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hgate0 : ∀ (i : Fin n) (bi : Bool),
        pauliGate (a i) bi false = 1 / (Real.sqrt 2 : ℂ) := by
      intro i bi
      have hai := hall i
      unfold pauliGate
      rw [ite_eq_right hai]
      by_cases h1 : a i = 1
      · rw [ite_eq_left h1]; cases bi <;> simp
      · rw [ite_eq_right h1]; cases bi <;> simp
    have hgate1 : ∀ (i : Fin n) (bi : Bool),
        pauliGate (a i) bi true = s i bi / (Real.sqrt 2 : ℂ) := by
      intro i bi
      have hai := hall i
      unfold pauliGate s
      rw [ite_eq_right hai]
      by_cases h1 : a i = 1
      · rw [ite_eq_left h1, ite_eq_left h1]; cases bi <;> simp
      · rw [ite_eq_right h1, ite_eq_right h1]; cases bi <;> simp
    have hterm : ∀ b : Bitstring n,
        (let u0 : ℂ := ∏ i : Fin n, pauliGate (a i) (b i) false
         let u1 : ℂ := ∏ i : Fin n, pauliGate (a i) (b i) true
         let amp : ℂ := (u0 + phase * u1) / (Real.sqrt 2 : ℂ)
         let damp : ℂ := (-2 * Complex.I * phase * u1) / (Real.sqrt 2 : ℂ)
         let p : ℝ := ‖amp‖ ^ 2
         let dp : ℝ := 2 * (star amp * damp).re
         if p = 0 then (0 : ℝ) else dp ^ 2 / p) =
        (4 / (2 : ℝ) ^ n) * (1 - (phase * ∏ i : Fin n, s i (b i)).re) := by
      intro b
      dsimp only
      let ζ : ℂ := ∏ i : Fin n, s i (b i)
      let w : ℂ := phase * ζ
      have hu0 : (∏ i : Fin n, pauliGate (a i) (b i) false) =
          (1 / (Real.sqrt 2 : ℂ)) ^ n := by
        simp_rw [hgate0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hu1 : (∏ i : Fin n, pauliGate (a i) (b i) true) =
          (1 / (Real.sqrt 2 : ℂ)) ^ n * ζ := by
        simp_rw [hgate1, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        ring
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp [ζ]; rw [norm_prod]; exact Finset.prod_eq_one (fun i _ => hs_norm i (b i))
      have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [norm_mul, hphase_norm, hζ_norm, mul_one]
      have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw_norm]; norm_num
        rw [Complex.normSq_apply] at hns
        linarith
      have hw_pow4 : w ^ 4 = -1 := by
        dsimp [w, ζ]
        rw [mul_pow, hphase_pow4, ← Finset.prod_pow]
        simp_rw [hs_pow4, Finset.prod_const_one, mul_one]
      have hw_re_gt : -1 < w.re := by
        have hle : -1 ≤ w.re := by
          have := neg_le_of_abs_le (Complex.abs_re_le_norm w)
          linarith
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          have him0 : w.im = 0 := by nlinarith [hw_sq, heq]
          have hw_eq : w = -1 := Complex.ext (by simp [heq.symm]) (by simp [him0])
          rw [hw_eq] at hw_pow4
          norm_num at hw_pow4
        · exact hlt
      have hscale_sq : ‖((1 / (Real.sqrt 2 : ℂ)) ^ n) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
          1 / (2 : ℝ) ^ (n + 1) := by
        rw [norm_div, norm_pow, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hrt_pos, div_pow]
        have hpow_ne : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero _ hrt_pos.ne'
        field_simp [hpow_ne, hrt_pos.ne']
        ring_nf
        rw [mul_comm n 2, pow_mul, hrt_sq]
        have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, hrt_sq]
        rw [hinv_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))]
        norm_num
      have hamp_eq : ((∏ i : Fin n, pauliGate (a i) (b i) false) +
          phase * (∏ i : Fin n, pauliGate (a i) (b i) true)) / (Real.sqrt 2 : ℂ) =
          (((1 / (Real.sqrt 2 : ℂ)) ^ n) / (Real.sqrt 2 : ℂ)) * (1 + w) := by
        rw [hu0, hu1]; dsimp [w]; ring
      have hdamp_eq : (-2 * Complex.I * phase * (∏ i : Fin n, pauliGate (a i) (b i) true)) /
          (Real.sqrt 2 : ℂ) =
          (((1 / (Real.sqrt 2 : ℂ)) ^ n) / (Real.sqrt 2 : ℂ)) * (-2 * Complex.I * w) := by
        rw [hu1]; dsimp [w]; ring
      have hp_eq : ‖((∏ i : Fin n, pauliGate (a i) (b i) false) +
          phase * (∏ i : Fin n, pauliGate (a i) (b i) true)) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
          (1 / (2 : ℝ) ^ n) * (1 + w.re) := by
        rw [hamp_eq, norm_mul, mul_pow, hscale_sq]
        have h1w : ‖1 + w‖ ^ 2 = 2 * (1 + w.re) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
          nlinarith [hw_sq]
        rw [h1w, pow_succ]
        field_simp
      have hdp_eq : 2 * (star (((∏ i : Fin n, pauliGate (a i) (b i) false) +
          phase * (∏ i : Fin n, pauliGate (a i) (b i) true)) / (Real.sqrt 2 : ℂ)) *
          ((-2 * Complex.I * phase * (∏ i : Fin n, pauliGate (a i) (b i) true)) /
            (Real.sqrt 2 : ℂ))).re = (2 / (2 : ℝ) ^ n) * w.im := by
        rw [hamp_eq, hdamp_eq]
        let c : ℂ := ((1 / (Real.sqrt 2 : ℂ)) ^ n) / (Real.sqrt 2 : ℂ)
        have hcsq : star c * c = ((1 / (2 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hscale_sq]
        have hre_inner : (star (1 + w) * (-2 * Complex.I * w)).re = 2 * w.im := by
          simp only [star_add, star_one, Complex.star_def, Complex.mul_re, Complex.mul_im,
            Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re,
            Complex.conj_im, Complex.neg_re, Complex.neg_im,
            Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
          ring
        have hprod : star (c * (1 + w)) * (c * (-2 * Complex.I * w)) =
            (star c * c) * (star (1 + w) * (-2 * Complex.I * w)) := by
          rw [star_mul]; ring
        rw [hprod, hcsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, hre_inner, pow_succ]
        field_simp
      rw [hp_eq, hdp_eq]
      have hp_pos : 0 < (1 / (2 : ℝ) ^ n) * (1 + w.re) := by
        have h1 : 0 < (1 / (2 : ℝ) ^ n) := by positivity
        linarith [mul_pos h1 (by linarith : 0 < 1 + w.re)]
      rw [ite_eq_right hp_pos.ne']
      have hpow2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have h1pw : 1 + w.re ≠ 0 := by linarith
      have him_sq : w.im ^ 2 = (1 - w.re) * (1 + w.re) := by nlinarith [hw_sq]
      rw [mul_pow, him_sq]
      field_simp [hpow2, h1pw]
      dsimp [w, ζ]
      ring
    apply Eq.trans (Finset.sum_congr rfl (fun b _ => hterm b))
    -- Now sum `(4 / 2^n) * (1 - (phase * ∏ s i (b i)).re)` over all `b : Bitstring n`.
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_zero : ∑ b : Bitstring n, (phase * ∏ i : Fin n, s i (b i)).re = 0 := by
      rw [← Complex.re_sum, ← Finset.mul_sum, ← Fintype.prod_sum]
      have hi0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      have hfac0 : (∑ bi : Bool, s ⟨0, by omega⟩ bi) = 0 := by
        dsimp [s]; split_ifs <;> simp
      rw [Finset.prod_eq_zero hi0 hfac0, mul_zero, Complex.zero_re]
    rw [hsum_zero, sub_zero]
    have hpow2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    field_simp [hpow2]
  · rw [ite_eq_right hall]
    push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    unfold ghzBasisFisher
    apply Finset.sum_eq_zero
    intro b _
    dsimp only
    cases hbi : b i₀
    · have hu1 : (∏ i : Fin n, pauliGate (a i) (b i) true) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [pauliGate, hi₀, hbi])
      simp [hu1]
    · have hu0 : (∏ i : Fin n, pauliGate (a i) (b i) false) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [pauliGate, hi₀, hbi])
      rw [hu0, zero_add]
      let phase : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
      let u1 : ℂ := ∏ i : Fin n, pauliGate (a i) (b i) true
      let z : ℂ := phase * u1 / (Real.sqrt 2 : ℂ)
      have hre0 : (star z * (-2 * Complex.I * phase * u1 / (Real.sqrt 2 : ℂ))).re = 0 := by
        have hrel : -2 * Complex.I * phase * u1 / (Real.sqrt 2 : ℂ) = (-2 * Complex.I) * z := by
          dsimp [z]; ring
        rw [hrel, ← mul_assoc, mul_comm (star z) (-2 * Complex.I), mul_assoc,
          mul_comm (star z) z, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [Complex.mul_re]
        rw [← Complex.ofReal_pow, Complex.ofReal_im]
      change (if ‖z‖ ^ 2 = 0 then (0 : ℝ) else
        (2 * (star z * (-2 * Complex.I * phase * u1 / (Real.sqrt 2 : ℂ))).re) ^ 2 / ‖z‖ ^ 2) = 0
      rw [hre0]
      simp

/-- **Erratum `e004` (part 1 — Exponentially small random-Pauli Fisher information for
`n`-qubit complex GHZ, `χ_max = 2`)**: `ghzPauliFisher n = 4 * (2 / 3)^n` for every `n ≥ 1`. -/
theorem erratum_e004_complex_ghz_fisher_info_pauli {n : ℕ} (hn : 1 ≤ n) :
    ghzPauliFisher n = 4 * (2 / 3 : ℝ) ^ n := by
  unfold ghzPauliFisher
  simp_rw [ghzBasisFisher_eq hn]
  have hcount :
      (∑ a : PauliBasis n, if ∀ i : Fin n, a i ≠ 0 then (4 : ℝ) else 0) =
      4 * (2 : ℝ) ^ n := by
    have hsplit : ∀ a : PauliBasis n,
        (if ∀ i : Fin n, a i ≠ 0 then (4 : ℝ) else 0) =
          4 * ∏ i : Fin n, (if a i ≠ 0 then (1 : ℝ) else 0) := by
      intro a
      by_cases h : ∀ i : Fin n, a i ≠ 0
      · rw [ite_eq_left h, Finset.prod_eq_one (fun i _ => ite_eq_left (h i)), mul_one]
      · rw [ite_eq_right h]
        push Not at h
        rcases h with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_not.mpr hi)), mul_zero]
    simp_rw [hsplit]
    rw [← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (i : Fin n) (ai : Fin 3) => if ai ≠ 0 then (1 : ℝ) else 0)]
    have h1 : ∀ i : Fin n, (∑ ai : Fin 3, if ai ≠ 0 then (1 : ℝ) else 0) = 2 := by
      intro _; rw [Fin.sum_univ_three]; norm_num
    have hprod : (∏ i : Fin n, ∑ ai : Fin 3, if ai ≠ 0 then (1 : ℝ) else 0) =
        (2 : ℝ) ^ n := by
      rw [Finset.prod_congr rfl (fun i _ => h1 i)]
      simp
    rw [hprod]
  rw [hcount]
  rw [div_pow]
  ring

/-- **Erratum `e004` (part 2 — Exponentially small random-XZ Fisher information for
`n`-qubit complex GHZ, `χ_max = 2`)**: `ghzXZFisher n = 4 * (1 / 2)^n` for every `n ≥ 1`. -/
theorem erratum_e004_complex_ghz_fisher_info_xz {n : ℕ} (hn : 1 ≤ n) :
    ghzXZFisher n = 4 * (1 / 2 : ℝ) ^ n := by
  unfold ghzXZFisher
  simp_rw [ghzBasisFisher_eq hn]
  have huniq :
      (∑ a : XZBasis n, if ∀ i : Fin n, (if a i then (1 : Fin 3) else 0) ≠ 0 then (4 : ℝ) else 0) =
        4 := by
    trans ∑ a : XZBasis n, if a = (fun _ => true) then (4 : ℝ) else 0
    · apply Finset.sum_congr rfl
      intro a _
      have hiff : (∀ i : Fin n, (if a i then (1 : Fin 3) else 0) ≠ 0) ↔ a = (fun _ => true) := by
        constructor
        · intro h; funext i; specialize h i; cases hai : a i <;> simp_all
        · intro h i; rw [h]; simp
      by_cases h : a = (fun _ => true)
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    · simp
  rw [huniq, one_div_pow]
  ring

/-- Elementary positive-definite inverse diagonal bound:
for any symmetric invertible positive-definite real matrix `I` and vector `v`,
`(v ⬝ᵥ v)² ≤ (v ⬝ᵥ I v) * (v ⬝ᵥ I⁻¹ v)`. -/
theorem pd_matrix_inv_quad_ge {r : ℕ} (I : Matrix (Fin r) (Fin r) ℝ)
    (hSym : I.transpose = I) (hDet : IsUnit I.det)
    (hPD : ∀ w : Fin r → ℝ, 0 ≤ dotProduct w (I.mulVec w))
    (v : Fin r → ℝ) :
    (dotProduct v v) ^ 2 ≤ dotProduct v (I.mulVec v) * dotProduct v (I⁻¹.mulVec v) := by
  let a : ℝ := dotProduct v (I.mulVec v)
  let b : ℝ := dotProduct v v
  let c : ℝ := dotProduct v (I⁻¹.mulVec v)
  have hIinv : I * I⁻¹ = 1 := Matrix.mul_nonsing_inv I hDet
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    have hnn := hPD (v + t • I⁻¹.mulVec v)
    have hmul : I.mulVec (v + t • I⁻¹.mulVec v) = I.mulVec v + t • v := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hIinv, Matrix.one_mulVec]
    rw [hmul] at hnn
    have hsym_dot : dotProduct (I⁻¹.mulVec v) (I.mulVec v) = b := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        Matrix.transpose_nonsing_inv, hSym, Matrix.nonsing_inv_mul I hDet, Matrix.vecMul_one]
    have hdot_sym : dotProduct (I⁻¹.mulVec v) v = c := dotProduct_comm _ _
    have hexp : dotProduct (v + t • I⁻¹.mulVec v) (I.mulVec v + t • v) =
        a + 2 * t * b + t ^ 2 * c := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hsym_dot, hdot_sym]
      dsimp [a, b, c]
      ring
    linarith
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (-(a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero] at h1
      have hsimp : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [hne]; ring
      linarith
    change b ^ 2 ≤ a * c
    rw [hb0, hc0]; simp
  · have hc_pos : 0 < c := by
      have h0 : 0 ≤ c := by
        have hnn := hPD (I⁻¹.mulVec v)
        rw [Matrix.mulVec_mulVec, hIinv, Matrix.one_mulVec, dotProduct_comm] at hnn
        exact hnn
      exact lt_of_le_of_ne h0 (Ne.symm hc0)
    have hmin := hquad (-b / c)
    have hsimp : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hc_pos.ne']; ring
    rw [hsimp] at hmin
    have hnum : 0 ≤ a * c - b ^ 2 := by
      have := (div_nonneg_iff.mp hmin)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    linarith

/-- **Erratum `e004` (part 3 — Exponential lower bound on `Tr(g Σ)` / `‖g Σ‖_∞`, PDF pp. 27–29)**:
for any symmetric positive-definite Fisher information matrix `I` on a `g`-orthonormal chart
whose first direction matches the `n`-qubit complex GHZ phase curve (`I 0 0 = 4 (2/3)^n`),
the asymptotic covariance satisfies `(I⁻¹) 0 0 ≥ (1/4) (3/2)^n`, which outgrows `C · n · χ_max²`
(at `χ_max = 2`) for every `n`-independent constant `C > 0`. -/
theorem erratum_e004_exponential_covariance_lower_bound {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (hn : 1 ≤ n)
    (I : Matrix (Fin r) (Fin r) ℝ)
    (hSym : I.transpose = I) (hDet : IsUnit I.det)
    (hPD : ∀ w : Fin r → ℝ, 0 ≤ dotProduct w (I.mulVec w))
    (hI00 : I ⟨0, by omega⟩ ⟨0, by omega⟩ = ghzPauliFisher n) :
    (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ n ≤ I⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      ∀ C : ℝ, 0 < C → ∃ m : ℕ, 1 ≤ m ∧ C * (m : ℝ) * (2 : ℝ) ^ 2 < (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ m := by
  let e0 : Fin r → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
  have he0_norm : dotProduct e0 e0 = 1 := by
    unfold dotProduct e0; simp
  have he0_I : dotProduct e0 (I.mulVec e0) = I ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    classical
    simp [dotProduct, Matrix.mulVec, e0]
  have he0_Iinv : dotProduct e0 (I⁻¹.mulVec e0) = I⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    classical
    simp [dotProduct, Matrix.mulVec, e0]
  have hcs := pd_matrix_inv_quad_ge I hSym hDet hPD e0
  rw [he0_norm, he0_I, he0_Iinv, hI00, erratum_e004_complex_ghz_fisher_info_pauli hn] at hcs
  constructor
  · have hpos : (0 : ℝ) < 4 * (2 / 3 : ℝ) ^ n := by positivity
    have h1 : (1 : ℝ) / (4 * (2 / 3 : ℝ) ^ n) ≤ I⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ :=
      (div_le_iff₀' hpos).mpr (by linarith)
    have heq : (1 : ℝ) / (4 * (2 / 3 : ℝ) ^ n) = (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ n := by
      rw [div_pow, div_pow]
      have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have h3 : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2, h3]
    linarith
  · -- Elementary exponential vs linear domination: `(3/2)^m ≥ 1 + m/2 + m(m-1)/8`, so
    -- `(1/4) (3/2)^m > 4 C m` for `m = max 2 (⌈128 C⌉₊ + 2)`.
    intro C hC
    have hbin : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) / 2 + ((k : ℝ) * ((k : ℝ) - 1)) / 8 ≤ (3 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        push_cast
        have hkprod : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
          cases k with
          | zero => norm_num
          | succ k =>
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
        have ih' := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3 / 2)
        nlinarith
    obtain ⟨M, hM⟩ := exists_nat_gt (128 * C)
    let m : ℕ := M + 3
    refine ⟨m, by omega, ?_⟩
    have hm_ge : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    have hm_C : 128 * C < (m : ℝ) - 1 := by
      have : (M : ℝ) + 2 = (m : ℝ) - 1 := by push_cast [m]; ring
      linarith
    have hbd := hbin m
    nlinarith

/-- **Repaired Theorem 2 (`c004` — Markov bound for finite-expectation quadratic form,
Eqs. (B63)–(B67))**: for a finite probability space with weights `w`, nonnegative metric
quadratic form `Q(k) = Δ_kᵀ g Δ_k` of expectation `T = Tr(g Σ)`, and any `ε > 0`,
`P[Q ≥ ε] ≤ T / ε`. -/
theorem repaired_theorem2_markov_bound {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (Q : ι → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (T : ℝ) (hT : ∑ k : ι, w k * Q k = T) {ε : ℝ} (hε : 0 < ε) :
    (∑ k : ι, if Q k ≥ ε then w k else 0) ≤ T / ε := by
  have hmul : ε * (∑ k : ι, if Q k ≥ ε then w k else 0) ≤ T := by
    rw [← hT, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : Q k ≥ ε
    · rw [ite_eq_left hk]
      exact mul_le_mul_of_nonneg_left hk (hw k) |> fun h => by linarith
    · rw [ite_eq_right hk, mul_zero]
      exact mul_nonneg (hw k) (hQ k)
  exact (le_div_iff₀ hε).mpr (by linarith)

/-- **Repaired & Sharpened Theorem 2 (`c004` — Asymptotic probability bounds with explicit
`Tr(g Σ)` and fixed `η = δ / 2`)**:
suppose `T = Tr(g Σ) > 0` and for `ε = 2 T / δ` the finite-`N` tail probability
`P_tail N ε = P[N Δ_Nᵀ g Δ_N ≥ ε]` converges to `P_inf ≤ T / ε = δ / 2`.
Then for every `δ ∈ (0, 1]`, there exists `N₀` such that for all `N ≥ N₀`:
1. `1 - P_tail N (2 T / δ) ≥ 1 - δ` (repairing the `η → 0` vs fixed `N₀` slip),
2. Under the Lemma 4 linear bound `infid ≤ √(Δ_Nᵀ g Δ_N)`, the event
   `Δ_Nᵀ g Δ_N < 2 T / (N δ)` implies `infid ≤ √(2 T / (N δ))` (`N^{-1/2}` rate),
3. Under the sharpened quadratic Lemma 4 bound `infid ≤ (1/2) (Δ_Nᵀ g Δ_N)`, the same
   event implies `infid ≤ T / (N δ)` (sharpened `N^{-1}` rate). -/
theorem repaired_theorem2_asymptotic_infidelity_bounds
    (T δ : ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (P_tail : ℕ → ℝ) (P_inf : ℝ)
    (hMarkov : P_inf ≤ T / (2 * T / δ))
    (hConv : Filter.Tendsto P_tail Filter.atTop (nhds P_inf)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 - δ ≤ 1 - P_tail N ∧
      (∀ (q infid : ℝ), 0 < (N : ℝ) → q ≤ 2 * T / ((N : ℝ) * δ) →
        (infid ≤ Real.sqrt q → infid ≤ Real.sqrt (2 * T / ((N : ℝ) * δ))) ∧
        (infid ≤ q / 2 → infid ≤ T / ((N : ℝ) * δ))) := by
  have hPinf_le : P_inf ≤ δ / 2 := by
    have hsimp : T / (2 * T / δ) = δ / 2 := by field_simp [hT.ne', hδ.ne']
    linarith
  have hev := (Metric.tendsto_atTop.mp hConv) (δ / 2) (by linarith)
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hdist := hN₀ N hN
  rw [Real.dist_eq] at hdist
  have htail_le : P_tail N ≤ δ := by
    have := (abs_lt.mp hdist).2
    linarith
  refine ⟨by linarith, fun q infid hNpos hq => ⟨?_, ?_⟩⟩
  · intro hlin
    exact le_trans hlin (Real.sqrt_le_sqrt hq)
  · intro hquad
    have hhalf : (2 * T / ((N : ℝ) * δ)) / 2 = T / ((N : ℝ) * δ) := by ring
    linarith

/-- **Repaired Theorem 2 (`c004` — Real full-support regime achieves `I = 4 g` with
`n`-independent constant `1/4`)**:
for any `n`-qubit real unit vector `ϕ`, any random-XZ basis `a : XZBasis n` with strictly
nonzero rotated amplitudes `∀ b, xzAmp a ϕ b ≠ 0`, and any real tangent vector `v`, the
classical Fisher information of basis `a` along `v` equals `4 * realNormSq v` (exact
quantum Fisher information `4 g_FS(v, v)` whenever `v ⊥ ϕ`), so `Tr(g Σ) = r / 4 = O(n χ_max²)`
with NO exponential factor in `n`. -/
theorem repaired_theorem2_real_full_support_fisher_eq_4_gFS {n : ℕ}
    (a : XZBasis n) (ϕ v : Bitstring n → ℝ)
    (hnz : ∀ b : Bitstring n, xzAmp a ϕ b ≠ 0) :
    ∑ b : Bitstring n,
        (2 * xzAmp a ϕ b * xzAmp a v b) ^ 2 / (xzAmp a ϕ b) ^ 2 =
      4 * realNormSq v := by
  have hterm : ∀ b : Bitstring n,
      (2 * xzAmp a ϕ b * xzAmp a v b) ^ 2 / (xzAmp a ϕ b) ^ 2 =
        4 * xzProb a v b := by
    intro b
    unfold xzProb
    have hb : xzAmp a ϕ b ≠ 0 := hnz b
    field_simp [hb]
    ring
  simp_rw [hterm, ← Finset.mul_sum, xzProb_sum_eq_norm_sq]

/-- **Theorem 2 / Appendix B.6 resource bound (`c004` `resource`)**:
for an `n`-qubit MPS with physical dimension `2` and virtual bond dimensions `χ_i ≤ χ_max`,
the complex tensor parameter count satisfies `∑_{i=0}^{n-1} 2 χ_i χ_{i+1} ≤ 2 n χ_max²`
(hence real projective manifold dimension `dim_ℝ(M̃) ≤ 4 n χ_max² = O(n χ_max²)`). -/
theorem mps_parameter_count_bound {n : ℕ} (χ : Fin (n + 1) → ℕ) (χ_max : ℕ)
    (hχ : ∀ i : Fin (n + 1), χ i ≤ χ_max) :
    (∑ i : Fin n, 2 * χ i.castSucc * χ i.succ) ≤ 2 * n * χ_max ^ 2 ∧
      2 * (∑ i : Fin n, 2 * χ i.castSucc * χ i.succ) ≤ 4 * n * χ_max ^ 2 := by
  have h1 : (∑ i : Fin n, 2 * χ i.castSucc * χ i.succ) ≤ 2 * n * χ_max ^ 2 := by
    calc
      ∑ i : Fin n, 2 * χ i.castSucc * χ i.succ
        ≤ ∑ _i : Fin n, 2 * χ_max * χ_max := by
          apply Finset.sum_le_sum
          intro i _
          have hL := hχ i.castSucc
          have hR := hχ i.succ
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) hR
      _ = n * (2 * χ_max * χ_max) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 2 * n * χ_max ^ 2 := by ring
  refine ⟨h1, ?_⟩
  calc
    2 * (∑ i : Fin n, 2 * χ i.castSucc * χ i.succ) ≤ 2 * (2 * n * χ_max ^ 2) :=
      Nat.mul_le_mul_left 2 h1
    _ = 4 * n * χ_max ^ 2 := by ring

end Qatlib.Papers.TensorXZ25.ManifoldMLEAndBounds
