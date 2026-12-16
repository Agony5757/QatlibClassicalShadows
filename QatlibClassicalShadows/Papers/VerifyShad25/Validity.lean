/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic

/-!
# Promise preservation for classical shadow validity

Karaiskos et al., arXiv:2510.08515v3, Definitions 1.2 and 3.1, Lemma 3.2,
and Proposition 3.4. Freezing recovery on the supplied shadow yields the
observable-consistency targets. A shadow-independent recovery reverses the
map. The bias-coin rescaling preserves completeness and gives a strict
rejection witness at the source's slack.
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.VerifyShad25.Validity

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical ComplexOrder

set_option autoImplicit false

/-- The real expectation of a finite Hermitian observable in a density operator. -/
def traceMean {dim : ℕ} (observable : Operator dim) (state : DensityOperator dim) : ℝ :=
  (Matrix.trace (observable * state.val)).re

/-- One density operator meets all constraints in the YES instance. -/
def Consistent {dim count : ℕ} (observable : Fin count → Operator dim)
    (target : Fin count → ℝ) (alpha : ℝ) : Prop :=
  ∃ state : DensityOperator dim, ∀ index, |traceMean (observable index) state - target index| ≤ alpha

/-- Each density operator violates at least one constraint in the NO instance. -/
def Inconsistent {dim count : ℕ} (observable : Fin count → Operator dim)
    (target : Fin count → ℝ) (beta : ℝ) : Prop :=
  ∀ state : DensityOperator dim, ∃ index, beta ≤ |traceMean (observable index) state - target index|

/-- CSV completeness tests the supplied recovery algorithm on the supplied shadow. -/
def ValidShadow {Shadow : Type} {dim count : ℕ} (observable : Fin count → Operator dim)
    (recover : Shadow → Fin count → ℝ) (sample : Shadow) (alpha : ℝ) : Prop :=
  ∃ state : DensityOperator dim, ∀ index,
    |traceMean (observable index) state - recover sample index| ≤ alpha

/-- CSV soundness tests the same fixed shadow and recovery against every state. -/
def InvalidShadow {Shadow : Type} {dim count : ℕ} (observable : Fin count → Operator dim)
    (recover : Shadow → Fin count → ℝ) (sample : Shadow) (beta : ℝ) : Prop :=
  ∀ state : DensityOperator dim, ∃ index,
    beta ≤ |traceMean (observable index) state - recover sample index|

/-- Evaluating recovery at the supplied sample preserves both promised answers in Lemma 3.2. -/
theorem freeze_recovery {Shadow : Type} {dim count : ℕ}
    (observable : Fin count → Operator dim) (recover : Shadow → Fin count → ℝ)
    (sample : Shadow) (alpha beta : ℝ) :
    (ValidShadow observable recover sample alpha ↔ Consistent observable (recover sample) alpha) ∧
    (InvalidShadow observable recover sample beta ↔
      Inconsistent observable (recover sample) beta) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- A dummy sample with shadow-independent recovery gives the reverse map of Lemma 3.2. -/
theorem dummy_recovery {dim count : ℕ} (observable : Fin count → Operator dim)
    (target : Fin count → ℝ) (alpha beta : ℝ) :
    (Consistent observable target alpha ↔
      ValidShadow observable (fun _ : Unit => target) () alpha) ∧
    (Inconsistent observable target beta ↔
      InvalidShadow observable (fun _ : Unit => target) () beta) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The exact forward and reverse promise maps on finite matrices in Lemma 3.2. -/
def ValidityPromise : Prop :=
  (∀ (Shadow : Type) (dim count : ℕ) (observable : Fin count → Operator dim)
    (recover : Shadow → Fin count → ℝ) (sample : Shadow) (alpha beta : ℝ),
    (ValidShadow observable recover sample alpha ↔ Consistent observable (recover sample) alpha) ∧
    (InvalidShadow observable recover sample beta ↔
      Inconsistent observable (recover sample) beta)) ∧
  (∀ (dim count : ℕ) (observable : Fin count → Operator dim) (target : Fin count → ℝ)
    (alpha beta : ℝ),
    (Consistent observable target alpha ↔
      ValidShadow observable (fun _ : Unit => target) () alpha) ∧
    (Inconsistent observable target beta ↔
      InvalidShadow observable (fun _ : Unit => target) () beta))

/-- Reading a fixed record and using a dummy record preserve the same density-witness promises. -/
theorem validity_both : ValidityPromise :=
  ⟨fun _ _ _ observable recover sample alpha beta =>
      freeze_recovery observable recover sample alpha beta,
    fun _ _ observable target alpha beta => dummy_recovery observable target alpha beta⟩

/-- A positive promise gap prevents the same instance from being both YES and NO. -/
theorem promise_disj {dim count : ℕ} {observable : Fin count → Operator dim}
    {target : Fin count → ℝ} {alpha beta : ℝ} (gap : alpha < beta)
    (yes : Consistent observable target alpha) : ¬ Inconsistent observable target beta := by
  rintro no
  obtain ⟨state, hstate⟩ := yes
  obtain ⟨index, hindex⟩ := no state
  exact (not_le_of_gt gap) (hindex.trans (hstate index))

/-- The acceptance coordinate and target probability are obtained by the same affine map. -/
def coinBias (value : ℝ) : ℝ := (1 + value) / 2

/-- The verifier rescaling halves the absolute prediction error exactly. -/
theorem coin_error (value target : ℝ) :
    |coinBias value - coinBias target| = |value - target| / 2 := by
  rw [coinBias, coinBias, ← sub_div]
  have h : 1 + value - (1 + target) = value - target := by ring
  rw [h, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- A source-normalized outcome or target yields a valid coin parameter. -/
theorem coin_in_unit {value : ℝ} (bound : |value| ≤ 1) :
    coinBias value ∈ Set.Icc (0 : ℝ) 1 := by
  have bounds := abs_le.mp bound
  exact ⟨by dsimp [coinBias]; linarith [bounds.1], by dsimp [coinBias]; linarith [bounds.2]⟩

/-- The same YES witness satisfies all the verifier's rescaled constraints. -/
theorem coin_complete {dim count : ℕ} {observable : Fin count → Operator dim}
    {target : Fin count → ℝ} {alpha : ℝ} (yes : Consistent observable target alpha) :
    ∃ state : DensityOperator dim, ∀ index,
      |coinBias (traceMean (observable index) state) - coinBias (target index)| ≤ alpha / 2 := by
  obtain ⟨state, hstate⟩ := yes
  refine ⟨state, fun index => ?_⟩
  rw [coin_error]
  linarith [hstate index]

/-- In a NO instance every state has an index strictly outside the verifier's tolerance and slack. -/
theorem coin_sound {dim count : ℕ} {observable : Fin count → Operator dim}
    {target : Fin count → ℝ} {alpha beta : ℝ} (gap : alpha < beta)
    (no : Inconsistent observable target beta) (state : DensityOperator dim) :
    ∃ index, alpha / 2 + (beta - alpha) / 4 <
      |coinBias (traceMean (observable index) state) - coinBias (target index)| := by
  obtain ⟨index, hindex⟩ := no state
  refine ⟨index, ?_⟩
  rw [coin_error]
  linarith

/-- For a nonempty finite family, the uniform fraction of successful checks is at most
the fraction remaining after removal of the violating index. -/
theorem uniform_sound {dim count : ℕ} {observable : Fin count → Operator dim}
    {target : Fin count → ℝ} {alpha beta : ℝ} (nonempty : 0 < count) (gap : alpha < beta)
    (no : Inconsistent observable target beta) (state : DensityOperator dim) :
    let passes := Finset.univ.filter fun index : Fin count =>
      |coinBias (traceMean (observable index) state) - coinBias (target index)| ≤
        alpha / 2 + (beta - alpha) / 4
    (passes.card : ℝ) / count ≤ 1 - 1 / (count : ℝ) := by
  classical
  intro passes
  obtain ⟨bad, hbad⟩ := coin_sound gap no state
  have subset : passes ⊆ Finset.univ.erase bad := by
    intro index hindex
    have hpass := (Finset.mem_filter.mp hindex).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ index⟩
    rintro rfl
    exact (not_le_of_gt hbad) hpass
  have hcard : passes.card ≤ count - 1 := by
    simpa using Finset.card_le_card subset
  have hreal : (passes.card : ℝ) ≤ (count : ℝ) - 1 := by
    apply (le_sub_iff_add_le).2
    exact_mod_cast (by omega : passes.card + 1 ≤ count)
  have denominator : (0 : ℝ) < count := by exact_mod_cast nonempty
  apply (div_le_iff₀ denominator).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt denominator)]
  exact hreal

/-- The actual Born law for computational readout after inverse basis rotation. -/
def spectralLaw {dim : ℕ} (state : DensityOperator dim)
    (basis : Matrix.unitaryGroup (Fin dim) ℂ) : FinDist (Fin dim) where
  prob b := ((basis.valᴴ * state.val * basis.val) b b).re
  nonneg b := (Complex.nonneg_iff.mp
    ((state.property.1.conjTranspose_mul_mul_same basis.val).diag_nonneg (i := b))).1
  sum_one := by
    have rightUnit : basis.val * basis.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp basis.property
    have traceRotated : Matrix.trace (basis.valᴴ * state.val * basis.val) = 1 := by
      rw [Matrix.trace_mul_comm (basis.valᴴ * state.val) basis.val, ← Matrix.mul_assoc,
        rightUnit, one_mul, state.property.2]
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re traceRotated

/-- Measuring in the specified eigenbasis and biasing the accept coin by the measured
eigenvalue gives the affine trace expectation in Proposition 3.4. -/
theorem spectral_coin {dim : ℕ} (state : DensityOperator dim)
    (basis : Matrix.unitaryGroup (Fin dim) ℂ) (eigenvalue : Fin dim → ℝ) :
    (spectralLaw state basis).expect (fun outcome => coinBias (eigenvalue outcome)) =
      coinBias (traceMean (basis.val * Matrix.diagonal (fun b => (eigenvalue b : ℂ)) * basis.valᴴ)
        state) := by
  classical
  let U : Operator dim := basis.val
  let rotated := Uᴴ * state.val * U
  let diagonal : Operator dim := Matrix.diagonal fun b => (eigenvalue b : ℂ)
  have weight : (∑ b, (rotated b b).re) = 1 := (spectralLaw state basis).sum_one
  have traceMeanRotated :
      traceMean (U * diagonal * Uᴴ) state = ∑ b, (rotated b b).re * eigenvalue b := by
    have h :
        Matrix.trace ((U * diagonal * Uᴴ) * state.val) = Matrix.trace (diagonal * rotated) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.trace_mul_comm U (diagonal * (Uᴴ * state.val))]
      simp only [rotated, Matrix.mul_assoc]
    unfold traceMean
    rw [h]
    simp only [diagonal, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  change (∑ b, (rotated b b).re * coinBias (eigenvalue b)) =
    coinBias (traceMean (U * diagonal * Uᴴ) state)
  rw [traceMeanRotated]
  simp only [coinBias, ← mul_div_assoc, mul_add, mul_one]
  rw [← Finset.sum_div, Finset.sum_add_distrib, weight]

end Qatlib.Papers.VerifyShad25.Validity
