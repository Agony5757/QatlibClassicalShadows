/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator

@[expose] public section

/-!
# The first collective spin moment in Cartesian settings

Observation 2 of [ImaiTothGuhne2024] identifies the first randomized
moment with the sum of the three collective spin variances. The six
signed Cartesian axes give the finite spherical two-design calculation
described below Eq. (8). The one-qubit up state also detects the plus
sign on the squared mean in the middle expression of Eq. (B6).
The separability bound and finite-shot inference are separate results.

## References

* [Imai, Tóth, and Gühne, 2024][ImaiTothGuhne2024]
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Concepts.ChannelTheory.Stinespring
namespace Qatlib.Papers.CollectiveRM23.SpinVariance

noncomputable section

/-- A computational-basis configuration of a register of qubits. -/
abbrev Configuration (n : ℕ) := Fin n → Fin 2

/-- The Pauli matrix on a given site tensored with the identity elsewhere. -/
def localPauli {n : ℕ} (axis : Fin 3) (site : Fin n) :
    Matrix (Configuration n) (Configuration n) ℂ :=
  fun x y => if ∀ j : Fin n, j ≠ site → x j = y j then
    pauliMatrix axis (x site) (y site)
  else 0

/-- The collective spin of Eq. (1) includes a half at each site. -/
def spin {n : ℕ} (axis : Fin 3) : Matrix (Configuration n) (Configuration n) ℂ :=
  (1 / 2 : ℂ) • ∑ site, localPauli axis site

/-- Expectation of a matrix observable in a density matrix. -/
def expectation {ι : Type} [Fintype ι] (ρ A : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (ρ * A)).re

/-- The Born variance expressed using the first two operator moments. -/
def variance {ι : Type} [Fintype ι] (ρ A : Matrix ι ι ℂ) : ℝ :=
  expectation ρ (A * A) - expectation ρ A ^ 2

/-- A sign change of the measured observable preserves its variance. -/
theorem variance_neg {ι : Type} [Fintype ι] (ρ A : Matrix ι ι ℂ) :
    variance ρ (-A) = variance ρ A := by
  rw [variance, variance, neg_mul_neg]
  simp [expectation, Matrix.trace_neg]

/-- One Cartesian coordinate of a signed axis. -/
def directionCoord (setting : Fin 3 × Bool) (axis : Fin 3) : ℝ :=
  if setting.1 = axis then (if setting.2 then 1 else -1) else 0

/-- The signed axes have zero first coordinate moments. -/
theorem direction_first_moment (axis : Fin 3) :
    (1 / 6 : ℝ) * ∑ setting : Fin 3 × Bool, directionCoord setting axis = 0 := by
  rw [Fintype.sum_prod_type]
  simp [directionCoord]

/-- The signed axes have the isotropic second moments of the two-sphere. -/
theorem direction_second_moment (i j : Fin 3) :
    (1 / 6 : ℝ) * ∑ setting : Fin 3 × Bool,
      directionCoord setting i * directionCoord setting j =
        if i = j then 1 / 3 else 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [directionCoord, Fintype.sum_bool]

/-- The six equally weighted settings of the Cartesian spherical two-design. -/
def signedObservable {ι : Type} (A : Fin 3 → Matrix ι ι ℂ)
    (setting : Fin 3 × Bool) : Matrix ι ι ℂ :=
  if setting.2 then A setting.1 else -A setting.1

/-- The signed setting measures the spin in that physical direction. -/
theorem signed_observable_eq_direction_sum {ι : Type}
    (A : Fin 3 → Matrix ι ι ℂ) (setting : Fin 3 × Bool) :
    signedObservable A setting = ∑ axis, (directionCoord setting axis : ℂ) • A axis := by
  rcases setting with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    norm_num [signedObservable, directionCoord, Fin.sum_univ_three]

/-- The first randomized moment with the source coefficient alpha equal to three. -/
def designMoment {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (A : Fin 3 → Matrix ι ι ℂ) : ℝ :=
  (3 / 6 : ℝ) * ∑ setting : Fin 3 × Bool, variance ρ (signedObservable A setting)

/-- The two antipodal settings on an axis contribute twice its variance. -/
theorem design_moment_eq {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (A : Fin 3 → Matrix ι ι ℂ) :
    designMoment ρ A = ∑ axis, variance ρ (A axis) := by
  unfold designMoment
  rw [Fintype.sum_prod_type]
  simp only [signedObservable, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
    variance_neg, ← two_mul, ← Finset.mul_sum]
  ring

/-- A finite two-design realizes Eq. (7) for the source collective spins. -/
theorem collective_design_eq {n : ℕ}
    (ρ : Matrix (Configuration n) (Configuration n) ℂ) :
    designMoment ρ spin = ∑ axis, variance ρ (spin axis) :=
  design_moment_eq ρ spin

/-- The normalized one-qubit state |0⟩⟨0|. -/
def upState : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- The up-state counterexample uses a genuine normalized density matrix. -/
theorem up_is_density : Qatlib.Foundations.PureStateMath.IsDensityOperator upState := by
  have hdiag : upState = Matrix.diagonal (![1, 0] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upState]
  constructor
  · rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  · simp [upState, Matrix.trace_fin_two]

/-- The one-site specialization of the source spin. -/
def qubitSpin (axis : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • pauliMatrix axis

/-- The displayed middle expression of (B6), with the printed plus sign. -/
def printedMoment {ι : Type} [Fintype ι] (n : ℕ) (ρ : Matrix ι ι ℂ)
    (A : Fin 3 → Matrix ι ι ℂ) : ℝ :=
  (3 / 4 : ℝ) *
    (n + (4 / 3 : ℝ) * (∑ axis, expectation ρ (A axis * A axis)) - n +
      (4 / 3 : ℝ) * (∑ axis, expectation ρ (A axis) ^ 2))

/-- The three means of the up state in the Cartesian half-Pauli bases. -/
theorem up_means : (∑ axis, expectation upState (qubitSpin axis) ^ 2) = 1 / 4 := by
  rw [Fin.sum_univ_three]
  norm_num [expectation, upState, qubitSpin, pauliX, pauliY, pauliZ,
    Matrix.trace_fin_two, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul,
    Complex.mul_re, Complex.add_re]

/-- The half-Pauli second moment gives one quarter on each axis. -/
theorem up_second_moments :
    (∑ axis, expectation upState (qubitSpin axis * qubitSpin axis)) = 3 / 4 := by
  rw [Fin.sum_univ_three]
  norm_num [expectation, upState, qubitSpin, pauliX, pauliY, pauliZ,
    Matrix.trace_fin_two, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

/-- Eq. (7) gives one half on the up state while the middle of (B6) gives one. -/
theorem up_state_discrepancy :
    designMoment upState qubitSpin = 1 / 2 ∧ printedMoment 1 upState qubitSpin = 1 := by
  constructor
  · rw [design_moment_eq]
    simp only [variance, Finset.sum_sub_distrib, up_means, up_second_moments]
    norm_num
  · rw [printedMoment, up_means, up_second_moments]
    norm_num

/-- Source finite-design variance identity and the normalized up-state discrepancy. -/
def SpinVarianceLaw : Prop :=
  (∀ (n : ℕ) (ρ : Matrix (Configuration n) (Configuration n) ℂ),
    designMoment ρ spin = ∑ axis, variance ρ (spin axis)) ∧
  Qatlib.Foundations.PureStateMath.IsDensityOperator upState ∧
  designMoment upState qubitSpin = 1 / 2 ∧ printedMoment 1 upState qubitSpin = 1

/-- The signed-axis variance law and the same-observable check of the printed sign. -/
theorem spin_variance_law : SpinVarianceLaw :=
  ⟨fun _ => collective_design_eq, up_is_density, up_state_discrepancy⟩

end
end Qatlib.Papers.CollectiveRM23.SpinVariance
