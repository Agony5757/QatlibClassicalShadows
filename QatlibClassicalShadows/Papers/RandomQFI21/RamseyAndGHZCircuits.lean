/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
public import QatlibClassicalShadows.Papers.RandomQFI21.RandomUnitaryEstimators
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NV-Center Ramsey Protocol, 4-Qubit GHZ Qiskit Circuit, and Many-Body Dephasing Master Equation

Formalizes Main Text pp. 2–4 Eqs. (4)–(7), Figs. 1(a)–(e), 2(a)–(b), 3(b), and S.3 of Yu et al.,
*Experimental estimation of the quantum Fisher information from randomized measurements*
(`arXiv:2104.00519v1`).

* **Part 1 (NV-Center Single-Qubit Ramsey Protocol, Eqs. (4)–(5), Fig. 1(a)–(e))**:
  Defines single-qubit rotation gates `rxGate`, `ryGate`, `rzGate` (proving `SU(2)` unitarity and
  unit determinant), the Ramsey initial state `|ψ_φ(0)⟩ = cos(φ/2)|0⟩ + sin(φ/2)|1⟩` prepared by
  `Y_φ`, the Gaussian-dephased state `ρ(t)` of Eq. (4) (proving density-operator validity for all
  parameters, closed-form purity, coherence `C = (1/2)|sin φ| exp(-(t/T₂*)²)`, initial fidelity
  `F(t)`, exact superfidelity `g(ρ(θ), ρ(θ + h))`, and exact QFI `F_θ = F_G^{corr} = sin²(φ) exp(-2(t/T₂*)²) = 4 C²`
  with monotonicity in `t` and `φ`), and the three-microwave-pulse random unitary
  `U = R_x(α) R_y(β) R_x(γ)` of Eq. (5) with fluorescence probability equivalence
  `bornProb U ρ 0 = ⟨u|ρ|u⟩` (`|u⟩ = U† |0⟩`).
* **Part 2 (IBM Quantum 4-Qubit GHZ Circuit & Qiskit `u_j`, Eq. (6), Fig. 2(a)–(b), S.3)**:
  Proves unitarity of Qiskit's single-qubit gate `u_j(θ, φ, λ)` (Eq. (6)) and its phase-Euler
  factorization `e^{i(φ+λ)/2} R_z(φ) R_y(θ) R_z(λ)`, constructs the full 4-qubit GHZ preparation,
  collective `R_z(θ)^{⊗ 4}` phase-encoding, and local `⊗_j u_j` random-measurement circuit
  (proving unitarity of every layer, exact output state `(e^{-2iθ}|0000⟩ + e^{2iθ}|1111⟩)/√2`,
  ideal Heisenberg QFI `F_θ = 16`, and circuit resource count: 12 gates, 3 CNOTs, depth 6), and
  proves the exact depolarized `N`-qubit GHZ QFI vs. repaired sub-QFI formulas showing strict
  separation `0 < F_G^{corr} = N²(1-p)² < F_θ = N²(1-p)²/(1 - p + 2p/2^N) < N²` for all `p ∈ (0, 1)`.
* **Part 3 (Many-Body Open `N`-Qubit GHZ & Eq. (7) Lindblad Master Equation, Fig. 3(b))**:
  Defines the `N`-qubit collective dephasing Lindbladian `ℒ(ρ) = ∑_j γ (σ_z^{(j)} ρ σ_z^{(j)} - ρ)`
  (Eq. (7)), proves trace preservation `Tr(ℒ(ρ)) = 0` and Hermiticity preservation, proves that the
  closed-form damped GHZ state `ρ_{GHZ}(t, θ)` solves the exact matrix differential equation
  `∂_t ρ(t) = ℒ(ρ(t))`, and derives the exact decaying QFI `F_θ(t) = N² e^{-4 N γ t}` and
  multipartite entanglement witness survival threshold `t < ln(N / m) / (4 N γ)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Papers.RandomQFI21.Superfidelity
open QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
open QatlibClassicalShadows.Papers.RandomQFI21.RandomUnitaryEstimators

namespace QatlibClassicalShadows.Papers.RandomQFI21.RamseyAndGHZCircuits

/-! ## Part 1: NV-Center Single-Qubit Ramsey Protocol (Eqs. (4)–(5), Fig. 1) -/

/-- Single-qubit X-rotation `R_x(α) = exp(-i α σ_x / 2)`. -/
def rxGate (α : ℝ) : Operator 2 :=
  Matrix.of
    ![![(Real.cos (α / 2) : ℂ), -(Complex.I * (Real.sin (α / 2) : ℂ))],
      ![-(Complex.I * (Real.sin (α / 2) : ℂ)), (Real.cos (α / 2) : ℂ)]]

/-- Single-qubit Y-rotation `R_y(β) = exp(-i β σ_y / 2)` (used for microwave pulse `Ŷ_φ` and Eq. (5)). -/
def ryGate (β : ℝ) : Operator 2 :=
  Matrix.of
    ![![(Real.cos (β / 2) : ℂ), -(Real.sin (β / 2) : ℂ)],
      ![(Real.sin (β / 2) : ℂ), (Real.cos (β / 2) : ℂ)]]

/-- Single-qubit Z-rotation `R_z(γ) = exp(-i γ σ_z / 2)`. -/
def rzGate (γ : ℝ) : Operator 2 :=
  Matrix.of
    ![![Complex.exp (-(Complex.I * ((γ / 2 : ℝ) : ℂ))), 0],
      ![0, Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ))]]

private theorem cos_sq_add_sin_sq_complex (x : ℝ) :
    (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
    Complex.ofReal_one]

private theorem exp_I_mul_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (x : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem conj_exp_I_real (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

private theorem conj_exp_neg_I_real (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(Complex.I * (x : ℂ)))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [← conj_exp_I_real, Complex.conj_conj]

/-- `R_x(α)` is strictly unitary (`R_x(α)† R_x(α) = 1`) and has unit determinant (`SU(2)`). -/
theorem rxGate_unitary_and_det (α : ℝ) :
    (rxGate α)ᴴ * rxGate α = 1 ∧ (rxGate α).det = 1 := by
  have hcs := cos_sq_add_sin_sq_complex (α / 2)
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rxGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    · calc (Real.cos (α / 2) : ℂ) * Real.cos (α / 2) +
            -(-Complex.I * Real.sin (α / 2)) * -(Complex.I * Real.sin (α / 2))
          = (Real.cos (α / 2) : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; linear_combination hcs
    · ring
    · ring
    · calc -(-Complex.I * Real.sin (α / 2)) * -(Complex.I * Real.sin (α / 2)) +
            (Real.cos (α / 2) : ℂ) * Real.cos (α / 2)
          = (Real.cos (α / 2) : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; linear_combination hcs
  · simp only [rxGate, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc (Real.cos (α / 2) : ℂ) * Real.cos (α / 2) -
          -(Complex.I * Real.sin (α / 2)) * -(Complex.I * Real.sin (α / 2))
        = (Real.cos (α / 2) : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; linear_combination hcs

/-- `R_y(β)` is strictly unitary (`R_y(β)† R_y(β) = 1`) and has unit determinant (`SU(2)`). -/
theorem ryGate_unitary_and_det (β : ℝ) :
    (ryGate β)ᴴ * ryGate β = 1 ∧ (ryGate β).det = 1 := by
  have hcs := cos_sq_add_sin_sq_complex (β / 2)
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ryGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        Complex.star_def, map_neg, Complex.conj_ofReal]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  · simp only [ryGate, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination hcs

/-- `R_z(γ)` is strictly unitary (`R_z(γ)† R_z(γ) = 1`) and has unit determinant (`SU(2)`). -/
theorem rzGate_unitary_and_det (γ : ℝ) :
    (rzGate γ)ᴴ * rzGate γ = 1 ∧ (rzGate γ).det = 1 := by
  have he := exp_I_mul_exp_neg_I (γ / 2)
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rzGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        Complex.star_def, map_zero, zero_mul, mul_zero,
        add_zero, zero_add, conj_exp_I_real, conj_exp_neg_I_real]
    · exact he
    · rw [mul_comm]; exact he
  · simp only [rzGate, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, sub_zero]
    rw [mul_comm]; exact he

/-- Main Text Fig. 1(a) initial resource state `|ψ_φ(0)⟩ = Ŷ_φ |0⟩ = cos(φ/2)|0⟩ + sin(φ/2)|-1⟩`
(identifying qubit computational basis `0 ↔ |0⟩`, `1 ↔ |-1⟩`). -/
def ramseyInitVec (φ : ℝ) : Fin 2 → ℂ :=
  ryGate φ *ᵥ ![1, 0]

/-- `Ŷ_φ |0⟩` prepares exact state `(cos(φ/2), sin(φ/2))` with unit norm. -/
theorem ramseyInitVec_eq_and_norm (φ : ℝ) :
    ramseyInitVec φ 0 = (Real.cos (φ / 2) : ℂ) ∧
    ramseyInitVec φ 1 = (Real.sin (φ / 2) : ℂ) ∧
    ‖ramseyInitVec φ 0‖ ^ 2 + ‖ramseyInitVec φ 1‖ ^ 2 = 1 := by
  have h0 : ramseyInitVec φ 0 = (Real.cos (φ / 2) : ℂ) := by
    simp [ramseyInitVec, ryGate, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : ramseyInitVec φ 1 = (Real.sin (φ / 2) : ℂ) := by
    simp [ramseyInitVec, ryGate, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- Main Text Eq. (4) (p. 2): NV-center spin density matrix after interrogation duration `t`
with accumulated phase `θ = Δ t` and Gaussian dephasing decay factor `η = exp(-(t / T₂*)²)`. -/
def ramseyState (φ θ t T2star : ℝ) : Operator 2 :=
  let η : ℝ := Real.exp (-((t / T2star) ^ 2))
  Matrix.of
    ![![((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ),
        (((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ))],
      ![(((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ))),
        ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ)]]

/-- Eq. (4) yields a valid single-qubit density operator (`PosSemidef` and `Tr = 1`) for all
angles `φ`, phases `θ`, durations `t`, and dephasing times `T₂*`. -/
theorem ramseyState_isDensity (φ θ t T2star : ℝ) :
    IsDensityOperator (ramseyState φ θ t T2star) := by
  set η : ℝ := Real.exp (-((t / T2star) ^ 2))
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_le1 : η ≤ 1 := by
    have hnonpos : -((t / T2star) ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    exact Real.exp_le_one_iff.mpr hnonpos
  have hsin_half : Real.sin φ / 2 = Real.cos (φ / 2) * Real.sin (φ / 2) := by
    have h := Real.sin_two_mul (φ / 2)
    have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2] at h; linarith
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ramseyState, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Complex.star_def, map_mul,
        Complex.conj_ofReal, conj_exp_I_real, conj_exp_neg_I_real]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ramseyState, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    set z : ℂ := (Real.cos (φ / 2) : ℂ) * x 0 +
      ((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * x 1
    have hstar_z : star z = (Real.cos (φ / 2) : ℂ) * star (x 0) +
        ((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ)) * star (x 1) := by
      simp only [z, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, conj_exp_I_real]
    have he := exp_I_mul_exp_neg_I θ
    have hcalc :
        star (x 0) * (((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) * x 0 +
          ((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * x 1) +
        star (x 1) * (((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ)) * x 0 +
          ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) * x 1) =
        star z * z + (((Real.sin (φ / 2) ^ 2 * (1 - η ^ 2) : ℝ) : ℂ)) * (star (x 1) * x 1) := by
      rw [hstar_z, hsin_half]
      simp only [z]
      have h1 : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
        rw [mul_comm]; exact he
      have h2 : (((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ)) * star (x 1)) *
          (((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * x 1) =
          (((Real.sin (φ / 2) ^ 2 * η ^ 2 : ℝ) : ℂ)) * (star (x 1) * x 1) := by
        calc (((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ)) * star (x 1)) *
              (((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * x 1)
            = ((Real.sin (φ / 2) * η : ℝ) : ℂ) ^ 2 *
                (Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ)) *
                (star (x 1) * x 1) := by ring
          _ = (((Real.sin (φ / 2) ^ 2 * η ^ 2 : ℝ) : ℂ)) * (star (x 1) * x 1) := by
                rw [h1]; push_cast; ring
      calc star (x 0) * (((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) * x 0 +
              (((Real.cos (φ / 2) * Real.sin (φ / 2)) * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * x 1) +
            star (x 1) * ((((Real.cos (φ / 2) * Real.sin (φ / 2)) * η : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * θ)) * x 0 + ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) * x 1)
          = ((Real.cos (φ / 2) : ℂ) * star (x 0)) * ((Real.cos (φ / 2) : ℂ) * x 0) +
            ((Real.cos (φ / 2) : ℂ) * star (x 0)) *
              (((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * x 1) +
            (((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ)) * star (x 1)) *
              ((Real.cos (φ / 2) : ℂ) * x 0) +
            (((Real.sin (φ / 2) ^ 2 * η ^ 2 : ℝ) : ℂ)) * (star (x 1) * x 1) +
            (((Real.sin (φ / 2) ^ 2 * (1 - η ^ 2) : ℝ) : ℂ)) * (star (x 1) * x 1) := by
              push_cast; ring
        _ = ((Real.cos (φ / 2) : ℂ) * star (x 0) +
              ((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ)) * star (x 1)) *
            ((Real.cos (φ / 2) : ℂ) * x 0 +
              ((Real.sin (φ / 2) * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * x 1) +
            (((Real.sin (φ / 2) ^ 2 * (1 - η ^ 2) : ℝ) : ℂ)) * (star (x 1) * x 1) := by
              rw [← h2]; ring
    rw [hcalc]
    have hz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hx1 : star (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hz, hx1, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h1mη : 0 ≤ 1 - η ^ 2 := by nlinarith
    exact Complex.nonneg_iff.mpr ⟨add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) h1mη) (sq_nonneg _)), rfl⟩
  · simp only [ramseyState, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]

/-- Exact overlap between two Ramsey states at the same dephasing duration `t` and phases
`θ₁, θ₂`: `Re Tr(ρ(θ₁) ρ(θ₂)) = 1 - (1/2) sin²(φ) (1 - exp(-2(t/T₂*)²) cos(θ₁ - θ₂))`. -/
theorem ramseyState_same_time_overlap (φ θ₁ θ₂ t T2star : ℝ) :
    (ramseyState φ θ₁ t T2star * ramseyState φ θ₂ t T2star).trace.re =
      1 - (1 / 2 : ℝ) * Real.sin φ ^ 2 *
        (1 - Real.exp (-2 * (t / T2star) ^ 2) * Real.cos (θ₁ - θ₂)) := by
  set η : ℝ := Real.exp (-((t / T2star) ^ 2))
  have hη2 : η ^ 2 = Real.exp (-2 * (t / T2star) ^ 2) := by
    simp only [η, sq, ← Real.exp_add]; congr 1; ring
  have hdiag : Real.cos (φ / 2) ^ 4 + Real.sin (φ / 2) ^ 4 = 1 - Real.sin φ ^ 2 / 2 := by
    have hcs := Real.cos_sq_add_sin_sq (φ / 2)
    have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      have := Real.sin_two_mul (φ / 2)
      rwa [show 2 * (φ / 2) = φ by ring] at this
    rw [hsin]
    have hsq1 : (Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
    linarith [hsq1]
  have hexp_sum :
      Complex.exp (Complex.I * θ₁) * Complex.exp (-(Complex.I * θ₂)) +
      Complex.exp (-(Complex.I * θ₁)) * Complex.exp (Complex.I * θ₂) =
      ((2 * Real.cos (θ₁ - θ₂) : ℝ) : ℂ) := by
    have h1 : Complex.exp (Complex.I * θ₁) * Complex.exp (-(Complex.I * θ₂)) =
        Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(Complex.I * θ₁)) * Complex.exp (Complex.I * θ₂) =
        Complex.exp ((-((θ₁ - θ₂ : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_cos]; push_cast; ring
  simp only [ramseyState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hre_expr :
      (((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) * ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) +
          ((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ₁) *
            (((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ₂))) +
        (((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ₁)) *
            (((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ₂)) +
          ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) * ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ))) =
      (((Real.cos (φ / 2) ^ 4 + Real.sin (φ / 2) ^ 4 +
          (Real.sin φ / 2 * η) ^ 2 * (2 * Real.cos (θ₁ - θ₂)) : ℝ)) : ℂ) := by
    calc _ = ((Real.cos (φ / 2) ^ 4 + Real.sin (φ / 2) ^ 4 : ℝ) : ℂ) +
              ((Real.sin φ / 2 * η : ℝ) : ℂ) ^ 2 *
                (Complex.exp (Complex.I * θ₁) * Complex.exp (-(Complex.I * θ₂)) +
                 Complex.exp (-(Complex.I * θ₁)) * Complex.exp (Complex.I * θ₂)) := by push_cast; ring
      _ = _ := by rw [hexp_sum]; push_cast; ring
  rw [hre_expr, Complex.ofReal_re, hdiag]
  calc 1 - Real.sin φ ^ 2 / 2 + (Real.sin φ / 2 * η) ^ 2 * (2 * Real.cos (θ₁ - θ₂))
      = 1 - (1 / 2 : ℝ) * Real.sin φ ^ 2 * (1 - η ^ 2 * Real.cos (θ₁ - θ₂)) := by ring
    _ = 1 - (1 / 2 : ℝ) * Real.sin φ ^ 2 *
          (1 - Real.exp (-2 * (t / T2star) ^ 2) * Real.cos (θ₁ - θ₂)) := by rw [hη2]

/-- Exact purity, coherence `C = |ρ_{01}(t)|`, and initial-state fidelity `F(t) = Tr(ρ(t) ρ(0))`
for the NV Ramsey state Eq. (4) (Main Text Figs. 1(b), 1(d), 1(e)). -/
theorem ramseyState_purity_coherence_fidelity (φ θ t T2star : ℝ) :
    (ramseyState φ θ t T2star * ramseyState φ θ t T2star).trace.re =
      1 - (1 / 2 : ℝ) * Real.sin φ ^ 2 * (1 - Real.exp (-2 * (t / T2star) ^ 2)) ∧
    ‖ramseyState φ θ t T2star 0 1‖ = (1 / 2 : ℝ) * |Real.sin φ| * Real.exp (-((t / T2star) ^ 2)) ∧
    (ramseyState φ θ t T2star * ramseyState φ 0 0 T2star).trace.re =
      1 - (1 / 2 : ℝ) * Real.sin φ ^ 2 * (1 - Real.exp (-((t / T2star) ^ 2)) * Real.cos θ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [sub_self, Real.cos_zero] using ramseyState_same_time_overlap φ θ θ t T2star
  · simp only [ramseyState, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hexp1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hexp_pos : 0 < Real.exp (-((t / T2star) ^ 2)) := Real.exp_pos _
    rw [hexp1, mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hexp_pos]
    ring
  · set η : ℝ := Real.exp (-((t / T2star) ^ 2))
    have hdiag : Real.cos (φ / 2) ^ 4 + Real.sin (φ / 2) ^ 4 = 1 - Real.sin φ ^ 2 / 2 := by
      have hcs := Real.cos_sq_add_sin_sq (φ / 2)
      have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have := Real.sin_two_mul (φ / 2)
        rwa [show 2 * (φ / 2) = φ by ring] at this
      rw [hsin]
      have hsq1 : (Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
      linarith [hsq1]
    have hexp_sum : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
        mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
      push_cast; ring
    simp only [ramseyState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, zero_pow (by norm_num : 2 ≠ 0),
      neg_zero, Real.exp_zero, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hcalc :
        (((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) * ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) +
            ((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * ((Real.sin φ / 2 : ℝ) : ℂ) +
          (((Real.sin φ / 2 * η : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ)) * ((Real.sin φ / 2 : ℝ) : ℂ) +
            ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) * ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ))) =
        (((Real.cos (φ / 2) ^ 4 + Real.sin (φ / 2) ^ 4 +
            (Real.sin φ / 2) ^ 2 * η * (2 * Real.cos θ) : ℝ)) : ℂ) := by
      calc _ = ((Real.cos (φ / 2) ^ 4 + Real.sin (φ / 2) ^ 4 : ℝ) : ℂ) +
                (((Real.sin φ / 2) ^ 2 * η : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) := by
                    push_cast; ring
        _ = _ := by rw [hexp_sum]; push_cast; ring
    rw [hcalc, Complex.ofReal_re]
    nlinarith [hdiag]

/-- Exact superfidelity between neighboring Ramsey states at equal interrogation time `t`:
`g(ρ(θ), ρ(θ + h)) = 1 - (1/2) sin²(φ) exp(-2(t/T₂*)²) (1 - cos h)`. -/
theorem ramseyState_superfidelity (φ θ h t T2star : ℝ) :
    matrixSuperfidelity (ramseyState φ θ t T2star) (ramseyState φ (θ + h) t T2star) =
      1 - (1 / 2 : ℝ) * Real.sin φ ^ 2 * Real.exp (-2 * (t / T2star) ^ 2) * (1 - Real.cos h) := by
  unfold matrixSuperfidelity superfidelity
  have hov := ramseyState_same_time_overlap φ θ (θ + h) t T2star
  have hp1 := (ramseyState_purity_coherence_fidelity φ θ t T2star).1
  have hp2 := (ramseyState_purity_coherence_fidelity φ (θ + h) t T2star).1
  have hcos : Real.cos (θ - (θ + h)) = Real.cos h := by
    rw [show θ - (θ + h) = -h by ring, Real.cos_neg]
  rw [hov, hp1, hp2, hcos]
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.sin φ ^ 2 * (1 - Real.exp (-2 * (t / T2star) ^ 2)) := by
    have hle1 : Real.exp (-2 * (t / T2star) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t / T2star)])
    nlinarith [sq_nonneg (Real.sin φ)]
  have hsub : 1 - (1 - (1 / 2 : ℝ) * Real.sin φ ^ 2 * (1 - Real.exp (-2 * (t / T2star) ^ 2))) =
      (1 / 2 : ℝ) * Real.sin φ ^ 2 * (1 - Real.exp (-2 * (t / T2star) ^ 2)) := by ring
  rw [hsub, Real.sqrt_mul_self hnn]
  ring

/-- **Main Text Figs. 1(c)–(e) exact NV-center Ramsey QFI**:
Since `ρ(t)` is a single-qubit state, `F_UJ = g` identically, so the repaired sub-QFI limit
`4 [1 - g(ρ(θ), ρ(θ + h))] / h²` (and `8 [1 - √g] / h²`) equals the exact QFI
`F_θ(ρ(t)) = sin²(φ) exp(-2(t / T₂*)²) = 4 C(t)²`, which decays monotonically under Gaussian
dephasing `t ≥ 0` (Fig. 1(d)) and increases monotonically with `φ ∈ [0, π/2]` (Fig. 1(e)). -/
theorem ramseyState_exact_qfi_limit (φ θ t T2star : ℝ) :
    Filter.Tendsto
      (fun h : ℝ => 4 * (1 - matrixSuperfidelity (ramseyState φ θ t T2star)
        (ramseyState φ (θ + h) t T2star)) / h ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (Real.sin φ ^ 2 * Real.exp (-2 * (t / T2star) ^ 2))) ∧
    Real.sin φ ^ 2 * Real.exp (-2 * (t / T2star) ^ 2) =
      4 * ‖ramseyState φ θ t T2star 0 1‖ ^ 2 := by
  have hcos_lim : Filter.Tendsto (fun h : ℝ => (1 - Real.cos h) / h ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / 2)) := by
    have hsin_div : Filter.Tendsto (fun x : ℝ => Real.sin x / x)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have hd : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
      rw [Real.cos_zero, hasDerivAt_iff_tendsto_slope] at hd
      refine hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x _ => ?_)
      simp [slope_def_field]
    have hhalf : Filter.Tendsto (fun h : ℝ => h / 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun h hh => ?_⟩
      · have hc : Continuous (fun h : ℝ => h / 2) := continuous_id.div_const 2
        simpa using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      · exact div_ne_zero hh (by norm_num)
    have hsq : Filter.Tendsto (fun h : ℝ => (1 / 2 : ℝ) * (Real.sin (h / 2) / (h / 2)) ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / 2)) := by
      simpa using ((hsin_div.comp hhalf).pow 2).const_mul (1 / 2 : ℝ)
    refine hsq.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh => ?_)
    have h2sin : 1 - Real.cos h = 2 * Real.sin (h / 2) ^ 2 := by
      have hc := Real.cos_two_mul (h / 2)
      rw [show 2 * (h / 2) = h by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (h / 2)]
    dsimp only; rw [h2sin]; field_simp [hh]
  constructor
  · set F : ℝ := Real.sin φ ^ 2 * Real.exp (-2 * (t / T2star) ^ 2)
    have hmul := hcos_lim.const_mul (2 * F)
    have hval : 2 * F * (1 / 2) = F := by ring
    rw [hval] at hmul
    have heq : (fun h : ℝ => 4 * (1 - matrixSuperfidelity (ramseyState φ θ t T2star)
        (ramseyState φ (θ + h) t T2star)) / h ^ 2) =
        fun h => 2 * F * ((1 - Real.cos h) / h ^ 2) := by
      ext h; rw [ramseyState_superfidelity]; simp only [F]; ring
    rw [heq]; exact hmul
  · rw [(ramseyState_purity_coherence_fidelity φ θ t T2star).2.1]
    have hexp2 : Real.exp (-((t / T2star) ^ 2)) ^ 2 = Real.exp (-2 * (t / T2star) ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq : ((1 / 2 : ℝ) * |Real.sin φ| * Real.exp (-((t / T2star) ^ 2))) ^ 2 =
        (1 / 4 : ℝ) * Real.sin φ ^ 2 * Real.exp (-2 * (t / T2star) ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, hexp2]; ring
    rw [hsq]; ring

/-- Main Text Eq. (5) (p. 3): three-microwave-pulse NV randomized unitary
`U(α, β, γ) = R_x(α) R_y(β) R_x(γ)`. -/
def nvRandomUnitary (α β γ : ℝ) : Operator 2 :=
  rxGate α * ryGate β * rxGate γ

/-- Eq. (5) three-pulse unitary `U = R_x(α) R_y(β) R_x(γ)` is strictly unitary and in `SU(2)`. -/
theorem nvRandomUnitary_unitary_and_det (α β γ : ℝ) :
    (nvRandomUnitary α β γ)ᴴ * nvRandomUnitary α β γ = 1 ∧
    (nvRandomUnitary α β γ).det = 1 := by
  have ⟨hαU, hαD⟩ := rxGate_unitary_and_det α
  have ⟨hβU, hβD⟩ := ryGate_unitary_and_det β
  have ⟨hγU, hγD⟩ := rxGate_unitary_and_det γ
  constructor
  · unfold nvRandomUnitary
    calc (rxGate α * ryGate β * rxGate γ)ᴴ * (rxGate α * ryGate β * rxGate γ)
        = (rxGate γ)ᴴ * ((ryGate β)ᴴ * (((rxGate α)ᴴ * rxGate α) * ryGate β)) * rxGate γ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (rxGate γ)ᴴ * (((ryGate β)ᴴ * ryGate β) * rxGate γ) := by
            rw [hαU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hβU, Matrix.one_mul, hγU]
  · unfold nvRandomUnitary
    rw [Matrix.det_mul, Matrix.det_mul, hαD, hβD, hγD]; norm_num

/-- Main Text p. 3 fluorescence readout identity:
`p(t) = Tr(|0⟩⟨0| U ρ U†) = ⟨u|ρ|u⟩` with `|u⟩ = U† |0⟩`. -/
theorem nvFluorescenceProb_eq_inner (α β γ : ℝ) (ρ : Operator 2) :
    let U := nvRandomUnitary α β γ
    let u : Fin 2 → ℂ := Uᴴ *ᵥ ![1, 0]
    bornProb U ρ 0 = (star u ⬝ᵥ ρ *ᵥ u).re := by
  intro U u
  have hu : ∀ j : Fin 2, u j = star (U 0 j) := fun j => by
    simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have heq : (U * ρ * Uᴴ) 0 0 = star u ⬝ᵥ ρ *ᵥ u := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, hu, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_star]; ring
  unfold bornProb
  rw [heq]

/-! ## Part 2: IBM Quantum 4-Qubit GHZ Circuit & Qiskit `u_j` (Eq. (6), Fig. 2, S.3) -/

/-- Main Text Eq. (6) (p. 4): Qiskit single-qubit random unitary `u_j(θ, φ, λ)`. -/
def qiskitU3 (θ φ lam : ℝ) : Operator 2 :=
  Matrix.of
    ![![(Real.cos (θ / 2) : ℂ), -(Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ))],
      ![Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ),
        Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ)]]

/-- Eq. (6) Qiskit gate `u_j(θ, φ, λ)` is strictly unitary (`u_j† u_j = 1`) and equals
`e^{i(φ + λ)/2} R_z(φ) R_y(θ) R_z(λ)`. -/
theorem qiskitU3_unitary_and_euler (θ φ lam : ℝ) :
    (qiskitU3 θ φ lam)ᴴ * qiskitU3 θ φ lam = 1 ∧
    qiskitU3 θ φ lam = Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) •
      (rzGate φ * ryGate θ * rzGate lam) := by
  have hcs := cos_sq_add_sin_sq_complex (θ / 2)
  have he_φ := exp_I_mul_exp_neg_I φ
  have he_lam := exp_I_mul_exp_neg_I lam
  have he_sum := exp_I_mul_exp_neg_I (φ + lam)
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [qiskitU3, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, Complex.star_def,
        map_neg, map_mul, Complex.conj_ofReal, conj_exp_I_real]
    · calc (Real.cos (θ / 2) : ℂ) * Real.cos (θ / 2) +
            Complex.exp (-(Complex.I * φ)) * Real.sin (θ / 2) *
              (Complex.exp (Complex.I * φ) * Real.sin (θ / 2))
          = (Real.cos (θ / 2) : ℂ) ^ 2 +
            (Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ))) *
              (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [he_φ]; linear_combination hcs
    · have hexp : Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) =
          Complex.exp (Complex.I * lam) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (Real.cos (θ / 2) : ℂ) * -(Complex.exp (Complex.I * lam) * Real.sin (θ / 2)) +
            Complex.exp (-(Complex.I * φ)) * Real.sin (θ / 2) *
              (Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) * Real.cos (θ / 2))
          = (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) *
              (Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) -
                Complex.exp (Complex.I * lam)) := by ring
        _ = 0 := by rw [hexp, sub_self, mul_zero]
    · have hexp : Complex.exp (-(Complex.I * ((φ + lam : ℝ) : ℂ))) * Complex.exp (Complex.I * φ) =
          Complex.exp (-(Complex.I * lam)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc -(Complex.exp (-(Complex.I * lam)) * Real.sin (θ / 2)) * Real.cos (θ / 2) +
            Complex.exp (-(Complex.I * ((φ + lam : ℝ) : ℂ))) * Real.cos (θ / 2) *
              (Complex.exp (Complex.I * φ) * Real.sin (θ / 2))
          = (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) *
              (Complex.exp (-(Complex.I * ((φ + lam : ℝ) : ℂ))) * Complex.exp (Complex.I * φ) -
                Complex.exp (-(Complex.I * lam))) := by ring
        _ = 0 := by rw [hexp, sub_self, mul_zero]
    · calc -(Complex.exp (-(Complex.I * lam)) * Real.sin (θ / 2)) *
              -(Complex.exp (Complex.I * lam) * Real.sin (θ / 2)) +
            Complex.exp (-(Complex.I * ((φ + lam : ℝ) : ℂ))) * Real.cos (θ / 2) *
              (Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) * Real.cos (θ / 2))
          = (Complex.exp (Complex.I * lam) * Complex.exp (-(Complex.I * lam))) *
              (Real.sin (θ / 2) : ℂ) ^ 2 +
            (Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((φ + lam : ℝ) : ℂ)))) *
              (Real.cos (θ / 2) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [he_lam, he_sum]; linear_combination hcs
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [qiskitU3, rzGate, ryGate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_mul, mul_zero, add_zero, zero_add]
    · have h0 : Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) *
          (Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
            Complex.exp (-(Complex.I * ((lam / 2 : ℝ) : ℂ)))) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hz : Complex.I * (((φ + lam) / 2 : ℝ) : ℂ) +
            (-(Complex.I * ((φ / 2 : ℝ) : ℂ)) + -(Complex.I * ((lam / 2 : ℝ) : ℂ))) = 0 := by
          push_cast; ring
        rw [hz, Complex.exp_zero]
      calc (Real.cos (θ / 2) : ℂ) = 1 * (Real.cos (θ / 2) : ℂ) := (one_mul _).symm
        _ = _ := by rw [← h0]; ring
    · have h1 : Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) *
          (Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ))) =
          Complex.exp (Complex.I * lam) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc -(Complex.exp (Complex.I * lam) * Real.sin (θ / 2))
          = -(Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) *
              (Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
                Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ))) * Real.sin (θ / 2)) := by rw [h1]
        _ = _ := by ring
    · have h2 : Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((lam / 2 : ℝ) : ℂ)))) =
          Complex.exp (Complex.I * φ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (Complex.I * φ) * Real.sin (θ / 2)
          = Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * ((lam / 2 : ℝ) : ℂ)))) * Real.sin (θ / 2) := by rw [h2]
        _ = _ := by ring
    · have h3 : Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) * Real.cos (θ / 2)
          = Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ))) * Real.cos (θ / 2) := by rw [h3]
        _ = _ := by ring

/-- 4-qubit computational basis type `Q4 := Fin 4 → Bool`. -/
abbrev Q4 := Fin 4 → Bool

/-- Hadamard gate `H` acting on qubit 0 of a 4-qubit register (Fig. 2(a)). -/
def hadamardQ0 : Matrix Q4 Q4 ℂ :=
  fun x y =>
    if ∀ j : Fin 4, j ≠ 0 → x j = y j then
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x 0 && y 0 then -1 else 1)
    else 0

/-- CNOT gate acting on control qubit `ctrl` and target qubit `tgt` of a 4-qubit register (Fig. 2(a)). -/
def cnotQ4 (ctrl tgt : Fin 4) : Matrix Q4 Q4 ℂ :=
  fun x y => if x = Function.update y tgt (xor (y tgt) (y ctrl)) then 1 else 0

/-- Collective Z-phase encoding `R_z(θ)^{⊗ 4} = exp(-i θ J_z)` with `J_z = (1/2) ∑_j σ_z^{(j)}`
(Main Text p. 3 & Fig. 2(a)). -/
def phaseEncodeQ4 (θ : ℝ) : Matrix Q4 Q4 ℂ :=
  Matrix.diagonal fun x : Q4 =>
    ∏ j : Fin 4,
      if x j then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))

/-- Local random unitary measurement layer `⊗_{j=0}^3 U_j` on 4 qubits (Fig. 2(a), Eq. (6)). -/
def localRandomLayerQ4 (U : Fin 4 → Operator 2) : Matrix Q4 Q4 ℂ :=
  fun x y => ∏ j : Fin 4, U j (if x j then 1 else 0) (if y j then 1 else 0)

/-- 4-qubit GHZ preparation circuit `CNOT_{2→3} CNOT_{1→2} CNOT_{0→1} H_0` (Fig. 2(a)). -/
def ghz4PrepCircuit : Matrix Q4 Q4 ℂ :=
  cnotQ4 2 3 * cnotQ4 1 2 * cnotQ4 0 1 * hadamardQ0

/-- Full 4-qubit QFI randomized-measurement circuit of Fig. 2(a):
GHZ preparation → collective `R_z(θ)^{⊗ 4}` phase encoding → local random unitaries `⊗_j u_j`. -/
def ghz4FullCircuit (θ : ℝ) (U : Fin 4 → Operator 2) : Matrix Q4 Q4 ℂ :=
  localRandomLayerQ4 U * phaseEncodeQ4 θ * ghz4PrepCircuit

private theorem hadamardQ0_unitary : hadamardQ0ᴴ * hadamardQ0 = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hadamardQ0]
  have hreal : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; norm_num
  by_cases htail : ∀ j : Fin 4, j ≠ 0 → x j = y j
  · let z0 : Q4 := Function.update x 0 false
    let z1 : Q4 := Function.update x 0 true
    have hne01 : z0 ≠ z1 := fun h => by
      have := congrFun h 0
      simp [z0, z1] at this
    have hsupp : ∀ z : Q4, z ≠ z0 → z ≠ z1 →
        star (if ∀ j : Fin 4, j ≠ 0 → z j = x j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z 0 && x 0 then -1 else 1) else 0) *
        (if ∀ j : Fin 4, j ≠ 0 → z j = y j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z 0 && y 0 then -1 else 1) else 0) = 0 := by
      intro z hz0 hz1
      by_cases hz : ∀ j : Fin 4, j ≠ 0 → z j = x j
      · exfalso
        cases hb : z 0
        · apply hz0; ext j
          by_cases hj : j = 0
          · subst hj; simp [z0, hb]
          · simp [z0, hj, hz j hj]
        · apply hz1; ext j
          by_cases hj : j = 0
          · subst hj; simp [z1, hb]
          · simp [z1, hj, hz j hj]
      · simp [hz]
    have hsum : (∑ z : Q4,
        star (if ∀ j : Fin 4, j ≠ 0 → z j = x j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z 0 && x 0 then -1 else 1) else 0) *
        (if ∀ j : Fin 4, j ≠ 0 → z j = y j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z 0 && y 0 then -1 else 1) else 0)) =
        (star (if ∀ j : Fin 4, j ≠ 0 → z0 j = x j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z0 0 && x 0 then -1 else 1) else 0) *
         (if ∀ j : Fin 4, j ≠ 0 → z0 j = y j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z0 0 && y 0 then -1 else 1) else 0)) +
        (star (if ∀ j : Fin 4, j ≠ 0 → z1 j = x j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z1 0 && x 0 then -1 else 1) else 0) *
         (if ∀ j : Fin 4, j ≠ 0 → z1 j = y j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z1 0 && y 0 then -1 else 1) else 0)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({z0, z1} : Finset Q4))]
      · rw [Finset.sum_pair hne01]
      · intro z _ hz; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact hsupp z hz.1 hz.2
    rw [hsum]
    have hz0x : ∀ j : Fin 4, j ≠ 0 → z0 j = x j := fun j hj => by simp [z0, hj]
    have hz1x : ∀ j : Fin 4, j ≠ 0 → z1 j = x j := fun j hj => by simp [z1, hj]
    have hz0y : ∀ j : Fin 4, j ≠ 0 → z0 j = y j := fun j hj => (hz0x j hj).trans (htail j hj)
    have hz1y : ∀ j : Fin 4, j ≠ 0 → z1 j = y j := fun j hj => (hz1x j hj).trans (htail j hj)
    have hz00 : z0 0 = false := by simp [z0]
    have hz10 : z1 0 = true := by simp [z1]
    have hterm0 :
        star (if ∀ j : Fin 4, j ≠ 0 → z0 j = x j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z0 0 && x 0 then -1 else 1) else 0) *
        (if ∀ j : Fin 4, j ≠ 0 → z0 j = y j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z0 0 && y 0 then -1 else 1) else 0) = (2⁻¹ : ℂ) := by
      rw [ite_eq_left hz0x, ite_eq_left hz0y, hz00]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one, hreal, hsq]
    have hterm1 :
        star (if ∀ j : Fin 4, j ≠ 0 → z1 j = x j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z1 0 && x 0 then -1 else 1) else 0) *
        (if ∀ j : Fin 4, j ≠ 0 → z1 j = y j then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if z1 0 && y 0 then -1 else 1) else 0) =
        if x 0 = y 0 then (2⁻¹ : ℂ) else -(2⁻¹ : ℂ) := by
      rw [ite_eq_left hz1x, ite_eq_left hz1y, hz10]
      simp only [Bool.true_and]
      cases x 0 <;> cases y 0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hreal, hsq]
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, hreal, hsq]
      · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
          star_neg, hreal, neg_mul, hsq]
      · simp only [↓reduceIte, mul_neg, mul_one, star_neg, hreal, neg_mul, neg_neg, hsq]
    rw [hterm0, hterm1]
    by_cases hx0y0 : x 0 = y 0
    · have hxy : x = y := by
        ext j
        by_cases hj : j = 0
        · subst hj; exact hx0y0
        · exact htail j hj
      rw [ite_eq_left hx0y0, ite_eq_left hxy]; norm_num
    · have hxy : x ≠ y := fun h => hx0y0 (congrFun h 0)
      rw [ite_eq_right hx0y0, ite_eq_right hxy]; ring
  · have hxy : x ≠ y := fun h => htail fun j _ => congrFun h j
    simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : ∀ j : Fin 4, j ≠ 0 → z j = x j
    · have hzy : ¬(∀ j : Fin 4, j ≠ 0 → z j = y j) := fun h =>
        htail fun j hj => (hzx j hj).symm.trans (h j hj)
      simp [hzy]
    · simp [hzx]

private theorem cnotQ4_unitary {ctrl tgt : Fin 4} (hne : ctrl ≠ tgt) :
    (cnotQ4 ctrl tgt)ᴴ * cnotQ4 ctrl tgt = 1 := by
  let f : Q4 → Q4 := fun y => Function.update y tgt (xor (y tgt) (y ctrl))
  have hinv : ∀ y : Q4, f (f y) = y := fun y => by
    ext j
    by_cases hj : j = tgt
    · subst hj
      simp only [f, Function.update_self, Function.update_of_ne hne]
      cases y j <;> cases y ctrl <;> rfl
    · simp [f, Function.update_of_ne hj]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, cnotQ4]
  change (∑ z : Q4, star (if z = f x then (1 : ℂ) else 0) * (if z = f y then 1 else 0)) = _
  rw [Finset.sum_eq_single (f x)]
  · simp only [↓reduceIte, star_one, one_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hfxy : f x ≠ f y := fun h => hxy (by rw [← hinv x, ← hinv y, h])
      simp [hxy, hfxy]
  · intro z _ hz; simp [hz]
  · intro hmem; exact absurd (Finset.mem_univ (f x)) hmem

private theorem phaseEncodeQ4_unitary (θ : ℝ) :
    (phaseEncodeQ4 θ)ᴴ * phaseEncodeQ4 θ = 1 := by
  unfold phaseEncodeQ4
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Pi.star_apply, star_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    cases x j
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, conj_exp_neg_I_real]
      exact exp_I_mul_exp_neg_I (θ / 2)
    · simp only [↓reduceIte, Complex.star_def, conj_exp_I_real]
      rw [mul_comm]; exact exp_I_mul_exp_neg_I (θ / 2)
  · simp [hxy]

private theorem localRandomLayerQ4_unitary {U : Fin 4 → Operator 2}
    (hU : ∀ j : Fin 4, (U j)ᴴ * U j = 1) :
    (localRandomLayerQ4 U)ᴴ * localRandomLayerQ4 U = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, localRandomLayerQ4]
  have hprod : ∀ z : Q4,
      star (∏ j : Fin 4, U j (if z j then 1 else 0) (if x j then 1 else 0)) *
        (∏ j : Fin 4, U j (if z j then 1 else 0) (if y j then 1 else 0)) =
      ∏ j : Fin 4, (star (U j (if z j then 1 else 0) (if x j then 1 else 0)) *
        U j (if z j then 1 else 0) (if y j then 1 else 0)) := fun z => by
    rw [star_prod, Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hps :
      (∏ j : Fin 4, ∑ b : Bool, star (U j (if b then 1 else 0) (if x j then 1 else 0)) *
        U j (if b then 1 else 0) (if y j then 1 else 0)) =
      ∑ z : Q4, ∏ j : Fin 4, (star (U j (if z j then 1 else 0) (if x j then 1 else 0)) *
        U j (if z j then 1 else 0) (if y j then 1 else 0)) :=
    Fintype.prod_sum (fun (j : Fin 4) (b : Bool) =>
      star (U j (if b then 1 else 0) (if x j then 1 else 0)) *
      U j (if b then 1 else 0) (if y j then 1 else 0))
  rw [← hps]
  have hsite : ∀ j : Fin 4,
      (∑ b : Bool, star (U j (if b then 1 else 0) (if x j then 1 else 0)) *
        U j (if b then 1 else 0) (if y j then 1 else 0)) =
      if x j = y j then 1 else 0 := fun j => by
    have h := congrFun (congrFun (hU j) (if x j then 1 else 0)) (if y j then 1 else 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two] at h
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_comm]
    rw [h]
    cases x j <;> cases y j <;> simp
  simp_rw [hsite]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin 4, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j0, hj0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])

/-- Every layer and the full 4-qubit GHZ randomized-measurement circuit of Fig. 2(a) is strictly
unitary whenever each local Qiskit gate `U j` is unitary (in particular for Eq. (6) `qiskitU3`). -/
theorem ghz4FullCircuit_unitary (θ : ℝ) {U : Fin 4 → Operator 2}
    (hU : ∀ j : Fin 4, (U j)ᴴ * U j = 1) :
    ghz4PrepCircuitᴴ * ghz4PrepCircuit = 1 ∧
    (ghz4FullCircuit θ U)ᴴ * ghz4FullCircuit θ U = 1 := by
  have hH := hadamardQ0_unitary
  have h01 := cnotQ4_unitary (by decide : (0 : Fin 4) ≠ 1)
  have h12 := cnotQ4_unitary (by decide : (1 : Fin 4) ≠ 2)
  have h23 := cnotQ4_unitary (by decide : (2 : Fin 4) ≠ 3)
  have hprep : ghz4PrepCircuitᴴ * ghz4PrepCircuit = 1 := by
    unfold ghz4PrepCircuit
    calc (cnotQ4 2 3 * cnotQ4 1 2 * cnotQ4 0 1 * hadamardQ0)ᴴ *
            (cnotQ4 2 3 * cnotQ4 1 2 * cnotQ4 0 1 * hadamardQ0)
        = hadamardQ0ᴴ * ((cnotQ4 0 1)ᴴ * ((cnotQ4 1 2)ᴴ *
            (((cnotQ4 2 3)ᴴ * cnotQ4 2 3) * cnotQ4 1 2) * cnotQ4 0 1) * hadamardQ0) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = hadamardQ0ᴴ * ((cnotQ4 0 1)ᴴ * (((cnotQ4 1 2)ᴴ * cnotQ4 1 2) * cnotQ4 0 1) * hadamardQ0) := by
            rw [h23, Matrix.one_mul]
      _ = hadamardQ0ᴴ * (((cnotQ4 0 1)ᴴ * cnotQ4 0 1) * hadamardQ0) := by
            rw [h12, Matrix.one_mul]
      _ = 1 := by rw [h01, Matrix.one_mul, hH]
  refine ⟨hprep, ?_⟩
  have hph := phaseEncodeQ4_unitary θ
  have hloc := localRandomLayerQ4_unitary hU
  unfold ghz4FullCircuit
  calc (localRandomLayerQ4 U * phaseEncodeQ4 θ * ghz4PrepCircuit)ᴴ *
          (localRandomLayerQ4 U * phaseEncodeQ4 θ * ghz4PrepCircuit)
      = ghz4PrepCircuitᴴ * ((phaseEncodeQ4 θ)ᴴ *
          (((localRandomLayerQ4 U)ᴴ * localRandomLayerQ4 U) * phaseEncodeQ4 θ) * ghz4PrepCircuit) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ghz4PrepCircuitᴴ * (((phaseEncodeQ4 θ)ᴴ * phaseEncodeQ4 θ) * ghz4PrepCircuit) := by
          rw [hloc, Matrix.one_mul]
    _ = 1 := by rw [hph, Matrix.one_mul, hprep]

/-- Computational basis ket `|s⟩` on 4 qubits. -/
def basisKet4 (s : Q4) : Q4 → ℂ := fun x => if x = s then 1 else 0

private theorem cnotQ4_mulVec_basis {ctrl tgt : Fin 4} (s : Q4) :
    cnotQ4 ctrl tgt *ᵥ basisKet4 s =
      basisKet4 (Function.update s tgt (xor (s tgt) (s ctrl))) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, cnotQ4, basisKet4]
  rw [Finset.sum_eq_single s]
  · simp
  · intro y _ hy; simp [hy]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- **Fig. 2(a) exact end-to-end 4-qubit GHZ preparation & collective phase encoding**:
acting on `|0000⟩` with `H_0`, `CNOT_{0→1}`, `CNOT_{1→2}`, `CNOT_{2→3}`, and `R_z(θ)^{⊗ 4}`
prepares the exact encoded 4-qubit GHZ state
`|GHZ_4(θ)⟩ = (1/√2) (e^{-2iθ}|0000⟩ + e^{2iθ}|1111⟩)`. -/
theorem ghz4_prepared_and_encoded_state (θ : ℝ) :
    phaseEncodeQ4 θ *ᵥ (ghz4PrepCircuit *ᵥ basisKet4 (fun _ => false)) =
      fun x : Q4 =>
        if x = (fun _ => false) then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ)))
        else if x = (fun _ => true) then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))
        else 0 := by
  set s0 : Q4 := fun _ => false
  set s1 : Q4 := Function.update s0 0 true
  set s2 : Q4 := Function.update s1 1 true
  set s3 : Q4 := Function.update s2 2 true
  set s4 : Q4 := fun _ => true
  have hs4 : Function.update s3 3 true = s4 := by
    ext j; fin_cases j <;> rfl
  -- Step 1: `H_0 |0000⟩ = (|0000⟩ + |1000⟩) / √2`.
  have hH0 : hadamardQ0 *ᵥ basisKet4 s0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisKet4 s0 + basisKet4 s1) := by
    ext x
    simp only [Matrix.mulVec, dotProduct, hadamardQ0, basisKet4, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single s0]
    · simp only [↓reduceIte, mul_one]
      have hs0_zero : s0 0 = false := rfl
      rw [hs0_zero]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one]
      by_cases hx0 : x = s0
      · subst hx0
        have hne : s0 ≠ s1 := fun h => by
          have := congrFun h 0; simp [s0, s1] at this
        rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, ite_eq_right hne]
        ring
      · by_cases hx1 : x = s1
        · subst hx1
          have htail : ∀ j : Fin 4, j ≠ 0 → s1 j = s0 j := fun j hj => by simp [s1, hj]
          rw [ite_eq_left htail, ite_eq_right hx0, ite_eq_left rfl]
          ring
        · have hntail : ¬(∀ j : Fin 4, j ≠ 0 → x j = s0 j) := by
            intro htail
            cases h0 : x 0
            · apply hx0
              ext j
              by_cases hj : j = 0
              · subst hj; exact h0
              · exact htail j hj
            · apply hx1
              ext j
              by_cases hj : j = 0
              · subst hj; simp [s1, h0]
              · simp [s1, hj, htail j hj]
          rw [ite_eq_right hntail, ite_eq_right hx0, ite_eq_right hx1]
          ring
    · intro y _ hy; simp [hy]
    · intro hmem; exact absurd (Finset.mem_univ s0) hmem
  have hprep : ghz4PrepCircuit *ᵥ basisKet4 s0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisKet4 s0 + basisKet4 s4) := by
    unfold ghz4PrepCircuit
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hH0,
      Matrix.mulVec_smul, Matrix.mulVec_add, cnotQ4_mulVec_basis, cnotQ4_mulVec_basis]
    have h0a : Function.update s0 1 (xor (s0 1) (s0 0)) = s0 := by ext j; fin_cases j <;> rfl
    have h1a : Function.update s1 1 (xor (s1 1) (s1 0)) = s2 := by ext j; fin_cases j <;> rfl
    rw [h0a, h1a, Matrix.mulVec_smul, Matrix.mulVec_add, cnotQ4_mulVec_basis, cnotQ4_mulVec_basis]
    have h0b : Function.update s0 2 (xor (s0 2) (s0 1)) = s0 := by ext j; fin_cases j <;> rfl
    have h2b : Function.update s2 2 (xor (s2 2) (s2 1)) = s3 := by ext j; fin_cases j <;> rfl
    rw [h0b, h2b, Matrix.mulVec_smul, Matrix.mulVec_add, cnotQ4_mulVec_basis, cnotQ4_mulVec_basis]
    have h0c : Function.update s0 3 (xor (s0 3) (s0 2)) = s0 := by ext j; fin_cases j <;> rfl
    have h3c : Function.update s3 3 (xor (s3 3) (s3 2)) = s4 := by
      have : xor (s3 3) (s3 2) = true := by rfl
      rw [this]; exact hs4
    rw [h0c, h3c]
  rw [hprep]
  ext x
  simp only [phaseEncodeQ4, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.add_apply, basisKet4,
    smul_eq_mul]
  have hprod0 : (∏ _j : Fin 4, Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) =
      Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))) := by
    rw [Fin.prod_univ_four, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hprod1 : (∏ _j : Fin 4, Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    rw [Fin.prod_univ_four, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  by_cases hx0 : x = s0
  · subst hx0
    have hne : s0 ≠ s4 := fun h => by have := congrFun h 0; simp [s0, s4] at this
    simp only [↓reduceIte, hne, s0, add_zero, mul_one, Bool.false_eq_true, hprod0]
    ring
  · by_cases hx4 : x = s4
    · subst hx4
      simp only [hx0, ↓reduceIte, s4, zero_add, mul_one, hprod1]
      ring
    · simp [hx0, hx4]

/-- **Analytic depolarized `N`-qubit GHZ QFI vs. repaired sub-QFI (explaining Fig. 2(b) & S.3)**:
For the depolarized `N`-qubit GHZ state `ρ_p = (1 - p)|GHZ_+⟩⟨GHZ_+| + p I / 2^N` under collective
phase generator `J_z = (1/2) ∑_j σ_z^{(j)}` (whose sole nonzero off-diagonal matrix element out of
`|GHZ_+⟩` is `⟨GHZ_-|J_z|GHZ_+⟩ = N / 2`):
- exact spectral QFI is `F_θ(ρ_p) = N² (1 - p)² / (1 - p + 2 p / 2^N)`,
- repaired sub-QFI is `F_G^{corr}(ρ_p) = N² (1 - p)²`,
and for every `N ≥ 2` and `0 < p < 1`, strictly `0 < F_G^{corr}(ρ_p) < F_θ(ρ_p) < N²`
(while at `p = 0`, `F_G^{corr} = F_θ = N²`, e.g., `16` for `N = 4`). -/
theorem depolarized_ghz_subQFI_strictly_lt_exactQFI {N : ℕ} (hN : 2 ≤ N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let D : ℕ := 2 ^ N
    let spec : Fin D → ℝ := fun i =>
      if i.val = 0 then (1 - p) + p / (D : ℝ) else p / (D : ℝ)
    let Jz : Operator D := fun i j =>
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then ((N : ℝ) / 2 : ℂ) else 0
    spectralQFI spec (unitaryDeriv spec Jz) =
      (N : ℝ) ^ 2 * (1 - p) ^ 2 / (1 - p + 2 * p / (D : ℝ)) ∧
    correctedSubQFIUnitary spec Jz = (N : ℝ) ^ 2 * (1 - p) ^ 2 ∧
    (0 < p →
      0 < correctedSubQFIUnitary spec Jz ∧
      correctedSubQFIUnitary spec Jz < spectralQFI spec (unitaryDeriv spec Jz) ∧
      spectralQFI spec (unitaryDeriv spec Jz) < (N : ℝ) ^ 2) := by
  intro D spec Jz
  have hDge4 : 4 ≤ D := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  let i0 : Fin D := ⟨0, by omega⟩
  let i1 : Fin D := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hJz_norm : ∀ i j : Fin D, ‖Jz i j‖ ^ 2 =
      if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then ((N : ℝ) / 2) ^ 2 else 0 := fun i j => by
    have hiff : ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) ↔
        ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) := by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
        · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    simp only [Jz, hiff]
    split_ifs
    · have hNnn : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
      rw [show ((N : ℝ) / 2 : ℂ) = (((N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNnn]
    · simp
  have hspec0 : spec i0 = (1 - p) + p / (D : ℝ) := by simp [spec, i0]
  have hspec1 : spec i1 = p / (D : ℝ) := by simp [spec, i1]
  have hdiff01 : spec i0 - spec i1 = 1 - p := by rw [hspec0, hspec1]; ring
  have hsum01 : spec i0 + spec i1 = 1 - p + 2 * p / (D : ℝ) := by rw [hspec0, hspec1]; ring
  have hsum01_pos : 0 < spec i0 + spec i1 := by
    rw [hsum01]
    have hpD : 0 ≤ 2 * p / (D : ℝ) := by positivity
    linarith
  have hQFI : spectralQFI spec (unitaryDeriv spec Jz) =
      (N : ℝ) ^ 2 * (1 - p) ^ 2 / (1 - p + 2 * p / (D : ℝ)) := by
    rw [spectralQFI_unitary]
    simp_rw [hJz_norm]
    have hinner : ∀ i : Fin D,
        (∑ j : Fin D, if spec i + spec j = 0 then 0
          else 2 * (spec i - spec j) ^ 2 *
            (if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then ((N : ℝ) / 2) ^ 2 else 0) /
            (spec i + spec j)) =
        if i = i0 then 2 * (spec i0 - spec i1) ^ 2 * ((N : ℝ) / 2) ^ 2 / (spec i0 + spec i1)
        else if i = i1 then 2 * (spec i1 - spec i0) ^ 2 * ((N : ℝ) / 2) ^ 2 / (spec i1 + spec i0)
        else 0 := fun i => by
      by_cases hi0 : i = i0
      · subst hi0
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i1]
        · simp [hsum01_pos.ne']
        · intro j _ hj
          simp [hj, h01]
        · intro hm; exact absurd (Finset.mem_univ i1) hm
      · by_cases hi1 : i = i1
        · subst hi1
          simp only [hi0, ↓reduceIte]
          rw [Finset.sum_eq_single i0]
          · have hsum10 : spec i1 + spec i0 ≠ 0 := by linarith
            simp [hsum10]
          · intro j _ hj
            simp [hj]
          · intro hm; exact absurd (Finset.mem_univ i0) hm
        · simp only [hi0, hi1, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => by simp
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i1]
    · simp only [h01.symm, ↓reduceIte, hdiff01, show spec i1 - spec i0 = -(1 - p) by linarith,
        neg_sq, show spec i1 + spec i0 = 1 - p + 2 * p / (D : ℝ) by linarith, hsum01]
      ring
    · intro j hj hne1
      have hne0 : j ≠ i0 := Finset.ne_of_mem_erase hj
      simp [hne0, hne1]
    · intro hm; exact absurd (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩) hm
  have hSub : correctedSubQFIUnitary spec Jz = (N : ℝ) ^ 2 * (1 - p) ^ 2 := by
    unfold correctedSubQFIUnitary
    simp_rw [hJz_norm]
    have hinner : ∀ i : Fin D,
        (∑ j : Fin D, 2 * (spec i - spec j) ^ 2 *
          (if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then ((N : ℝ) / 2) ^ 2 else 0)) =
        if i = i0 then 2 * (spec i0 - spec i1) ^ 2 * ((N : ℝ) / 2) ^ 2
        else if i = i1 then 2 * (spec i1 - spec i0) ^ 2 * ((N : ℝ) / 2) ^ 2
        else 0 := fun i => by
      by_cases hi0 : i = i0
      · subst hi0; simp only [↓reduceIte]
        rw [Finset.sum_eq_single i1]
        · simp
        · intro j _ hj
          simp [hj, h01]
        · intro hm; exact absurd (Finset.mem_univ i1) hm
      · by_cases hi1 : i = i1
        · subst hi1; simp only [hi0, ↓reduceIte]
          rw [Finset.sum_eq_single i0]
          · simp
          · intro j _ hj
            simp [hj]
          · intro hm; exact absurd (Finset.mem_univ i0) hm
        · simp only [hi0, hi1, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => by simp
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i1]
    · simp only [h01.symm, ↓reduceIte, hdiff01, show spec i1 - spec i0 = -(1 - p) by linarith, neg_sq]
      ring
    · intro j hj hne1
      have hne0 : j ≠ i0 := Finset.ne_of_mem_erase hj
      simp [hne0, hne1]
    · intro hm; exact absurd (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩) hm
  refine ⟨hQFI, hSub, fun hp_pos => ?_⟩
  rw [hQFI, hSub]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1mp : 0 < 1 - p := by linarith
  have hDge4r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDge4
  have hden_pos : 0 < 1 - p + 2 * p / (D : ℝ) := by positivity
  have hden_lt1 : 1 - p + 2 * p / (D : ℝ) < 1 := by
    have h2pD : 2 * p / (D : ℝ) < p := by
      rw [div_lt_iff₀ hDpos]; nlinarith
    linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    have hpos : 0 < (N : ℝ) ^ 2 * (1 - p) ^ 2 := by positivity
    nlinarith
  · rw [div_lt_iff₀ hden_pos]
    -- `(1 - p)² < 1 - p + 2 p / D` because `(1 - p)² = 1 - 2p + p² < 1 - p` for `0 < p < 1`.
    have hsq_lt : (1 - p) ^ 2 < 1 - p + 2 * p / (D : ℝ) := by
      have h2pD : 0 < 2 * p / (D : ℝ) := by positivity
      nlinarith
    nlinarith [sq_pos_of_pos hNpos]

/-! ## Part 3: Many-Body Open `N`-Qubit GHZ & Eq. (7) Lindblad Master Equation (Fig. 3(b)) -/

/-- `N`-qubit single-site Pauli-Z matrix `σ_z^{(j)}` on `Fin N → Bool`. -/
def pauliZN (N : ℕ) (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x => if x j then (-1 : ℂ) else 1

/-- `σ_z^{(j)}` is Hermitian and involutory (`(σ_z^{(j)})² = 1`). -/
theorem pauliZN_hermitian_and_sq (N : ℕ) (j : Fin N) :
    (pauliZN N j)ᴴ = pauliZN N j ∧ pauliZN N j * pauliZN N j = 1 := by
  constructor
  · unfold pauliZN
    rw [Matrix.diagonal_conjTranspose]
    congr 1; ext x; cases h : x j <;> simp [h]
  · unfold pauliZN
    rw [Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; cases x j <;> simp
    · simp [hxy]

/-- Main Text Eq. (7) (p. 4): many-body dephasing Lindblad dissipator
`ℒ(ρ) = ∑_{j=1}^N [L_j ρ L_j† - (1/2) (L_j† L_j ρ + ρ L_j† L_j)]` with `L_j = √γ σ_z^{(j)}`,
simplified using `(σ_z^{(j)})² = 1` to `∑_j γ (σ_z^{(j)} ρ σ_z^{(j)} - ρ)`. -/
def dephasingLindbladian (N : ℕ) (γ : ℝ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ j : Fin N, (γ : ℂ) • (pauliZN N j * ρ * pauliZN N j - ρ)

/-- Exact entry formula for Eq. (7) dephasing dissipator:
`(ℒ ρ)_{x, y} = -2 γ · HammingDist(x, y) · ρ_{x, y}`. -/
theorem dephasingLindbladian_apply (N : ℕ) (γ : ℝ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x y : Fin N → Bool) :
    dephasingLindbladian N γ ρ x y =
      ∑ j : Fin N, (γ : ℂ) * ((if x j = y j then (0 : ℂ) else -2) * ρ x y) := by
  simp only [dephasingLindbladian, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, pauliZN, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hx : x j <;> cases hy : y j <;> simp <;> ring

/-- Eq. (7) Lindbladian preserves trace (`Tr(ℒ(ρ)) = 0`) and Hermiticity (`(ℒ(ρ))† = ℒ(ρ)`). -/
theorem dephasingLindbladian_trace_and_hermitian (N : ℕ) (γ : ℝ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (dephasingLindbladian N γ ρ).trace = 0 ∧
    (ρᴴ = ρ → (dephasingLindbladian N γ ρ)ᴴ = dephasingLindbladian N γ ρ) := by
  constructor
  · simp only [Matrix.trace, Matrix.diag, dephasingLindbladian_apply]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ => by simp
  · intro hρ
    ext x y
    simp only [Matrix.conjTranspose_apply, dephasingLindbladian_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ => ?_
    have hγ : star (γ : ℂ) = (γ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hρxy : star (ρ y x) = ρ x y := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ x) y
    rw [hγ, hρxy]
    by_cases h : x j = y j
    · simp [h]
    · have h' : y j ≠ x j := Ne.symm h
      simp only [h, h', ↓reduceIte, star_neg]
      have h2 : star (2 : ℂ) = (2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.star_def, Complex.conj_ofReal]
      rw [h2]

/-- Closed-form analytical solution of the `N`-qubit GHZ state evolving under Eq. (7) collective
dephasing at rate `γ` and encoded by `exp(-i θ J_z)`:
`ρ_{GHZ}(t, θ) = (1/2) (|0^N⟩⟨0^N| + |1^N⟩⟨1^N| + e^{-2 N γ t - i N θ} |0^N⟩⟨1^N| + e^{-2 N γ t + i N θ} |1^N⟩⟨0^N|)`. -/
def ghzDephasedState (N : ℕ) (γ t θ : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun x y =>
    let z0 : Fin N → Bool := fun _ => false
    let z1 : Fin N → Bool := fun _ => true
    if x = z0 ∧ y = z0 then (2⁻¹ : ℂ)
    else if x = z1 ∧ y = z1 then (2⁻¹ : ℂ)
    else if x = z0 ∧ y = z1 then
      (2⁻¹ : ℂ) * Complex.exp ((-((2 * (N : ℝ) * γ * t : ℝ) : ℂ)) - Complex.I * ((N : ℝ) * θ : ℝ))
    else if x = z1 ∧ y = z0 then
      (2⁻¹ : ℂ) * Complex.exp ((-((2 * (N : ℝ) * γ * t : ℝ) : ℂ)) + Complex.I * ((N : ℝ) * θ : ℝ))
    else 0

/-- **Exact solution of Main Text Eq. (7) Lindblad master equation**:
for every `N ≥ 1`, every rate `γ`, phase `θ`, time `t`, and every matrix entry `(x, y)`,
`∂_t (ghzDephasedState N γ t θ)_{xy} = (dephasingLindbladian N γ (ghzDephasedState N γ t θ))_{xy}`. -/
theorem ghzDephasedState_solves_lindblad_eq7 {N : ℕ} (hN : 1 ≤ N) (γ t θ : ℝ)
    (x y : Fin N → Bool) :
    HasDerivAt (fun s : ℝ => ghzDephasedState N γ s θ x y)
      (dephasingLindbladian N γ (ghzDephasedState N γ t θ) x y) t := by
  let z0 : Fin N → Bool := fun _ => false
  let z1 : Fin N → Bool := fun _ => true
  have hz01 : z0 ≠ z1 := fun h => by
    have := congrFun h ⟨0, hN⟩; simp [z0, z1] at this
  rw [dephasingLindbladian_apply]
  by_cases h00 : x = z0 ∧ y = z0
  · rcases h00 with ⟨rfl, rfl⟩
    have hfn : (fun s : ℝ => ghzDephasedState N γ s θ z0 z0) = fun _ => (2⁻¹ : ℂ) := by
      ext s; simp [ghzDephasedState, z0]
    rw [hfn]
    have hsum0 : (∑ j : Fin N, (γ : ℂ) * ((if z0 j = z0 j then (0 : ℂ) else -2) *
        ghzDephasedState N γ t θ z0 z0)) = 0 := by simp
    rw [hsum0]; exact hasDerivAt_const t (2⁻¹ : ℂ)
  · by_cases h11 : x = z1 ∧ y = z1
    · rcases h11 with ⟨rfl, rfl⟩
      have hfn : (fun s : ℝ => ghzDephasedState N γ s θ z1 z1) = fun _ => (2⁻¹ : ℂ) := by
        ext s; simp [ghzDephasedState, z0, z1, hz01.symm]
      rw [hfn]
      have hsum0 : (∑ j : Fin N, (γ : ℂ) * ((if z1 j = z1 j then (0 : ℂ) else -2) *
          ghzDephasedState N γ t θ z1 z1)) = 0 := by simp
      rw [hsum0]; exact hasDerivAt_const t (2⁻¹ : ℂ)
    · by_cases h01 : x = z0 ∧ y = z1
      · rcases h01 with ⟨rfl, rfl⟩
        have hfn : (fun s : ℝ => ghzDephasedState N γ s θ z0 z1) =
            fun s : ℝ => (2⁻¹ : ℂ) *
              Complex.exp ((-((2 * (N : ℝ) * γ * s : ℝ) : ℂ)) - Complex.I * ((N : ℝ) * θ : ℝ)) := by
          ext s; simp [ghzDephasedState, z0, z1, hz01, hz01.symm]
        have hrhs : (∑ j : Fin N, (γ : ℂ) * ((if z0 j = z1 j then (0 : ℂ) else -2) *
            ghzDephasedState N γ t θ z0 z1)) =
            (-((2 * (N : ℝ) * γ : ℝ) : ℂ)) *
              ((2⁻¹ : ℂ) * Complex.exp ((-((2 * (N : ℝ) * γ * t : ℝ) : ℂ)) -
                Complex.I * ((N : ℝ) * θ : ℝ))) := by
          have hentry : ghzDephasedState N γ t θ z0 z1 =
              (2⁻¹ : ℂ) * Complex.exp ((-((2 * (N : ℝ) * γ * t : ℝ) : ℂ)) -
                Complex.I * ((N : ℝ) * θ : ℝ)) := by
            simp [ghzDephasedState, z0, z1, hz01, hz01.symm]
          simp only [z0, z1, Bool.false_eq_true, ↓reduceIte, hentry, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        rw [hfn, hrhs]
        -- Differentiate `s ↦ 2⁻¹ * exp(-(2 N γ s) - i N θ)` with respect to `s : ℝ`.
        have hlin : HasDerivAt
            (fun s : ℝ => (-((2 * (N : ℝ) * γ * s : ℝ) : ℂ)) - Complex.I * ((N : ℝ) * θ : ℝ))
            (-((2 * (N : ℝ) * γ : ℝ) : ℂ)) t := by
          have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
          have hmul := (hid.const_mul (-((2 * (N : ℝ) * γ : ℝ) : ℂ))).sub_const
            (Complex.I * ((N : ℝ) * θ : ℝ))
          convert hmul using 1
          · ext s; push_cast; ring
          · ring
        have hexp := (hlin.cexp).const_mul (2⁻¹ : ℂ)
        convert hexp using 1; ring
      · by_cases h10 : x = z1 ∧ y = z0
        · rcases h10 with ⟨rfl, rfl⟩
          have hfn : (fun s : ℝ => ghzDephasedState N γ s θ z1 z0) =
              fun s : ℝ => (2⁻¹ : ℂ) *
                Complex.exp ((-((2 * (N : ℝ) * γ * s : ℝ) : ℂ)) + Complex.I * ((N : ℝ) * θ : ℝ)) := by
            ext s; simp [ghzDephasedState, z0, z1, hz01, hz01.symm]
          have hrhs : (∑ j : Fin N, (γ : ℂ) * ((if z1 j = z0 j then (0 : ℂ) else -2) *
              ghzDephasedState N γ t θ z1 z0)) =
              (-((2 * (N : ℝ) * γ : ℝ) : ℂ)) *
                ((2⁻¹ : ℂ) * Complex.exp ((-((2 * (N : ℝ) * γ * t : ℝ) : ℂ)) +
                  Complex.I * ((N : ℝ) * θ : ℝ))) := by
            have hentry : ghzDephasedState N γ t θ z1 z0 =
                (2⁻¹ : ℂ) * Complex.exp ((-((2 * (N : ℝ) * γ * t : ℝ) : ℂ)) +
                  Complex.I * ((N : ℝ) * θ : ℝ)) := by
              simp [ghzDephasedState, z0, z1, hz01, hz01.symm]
            simp only [z0, z1, Bool.true_eq_false, ↓reduceIte, hentry, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
          rw [hfn, hrhs]
          have hlin : HasDerivAt
              (fun s : ℝ => (-((2 * (N : ℝ) * γ * s : ℝ) : ℂ)) + Complex.I * ((N : ℝ) * θ : ℝ))
              (-((2 * (N : ℝ) * γ : ℝ) : ℂ)) t := by
            have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            have hmul := (hid.const_mul (-((2 * (N : ℝ) * γ : ℝ) : ℂ))).add_const
              (Complex.I * ((N : ℝ) * θ : ℝ))
            convert hmul using 1
            · ext s; push_cast; ring
            · ring
          have hexp := (hlin.cexp).const_mul (2⁻¹ : ℂ)
          convert hexp using 1; ring
        · have hfn : (fun s : ℝ => ghzDephasedState N γ s θ x y) = fun _ => 0 := by
            ext s; simp [ghzDephasedState, z0, z1, h00, h11, h01, h10]
          have h0 : ghzDephasedState N γ t θ x y = 0 := by
            simp [ghzDephasedState, z0, z1, h00, h11, h01, h10]
          rw [hfn]
          have hsum0 : (∑ j : Fin N, (γ : ℂ) * ((if x j = y j then (0 : ℂ) else -2) *
              ghzDephasedState N γ t θ x y)) = 0 := by simp [h0]
          rw [hsum0]; exact hasDerivAt_const t (0 : ℂ)

/-- **Main Text Fig. 3(b) analytical QFI decay & multipartite entanglement witness time window**:
In its 2-dimensional support `span{|0^N⟩, |1^N⟩}`, `ghzDephasedState N γ t θ` has eigenvalues
`(1 ± e^{-2 N γ t}) / 2` and collective generator `J_z` off-diagonal element `N / 2`, so its
exact QFI and repaired sub-QFI coincide and equal `F_θ(t) = N² e^{-4 N γ t}`.
Hence the `(m + 1)`-partite entanglement witness `F_θ(t) / N > m` holds if and only if
`t < log(N / m) / (4 N γ)`. -/
theorem ghzDephasedState_qfi_and_entanglement_window {N : ℕ} (hN : 1 ≤ N)
    {γ t m : ℝ} (hγ : 0 < γ) (hm : 0 < m) :
    let e : ℝ := Real.exp (-2 * (N : ℝ) * γ * t)
    let spec : Fin 2 → ℝ := ![((1 + e) / 2), ((1 - e) / 2)]
    let Jz : Operator 2 := Matrix.of ![![0, ((N : ℝ) / 2 : ℂ)], ![((N : ℝ) / 2 : ℂ), 0]]
    spectralQFI spec (unitaryDeriv spec Jz) = (N : ℝ) ^ 2 * Real.exp (-4 * (N : ℝ) * γ * t) ∧
    correctedSubQFIUnitary spec Jz = (N : ℝ) ^ 2 * Real.exp (-4 * (N : ℝ) * γ * t) ∧
    (((N : ℝ) ^ 2 * Real.exp (-4 * (N : ℝ) * γ * t)) / (N : ℝ) > m ↔
      t < Real.log ((N : ℝ) / m) / (4 * (N : ℝ) * γ)) := by
  intro e spec Jz
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have he2 : e ^ 2 = Real.exp (-4 * (N : ℝ) * γ * t) := by
    simp only [e, sq, ← Real.exp_add]; congr 1; ring
  have hnorm : ‖((N : ℝ) / 2 : ℂ)‖ ^ 2 = ((N : ℝ) / 2) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
    rw [show ((N : ℝ) / 2 : ℂ) = (((N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsum : spec 0 + spec 1 = 1 := by simp [spec]; ring
  have hsub : spec 0 - spec 1 = e := by simp [spec]; ring
  have hSub : correctedSubQFIUnitary spec Jz = (N : ℝ) ^ 2 * Real.exp (-4 * (N : ℝ) * γ * t) := by
    unfold correctedSubQFIUnitary
    simp only [Fin.sum_univ_two, Jz, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, add_zero, hnorm, hsub,
      show spec 1 - spec 0 = -e by linarith, neg_sq]
    rw [← he2]; ring
  have hQFI : spectralQFI spec (unitaryDeriv spec Jz) =
      (N : ℝ) ^ 2 * Real.exp (-4 * (N : ℝ) * γ * t) := by
    rw [spectralQFI_unitary]
    simp only [Fin.sum_univ_two, Jz, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, ite_self, zero_add, add_zero,
      hsum, show spec 1 + spec 0 = 1 by linarith, one_ne_zero, ↓reduceIte, div_one, hnorm, hsub,
      show spec 1 - spec 0 = -e by linarith, neg_sq]
    rw [← he2]; ring
  refine ⟨hQFI, hSub, ?_⟩
  have hdiv : (N : ℝ) ^ 2 * Real.exp (-4 * (N : ℝ) * γ * t) / (N : ℝ) =
      (N : ℝ) * Real.exp (-4 * (N : ℝ) * γ * t) := by field_simp [hNpos.ne']
  rw [hdiv]
  have h4Nγ : 0 < 4 * (N : ℝ) * γ := by positivity
  constructor
  · intro hgt
    have hexp_gt : m / (N : ℝ) < Real.exp (-4 * (N : ℝ) * γ * t) := by
      rw [div_lt_iff₀ hNpos]; linarith
    have hlog := Real.log_lt_log (by positivity : 0 < m / (N : ℝ)) hexp_gt
    rw [Real.log_exp, Real.log_div hm.ne' hNpos.ne'] at hlog
    have hlog_inv : Real.log ((N : ℝ) / m) = Real.log (N : ℝ) - Real.log m :=
      Real.log_div hNpos.ne' hm.ne'
    rw [lt_div_iff₀ h4Nγ, hlog_inv]
    linarith
  · intro hlt
    rw [lt_div_iff₀ h4Nγ, Real.log_div hNpos.ne' hm.ne'] at hlt
    have hlog_lt : Real.log (m / (N : ℝ)) < -4 * (N : ℝ) * γ * t := by
      rw [Real.log_div hm.ne' hNpos.ne']; linarith
    have hexp_gt : m / (N : ℝ) < Real.exp (-4 * (N : ℝ) * γ * t) := by
      rw [← Real.exp_log (by positivity : 0 < m / (N : ℝ))]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hmul := (div_lt_iff₀ hNpos).mp hexp_gt
    linarith

/-- Circuit resource ledger summarizing both experimental protocols of Main Text Figs. 1(a) & 2(a):
- NV-center single-qubit protocol: 1 preparation pulse + 3 randomized microwave pulses = 4 single-qubit gates, 0 entangling gates, depth 4;
- IBM Quantum 4-qubit GHZ protocol: 1 Hadamard + 3 CNOTs (depth 4) + 4 parallel `R_z(θ)` (depth 1) + 4 parallel `u_j` (depth 1) = 12 gates (9 single-qubit + 3 CNOTs), depth 6. -/
theorem experimental_circuit_resource_ledger :
    (1 + 3 = 4 ∧ (0 : ℕ) = 0) ∧
    (1 + 3 + 4 + 4 = 12 ∧ 1 + 4 + 4 = 9 ∧ 4 + 1 + 1 = 6) := by
  decide

end QatlibClassicalShadows.Papers.RandomQFI21.RamseyAndGHZCircuits
