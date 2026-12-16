/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ThirdOrderEnt26.BipartiteTrace
public import QatlibClassicalShadows.Papers.ThirdOrderEnt26.MomentWitness

@[expose] public section

/-!
# Exact source statements for the third-order moment entanglement witness

[arXiv:2604.13165v2](https://arxiv.org/abs/2604.13165v2), Sec. II, Eqs. (2.1)-(2.2);
Sec. III, Eqs. (3.11)-(3.13) with the (3, 3) entry of Eq. (3.12); and App. B,
Eqs. (B1)-(B8). Each proposition below records one statement group of the source
at its fixed locator: the reduction criterion of Eq. (2.1) together with its
moment matrix of Eq. (2.2) on the operator tuple
`V = {I, ρ_A ⊗ I_B, I_A ⊗ ρ_B, ρ}`; the partially-transpose-symmetrized
third-order moment matrices of Eq. (3.11) whose positive semidefiniteness on
separable operators is the soundness half of the Eq. (3.13) certificate; and the
App. B benchmark, where the maximally entangled state has strictly negative
`(3, 3)` entry `1/d − 1/2 − 1/(2d²)` and is therefore certified entangled.

## Main statements

* `ReductionMomentLaw`: Eqs. (2.1)-(2.2), reduction maps and moment matrices.
* `SymmetrizedWitnessLaw`: Eqs. (3.11)-(3.13), the symmetrized witness.
* `MaxEntBenchmarkLaw`: App. B, Eqs. (B1)-(B8), the maximally entangled benchmark.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace Qatlib.Papers.ThirdOrderEnt26.SourceStatements

open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.ThirdOrderEnt26.BipartiteTrace
open Qatlib.Papers.ThirdOrderEnt26.MomentWitness

/-- Sec. II, Eqs. (2.1)-(2.2): for every separable bipartite operator `ρ`, both
reduction maps `R_A(ρ) = ρ_A ⊗ I_B − ρ` and `R_B(ρ) = I_A ⊗ ρ_B − ρ` are
positive semidefinite; for every real coefficient vector `a` the quadratic form
`aᵀ M_A/B(ρ) a` of the moment matrices on the operator tuple
`V = {I, ρ_A ⊗ I_B, I_A ⊗ ρ_B, ρ}` is nonnegative, and it equals the
reduction-criterion trace `Tr[(Σ_i a_i V_i)² R_A/B(ρ)]` of Eq. (2.2). -/
def ReductionMomentLaw : Prop :=
  ∀ {κ n : Type} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (ρ : Matrix (κ × n) (κ × n) ℂ), IsSeparable ρ →
    (reductionA ρ).PosSemidef ∧ (reductionB ρ).PosSemidef ∧
    ∀ a : Fin 4 → ℝ,
      0 ≤ a ⬝ᵥ (momentMatrixA ρ *ᵥ a) ∧ 0 ≤ a ⬝ᵥ (momentMatrixB ρ *ᵥ a) ∧
      a ⬝ᵥ (momentMatrixA ρ *ᵥ a)
        = (((comboVec ρ a * comboVec ρ a) * reductionA ρ).trace).re ∧
      a ⬝ᵥ (momentMatrixB ρ *ᵥ a)
        = (((comboVec ρ a * comboVec ρ a) * reductionB ρ).trace).re

/-- Sec. III, Eqs. (3.11)-(3.13): for every separable `ρ`, both
partially-transpose-symmetrized third-order moment matrices
`M̄_A(ρ) = (M_A(ρ) + M_A(ρ^Γ))/2` and `M̄_B(ρ) = (M_B(ρ) + M_B(ρ^Γ))/2` are
positive semidefinite, the soundness half of the entanglement certificate
`E(ρ) = min(λ_min M̄_A(ρ), λ_min M̄_B(ρ))` of Eq. (3.13). -/
def SymmetrizedWitnessLaw : Prop :=
  ∀ {κ n : Type} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (ρ : Matrix (κ × n) (κ × n) ℂ), IsSeparable ρ →
    (symMomentMatrixA ρ).PosSemidef ∧ (symMomentMatrixB ρ).PosSemidef

/-- App. B, Eqs. (B1)-(B8) with the `(3, 3)` entry of Eq. (3.12): for the
maximally entangled state `|Φ_d⟩` on `Fin d × Fin d`, the `(3, 3)` entry of the
symmetrized `A`-moment matrix equals `1/d − 1/2 − 1/(2d²)`, is strictly
negative for `d ≥ 2`, and the maximally entangled state is not separable, so
the third-order moment witness certifies it as entangled. -/
def MaxEntBenchmarkLaw : Prop :=
  (∀ d : ℕ, 0 < d →
      symMomentMatrixA (maxEntState d) 3 3 = 1 / (d : ℝ) - 1 / 2 - 1 / (2 * (d : ℝ) ^ 2))
  ∧ (∀ d : ℕ, 2 ≤ d → symMomentMatrixA (maxEntState d) 3 3 < 0)
  ∧ (∀ d : ℕ, 2 ≤ d → ¬ IsSeparable (maxEntState d))

/-- The `(3, 3)` entry of the symmetrized `A`-moment matrix of the maximally
entangled state in the source's arithmetic form of App. B, Eq. (B.3):
`x_8 − x_S/2 = 1/d − 1/2 − 1/(2d²)`, equal to `−(d − 1)² / (2d²)`. -/
theorem maxEnt_entry_source_form (d : ℕ) (hd : 0 < d) :
    symMomentMatrixA (maxEntState d) 3 3 = 1 / (d : ℝ) - 1 / 2 - 1 / (2 * (d : ℝ) ^ 2) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd20 : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  rw [symMomentMatrixA_maxEnt_apply33 d hd]
  field_simp
  ring

/-- The paper proof modules establish the entire versioned proposition of
Eqs. (2.1)-(2.2). -/
theorem reduction_moment_exact : ReductionMomentLaw :=
  fun {κ n} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] ρ hρ =>
    ⟨reductionA_posSemidef hρ, reductionB_posSemidef hρ, fun a =>
      ⟨(momentMatrixGen_posSemidef hρ (reductionA_posSemidef hρ)).dotProduct_mulVec_nonneg a,
        (momentMatrixGen_posSemidef hρ (reductionB_posSemidef hρ)).dotProduct_mulVec_nonneg a,
        quadraticForm_momentMatrixGen a ρ (reductionA ρ),
        quadraticForm_momentMatrixGen a ρ (reductionB ρ)⟩⟩

/-- The paper proof modules establish the entire versioned proposition of
Eqs. (3.11)-(3.13). -/
theorem symmetrized_witness_exact : SymmetrizedWitnessLaw :=
  fun {κ n} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] _ρ hρ =>
    ⟨separable_symMomentMatrixA_posSemidef hρ, separable_symMomentMatrixB_posSemidef hρ⟩

/-- The paper proof modules establish the entire versioned proposition of the
App. B benchmark. -/
theorem max_ent_benchmark_exact : MaxEntBenchmarkLaw :=
  ⟨maxEnt_entry_source_form, maxEnt_sym_entry_lt_zero, not_isSeparable_maxEntState⟩

end Qatlib.Papers.ThirdOrderEnt26.SourceStatements
