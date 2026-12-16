/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibClassicalShadows.Papers.GenMeasShad22.OctahedronGram
import Mathlib.Tactic

/-!
# Reconstruction from the depolarized octahedron measurement

For the six qubit effects, the retained contrast is one minus the uniform output
noise rate. The Gram operator splits into trace and traceless directions. A nonzero
contrast admits an inverse, and the complete-noise boundary loses information.
[Fixed preprint, effects of noise](https://arxiv.org/pdf/2205.08990v2#page=3)
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.GenMeasShad22.OctahedronNoise

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Papers.GenMeasShad22.OctahedronGram

set_option autoImplicit false

/-- The depolarized six-port effect with retained measurement contrast `s = 1 - p`. -/
def depolarizedEffect (s : ℂ) (a : Fin 3) (b : Bool) : QubitOperator :=
  (s / 3) • PauliProjector a b + ((1 - s) / 6) • (1 : QubitOperator)

/-- The trace Gram operator of the depolarized six-port effects. -/
def noisyGram (s : ℂ) (ρ : QubitOperator) : QubitOperator :=
  ∑ a : Fin 3, ∑ b : Bool, (ρ * depolarizedEffect s a b).trace • depolarizedEffect s a b

/-- Depolarization leaves the trace eigenvalue fixed and multiplies the traceless eigenvalue
by the square of the retained contrast. -/
theorem noisy_gram (s : ℂ) (ρ : QubitOperator) :
    noisyGram s ρ = (s ^ 2 / 9) • ρ + ((3 - s ^ 2) / 18 * ρ.trace) • (1 : QubitOperator) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [noisyGram, depolarizedEffect, Fin.sum_univ_three, Fin.sum_univ_two,
      PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The inverse acts separately on the trace component and traceless component. -/
def inverseNoise (s : ℂ) (A : QubitOperator) : QubitOperator :=
  (9 / s ^ 2) • (A - (A.trace / 2) • (1 : QubitOperator)) +
    (3 * A.trace / 2) • (1 : QubitOperator)

/-- The calibrated noisy Gram operator has an explicit left inverse at nonzero contrast. -/
theorem inverse_noise (s : ℂ) (nonzero : s ≠ 0) (ρ : QubitOperator) :
    inverseNoise s (noisyGram s ρ) = ρ := by
  have tr : (noisyGram s ρ).trace = ρ.trace / 3 := by
    rw [noisy_gram, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp [Fintype.card_fin, smul_eq_mul]
    ring
  unfold inverseNoise
  rw [tr, noisy_gram]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp [nonzero]
  ring

/-- At zero contrast all six effects are equal and the Gram operator loses at least the X direction. -/
theorem zero_contrast :
    noisyGram 0 pauliX = noisyGram 0 (0 : QubitOperator) ∧ pauliX ≠ (0 : QubitOperator) := by
  constructor
  · norm_num [noisy_gram, pauliX, Matrix.trace, Fin.sum_univ_two, Matrix.ofNat_apply]
  · intro h
    have entry := congrArg (fun A : QubitOperator => A 0 1) h
    norm_num [pauliX] at entry

/-- The closed contrast-dependent reconstruction contract for the six depolarized effects. -/
def DepolarizedOctahedron : Prop :=
  (∀ (s : ℂ) (ρ : QubitOperator),
    noisyGram s ρ = (s ^ 2 / 9) • ρ +
      ((3 - s ^ 2) / 18 * ρ.trace) • (1 : QubitOperator)) ∧
  (∀ s : ℂ, s ≠ 0 → ∀ ρ : QubitOperator, inverseNoise s (noisyGram s ρ) = ρ) ∧
  noisyGram 0 pauliX = noisyGram 0 (0 : QubitOperator) ∧ pauliX ≠ (0 : QubitOperator)

/-- The calibrated depolarized octahedron admits a linear inverse exactly at nonzero contrast. -/
theorem depolarized_octahedron : DepolarizedOctahedron :=
  ⟨noisy_gram, inverse_noise, zero_contrast⟩

end Qatlib.Papers.GenMeasShad22.OctahedronNoise
