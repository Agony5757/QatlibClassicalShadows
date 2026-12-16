/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorRegisters

@[expose] public section

/-!
# Finite Born moments of multimode tensor shadows

Section IV of [GandhariEtAl2022] writes a multimode state as a linear
combination of product states. With finite local effects and snapshots,
the joint effects form a POVM. On each product term its Born weights
factor into the local Born traces. The first moment gives the stated
reconstruction whenever the local inversions hold, and the uncentered
second moment gives the tensor of the local second-moment matrices.
Continuous integrability, the cutoff error and the concentration
estimate remain separate obligations.

## References

* [Gandhari et al., 2022][GandhariEtAl2022]
-/

set_option autoImplicit false

open Matrix Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped BigOperators ComplexOrder

namespace Qatlib.Papers.CvShadowPrec22.TensorMoments

noncomputable section

/-- Outcome-weighted shadow mean, with each weight given by its matrix Born trace. -/
def shadowMean {I Ω : Type*} [Fintype I] [Fintype Ω]
    (ρ : Matrix I I ℂ) (effects snapshots : Ω → Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ outcome, Matrix.trace (ρ * effects outcome) • snapshots outcome

/-- Tensoring positive normalized local effects gives a positive normalized joint POVM. -/
theorem product_effects_form_povm {M : Type*} [Fintype M] [DecidableEq M]
    {I Ω : M → Type*} [∀ mode, Fintype (I mode)] [∀ mode, DecidableEq (I mode)]
    [∀ mode, Fintype (Ω mode)] (E : ∀ mode, Ω mode → Matrix (I mode) (I mode) ℂ)
    (positive : ∀ mode outcome, (E mode outcome).PosSemidef)
    (complete : ∀ mode, (∑ outcome, E mode outcome) = 1) :
    (∀ o : ∀ mode, Ω mode, (productMatrix (fun mode => E mode (o mode))).PosSemidef) ∧
      (∑ o : ∀ mode, Ω mode, productMatrix (fun mode => E mode (o mode))) = 1 := by
  constructor
  · intro o
    exact productMatrix_psd (fun mode => E mode (o mode)) (fun mode => positive mode (o mode))
  · rw [productMatrix_sum]
    simpa only [complete] using (productMatrix_one (S := I))

/-- State linearity permits negative or complex coefficients in the product expansion. -/
theorem shadow_mean_linear {I Ω A : Type*} [Fintype I] [Fintype Ω] [Fintype A]
    (c : A → ℂ) (ρ : A → Matrix I I ℂ) (effects snapshots : Ω → Matrix I I ℂ) :
    shadowMean (∑ a, c a • ρ a) effects snapshots =
      ∑ a, c a • shadowMean (ρ a) effects snapshots := by
  simp only [shadowMean, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
  rw [Finset.sum_comm]

/-- The product of scalar-weighted factors is the correspondingly weighted tensor matrix. -/
theorem product_matrix_smul {M : Type*} [Fintype M] {I : M → Type*}
    (c : M → ℂ) (A : ∀ mode, Matrix (I mode) (I mode) ℂ) :
    productMatrix (fun mode => c mode • A mode) = (∏ mode, c mode) • productMatrix A := by
  ext x y
  simp only [productMatrix, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Tensor effects and tensor snapshots factor the Born mean on a product state. -/
theorem shadow_mean_product {M : Type*} [Fintype M] [DecidableEq M]
    {I Ω : M → Type*} [∀ mode, Fintype (I mode)] [∀ mode, Fintype (Ω mode)]
    (ρ : ∀ mode, Matrix (I mode) (I mode) ℂ)
    (E S : ∀ mode, Ω mode → Matrix (I mode) (I mode) ℂ) :
    shadowMean (productMatrix ρ)
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => E mode (o mode)))
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => S mode (o mode))) =
      productMatrix (fun mode => shadowMean (ρ mode) (E mode) (S mode)) := by
  simp only [shadowMean, productMatrix_mul, productMatrix_trace, ← product_matrix_smul]
  exact productMatrix_sum (fun mode o => Matrix.trace (ρ mode * E mode o) • S mode o)

/-- Local snapshot inversion reconstructs a signed product expansion of the input state. -/
theorem signed_product_reconstruction {M A : Type*} [Fintype M] [DecidableEq M] [Fintype A]
    {I Ω : M → Type*} [∀ mode, Fintype (I mode)] [∀ mode, Fintype (Ω mode)]
    (c : A → ℂ) (ρ : A → ∀ mode, Matrix (I mode) (I mode) ℂ)
    (E S : ∀ mode, Ω mode → Matrix (I mode) (I mode) ℂ)
    (local_mean : ∀ a mode, shadowMean (ρ a mode) (E mode) (S mode) = ρ a mode) :
    shadowMean (∑ a, c a • productMatrix (ρ a))
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => E mode (o mode)))
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => S mode (o mode))) =
      ∑ a, c a • productMatrix (ρ a) := by
  rw [shadow_mean_linear]
  simp_rw [shadow_mean_product, local_mean]

/-- The squared tensor snapshot gives the product of local second-moment matrices on each term. -/
theorem signed_product_second_moment {M A : Type*} [Fintype M] [DecidableEq M] [Fintype A]
    {I Ω : M → Type*} [∀ mode, Fintype (I mode)] [∀ mode, Fintype (Ω mode)]
    (c : A → ℂ) (ρ : A → ∀ mode, Matrix (I mode) (I mode) ℂ)
    (E S : ∀ mode, Ω mode → Matrix (I mode) (I mode) ℂ) :
    shadowMean (∑ a, c a • productMatrix (ρ a))
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => E mode (o mode)))
        (fun o : ∀ mode, Ω mode =>
          productMatrix (fun mode => S mode (o mode)) *
            productMatrix (fun mode => S mode (o mode))) =
      ∑ a, c a • productMatrix (fun mode =>
        shadowMean (ρ a mode) (E mode) (fun o => S mode o * S mode o)) := by
  simp_rw [productMatrix_mul]
  rw [shadow_mean_linear]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact shadow_mean_product (ρ a) E (fun mode o => S mode o * S mode o)

/-- The finite product-POVM version of the first and uncentered second tensor moments. -/
def TensorMomentLaw : Prop :=
  ∀ (M A : Type) [Fintype M] [DecidableEq M] [Fintype A]
    (I Ω : M → Type) [∀ mode, Fintype (I mode)] [∀ mode, DecidableEq (I mode)]
    [∀ mode, Fintype (Ω mode)]
    (c : A → ℂ) (ρ : A → ∀ mode, Matrix (I mode) (I mode) ℂ)
    (E S : ∀ mode, Ω mode → Matrix (I mode) (I mode) ℂ),
      (∀ mode outcome, (E mode outcome).PosSemidef) →
      (∀ mode, (∑ outcome, E mode outcome) = 1) →
      (∀ a mode, shadowMean (ρ a mode) (E mode) (S mode) = ρ a mode) →
      (∀ o : ∀ mode, Ω mode, (productMatrix (fun mode => E mode (o mode))).PosSemidef) ∧
      (∑ o : ∀ mode, Ω mode, productMatrix (fun mode => E mode (o mode))) = 1 ∧
      (shadowMean (∑ a, c a • productMatrix (ρ a))
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => E mode (o mode)))
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => S mode (o mode))) =
          ∑ a, c a • productMatrix (ρ a)) ∧
      shadowMean (∑ a, c a • productMatrix (ρ a))
        (fun o : ∀ mode, Ω mode => productMatrix (fun mode => E mode (o mode)))
        (fun o : ∀ mode, Ω mode =>
          productMatrix (fun mode => S mode (o mode)) *
            productMatrix (fun mode => S mode (o mode))) =
          ∑ a, c a • productMatrix (fun mode =>
            shadowMean (ρ a mode) (E mode) (fun o => S mode o * S mode o))

/-- Establish the normalized joint effects and both stated Born moment identities. -/
theorem tensor_moment_law : TensorMomentLaw := by
  intro M A _ _ _ I Ω _ _ _ c ρ E S positive complete local_mean
  obtain ⟨joint_positive, joint_complete⟩ := product_effects_form_povm E positive complete
  exact ⟨joint_positive, joint_complete, signed_product_reconstruction c ρ E S local_mean,
    signed_product_second_moment c ρ E S⟩

end
end Qatlib.Papers.CvShadowPrec22.TensorMoments
