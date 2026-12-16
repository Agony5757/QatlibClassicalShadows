module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two local second moments of a brickwork round

Lemma 6 of [BrickShad23] puts each local two-copy twirl in the span of
identity and copy exchange. Its coefficients are determined by the trace
and the flip trace, both of which are conserved under conjugation. Here
the twirl is an explicit finite weighted sum of two-qubit unitaries.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Matrix Kronecker BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl

/-- A two-qubit computational basis word. -/
abbrev Brick := Fin 2 × Fin 2

/-- One physical brick operator. -/
abbrev Op := Matrix Brick Brick ℂ

/-- An operator on two copies of the two-qubit brick, in copy-major order. -/
abbrev Twin := Matrix (Brick × Brick) (Brick × Brick) ℂ

/-- Exchange both copies of the whole two-qubit brick. -/
def flip : Twin := fun x y => if x.swap = y then 1 else 0

/-- The trace against the copy-exchange permutation, computed in the product basis. -/
def flipTrace (M : Twin) : ℂ := ∑ x, M x x.swap

/-- Independent copies of the same conjugated operator averaged over the gate ensemble. -/
def moment {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op) (A : Op) : Twin :=
  ∑ g, (μ.prob g : ℂ) •
    ((U g * A * (U g)ᴴ) ⊗ₖ (U g * A * (U g)ᴴ))

/-- Local Schur–Weyl range condition on the gate ensemble, applied uniformly to brick inputs. -/
def SwapRange {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op) : Prop :=
  ∀ A : Op, ∃ a b : ℂ, moment μ U A = a • (1 : Twin) + b • flip

private theorem trace_conj (U A : Op) (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm (U * A), ← Matrix.mul_assoc, hU, Matrix.one_mul]

private theorem square_conj (U A : Op) (hU : Uᴴ * U = 1) :
    (U*A*Uᴴ) * (U*A*Uᴴ) = U*(A*A)*Uᴴ := by
  calc
    _ = U * (A * ((Uᴴ * U) * (A * Uᴴ))) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hU, Matrix.mul_assoc]

private theorem tensor_flip (A B : Op) :
    flipTrace (A ⊗ₖ B) = (A*B).trace := by
  simp [flipTrace, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]

private theorem trace_moment {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (A : Op) :
    (moment μ U A).trace = A.trace * A.trace := by
  have hw : ∑ g, (μ.prob g : ℂ) = 1 := by exact_mod_cast μ.sum_one
  simp only [moment, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
    trace_conj _ _ (hU _), smul_eq_mul, ← Finset.sum_mul, hw, one_mul]

private theorem flip_moment {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (A : Op) :
    flipTrace (moment μ U A) = (A*A).trace := by
  have hw : ∑ g, (μ.prob g : ℂ) = 1 := by exact_mod_cast μ.sum_one
  unfold moment flipTrace
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ g, (μ.prob g : ℂ) * flipTrace ((U g * A * (U g)ᴴ) ⊗ₖ (U g * A * (U g)ᴴ))) = _
  simp only [tensor_flip, square_conj _ _ (hU _), trace_conj _ _ (hU _), ← Finset.sum_mul, hw,
    one_mul]

private theorem traces (a b : ℂ) :
    (a • (1 : Twin) + b • flip).trace = 16*a + 4*b ∧
      flipTrace (a • (1 : Twin) + b • flip) = 4*a + 16*b := by
  constructor <;>
    norm_num [flipTrace, Matrix.trace, Matrix.diag, Matrix.one_apply, flip,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- The local second moment for any input with unit trace and unit purity,
including the rank-one measurement seed in Eq. (21). -/
theorem measurement_moment {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (design : SwapRange μ U)
    (P : Op) (ht : P.trace = 1) (hp : (P*P).trace = 1) :
    moment μ U P = (1/20 : ℂ) • (1 + flip) := by
  obtain ⟨a,b,h⟩ := design P
  have hf := flip_moment μ U hU P
  have ht' := trace_moment μ U hU P
  rw [h, (traces a b).1, ht, one_mul] at ht'
  rw [h, (traces a b).2, hp] at hf
  have ha : a = (1/20 : ℂ) := by linear_combination (1/15 : ℂ)*ht' - (1/60 : ℂ)*hf
  have hb : b = (1/20 : ℂ) := by linear_combination (1/15 : ℂ)*hf - (1/60 : ℂ)*ht'
  rw [h,ha,hb,smul_add]

/-- Eq. (23) for an active brick. Every traceless Pauli squares to identity
and has squared trace norm four in the two-qubit register. -/
theorem active_moment {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (design : SwapRange μ U)
    (W : Op) (ht : W.trace = 0) (hp : (W*W).trace = 4) :
    moment μ U W = (1/15 : ℂ) • ((4 : ℂ) • flip - 1) := by
  obtain ⟨a,b,h⟩ := design W
  have hf := flip_moment μ U hU W
  have ht' := trace_moment μ U hU W
  rw [h, (traces a b).1, ht, zero_mul] at ht'
  rw [h, (traces a b).2, hp] at hf
  have ha : a = (-1/15 : ℂ) := by linear_combination (1/15 : ℂ)*ht' - (1/60 : ℂ)*hf
  have hb : b = (4/15 : ℂ) := by linear_combination (1/15 : ℂ)*hf - (1/60 : ℂ)*ht'
  rw [h, ha, hb, smul_sub, smul_smul]
  ext i j
  simp [Matrix.smul_apply]
  ring

end QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
