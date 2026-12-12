module

import QatlibClassicalShadows.Papers.EquatStabSh25.MatrixParametrization
import QatlibClassicalShadows.Papers.EquatStabSh25.LowOrderMoments
import QatlibClassicalShadows.Papers.EquatStabSh25.FrameCompleteness

set_option autoImplicit false

open Matrix
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.MatrixParametrization
open QatlibClassicalShadows.Papers.EquatStabSh25.LowOrderMoments
open QatlibClassicalShadows.Papers.EquatStabSh25.FrameCompleteness

namespace FrameReconstructionConsumer

/-- On two qubits, the matrix parametrizations of Eqs. (3) and (4) have cardinalities 32 and 8. -/
theorem two_qubit_matrix_counts :
    Nat.card (ComplexEquatMatrix 2) = 32 ∧ Nat.card (RealEquatMatrix 2) = 8 := by
  rw [complex_matrix_cardinality, real_matrix_cardinality]
  decide

/-- The complex phase vector of a two-qubit seed matches `i^(xᵀ A x) / √4`. -/
theorem two_qubit_matrix_phase (s : ComplexSeed (Fin 2)) (x : Fin 2 → Bool) :
    complexPhaseVector s x =
      Complex.I ^ (complexQuadForm (complexMatrixEquiv 2 s) x).val /
        (Real.sqrt (Fintype.card (Fin 2 → Bool) : ℝ) : ℂ) :=
  complex_phase_vector_eq_matrix s x

/-- On one qubit, the complex channel inverts every operator and the real channel extracts
the entrywise real part of every Hermitian operator. -/
theorem one_qubit_reconstructions (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (hρ : ρ.IsHermitian) :
    complexInverseChannel (complexEquatChannel ρ) (compBasisChannel ρ) = ρ ∧
      realInverseChannel (realEquatChannel ρ) (compBasisChannel ρ) =
        QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction.complexify
          (QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction.realPart ρ) :=
  ⟨complex_channel_inverse ρ, real_channel_hermitian_real_part ρ hρ⟩

/-- On two qubits, ESPOVM alone is not informationally complete, whereas ESPOVM plus the
computational basis has a positive-definite invertible frame operator with explicit inverse
and spans all operators. -/
theorem two_qubit_ic_dichotomy (v : PairWord (Fin 2) → ℂ) (hv : v ≠ 0) :
    ¬ IsUnit (frameOp (esEffect (I := Fin 2)) esWeight) ∧
      0 < (star v ⬝ᵥ (frameOp (jointEffect (I := Fin 2)) jointWeight *ᵥ v)).re ∧
      frameOp (jointEffect (I := Fin 2)) jointWeight * jointFrameInv (Fin 2) = 1 ∧
      IsUnit (frameOp (jointEffect (I := Fin 2)) jointWeight) ∧
      Submodule.span ℂ (Set.range (jointEffect (I := Fin 2))) = ⊤ :=
  ⟨(es_not_ic (I := Fin 2)).1, joint_frame_pos_def v hv, (joint_frame_mul_inv (I := Fin 2)).1,
    (joint_frame_is_ic (I := Fin 2)).1, (joint_frame_is_ic (I := Fin 2)).2⟩

/-- On one qubit, the complex and real expectation identities match `tr(ρ O)`. -/
theorem one_qubit_expectations (ρ O : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (hO : Oᵀ = O) :
    ((∑ s : ComplexSeed (Fin 1),
          ((Fintype.card (Fin 1 → Bool) : ℂ) ^ 2 / (Fintype.card (ComplexSeed (Fin 1)) : ℂ)) *
            (star (complexPhaseVector s) ⬝ᵥ (ρ *ᵥ complexPhaseVector s)) *
            (star (complexPhaseVector s) ⬝ᵥ (O *ᵥ complexPhaseVector s))) +
        (∑ x : Fin 1 → Bool, ρ x x * O x x) - ρ.trace * O.trace = (ρ * O).trace) ∧
      ((∑ s : PhaseCoefficients (Fin 1) → Bool,
          ((Fintype.card (Fin 1 → Bool) : ℂ) ^ 2 /
              (2 * (Fintype.card (PhaseCoefficients (Fin 1) → Bool) : ℂ))) *
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (ρ *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) *
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (O *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ)))) +
        (∑ x : Fin 1 → Bool, ρ x x * O x x) - (ρ.trace * O.trace) / 2 = (ρ * O).trace) :=
  ⟨complex_expectation_identity ρ O, real_expectation_identity ρ O hO⟩

/-- On two qubits, a matrix lies in the span of RESPOVM and computational-basis effects
iff it is transpose-symmetric. -/
theorem two_qubit_real_span (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    Aᵀ = A ↔ A ∈ Submodule.span ℂ (Set.range (realJointEffect (I := Fin 2))) :=
  real_joint_spans_transpose_even A

end FrameReconstructionConsumer
