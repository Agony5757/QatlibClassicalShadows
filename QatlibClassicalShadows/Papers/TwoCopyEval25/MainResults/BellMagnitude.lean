/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ExpLearnHuang21.QuantumMemory.BellPauli
public import Qatlib.Papers.InfoLearnHKP21.RiskModels.BellMagnitude

/-!
# Pauli magnitudes from paired Bell readout

[TwoCopyEval25], Fig. 1(a) and Sec. II-B, Eq. (3)
([arXiv:2508.11744v1](https://arxiv.org/abs/2508.11744v1)).
The first register controls the pairwise CNOTs and receives the Hadamards.
The record is reused for every Pauli word by scoring each corresponding
bit pair. Here the moment is exact and the error lemma is deterministic.
Sampling and sign recovery with a mimicking state require separate arguments.
-/

@[expose] public section

namespace Qatlib.Papers.TwoCopyEval25.MainResults

open Matrix
open scoped BigOperators Kronecker

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Papers.ExpLearnHuang21

/-- The eigenvalue assigned to a complete record for a queried Pauli word.
Each pair is ordered as the control output followed by the target output. -/
noncomputable def pairedScore {n : ℕ} (p : PauliWord n) (bits : HomBits n) : ℝ :=
  ∏ i, bellPauliSign (p i) (bits i)

/-- The diagonal weight at the recorded bit pairs after applying the analyzer
to two copies. For a density matrix this is the joint Born probability. -/
noncomputable def pairedWeight {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ) (bits : HomBits n) : ℂ :=
  (pairedAnalyzer n * (ρ ⊗ₖ ρ) * (pairedAnalyzer n)ᴴ) bits bits

/-- The source target for the magnitude stage sums the Pauli score over the
actual paired analyzer outputs. Hermiticity suffices for the algebraic identity. -/
def PairedMagnitude : Prop :=
  ∀ {n : ℕ} (p : PauliWord n) (ρ : Matrix (Reg n) (Reg n) ℂ), ρ.IsHermitian →
    (∑ bits : HomBits n, (pairedScore p bits : ℂ) * pairedWeight ρ bits) =
      ((‖(pauliWordOp n p * ρ).trace‖ ^ 2 : ℝ) : ℂ)

/-- The score-weighted output trace of the pairwise analyzer equals the squared
modulus of the queried one-copy Pauli expectation. -/
theorem paired_magnitude : PairedMagnitude := by
  intro n p ρ hρ
  simpa only [pairedScore, pairedWeight, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    using bell_magnitude_moment p ρ hρ

/-- A real score estimate within the squared error tolerance gives a clipped
square-root estimate within the corresponding amplitude tolerance. -/
theorem magnitude_error_of_score {n : ℕ} (p : PauliWord n) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.IsHermitian) (estimate ε : ℝ) (hε : 0 ≤ ε)
    (herr :
      |estimate - (∑ bits : HomBits n, (pairedScore p bits : ℂ) * pairedWeight ρ bits).re|
        ≤ ε ^ 2) :
    |Real.sqrt (max 0 estimate) - ‖(pauliWordOp n p * ρ).trace‖| ≤ ε := by
  rw [paired_magnitude p ρ hρ, Complex.ofReal_re] at herr
  simpa only [abs_of_nonneg (norm_nonneg _)] using
    Qatlib.Papers.InfoLearnHKP21.RiskModels.clipped_sqrt_error
      ‖(pauliWordOp n p * ρ).trace‖ estimate ε hε herr

end Qatlib.Papers.TwoCopyEval25.MainResults
