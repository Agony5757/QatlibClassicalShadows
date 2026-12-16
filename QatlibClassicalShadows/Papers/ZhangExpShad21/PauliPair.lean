/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowVariance.QuadraticPauliShadows
public import QatlibClassicalShadows.Papers.ZhangExpShad21.PurityInsertion
import Mathlib.Tactic

/-!
# Independent Pauli records for reduced purity

[Zhang et al., supplementary Eqs. (19)–(23)](https://arxiv.org/pdf/2106.10190v2#page=10).
For a subsystem, the tensor inverse on local flat Pauli records has trace one.
The two-copy swap kernel has expectation equal to purity under the product
Born law of two independent records.
-/

@[expose] public noncomputable section
namespace Qatlib.Papers.ZhangExpShad21.PauliPair

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Concepts.ShadowModels.UStatBackend
open Qatlib.Papers.StateHSP24.MainResults

set_option autoImplicit false

/-- The inverse image of one normalized Pauli measurement effect has trace one. -/
theorem local_trace (a : Fin 3) (b : Bool) : (PauliShadow b a).trace = 1 := by
  fin_cases a <;> cases b <;>
    norm_num [PauliShadow, PauliProjector, pauliMatrix, pauliX, pauliY, pauliZ,
      Matrix.trace, Fin.sum_univ_two, Matrix.smul_apply, Matrix.ofNat_apply,
      Complex.ext_iff]

/-- Each tensor Pauli record gives a trace-one snapshot on the retained register. -/
theorem snapshot_trace (n : ℕ) (record : Fin n → Fin 3 × Bool) :
    (tensorPauliSnapshot n record).trace = 1 := by
  rw [tensorPauliSnapshot, tensorPauliProduct_trace]
  simp only [local_trace, Finset.prod_const_one]

/-- The printed average without the swap is one on every nontrivial record tape. -/
theorem printed_tape (n : ℕ) {N : ℕ} (enough : 1 < N)
    (records : Fin N → Fin n → Fin 3 × Bool) :
    (∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      (TensorGate (tensorPauliSnapshot n (records p.1)) (tensorPauliSnapshot n (records p.2))).trace) /
      ((N * (N - 1) : ℕ) : ℂ) = 1 :=
  by
    exact PurityInsertion.printed_mean (d := 2 ^ n) (N := N) enough
      (fun j => tensorPauliSnapshot n (records j)) (fun j => snapshot_trace n (records j))

/-- The restricted positive purity contract uses the swapped kernel and the
independently redrawn finite Pauli law. -/
def PairedPurity : Prop :=
  ∀ (n : ℕ) (a b : Fin n → Fin 3 × Bool),
    tensorPurityKernel n a b =
      (swapOp (2 ^ n) * TensorGate (tensorPauliSnapshot n a) (tensorPauliSnapshot n b)).trace.re ∧
    ∀ (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ),
      pairKernelMean (tensorPauliLaw n ρ hρ) (tensorPurityKernel n) = (ρ * ρ).trace.re

/-- For each pair, the swapped score equals the product trace, and its product-law
mean is the trace of the state squared. -/
theorem paired_purity : PairedPurity := by
  intro n a b
  have kernel := tensor_purity_actual_pair_kernel_and_mean n a b
  refine ⟨?_, kernel.2.2⟩
  rw [PurityInsertion.swap_pair (tensorPauliSnapshot n a) (tensorPauliSnapshot n b)]
  exact kernel.1

end Qatlib.Papers.ZhangExpShad21.PauliPair
