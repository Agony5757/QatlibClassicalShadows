/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.SymbolSwap
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.EntanglementDefs
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs

/-!
# Conjugated basis settings and the time-reversal pair kernel

[ElbenYuZhu2020], Eqs. (A2) and (A4), uses the same setting in the two
measurements, with its entrywise complex conjugate in the second arm.
The finite projective second moment gives the partially transposed swap.
The trace pairing also moves a conjugated measurement basis to the first
partial transpose of the input, as used in Eqs. (5)–(6).
-/

@[expose] public section

namespace Qatlib.Papers.ElbenTopo19.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

variable {S T : Type} {d e : ℕ}

/-- The entrywise complex conjugate used for the second random setting. -/
noncomputable def conjugateSetting (U : Operator d) : Operator d := (Uᴴ)ᵀ

/-- Taking the adjoint of the conjugated setting gives the transpose of the original setting. -/
theorem conjugate_setting_adjoint (U : Operator d) : (conjugateSetting U)ᴴ = Uᵀ := by
  rw [conjugateSetting, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

/-- The conjugated basis setting is a genuine unitary operation. -/
theorem conjugate_setting_unitary (U : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    conjugateSetting U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have h : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, conjugate_setting_adjoint, conjugateSetting, ← Matrix.transpose_mul,
    h, Matrix.transpose_one]

/-- Computational-basis projectors are invariant under transpose. -/
private theorem computational_projector_transpose (b : Fin d) : (Projector {b})ᵀ = Projector {b} := by
  unfold Projector
  exact Matrix.diagonal_transpose _

/-- Conjugating the actual unitary transposes its computational-basis Born effect. -/
theorem conjugate_basis_effect (U : S → Operator d) (s : S) (b : Fin d) :
    ensembleProjector (fun t => conjugateSetting (U t)) (s, b) =
      (ensembleProjector U (s, b))ᵀ := by
  change (conjugateSetting (U s))ᴴ * Projector {b} * conjugateSetting (U s) =
    ((U s)ᴴ * Projector {b} * U s)ᵀ
  rw [conjugate_setting_adjoint]
  simp only [conjugateSetting, Matrix.transpose_mul, computational_projector_transpose,
    Matrix.mul_assoc]

/-- The signed two-readout observable averaged over one retained setting with a conjugated second arm. -/
noncomputable def conjugatePairTwirl [Fintype S] (μ : FinDist S) (U : S → Operator d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ s, (μ.prob s : ℂ) • ∑ b, ∑ c, symbolScore b c •
    TensorGate (ensembleProjector U (s, b))
      (ensembleProjector (fun t => conjugateSetting (U t)) (s, c))

/-- The real conjugated-setting experiment contracts to the partially transposed swap
in Eq. (A4), with the local second moment as a finite hypothesis. -/
theorem conjugate_pair_twirl_eq_partial_transpose [Fintype S] (hd : 0 < d)
    (μ : FinDist S) (U : S → Operator d) (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (mom : ∀ b : Fin d, HasProjectiveMoment μ (fun s => ensembleProjector U (s, b))) :
    conjugatePairTwirl μ U =
      PartialTranspose (permMatrix Prod.swap : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [conjugatePairTwirl, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tensorGate_apply, conjugate_basis_effect, Matrix.transpose_apply, PartialTranspose,
    Matrix.of_apply, permMatrix, Prod.swap_prod_mk, Prod.mk.injEq]
  simpa only [mul_assoc] using site_swap_entry hd μ U hU mom i j l k

/-- Transposing the first factor can be moved between the two sides of the matrix trace pairing. -/
theorem partial_transpose_trace_pairing
    (A B : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    (A * partialTransposeRef B).trace = (partialTransposeRef A * B).trace := by
  let switch : ((Fin d × Fin e) × (Fin d × Fin e)) ≃ ((Fin d × Fin e) × (Fin d × Fin e)) :=
    { toFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      invFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      left_inv := by
        rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        rfl
      right_inv := by
        rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        rfl }
  let f (p : (Fin d × Fin e) × (Fin d × Fin e)) := A p.1 p.2 * partialTransposeRef B p.2 p.1
  calc
    _ = ∑ p, f p := by
      simp only [Fintype.sum_prod_type, f, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = ∑ p, f (switch p) := (switch.sum_comp f).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, f, switch, Equiv.coe_fn_mk, partialTransposeRef_apply,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- With the first block's unitary conjugated, the full bipartite detector's Born trace
can be evaluated with the original setting on the partially transposed input. -/
theorem conjugate_left_readout
    (U : S → Operator d) (V : T → Operator e) (s : S) (t : T) (b : Fin d) (c : Fin e)
    (ρ : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    (ρ * TensorGate (ensembleProjector (fun u => conjugateSetting (U u)) (s, b))
      (ensembleProjector V (t, c))).trace =
    (partialTransposeRef ρ * TensorGate (ensembleProjector U (s, b))
      (ensembleProjector V (t, c))).trace := by
  rw [conjugate_basis_effect]
  have h : TensorGate ((ensembleProjector U (s, b))ᵀ) (ensembleProjector V (t, c)) =
      partialTransposeRef (TensorGate (ensembleProjector U (s, b)) (ensembleProjector V (t, c))) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [partialTransposeRef_apply, tensorGate_apply, Matrix.transpose_apply]
  rw [h, partial_transpose_trace_pairing]

end Qatlib.Papers.ElbenTopo19.MainResults
