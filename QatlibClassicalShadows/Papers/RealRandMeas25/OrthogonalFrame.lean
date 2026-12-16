/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.FiniteEnsembleShadows
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The real projective frame and its Born-weighted inverse

[RealRandMeas25], Observation 4 and Eq. (13).
The exact real second tensor moment contracts to the transpose-symmetrized
measurement map. For unitary bases realizing this moment, the inverse
snapshot reconstructs transpose-fixed states from the actual record law.
-/

@[expose] public section

namespace Qatlib.Papers.RealRandMeas25.OrthogonalFrame

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped BigOperators Kronecker

/-- The contraction tensor with nonzero entries on the repeated-index rows and columns. -/
def repeatedIndex (X : Type) [DecidableEq X] : Matrix (X × X) (X × X) ℂ :=
  fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0

/-- Contracting against the repeated-index tensor pairs one matrix with the transpose of the other. -/
theorem trace_kron_repeated {X : Type} [Fintype X] [DecidableEq X] (A B : Matrix X X ℂ) :
    ((A ⊗ₖ B) * repeatedIndex X).trace = (A * B.transpose).trace := by
  have entry (i j : X) :
      ((A ⊗ₖ B) * repeatedIndex X) (i, j) (i, j) =
        if i = j then ∑ k, A i k * B j k else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [repeatedIndex, Matrix.kroneckerMap_apply]
      · intro l _ hl
        simp [repeatedIndex, Ne.symm hl]
      · simp
    · simp [repeatedIndex, hij]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, entry]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mul_apply]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

variable {S : Type} [Fintype S] {D : ℕ}

/-- The real unit-sphere second moment, with the identity, swap and repeated-index pairings. -/
def HasRealProjectiveMoment (p : FinDist S) (P : S → Operator D) : Prop :=
  (∑ s, (p.prob s : ℂ) • (P s ⊗ₖ P s)) =
    (((D : ℂ) * ((D : ℂ) + 2))⁻¹) •
      ((1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) +
        permMatrix Prod.swap + repeatedIndex (Fin D))

/-- The real moment yields all products of traces, including the transpose pairing. -/
theorem real_projective_trace (p : FinDist S) (P : S → Operator D)
    (h : HasRealProjectiveMoment p P) (A B : Operator D) :
    (∑ s, (p.prob s : ℂ) * (A * P s).trace * (B * P s).trace) =
      (A.trace * B.trace + (A * B).trace + (A.transpose * B).trace) /
        ((D : ℂ) * ((D : ℂ) + 2)) := by
  have hswap : ((A ⊗ₖ B) * permMatrix Prod.swap).trace = (A * B).trace := by
    have entry (q : Fin D × Fin D) :
        ((A ⊗ₖ B) * (permMatrix Prod.swap : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)) q q =
          A q.1 q.2 * B q.2 q.1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (Prod.swap q)]
      · rcases q with ⟨i, j⟩
        simp [permMatrix]
      · intro r hr
        simp [permMatrix, hr]
    simp only [Matrix.trace, Matrix.diag, entry, Fintype.sum_prod_type, Matrix.mul_apply]
  have eqn := congrArg (fun M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ =>
    ((A ⊗ₖ B) * M).trace) h
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_add, hswap, trace_kron_repeated] at eqn
  have ht : (A * B.transpose).trace = (A.transpose * B).trace := by
    rw [← Matrix.trace_transpose (A * B.transpose), Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
  rw [ht] at eqn
  convert eqn using 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

/-- An ensemble with this moment on every basis column has the real shadow measurement map. -/
theorem real_measurement_frame (hD : 0 < D) (p : FinDist S) (U : S → Operator D)
    (h : ∀ b : Fin D, HasRealProjectiveMoment p (fun s => ensembleProjector U (s, b)))
    (A : Operator D) :
    ((D : ℂ) + 2) • ensembleMeasurementMap p U A = A + A.transpose + A.trace • 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro B
  have hpair : (ensembleMeasurementMap p U A * B).trace =
      ∑ b : Fin D, ∑ s, (p.prob s : ℂ) * (A * ensembleProjector U (s, b)).trace *
        (B * ensembleProjector U (s, b)).trace := by
    rw [ensembleMeasurementMap_apply, Matrix.sum_mul, Matrix.trace_sum, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm A,
      Matrix.trace_mul_comm B]
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hd2 : (D : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : D + 2 ≠ 0)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hpair]
  simp_rw [real_projective_trace p _ (h _) A B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  field_simp
  ring

/-- The scaled Born-weighted projector mean is the numerator of Eq. (13) on real states. -/
theorem real_born_frame (hD : 0 < D) (p : FinDist S) (U : S → Operator D)
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h : ∀ b : Fin D, HasRealProjectiveMoment p (fun s => ensembleProjector U (s, b)))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hreal : ρ.transpose = ρ) :
    ((D : ℂ) + 2) • (∑ o : S × Fin D,
      ((ensembleRecordLaw p U hU ρ hρ).prob o : ℂ) • ensembleProjector U o) =
      ρ + ρ + 1 := by
  rw [← ensembleMeasurementMap_rho p U hU hρ, real_measurement_frame hD p U h,
    hreal, hρ.2, one_smul]

/-- The real inverse snapshot for one recorded basis state, as in Eq. (13). -/
noncomputable def realSnapshot (U : S → Operator D) (o : S × Fin D) : Operator D :=
  (((D : ℂ) + 2) / 2) • ensembleProjector U o - (1 / 2 : ℂ) • 1

/-- Averaging the inverse snapshots with their actual Born probabilities reconstructs the state. -/
theorem real_snapshot_unbiased (hD : 0 < D) (p : FinDist S) (U : S → Operator D)
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h : ∀ b : Fin D, HasRealProjectiveMoment p (fun s => ensembleProjector U (s, b)))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hreal : ρ.transpose = ρ) :
    (∑ o : S × Fin D, ((ensembleRecordLaw p U hU ρ hρ).prob o : ℂ) • realSnapshot U o) = ρ := by
  let q := ensembleRecordLaw p U hU ρ hρ
  have hsum : (∑ o, (q.prob o : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, q.sum_one, Complex.ofReal_one]
  have hframe := real_born_frame hD p U hU h ρ hρ hreal
  change ((D : ℂ) + 2) • (∑ o, (q.prob o : ℂ) • ensembleProjector U o) = ρ + ρ + 1 at hframe
  change (∑ o, (q.prob o : ℂ) • realSnapshot U o) = ρ
  simp only [realSnapshot, smul_sub, Finset.sum_sub_distrib]
  rw [show (∑ o, (q.prob o : ℂ) • ((((D : ℂ) + 2) / 2) • ensembleProjector U o))
      = ((1 / 2 : ℂ) * ((D : ℂ) + 2)) • (∑ o, (q.prob o : ℂ) • ensembleProjector U o) from by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        simp only [smul_smul]
        congr 1
        ring,
    show (∑ o, (q.prob o : ℂ) • ((1 / 2 : ℂ) • (1 : Operator D)))
      = (1 / 2 : ℂ) • (1 : Operator D) from by rw [← Finset.sum_smul, hsum, one_smul],
    ← smul_smul, hframe, smul_add, smul_add, add_sub_cancel_right, ← add_smul]
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]

/-- The real measurement map annihilates transpose-antisymmetric operators. -/
theorem real_frame_skew_kernel (hD : 0 < D) (p : FinDist S) (U : S → Operator D)
    (h : ∀ b : Fin D, HasRealProjectiveMoment p (fun s => ensembleProjector U (s, b)))
    (A : Operator D) (hskew : A.transpose = -A) : ensembleMeasurementMap p U A = 0 := by
  have ht := congrArg Matrix.trace hskew
  rw [Matrix.trace_transpose, Matrix.trace_neg] at ht
  have htr : A.trace = 0 := by linear_combination ht / 2
  have hzero := real_measurement_frame hD p U h A
  rw [hskew, add_neg_cancel, htr, zero_smul, add_zero] at hzero
  have hd2 : (D : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : D + 2 ≠ 0)
  exact (smul_eq_zero.mp hzero).resolve_left hd2

end Qatlib.Papers.RealRandMeas25.OrthogonalFrame
