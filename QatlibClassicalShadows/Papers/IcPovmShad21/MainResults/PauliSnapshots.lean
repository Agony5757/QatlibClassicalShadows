/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics

/-!
# Pauli measurements and classical inverse snapshots

Equations (7) and (12) of the
[fixed preprint](https://arxiv.org/pdf/2105.05992v2) [AcharyaSahaSengupta2021] use the physical
Born law on complete Pauli records. Their inverse snapshots are classical matrices; even a
record with positive Born probability can have a negative diagonal snapshot entry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.IcPovmShad21.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped BigOperators ComplexOrder

/-- Pauli-6 records are physical probabilities, and each complex linear observable
is reconstructed in expectation on an arbitrary density operator. -/
def PauliSixMeanSpec : Prop :=
  ∀ (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ),
    (∀ o, 0 ≤ (tensorPauliLaw n ρ hρ).prob o) ∧
    (∑ o, (tensorPauliLaw n ρ hρ).prob o) = 1 ∧
    ∀ A : Operator (2 ^ n),
      (∑ o, ((tensorPauliLaw n ρ hρ).prob o : ℂ) *
        Matrix.trace (A * tensorPauliSnapshot n o)) = Matrix.trace (A * ρ)

/-- The same physical record law normalizes, and its inverse-snapshot trace pairing is
unbiased even for entangled inputs. -/
theorem pauli_six_mean : PauliSixMeanSpec := by
  intro n ρ hρ
  refine ⟨(tensorPauliLaw n ρ hρ).nonneg, (tensorPauliLaw n ρ hρ).sum_one, ?_⟩
  intro A
  have h := congrArg (fun σ => Matrix.trace (A * σ))
    (tensor_pauli_snapshot_reconstructs_entangled_input n ρ hρ)
  simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] using h

/-- Each local score is at most three in absolute value on an active Pauli site and equals
one on an identity site. -/
private theorem local_value_abs_le (w : Option (Fin 3)) (o : Fin 3 × Bool) :
    |tensorPauliLocalValue w o| ≤ (3 : ℝ) ^ (if w.isSome then 1 else 0 : ℕ) := by
  rcases w with _ | a
  · simp [tensorPauliLocalValue]
  · rcases o with ⟨b, s⟩
    by_cases h : b = a <;> cases s <;> norm_num [tensorPauliLocalValue, h]

/-- The source bound `3^k` holds pointwise on any record for a Pauli word of weight `k`. -/
theorem pauli_word_score_abs_le {n : ℕ} (w : Fin n → Option (Fin 3))
    (o : Fin n → Fin 3 × Bool) :
    |tensorPauliValue w o| ≤ (3 : ℝ) ^ tensorPauliWeight w := by
  rw [tensorPauliValue, Finset.abs_prod]
  calc (∏ i, |tensorPauliLocalValue (w i) (o i)|)
      ≤ ∏ i, (3 : ℝ) ^ (if (w i).isSome then 1 else 0 : ℕ) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg (tensorPauliLocalValue (w i) (o i)))
          (fun i _ => local_value_abs_le (w i) (o i))
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, tensorPauliWeight]

/-- Every axis projector has trace one. -/
private theorem trace_axis_projector (a : Fin 3) (b : Bool) :
    Matrix.trace (PauliProjector a b) = 1 := by
  rw [PauliProjector, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, trace_pauliMatrix]
  norm_num [Matrix.trace_one]

/-- The single-axis projectors can themselves be used as physical qubit inputs. -/
theorem axis_projector_is_density (a : Fin 3) (b : Bool) :
    IsDensityOperator (PauliProjector a b) := by
  refine ⟨?_, trace_axis_projector a b⟩
  have h := Matrix.posSemidef_conjTranspose_mul_self (PauliProjector a b)
  rwa [pauliProjector_conjTranspose, pauliProjector_mul_self] at h

/-- On the positive (Z) eigenstate the matching record has actual mass (1/3),
while its inverse snapshot has diagonal entry (-1) on the orthogonal eigenvector. -/
theorem physical_record_negative_snapshot :
    (pauliRecordDist (PauliProjector 2 true) (axis_projector_is_density 2 true)).prob
      (2, true) = 1 / 3 ∧
    PauliShadow true 2 1 1 = -1 := by
  constructor
  · have hprob :
        (pauliRecordDist (PauliProjector 2 true) (axis_projector_is_density 2 true)).prob (2, true) =
          (1 / 3) * (Matrix.trace (PauliProjector 2 true * PauliProjector 2 true)).re :=
      (pauli_record_kraus_and_mass.2 (PauliProjector 2 true) (2, true)).2
    rw [hprob, pauliProjector_mul_self, trace_axis_projector, Complex.one_re, mul_one]
  · have hzero : PauliProjector 2 true 1 1 = 0 := by
      norm_num [PauliProjector, pauliZ, Matrix.smul_apply, Matrix.one_apply]
    rw [PauliShadow, Matrix.sub_apply, Matrix.smul_apply, hzero, smul_zero]
    norm_num [Matrix.one_apply]

/-- The Pauli-4 effect formed by discarding the individual identities of one outcome
per axis. The other outcome of each axis remains a separate record. -/
noncomputable def coarsenedPauliEffect (keep : Fin 3 → Bool) : Operator 2 :=
  ∑ a, (1 / 3 : ℂ) • PauliProjector a (!(keep a))

/-- Pooling the three Born probabilities gives the Born probability for the combined effect. -/
theorem coarsened_pauli_probability (keep : Fin 3 → Bool) (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) :
    (∑ a, (pauliRecordDist ρ hρ).prob (a, !(keep a))) =
      (Matrix.trace (coarsenedPauliEffect keep * ρ)).re := by
  rw [coarsenedPauliEffect, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (pauliRecordDist ρ hρ).prob (a, !(keep a)) =
      (1 / 3) * (Matrix.trace (PauliProjector a (!(keep a)) * ρ)).re :=
    (pauli_record_kraus_and_mass.2 ρ (a, !(keep a))).2
  rw [h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  simp [Complex.mul_re]

/-- The combined Pauli-4 effect contains three projectors with weight one third each.
Its trace is one, whereas the qubit identity has trace two. -/
theorem coarsened_pauli_effect_not_identity (keep : Fin 3 → Bool) :
    Matrix.trace (coarsenedPauliEffect keep) = 1 ∧ coarsenedPauliEffect keep ≠ 1 := by
  have h : Matrix.trace (coarsenedPauliEffect keep) = 1 := by
    rw [coarsenedPauliEffect, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, trace_axis_projector, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨h, ?_⟩
  intro heq
  rw [heq, Matrix.trace_one] at h
  norm_num at h

end Qatlib.Papers.IcPovmShad21.MainResults
