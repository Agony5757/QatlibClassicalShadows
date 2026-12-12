module

import QatlibClassicalShadows.Papers.MinCliffMUB24.CubicField
import QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel
import QatlibClassicalShadows.Papers.MinCliffMUB24.OffDiagonalAndBiased
import QatlibClassicalShadows.Papers.MinCliffMUB24.StabilizerAndAlgorithm
import Mathlib.Tactic.NormNum

open scoped Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MinCliffMUB24.SettingMinimum
open Qatlib.Papers.MUBShadowWC23.UniformChannel
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
open QatlibClassicalShadows.Papers.MinCliffMUB24.CubicField
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
open QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
open QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.OffDiagonalAndBiased
open QatlibClassicalShadows.Papers.MinCliffMUB24.StabilizerAndAlgorithm

private noncomputable local instance : Fintype BinaryCubic :=
  Fintype.ofEquiv (Fin 3 → ZMod 2) cubicBasis.equivFun.symm.toEquiv

-- Lemma 1, Proposition 1, Observation 2, Proposition 2, and unified 2^n + 1 sampler.
example (ρ : Matrix (Word 3) (Word 3) ℂ) :
    let chan := (1 / ((2 : ℂ) ^ 3 + 1)) •
      ∑ s : Option BinaryCubic, dephasingChannel (fieldCliffordSetting cubicBasis 0 s).unitary ρ
    chan = (1 / ((2 : ℂ) ^ 3 + 1)) • (ρ + ρ.trace • (1 : Matrix (Word 3) (Word 3) ℂ)) ∧
      ((2 : ℂ) ^ 3 + 1) • chan - chan.trace • (1 : Matrix (Word 3) (Word 3) ℂ) = ρ :=
  fieldClifford_uniform_channel cubicBasis 0 ρ

example {Setting : Type} [DecidableEq Setting] (E : Finset Setting) (hE : E.Nonempty)
    (U : Setting → CliffordSetting 3)
    (hchan : ∀ ρ : Matrix (Word 3) (Word 3) ℂ,
      ((1 / (E.card : ℂ)) • ∑ s ∈ E, dephasingChannel (U s).unitary ρ) =
        ((1 / ((2 : ℂ) ^ 3 + 1)) • (ρ + ρ.trace • (1 : Matrix (Word 3) (Word 3) ℂ)))) :
    9 ≤ E.card := by
  have h := (minimal_clifford_cardinality_lower_bound (by norm_num : 0 < 3) E hE U hchan).2
  simpa using h

example : (uniformSettingDist cubicBasis).prob none = 1 / 9 ∧
    (∑ v : BinaryCubic, (uniformSettingDist cubicBasis).prob (some v)) = 8 / 9 := by
  have h := uniformSettingDist_branches cubicBasis
  norm_num at h
  exact h

-- Theorem 2 Eq. (16) and 3-qubit GHZ fidelity off-diagonal variance ≤ 9/8.
example (state : Operator 8) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame cubicBasis 0) state x) :
    (bornLaw (fieldFrame cubicBasis 0) state htrace hborn).variance
        (fun x => 9 * overlap (fieldFrame cubicBasis 0)
          (offDiagPart (fieldMubVectors cubicBasis 0) 0 (ghzOp 3)) x) ≤ 9 / 8 := by
  have h := (ghz_l1Coherence_eq_one (by norm_num : 1 ≤ 3) cubicBasis 0).2 state htrace hborn
  norm_num at h
  exact h

-- Theorem 3 Eq. (21): optimal biased-MCM variance ≤ (∑ B_U)² ≤ D(O₀)².
example (O : Matrix (Word 3) (Word 3) ℂ) (hO : Oᴴ = O)
    (state : Operator 8) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame cubicBasis 0) state x)
    (hpos : 0 < totalBasisBound (fieldFrame cubicBasis 0) (by norm_num)
      (centeredOp 8 (O.submatrix (words 3) (words 3)))) :
    (biasedLaw (fieldFrame cubicBasis 0) state htrace hborn
        (optBasisDist (fieldFrame cubicBasis 0) (by norm_num)
          (centeredOp 8 (O.submatrix (words 3) (words 3))) hpos)).variance
      (biasedScore (fieldFrame cubicBasis 0) (O.submatrix (words 3) (words 3))
        (optBasisDist (fieldFrame cubicBasis 0) (by norm_num)
          (centeredOp 8 (O.submatrix (words 3) (words 3))) hpos)) ≤
      (stabNorm (O - (O.trace / (2 : ℂ) ^ 3) • (1 : Matrix (Word 3) (Word 3) ℂ))) ^ 2 :=
  (biased_opt_variance_le_stabNorm cubicBasis 0 O hO state htrace hborn hpos).1.trans
    (biased_opt_variance_le_stabNorm cubicBasis 0 O hO state htrace hborn hpos).2

-- Lemma 2 & Proposition 4: stabilizer sum = 2, variance ≤ (7/8)² ≤ 1, self-variance = 0,
-- and Appendix D.5 stabilizer pushforward = exact optimal p_U.
example (V : CliffordSetting 3) :
    (∑ s : Option BinaryCubic, (Finset.univ.sup' Finset.univ_nonempty
      (stabOverlap V (fieldCliffordSetting cubicBasis 0 s)))) = 2 :=
  (stabilizer_max_overlap_sum_eq_two cubicBasis 0 V).1

example (V : CliffordSetting 3) (state : Operator 8) (hstate : stateᴴ = state)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap (fieldFrame cubicBasis 0) state x) :
    let p := optBasisDist (fieldFrame cubicBasis 0) (by norm_num) (centeredOp 8 (stabOp V))
      (stabilizer_total_basisBound_pos (by norm_num : 1 ≤ 3) cubicBasis 0 V)
    (biasedLaw (fieldFrame cubicBasis 0) state htrace hborn p).variance
        (biasedScore (fieldFrame cubicBasis 0) (stabOp V) p) ≤ 1 :=
  (prop4_stabilizer_variance_le (by norm_num : 1 ≤ 3) cubicBasis 0 V state hstate htrace hborn).2.2

example (V : CliffordSetting 3) :
    let p := optBasisDist (fieldFrame cubicBasis 0) (by norm_num) (centeredOp 8 (stabOp V))
      (stabilizer_total_basisBound_pos (by norm_num : 1 ≤ 3) cubicBasis 0 V)
    let law := biasedLaw (fieldFrame cubicBasis 0) (stabOp V) (stabOp_trace V)
      (stabOp_born_nonneg cubicBasis 0 V) p
    law.variance (biasedScore (fieldFrame cubicBasis 0) (stabOp V) p) = 0 :=
  (prop4_stabilizer_self_variance_zero (by norm_num : 1 ≤ 3) cubicBasis 0 V).2

-- Appendix D.5 Algorithm 2 Eq. (D22) linear system, Pauli-list variance ≤ D(O₀)², and cost bounds.
example (x z : Word 3) (hx : x ≠ 0) :
    let v := Classical.choose (unique_setting cubicBasis 0 x z hx)
    findSetting cubicBasis 0 x z = some v ∧
    Function.Bijective (linearSystemMatrix cubicBasis alpha 0 x).mulVec ∧
    (linearSystemMatrix cubicBasis alpha 0 x).mulVec (cubicBasis.equivFun v) = z :=
  findSetting_linear_eq cubicBasis alpha
    (fun i => by rw [cubicBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl)
    0 x z hx

example {L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word 3) (hP : ∀ l, (xP l, zP l) ≠ (0, 0))
    (hinj : Function.Injective (fun l : Fin L => (xP l, zP l)))
    (hpos : 0 < pauliL1Norm α) (state : Operator 8) (hstate : stateᴴ = state)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap (fieldFrame cubicBasis 0) state x) :
    let p := pauliListDist cubicBasis 0 α xP zP hpos
    (biasedLaw (fieldFrame cubicBasis 0) state htrace hborn p).variance
        (biasedScore (fieldFrame cubicBasis 0) (pauliComboOp α xP zP) p) ≤
      (stabNorm (pauliCombo α xP zP)) ^ 2 :=
  pauliList_biased_variance_le_stabNorm cubicBasis 0 α xP zP hP hinj hpos state hstate htrace hborn

example (n L : ℕ) (hn : 1 ≤ n) :
    nonZMaskOps n ≤ 2 * n ^ 2 ∧
    pauliListPreprocOps n L ≤ 3 * L * n ^ 3 ∧
    stabilizerSampleOps n ≤ 5 * n ^ 3 :=
  ⟨nonZMaskOps_le n, pauliListPreprocOps_le hn, stabilizerSampleOps_le hn⟩
