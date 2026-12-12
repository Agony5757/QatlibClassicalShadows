module

import QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder Kronecker
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
open QatlibClassicalShadows.Papers.BrickShad23.ComparisonThresholds
open QatlibClassicalShadows.Papers.BrickShad23.VarianceAndCopies
open QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance

namespace BrickVarianceConsumer

-- Appendix D Eq. (77) & (79): open-boundary two-sided bounds on m = 6 qubits (k = 1).
example :
    (3 / 10 : ℝ) * 2 ^ 6 < (openFactor 1)⁻¹ ∧
      (openFactor 1)⁻¹ < (3 / 5 : ℝ) * (21 / 10 : ℝ) ^ 6 ∧
      (openFactor 1)⁻¹ ≤ (11 / 5 : ℝ) * (22 / 5 : ℝ) ^ 2 :=
  open_inverse_bounds 1

-- §4 full-support advantage, ≥ 10× advantage for n ≥ 8, exact n = 20 ratio, and half-support
-- Local Clifford advantage.
example :
    (periodicFactor 3)⁻¹ * 10 < (3 : ℝ) ^ 8 ∧
      (7 / 10000 : ℝ) < (periodicFactor 9)⁻¹ / (3 : ℝ) ^ 20 ∧
      (periodicFactor 9)⁻¹ / (3 : ℝ) ^ 20 < (8 / 10000 : ℝ) ∧
      (3 : ℝ) ^ 4 < (periodicFactor 3)⁻¹ ∧
      (3 : ℝ) ^ 4 < (openFactor 2)⁻¹ := by
  have hh := half_support_lc_lt_bw 3
  refine ⟨by simpa using full_support_order_of_magnitude_ge8 3 (by decide),
    full_support_n20_ratio.1, full_support_n20_ratio.2,
    ?_, ?_⟩
  · exact lt_of_lt_of_le (lt_trans hh.1 hh.2.1) hh.2.2
  · simpa using half_support_lc_lt_open 2

-- §4 Eq. (40) / Appendix D Eq. (81)–(82) single-block and general thresholds plus Fig. 6 (n = 18).
example {k : ℕ} (v : PauliWord (2 * (k + 1)))
    (hw : (4 / 5 : ℝ) * ((periodicPart (periodicSupportBits v)).length : ℝ) +
      (7 / 5 : ℝ) * (((periodicSupportBits v).count true : ℕ) : ℝ) ≤ (pauliWeight v : ℝ)) :
    (periodicFactor 4)⁻¹ < (3 : ℝ) ^ 7 ∧
      (openFactor 3)⁻¹ < (3 : ℝ) ^ 7 ∧
      ((chainMatrix (periodicSupportBits v)).trace)⁻¹ ≤ (3 : ℝ) ^ (pauliWeight v) ∧
      (57898 : ℝ) < (openRunProduct [true, true, false, true, true, true, false, true, false])⁻¹ ∧
      (openRunProduct [true, true, false, true, true, true, false, true, false])⁻¹ ≤ (3 : ℝ) ^ 11 := by
  refine ⟨single_block_threshold_periodic_eq81 4 7 (by norm_num),
    single_block_threshold_open 3 7 (by norm_num),
    general_threshold_periodic_eq40 v hw,
    fig6_n18_comparison.2.2.1,
    fig6_n18_comparison.2.2.2.2.2.1⟩

-- §2.2 / §3.2 Proposition 2 & Erratum e002: exact 1-qubit Local Clifford and 2-qubit periodic
-- brickwork counterexamples (state-independent raw 2nd moment vs. state-dependent centered variance).
example {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) (hinvV : PauliBrickInvariant ν V) :
    IsQubit3Design (localCliffordDist 1) localCliffordOp ∧
      (let v : PauliWord 1 := wordZ0 1
       let lam : ℝ := (1 / 3 : ℝ) ^ pauliWeight v
       let lawMix := snapshotLaw (localCliffordDist 1) localCliffordOp localCliffordOp_unitary
         (maxMixedState 1) (maxMixedState_posSemidef 1) (maxMixedState_trace 1)
       let lawZero := snapshotLaw (localCliffordDist 1) localCliffordOp localCliffordOp_unitary
         (zeroCompState 1) (zeroCompState_posSemidef 1) (zeroCompState_trace 1)
       lawMix.expect (fun gx => (pauliScore localCliffordOp v lam gx) ^ 2) = 3 ∧
         lawMix.variance (pauliScore localCliffordOp v lam) = 3 ∧
         lawZero.variance (pauliScore localCliffordOp v lam) = 2) ∧
      (let v : PauliWord 2 := wordZ0 2
       let lam : ℝ := (chainMatrix (periodicSupportBits (k := 0) v)).trace
       let lawMix := snapshotLaw (periodicBrickDist 0 μ ν) (periodicBrickOp U V)
         (periodicBrickOp_unitary U V h2U.1 h2V.1)
         (maxMixedState 2) (maxMixedState_posSemidef 2) (maxMixedState_trace 2)
       let lawZero := snapshotLaw (periodicBrickDist 0 μ ν) (periodicBrickOp U V)
         (periodicBrickOp_unitary U V h2U.1 h2V.1)
         (zeroCompState 2) (zeroCompState_posSemidef 2) (zeroCompState_trace 2)
       lawMix.variance (pauliScore (periodicBrickOp U V) v lam) = 5 ∧
         lawZero.variance (pauliScore (periodicBrickOp U V) v lam) = 4) := by
  have hlc := localClifford_n1_variance_erratum
  have hbw := periodicBrick_n2_variance_erratum μ U h2U ν V h2V hinvV
  exact ⟨localClifford1_isQubit3Design,
    ⟨hlc.1, hlc.2.2.1, hlc.2.2.2.1⟩,
    ⟨hbw.2.2.2.1, hbw.2.2.2.2.1⟩⟩

-- Appendix C Lemma 8 Eq. (66) (d = 4 brick specialization), Eq. (64) Pauli flip expansion,
-- and Lemma 7 Eq. (60) for arbitrary 1-qubit unitary 3-designs.
example (v : PauliWord 1) (hv : v ≠ pauliId 1) :
    partialTrace3 (sym3Proj Brick) =
        (1 : Matrix (Brick × Brick) (Brick × Brick) ℂ) + swapOp Brick ∧
      swapOp (QubitWord 1) =
        ((1 / (2 : ℂ) ^ 1)) • ∑ w : PauliWord 1, pauliOp w ⊗ₖ pauliOp w ∧
      twirl3 (localCliffordDist 1) localCliffordOp (kron3 (pauliOp v) (pauliOp v) (pauliOp v)) = 0 := by
  refine ⟨partialTrace3_sym3Proj_brick, swapOp_eq_pauli_sum 1, ?_⟩
  rw [lemma7_pauli_twirl3 (by decide) (localCliffordDist 1) localCliffordOp
    localClifford1_isQubit3Design v v]
  simp [hv]

-- Appendix C Proposition 9 (Eqs. (67)–(72)): 3-design-only Layer-1 P_sym³ partial trace,
-- state-independent raw second moment, centered variance bound, and shared median-of-means copies.
example {k : ℕ} {G H Z : Type}
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (μ : FinDist G) (U : G → Op) (h3U : IsBrick3Design μ U)
    (ν : FinDist H) (V : H → Op) (h3V : IsBrick3Design ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (vs : Z → PauliWord (2 * (k + 1))) (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hvMax : ∀ z, ((chainMatrix (periodicSupportBits (vs z))).trace)⁻¹ ≤ vMax) :
    partialTrace3 (∑ x : QubitWord (2 * (k + 1)),
        twirl3 (prodDist (k + 1) μ) (fun g => (unshiftedLayer U g)ᴴ)
          (kron3 (basisProj x) (basisProj x) (basisProj x))) =
      Matrix.of (fun r c => ∏ i : Fin (k + 1),
        ((1 / 5 : ℂ) • ((1 : Matrix (Brick × Brick) (Brick × Brick) ℂ) + swapOp Brick))
          (wordToBricks3 (unshiftedIdx k) r.1 i, wordToBricks3 (unshiftedIdx k) r.2 i)
          (wordToBricks3 (unshiftedIdx k) c.1 i, wordToBricks3 (unshiftedIdx k) c.2 i)) ∧
    (∀ z,
      let lam := (chainMatrix (periodicSupportBits (vs z))).trace
      let law := snapshotLaw (periodicBrickDist k μ ν) (periodicBrickOp U V)
        (periodicBrickOp_unitary U V h3U.is2Design.1 h3V.is2Design.1) ρ hρ ht
      law.variance (pauliScore (periodicBrickOp U V) (vs z) lam) ≤ lam⁻¹) ∧
    (let m := medianBlockSize vMax ε
     let r := medianHalfWidth (Fintype.card Z) δ
     (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian
          (fun gx => pauliScore (periodicBrickOp U V) (vs z)
            ((chainMatrix (periodicSupportBits (vs z))).trace) gx)
          r m record - ((pauliOp (vs z) * ρ).trace).re|),
        (sharedShotLaw
          (snapshotLaw (periodicBrickDist k μ ν) (periodicBrickOp U V)
            (periodicBrickOp_unitary U V h3U.is2Design.1 h3V.is2Design.1) ρ hρ ht)
          r m).prob record) ≤ δ) :=
  ⟨periodicBrick_prop9_sym3_partialTrace μ U h3U,
    fun z => (periodicBrick_prop9_variance μ U h3U ν V h3V ρ hρ ht (vs z)).2.2,
    periodicBrick_prop9_median_confidence μ U h3U ν V h3V ρ hρ ht vs vMax ε δ hε hδ hvMax⟩

-- Open brickwork Prop. 2 variance (all Pauli words, active or idle endpoints) + Chebyshev &
-- median budget comparison under Eq. (40) + total depth-2 two-qubit gate ledger.
example {k : ℕ} {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (hinvU : PauliBrickInvariant μ U) (hinvV : PauliBrickInvariant ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord (2 * (k + 1)))
    (hw : (4 / 5 : ℝ) * ((periodicPart (periodicSupportBits v)).length : ℝ) +
      (7 / 5 : ℝ) * (((periodicSupportBits v).count true : ℕ) : ℝ) ≤ (pauliWeight v : ℝ))
    (L : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (let la := decide (v 0 ≠ pauliId1)
     let ra := decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1)
     let lam := openChainVal la ra (openSupportBits v)
     let law := snapshotLaw (openBrickDist k μ ν) (openBrickOp U V)
       (openBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht
     law.variance (pauliScore (openBrickOp U V) v lam) ≤ lam⁻¹) ∧
    chebyshevCopies ((chainMatrix (periodicSupportBits v)).trace) ε δ ≤
      chebyshevCopies ((1 / 3 : ℝ) ^ pauliWeight v) ε δ ∧
    sharedSnapshotBudget L ((chainMatrix (periodicSupportBits v)).trace)⁻¹ ε δ ≤
      sharedSnapshotBudget L ((3 : ℝ) ^ pauliWeight v) ε δ ∧
    periodicTotalGates k L ((chainMatrix (periodicSupportBits v)).trace)⁻¹ ε δ =
      (2 * medianHalfWidth L δ + 1) *
        medianBlockSize ((chainMatrix (periodicSupportBits v)).trace)⁻¹ ε * (2 * (k + 1)) ∧
    openTotalGates k L (openRunProduct (openSupportBits v))⁻¹ ε δ =
      (2 * medianHalfWidth L δ + 1) *
        medianBlockSize (openRunProduct (openSupportBits v))⁻¹ ε * (2 * k + 1) :=
  ⟨(openBrick_variance_eq μ U h2U hinvU ν V h2V hinvV ρ hρ ht v).2.2,
    chebyshevCopies_periodicBrick_le_localClifford v hw ε δ (by positivity),
    sharedSnapshotBudget_periodicBrick_le_localClifford v hw L ε δ,
    periodicTotalGates_eq k L _ ε δ,
    openTotalGates_eq k L _ ε δ⟩

end BrickVarianceConsumer
