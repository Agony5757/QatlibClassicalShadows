/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ZecsDiag24.RankOneZecs
public import QatlibClassicalShadows.Papers.ZecsDiag24.ZecsEntropy

/-!
# Versioned source statements for the ZECS crosstalk diagnosis

This module records the formalized content of Sec. II B and Sec. II C of
[ZecsDiag24] at its fixed paper locators, as two versioned propositions:

* `RankOneZecsLaw` packages Eq. (7)–(9): the rank-one ZECS reconstruction of a classical
  shadow average is a density operator, renormalizing the leading spectral truncation by its
  trace recovers it, the signed leading spectral term is Frobenius-optimal among real
  multiples of rank-one projectors, the displayed `|λ₁|` candidate is optimal whenever the
  dominant eigenvalue is nonnegative, and the unconditional displayed reading of Eq. (9) is
  refuted by the one-dimensional witness `H = -1`.
* `ZecsEntropyLaw` packages Eq. (10) together with the crosstalk criterion: the ZECS
  entanglement entropy equals the von Neumann entropy of either marginal, and it vanishes
  exactly when the ZECS state is a product state.

The theorems `rank_one_zecs_exact` and `zecs_entropy_exact` establish the entire versioned
propositions from the module proofs.
-/

public section

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Papers.ZecsDiag24.RankOneZecs
open Qatlib.Papers.ZecsDiag24.ZecsEntropy

namespace Qatlib.Papers.ZecsDiag24.SourceStatements

open scoped ComplexOrder in
/-- Eq. (7)–(9) of Sec. II B as a versioned proposition: for every Hermitian shadow average
with a dominant spectral pair, the ZECS reconstruction is a positive semidefinite unit-trace
density operator whose trace-renormalized leading truncation equals it, the signed leading
spectral term minimizes the Frobenius distance among real multiples of rank-one projectors,
the paper's displayed `|λ₁|` truncation is optimal whenever the dominant eigenvalue is
nonnegative, and the unconditional displayed form of Eq. (9) is false. -/
def RankOneZecsLaw : Prop :=
  (∀ {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ), H.IsHermitian →
      ∀ (p : DominantSpectralPair H),
      (zecsState H p).PosSemidef ∧ Matrix.trace (zecsState H p) = 1 ∧
        (p.val ≠ 0 →
          (Matrix.trace (zecsTruncation H p))⁻¹ • zecsTruncation H p = zecsState H p)) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ), H.IsHermitian →
      ∀ (p : DominantSpectralPair H) (c : ℝ) (φ : QState I), Normalized φ →
      Real.sqrt (frobeniusSq (H - ((p.val : ℝ) : ℂ) • zecsState H p))
        ≤ Real.sqrt (frobeniusSq (H - ((c : ℝ) : ℂ) • outerProduct φ))) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ), H.IsHermitian →
      ∀ (p : DominantSpectralPair H), 0 ≤ p.val →
      ∀ (c : ℝ) (φ : QState I), Normalized φ →
      Real.sqrt (frobeniusSq (H - ((|p.val| : ℝ) : ℂ) • zecsState H p))
        ≤ Real.sqrt (frobeniusSq (H - ((c : ℝ) : ℂ) • outerProduct φ))) ∧
  ¬ (∀ (J : Type) [Fintype J] [DecidableEq J] (H : Matrix J J ℂ), H.IsHermitian →
      ∀ (p : DominantSpectralPair H) (c : ℝ) (φ : QState J), Normalized φ →
      Real.sqrt (frobeniusSq (H - ((|p.val| : ℝ) : ℂ) • zecsState H p))
        ≤ Real.sqrt (frobeniusSq (H - ((c : ℝ) : ℂ) • outerProduct φ)))

/-- The module proofs of `RankOneZecs` establish the entire versioned proposition, including
the refutation of the unconditional displayed form of Eq. (9). -/
theorem rank_one_zecs_exact : RankOneZecsLaw :=
  ⟨fun H _hH p =>
      ⟨zecs_posSemidef H p, zecs_trace H p,
        fun hne => zecs_eq_normalized_truncation H p hne⟩,
    fun _H hH p c φ hφ => mirsky_rank_one hH p c φ hφ,
    fun _H hH p hnn c φ hφ => zecs_eckart_young_of_nonneg hH p hnn c φ hφ,
    zecs_paper_eq9_unconditional_false⟩

/-- Eq. (10) of Sec. II C together with the zero-entropy crosstalk criterion as a versioned
proposition: for the dominant eigenvector of every shadow average on a bipartite index, the
entanglement entropy equals the von Neumann entropy of either reduced state, and it is zero
exactly when the state is a tensor product of normalized single-subsystem states. -/
def ZecsEntropyLaw : Prop :=
  ∀ (D E : ℕ) (H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (p : DominantSpectralPair H),
    entropy p.vec p.hnorm =
      Sᵥₙ (MState.pure (normalizedStateEquivKet _ ⟨p.vec, p.hnorm⟩)).traceLeft ∧
    (entropy p.vec p.hnorm = 0 ↔
      ∃ a b, Normalized a ∧ Normalized b ∧ p.vec = TensorState a b)

/-- The module proofs of `ZecsEntropy` establish the entire versioned proposition. -/
theorem zecs_entropy_exact : ZecsEntropyLaw :=
  fun _ _ H p => ⟨zecs_entropy_marginals_eq H p, zecs_entropy_zero_iff_product H p⟩

end Qatlib.Papers.ZecsDiag24.SourceStatements
