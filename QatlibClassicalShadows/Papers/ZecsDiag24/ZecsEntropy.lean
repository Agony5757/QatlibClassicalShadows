/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ZecsDiag24.RankOneZecs
public import Qatlib.Concepts.Information.States.UnbiasedBases.ThreeBasis.EntanglementEntropy

/-!
# Entanglement-entropy crosstalk criterion for the ZECS reconstruction

Section II C of [ZecsDiag24] quantifies crosstalk between two subsystems by the
entanglement entropy of the reconstructed state. Eq. (10) states that for the ZECS output the
entanglement entropy equals the von Neumann entropy of either reduced state,
`Sab = -ρa log ρa = -ρb log ρb`, and the text below Eq. (10) reads: "When subsystems a and b
are disentangled, i.e., ρ = ρa ⊗ ρb, Sab = 0". This module proves both statements for the
ZECS reconstruction `ρzecs = |ψ₁⟩⟨ψ₁|` of Eq. (8), whose dominant eigenvector `ψ₁` is carried
by `DominantSpectralPair`:

* `zecs_entropy_marginals_eq` is Eq. (10): the entropy of the ZECS state equals the von
  Neumann entropy of both of its marginals.
* `entropy_eq_zero_iff_product` is the exact zero-entropy characterization: the entanglement
  entropy of a normalized bipartite pure state vanishes if and only if the state is a tensor
  product of normalized single-subsystem states. This strengthens the paper's one-directional
  reading in the direction needed for the crosstalk diagnostic (entropy deviating from zero
  certifies correlations), and conversely an uncorrelated ZECS reconstruction has entropy
  zero.
* `zecs_entropy_zero_iff_product` specializes the criterion to the ZECS dominant eigenvector.

The paper's displayed claim "ρ = ρa ⊗ ρb ⟹ Sab = 0" is stated for general ρ in the prose but
is used only for the pure ZECS state; for a general mixed state a separable ρ need not have
Sab = 0. The formalization keeps the statement in the pure-state setting, which is the
setting the paper's experiment occupies, and `entropy_eq_zero_iff_product` is the honest
iff form of the criterion there.

## Main statements

* `zecs_entropy_marginals_eq`: Eq. (10) for the ZECS state.
* `entropy_eq_zero_iff_product`: zero entropy iff product state, for normalized pure states.
* `zecs_entropy_zero_iff_product`: the criterion specialized to the ZECS state.

## References

* [Montañez-Barrera et al., 2024][ZecsDiag24]
-/

public section

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Papers.ZecsDiag24.RankOneZecs

open scoped BigOperators

namespace Qatlib.Papers.ZecsDiag24.ZecsEntropy

variable {D E : ℕ}

/-- Eq. (10) for the ZECS state: the entanglement entropy of the dominant eigenvector of the
shadow average equals the von Neumann entropy of either of its reduced states. -/
theorem zecs_entropy_marginals_eq (H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (p : DominantSpectralPair H) :
    entropy p.vec p.hnorm =
      Sᵥₙ (MState.pure (normalizedStateEquivKet _ ⟨p.vec, p.hnorm⟩)).traceLeft :=
  entropy_eq_complement p.vec p.hnorm

/-- A probability whose one-event entropy vanishes is zero or one. -/
private theorem prob_eq_zero_or_one {p : Prob} (h : H₁ p = 0) : p = 0 ∨ p = 1 := by
  have hv : 0 ≤ (p : ℝ) := p.2.1
  have hnl : Real.negMulLog (p : ℝ) = 0 := h
  rw [Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero] at hnl
  rcases hnl with hz | hl
  · exact Or.inl (Subtype.ext hz)
  · rw [Real.log_eq_zero] at hl
    rcases hl with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
    · exact absurd h (by linarith)

/-- A mixed state with vanishing von Neumann entropy has an eigenvalue one, i.e. its spectral
distribution is a point mass. -/
private theorem spectrum_exists_one_of_Sᵥₙ_eq_zero {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (h : Sᵥₙ ρ = 0) : ∃ i, ρ.spectrum i = 1 := by
  have hsum : ∑ i, H₁ (ρ.spectrum i) = 0 := h
  have hzero : ∀ i, H₁ (ρ.spectrum i) = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => H₁_nonneg (ρ.spectrum i)).mp hsum i
      (Finset.mem_univ i)
  have h01 : ∀ i, ρ.spectrum i = 0 ∨ ρ.spectrum i = 1 :=
    fun i => prob_eq_zero_or_one (hzero i)
  by_contra hcon
  push Not at hcon
  have h0' : ∀ i, ρ.spectrum i = 0 := fun i => (h01 i).resolve_right (hcon i)
  have h0r : ∀ i, (ρ.spectrum i : ℝ) = 0 := fun i => by rw [h0' i]; rfl
  have hnorm : ∑ i, (ρ.spectrum i : ℝ) = 1 := ProbDistribution.normalized ρ.spectrum
  rw [Finset.sum_eq_zero fun i _ => h0r i] at hnorm
  exact absurd hnorm zero_ne_one

/-- The crosstalk criterion of Sec. II C in iff form: the entanglement entropy of a normalized
bipartite pure state is zero exactly when the state is a tensor product of normalized
single-subsystem states. The forward direction is the paper's "Sab = 0 when a and b are
disentangled"; the backward direction says that a vanishing entropy certifies the absence of
correlations between the subsystems. -/
theorem entropy_eq_zero_iff_product (ψ : QState (Fin D × Fin E)) (hψ : Normalized ψ) :
    entropy ψ hψ = 0 ↔ ∃ a b, Normalized a ∧ Normalized b ∧ ψ = TensorState a b := by
  constructor
  · intro h0
    rw [entropy_eq_complement] at h0
    obtain ⟨i, hi⟩ := spectrum_exists_one_of_Sᵥₙ_eq_zero _ h0
    obtain ⟨ψ₁, hψ₁⟩ :=
      MState.pure_of_constant_spectrum _ ⟨i, ProbDistribution.constant_of_exists_one hi⟩
    have hsep : (MState.pure (normalizedStateEquivKet _ ⟨ψ, hψ⟩)).IsSeparable :=
      (MState.pure_separable_iff_traceLeft_pure _).mpr ⟨ψ₁, hψ₁.symm⟩
    obtain ⟨ξ, φ, hξφ⟩ := MState.pure_separable_imp_IsProd _ hsep
    refine ⟨ξ.vec, φ.vec, ξ.normalized', φ.normalized', ?_⟩
    funext q
    have h1 : ψ q = (normalizedStateEquivKet (Fin D × Fin E) ⟨ψ, hψ⟩) q := rfl
    rw [h1, hξφ]
    rfl
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact entropy_product a b ha hb

/-- The crosstalk criterion of Sec. II C specialized to the ZECS reconstruction: the
entanglement entropy of the dominant eigenvector `ψ₁` of the shadow average vanishes exactly
when `ψ₁` is a product state, i.e. when the reconstructed ZECS density operator factorizes as
`ρzecs = ρa ⊗ ρb`. -/
theorem zecs_entropy_zero_iff_product (H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (p : DominantSpectralPair H) :
    entropy p.vec p.hnorm = 0 ↔
      ∃ a b, Normalized a ∧ Normalized b ∧ p.vec = TensorState a b :=
  entropy_eq_zero_iff_product p.vec p.hnorm

end Qatlib.Papers.ZecsDiag24.ZecsEntropy
