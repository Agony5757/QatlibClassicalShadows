/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

/-!
# Zero-entropy rank-one reconstruction of a classical-shadow average

Section II B of [ZecsDiag24] averages Pauli-basis shadow snapshots into a Hermitian
operator `ρcs` which is generally not positive semidefinite. The ZECS step keeps only the
dominant spectral direction `ψ₁` of `ρcs` (the eigenvector of the eigenvalue `λ₁` of largest
absolute value, i.e. of the largest singular value) and outputs the rank-one operator
`ρzecs = |ψ₁⟩⟨ψ₁|` of Eq. (8), renormalizing the leading spectral truncation
`A₁ = |λ₁| • ρzecs` by its trace. This module models that step for a Hermitian matrix on an
arbitrary finite index type and proves:

* the ZECS output is positive semidefinite with unit trace, so it is a valid density
  operator (the paper's "positive semidefinite and unit-trace conditions");
* the renormalization identity `ρzecs = A₁ / Tr A₁` of Sec. II B;
* the Eckart-Young-Mirsky rank-one optimality of Eq. (9) in the Schatten-2 (Frobenius) norm:
  the signed leading term `λ₁ • ρzecs` is closest to `ρcs` among all Hermitian rank-one
  approximants, represented exactly as real multiples of rank-one projectors
  `c • |φ⟩⟨φ|`, and the paper's displayed candidate `|λ₁| • ρzecs` is optimal whenever the
  dominant eigenvalue is nonnegative;
* a one-dimensional witness showing that the unconditional reading of Eq. (9) fails when
  the dominant eigenvalue is negative, so a sign hypothesis is genuinely needed.

The approximant class `c • |φ⟩⟨φ|` consists of Hermitian operators of rank at most one.
The converse inclusion — that every Hermitian operator of rank at most one is a real
multiple of a rank-one projector — is not reproved here, so the optimality statements
quantify over the displayed class, and the one-dimensional refutation below is witnessed
by a competitor of the displayed class.

## Main statements

* `zecs_density_conditions`: the Eq. (8) output is positive semidefinite with trace one.
* `zecs_eq_normalized_truncation`: the `A₁ / Tr A₁` renormalization identity.
* `mirsky_rank_one`: signed Eckart-Young-Mirsky optimality, Eq. (9) with the sign resolved.
* `zecs_eckart_young_of_nonneg`: Eq. (9) as displayed, under `0 ≤ λ₁`.
* `zecs_paper_eq9_unconditional_false`: the unconditional Eq. (9) is refuted.

## References

* [Montañez-Barrera et al., 2024][ZecsDiag24]
-/

public section

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

open scoped BigOperators Matrix

namespace Qatlib.Papers.ZecsDiag24.RankOneZecs

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The real Rayleigh quotient of a matrix on a state vector. -/
noncomputable def rayleigh (H : Matrix I I ℂ) (x : QState I) : ℝ := (Inner x (H *ᵥ x)).re

/-- The squared Frobenius (Schatten-2) norm of a finite complex matrix. -/
def frobeniusSq (A : Matrix I I ℂ) : ℝ := (Matrix.trace (A.conjTranspose * A)).re

omit [DecidableEq I] in
/-- Definitional unfolding of the Qatlib inner product on state vectors. -/
private theorem inner_def' (ψ φ : QState I) :
    Inner ψ φ = star ψ ⬝ᵥ φ := rfl

/-- The product of a complex number with its conjugate, in ring-endomorphism form, is its
squared norm. -/
private theorem self_norm_cast (x : ℂ) : x * starRingEnd ℂ x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- A dominant spectral pair of a matrix: a unit eigenvector `vec` with real eigenvalue
`val` whose absolute value dominates every Rayleigh quotient of a unit vector. For a
Hermitian shadow average this is the leading singular direction selected by the ZECS step
of Sec. II B, i.e. the eigenvector of the eigenvalue of largest absolute value. -/
structure DominantSpectralPair (H : Matrix I I ℂ) where
  /-- The dominant eigenvector `ψ₁` of the shadow average. -/
  vec : QState I
  /-- The dominant eigenvector is normalized. -/
  hnorm : Normalized vec
  /-- The real dominant eigenvalue `λ₁`. -/
  val : ℝ
  /-- The eigenpair equation `ρcs |ψ₁⟩ = λ₁ |ψ₁⟩`. -/
  heig : H *ᵥ vec = (val : ℂ) • vec
  /-- Every unit vector has Rayleigh quotient dominated by `|λ₁|` in absolute value. -/
  hdom : ∀ x : QState I, Normalized x → |rayleigh H x| ≤ |val|

/-- Eq. (8): the ZECS reconstruction is the rank-one projector onto the dominant
eigenvector of the shadow average. -/
noncomputable def zecsState (H : Matrix I I ℂ) (p : DominantSpectralPair H) :
    Matrix I I ℂ :=
  outerProduct p.vec

/-- The leading rank-one spectral truncation `A₁ = V Σ₁ V† = |λ₁| • ρzecs` of Eq. (9). -/
noncomputable def zecsTruncation (H : Matrix I I ℂ) (p : DominantSpectralPair H) :
    Matrix I I ℂ :=
  ((|p.val| : ℝ) : ℂ) • zecsState H p

omit [DecidableEq I] in
/-- The inner product of a vector with itself is the real sum of its squared amplitudes. -/
theorem inner_self (ψ : QState I) :
    Inner ψ ψ = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_def', dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (star ψ) i = starRingEnd ℂ (ψ i) from rfl, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

omit [DecidableEq I] in
/-- The Rayleigh quotient of a Hermitian matrix on any vector is real. -/
theorem rayleigh_real {H : Matrix I I ℂ} (hH : H.IsHermitian) (x : QState I) :
    (Inner x (H *ᵥ x)).im = 0 := by
  have hconj : (starRingEnd ℂ) (Inner x (H *ᵥ x)) = Inner x (H *ᵥ x) := by
    rw [inner_def',
      show (starRingEnd ℂ) (star x ⬝ᵥ (H *ᵥ x)) = star (star x ⬝ᵥ (H *ᵥ x)) from rfl,
      ← Matrix.star_dotProduct_star, Matrix.star_mulVec, hH.eq, star_star,
      ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp hconj

omit [DecidableEq I] in
/-- The trace of a matrix times a rank-one projector is the projector's Rayleigh quotient. -/
theorem trace_mul_outerProduct (H : Matrix I I ℂ) (φ : QState I) :
    Matrix.trace (H * outerProduct φ) = Inner φ (H *ᵥ φ) := by
  rw [inner_def']
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProduct_apply,
    Matrix.mulVec_apply_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, show (star φ) i = starRingEnd ℂ (φ i) from rfl]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq I] in
/-- The squared trace of a normalized state's rank-one projector is one. -/
theorem trace_outerProduct_mul_self (φ : QState I) (hφ : Normalized φ) :
    Matrix.trace (outerProduct φ * outerProduct φ) = 1 := by
  have hterm : ∀ i : I, (outerProduct φ * outerProduct φ) i i
      = ((‖φ i‖ ^ 2 : ℝ) : ℂ) * ((∑ k : I, ‖φ k‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hring : ∑ k : I, (φ i * starRingEnd ℂ (φ k)) * (φ k * starRingEnd ℂ (φ i))
        = ∑ k : I, (φ i * starRingEnd ℂ (φ i)) * (φ k * starRingEnd ℂ (φ k)) :=
      Finset.sum_congr rfl fun k _ => by ring
    simp only [Matrix.mul_apply, outerProduct_apply, hring, ← Finset.mul_sum,
      self_norm_cast, ← Complex.ofReal_sum]
  have hprod : (∑ i : I, ‖φ i‖ ^ 2) * (∑ k : I, ‖φ k‖ ^ 2) = 1 := by rw [hφ, mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, hterm]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  exact_mod_cast hprod

omit [DecidableEq I] in
/-- The squared Frobenius norm is nonnegative. -/
theorem frobeniusSq_nonneg (A : Matrix I I ℂ) : 0 ≤ frobeniusSq A := by
  have hterm : ∀ i : I, (A.conjTranspose * A) i i = ((∑ j : I, ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show star (A j i) = starRingEnd ℂ (A j i) from rfl,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp only [frobeniusSq, Matrix.trace, Matrix.diag_apply, hterm, Complex.ofReal_sum,
    Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => by positivity

omit [DecidableEq I] in
/-- The Rayleigh quotient of the dominant eigenvector is the dominant eigenvalue. -/
theorem rayleigh_dominant {H : Matrix I I ℂ} (p : DominantSpectralPair H) :
    rayleigh H p.vec = p.val := by
  have h1 : Inner p.vec (H *ᵥ p.vec) = ((p.val : ℝ) : ℂ) * Inner p.vec p.vec := by
    rw [p.heig, inner_def', inner_def', dotProduct, dotProduct, Finset.mul_sum]
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : ((∑ i, ‖p.vec i‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast p.hnorm
  rw [rayleigh, h1, inner_self, hsum, mul_one, Complex.ofReal_re]

omit [DecidableEq I] in
/-- Frobenius expansion of the squared distance from a Hermitian matrix to a scaled
rank-one projector with a real scale. -/
theorem frobeniusSq_dist {H : Matrix I I ℂ} (hH : H.IsHermitian) (φ : QState I)
    (hφ : Normalized φ) (c : ℝ) :
    frobeniusSq (H - (c : ℂ) • outerProduct φ)
      = frobeniusSq H - 2 * c * rayleigh H φ + c ^ 2 := by
  have hct : (H - ((c : ℝ) : ℂ) • outerProduct φ).conjTranspose
      = H - ((c : ℝ) : ℂ) • outerProduct φ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH.eq,
      (outerProduct_isHermitian φ).eq,
      show star ((c : ℝ) : ℂ) = ((c : ℝ) : ℂ) from Complex.conj_ofReal c]
  have hreal : (Inner φ (H *ᵥ φ)).im = 0 := rayleigh_real hH φ
  have htr : Matrix.trace ((H - ((c : ℝ) : ℂ) • outerProduct φ).conjTranspose
      * (H - ((c : ℝ) : ℂ) • outerProduct φ))
      = Matrix.trace (H.conjTranspose * H) - ((c : ℝ) : ℂ) * Inner φ (H *ᵥ φ)
        - ((c : ℝ) : ℂ) * Inner φ (H *ᵥ φ) + ((c : ℝ) : ℂ) * ((c : ℝ) : ℂ) := by
    rw [hct, hH.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul]
    rw [show Matrix.trace (outerProduct φ * H) = Matrix.trace (H * outerProduct φ) from
        Matrix.trace_mul_comm _ _,
      trace_mul_outerProduct, trace_outerProduct_mul_self φ hφ]
    simp only [smul_eq_mul]
    ring
  simp only [frobeniusSq, rayleigh, htr, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, hreal]
  ring

omit [DecidableEq I] in
/-- **Mirsky generalization of the Eckart-Young theorem** for rank one, Eq. (9) with the
sign of the dominant eigenvalue resolved: the signed leading spectral term
`λ₁ • ρzecs` minimizes the Frobenius distance from a Hermitian shadow average among all
real multiples of rank-one projectors. -/
theorem mirsky_rank_one {H : Matrix I I ℂ} (hH : H.IsHermitian)
    (p : DominantSpectralPair H) (c : ℝ) (φ : QState I) (hφ : Normalized φ) :
    Real.sqrt (frobeniusSq (H - ((p.val : ℝ) : ℂ) • zecsState H p))
      ≤ Real.sqrt (frobeniusSq (H - ((c : ℝ) : ℂ) • outerProduct φ)) := by
  apply Real.sqrt_le_sqrt
  have hleft : frobeniusSq (H - ((p.val : ℝ) : ℂ) • zecsState H p)
      = frobeniusSq H - p.val ^ 2 := by
    have h := frobeniusSq_dist hH p.vec p.hnorm p.val
    rw [rayleigh_dominant p] at h
    rw [show zecsState H p = outerProduct p.vec from rfl, h]
    ring
  rw [frobeniusSq_dist hH φ hφ c, hleft]
  have hray : |rayleigh H φ| ≤ |p.val| := p.hdom φ hφ
  have hsq : (rayleigh H φ) ^ 2 ≤ p.val ^ 2 := sq_le_sq.mpr hray
  nlinarith [hsq, sq_nonneg (c - rayleigh H φ)]

omit [DecidableEq I] in
open scoped ComplexOrder in
/-- The ZECS reconstruction is positive semidefinite. -/
theorem zecs_posSemidef (H : Matrix I I ℂ) (p : DominantSpectralPair H) :
    (zecsState H p).PosSemidef := outerProduct_posSemidef p.vec

omit [DecidableEq I] in
/-- The ZECS reconstruction has unit trace. -/
theorem zecs_trace (H : Matrix I I ℂ) (p : DominantSpectralPair H) :
    Matrix.trace (zecsState H p) = 1 := by
  rw [zecsState, trace_outerProduct]
  exact_mod_cast p.hnorm

omit [DecidableEq I] in
open scoped ComplexOrder in
/-- Eq. (8) and the text below it: the ZECS reconstruction fulfills the positive
semidefinite and unit-trace conditions of a density operator. -/
theorem zecs_density_conditions (H : Matrix I I ℂ) (p : DominantSpectralPair H) :
    (zecsState H p).PosSemidef ∧ Matrix.trace (zecsState H p) = 1 :=
  ⟨zecs_posSemidef H p, zecs_trace H p⟩

open scoped ComplexOrder in
/-- On a finite dimension `Fin D`, the ZECS reconstruction is a density operator in the
sense of `Qatlib.Foundations.PureStateMath.IsDensityOperator`. -/
theorem zecs_isDensityOperator {D : ℕ} (H : Operator D) (p : DominantSpectralPair H) :
    IsDensityOperator (zecsState H p) :=
  ⟨zecs_posSemidef H p, zecs_trace H p⟩

omit [DecidableEq I] in
/-- The trace of the leading spectral truncation is its single singular value `|λ₁|`. -/
theorem zecsTruncation_trace (H : Matrix I I ℂ) (p : DominantSpectralPair H) :
    Matrix.trace (zecsTruncation H p) = ((|p.val| : ℝ) : ℂ) := by
  rw [zecsTruncation, Matrix.trace_smul, zecs_trace, smul_eq_mul, mul_one]

omit [DecidableEq I] in
/-- Sec. II B: renormalizing the leading spectral truncation `A₁` by its trace recovers
the ZECS reconstruction, `ρzecs = A₁ / Tr A₁`. -/
theorem zecs_eq_normalized_truncation (H : Matrix I I ℂ) (p : DominantSpectralPair H)
    (hne : p.val ≠ 0) :
    (Matrix.trace (zecsTruncation H p))⁻¹ • zecsTruncation H p = zecsState H p := by
  have habs : ((|p.val| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mpr hne)
  rw [zecsTruncation_trace, zecsTruncation, smul_smul, inv_mul_cancel₀ habs, one_smul]

omit [DecidableEq I] in
/-- Eq. (9) as displayed, with the truncation `|λ₁| • ρzecs`: it is optimal among real
multiples of rank-one projectors whenever the dominant eigenvalue is nonnegative. -/
theorem zecs_eckart_young_of_nonneg {H : Matrix I I ℂ} (hH : H.IsHermitian)
    (p : DominantSpectralPair H) (hnn : 0 ≤ p.val) (c : ℝ) (φ : QState I)
    (hφ : Normalized φ) :
    Real.sqrt (frobeniusSq (H - ((|p.val| : ℝ) : ℂ) • zecsState H p))
      ≤ Real.sqrt (frobeniusSq (H - ((c : ℝ) : ℂ) • outerProduct φ)) := by
  have habs : |p.val| = p.val := abs_of_nonneg hnn
  rw [habs]
  exact mirsky_rank_one hH p c φ hφ

/-- The unconditional reading of Eq. (9) is false. In dimension one the shadow average
`H = -1` has dominant eigenvalue `-1`, so the displayed candidate `|λ₁| • ρzecs = 1` has
Frobenius distance `2` from `H`, while the rank-one Hermitian operator
`-1 • |1⟩⟨1| = H` has distance `0`. -/
theorem zecs_paper_eq9_unconditional_false :
    ¬ (∀ (J : Type) [Fintype J] [DecidableEq J] (H : Matrix J J ℂ) (_hH : H.IsHermitian)
        (p : DominantSpectralPair H) (c : ℝ) (φ : QState J) (_hφ : Normalized φ),
        Real.sqrt (frobeniusSq (H - ((|p.val| : ℝ) : ℂ) • zecsState H p))
          ≤ Real.sqrt (frobeniusSq (H - ((c : ℝ) : ℂ) • outerProduct φ))) := by
  intro hclaim
  set H : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (-1 : ℂ) with hHdef
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [Matrix.conjTranspose_apply, hHdef]
  set ψ : QState (Fin 1) := fun _ => (1 : ℂ) with hψdef
  have hnormψ : Normalized ψ := by
    unfold Normalized
    simp [hψdef]
  have heig : H *ᵥ ψ = ((-1 : ℝ) : ℂ) • ψ := by
    ext i
    simp [Matrix.mulVec, dotProduct, hHdef, hψdef]
  have hdom : ∀ x : QState (Fin 1), Normalized x → |rayleigh H x| ≤ |-1| := by
    intro x hx
    have hx1 : ‖x 0‖ ^ 2 = 1 := by
      have := hx
      simpa [Normalized] using (show ∑ i : Fin 1, ‖x i‖ ^ 2 = 1 from this)
    have hre : (star x 0 * x 0).re = ‖x 0‖ ^ 2 := by
      rw [show star x 0 = starRingEnd ℂ (x 0) from rfl, mul_comm, self_norm_cast,
        Complex.ofReal_re]
    have hr : rayleigh H x = -1 := by
      unfold rayleigh
      rw [inner_def']
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hHdef, Matrix.of_apply,
        neg_one_mul, mul_neg, Complex.neg_re]
      rw [hre, hx1]
    rw [hr, abs_neg, abs_one]
  set p : DominantSpectralPair H := ⟨ψ, hnormψ, -1, heig, hdom⟩ with hpdef
  have hclaim' := hclaim (Fin 1) H hH p (-1) ψ hnormψ
  have hL : frobeniusSq (H - ((|-1| : ℝ) : ℂ) • zecsState H p) = 4 := by
    unfold frobeniusSq zecsState
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProduct_apply,
      Matrix.conjTranspose_apply, Matrix.sub_apply, hHdef, hψdef, hpdef]
    norm_num
  have hR : frobeniusSq (H - ((-1 : ℝ) : ℂ) • outerProduct ψ) = 0 := by
    unfold frobeniusSq
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProduct_apply,
      Matrix.conjTranspose_apply, hHdef, hψdef]
  rw [hL, hR, Real.sqrt_zero] at hclaim'
  have hpos : (0:ℝ) < Real.sqrt 4 := Real.sqrt_pos.mpr (by norm_num)
  exact absurd hclaim' (not_le.mpr hpos)

end Qatlib.Papers.ZecsDiag24.RankOneZecs
