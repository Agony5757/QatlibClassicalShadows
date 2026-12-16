/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
public import Qatlib.Concepts.ManyBody.Particles.BosonFock.BosonOperators.BosonPermanent

/-!
# Fixed-number photon counting on one optical mode

Appendix B, (B18)–(B19), and Appendix C, Theorem 3 and (C3),(C6),(C8),
of arXiv:2510.07240v3. The unique occupation vector of a one-mode fixed
number sector has weight n in that mode. A passive phase implements zⁿ.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix
namespace Qatlib.Papers.PhotonicThom26.MainResults.OneMode

/-- The source occupation basis at photon number n on one optical mode. -/
abbrev Occupation (n : ℕ) := Qatlib.Concepts.BosonFock.BosonOperators.FockOccupation 1 n

/-- The unique occupation vector gives an explicit basis equivalence. -/
def occupationEquiv (n : ℕ) : Occupation n ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨fun _ => Fin.last n, by simp⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    fin_cases i
    apply Fin.ext
    simpa using s.property.symm
  right_inv _ := Subsingleton.elim _ _

/-- Passive mode rotation on the n-photon one-mode sector. -/
noncomputable def phaseGate (z : ℂ) (n : ℕ) : Matrix (Fin 1) (Fin 1) ℂ :=
  z^n • 1

/-- The number-resolving projector for recorded occupation label s. -/
def outcome (s : Fin 1) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun i j => if i = s ∧ j = s then 1 else 0

/-- The one-mode sector has a single PNR projector, the identity. -/
theorem outcome_eq_one (s : Fin 1) : outcome s = 1 := by
  ext i j
  fin_cases s
  fin_cases i
  fin_cases j
  simp [outcome]

/-- The channel integrand of (C6), summing the actual Born trace against the
inverse-rotated measurement projector, at one choice of passive unitary. -/
noncomputable def snapshotChannel (U A : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix (Fin 1) (Fin 1) ℂ :=
  ∑ s : Fin 1, ((U * A * Uᴴ * outcome s).trace) • (Uᴴ * outcome s * U)

/-- At each phase, and hence before any averaging, the actual number-resolved
channel is the identity on the entire one-dimensional operator space. -/
theorem one_mode_channel (n : ℕ) (z : ℂ) (hz : z * star z = 1)
    (A : Matrix (Fin 1) (Fin 1) ℂ) : snapshotChannel (phaseGate z n) A = A := by
  have hu : z^n * star (z^n) = 1 := by rw [star_pow,←mul_pow,hz,one_pow]
  have hv : star (z^n) * z^n = 1 := by rw [mul_comm,hu]
  simp only [snapshotChannel, outcome_eq_one,phaseGate,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
    smul_smul,hu,hv,one_smul,Fin.sum_univ_one]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.trace,Matrix.diag_apply]

/-- In the single mode the scalar fraction in (C3) at k=0 has both numerator
and denominator zero. No value for that fraction is assumed. -/
theorem printed_scalar_domain :
    ((1:ℤ)-1) = 0 ∧ 2*(0:ℤ)+1-1 = 0 := by decide

/-- At positive photon number there cannot be n+1 nonzero pairwise-orthogonal
operator blocks on this sector. Zero blocks do not count as irreducible carriers. -/
theorem no_positive_extra_blocks (n : ℕ) (hn : 0 < n) :
    ¬∃ P : Fin (n+1) → Matrix (Fin 1) (Fin 1) ℂ,
      (∀ i, P i ≠ 0) ∧ ∀ i j, i ≠ j → P i * P j = 0 := by
  rintro ⟨P,hne,hortho⟩
  have hentry (i : Fin (n+1)) : P i 0 0 ≠ 0 := by
    intro h
    apply hne i
    ext a b
    fin_cases a
    fin_cases b
    exact h
  let j : Fin (n+1) := ⟨1,by omega⟩
  have hj : (0 : Fin (n+1)) ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    change 0 = 1 at hv
    omega
  have h := congrFun (congrFun (hortho 0 j hj) 0) 0
  have hp : P 0 0 0 * P j 0 0 = 0 := by simpa [Matrix.mul_apply] using h
  exact (mul_ne_zero (hentry 0) (hentry j)) hp

/-- Every singleton-sector observable is a scalar multiple of the identity. -/
theorem operator_eq_scalar (X : Matrix (Fin 1) (Fin 1) ℂ) :
    X = X 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- A linear map of the operator space is determined by its value on the identity. -/
theorem apply_from_identity
    (T : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
    (X : Matrix (Fin 1) (Fin 1) ℂ) :
    T X = X 0 0 • T 1 := by
  conv_lhs => rw [operator_eq_scalar X]
  rw [map_smul]

/-- Directly on the operator space in (B19), no positive-photon one-mode
sector admits n+1 nonzero complex-linear superoperator projections with
pairwise zero composition. -/
theorem no_nonzero_superoperator_blocks (n : ℕ) (hn : 0 < n) :
    ¬ ∃ P : Fin (n+1) →
      (Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ),
      (∀ i, P i ≠ 0) ∧ ∀ i j, i ≠ j → (P i).comp (P j) = 0 := by
  rintro ⟨P, hne, hortho⟩
  apply no_positive_extra_blocks n hn
  refine ⟨fun i => P i 1, ?_, ?_⟩
  · intro i h
    change P i 1 = 0 at h
    apply hne i
    apply LinearMap.ext
    intro X
    change P i X = 0
    rw [apply_from_identity, h, smul_zero]
  · intro i j hij
    have h := DFunLike.congr_fun (hortho i j hij) (1 : Matrix (Fin 1) (Fin 1) ℂ)
    change P i (P j 1) = 0 at h
    rw [apply_from_identity] at h
    ext a b
    fin_cases a
    fin_cases b
    have hx := congrFun (congrFun h 0) 0
    simpa [Matrix.mul_apply, mul_comm] using hx

end Qatlib.Papers.PhotonicThom26.MainResults.OneMode
