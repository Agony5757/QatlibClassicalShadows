/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.RdmShadowOpt24.MainResults.RotatedReadout
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint pair readout and retained orbital settings

[Avdic and Mazziotti][AvdicMazziotti2023FewerShadows], [fixed preprint](https://arxiv.org/pdf/2312.11715v1),
Eqs. (1)–(4), (6), (14), and (17)–(18).
A single computational outcome gives all distinct occupied-pair indicators.
A fixed set of representability constraints can intersect the exact or
interval shadow constraints for any selected settings. The paper's numerical
setting reductions are separate from these identities.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Papers.RdmShadowOpt24.MainResults

namespace Qatlib.Papers.RdmFewMeas23.MainResults

variable {n : ℕ}

/-- One computational record determines every distinct-pair occupation at once. -/
def occupationPairs (x : Reg n) (pq : {pq : Fin n × Fin n // pq.1 ≠ pq.2}) : Bool :=
  x pq.1.1 && x pq.1.2

/-- The same record supplies every off-diagonal ordered orbital-pair slot. -/
theorem ordered_pair_slot_count (n : ℕ) :
    (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- All coordinates of the single record have the measured 2-RDM diagonals as their means. -/
theorem occupation_pairs_means (ρ U : Matrix (Reg n) (Reg n) ℂ) :
    (fun pq : {pq : Fin n × Fin n // pq.1 ≠ pq.2} ↦ measuredPair ρ U pq.1) =
      fun pq ↦ ∑ x : Reg n, if occupationPairs x pq then (U * ρ * Uᴴ) x x else 0 := by
  funext pq
  rcases pq with ⟨⟨p,q⟩, hpq⟩
  simpa [occupationPairs, Bool.and_eq_true] using measured_pair_from_occupations ρ U p q hpq

/-- The fixed-setting pair measurements commute, by their common occupation basis. -/
theorem occupation_pairs_commute (p q r s : Fin n) (hpq : p ≠ q) (hrs : r ≠ s) :
    Commute ((pairAnnihilation (p,q))ᴴ * pairAnnihilation (p,q))
      ((pairAnnihilation (r,s))ᴴ * pairAnnihilation (r,s)) := by
  rw [pair_occupation_effect p q hpq, pair_occupation_effect r s hrs]
  exact Matrix.commute_diagonal _ _

/-- The source's diagonal measurement has the adjoint of the pair rotation on the right. -/
theorem shadow_diagonal_adjoint (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (u : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (hu : ActsOnCreation U u)
    (pq : Fin n × Fin n) :
    measuredPair ρ U pq =
      (orderedPairRotation u * pairDensity ρ * (orderedPairRotation u)ᴴ) pq pq :=
  measured_pair_adjoint ρ U u hU hu pq

/-- The diagonal uses orbital rows `p,q` on each pair, with conjugation on the right. -/
theorem shadow_diagonal_coefficients (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (u : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (hu : ActsOnCreation U u)
    (p q : Fin n) :
    measuredPair ρ U (p,q) =
      ∑ ij : Fin n × Fin n, ∑ kl : Fin n × Fin n,
        (u p ij.1 * u q ij.2) * pairDensity ρ ij kl * star (u p kl.1 * u q kl.2) := by
  rw [shadow_diagonal_adjoint ρ U u hU hu]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, orderedPairRotation]
  rw [Finset.sum_comm]

/-- Literal index placement in the printed scalar formula in Eq. (3). -/
def printedShadowEntry (u : Matrix (Fin n) (Fin n) ℂ)
    (D : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (p q : Fin n) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, u p i * u p j * D (i,j) (k,l) * u q l * u q k

/-- At the identity the printed formula reads two repeated pairs. -/
theorem printed_shadow_identity (D : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (p q : Fin n) : printedShadowEntry 1 D p q = D (p,p) (q,q) := by
  simp [printedShadowEntry, Matrix.one_apply, ite_mul, mul_ite]

/-- A repeated spin-orbital pair contributes zero to the physical 2-RDM. -/
theorem pair_density_repeated (ρ : Matrix (Reg n) (Reg n) ℂ) (p : Fin n)
    (rs : Fin n × Fin n) : pairDensity ρ (p,p) rs = 0 := by
  have h : (2 : ℂ) • (annihilation p * annihilation p) = 0 := by
    rw [two_smul]
    exact ((g1 n).1 p p).2.1
  have hzero : annihilation p * annihilation p = 0 :=
    (smul_eq_zero.mp h).resolve_left (by norm_num)
  simp [pairDensity, pairAnnihilation, hzero]

/-- The actual unrotated occupied pair in the two-electron example has probability one. -/
theorem full_pair_identity_measurement :
    measuredPair fullPairDensity (1 : Matrix (Reg 2) (Reg 2) ℂ) (0,1) = 1 := by
  rw [measured_pair_is_rotated_density]
  simpa only [one_mul, Matrix.conjTranspose_one, mul_one] using full_pair_entry

/-- The literal scalar formula gives zero at the identity on the same physical state. -/
theorem full_pair_printed_index :
    printedShadowEntry 1 (pairDensity fullPairDensity) 0 1 = 0 := by
  rw [printed_shadow_identity, pair_density_repeated]

/-- The Eq. (3) label error already changes the readout at a real orbital setting. -/
theorem printed_index_counterexample :
    printedShadowEntry 1 (pairDensity fullPairDensity) 0 1 ≠
      measuredPair fullPairDensity (1 : Matrix (Reg 2) (Reg 2) ℂ) (0,1) := by
  rw [full_pair_printed_index, full_pair_identity_measurement]
  exact zero_ne_one

/-- The skew-Hermitian one-body generator of the quarter phase on the first mode. -/
noncomputable def quarterOrbitalGenerator : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun j ↦ if j = 0 then (Real.pi : ℂ) / 2 * Complex.I else 0)

/-- The source's second-quantized generator, with only the first diagonal coefficient nonzero. -/
noncomputable def quarterFockGenerator : Matrix (Reg 2) (Reg 2) ℂ :=
  ((Real.pi : ℂ) / 2 * Complex.I) • (creation (0 : Fin 2) * annihilation (0 : Fin 2))

/-- The single nonzero matrix coefficient produces exactly the source's quadratic operator. -/
theorem quarter_fock_is_source_sum :
    quarterFockGenerator = ∑ u : Fin 2, ∑ v : Fin 2,
      quarterOrbitalGenerator u v • (creation u * annihilation v) := by
  norm_num [quarterFockGenerator, quarterOrbitalGenerator, Fin.sum_univ_two, Matrix.diagonal_apply]

/-- The quarter-phase exponential as a complex number. -/
private theorem exp_quarter_scalar :
    NormedSpace.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I := by
  rw [← Complex.exp_eq_exp_ℂ]
  exact Complex.exp_pi_div_two_mul_I

/-- The one-body matrix printed as exp(A) is diag(i,1) at this setting. -/
theorem quarter_orbital_exponential :
    NormedSpace.exp quarterOrbitalGenerator = orbitalPhase (0 : Fin 2) Complex.I := by
  rw [quarterOrbitalGenerator, Matrix.exp_diagonal, Pi.exp_def, orbitalPhase]
  congr 1
  funext j
  by_cases hj : j = 0 <;> simp [hj, exp_quarter_scalar, NormedSpace.exp_zero]

/-- The same generator applies i to the occupied branch of the physical Fock register. -/
theorem quarter_fock_exponential :
    NormedSpace.exp quarterFockGenerator = occupationPhase (0 : Fin 2) (-Complex.I) := by
  have hnumber : numberOp (0 : Fin 2) =
      Matrix.diagonal (fun x : Reg 2 ↦ if x 0 then (1 : ℂ) else 0) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      simp [num_apply]
    · simp [num_apply, hxy, Ne.symm hxy]
  rw [quarterFockGenerator, ← numberOp_eq, hnumber, ← Matrix.diagonal_smul,
    Matrix.exp_diagonal, Pi.exp_def, occupationPhase]
  congr 1
  funext x
  have hstar : star (-Complex.I) = Complex.I := by
    change (starRingEnd ℂ) (-Complex.I) = Complex.I
    rw [map_neg, Complex.conj_I, neg_neg]
  by_cases hx : x 0 <;> simp [hx, Pi.smul_apply, smul_eq_mul, hstar, exp_quarter_scalar,
    NormedSpace.exp_zero]

/-- The actual doubly occupied readout is one for the common quarter-phase generator. -/
theorem quarter_phase_measured :
    measuredPair fullPairDensity (NormedSpace.exp quarterFockGenerator) (0,1) = 1 := by
  have hnorm : star (-Complex.I) * (-Complex.I) = 1 := by
    change (starRingEnd ℂ) (-Complex.I) * (-Complex.I) = 1
    rw [map_neg, Complex.conj_I, neg_neg, mul_neg, Complex.I_mul_I, neg_neg]
  rw [quarter_fock_exponential, measured_pair_is_rotated_density,
    pair_density_phase_entry fullPairDensity 0 (-Complex.I) hnorm]
  simp [full_pair_entry, mul_comm]

/-- The printed ordinary transpose and actual readout disagree for the same generator A. -/
theorem quarter_phase_printed_transpose :
    let K := orderedPairRotation (NormedSpace.exp quarterOrbitalGenerator)
    (K * pairDensity fullPairDensity * Kᵀ) (0,1) (0,1) ≠
      measuredPair fullPairDensity (NormedSpace.exp quarterFockGenerator) (0,1) := by
  dsimp only
  rw [quarter_orbital_exponential, full_pair_printed_transpose, quarter_phase_measured]
  norm_num

/-- Real fixed-setting windows indexed by the measured orbitals and selected settings. -/
def ShadowWindows {S P X : Type*} (settings : Set S) (predict : X → S → P → ℝ)
    (observed error : S → P → ℝ) : Set X :=
  {x | ∀ s ∈ settings, ∀ p, observed s p - error s p ≤ predict x s p ∧
    predict x s p ≤ observed s p + error s p}

/-- Adding settings leaves a nested confidence-window feasibility set. -/
theorem shadow_windows_antitone {S P X : Type*} {s t : Set S}
    (hst : s ⊆ t) (predict : X → S → P → ℝ) (observed error : S → P → ℝ) :
    ShadowWindows t predict observed error ⊆ ShadowWindows s predict observed error :=
  fun _ hx i hi ↦ hx i (hst hi)

/-- A necessary condition retains the true object whenever every retained window contains its readout. -/
theorem true_in_constrained_windows {S P X : Type*} (settings : Set S) (valid : Set X)
    (predict : X → S → P → ℝ) (observed error : S → P → ℝ) (x : X) (hx : x ∈ valid)
    (herror : ∀ s ∈ settings, ∀ p, |predict x s p - observed s p| ≤ error s p) :
    x ∈ ShadowWindows settings predict observed error ∩ valid := by
  refine ⟨?_, hx⟩
  intro s hs p
  obtain ⟨hl, hr⟩ := abs_le.mp (herror s hs p)
  constructor <;> linarith

end Qatlib.Papers.RdmFewMeas23.MainResults
