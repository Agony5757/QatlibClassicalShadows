/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
public import QatlibClassicalShadows.Papers.ShadowNOQE25.SourceStatements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shadow-Enhanced NOQE: Hadamard-Test Baseline, Clifford Shadows, Auxiliary Overlaps, and Resource Comparison

Formalizes Sections II, III, IV.A–B, V (Table I), Appendix A.5, Appendix B, and Appendix D.2–D.3
(Lemma 1) of [Ren et al., *An Error Mitigated Non-Orthogonal Quantum Eigensolver via Shadow
Tomography*, arXiv:2504.16008v2](https://arxiv.org/pdf/2504.16008v2):

1. **NOQE Generalized Eigenproblem & Original Hadamard Test (`c001`)**:
   - Overlap matrix `S_ij = ⟨ψ_i | ψ_j⟩` and Hamiltonian matrix `H_ij = ⟨ψ_i | H | ψ_j⟩`
     (Eqs. (2)–(4)), Hermiticity, Gram positive semidefiniteness, and variational Rayleigh quotient.
   - Modified Hadamard test output state `|ϕ^{end}_{ij}(θ)⟩ = (|ψ_i⟩|+⟩ + e^{iθ}|ψ_j⟩|−⟩)/√2`
     (Eq. (5)), proving `⟨ϕ^{end}|I ⊗ Z|ϕ^{end}⟩ = Re(e^{iθ} S_ij)` (Eq. (6)) and
     `⟨ϕ^{end}|H ⊗ Z|ϕ^{end}⟩ = Re(e^{iθ} H_ij)` (Eq. (8)).
   - Original NOQE Pauli-decomposition Frobenius identity `Tr(H²) = D ∑ w_k² ≤ B` (Eqs. (9), (D5)),
     independent Pauli variance `Var[ĥ] ≤ B / (D ñ)` (Eqs. (D6)–(D7)), and Chebyshev sample budget
     `n = Ω ñ ≥ B Ω / (D ε² δ)` (Eqs. (10)–(11), (D8)).
   - **Erratum `e002`** (`erratum_e002_pauli_l1_le_uniform_bound`,
     `erratum_e002_pauli_strict_gap_witness`): refutes Appendix D.2 p. 21's claim that
     `(∑ |w_k|)² / ε²` is *larger* than Eq. (D8) `B Ω / (D ε²)`, proving the universal reversed
     Cauchy–Schwarz inequality `(∑ |w_k|)² / ε² ≤ B Ω / (D ε²)` with strict `Ω`-fold separation.
2. **Global Clifford Classical Shadows & Lemma 1 (`c006`, `c003`)**:
   - Exact `D`-dimensional shadow channel `M(ρ) = (ρ + Tr(ρ) I) / (D + 1)` and inverse
     `M⁻¹(σ) = (D + 1) σ - Tr(σ) I` (Eqs. (12)–(17)) directly from `IsWeighted2Design` /
     `IsWeighted3Design` (including every unitary 3-design via `GenFrameShad23`), plus `m = 1`
     multi-observable Chebyshev and median-of-means guarantees `O(log(K) B / ε²)` (Eq. (18)).
   - **Lemma 1 (Eq. (D13))**: exact Clifford 3-design second moment
     `𝔼[ρ̂ ⊗ ρ̂] = (I⊗I + I⊗ρ + ρ⊗I)((D+1)/(D+2) W - 1/(D+2) I⊗I)` and its exact closed-form
     superoperator `𝒦_ρ(X) = 𝔼[ρ̂ X ρ̂]`.
3. **Vacuum-Anchored Auxiliary States, Exact Reconstruction, and Erratum `e001` (`c002`)**:
   - Concrete auxiliary vectors `|ψ_i^R⟩ = (|0⟩ + |ψ_i⟩)/√2`, `|ψ_i^I⟩ = (|0⟩ + i|ψ_i⟩)/√2`
     (Eqs. (19)–(20)), exact density-matrix identities Eqs. (21)–(23) bridged directly to
     preserved `AuxiliaryOverlap` and `SourceStatements`, and independent shadow unbiasedness.
   - **Repaired Eq. (24) & Erratum `e001`**: proves exact `Tr(ρ_i ρ_j H) = S_ij H_ji = S_ij H_ij*`,
     `Tr(ρ_j ρ_i H) = S_ij* H_ij`, zero-overlap auxiliary recovery for particle-conserving `H`,
     and machine-checked counterexamples `erratum_e001_eq24_conjugation_refutation` and
     `erratum_e001_eq24_zero_overlap_unidentifiable` refuting printed Eq. (24) `H_ij S_ij = Tr(ρ_i ρ_j H)`.
4. **Circuit & Preparation-Family Resource Ledger (`c004`, §V Table I, Fig. 3, App. A.5)**:
   - Exact comparison between parallel Hadamard test (`2N + 1` qubits, `M(M+1)/2` pairs), sequential
     baseline (`N + 1` qubits), and shadow-NOQE (`N` qubits, `3M` preparation families, GHZ auxiliary
     overhead `N/2` CNOTs + 1 `H` + 1 `S`), with `Filter.Tendsto` `O(M)` vs `O(M²)` separation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder InnerProductSpace Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.ShadowNOQE25.AuxiliaryOverlap
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls

namespace QatlibClassicalShadows.Papers.ShadowNOQE25.NOQEShadowsAndAuxiliary

/-! ## Section 1: NOQE Generalized Eigenproblem & Modified Hadamard Test (`c001`, Eqs. (2)–(8)) -/

/-- Complex inner product `⟨u | v⟩ = ∑_x conj(u x) * v x` on `ℂ^D`. -/
def ketInner {D : ℕ} (u v : Fin D → ℂ) : ℂ :=
  ∑ x : Fin D, star (u x) * v x

/-- Rank-one ket-bra matrix `|u⟩⟨v|` on `ℂ^D`. -/
def ketBra {D : ℕ} (u v : Fin D → ℂ) : Operator D :=
  Matrix.of fun r c => u r * star (v c)

/-- Pure-state density matrix `|ψ⟩⟨ψ|`. -/
def pureProj {D : ℕ} (ψ : Fin D → ℂ) : Operator D :=
  ketBra ψ ψ

/-- Matrix element `⟨u | A | v⟩ = ∑_{x,y} conj(u x) * A x y * v y`. -/
def braKetOp {D : ℕ} (u : Fin D → ℂ) (A : Operator D) (v : Fin D → ℂ) : ℂ :=
  ∑ x : Fin D, ∑ y : Fin D, star (u x) * A x y * v y

/-- Unit-vector predicate `⟨ψ | ψ⟩ = 1`. -/
def IsUnitKet {D : ℕ} (ψ : Fin D → ℂ) : Prop :=
  ketInner ψ ψ = 1

theorem ketInner_conj_symm {D : ℕ} (u v : Fin D → ℂ) :
    star (ketInner u v) = ketInner v u := by
  simp only [ketInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem ketInner_self_nonneg {D : ℕ} (u : Fin D → ℂ) :
    0 ≤ (ketInner u u).re ∧ (ketInner u u).im = 0 := by
  have h1 : ∀ x : Fin D, (star (u x) * u x).re = Complex.normSq (u x) ∧
      (star (u x) * u x).im = 0 := by
    intro x
    have hc : star (u x) * u x = (Complex.normSq (u x) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hc]; exact ⟨by simp, by simp⟩
  constructor
  · simp only [ketInner, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [(h1 x).1]; exact Complex.normSq_nonneg _
  · simp only [ketInner, Complex.im_sum]
    exact Finset.sum_eq_zero fun x _ => (h1 x).2

theorem pureProj_isHermitian {D : ℕ} (ψ : Fin D → ℂ) : (pureProj ψ).IsHermitian := by
  ext r c
  simp [pureProj, ketBra, mul_comm]

theorem pureProj_trace {D : ℕ} (ψ : Fin D → ℂ) : (pureProj ψ).trace = ketInner ψ ψ := by
  simp only [Matrix.trace, Matrix.diag, pureProj, ketBra, Matrix.of_apply, ketInner]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem pureProj_mul_self {D : ℕ} {ψ : Fin D → ℂ} (hψ : IsUnitKet ψ) :
    pureProj ψ * pureProj ψ = pureProj ψ := by
  ext r c
  simp only [Matrix.mul_apply, pureProj, ketBra, Matrix.of_apply]
  have h : (∑ x : Fin D, ψ r * star (ψ x) * (ψ x * star (ψ c))) =
      ψ r * star (ψ c) * ketInner ψ ψ := by
    simp only [ketInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h, hψ, mul_one]

theorem trace_pureProj_mul_op {D : ℕ} (ψ : Fin D → ℂ) (A : Operator D) :
    (pureProj ψ * A).trace = braKetOp ψ A ψ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, ketBra, Matrix.of_apply,
    braKetOp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem trace_pureProj_mul_pureProj {D : ℕ} (ψ φ : Fin D → ℂ) :
    (pureProj ψ * pureProj φ).trace = (Complex.normSq (ketInner ψ φ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, ketBra, Matrix.of_apply]
  have h1 : (∑ i : Fin D, ∑ j : Fin D, ψ i * star (ψ j) * (φ j * star (φ i))) =
      ketInner ψ φ * star (ketInner ψ φ) := by
    rw [ketInner_conj_symm]
    simp only [ketInner, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Complex.star_def, Complex.mul_conj]

theorem trace_pureProj_mul_pureProj_mul_op {D : ℕ} (ψ φ : Fin D → ℂ) (A : Operator D) :
    (pureProj ψ * pureProj φ * A).trace = ketInner ψ φ * braKetOp φ A ψ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, ketBra, Matrix.of_apply,
    ketInner, braKetOp]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans (∑ k : Fin D, ∑ i : Fin D, ∑ j : Fin D, star (ψ j) * φ j * (star (φ k) * A k i * ψ i))
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]

theorem braKetOp_conj_symm {D : ℕ} {H : Operator D} (hH : H.IsHermitian) (u v : Fin D → ℂ) :
    star (braKetOp u H v) = braKetOp v H u := by
  simp only [braKetOp, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hxy : star (H x y) = H y x := by
    have := congr_fun (congr_fun hH.eq y) x
    simpa [Matrix.conjTranspose_apply] using this
  rw [hxy]; ring

/-- Overlap (Gram) matrix `S_{ij} = ⟨ψ_i | ψ_j⟩` for `M` NOQE reference states (Eq. (4)). -/
def noqeOverlapMat {D M : ℕ} (ψ : Fin M → Fin D → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => ketInner (ψ i) (ψ j)

/-- Projected Hamiltonian matrix `H_{ij} = ⟨ψ_i | H | ψ_j⟩` for `M` NOQE reference states (Eq. (4)). -/
def noqeHamMat {D M : ℕ} (H : Operator D) (ψ : Fin M → Fin D → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => braKetOp (ψ i) H (ψ j)

/-- Linear combination NOQE trial state `|Φ(c)⟩ = ∑_i c_i |ψ_i⟩` (Eq. (2)). -/
def noqeTrialKet {D M : ℕ} (ψ : Fin M → Fin D → ℂ) (c : Fin M → ℂ) : Fin D → ℂ :=
  fun x => ∑ i : Fin M, c i * ψ i x

/-- Eqs. (2)–(4): Hermiticity of `S` and `H_mat`, Gram identity `c† S c = ⟨Φ(c)|Φ(c)⟩ ≥ 0`,
Hamiltonian quadratic form `c† H_mat c = ⟨Φ(c)|H|Φ(c)⟩`, and exact Rayleigh-quotient eigenvalue
relation for any solution of the NOQE generalized eigenproblem `H_mat c = E S c`. -/
theorem noqe_generalized_eigenproblem {D M : ℕ} {H : Operator D} (hH : H.IsHermitian)
    (ψ : Fin M → Fin D → ℂ) :
    (noqeOverlapMat ψ).IsHermitian ∧
    (noqeHamMat H ψ).IsHermitian ∧
    (∀ c : Fin M → ℂ, braKetOp c (noqeOverlapMat ψ) c = ketInner (noqeTrialKet ψ c) (noqeTrialKet ψ c)) ∧
    (∀ c : Fin M → ℂ, braKetOp c (noqeHamMat H ψ) c = braKetOp (noqeTrialKet ψ c) H (noqeTrialKet ψ c)) ∧
    (∀ (c : Fin M → ℂ) (E : ℂ),
      noqeHamMat H ψ *ᵥ c = E • (noqeOverlapMat ψ *ᵥ c) →
      braKetOp c (noqeHamMat H ψ) c = E * braKetOp c (noqeOverlapMat ψ) c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, noqeOverlapMat, Matrix.of_apply]
    exact ketInner_conj_symm (ψ j) (ψ i)
  · ext i j
    simp only [Matrix.conjTranspose_apply, noqeHamMat, Matrix.of_apply]
    exact braKetOp_conj_symm hH (ψ j) (ψ i)
  · intro c
    simp only [braKetOp, noqeOverlapMat, Matrix.of_apply, ketInner, noqeTrialKet,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ i : Fin M, ∑ j : Fin M, ∑ x : Fin D, star (c i) * (star (ψ i x) * ψ j x) * c j
          = ∑ i : Fin M, ∑ x : Fin D, ∑ j : Fin M, star (c i) * star (ψ i x) * (c j * ψ j x) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ x : Fin D, ∑ i : Fin M, ∑ j : Fin M, star (c i) * star (ψ i x) * (c j * ψ j x) :=
            Finset.sum_comm
      _ = ∑ x : Fin D, ∑ j : Fin M, ∑ i : Fin M, star (c i) * star (ψ i x) * (c j * ψ j x) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
  · intro c
    simp only [braKetOp, noqeHamMat, Matrix.of_apply, noqeTrialKet,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ i : Fin M, ∑ j : Fin M, ∑ x : Fin D, ∑ y : Fin D,
          star (c i) * (star (ψ i x) * H x y * ψ j y) * c j
          = ∑ j : Fin M, ∑ i : Fin M, ∑ x : Fin D, ∑ y : Fin D,
              star (c i) * star (ψ i x) * H x y * (c j * ψ j y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ j : Fin M, ∑ x : Fin D, ∑ y : Fin D, ∑ i : Fin M,
              star (c i) * star (ψ i x) * H x y * (c j * ψ j y) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Fin D, ∑ y : Fin D, ∑ j : Fin M, ∑ i : Fin M,
              star (c i) * star (ψ i x) * H x y * (c j * ψ j y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  · intro c E heig
    have h1 : braKetOp c (noqeHamMat H ψ) c = ∑ i : Fin M, star (c i) * (noqeHamMat H ψ *ᵥ c) i := by
      simp only [braKetOp, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : braKetOp c (noqeOverlapMat ψ) c = ∑ i : Fin M, star (c i) * (noqeOverlapMat ψ *ᵥ c) i := by
      simp only [braKetOp, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, heig]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Modified Hadamard-test final state `|ϕ^{end}_{ij}(θ)⟩ = (|ψ_i⟩|+⟩ + e^{iθ}|ψ_j⟩|−⟩)/√2`
on `ℂ^D ⊗ ℂ^2` (Eq. (5), ignoring the unentangled vacuum register). -/
def hadamardEndKet {D : ℕ} (ψi ψj : Fin D → ℂ) (θ : ℝ) : Fin D × Fin 2 → ℂ :=
  fun ⟨x, b⟩ =>
    let phase : ℂ := Complex.exp (Complex.I * θ)
    if b = 0 then (ψi x + phase * ψj x) / 2
    else (ψi x - phase * ψj x) / 2

/-- Eqs. (5)–(8): Exact expectation values of `I ⊗ Z` and `H ⊗ Z` on the modified Hadamard-test
state `|ϕ^{end}_{ij}(θ)⟩`:
- For general `θ`: `⟨ϕ^{end}|A ⊗ Z|ϕ^{end}⟩ = Re(e^{iθ} ⟨ψ_i|A|ψ_j⟩)` for every Hermitian `A`;
- At `θ = 0`: recovers `Re(S_{ij})` (Eq. (6)) and `Re(H_{ij})` (Eq. (8));
- At `θ = -π/2` (equivalently `e^{-iπ/2} = -i`, or `θ = π/2` up to sign): recovers `Im(S_{ij})`
  and `Im(H_{ij})`. -/
theorem modified_hadamard_test_expectations {D : ℕ} (ψi ψj : Fin D → ℂ)
    {A : Operator D} (hA : A.IsHermitian) (θ : ℝ) :
    let zSign : Fin 2 → ℂ := fun b => if b = 0 then 1 else -1
    let expAZ : ℂ :=
      ∑ p : Fin D × Fin 2, ∑ q : Fin D × Fin 2,
        star (hadamardEndKet ψi ψj θ p) *
          (if p.2 = q.2 then A p.1 q.1 * zSign p.2 else 0) *
          hadamardEndKet ψi ψj θ q
    expAZ = ((Complex.exp (Complex.I * θ) * braKetOp ψi A ψj).re : ℂ) := by
  dsimp only
  let phase : ℂ := Complex.exp (Complex.I * θ)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hinner :
      (∑ p : Fin D × Fin 2, ∑ q : Fin D × Fin 2,
        star (hadamardEndKet ψi ψj θ p) *
          (if p.2 = q.2 then A p.1 q.1 * (if p.2 = 0 then (1 : ℂ) else -1) else 0) *
          hadamardEndKet ψi ψj θ q) =
      ∑ x : Fin D, ∑ y : Fin D,
        (star (hadamardEndKet ψi ψj θ (x, 0)) * A x y * hadamardEndKet ψi ψj θ (y, 0) -
         star (hadamardEndKet ψi ψj θ (x, 1)) * A x y * hadamardEndKet ψi ψj θ (y, 1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.sum_univ_two]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ite_true, Fin.zero_ne_one, ite_false, h10,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hinner]
  have hterm : ∀ x y : Fin D,
      star (hadamardEndKet ψi ψj θ (x, 0)) * A x y * hadamardEndKet ψi ψj θ (y, 0) -
      star (hadamardEndKet ψi ψj θ (x, 1)) * A x y * hadamardEndKet ψi ψj θ (y, 1) =
      ((phase * (star (ψi x) * A x y * ψj y)) + (star phase * (star (ψj x) * A x y * ψi y))) / 2 := by
    intro x y
    simp only [hadamardEndKet, ite_true, h10, ite_false, star_div₀, star_add, star_sub,
      star_mul', star_ofNat]
    change (star (ψi x) + star phase * star (ψj x)) / 2 * A x y * ((ψi y + phase * ψj y) / 2) -
      (star (ψi x) - star phase * star (ψj x)) / 2 * A x y * ((ψi y - phase * ψj y) / 2) = _
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ x : Fin D, ∑ y : Fin D, star (ψi x) * A x y * ψj y) = braKetOp ψi A ψj := rfl
  have h2 : (∑ x : Fin D, ∑ y : Fin D, star (ψj x) * A x y * ψi y) = star (braKetOp ψi A ψj) :=
    (braKetOp_conj_symm hA ψi ψj).symm
  rw [h1, h2]
  have hre : ∀ z : ℂ, (z + star z) / 2 = (z.re : ℂ) := by
    intro z
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
  have hconj : star (phase * braKetOp ψi A ψj) = star phase * star (braKetOp ψi A ψj) := by
    rw [star_mul', mul_comm]
  rw [← hconj, hre]

/-- Specialization of `modified_hadamard_test_expectations` to `θ = 0` and `θ = -π/2`,
recovering `Re(S_{ij})`, `Im(S_{ij})` (Eq. (6)) and `Re(H_{ij})`, `Im(H_{ij})` (Eq. (8)). -/
theorem modified_hadamard_test_real_imag {D : ℕ} (ψi ψj : Fin D → ℂ)
    (H : Operator D) :
    (Complex.exp (Complex.I * (0 : ℝ)) * braKetOp ψi (1 : Operator D) ψj).re = (ketInner ψi ψj).re ∧
    (Complex.exp (Complex.I * (-(Real.pi / 2))) * braKetOp ψi (1 : Operator D) ψj).re = (ketInner ψi ψj).im ∧
    (Complex.exp (Complex.I * (0 : ℝ)) * braKetOp ψi H ψj).re = (braKetOp ψi H ψj).re ∧
    (Complex.exp (Complex.I * (-(Real.pi / 2))) * braKetOp ψi H ψj).re = (braKetOp ψi H ψj).im := by
  have hI : braKetOp ψi (1 : Operator D) ψj = ketInner ψi ψj := by
    simp only [braKetOp, ketInner, Matrix.one_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpi : Complex.exp (Complex.I * -((Real.pi : ℂ) / 2)) = -Complex.I := by
    have harg : Complex.I * -((Real.pi : ℂ) / 2) = -((Real.pi / 2 : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  push_cast
  rw [hI, hpi]
  refine ⟨by simp, by simp, by simp, by simp⟩

/-! ## Section 2: Original NOQE Pauli-Decomposition Variance & Erratum `e002` (`c001`, Eqs. (9)–(11), (D5)–(D8)) -/

/-- Eqs. (9), (D5): If `H = ∑_{k : Fin Ω} w_k P_k` with orthogonal Hermitian trace-`D` Pauli
operators (`Tr(P_k P_l) = D δ_{kl}`), then `Tr(H²) = D ∑_k w_k²`. -/
theorem pauli_decomp_frobenius_sq {D Ω : ℕ} (w : Fin Ω → ℝ) (P : Fin Ω → Operator D)
    (horth : ∀ k l : Fin Ω, (P k * P l).trace = if k = l then (D : ℂ) else 0) :
    let H : Operator D := ∑ k : Fin Ω, (w k : ℂ) • P k
    (H * H).trace = ((D : ℝ) * ∑ k : Fin Ω, (w k) ^ 2 : ℂ) := by
  dsimp only
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, horth]
  have hinner : ∀ k : Fin Ω,
      (∑ l : Fin Ω, (w k : ℂ) * ((w l : ℂ) * (if k = l then (D : ℂ) else 0))) =
      (D : ℂ) * ((w k : ℂ) ^ 2) := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro l _ hl; simp [hl.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner, ← Finset.mul_sum]
  push_cast; rfl

/-- Eqs. (10)–(11) & Appendix D.2 Eqs. (D6)–(D8): Given independent ±1 Bernoulli estimates for
`Ω` Pauli terms each using `ñ` shots, the combined estimator `ĥ = ∑ w_k p̂_k` has variance at most
`∑ w_k² / ñ ≤ B / (D ñ)`. Setting `ñ ≥ B / (D ε² δ)` yields Chebyshev error `≤ ε` with failure
probability `≤ δ` at total shot count `n = Ω ñ ≥ B Ω / (D ε² δ)` per matrix element, and
`M² B Ω / (D ε² δ)` across all `M²` matrix elements. -/
theorem original_noqe_pauli_variance_and_samples {D Ω : ℕ} (hD : 0 < D)
    (w : Fin Ω → ℝ) {B : ℝ} (hB : (D : ℝ) * (∑ k : Fin Ω, w k ^ 2) ≤ B)
    {nTilde : ℝ} (hnT : 0 < nTilde) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∑ k : Fin Ω, w k ^ 2 * (1 / nTilde)) ≤ B / ((D : ℝ) * nTilde) ∧
    (B / ((D : ℝ) * ε ^ 2 * δ) ≤ nTilde →
      (∑ k : Fin Ω, w k ^ 2 * (1 / nTilde)) / ε ^ 2 ≤ δ) ∧
    (B / ((D : ℝ) * ε ^ 2 * δ) ≤ nTilde →
      B * (Ω : ℝ) / ((D : ℝ) * ε ^ 2 * δ) ≤ (Ω : ℝ) * nTilde) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsum : (∑ k : Fin Ω, w k ^ 2) ≤ B / (D : ℝ) := (le_div_iff₀' hDr).mpr hB
  have hvar : (∑ k : Fin Ω, w k ^ 2 * (1 / nTilde)) ≤ B / ((D : ℝ) * nTilde) := by
    rw [← Finset.sum_mul]
    calc
      (∑ k : Fin Ω, w k ^ 2) * (1 / nTilde) ≤ (B / (D : ℝ)) * (1 / nTilde) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = B / ((D : ℝ) * nTilde) := by ring
  refine ⟨hvar, ?_, ?_⟩
  · intro hn
    have hle : B / ((D : ℝ) * nTilde) ≤ ε ^ 2 * δ := by
      rw [div_le_iff₀ (mul_pos hDr hnT)]
      have h1 := (div_le_iff₀ (mul_pos (mul_pos hDr (sq_pos_of_pos hε)) hδ)).mp hn
      linarith
    calc
      (∑ k : Fin Ω, w k ^ 2 * (1 / nTilde)) / ε ^ 2
          ≤ (B / ((D : ℝ) * nTilde)) / ε ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg ε)
      _ ≤ (ε ^ 2 * δ) / ε ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg ε)
      _ = δ := by field_simp [hε.ne']
  · intro hn
    have hΩ : (0 : ℝ) ≤ Ω := Nat.cast_nonneg Ω
    calc
      B * (Ω : ℝ) / ((D : ℝ) * ε ^ 2 * δ)
          = (Ω : ℝ) * (B / ((D : ℝ) * ε ^ 2 * δ)) := by ring
      _ ≤ (Ω : ℝ) * nTilde := mul_le_mul_of_nonneg_left hn hΩ

/-- **Erratum `e002` (Universal Reversed Inequality, Appendix D.2 p. 21 below Eq. (D8))**:
The paper asserts that the `ℓ₁` importance-sampling Pauli bound `(∑ |w_k|)² / ε²` is *larger*
than Eq. (D8) `B Ω / (D ε²)`. By Cauchy–Schwarz, the exact opposite inequality ALWAYS holds:
`(∑_{k : Fin Ω} |w_k|)² / ε² ≤ (Ω / ε²) ∑ w_k² = Ω Tr(H²) / (D ε²) ≤ B Ω / (D ε²)`. -/
theorem erratum_e002_pauli_l1_le_uniform_bound {D Ω : ℕ} (hD : 0 < D)
    (w : Fin Ω → ℝ) {B ε : ℝ} (hB : (D : ℝ) * (∑ k : Fin Ω, w k ^ 2) ≤ B) (hε : 0 < ε) :
    (∑ k : Fin Ω, |w k|) ^ 2 / ε ^ 2 ≤ B * (Ω : ℝ) / ((D : ℝ) * ε ^ 2) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hcs : (∑ k : Fin Ω, |w k|) ^ 2 ≤ (Ω : ℝ) * ∑ k : Fin Ω, w k ^ 2 := by
    have hnn : 0 ≤ ∑ k : Fin Ω, ∑ l : Fin Ω, (|w k| - |w l|) ^ 2 :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
    have hexp : (∑ k : Fin Ω, ∑ l : Fin Ω, (|w k| - |w l|) ^ 2) =
        2 * ((Ω : ℝ) * (∑ k : Fin Ω, w k ^ 2) - (∑ k : Fin Ω, |w k|) ^ 2) := by
      have hterm : ∀ k l : Fin Ω, (|w k| - |w l|) ^ 2 = w k ^ 2 + w l ^ 2 - 2 * (|w k| * |w l|) := by
        intro k l; rw [sub_sq, sq_abs, sq_abs]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsum : (∑ k : Fin Ω, w k ^ 2) ≤ B / (D : ℝ) := (le_div_iff₀' hDr).mpr hB
  have hnum : (∑ k : Fin Ω, |w k|) ^ 2 ≤ B * (Ω : ℝ) / (D : ℝ) := by
    calc
      (∑ k : Fin Ω, |w k|) ^ 2 ≤ (Ω : ℝ) * ∑ k : Fin Ω, w k ^ 2 := hcs
      _ ≤ (Ω : ℝ) * (B / (D : ℝ)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg Ω)
      _ = B * (Ω : ℝ) / (D : ℝ) := by ring
  calc
    (∑ k : Fin Ω, |w k|) ^ 2 / ε ^ 2
        ≤ (B * (Ω : ℝ) / (D : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hnum (sq_pos_of_pos hε).le
    _ = B * (Ω : ℝ) / ((D : ℝ) * ε ^ 2) := by ring

/-- **Erratum `e002` (Strict Separation Witness, Appendix D.2 p. 21)**:
For every `Ω ≥ 2`, `D ≥ 1`, and `ε > 0`, on `w = (1, 0, …, 0)` with exact `B = D ∑ w_k² = D`,
the `ℓ₁` bound equals `1 / ε²` while Eq. (D8) equals `Ω / ε²`, strictly `Ω` times larger. -/
theorem erratum_e002_pauli_strict_gap_witness {D Ω : ℕ} (hD : 0 < D) (hΩ : 2 ≤ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    let w : Fin Ω → ℝ := fun k => if k.val = 0 then 1 else 0
    let B : ℝ := (D : ℝ) * ∑ k : Fin Ω, w k ^ 2
    B = (D : ℝ) ∧
    (∑ k : Fin Ω, |w k|) ^ 2 / ε ^ 2 = 1 / ε ^ 2 ∧
    B * (Ω : ℝ) / ((D : ℝ) * ε ^ 2) = (Ω : ℝ) / ε ^ 2 ∧
    (∑ k : Fin Ω, |w k|) ^ 2 / ε ^ 2 < B * (Ω : ℝ) / ((D : ℝ) * ε ^ 2) := by
  dsimp only
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h0 : (⟨0, by omega⟩ : Fin Ω) ∈ (Finset.univ : Finset (Fin Ω)) := Finset.mem_univ _
  have hsum_sq : (∑ k : Fin Ω, (if k.val = 0 then (1 : ℝ) else 0) ^ 2) = 1 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin Ω)]
    · simp
    · intro k _ hk
      have hne : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
      simp [hne]
    · intro hm; exact absurd h0 hm
  have hsum_abs : (∑ k : Fin Ω, |if k.val = 0 then (1 : ℝ) else 0|) = 1 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin Ω)]
    · simp
    · intro k _ hk
      have hne : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
      simp [hne]
    · intro hm; exact absurd h0 hm
  have hB : (D : ℝ) * (∑ k : Fin Ω, (if k.val = 0 then (1 : ℝ) else 0) ^ 2) = (D : ℝ) := by
    rw [hsum_sq, mul_one]
  refine ⟨hB, ?_, ?_, ?_⟩
  · rw [hsum_abs, one_pow]
  · rw [hB]; field_simp [hDr.ne', hε.ne']
  · rw [hsum_abs, one_pow, hB]
    have hD8 : (D : ℝ) * (Ω : ℝ) / ((D : ℝ) * ε ^ 2) = (Ω : ℝ) / ε ^ 2 := by
      field_simp [hDr.ne', hε.ne']
    rw [hD8]
    apply div_lt_div_of_pos_right _ (sq_pos_of_pos hε)
    have hΩ2 : (2 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩ
    linarith

/-! ## Section 3: Global Clifford Classical Shadows & Lemma 1 (`c006`, Eqs. (12)–(18), (D13)) -/

/-- Global Clifford shadow reconstruction map `M⁻¹(σ) = (D + 1) σ - Tr(σ) I` (Eq. (15)). -/
def cliffordShadowOp {D : ℕ} (σ : Operator D) : Operator D :=
  ((D : ℂ) + 1) • σ - σ.trace • (1 : Operator D)

/-- Global Clifford shadow channel `M(ρ) = (ρ + Tr(ρ) I) / (D + 1)` (Eqs. (13)–(15)). -/
def cliffordChannelOp {D : ℕ} (ρ : Operator D) : Operator D :=
  (((D : ℂ) + 1)⁻¹) • (ρ + ρ.trace • (1 : Operator D))

/-- For any rank-1 projector `σ` (`Tr(σ) = 1`), `cliffordShadowOp σ = (D + 1) σ - I` has trace `1`. -/
theorem cliffordShadowOp_trace_one {D : ℕ} {σ : Operator D} (htr : σ.trace = 1) :
    (cliffordShadowOp σ).trace = 1 := by
  simp only [cliffordShadowOp, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr, one_mul,
    Matrix.trace_one, Fintype.card_fin]
  ring

theorem cliffordShadowOp_isHermitian {D : ℕ} {σ : Operator D} (hσ : σ.IsHermitian) :
    (cliffordShadowOp σ).IsHermitian := by
  have htr : star σ.trace = σ.trace := by rw [← Matrix.trace_conjTranspose, hσ.eq]
  show (((D : ℂ) + 1) • σ - σ.trace • (1 : Operator D))ᴴ =
      ((D : ℂ) + 1) • σ - σ.trace • (1 : Operator D)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    hσ.eq, Matrix.conjTranspose_one, htr]
  simp

/-- Eqs. (13)–(16): Exact two-sided inversion `M⁻¹(M(ρ)) = ρ` and `M(M⁻¹(σ)) = σ` on all
`D × D` complex matrices (`D ≥ 1`). -/
theorem cliffordChannel_inversion {D : ℕ} (hD : 1 ≤ D) (X : Operator D) :
    cliffordShadowOp (cliffordChannelOp X) = X ∧
    cliffordChannelOp (cliffordShadowOp X) = X := by
  have hD1 : (D : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : D + 1 ≠ 0)
  constructor
  · simp only [cliffordShadowOp, cliffordChannelOp, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ext r c
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hD1]; ring
  · simp only [cliffordShadowOp, cliffordChannelOp, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ext r c
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hD1]; ring

/-- Eqs. (12)–(17): For ANY weighted complex projective 2-design `R` (in particular, any global
unitary 2-design or 3-design measurement ensemble via `covariant_unitary2Design_hkp_equivalence`),
the Born-weighted expectation of the rank-1 snapshot `σ_i = R.proj i` equals
`M(ρ) = (ρ + Tr(ρ) I) / (D + 1)`, and the Born-weighted expectation of the classical shadow
`ρ̂_i = (D + 1) σ_i - I` equals `ρ` identically for every matrix `ρ` (and hence `𝔼[Tr(ρ̂ O)] = Tr(ρ O)`). -/
theorem weighted2Design_clifford_channel_and_unbiased {J : Type} [Fintype J] {D : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h2 : IsWeighted2Design R) (ρ : Operator D) :
    (∑ i : J, (E.effect i * ρ).trace • (R.proj i).mat) = cliffordChannelOp ρ ∧
    (∑ i : J, (E.effect i * ρ).trace • cliffordShadowOp (R.proj i).mat) = ρ ∧
    (∀ O : Operator D,
      (∑ i : J, (E.effect i * ρ).trace * (cliffordShadowOp (R.proj i).mat * O).trace) = (ρ * O).trace) := by
  revert ρ
  intro (ρ : Matrix (Fin D) (Fin D) ℂ)
  have hD1 : (D : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : D + 1 ≠ 0)
  have hEm : ∀ i : J, E.effect i = (R.weight i : ℂ) • (R.proj i).mat := fun i => by
    have h := congr_arg Subtype.val (R.effect_eq i)
    ext r c
    have hc := congr_fun (congr_fun h r) c
    change E.effect i r c = ((R.weight i : ℝ) • (R.proj i).mat) r c at hc
    simpa [Matrix.smul_apply, Complex.real_smul] using hc
  have hchan : (∑ i : J, (E.effect i * ρ).trace • (R.proj i).mat) = cliffordChannelOp ρ := by
    ext r c
    have h2entry : ∀ a b : Fin D,
        (∑ i : J, (R.weight i : ℂ) * ((R.proj i).mat a b * (R.proj i).mat r c)) =
        ((1 : ℂ) / ((D : ℂ) + 1)) *
          ((if a = b ∧ r = c then (1 : ℂ) else 0) + (if a = c ∧ r = b then (1 : ℂ) else 0)) := by
      intro a b
      have he := congr_fun (congr_fun h2 (a, r)) (b, c)
      have hc : (r = b ∧ a = c) ↔ (a = c ∧ r = b) := and_comm
      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.add_apply,
        Matrix.one_apply, swapOp, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul, hc] using he
    have hLHS : (∑ i : J, (E.effect i * ρ).trace • (R.proj i).mat) r c =
        ∑ a : Fin D, ∑ b : Fin D, ρ b a *
          (∑ i : J, (R.weight i : ℂ) * ((R.proj i).mat a b * (R.proj i).mat r c)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, hEm]
      calc
        ∑ i : J, (∑ a : Fin D, ∑ b : Fin D, ((R.weight i : ℂ) * (R.proj i).mat a b) * ρ b a) *
            (R.proj i).mat r c
            = ∑ i : J, ∑ a : Fin D, ∑ b : Fin D,
                ρ b a * ((R.weight i : ℂ) * ((R.proj i).mat a b * (R.proj i).mat r c)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin D, ∑ b : Fin D, ∑ i : J,
              ρ b a * ((R.weight i : ℂ) * ((R.proj i).mat a b * (R.proj i).mat r c)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                (Finset.mul_sum _ _ _).symm
    rw [hLHS]
    simp_rw [h2entry]
    have hsum1 : (∑ a : Fin D, ∑ b : Fin D,
        ρ b a * (if a = b ∧ r = c then (1 : ℂ) else 0)) = if r = c then ρ.trace else 0 := by
      by_cases hrc : r = c
      · subst hrc
        simp only [and_true, ite_true]
        trans (∑ a : Fin D, ρ a a)
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rfl
      · simp [hrc]
    have hsum2 : (∑ a : Fin D, ∑ b : Fin D,
        ρ b a * (if a = c ∧ r = b then (1 : ℂ) else 0)) = ρ r c := by
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    calc
      ∑ a : Fin D, ∑ b : Fin D, ρ b a * (((1 : ℂ) / ((D : ℂ) + 1)) *
          ((if a = b ∧ r = c then (1 : ℂ) else 0) + (if a = c ∧ r = b then (1 : ℂ) else 0)))
          = ((1 : ℂ) / ((D : ℂ) + 1)) *
              ((∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = b ∧ r = c then (1 : ℂ) else 0)) +
               (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = c ∧ r = b then (1 : ℂ) else 0))) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ((1 : ℂ) / ((D : ℂ) + 1)) * ((if r = c then ρ.trace else 0) + ρ r c) := by
            rw [hsum1, hsum2]
      _ = cliffordChannelOp ρ r c := by
            simp only [cliffordChannelOp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
              smul_eq_mul, one_div]
            by_cases hrc : r = c <;> simp [hrc, add_comm]
  have hsum_prob : (∑ i : J, (E.effect i * ρ).trace) = ρ.trace := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, E.effect_sum, Matrix.one_mul]
  have hunb : (∑ i : J, (E.effect i * ρ).trace • cliffordShadowOp (R.proj i).mat) = ρ := by
    have hproj_tr : ∀ i : J, (R.proj i).mat.trace = 1 := by
      intro i
      have hc : star (R.proj i).mat.trace = (R.proj i).mat.trace := by
        rw [← Matrix.trace_conjTranspose, (R.proj i).H.eq]
      have hre := Complex.conj_eq_iff_re.mp hc
      have h1 : (R.proj i).mat.trace.re = 1 := R.proj_trace i
      rw [h1] at hre
      simpa using hre.symm
    have hexp : (∑ i : J, (E.effect i * ρ).trace • cliffordShadowOp (R.proj i).mat) =
        ((D : ℂ) + 1) • (∑ i : J, (E.effect i * ρ).trace • (R.proj i).mat) -
        (∑ i : J, (E.effect i * ρ).trace) • (1 : Operator D) := by
      simp only [cliffordShadowOp, hproj_tr, one_smul, smul_sub, Finset.sum_sub_distrib,
        Finset.smul_sum, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, mul_comm]
    rw [hexp, hchan, hsum_prob]
    have hinv := (cliffordChannel_inversion hD ρ).1
    have htr_chan : (cliffordChannelOp ρ).trace = ρ.trace := by
      simp only [cliffordChannelOp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul]
      field_simp [hD1]; ring
    simpa only [cliffordShadowOp, htr_chan] using hinv
  refine ⟨hchan, hunb, ?_⟩
  intro O
  calc
    ∑ i : J, (E.effect i * ρ).trace * (cliffordShadowOp (R.proj i).mat * O).trace
        = ((∑ i : J, (E.effect i * ρ).trace • cliffordShadowOp (R.proj i).mat) * O).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (ρ * O).trace := by rw [hunb]

/-- **Lemma 1 (Appendix D.3 Eq. (D13), Lemma 34 of [50])**:
For EVERY weighted complex projective 3-design `R` in arbitrary dimension `D ≥ 1` (including any
`N`-qubit unitary 3-design / global Clifford ensemble) and EVERY unit-trace matrix `ρ` (`Tr(ρ) = 1`),
the exact second moment of the classical shadow `ρ̂_i = (D + 1) σ_i - I` is:
`𝔼[ρ̂ ⊗ ρ̂] = (I⊗I + I⊗ρ + ρ⊗I) * (((D + 1)/(D + 2)) W - (1/(D + 2)) I⊗I)`. -/
theorem clifford_shadow_second_moment_lemma1 {J : Type} [Fintype J] {D : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    (ρ : Operator D) (hρtr : ρ.trace = 1) :
    (∑ i : J, (E.effect i * ρ).trace •
        (cliffordShadowOp (R.proj i).mat ⊗ₖ cliffordShadowOp (R.proj i).mat)) =
      (((1 : Operator D) ⊗ₖ (1 : Operator D)) +
       ((1 : Operator D) ⊗ₖ ρ) +
       (ρ ⊗ₖ (1 : Operator D))) *
      ((((D : ℂ) + 1) / ((D : ℂ) + 2)) • swapOp (Fin D) -
       ((1 : ℂ) / ((D : ℂ) + 2)) • ((1 : Operator D) ⊗ₖ (1 : Operator D))) := by
  revert ρ hρtr
  intro (ρ : Matrix (Fin D) (Fin D) ℂ) hρtr
  have hD1 : (D : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : D + 1 ≠ 0)
  have hD2 : (D : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : D + 2 ≠ 0)
  have h2 : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
  have hEm : ∀ i : J, E.effect i = (R.weight i : ℂ) • (R.proj i).mat := fun i => by
    have h := congr_arg Subtype.val (R.effect_eq i)
    ext r c
    have hc := congr_fun (congr_fun h r) c
    change E.effect i r c = ((R.weight i : ℝ) • (R.proj i).mat) r c at hc
    simpa [Matrix.smul_apply, Complex.real_smul] using hc
  have hproj_tr : ∀ i : J, (R.proj i).mat.trace = 1 := by
    intro i
    have hc : star (R.proj i).mat.trace = (R.proj i).mat.trace := by
      rw [← Matrix.trace_conjTranspose, (R.proj i).H.eq]
    have hre := Complex.conj_eq_iff_re.mp hc
    have h1 : (R.proj i).mat.trace.re = 1 := R.proj_trace i
    rw [h1] at hre
    simpa using hre.symm
  -- Step 1: Compute 𝔼[σ ⊗ σ] from IsWeighted3Design!
  have hsig2 :
      (∑ i : J, (E.effect i * ρ).trace • ((R.proj i).mat ⊗ₖ (R.proj i).mat)) =
      ((1 : ℂ) / (((D : ℂ) + 1) * ((D : ℂ) + 2))) •
        ((((1 : Operator D) ⊗ₖ (1 : Operator D)) +
          ((1 : Operator D) ⊗ₖ ρ) +
          (ρ ⊗ₖ (1 : Operator D))) *
         (((1 : Operator D) ⊗ₖ (1 : Operator D)) + swapOp (Fin D))) := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    have h3entry : ∀ a b : Fin D,
        (∑ i : J, (R.weight i : ℂ) *
          ((R.proj i).mat a b * (R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂)) =
        ((1 : ℂ) / (((D : ℂ) + 1) * ((D : ℂ) + 2))) *
          ((if a = b ∧ r₁ = c₁ ∧ r₂ = c₂ then (1 : ℂ) else 0) +
           (if a = c₁ ∧ r₁ = b ∧ r₂ = c₂ then (1 : ℂ) else 0) +
           (if a = c₂ ∧ r₁ = c₁ ∧ r₂ = b then (1 : ℂ) else 0) +
           (if a = b ∧ r₁ = c₂ ∧ r₂ = c₁ then (1 : ℂ) else 0) +
           (if a = c₁ ∧ r₁ = c₂ ∧ r₂ = b then (1 : ℂ) else 0) +
           (if a = c₂ ∧ r₁ = b ∧ r₂ = c₁ then (1 : ℂ) else 0)) := by
      intro a b
      have he := congr_fun (congr_fun h3 (a, r₁, r₂)) (b, c₁, c₂)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron3, sym3Proj,
        Matrix.of_apply, Prod.mk.injEq] at he
      have p2 : (r₁ = b ∧ a = c₁ ∧ r₂ = c₂) ↔ (a = c₁ ∧ r₁ = b ∧ r₂ = c₂) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
      have p3 : (r₂ = b ∧ r₁ = c₁ ∧ a = c₂) ↔ (a = c₂ ∧ r₁ = c₁ ∧ r₂ = b) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩⟩
      have p4 : (a = b ∧ r₂ = c₁ ∧ r₁ = c₂) ↔ (a = b ∧ r₁ = c₂ ∧ r₂ = c₁) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
      have p5 : (r₁ = b ∧ r₂ = c₁ ∧ a = c₂) ↔ (a = c₂ ∧ r₁ = b ∧ r₂ = c₁) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩⟩
      have p6 : (r₂ = b ∧ a = c₁ ∧ r₁ = c₂) ↔ (a = c₁ ∧ r₁ = c₂ ∧ r₂ = b) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩⟩
      simp only [p2, p3, p4, p5, p6] at he
      have hc : (6 : ℂ) / (((D : ℂ) + 1) * ((D : ℂ) + 2)) * ((1 : ℂ) / 6) =
          (1 : ℂ) / (((D : ℂ) + 1) * ((D : ℂ) + 2)) := by ring
      rw [he, ← mul_assoc, hc]
      congr 1
      abel
    have hLHS :
        (∑ i : J, (E.effect i * ρ).trace • ((R.proj i).mat ⊗ₖ (R.proj i).mat)) (r₁, r₂) (c₁, c₂) =
        ∑ a : Fin D, ∑ b : Fin D, ρ b a *
          (∑ i : J, (R.weight i : ℂ) *
            ((R.proj i).mat a b * (R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, hEm]
      calc
        ∑ i : J, (∑ a : Fin D, ∑ b : Fin D, ((R.weight i : ℂ) * (R.proj i).mat a b) * ρ b a) *
            ((R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂)
            = ∑ i : J, ∑ a : Fin D, ∑ b : Fin D,
                ρ b a * ((R.weight i : ℂ) *
                  ((R.proj i).mat a b * (R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin D, ∑ b : Fin D, ∑ i : J,
              ρ b a * ((R.weight i : ℂ) *
                ((R.proj i).mat a b * (R.proj i).mat r₁ c₁ * (R.proj i).mat r₂ c₂)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                (Finset.mul_sum _ _ _).symm
    rw [hLHS]
    simp_rw [h3entry]
    -- Helper contractions over (a, b)
    have h_ab : ∀ (P : Prop) [Decidable P],
        (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = b ∧ P then (1 : ℂ) else 0)) =
        if P then 1 else 0 := by
      intro P _
      by_cases hP : P
      · simp only [hP, and_true, ite_true]
        trans (∑ a : Fin D, ρ a a)
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · exact hρtr
      · simp [hP]
    have h_pt : ∀ (u v : Fin D) (P : Prop) [Decidable P],
        (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = u ∧ b = v ∧ P then (1 : ℂ) else 0)) =
        if P then ρ v u else 0 := by
      intro u v P _
      by_cases hP : P
      · simp only [hP, and_true, ite_true]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro b _ hb; simp [hb]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hP]
    have hRHS_entry :
        ((((1 : Operator D) ⊗ₖ (1 : Operator D)) +
          ((1 : Operator D) ⊗ₖ ρ) +
          (ρ ⊗ₖ (1 : Operator D))) *
         (((1 : Operator D) ⊗ₖ (1 : Operator D)) + swapOp (Fin D))) (r₁, r₂) (c₁, c₂) =
        (if r₁ = c₁ ∧ r₂ = c₂ then (1 : ℂ) else 0) +
        (if r₂ = c₂ then ρ r₁ c₁ else 0) +
        (if r₁ = c₁ then ρ r₂ c₂ else 0) +
        (if r₁ = c₂ ∧ r₂ = c₁ then (1 : ℂ) else 0) +
        (if r₁ = c₂ then ρ r₂ c₁ else 0) +
        (if r₂ = c₁ then ρ r₁ c₂ else 0) := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        swapOp, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have hsw_rhs : ∀ x y : Fin D, ((x, y).swap = (c₁, c₂)) ↔ (x = c₂ ∧ y = c₁) :=
        fun x y => by
          change (y, x) = (c₁, c₂) ↔ _
          rw [Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      have hnorm_rhs :
          (∑ x : Fin D, ∑ y : Fin D,
            (((if r₁ = (x, y).1 then (1 : ℂ) else 0) * (if r₂ = (x, y).2 then (1 : ℂ) else 0) +
              (if r₁ = (x, y).1 then (1 : ℂ) else 0) * ρ r₂ (x, y).2 +
              ρ r₁ (x, y).1 * (if r₂ = (x, y).2 then (1 : ℂ) else 0)) *
             ((if (x, y).1 = c₁ then (1 : ℂ) else 0) * (if (x, y).2 = c₂ then (1 : ℂ) else 0) +
              if (x, y).swap = (c₁, c₂) then (1 : ℂ) else 0))) =
          (∑ x : Fin D, ∑ y : Fin D,
            (((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
              (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
              ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
             ((if x = c₁ then (1 : ℂ) else 0) * (if y = c₂ then (1 : ℂ) else 0) +
              if x = c₂ ∧ y = c₁ then (1 : ℂ) else 0))) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        dsimp only
        rw [if_congr (hsw_rhs x y) rfl rfl]
      rw [hnorm_rhs]
      -- Split into I⊗I part (x=c₁, y=c₂) and W part (x=c₂, y=c₁)
      have hsplit : ∀ x y : Fin D,
          ((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
           (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
           ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
          ((if x = c₁ then (1 : ℂ) else 0) * (if y = c₂ then (1 : ℂ) else 0) +
           if x = c₂ ∧ y = c₁ then (1 : ℂ) else 0) =
          (((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
            (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
            ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
           ((if x = c₁ then (1 : ℂ) else 0) * (if y = c₂ then (1 : ℂ) else 0))) +
          (((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
            (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
            ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
           (if x = c₂ ∧ y = c₁ then (1 : ℂ) else 0)) := fun x y => mul_add _ _ _
      have hsum_split : (∑ x : Fin D, ∑ y : Fin D,
          ((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
           (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
           ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
          ((if x = c₁ then (1 : ℂ) else 0) * (if y = c₂ then (1 : ℂ) else 0) +
           if x = c₂ ∧ y = c₁ then (1 : ℂ) else 0)) =
          (∑ x : Fin D, ∑ y : Fin D,
            ((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
             (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
             ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
            ((if x = c₁ then (1 : ℂ) else 0) * (if y = c₂ then (1 : ℂ) else 0))) +
          (∑ x : Fin D, ∑ y : Fin D,
            ((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
             (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
             ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
            (if x = c₂ ∧ y = c₁ then (1 : ℂ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => hsplit x y
      rw [hsum_split]
      have hp1 : (∑ x : Fin D, ∑ y : Fin D,
          ((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
           (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
           ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
          ((if x = c₁ then (1 : ℂ) else 0) * (if y = c₂ then (1 : ℂ) else 0))) =
          (if r₁ = c₁ ∧ r₂ = c₂ then (1 : ℂ) else 0) +
          (if r₁ = c₁ then ρ r₂ c₂ else 0) +
          (if r₂ = c₂ then ρ r₁ c₁ else 0) := by
        rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single c₂]
          · by_cases h1 : r₁ = c₁ <;> by_cases h2 : r₂ = c₂ <;> simp [h1, h2]
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hp2 : (∑ x : Fin D, ∑ y : Fin D,
          ((if r₁ = x then (1 : ℂ) else 0) * (if r₂ = y then (1 : ℂ) else 0) +
           (if r₁ = x then (1 : ℂ) else 0) * ρ r₂ y +
           ρ r₁ x * (if r₂ = y then (1 : ℂ) else 0)) *
          (if x = c₂ ∧ y = c₁ then (1 : ℂ) else 0)) =
          (if r₁ = c₂ ∧ r₂ = c₁ then (1 : ℂ) else 0) +
          (if r₁ = c₂ then ρ r₂ c₁ else 0) +
          (if r₂ = c₁ then ρ r₁ c₂ else 0) := by
        rw [Finset.sum_eq_single c₂]
        · rw [Finset.sum_eq_single c₁]
          · by_cases h1 : r₁ = c₂ <;> by_cases h2 : r₂ = c₁ <;> simp [h1, h2]
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hp1, hp2]; ring
    simp only [Matrix.smul_apply, smul_eq_mul, hRHS_entry]
    have hsplit6 :
        (∑ a : Fin D, ∑ b : Fin D, ρ b a * (((1 : ℂ) / (((D : ℂ) + 1) * ((D : ℂ) + 2))) *
          ((if a = b ∧ r₁ = c₁ ∧ r₂ = c₂ then (1 : ℂ) else 0) +
           (if a = c₁ ∧ r₁ = b ∧ r₂ = c₂ then (1 : ℂ) else 0) +
           (if a = c₂ ∧ r₁ = c₁ ∧ r₂ = b then (1 : ℂ) else 0) +
           (if a = b ∧ r₁ = c₂ ∧ r₂ = c₁ then (1 : ℂ) else 0) +
           (if a = c₁ ∧ r₁ = c₂ ∧ r₂ = b then (1 : ℂ) else 0) +
           (if a = c₂ ∧ r₁ = b ∧ r₂ = c₁ then (1 : ℂ) else 0)))) =
        ((1 : ℂ) / (((D : ℂ) + 1) * ((D : ℂ) + 2))) *
          ((∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = b ∧ (r₁ = c₁ ∧ r₂ = c₂) then (1 : ℂ) else 0)) +
           (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = c₁ ∧ b = r₁ ∧ r₂ = c₂ then (1 : ℂ) else 0)) +
           (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = c₂ ∧ b = r₂ ∧ r₁ = c₁ then (1 : ℂ) else 0)) +
           (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = b ∧ (r₁ = c₂ ∧ r₂ = c₁) then (1 : ℂ) else 0)) +
           (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = c₁ ∧ b = r₂ ∧ r₁ = c₂ then (1 : ℂ) else 0)) +
           (∑ a : Fin D, ∑ b : Fin D, ρ b a * (if a = c₂ ∧ b = r₁ ∧ r₂ = c₁ then (1 : ℂ) else 0))) := by
      have e2 : ∀ a b : Fin D, (a = c₁ ∧ r₁ = b ∧ r₂ = c₂) ↔ (a = c₁ ∧ b = r₁ ∧ r₂ = c₂) :=
        fun _ _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩⟩
      have e3 : ∀ a b : Fin D, (a = c₂ ∧ r₁ = c₁ ∧ r₂ = b) ↔ (a = c₂ ∧ b = r₂ ∧ r₁ = c₁) :=
        fun _ _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3.symm, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2.symm⟩⟩
      have e5 : ∀ a b : Fin D, (a = c₁ ∧ r₁ = c₂ ∧ r₂ = b) ↔ (a = c₁ ∧ b = r₂ ∧ r₁ = c₂) :=
        fun _ _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3.symm, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2.symm⟩⟩
      have e6 : ∀ a b : Fin D, (a = c₂ ∧ r₁ = b ∧ r₂ = c₁) ↔ (a = c₂ ∧ b = r₁ ∧ r₂ = c₁) :=
        fun _ _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩⟩
      conv_rhs =>
        rw [mul_add, mul_add, mul_add, mul_add, mul_add,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs =>
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_congr (e2 a b) rfl rfl, if_congr (e3 a b) rfl rfl,
        if_congr (e5 a b) rfl rfl, if_congr (e6 a b) rfl rfl]
      ring
    rw [hsplit6, h_ab, h_pt, h_pt, h_ab, h_pt, h_pt]
  -- Step 2: Expand ρ̂_i ⊗ ρ̂_i = ((D+1)σ_i - I) ⊗ ((D+1)σ_i - I) and substitute hsig2 + hchan!
  have hchan := (weighted2Design_clifford_channel_and_unbiased hD R h2 ρ).1
  have hsum_prob : (∑ i : J, (E.effect i * ρ).trace) = 1 := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, E.effect_sum, Matrix.one_mul, hρtr]
  have hexpand :
      (∑ i : J, (E.effect i * ρ).trace •
        (cliffordShadowOp (R.proj i).mat ⊗ₖ cliffordShadowOp (R.proj i).mat)) =
      (((D : ℂ) + 1) ^ 2) • (∑ i : J, (E.effect i * ρ).trace • ((R.proj i).mat ⊗ₖ (R.proj i).mat)) -
      ((D : ℂ) + 1) • ((∑ i : J, (E.effect i * ρ).trace • (R.proj i).mat) ⊗ₖ (1 : Operator D)) -
      ((D : ℂ) + 1) • ((1 : Operator D) ⊗ₖ (∑ i : J, (E.effect i * ρ).trace • (R.proj i).mat)) +
      (∑ i : J, (E.effect i * ρ).trace) • ((1 : Operator D) ⊗ₖ (1 : Operator D)) := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, cliffordShadowOp, hproj_tr, one_smul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexpand, hsig2, hchan, hsum_prob]
  have hch_mul : ((D : ℂ) + 1) • cliffordChannelOp ρ = ρ + (1 : Operator D) := by
    simp only [cliffordChannelOp, hρtr, one_smul, smul_smul, mul_inv_cancel₀ hD1, one_smul]
  have hL1 : ((D : ℂ) + 1) • (cliffordChannelOp ρ ⊗ₖ (1 : Operator D)) =
      (ρ ⊗ₖ (1 : Operator D)) + ((1 : Operator D) ⊗ₖ (1 : Operator D)) := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    have := congr_fun (congr_fun hch_mul r₁) c₁
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at this ⊢
    rw [← mul_assoc, this]; ring
  have hL2 : ((D : ℂ) + 1) • ((1 : Operator D) ⊗ₖ cliffordChannelOp ρ) =
      ((1 : Operator D) ⊗ₖ ρ) + ((1 : Operator D) ⊗ₖ (1 : Operator D)) := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    have := congr_fun (congr_fun hch_mul r₂) c₂
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at this ⊢
    have hmul : ((D : ℂ) + 1) * ((1 : Operator D) r₁ c₁ * cliffordChannelOp ρ r₂ c₂) =
        (1 : Operator D) r₁ c₁ * (((D : ℂ) + 1) * cliffordChannelOp ρ r₂ c₂) := by ring
    rw [hmul, this]; ring
  rw [hL1, hL2, smul_smul, one_smul]
  set A : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    ((1 : Operator D) ⊗ₖ (1 : Operator D)) + ((1 : Operator D) ⊗ₖ ρ) + (ρ ⊗ₖ (1 : Operator D))
  set I2 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := (1 : Operator D) ⊗ₖ (1 : Operator D)
  have hI2_mul : A * I2 = A := by
    have hI2_eq : I2 = (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) := by
      ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp [I2, Matrix.one_apply, Prod.mk.injEq]
    rw [hI2_eq, Matrix.mul_one]
  have hcoeff : ((D : ℂ) + 1) ^ 2 * ((1 : ℂ) / (((D : ℂ) + 1) * ((D : ℂ) + 2))) =
      ((D : ℂ) + 1) / ((D : ℂ) + 2) := by
    field_simp [hD1, hD2]
  rw [hcoeff]
  have hlin :
      (((D : ℂ) + 1) / ((D : ℂ) + 2)) • (A * (I2 + swapOp (Fin D))) -
      ((ρ ⊗ₖ (1 : Operator D)) + I2) -
      (((1 : Operator D) ⊗ₖ ρ) + I2) + I2 =
      A * ((((D : ℂ) + 1) / ((D : ℂ) + 2)) • swapOp (Fin D) -
           ((1 : ℂ) / ((D : ℂ) + 2)) • I2) := by
    rw [Matrix.mul_add, hI2_mul, smul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hI2_mul]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A, I2]
    field_simp [hD2]; ring
  exact hlin

/-- Exact superoperator `𝒦_ρ(X) := 𝔼[ρ̂ X ρ̂]` induced by Lemma 1 (Eq. (D13)):
`𝒦_ρ(X) = ((D + 1)/(D + 2)) (Tr(X) I + Tr(ρ X) I + Tr(X) ρ) - (1/(D + 2)) (X + X ρ + ρ X)`. -/
def cliffordSandwichOp {D : ℕ} (ρ X : Operator D) : Operator D :=
  (((D : ℂ) + 1) / ((D : ℂ) + 2)) •
    (X.trace • (1 : Operator D) + (ρ * X).trace • (1 : Operator D) + X.trace • ρ) -
  ((1 : ℂ) / ((D : ℂ) + 2)) • (X + X * ρ + ρ * X)

/-- Exact closed-form evaluation `𝔼[ρ̂_i X ρ̂_i] = cliffordSandwichOp ρ X` for every weighted
complex projective 3-design `R`, unit-trace `ρ`, and arbitrary `D × D` matrix `X`. -/
theorem clifford_shadow_sandwich_exact {J : Type} [Fintype J] {D : ℕ} (hD : 1 ≤ D)
    {E : FinitePOVM J D} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    (ρ : Operator D) (hρtr : ρ.trace = 1) (X : Operator D) :
    (∑ i : J, (E.effect i * ρ).trace •
        (cliffordShadowOp (R.proj i).mat * X * cliffordShadowOp (R.proj i).mat)) =
      cliffordSandwichOp ρ X := by
  revert ρ hρtr X
  intro (ρ : Matrix (Fin D) (Fin D) ℂ) hρtr (X : Matrix (Fin D) (Fin D) ℂ)
  have hlem := clifford_shadow_second_moment_lemma1 hD R h3 ρ hρtr
  ext a d
  -- Read (a, y; u, d) entry of hlem and contract with X u y
  have hLHS :
      (∑ i : J, (E.effect i * ρ).trace •
        (cliffordShadowOp (R.proj i).mat * X * cliffordShadowOp (R.proj i).mat)) a d =
      ∑ u : Fin D, ∑ y : Fin D, X u y *
        (∑ i : J, (E.effect i * ρ).trace •
          (cliffordShadowOp (R.proj i).mat ⊗ₖ cliffordShadowOp (R.proj i).mat)) (a, y) (u, d) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul]
    calc
      ∑ i : J, (E.effect i * ρ).trace *
          ∑ y : Fin D, (∑ u : Fin D, cliffordShadowOp (R.proj i).mat a u * X u y) *
            cliffordShadowOp (R.proj i).mat y d
          = ∑ i : J, ∑ u : Fin D, ∑ y : Fin D,
              X u y * ((E.effect i * ρ).trace *
                (cliffordShadowOp (R.proj i).mat a u * cliffordShadowOp (R.proj i).mat y d)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            trans (∑ y : Fin D, ∑ u : Fin D,
                X u y * ((E.effect i * ρ).trace *
                  (cliffordShadowOp (R.proj i).mat a u * cliffordShadowOp (R.proj i).mat y d)))
            · refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring
            · rw [Finset.sum_comm]
      _ = ∑ u : Fin D, ∑ y : Fin D, ∑ i : J,
            X u y * ((E.effect i * ρ).trace *
              (cliffordShadowOp (R.proj i).mat a u * cliffordShadowOp (R.proj i).mat y d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ =>
              (Finset.mul_sum _ _ _).symm
  rw [hLHS, hlem]
  -- Evaluate the RHS entry of Lemma 1 at (a, y; u, d)
  have hE2_entry : ∀ u y : Fin D,
      ((((1 : Operator D) ⊗ₖ (1 : Operator D)) +
        ((1 : Operator D) ⊗ₖ ρ) +
        (ρ ⊗ₖ (1 : Operator D))) *
       ((((D : ℂ) + 1) / ((D : ℂ) + 2)) • swapOp (Fin D) -
        ((1 : ℂ) / ((D : ℂ) + 2)) • ((1 : Operator D) ⊗ₖ (1 : Operator D)))) (a, y) (u, d) =
      (((D : ℂ) + 1) / ((D : ℂ) + 2)) *
        ((if a = d ∧ y = u then (1 : ℂ) else 0) +
         (if a = d then ρ y u else 0) +
         (if y = u then ρ a d else 0)) -
      ((1 : ℂ) / ((D : ℂ) + 2)) *
        ((if a = u ∧ y = d then (1 : ℂ) else 0) +
         (if a = u then ρ y d else 0) +
         (if y = d then ρ a u else 0)) := by
    intro u y
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hsw_e2 : ∀ p q : Fin D, ((p, q).swap = (u, d)) ↔ (p = d ∧ q = u) :=
      fun p q => by
        change (q, p) = (u, d) ↔ _
        rw [Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    have hnorm_e2 :
        (∑ p : Fin D, ∑ q : Fin D,
          (((if a = (p, q).1 then (1 : ℂ) else 0) * (if y = (p, q).2 then (1 : ℂ) else 0) +
            (if a = (p, q).1 then (1 : ℂ) else 0) * ρ y (p, q).2 +
            ρ a (p, q).1 * (if y = (p, q).2 then (1 : ℂ) else 0)) *
           ((((D : ℂ) + 1) / ((D : ℂ) + 2)) * (if (p, q).swap = (u, d) then (1 : ℂ) else 0) -
            ((1 : ℂ) / ((D : ℂ) + 2)) * ((if (p, q).1 = u then (1 : ℂ) else 0) * (if (p, q).2 = d then (1 : ℂ) else 0))))) =
        (∑ p : Fin D, ∑ q : Fin D,
          (((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
            (if a = p then (1 : ℂ) else 0) * ρ y q +
            ρ a p * (if y = q then (1 : ℂ) else 0)) *
           ((((D : ℂ) + 1) / ((D : ℂ) + 2)) * (if p = d ∧ q = u then (1 : ℂ) else 0) -
            ((1 : ℂ) / ((D : ℂ) + 2)) * ((if p = u then (1 : ℂ) else 0) * (if q = d then (1 : ℂ) else 0))))) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      dsimp only
      rw [if_congr (hsw_e2 p q) rfl rfl]
    rw [hnorm_e2]
    have hsp : ∀ p q : Fin D,
        ((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
         (if a = p then (1 : ℂ) else 0) * ρ y q +
         ρ a p * (if y = q then (1 : ℂ) else 0)) *
        ((((D : ℂ) + 1) / ((D : ℂ) + 2)) * (if p = d ∧ q = u then (1 : ℂ) else 0) -
         ((1 : ℂ) / ((D : ℂ) + 2)) * ((if p = u then (1 : ℂ) else 0) * (if q = d then (1 : ℂ) else 0))) =
        (((D : ℂ) + 1) / ((D : ℂ) + 2)) *
          (((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
            (if a = p then (1 : ℂ) else 0) * ρ y q +
            ρ a p * (if y = q then (1 : ℂ) else 0)) * (if p = d ∧ q = u then (1 : ℂ) else 0)) -
        ((1 : ℂ) / ((D : ℂ) + 2)) *
          (((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
            (if a = p then (1 : ℂ) else 0) * ρ y q +
            ρ a p * (if y = q then (1 : ℂ) else 0)) *
           ((if p = u then (1 : ℂ) else 0) * (if q = d then (1 : ℂ) else 0))) := fun p q => by ring
    have hsum_sp : (∑ p : Fin D, ∑ q : Fin D,
        ((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
         (if a = p then (1 : ℂ) else 0) * ρ y q +
         ρ a p * (if y = q then (1 : ℂ) else 0)) *
        ((((D : ℂ) + 1) / ((D : ℂ) + 2)) * (if p = d ∧ q = u then (1 : ℂ) else 0) -
         ((1 : ℂ) / ((D : ℂ) + 2)) * ((if p = u then (1 : ℂ) else 0) * (if q = d then (1 : ℂ) else 0)))) =
        (((D : ℂ) + 1) / ((D : ℂ) + 2)) *
          (∑ p : Fin D, ∑ q : Fin D,
            ((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
             (if a = p then (1 : ℂ) else 0) * ρ y q +
             ρ a p * (if y = q then (1 : ℂ) else 0)) * (if p = d ∧ q = u then (1 : ℂ) else 0)) -
        ((1 : ℂ) / ((D : ℂ) + 2)) *
          (∑ p : Fin D, ∑ q : Fin D,
            ((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
             (if a = p then (1 : ℂ) else 0) * ρ y q +
             ρ a p * (if y = q then (1 : ℂ) else 0)) *
            ((if p = u then (1 : ℂ) else 0) * (if q = d then (1 : ℂ) else 0))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => hsp p q
    rw [hsum_sp]
    have ht1 : (∑ p : Fin D, ∑ q : Fin D,
        ((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
         (if a = p then (1 : ℂ) else 0) * ρ y q +
         ρ a p * (if y = q then (1 : ℂ) else 0)) * (if p = d ∧ q = u then (1 : ℂ) else 0)) =
        (if a = d ∧ y = u then (1 : ℂ) else 0) +
        (if a = d then ρ y u else 0) +
        (if y = u then ρ a d else 0) := by
      rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single u]
        · by_cases h1 : a = d <;> by_cases h2 : y = u <;> simp [h1, h2]
        · intro q _ hq; simp [hq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by simp [hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have ht2 : (∑ p : Fin D, ∑ q : Fin D,
        ((if a = p then (1 : ℂ) else 0) * (if y = q then (1 : ℂ) else 0) +
         (if a = p then (1 : ℂ) else 0) * ρ y q +
         ρ a p * (if y = q then (1 : ℂ) else 0)) *
        ((if p = u then (1 : ℂ) else 0) * (if q = d then (1 : ℂ) else 0))) =
        (if a = u ∧ y = d then (1 : ℂ) else 0) +
        (if a = u then ρ y d else 0) +
        (if y = d then ρ a u else 0) := by
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single d]
        · by_cases h1 : a = u <;> by_cases h2 : y = d <;> simp [h1, h2]
        · intro q _ hq; simp [hq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by simp [hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [ht1, ht2]
  simp_rw [hE2_entry]
  -- Contract each of the 6 sums with X u y
  have hs1 : (∑ u : Fin D, ∑ y : Fin D, X u y * (if a = d ∧ y = u then (1 : ℂ) else 0)) =
      if a = d then X.trace else 0 := by
    by_cases had : a = d
    · subst had
      simp only [true_and, ite_true]
      trans (∑ u : Fin D, X u u)
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rfl
    · simp [had]
  have hs2 : (∑ u : Fin D, ∑ y : Fin D, X u y * (if a = d then ρ y u else 0)) =
      if a = d then (ρ * X).trace else 0 := by
    by_cases had : a = d
    · subst had
      simp only [ite_true, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => mul_comm _ _
    · simp [had]
  have hs3 : (∑ u : Fin D, ∑ y : Fin D, X u y * (if y = u then ρ a d else 0)) =
      X.trace * ρ a d := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp
    · intro y _ hy; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs4 : (∑ u : Fin D, ∑ y : Fin D, X u y * (if a = u ∧ y = d then (1 : ℂ) else 0)) = X a d := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single d]
      · simp
      · intro y _ hy; simp [hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u _ hu; exact Finset.sum_eq_zero fun y _ => by simp [hu.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs5 : (∑ u : Fin D, ∑ y : Fin D, X u y * (if a = u then ρ y d else 0)) = (X * ρ) a d := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro u _ hu; exact Finset.sum_eq_zero fun y _ => by simp [hu.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs6 : (∑ u : Fin D, ∑ y : Fin D, X u y * (if y = d then ρ a u else 0)) = (ρ * X) a d := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single d]
    · simp [mul_comm]
    · intro y _ hy; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc
    ∑ u : Fin D, ∑ y : Fin D,
        X u y * ((((D : ℂ) + 1) / ((D : ℂ) + 2)) *
          ((if a = d ∧ y = u then (1 : ℂ) else 0) +
           (if a = d then ρ y u else 0) +
           (if y = u then ρ a d else 0)) -
         ((1 : ℂ) / ((D : ℂ) + 2)) *
          ((if a = u ∧ y = d then (1 : ℂ) else 0) +
           (if a = u then ρ y d else 0) +
           (if y = d then ρ a u else 0)))
        = (((D : ℂ) + 1) / ((D : ℂ) + 2)) *
            ((∑ u : Fin D, ∑ y : Fin D, X u y * (if a = d ∧ y = u then (1 : ℂ) else 0)) +
             (∑ u : Fin D, ∑ y : Fin D, X u y * (if a = d then ρ y u else 0)) +
             (∑ u : Fin D, ∑ y : Fin D, X u y * (if y = u then ρ a d else 0))) -
          ((1 : ℂ) / ((D : ℂ) + 2)) *
            ((∑ u : Fin D, ∑ y : Fin D, X u y * (if a = u ∧ y = d then (1 : ℂ) else 0)) +
             (∑ u : Fin D, ∑ y : Fin D, X u y * (if a = u then ρ y d else 0)) +
             (∑ u : Fin D, ∑ y : Fin D, X u y * (if y = d then ρ a u else 0))) := by
          conv_rhs =>
            rw [mul_add, mul_add, mul_add, mul_add,
              Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          conv_rhs =>
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
    _ = (((D : ℂ) + 1) / ((D : ℂ) + 2)) *
          ((if a = d then X.trace else 0) + (if a = d then (ρ * X).trace else 0) + X.trace * ρ a d) -
        ((1 : ℂ) / ((D : ℂ) + 2)) * (X a d + (X * ρ) a d + (ρ * X) a d) := by
          rw [hs1, hs2, hs3, hs4, hs5, hs6]
    _ = cliffordSandwichOp ρ X a d := by
          simp only [cliffordSandwichOp, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
          by_cases had : a = d <;> simp [had]

/-- Section III.B Eq. (18): For any weighted 3-design (e.g., global Clifford shadows) and any
family of `K` traceless Hermitian observables with `‖O_l‖_HS² ≤ B`, the shared-record
median-of-means estimator uses `medianShotBudget K (3 * B) ε δ = O(log(K/δ) B / ε²)` fresh
copies to estimate all `K` expectation values simultaneously within additive error `ε`. -/
theorem clifford_linear_m1_sample_complexity {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {D : ℕ} (hD : 1 ≤ D) {E : FinitePOVM J D}
    (R : RankOneDecomp E) (h3 : IsWeighted3Design R) {ρ : Operator D} (hρ : IsDensityOperator ρ)
    (Os : Z → HermitianMat (Fin D) ℂ) (htr0 : ∀ z, (Os z).trace = 0)
    {B ε δ : ℝ} (hO : ∀ z, ‖Os z‖ ^ 2 ≤ B) (hε : 0 < ε) (hδ : 0 < δ) :
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hD R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hD R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (D : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < D))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let m := medianBlockSize (3 * B) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (fun i => ⟪Os z, D_can i⟫_ℝ) r m record -
          ⟪Os z, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw E ρ hρ) r m).prob record) ≤ δ :=
  weighted3Design_dim_independent_sample_complexity hD R h3 hρ Os htr0 hO hε hδ

/-! ## Section 4: Vacuum-Anchored Auxiliary States, Overlaps, Repaired Eq. (24) & Erratum `e001` (`c002`) -/

/-- Vacuum-anchored real auxiliary state `|ψ^R⟩ = (|vac⟩ + |ψ⟩)/√2` (Eq. (19)). -/
def auxRealKet {D : ℕ} (vac ψ : Fin D → ℂ) : Fin D → ℂ :=
  fun x => ((Real.sqrt 2 : ℂ)⁻¹) * (vac x + ψ x)

/-- Vacuum-anchored imaginary auxiliary state `|ψ^I⟩ = (|vac⟩ + i|ψ⟩)/√2` (Eq. (19)). -/
def auxImagKet {D : ℕ} (vac ψ : Fin D → ℂ) : Fin D → ℂ :=
  fun x => ((Real.sqrt 2 : ℂ)⁻¹) * (vac x + Complex.I * ψ x)

theorem auxRealKet_inner {D : ℕ} {vac ψi ψj : Fin D → ℂ}
    (hvac : IsUnitKet vac) (hi : ketInner vac ψi = 0) (hj : ketInner vac ψj = 0) :
    ketInner (auxRealKet vac ψi) (auxRealKet vac ψj) = (1 + ketInner ψi ψj) / 2 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hi' : ketInner ψi vac = 0 := by
    rw [← ketInner_conj_symm, hi, star_zero]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [ketInner, auxRealKet, star_mul', star_add, hstar]
  calc
    ∑ x : Fin D, ((Real.sqrt 2 : ℂ)⁻¹ * (star (vac x) + star (ψi x))) *
        ((Real.sqrt 2 : ℂ)⁻¹ * (vac x + ψj x))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (ketInner vac vac + ketInner vac ψj + ketInner ψi vac + ketInner ψi ψj) := by
          simp only [ketInner]
          rw [mul_add, mul_add, mul_add]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (1 + ketInner ψi ψj) / 2 := by
          rw [hsq, hvac, hj, hi']; ring

theorem auxImagKet_inner_auxReal {D : ℕ} {vac ψi ψj : Fin D → ℂ}
    (hvac : IsUnitKet vac) (hi : ketInner vac ψi = 0) (hj : ketInner vac ψj = 0) :
    ketInner (auxImagKet vac ψi) (auxRealKet vac ψj) = (1 - Complex.I * ketInner ψi ψj) / 2 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hi' : ketInner ψi vac = 0 := by
    rw [← ketInner_conj_symm, hi, star_zero]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [ketInner, auxImagKet, auxRealKet, star_mul', star_add, hstar]
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstarI]
  calc
    ∑ x : Fin D, ((Real.sqrt 2 : ℂ)⁻¹ * (star (vac x) + -Complex.I * star (ψi x))) *
        ((Real.sqrt 2 : ℂ)⁻¹ * (vac x + ψj x))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (ketInner vac vac + ketInner vac ψj - Complex.I * ketInner ψi vac -
             Complex.I * ketInner ψi ψj) := by
          simp only [ketInner]
          rw [mul_sub, mul_sub, mul_add]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (1 - Complex.I * ketInner ψi ψj) / 2 := by
          rw [hsq, hvac, hj, hi']; ring

/-- Eq. (20) & Fig. 3: Any particle-conserving unitary `U` fixing the vacuum (`U |vac⟩ = |vac⟩`)
maps the GHZ-anchored superposition `(|vac⟩ + |ψ_HF⟩)/√2` directly to `|ψ^R⟩ = (|vac⟩ + U|ψ_HF⟩)/√2`
and `(|vac⟩ + i|ψ_HF⟩)/√2` directly to `|ψ^I⟩ = (|vac⟩ + i U|ψ_HF⟩)/√2`. -/
theorem particle_conserving_ucc_prepares_aux {D : ℕ} (U : Operator D) (vac ψHF : Fin D → ℂ)
    (hvac : U *ᵥ vac = vac) :
    U *ᵥ auxRealKet vac ψHF = auxRealKet vac (U *ᵥ ψHF) ∧
    U *ᵥ auxImagKet vac ψHF = auxImagKet vac (U *ᵥ ψHF) := by
  constructor
  · ext x
    simp only [auxRealKet, Matrix.mulVec, dotProduct]
    have h1 : (∑ j : Fin D, U x j * ((Real.sqrt 2 : ℂ)⁻¹ * (vac j + ψHF j))) =
        (Real.sqrt 2 : ℂ)⁻¹ * ((U *ᵥ vac) x + (U *ᵥ ψHF) x) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hvac]; rfl
  · ext x
    simp only [auxImagKet, Matrix.mulVec, dotProduct]
    have h1 : (∑ j : Fin D, U x j * ((Real.sqrt 2 : ℂ)⁻¹ * (vac j + Complex.I * ψHF j))) =
        (Real.sqrt 2 : ℂ)⁻¹ * ((U *ᵥ vac) x + Complex.I * (U *ᵥ ψHF) x) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hvac]; rfl

/-- Eqs. (21)–(23) & Appendix B Eqs. (B1)–(B2): Exact state-level density-matrix overlap
reconstruction from reference states `|ψ_i⟩, |ψ_j⟩` and vacuum-anchored auxiliary states
`|ψ_i^R⟩, |ψ_i^I⟩, |ψ_j^R⟩`, directly bridging to preserved `AuxiliaryOverlap`. -/
theorem auxiliary_density_overlap_reconstruction {D : ℕ} {vac ψi ψj : Fin D → ℂ}
    (hvac : IsUnitKet vac) (hi : ketInner vac ψi = 0) (hj : ketInner vac ψj = 0) :
    let Sij := ketInner ψi ψj
    ((pureProj ψi * pureProj ψj).trace).re = Complex.normSq Sij ∧
    2 * ((pureProj (auxRealKet vac ψi) * pureProj (auxRealKet vac ψj)).trace).re -
      (1 / 2 : ℝ) * (1 + ((pureProj ψi * pureProj ψj).trace).re) = Sij.re ∧
    2 * ((pureProj (auxImagKet vac ψi) * pureProj (auxRealKet vac ψj)).trace).re -
      (1 / 2 : ℝ) * (1 + ((pureProj ψi * pureProj ψj).trace).re) = Sij.im := by
  dsimp only
  rw [trace_pureProj_mul_pureProj, trace_pureProj_mul_pureProj, trace_pureProj_mul_pureProj,
    auxRealKet_inner hvac hi hj, auxImagKet_inner_auxReal hvac hi hj]
  simp only [Complex.ofReal_re]
  exact ⟨trivial, real_auxiliary_overlap (ketInner ψi ψj), imaginary_auxiliary_overlap (ketInner ψi ψj)⟩

/-- Independent shadow unbiasedness for bilinear trace functionals `Tr(ρ̂_i ρ̂_j O)`:
for ANY two independent weighted 2-design shadow ensembles on `ρ_i` and `ρ_j`, replacing
`ρ_i, ρ_j` by their shadow estimators yields an unbiased estimator of `Tr(ρ_i ρ_j O)`. -/
theorem independent_shadow_bilinear_unbiased {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    {D : ℕ} (hD : 1 ≤ D)
    {E₁ : FinitePOVM J₁ D} (R₁ : RankOneDecomp E₁) (h2₁ : IsWeighted2Design R₁)
    {E₂ : FinitePOVM J₂ D} (R₂ : RankOneDecomp E₂) (h2₂ : IsWeighted2Design R₂)
    (ρi ρj O : Operator D) :
    (∑ a : J₁, ∑ b : J₂,
      (E₁.effect a * ρi).trace * (E₂.effect b * ρj).trace *
      (cliffordShadowOp (R₁.proj a).mat * cliffordShadowOp (R₂.proj b).mat * O).trace) =
    (ρi * ρj * O).trace := by
  have hunb1 := (weighted2Design_clifford_channel_and_unbiased hD R₁ h2₁ ρi).2.1
  have hunb2 := (weighted2Design_clifford_channel_and_unbiased hD R₂ h2₂ ρj).2.1
  calc
    ∑ a : J₁, ∑ b : J₂,
        (E₁.effect a * ρi).trace * (E₂.effect b * ρj).trace *
        (cliffordShadowOp (R₁.proj a).mat * cliffordShadowOp (R₂.proj b).mat * O).trace
        = ((∑ a : J₁, (E₁.effect a * ρi).trace • cliffordShadowOp (R₁.proj a).mat) *
           (∑ b : J₂, (E₂.effect b * ρj).trace • cliffordShadowOp (R₂.proj b).mat) * O).trace := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = (ρi * ρj * O).trace := by rw [hunb1, hunb2]

/-- **Repaired Eq. (24) (§IV.B p. 6)**:
For arbitrary states `|ψ_i⟩, |ψ_j⟩` and any Hermitian Hamiltonian `H`:
1. `Tr(|ψ_i⟩⟨ψ_i| |ψ_j⟩⟨ψ_j| H) = S_{ij} H_{ji} = S_{ij} (H_{ij})^*` (NOT `H_{ij} S_{ij}`);
2. `Tr(|ψ_j⟩⟨ψ_j| |ψ_i⟩⟨ψ_i| H) = (S_{ij})^* H_{ij}`;
3. Whenever `S_{ij} ≠ 0`, `H_{ij} = Tr(|ψ_j⟩⟨ψ_j| |ψ_i⟩⟨ψ_i| H) / (S_{ij})^* = star (Tr(|ψ_i⟩⟨ψ_i| |ψ_j⟩⟨ψ_j| H) / S_{ij})`. -/
theorem repaired_hamiltonian_trace_eq {D : ℕ} (ψi ψj : Fin D → ℂ)
    {H : Operator D} (hH : H.IsHermitian) :
    let Sij := ketInner ψi ψj
    let Hij := braKetOp ψi H ψj
    (pureProj ψi * pureProj ψj * H).trace = Sij * star Hij ∧
    (pureProj ψj * pureProj ψi * H).trace = star Sij * Hij ∧
    (Sij ≠ 0 →
      (pureProj ψj * pureProj ψi * H).trace / star Sij = Hij ∧
      star ((pureProj ψi * pureProj ψj * H).trace / Sij) = Hij) := by
  dsimp only
  have h1 : (pureProj ψi * pureProj ψj * H).trace = ketInner ψi ψj * star (braKetOp ψi H ψj) := by
    rw [trace_pureProj_mul_pureProj_mul_op, braKetOp_conj_symm hH ψi ψj]
  have h2 : (pureProj ψj * pureProj ψi * H).trace = star (ketInner ψi ψj) * braKetOp ψi H ψj := by
    rw [trace_pureProj_mul_pureProj_mul_op, ketInner_conj_symm ψi ψj]
  refine ⟨h1, h2, fun hne => ?_⟩
  have hne' : star (ketInner ψi ψj) ≠ 0 := star_ne_zero.mpr hne
  constructor
  · rw [h2, mul_div_cancel_left₀ _ hne']
  · rw [h1, mul_div_cancel_left₀ _ hne, star_star]

/-- **Repaired Zero-Overlap Auxiliary Hamiltonian Recovery (§IV.B)**:
When `H` preserves particle number relative to the vacuum (`⟨vac|H|ψ_i⟩ = ⟨vac|H|ψ_j⟩ = 0`,
`⟨vac|ψ_i⟩ = ⟨vac|ψ_j⟩ = 0`), the auxiliary density trace satisfies
`Tr(|ψ_j^R⟩⟨ψ_j^R| |ψ_i^R⟩⟨ψ_i^R| H) = (1 / 4) (1 + S_{ij}^*) (⟨vac|H|vac⟩ + H_{ij})`,
which remains nonsingular and recovers `H_{ij}` even at exact orthogonality `S_{ij} = 0`! -/
theorem auxiliary_hamiltonian_recovery_zero_overlap {D : ℕ} {vac ψi ψj : Fin D → ℂ}
    {H : Operator D} (hH : H.IsHermitian)
    (hvac : IsUnitKet vac) (hi : ketInner vac ψi = 0) (hj : ketInner vac ψj = 0)
    (hHi : braKetOp vac H ψi = 0) (hHj : braKetOp vac H ψj = 0) :
    (pureProj (auxRealKet vac ψj) * pureProj (auxRealKet vac ψi) * H).trace =
      ((1 : ℂ) / 4) * (1 + star (ketInner ψi ψj)) * (braKetOp vac H vac + braKetOp ψi H ψj) ∧
    (ketInner ψi ψj = 0 →
      4 * (pureProj (auxRealKet vac ψj) * pureProj (auxRealKet vac ψi) * H).trace -
        braKetOp vac H vac = braKetOp ψi H ψj) := by
  have hHi' : braKetOp ψi H vac = 0 := by rw [← braKetOp_conj_symm hH vac ψi, hHi, star_zero]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hbk : braKetOp (auxRealKet vac ψi) H (auxRealKet vac ψj) =
      (braKetOp vac H vac + braKetOp ψi H ψj) / 2 := by
    simp only [braKetOp, auxRealKet, star_mul', star_add, hstar]
    calc
      ∑ x : Fin D, ∑ y : Fin D,
          ((Real.sqrt 2 : ℂ)⁻¹ * (star (vac x) + star (ψi x))) * H x y *
            ((Real.sqrt 2 : ℂ)⁻¹ * (vac y + ψj y))
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
              (braKetOp vac H vac + braKetOp vac H ψj + braKetOp ψi H vac + braKetOp ψi H ψj) := by
            simp only [braKetOp]
            rw [mul_add, mul_add, mul_add]
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = (braKetOp vac H vac + braKetOp ψi H ψj) / 2 := by
            rw [hsq, hHj, hHi']; ring
  have hmain : (pureProj (auxRealKet vac ψj) * pureProj (auxRealKet vac ψi) * H).trace =
      ((1 : ℂ) / 4) * (1 + star (ketInner ψi ψj)) * (braKetOp vac H vac + braKetOp ψi H ψj) := by
    rw [trace_pureProj_mul_pureProj_mul_op, auxRealKet_inner hvac hj hi, hbk, ← ketInner_conj_symm]
    ring
  refine ⟨hmain, fun h0 => ?_⟩
  rw [hmain, h0, star_zero]
  ring

/-- **Erratum `e001` (Complex-Conjugation Counterexample to Printed Eq. (24), §IV.B p. 6)**:
For `|ψ_i⟩ = |0⟩`, `|ψ_j⟩ = (|0⟩ + i|1⟩)/√2`, and Hermitian Pauli `H = X`, we have
`S_{ij} = 1/√2`, `H_{ij} = i/√2`, so printed LHS `H_{ij} S_{ij} = +i/2`, whereas printed RHS
`Tr(|ψ_i⟩⟨ψ_i| |ψ_j⟩⟨ψ_j| H) = -i/2 ≠ +i/2`. -/
theorem erratum_e001_eq24_conjugation_refutation :
    let ψi : Fin 2 → ℂ := ![1, 0]
    let ψj : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹]
    let H : Operator 2 := !![0, 1; 1, 0]
    IsUnitKet ψi ∧ IsUnitKet ψj ∧ H.IsHermitian ∧
    ketInner ψi ψj ≠ 0 ∧
    braKetOp ψi H ψj * ketInner ψi ψj = Complex.I / 2 ∧
    (pureProj ψi * pureProj ψj * H).trace = -Complex.I / 2 ∧
    braKetOp ψi H ψj * ketInner ψi ψj ≠ (pureProj ψi * pureProj ψj * H).trace := by
  dsimp only
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h1 : IsUnitKet (![1, 0] : Fin 2 → ℂ) := by
    simp [IsUnitKet, ketInner, Fin.sum_univ_two]
  have h2 : IsUnitKet (![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹] : Fin 2 → ℂ) := by
    simp only [IsUnitKet, ketInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_mul', hstar]
    have hstarI : star Complex.I = -Complex.I := by simp
    rw [hstarI]
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
          -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹)
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 - Complex.I ^ 2) := by ring
      _ = 1 := by rw [hsq, Complex.I_sq]; norm_num
  have hH : (!![(0 : ℂ), 1; 1, 0]).IsHermitian := by
    ext r c; fin_cases r <;> fin_cases c <;> simp
  have hS : ketInner (![1, 0] : Fin 2 → ℂ)
      ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹] = (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [ketInner, Fin.sum_univ_two]
  have hHS : braKetOp (![1, 0] : Fin 2 → ℂ) (!![(0 : ℂ), 1; 1, 0])
      ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹] =
      Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [braKetOp, Fin.sum_univ_two]
  have hLHS :
      braKetOp (![1, 0] : Fin 2 → ℂ) (!![(0 : ℂ), 1; 1, 0])
        ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹] *
      ketInner (![1, 0] : Fin 2 → ℂ) ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹] =
      Complex.I / 2 := by
    rw [hS, hHS, mul_assoc, hsq]; ring
  have hRHS :
      (pureProj (![1, 0] : Fin 2 → ℂ) *
        pureProj ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹] *
        !![(0 : ℂ), 1; 1, 0]).trace = -Complex.I / 2 := by
    rw [(repaired_hamiltonian_trace_eq _ _ hH).1, hS, hHS, star_mul', hstar]
    have hstarI : star Complex.I = -Complex.I := by simp
    rw [hstarI]
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹)
          = -Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = -Complex.I / 2 := by rw [hsq]; ring
  refine ⟨h1, h2, hH, ?_, hLHS, hRHS, ?_⟩
  · rw [hS]; exact inv_ne_zero hr2
  · rw [hLHS, hRHS]
    intro heq
    have him := congr_arg Complex.im heq
    norm_num at him

/-- **Erratum `e001` (Zero-Overlap Non-Identifiability Witness, §IV.B p. 6 Eq. (24))**:
For orthogonal reference states `|ψ_i⟩ = |0⟩`, `|ψ_j⟩ = |1⟩` (`S_{ij} = 0`), two distinct
Hermitian Hamiltonians `H₁ = X` (`H_{ij} = 1`) and `H₂ = 0` (`H_{ij} = 0`) yield identical
Eq. (24) traces `Tr(ρ_i ρ_j H₁) = Tr(ρ_i ρ_j H₂) = 0`, showing division by `S_{ij}` fails
and `H_{ij}` cannot be recovered from Eq. (24) alone when `S_{ij} = 0`. -/
theorem erratum_e001_eq24_zero_overlap_unidentifiable :
    let ψi : Fin 2 → ℂ := ![1, 0]
    let ψj : Fin 2 → ℂ := ![0, 1]
    let H₁ : Operator 2 := !![0, 1; 1, 0]
    let H₂ : Operator 2 := 0
    IsUnitKet ψi ∧ IsUnitKet ψj ∧ H₁.IsHermitian ∧ H₂.IsHermitian ∧
    ketInner ψi ψj = 0 ∧
    braKetOp ψi H₁ ψj = 1 ∧ braKetOp ψi H₂ ψj = 0 ∧
    (pureProj ψi * pureProj ψj * H₁).trace = 0 ∧
    (pureProj ψi * pureProj ψj * H₂).trace = 0 := by
  dsimp only
  refine ⟨by simp [IsUnitKet, ketInner, Fin.sum_univ_two],
    by simp [IsUnitKet, ketInner, Fin.sum_univ_two],
    by ext r c; fin_cases r <;> fin_cases c <;> simp,
    by simp [Matrix.IsHermitian],
    by simp [ketInner, Fin.sum_univ_two],
    by simp [braKetOp, Fin.sum_univ_two],
    by simp [braKetOp],
    ?_, ?_⟩
  · rw [trace_pureProj_mul_pureProj_mul_op]
    simp [ketInner, Fin.sum_univ_two]
  · simp

/-! ## Section 5: Circuit Width & Reference-Preparation Resource Comparison (`c004`, §V Table I, App. A.5) -/

/-- Qubit width of the original parallel modified Hadamard test (`2N + 1` qubits, §V Table I). -/
def originalNOQEParallelQubits (N : ℕ) : ℕ := 2 * N + 1

/-- Qubit width of the sequential NOQE Hadamard-test baseline (`N + 1` qubits, §V p. 7). -/
def originalNOQESequentialQubits (N : ℕ) : ℕ := N + 1

/-- Qubit width of shadow-based NOQE (`N` qubits, §V Table I). -/
def shadowNOQEQubits (N : ℕ) : ℕ := N

/-- Number of distinct matrix-element pairs `M(M + 1)/2` required by pairwise Hadamard tests (§II.A). -/
def originalNOQEPairs (M : ℕ) : ℕ := M * (M + 1) / 2

/-- Number of reference + auxiliary state-preparation families `{|ψ_i⟩, |ψ_i^R⟩, |ψ_i^I⟩}` (`3M`, §IV.A). -/
def shadowNOQEPrepFamilies (M : ℕ) : ℕ := 3 * M

/-- Auxiliary GHZ + phase gate overhead to prepare `|ψ_i^R⟩` / `|ψ_i^I⟩` from `|0⟩^{⊗N}` (§IV.A Fig. 3):
at most `N/2` CNOTs + 1 Hadamard + 1 `S` gate. -/
def shadowNOQEAuxOverheadGates (N : ℕ) : ℕ := N / 2 + 2

/-- §V Table I & App. A.5: Exact circuit-width and state-preparation-family resource ledger:
1. Shadow-based NOQE strictly halves the parallel Hadamard-test width (`2 N < 2 N + 1`) and uses
   strictly fewer qubits than the `N + 1` sequential baseline;
2. For all `M ≥ 6`, shadow-NOQE's `3M` state-preparation families are strictly fewer than
   the `M(M + 1)/2` pairwise Hadamard-test pairs (with equality at `M = 5`), and
   `3M / (M(M+1)/2) → 0` as `M → ∞`;
3. Auxiliary state preparation adds at most `N/2 + 2` elementary gates on top of the UCC circuit. -/
theorem shadow_noqe_circuit_and_preparation_ledger :
    (∀ N : ℕ, 2 * shadowNOQEQubits N < originalNOQEParallelQubits N ∧
      shadowNOQEQubits N < originalNOQESequentialQubits N) ∧
    (∀ M : ℕ, 6 ≤ M → shadowNOQEPrepFamilies M < originalNOQEPairs M) ∧
    (∀ N : ℕ, shadowNOQEAuxOverheadGates N ≤ N + 2) ∧
    Filter.Tendsto
      (fun M : ℕ => (shadowNOQEPrepFamilies M : ℝ) / (originalNOQEPairs M : ℝ))
      Filter.atTop (nhds 0) := by
  refine ⟨fun N => ⟨by simp [shadowNOQEQubits, originalNOQEParallelQubits],
      by simp [shadowNOQEQubits, originalNOQESequentialQubits]⟩,
    fun M hM => ?_, fun N => by simp [shadowNOQEAuxOverheadGates]; omega, ?_⟩
  · simp only [shadowNOQEPrepFamilies, originalNOQEPairs]
    have hmul : 6 * M + 2 ≤ M * (M + 1) := by nlinarith
    omega
  · -- Prove (3M) / (M(M+1)/2) → 0 via squeeze against 6 / M
    have hbound : ∀ᶠ M : ℕ in Filter.atTop,
        0 ≤ (shadowNOQEPrepFamilies M : ℝ) / (originalNOQEPairs M : ℝ) ∧
        (shadowNOQEPrepFamilies M : ℝ) / (originalNOQEPairs M : ℝ) ≤ 12 / (M : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with M hM
      have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hpair_ge : M * M / 2 ≤ originalNOQEPairs M := by
        simp only [originalNOQEPairs]
        exact Nat.div_le_div_right (Nat.mul_le_mul_left M (by omega))
      have hpair_pos : (0 : ℝ) < (originalNOQEPairs M : ℝ) := by
        have : 1 ≤ originalNOQEPairs M := by
          have : 1 ≤ M * M / 2 := by
            have : 2 ≤ M * M := by nlinarith
            omega
          omega
        exact Nat.cast_pos.mpr this
      have hpair_r : (M : ℝ) * (M : ℝ) / 4 ≤ (originalNOQEPairs M : ℝ) := by
        have h2 : M * (M + 1) ≤ 2 * (M * (M + 1) / 2) + 1 := by omega
        have h3 : (M : ℝ) * ((M : ℝ) + 1) ≤ 2 * (originalNOQEPairs M : ℝ) + 1 := by
          exact_mod_cast h2
        have h4 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        nlinarith
      constructor
      · positivity
      · rw [div_le_div_iff₀ hpair_pos hMr]
        simp only [shadowNOQEPrepFamilies, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith
    refine squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) ?_
    have hinv : Filter.Tendsto (fun M : ℕ => (M : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul (12 : ℝ)

end QatlibClassicalShadows.Papers.ShadowNOQE25.NOQEShadowsAndAuxiliary
