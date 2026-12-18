/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Qatlib.Concepts.Information.Entropy.QuantumEntropy.EntropyCalculus
public import QuantumInfo.Measurements.POVM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# General quantum lower bound for shadow tomography (Section 6.2)

This module formalizes Section 6.2 (Lemma 18 and Theorem 19, pp. 22–24) of [ShadowTomoAar18]
(`1711.01053v2`, Scott Aaronson, "Shadow Tomography of Quantum States"):

* **Part 1 (Half-dimensional projectors & Erratum e002 on Lemma 18, pp. 22–23)**:
  For any orthogonal projector `P` of trace `N / 2` on `ℂ^N` and its projected maximally mixed
  state `ρ_P = (2 / N) P`, the orthogonal complement `P^⊥ = I − P` satisfies the exact identity
  `Tr(P_T ρ_P) + Tr(P_T ρ_{P^⊥}) = 1` for every fixed half-dimensional projector `P_T`.
  Consequently, under *any* probability measure on half-dimensional subspaces invariant under
  orthogonal complement (in particular, Haar measure on the Grassmannian `Gr(N/2, ℂ^N)`), the
  event `|Tr(P_T ρ_S) − 1/4| > 1/20` has probability at least `1/2` for every even `N ≥ 2`
  (`erratum_e002_lemma18_refutation`), refuting the printed center `1/4` in Lemma 18 (p. 23).
  The intended center is `1/2` (as used immediately afterwards in Eq. (2) on p. 23).
* **Part 2 (Probabilistic existence from corrected Lemma 18 & `QuantumHalfFamily`, p. 23)**:
  Finite union bound showing that `K = ⌊c^(N²)⌋` Haar-random subspaces satisfy Eq. (2)
  `|Tr(P_i ρ_j) − 1/2| ≤ 1/12` for all `i ≠ j` with positive probability whenever `c² < e^α`
  for the concentration exponent `α` of corrected Lemma 18.
* **Part 3 (Theorem 19 hard instance states `σ_i`, exact traces & decoding, p. 23)**:
  Construction of the concrete complex density matrices `σ_i = (1 − 6ε) (I / N) + 6ε ρ_i`,
  proofs of `Tr(P_i σ_i) = 1/2 + 3ε` and `|Tr(P_j σ_i) − 1/2| ≤ ε/2` for `i ≠ j`, and exact
  uniqueness of threshold identification from any `±ε` shadow estimate.
* **Part 4 (Exact spectrum, von Neumann entropy & relative entropy to `I / N`, p. 24)**:
  Unitary diagonalization of `σ_i` via `P_i.herm.eigenvectorUnitary`, exact spectral von Neumann
  entropy `S(σ_i) = log N − (1/2 + 3ε) log(1 + 6ε) − (1/2 − 3ε) log(1 − 6ε)` (in nats and bits),
  quadratic deficit `log N − S(σ_i) ≤ 36 ε²`, and exact quantum relative entropy
  `D(σ_i ‖ I/N) = log N − S(σ_i) ≤ 36 ε²`.
* **Part 5 (Tensor powers, Holevo quantity, POVM DPI + Fano & Theorem 19, p. 24)**:
  Exact additivity of von Neumann and relative entropy on `T`-copy tensor powers `σ_i^{⊗T}`,
  the Holevo mutual-information bound `I(ζ; i) ≤ T (log N − S(σ_i)) ≤ 36 T ε²`, and the full
  joint-POVM lower bound via `sandwichedRenyiEntropy_DPI_eq_one` on `POVM.measureDiscard` plus
  classical Fano's inequality, proving
  `T ≥ ((2/3) N² log c − (5/3) log 2) / (36 ε²) = Ω(min{D², log M} / ε²)`.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace QatlibClassicalShadows.Papers.ShadowTomoAar18.QuantumLowerBound

open MeasureTheory Matrix
open Qatlib.Concepts.QuantumEntropy.EntropyCalculus
open scoped BigOperators ComplexOrder NNReal ENNReal RealInnerProductSpace

/-! ### Part 1: Half-dimensional projectors and Erratum e002 on Lemma 18 (pp. 22–23) -/

/-- A half-dimensional orthogonal projector `P` on `ℂ^N`: Hermitian, idempotent, with trace `N/2`. -/
structure HalfProjector (N : ℕ) where
  mat : Matrix (Fin N) (Fin N) ℂ
  herm : mat.IsHermitian
  idem : mat * mat = mat
  trace_eq : mat.trace = (N : ℂ) / 2

namespace HalfProjector

/-- Every orthogonal projector is positive semidefinite (`P = Pᴴ P`). -/
theorem posSemidef {N : ℕ} (P : HalfProjector N) : P.mat.PosSemidef := by
  have h : P.matᴴ * P.mat = P.mat := by rw [P.herm.eq, P.idem]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self P.mat

/-- The orthogonal complement projector `P^⊥ = I − P`. -/
def compl {N : ℕ} (P : HalfProjector N) : HalfProjector N where
  mat := (1 : Matrix (Fin N) (Fin N) ℂ) - P.mat
  herm := Matrix.isHermitian_one.sub P.herm
  idem := by
    calc ((1 : Matrix (Fin N) (Fin N) ℂ) - P.mat) * (1 - P.mat)
        = 1 - P.mat - P.mat + P.mat * P.mat := by noncomm_ring
      _ = 1 - P.mat := by rw [P.idem]; abel
  trace_eq := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, P.trace_eq]
    ring

/-- The projected maximally mixed state `ρ_P = (2 / N) P` on `ℂ^N`. -/
noncomputable def stateMat {N : ℕ} (P : HalfProjector N) : Matrix (Fin N) (Fin N) ℂ :=
  ((2 / (N : ℝ) : ℝ) : ℂ) • P.mat

theorem stateMat_posSemidef {N : ℕ} (P : HalfProjector N) : P.stateMat.PosSemidef := by
  unfold stateMat
  have hnonneg : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
  simpa [Complex.real_smul] using P.posSemidef.smul (show (0 : ℂ) ≤ ((2 / (N : ℝ) : ℝ) : ℂ) by
    exact_mod_cast hnonneg)

theorem stateMat_trace {N : ℕ} (P : HalfProjector N) (hN : 0 < N) :
    P.stateMat.trace = 1 := by
  unfold stateMat
  rw [Matrix.trace_smul, P.trace_eq, smul_eq_mul]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hNne]

/-- Exact complementarity identity: for any fixed half-dimensional projector `P_T` and any
half-dimensional projector `P` on `ℂ^N` (`N > 0`), `Tr(P_T ρ_P) + Tr(P_T ρ_{P^⊥}) = 1`. -/
theorem trace_stateMat_add_compl {N : ℕ} (hN : 0 < N) (PT P : HalfProjector N) :
    (PT.mat * P.stateMat).trace + (PT.mat * P.compl.stateMat).trace = 1 := by
  unfold stateMat compl
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← mul_add, ← Matrix.trace_add, ← Matrix.mul_add]
  have hsum : P.mat + ((1 : Matrix (Fin N) (Fin N) ℂ) - P.mat) = 1 := by abel
  rw [hsum, Matrix.mul_one, PT.trace_eq]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hNne]

theorem trace_stateMat_re_add_compl {N : ℕ} (hN : 0 < N) (PT P : HalfProjector N) :
    (PT.mat * P.stateMat).trace.re + (PT.mat * P.compl.stateMat).trace.re = 1 := by
  have h := congrArg Complex.re (trace_stateMat_add_compl hN PT P)
  simpa using h

end HalfProjector

/-- Erratum e002 (Section 6.2, Lemma 18, pp. 22–23): Lemma 18 prints
`Pr_S[|Tr(P_T ρ_S) − 1/4| > 1/20] ≤ e^{−Ω(N²)}` where `ρ_S = (2/N) P_S`. Because
`Tr(P_T ρ_S) + Tr(P_T ρ_{S^⊥}) = 1`, for *every* even `N ≥ 2`, every fixed half-dimensional
projector `P_T`, and every probability distribution on half-dimensional projectors invariant under
orthogonal complement `S ↦ S^⊥` (in particular, the uniform/Haar distribution on `Gr(N/2, ℂ^N)`),
the event `|Tr(P_T ρ_S) − 1/4| > 1/20` has probability at least `1/2`, never `e^{−Ω(N²)}`.
The intended center is `1/2` (as used in Eq. (2) on p. 23). -/
theorem erratum_e002_lemma18_refutation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (PT : HalfProjector N)
    (S : Ω → HalfProjector N) (τ : Ω → Ω)
    (hmeas : Measurable fun ω => (PT.mat * (S ω).stateMat).trace.re)
    (hτ_meas : Measurable τ)
    (hτ_pres : ∀ A, MeasurableSet A → μ.real (τ ⁻¹' A) = μ.real A)
    (hτ_compl : ∀ ω, (S (τ ω)).mat = (S ω).compl.mat) :
    (1 / 2 : ℝ) ≤
      μ.real {ω | (1 / 20 : ℝ) < |(PT.mat * (S ω).stateMat).trace.re - 1 / 4|} := by
  let x : Ω → ℝ := fun ω => (PT.mat * (S ω).stateMat).trace.re
  let A : Set Ω := {ω | |x ω - 1 / 4| ≤ 1 / 20}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (hmeas.sub measurable_const)) measurable_const
  have hτA_meas : MeasurableSet (τ ⁻¹' A) := hτ_meas hA_meas
  have hcompl_val : ∀ ω, x ω + x (τ ω) = 1 := by
    intro ω
    have hsm : (S (τ ω)).stateMat = (S ω).compl.stateMat := by
      simp only [HalfProjector.stateMat, hτ_compl ω]
    simpa [x, hsm] using HalfProjector.trace_stateMat_re_add_compl hN PT (S ω)
  have hdisj : Disjoint A (τ ⁻¹' A) := by
    rw [Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    have h1' : |x ω - 1 / 4| ≤ 1 / 20 := h1
    have h2' : |x (τ ω) - 1 / 4| ≤ 1 / 20 := h2
    have hx1 : x ω ≤ 3 / 10 := by linarith [(abs_le.mp h1').2]
    have hx2 : x (τ ω) ≤ 3 / 10 := by linarith [(abs_le.mp h2').2]
    linarith [hcompl_val ω]
  have hunion : μ.real (A ∪ τ ⁻¹' A) = μ.real A + μ.real (τ ⁻¹' A) :=
    measureReal_union hdisj hτA_meas
  have hle1 : μ.real (A ∪ τ ⁻¹' A) ≤ 1 := by
    simp
  have hA_le : μ.real A ≤ 1 / 2 := by
    have heq := hτ_pres A hA_meas
    linarith
  have hcompl_eq : Aᶜ = {ω | (1 / 20 : ℝ) < |x ω - 1 / 4|} := by
    ext ω
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [← hcompl_eq, probReal_compl_eq_one_sub hA_meas]
  linarith

/-- Concrete `N = 2` check for Erratum e002: with `P_0 = |0⟩⟨0|` and `P_1 = |1⟩⟨1|`, `P_0` and
`P_1 = P_0^⊥` are half-dimensional projectors whose overlaps with `P_0` are `1` and `0` (average
`1/2`, both strictly outside `[1/4 − 1/20, 1/4 + 1/20]`). -/
theorem erratum_e002_qubit_witness :
    ∃ P0 : HalfProjector 2,
      (P0.mat * P0.stateMat).trace.re = 1 ∧
      (P0.mat * P0.compl.stateMat).trace.re = 0 ∧
      (1 / 20 : ℝ) < |(P0.mat * P0.stateMat).trace.re - 1 / 4| ∧
      (1 / 20 : ℝ) < |(P0.mat * P0.compl.stateMat).trace.re - 1 / 4| := by
  let P0 : HalfProjector 2 :=
    { mat := Matrix.single 0 0 1
      herm := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.single]
      idem := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]
      trace_eq := by
        simp [Matrix.trace, Matrix.single] }
  refine ⟨P0, ?_, ?_, ?_, ?_⟩
  · have h1 : (P0.mat * P0.stateMat).trace = 1 := by
      simp [P0, HalfProjector.stateMat, Matrix.trace, Matrix.mul_apply, Matrix.single]
    simpa using congrArg Complex.re h1
  · have h2 : (P0.mat * P0.compl.stateMat).trace = 0 := by
      have hadd := HalfProjector.trace_stateMat_add_compl (by decide : 0 < 2) P0 P0
      have h1 : (P0.mat * P0.stateMat).trace = 1 := by
        simp [P0, HalfProjector.stateMat, Matrix.trace, Matrix.mul_apply, Matrix.single]
      rw [h1] at hadd
      linear_combination hadd
    simpa using congrArg Complex.re h2
  · have h1 : (P0.mat * P0.stateMat).trace = 1 := by
      simp [P0, HalfProjector.stateMat, Matrix.trace, Matrix.mul_apply, Matrix.single]
    have hre : (P0.mat * P0.stateMat).trace.re = 1 := by simpa using congrArg Complex.re h1
    rw [hre]; norm_num
  · have h2 : (P0.mat * P0.compl.stateMat).trace = 0 := by
      have hadd := HalfProjector.trace_stateMat_add_compl (by decide : 0 < 2) P0 P0
      have h1 : (P0.mat * P0.stateMat).trace = 1 := by
        simp [P0, HalfProjector.stateMat, Matrix.trace, Matrix.mul_apply, Matrix.single]
      rw [h1] at hadd
      linear_combination hadd
    have hre : (P0.mat * P0.compl.stateMat).trace.re = 0 := by simpa using congrArg Complex.re h2
    rw [hre]; norm_num

/-! ### Part 2: Probabilistic existence from corrected Lemma 18 and `QuantumHalfFamily` -/

/-- Union-bound existence step from corrected Lemma 18 (p. 23): if each unordered pair `{i, j}`
with `i ≠ j` violates Eq. (2) with probability at most `p`, and `K² · p < 1`, then a choice of
subspaces satisfying Eq. (2) for all `i ≠ j` exists (with positive probability `≥ 1 − K² p`). -/
theorem eq2_exists_of_pair_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} (bad : Fin K → Fin K → Set Ω)
    (hbad_meas : ∀ i j, MeasurableSet (bad i j)) {p : ℝ} (hp : 0 ≤ p)
    (hpair : ∀ i j, i ≠ j → μ.real (bad i j) ≤ p)
    (hdiag : ∀ i, bad i i = ∅)
    (hsmall : (K : ℝ) ^ 2 * p < 1) :
    0 < μ.real {ω | ∀ i j, i ≠ j → ω ∉ bad i j} := by
  have hmeas_union : MeasurableSet (⋃ i : Fin K, ⋃ j : Fin K, bad i j) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => hbad_meas i j
  have hsub : {ω | ∀ i j, i ≠ j → ω ∉ bad i j} = (⋃ i : Fin K, ⋃ j : Fin K, bad i j)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h i j
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · exact h i j hij
    · intro h i j _
      exact h i j
  rw [hsub, probReal_compl_eq_one_sub hmeas_union]
  have hle : μ.real (⋃ i : Fin K, ⋃ j : Fin K, bad i j) ≤ (K : ℝ) ^ 2 * p := by
    calc μ.real (⋃ i : Fin K, ⋃ j : Fin K, bad i j)
        ≤ ∑ i : Fin K, μ.real (⋃ j : Fin K, bad i j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin K, ∑ j : Fin K, μ.real (bad i j) :=
          Finset.sum_le_sum fun i _ => measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin K, ∑ _j : Fin K, p := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simpa [hdiag] using hp
          · exact hpair i j hij
      _ = (K : ℝ) ^ 2 * p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

/-- The fixed family of `K` half-dimensional orthogonal projectors on `ℂ^N` satisfying Eq. (2)
(Section 6.2, p. 23): `|Tr(P_j ρ_i) − 1/2| ≤ 1/12` for all `i ≠ j`. The existence of such a
family of size `K = ⌊c^(N²)⌋` from corrected Lemma 18 (Hayden–Leung–Winter [20]) enters as this
explicit hypothesis. -/
structure QuantumHalfFamily (N K : ℕ) where
  N_pos : 0 < N
  proj : Fin K → HalfProjector N
  overlap_le : ∀ i j, i ≠ j →
    |((proj j).mat * (proj i).stateMat).trace.re - 1 / 2| ≤ 1 / 12

/-! ### Part 3: Hard-instance mixed states `σ_i`, exact traces, and unique identification (p. 23) -/

/-- The mixed state matrix `σ_P = (1 − 6ε)(I/N) + 6ε ρ_P` of Theorem 19 (p. 23). -/
noncomputable def sigmaMat {N : ℕ} (P : HalfProjector N) (ε : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (((1 - 6 * ε) / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    ((6 * ε : ℝ) : ℂ) • P.stateMat

theorem sigmaMat_isHermitian {N : ℕ} (P : HalfProjector N) (ε : ℝ) :
    (sigmaMat P ε).IsHermitian := by
  unfold sigmaMat HalfProjector.stateMat
  have h1 : ((((1 - 6 * ε) / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : (((6 * ε : ℝ) : ℂ) • (((2 / (N : ℝ) : ℝ) : ℂ) • P.mat)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, P.herm.eq]
  exact h1.add h2

theorem sigmaMat_posSemidef {N : ℕ} (P : HalfProjector N) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 6) : (sigmaMat P ε).PosSemidef := by
  unfold sigmaMat
  have hc1 : (0 : ℝ) ≤ (1 - 6 * ε) / (N : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg N)
  have hc2 : (0 : ℝ) ≤ 6 * ε := by linarith
  have h1 : ((((1 - 6 * ε) / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast hc1)
  have h2 : (((6 * ε : ℝ) : ℂ) • P.stateMat).PosSemidef :=
    P.stateMat_posSemidef.smul (by exact_mod_cast hc2)
  exact h1.add h2

theorem sigmaMat_trace {N : ℕ} (P : HalfProjector N) (hN : 0 < N) (ε : ℝ) :
    (sigmaMat P ε).trace = 1 := by
  unfold sigmaMat
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    P.stateMat_trace hN, smul_eq_mul, smul_eq_mul, mul_one]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hNne]
  ring

/-- The hard-instance mixed state `σ_P` packaged as a `QuantumInfo` `MState (Fin N)`. -/
noncomputable def sigmaState {N : ℕ} (P : HalfProjector N) (hN : 0 < N) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 6) : MState (Fin N) where
  M := ⟨sigmaMat P ε, sigmaMat_isHermitian P ε⟩
  nonneg := HermitianMat.zero_le_iff.mpr (sigmaMat_posSemidef P hε₀ hε₁)
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (sigmaMat P ε).trace.re = 1
    rw [sigmaMat_trace P hN ε]
    simp

/-- Exact self-acceptance probability (p. 23): `Tr(P σ_P) = 1/2 + 3ε`. -/
theorem trace_proj_sigma_self {N : ℕ} (P : HalfProjector N) (hN : 0 < N) (ε : ℝ) :
    (P.mat * sigmaMat P ε).trace = (1 / 2 + 3 * ε : ℂ) := by
  unfold sigmaMat HalfProjector.stateMat
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, P.idem,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, P.trace_eq]
  simp only [smul_eq_mul]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hNne]
  ring

theorem trace_proj_sigma_self_re {N : ℕ} (P : HalfProjector N) (hN : 0 < N) (ε : ℝ) :
    (P.mat * sigmaMat P ε).trace.re = 1 / 2 + 3 * ε := by
  have h := congrArg Complex.re (trace_proj_sigma_self P hN ε)
  simpa using h

/-- Exact cross-acceptance deviation (p. 23): for any two half-dimensional projectors `P_j, P_i`,
`Tr(P_j σ_{P_i}) − 1/2 = 6ε · (Tr(P_j ρ_{P_i}) − 1/2)`. -/
theorem trace_proj_sigma_cross_eq {N : ℕ} (hN : 0 < N) (Pj Pi : HalfProjector N) (ε : ℝ) :
    (Pj.mat * sigmaMat Pi ε).trace - 1 / 2 =
      ((6 * ε : ℝ) : ℂ) * ((Pj.mat * Pi.stateMat).trace - 1 / 2) := by
  unfold sigmaMat
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Pj.trace_eq]
  simp only [smul_eq_mul]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hNne]
  ring

/-- Cross-acceptance bound (p. 23): for `i ≠ j` in a `QuantumHalfFamily`,
`|Re Tr(P_j σ_i) − 1/2| ≤ ε/2`. -/
theorem QuantumHalfFamily.cross_acceptance_le {N K : ℕ} (F : QuantumHalfFamily N K)
    {i j : Fin K} (hij : i ≠ j) {ε : ℝ} (hε₀ : 0 ≤ ε) :
    |((F.proj j).mat * sigmaMat (F.proj i) ε).trace.re - 1 / 2| ≤ ε / 2 := by
  have heq := congrArg Complex.re (trace_proj_sigma_cross_eq F.N_pos (F.proj j) (F.proj i) ε)
  have hre : ((F.proj j).mat * sigmaMat (F.proj i) ε).trace.re - 1 / 2 =
      (6 * ε) * (((F.proj j).mat * (F.proj i).stateMat).trace.re - 1 / 2) := by
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using heq
  rw [hre, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 6 * ε)]
  have hov := F.overlap_le i j hij
  nlinarith

/-- Threshold decoder induced by an estimator `est : Y → Fin K → ℝ` (p. 23): pick an index whose
estimate strictly exceeds `1/2 + 7ε/4` (strictly separating `1/2 + 2ε` from `1/2 + 3ε/2`). -/
noncomputable def quantumThresholdIndex {Y : Type*} {K : ℕ} (hK : 0 < K) (ε : ℝ)
    (est : Y → Fin K → ℝ) (y : Y) : Fin K :=
  if h : ∃ j, 1 / 2 + 7 * ε / 4 < est y j then Classical.choose h else ⟨0, hK⟩

/-- Exact identification (p. 23): if `est y` estimates `Re Tr(P_j σ_i)` within `±ε` for all
`j ∈ Fin K`, then `quantumThresholdIndex` uniquely recovers `i`. -/
theorem QuantumHalfFamily.threshold_recovers {Y : Type*} {N K : ℕ} (hK : 0 < K)
    (F : QuantumHalfFamily N K) {ε : ℝ} (hε₀ : 0 < ε) (est : Y → Fin K → ℝ) (y : Y)
    (i : Fin K)
    (hgood : ∀ j, |est y j - ((F.proj j).mat * sigmaMat (F.proj i) ε).trace.re| ≤ ε) :
    quantumThresholdIndex hK ε est y = i := by
  have hex : ∃ j, 1 / 2 + 7 * ε / 4 < est y j := by
    refine ⟨i, ?_⟩
    have hself := trace_proj_sigma_self_re (F.proj i) F.N_pos ε
    have hgi := (abs_le.mp (hgood i)).1
    linarith
  have hspec : 1 / 2 + 7 * ε / 4 < est y (quantumThresholdIndex hK ε est y) := by
    unfold quantumThresholdIndex
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  by_contra hne
  have hcross := F.cross_acceptance_le (Ne.symm hne) hε₀.le
  have hc2 := (abs_le.mp hcross).2
  have hgj := (abs_le.mp (hgood (quantumThresholdIndex hK ε est y))).2
  linarith

/-! ### Part 4: Exact spectrum, von Neumann entropy, and relative entropy to `I / N` (p. 24) -/

/-- Every eigenvalue of an orthogonal projector is `0` or `1`. -/
theorem HalfProjector.eigenvalues_zero_or_one {N : ℕ} (P : HalfProjector N) (x : Fin N) :
    P.herm.eigenvalues x = 0 ∨ P.herm.eigenvalues x = 1 := by
  set U := P.herm.eigenvectorUnitary.val
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp P.herm.eigenvectorUnitary.property
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp P.herm.eigenvectorUnitary.property
  have hspec : P.mat = U * Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using P.herm.spectral_theorem
  have hdiag : Uᴴ * P.mat * U = Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) := by
    have hc := congrArg (fun M => Uᴴ * M * U) hspec
    refine hc.trans ?_
    calc Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hsq : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ P.herm.eigenvalues) *
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ P.herm.eigenvalues) =
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ P.herm.eigenvalues) := by
    calc Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ P.herm.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ P.herm.eigenvalues)
        = (Uᴴ * P.mat * U) * (Uᴴ * P.mat * U) := by rw [hdiag]
      _ = Uᴴ * P.mat * (U * Uᴴ) * P.mat * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P.mat * P.mat) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * P.mat * U := by rw [P.idem]
      _ = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ P.herm.eigenvalues) := hdiag
  have hentry := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M x x).re) hsq
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal] at hentry
  have hmul_re : ((P.herm.eigenvalues x : ℂ) * (P.herm.eigenvalues x : ℂ)).re =
      P.herm.eigenvalues x * P.herm.eigenvalues x := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hmul_re, Complex.ofReal_re] at hentry
  have hfac : P.herm.eigenvalues x * (P.herm.eigenvalues x - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- Exactly `N / 2` eigenvalues of a half-dimensional projector equal `1` (and the remaining `N / 2`
equal `0`). -/
theorem HalfProjector.card_eigenvalues_one {N : ℕ} (P : HalfProjector N) :
    ((Finset.univ.filter fun x : Fin N => P.herm.eigenvalues x = 1).card : ℝ) = (N : ℝ) / 2 := by
  set U := P.herm.eigenvectorUnitary.val
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp P.herm.eigenvectorUnitary.property
  have hspec : P.mat = U * Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using P.herm.spectral_theorem
  have htr : P.mat.trace = ∑ x : Fin N, (P.herm.eigenvalues x : ℂ) := by
    have hc := congrArg Matrix.trace hspec
    refine hc.trans ?_
    rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  have htr_re : ∑ x : Fin N, P.herm.eigenvalues x = (N : ℝ) / 2 := by
    have h1 := congrArg Complex.re htr
    rw [P.trace_eq] at h1
    simpa using h1.symm
  have hsum_card : ∑ x : Fin N, P.herm.eigenvalues x =
      ((Finset.univ.filter fun x : Fin N => P.herm.eigenvalues x = 1).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N => P.herm.eigenvalues x = 1)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin N => P.herm.eigenvalues x = 1),
        P.herm.eigenvalues x =
        ((Finset.univ.filter fun x : Fin N => P.herm.eigenvalues x = 1).card : ℝ) := by
      have hcon : ∀ x ∈ Finset.univ.filter (fun x : Fin N => P.herm.eigenvalues x = 1),
          P.herm.eigenvalues x = 1 := fun x hx => (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ P.herm.eigenvalues x = 1),
        P.herm.eigenvalues x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : P.herm.eigenvalues x ≠ 1 := (Finset.mem_filter.mp hx).2
      rcases P.eigenvalues_zero_or_one x with h | h
      · exact h
      · exact absurd h hne
    linarith
  linarith

/-- Exact von Neumann entropy of `σ_P` (p. 24, in nats):
`S(σ_P) = log N − (1/2 + 3ε) log(1 + 6ε) − (1/2 − 3ε) log(1 − 6ε)`. -/
theorem sigmaState_entropy_eq {N : ℕ} (P : HalfProjector N) (hN : 0 < N) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 6) :
    Sᵥₙ (sigmaState P hN hε₀ hε₁.le) =
      Real.log (N : ℝ) - (1 / 2 + 3 * ε) * Real.log (1 + 6 * ε) -
        (1 / 2 - 3 * ε) * Real.log (1 - 6 * ε) := by
  let U : Matrix.unitaryGroup (Fin N) ℂ := P.herm.eigenvectorUnitary
  have hU1 : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hspec : P.mat = U.val * Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) * U.valᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using P.herm.spectral_theorem
  let eig : Fin N → ℝ := fun x => (1 - 6 * ε) / (N : ℝ) + (12 * ε / (N : ℝ)) * P.herm.eigenvalues x
  have hdiag_mat : U.valᴴ * sigmaMat P ε * U.val = Matrix.diagonal (fun x => (eig x : ℂ)) := by
    unfold sigmaMat HalfProjector.stateMat
    have hdiagP : U.valᴴ * P.mat * U.val = Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) := by
      have hc := congrArg (fun M => U.valᴴ * M * U.val) hspec
      refine hc.trans ?_
      calc U.valᴴ * (U.val * Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) * U.valᴴ) * U.val
          = (U.valᴴ * U.val) * Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) * (U.valᴴ * U.val) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
    calc U.valᴴ * ((((1 - 6 * ε) / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
            ((6 * ε : ℝ) : ℂ) • (((2 / (N : ℝ) : ℝ) : ℂ) • P.mat)) * U.val
        = (((1 - 6 * ε) / (N : ℝ) : ℝ) : ℂ) • (U.valᴴ * U.val) +
            ((6 * ε : ℝ) : ℂ) • (((2 / (N : ℝ) : ℝ) : ℂ) • (U.valᴴ * P.mat * U.val)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
      _ = (((1 - 6 * ε) / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
            ((6 * ε : ℝ) : ℂ) • (((2 / (N : ℝ) : ℝ) : ℂ) •
              Matrix.diagonal (RCLike.ofReal ∘ P.herm.eigenvalues)) := by rw [hU1, hdiagP]
      _ = Matrix.diagonal (fun x => (eig x : ℂ)) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [eig, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              Matrix.diagonal_apply_eq, smul_eq_mul, mul_one, Function.comp_apply,
              RCLike.ofReal_eq_complex_ofReal]
            push_cast
            ring
          · simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
              Matrix.diagonal_apply_ne _ hij]
  let Ustar : Matrix.unitaryGroup (Fin N) ℂ := star U
  have hconj_eq : ((sigmaState P hN hε₀ hε₁.le).uConj Ustar).M = HermitianMat.diagonal ℂ eig := by
    ext i j
    change (U.valᴴ * sigmaMat P ε * (U.valᴴ)ᴴ) i j = (Matrix.diagonal fun x => (eig x : ℂ)) i j
    rw [Matrix.conjTranspose_conjTranspose, hdiag_mat]
  have hS_conj : Sᵥₙ (sigmaState P hN hε₀ hε₁.le) =
      Sᵥₙ ((sigmaState P hN hε₀ hε₁.le).uConj Ustar) := by
    show Hₛ (sigmaState P hN hε₀ hε₁.le).spectrum =
      Hₛ ((sigmaState P hN hε₀ hε₁.le).uConj Ustar).spectrum
    rw [MState.uConj_spectrum_eq]
  rw [hS_conj, Sᵥₙ_eq_trace_cfc_negMulLog, hconj_eq, HermitianMat.cfc_diagonal,
    HermitianMat.trace_diagonal]
  let S : Finset (Fin N) := Finset.univ.filter fun x : Fin N => P.herm.eigenvalues x = 1
  have hS_card : (S.card : ℝ) = (N : ℝ) / 2 := P.card_eigenvalues_one
  have hSc_card : ((Finset.univ.filter fun x : Fin N => ¬ P.herm.eigenvalues x = 1).card : ℝ) =
      (N : ℝ) / 2 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun x : Fin N => P.herm.eigenvalues x = 1)
    have hcast : (S.card : ℝ) +
        ((Finset.univ.filter fun x : Fin N => ¬ P.herm.eigenvalues x = 1).card : ℝ) = (N : ℝ) := by
      have : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
      rw [this] at htot
      exact_mod_cast htot
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N => P.herm.eigenvalues x = 1)]
  dsimp only [Function.comp_apply]
  have hposN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : ∑ x ∈ S, Real.negMulLog (eig x) =
      ((N : ℝ) / 2) * Real.negMulLog ((1 + 6 * ε) / (N : ℝ)) := by
    have hcon : ∀ x ∈ S, Real.negMulLog (eig x) = Real.negMulLog ((1 + 6 * ε) / (N : ℝ)) := by
      intro x hx
      have hx1 : P.herm.eigenvalues x = 1 := (Finset.mem_filter.mp hx).2
      congr 1
      simp only [eig, hx1, mul_one]
      ring
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hS_card]
  have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ P.herm.eigenvalues x = 1),
      Real.negMulLog (eig x) =
      ((N : ℝ) / 2) * Real.negMulLog ((1 - 6 * ε) / (N : ℝ)) := by
    have hcon : ∀ x ∈ Finset.univ.filter (fun x : Fin N => ¬ P.herm.eigenvalues x = 1),
        Real.negMulLog (eig x) = Real.negMulLog ((1 - 6 * ε) / (N : ℝ)) := by
      intro x hx
      have hne : P.herm.eigenvalues x ≠ 1 := (Finset.mem_filter.mp hx).2
      have hx0 : P.herm.eigenvalues x = 0 := (P.eigenvalues_zero_or_one x).resolve_right hne
      congr 1
      simp only [eig, hx0, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hSc_card]
  rw [h1, h0]
  unfold Real.negMulLog
  rw [Real.log_div (by linarith : (1 + 6 * ε) ≠ 0) hposN.ne',
    Real.log_div (by linarith : (1 - 6 * ε) ≠ 0) hposN.ne']
  field_simp [hposN.ne']
  ring

/-- Quadratic binary KL bound: for `0 ≤ x < 1`,
`((1 + x) / 2) log(1 + x) + ((1 − x) / 2) log(1 − x) ≤ x²`. -/
theorem binary_kl_le_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) ≤ x ^ 2 := by
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    linarith
  have h2 : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    linarith
  have hm1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 + x) / 2 by linarith)
  have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 - x) / 2 by linarith)
  nlinarith

/-- Quadratic entropy deficit of `σ_P` (p. 24): `log N − S(σ_P) ≤ 36 ε²`. -/
theorem sigmaState_entropy_deficit_le {N : ℕ} (P : HalfProjector N) (hN : 0 < N) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 6) :
    Real.log (N : ℝ) - Sᵥₙ (sigmaState P hN hε₀ hε₁.le) ≤ 36 * ε ^ 2 := by
  rw [sigmaState_entropy_eq P hN hε₀ hε₁]
  have h := binary_kl_le_sq (x := 6 * ε) (by linarith) (by linarith)
  nlinarith

/-- Relative entropy of any `N`-dimensional state `ρ` with respect to the maximally mixed state
`I/N` equals `log N − S(ρ)`. -/
theorem qRelativeEnt_uniform {N : ℕ} (hN : 0 < N) (ρ : MState (Fin N)) :
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    𝐃(ρ‖MState.uniform) = ENNReal.ofReal (Real.log (N : ℝ) - Sᵥₙ ρ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hposN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hunif_M : (MState.uniform (d := Fin N)).M =
      HermitianMat.diagonal ℂ (fun _ : Fin N => (1 / (N : ℝ) : ℝ)) := by
    rw [MState.uniform, MState.coe_ofClassical]
    congr 1
    funext i
    simp [ProbDistribution.uniform]
  have hunif_posdef : (MState.uniform (d := Fin N)).m.PosDef := by
    have hdiag : (MState.uniform (d := Fin N)).m =
        Matrix.diagonal (fun _ : Fin N => ((1 / (N : ℝ) : ℝ) : ℂ)) := by
      show (MState.uniform (d := Fin N)).M.mat = _
      rw [hunif_M, HermitianMat.diagonal_mat]
      rfl
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i
    have h1 : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    exact_mod_cast h1
  have hns : (MState.uniform (d := Fin N)).M.NonSingular :=
    HermitianMat.nonSingular_of_posDef hunif_posdef
  have hker : (MState.uniform (d := Fin N)).M.ker ≤ ρ.M.ker := by
    rw [HermitianMat.nonSingular_ker_bot]
    exact bot_le
  have hrel : 𝐃(ρ‖MState.uniform) = ENNReal.ofNNReal
      ⟨⟪ρ.M, ρ.M.log - (MState.uniform (d := Fin N)).M.log⟫, inner_log_sub_log_nonneg hker⟩ := by
    simp [qRelativeEnt, SandwichedRelRentropy]
  have hlog_unif : (MState.uniform (d := Fin N)).M.log =
      (-Real.log (N : ℝ)) • (1 : HermitianMat (Fin N) ℂ) := by
    rw [hunif_M, HermitianMat.log, HermitianMat.cfc_diagonal]
    apply Subtype.ext
    ext i j
    change (Matrix.diagonal fun _ : Fin N => ((Real.log (1 / (N : ℝ)) : ℝ) : ℂ)) i j =
      ((-Real.log (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        Complex.real_smul, mul_one]
      rw [Real.log_div (by norm_num) hposN.ne', Real.log_one, zero_sub]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hinner : ⟪ρ.M, ρ.M.log - (MState.uniform (d := Fin N)).M.log⟫ = Real.log (N : ℝ) - Sᵥₙ ρ := by
    rw [inner_sub_right, hlog_unif, inner_smul_right,
      HermitianMat.inner_one, ρ.tr, mul_one]
    have hS := Sᵥₙ_eq_neg_trace_log ρ
    rw [real_inner_comm] at hS
    linarith
  have hnn : 0 ≤ Real.log (N : ℝ) - Sᵥₙ ρ := by
    have hle := Sᵥₙ_le_log_d ρ
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    linarith
  rw [hrel, ENNReal.ofReal_eq_coe_nnreal hnn]
  congr 1
  exact Subtype.ext hinner

/-- Single-copy relative entropy bound for `σ_P`: `D(σ_P ‖ I/N) ≤ ENNReal.ofReal (36 ε²)`. -/
theorem sigmaState_qRelativeEnt_uniform_le {N : ℕ} (P : HalfProjector N) (hN : 0 < N) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 6) :
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    𝐃(sigmaState P hN hε₀ hε₁.le‖MState.uniform) ≤ ENNReal.ofReal (36 * ε ^ 2) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [qRelativeEnt_uniform hN]
  exact ENNReal.ofReal_le_ofReal (sigmaState_entropy_deficit_le P hN hε₀ hε₁)

/-! ### Part 5: Tensor powers, Holevo bound, POVM DPI + Fano, and Theorem 19 (p. 24) -/

/-- Recursive index type for `T` copies of an `N`-dimensional quantum system (`|copySpace N T| = N^T`). -/
def copySpace (N : ℕ) : ℕ → Type
  | 0 => Fin 1
  | T + 1 => Fin N × copySpace N T

instance copySpaceFintype (N : ℕ) : ∀ T, Fintype (copySpace N T)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | T + 1 => @instFintypeProd (Fin N) (copySpace N T) _ (copySpaceFintype N T)

instance copySpaceDecidableEq (N : ℕ) : ∀ T, DecidableEq (copySpace N T)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | T + 1 => @instDecidableEqProd (Fin N) (copySpace N T) _ (copySpaceDecidableEq N T)

instance copySpaceNonempty (N : ℕ) [Nonempty (Fin N)] : ∀ T, Nonempty (copySpace N T)
  | 0 => ⟨(0 : Fin 1)⟩
  | T + 1 => @instNonemptyProd (Fin N) (copySpace N T) _ (copySpaceNonempty N T)

theorem card_copySpace (N : ℕ) : ∀ T, Fintype.card (copySpace N T) = N ^ T
  | 0 => by simp [copySpace]
  | T + 1 => by
    change Fintype.card (Fin N × copySpace N T) = N ^ (T + 1)
    rw [Fintype.card_prod, Fintype.card_fin, card_copySpace N T, pow_succ']

/-- The `T`-copy tensor power `ρ^{⊗T}` on `copySpace N T`. -/
noncomputable def copyPow {N : ℕ} (ρ : MState (Fin N)) : ∀ T, MState (copySpace N T)
  | 0 => (default : MState (Fin 1))
  | T + 1 => ρ ⊗ᴹ copyPow ρ T

/-- Additivity of von Neumann entropy on `T`-copy tensor powers: `S(ρ^{⊗T}) = T · S(ρ)`. -/
theorem Sᵥₙ_copyPow {N : ℕ} (ρ : MState (Fin N)) : ∀ T, Sᵥₙ (copyPow ρ T) = (T : ℝ) * Sᵥₙ ρ
  | 0 => by
    change Sᵥₙ (default : MState (Fin 1)) = ((0 : ℕ) : ℝ) * Sᵥₙ ρ
    rw [Sᵥₙ_unit_zero]
    simp
  | T + 1 => by
    change Sᵥₙ (ρ ⊗ᴹ copyPow ρ T) = ((T + 1 : ℕ) : ℝ) * Sᵥₙ ρ
    have hprod := (entropy_density_bridge.2.2.2.1 (Fin N) (copySpace N T)
      (localState ρ) (localState (copyPow ρ T))).2
    have hadd : Sᵥₙ (ρ ⊗ᴹ copyPow ρ T) = Sᵥₙ ρ + Sᵥₙ (copyPow ρ T) := by
      simpa [entropy, state_localState] using hprod
    rw [hadd, Sᵥₙ_copyPow ρ T]
    push_cast
    ring

/-- Additivity of quantum relative entropy on `T`-copy tensor powers:
`D(ρ^{⊗T} ‖ σ^{⊗T}) = T · D(ρ ‖ σ)`. -/
theorem qRelativeEnt_copyPow {N : ℕ} (ρ σ : MState (Fin N)) :
    ∀ T, 𝐃(copyPow ρ T‖copyPow σ T) = (T : ℝ≥0∞) * 𝐃(ρ‖σ)
  | 0 => by
    unfold copyPow
    simp [qRelEntropy_self]
  | T + 1 => by
    change 𝐃(ρ ⊗ᴹ copyPow ρ T‖σ ⊗ᴹ copyPow σ T) = ((T + 1 : ℕ) : ℝ≥0∞) * 𝐃(ρ‖σ)
    rw [qRelativeEnt_additive, qRelativeEnt_copyPow ρ σ T]
    push_cast
    ring

/-- Uniform mixture `ζ = (1 / K) ∑_{i ∈ Fin K} τ_i` of `K > 0` mixed states. -/
noncomputable def uniformMix {d : Type*} [Fintype d] [DecidableEq d] {K : ℕ} (hK : 0 < K)
    (τ : Fin K → MState d) : MState d where
  M := ((1 / (K : ℝ)) • ∑ i : Fin K, (τ i).M)
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
    have hsum : (∑ i : Fin K, (τ i).M.mat).PosSemidef :=
      Finset.sum_induction (fun i => (τ i).M.mat) Matrix.PosSemidef
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
        (fun i _ => HermitianMat.zero_le_iff.mp (τ i).nonneg)
    have hc : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    have hsm : (1 / (K : ℝ)) • (∑ i : Fin K, (τ i).M.mat) =
        (((1 / (K : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, (τ i).M.mat) := by
      ext a b
      simp [Complex.real_smul]
    rw [hsm]
    exact hsum.smul (by exact_mod_cast hc : (0 : ℂ) ≤ ((1 / (K : ℝ) : ℝ) : ℂ))
  tr := by
    rw [HermitianMat.trace_smul, HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum,
      Matrix.trace_sum, map_sum]
    have hsum : ∑ i : Fin K, RCLike.re (τ i).M.mat.trace = (K : ℝ) := by
      have h1 : ∀ i : Fin K, RCLike.re (τ i).M.mat.trace = 1 := fun i => by
        rw [← HermitianMat.trace_eq_re_trace]; exact (τ i).tr
      simp_rw [h1]
      simp
    rw [hsum]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp [hKne]

/-- Holevo mutual-information upper bound (p. 24): for `ζ = E_{i ∈ [K]}[σ_i^{⊗T}]`,
`I(ζ; i) = S(ζ) − (1/K) ∑_i S(σ_i^{⊗T}) ≤ T (log N − S(σ_0)) ≤ 36 T ε²`. -/
theorem QuantumHalfFamily.holevo_mutual_info_le {N K T : ℕ} (hK : 0 < K)
    (F : QuantumHalfFamily N K) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 6) :
    let ζ := uniformMix hK (fun i => copyPow (sigmaState (F.proj i) F.N_pos hε₀ hε₁.le) T)
    Sᵥₙ ζ - (1 / (K : ℝ)) *
      ∑ i : Fin K, Sᵥₙ (copyPow (sigmaState (F.proj i) F.N_pos hε₀ hε₁.le) T) ≤
      36 * (T : ℝ) * ε ^ 2 := by
  intro ζ
  have hζ : Sᵥₙ ζ ≤ (T : ℝ) * Real.log (N : ℝ) := by
    have h1 := Sᵥₙ_le_log_d ζ
    rw [Finset.card_univ, card_copySpace N T, Nat.cast_pow, Real.log_pow] at h1
    exact h1
  have hS : ∀ i : Fin K,
      (T : ℝ) * Real.log (N : ℝ) - 36 * (T : ℝ) * ε ^ 2 ≤
        Sᵥₙ (copyPow (sigmaState (F.proj i) F.N_pos hε₀ hε₁.le) T) := by
    intro i
    rw [Sᵥₙ_copyPow]
    have hdef := sigmaState_entropy_deficit_le (F.proj i) F.N_pos hε₀ hε₁
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    nlinarith [mul_le_mul_of_nonneg_left hdef hT0]
  have havg : (T : ℝ) * Real.log (N : ℝ) - 36 * (T : ℝ) * ε ^ 2 ≤
      (1 / (K : ℝ)) * ∑ i : Fin K, Sᵥₙ (copyPow (sigmaState (F.proj i) F.N_pos hε₀ hε₁.le) T) := by
    have hsum : (K : ℝ) * ((T : ℝ) * Real.log (N : ℝ) - 36 * (T : ℝ) * ε ^ 2) ≤
        ∑ i : Fin K, Sᵥₙ (copyPow (sigmaState (F.proj i) F.N_pos hε₀ hε₁.le) T) := by
      calc (K : ℝ) * ((T : ℝ) * Real.log (N : ℝ) - 36 * (T : ℝ) * ε ^ 2)
          = ∑ _i : Fin K, ((T : ℝ) * Real.log (N : ℝ) - 36 * (T : ℝ) * ε ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin K, Sᵥₙ (copyPow (sigmaState (F.proj i) F.N_pos hε₀ hε₁.le) T) :=
            Finset.sum_le_sum fun i _ => hS i
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))
    have hid : (1 / (K : ℝ)) * ((K : ℝ) * ((T : ℝ) * Real.log (N : ℝ) - 36 * (T : ℝ) * ε ^ 2)) =
        (T : ℝ) * Real.log (N : ℝ) - 36 * (T : ℝ) * ε ^ 2 := by field_simp [hKpos.ne']
    linarith
  linarith

/-- Elementary log-sum inequality on a finite subset `E`: if `p, q ≥ 0` on `E` with
`∀ y ∈ E, q y = 0 → p y = 0`, `A = ∑_{y ∈ E} p y > 0`, and `B = ∑_{y ∈ E} q y > 0`, then
`A (log A − log B) ≤ ∑_{y ∈ E} p y (log (p y) − log (q y))`. -/
private lemma log_sum_subset {Y : Type*} [DecidableEq Y] (E : Finset Y) (p q : Y → ℝ)
    (hp : ∀ y ∈ E, 0 ≤ p y) (hq : ∀ y ∈ E, 0 ≤ q y)
    (hac : ∀ y ∈ E, q y = 0 → p y = 0)
    (hA : 0 < ∑ y ∈ E, p y) (hB : 0 < ∑ y ∈ E, q y) :
    (∑ y ∈ E, p y) * (Real.log (∑ y ∈ E, p y) - Real.log (∑ y ∈ E, q y)) ≤
      ∑ y ∈ E, p y * (Real.log (p y) - Real.log (q y)) := by
  set A := ∑ y ∈ E, p y
  set B := ∑ y ∈ E, q y
  have hpt : ∀ y ∈ E,
      p y * (Real.log A - Real.log B) + (p y - (A / B) * q y) ≤
        p y * (Real.log (p y) - Real.log (q y)) := by
    intro y hy
    rcases eq_or_lt_of_le (hp y hy) with hp0 | hppos
    · rw [← hp0]
      have hqnn : 0 ≤ (A / B) * q y := mul_nonneg (div_nonneg hA.le hB.le) (hq y hy)
      linarith
    · have hqpos : 0 < q y := lt_of_le_of_ne (hq y hy) (fun h => hppos.ne' (hac y hy h.symm))
      have hu : 0 < (A * q y) / (B * p y) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hu
      rw [Real.log_div (mul_ne_zero hA.ne' hqpos.ne') (mul_ne_zero hB.ne' hppos.ne'),
        Real.log_mul hA.ne' hqpos.ne', Real.log_mul hB.ne' hppos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
      have hid : p y * ((A * q y) / (B * p y) - 1) = (A / B) * q y - p y := by
        field_simp [hB.ne', hppos.ne']
      rw [hid] at hmul
      linarith
  have hsum := Finset.sum_le_sum hpt
  have hlhs : ∑ y ∈ E, (p y * (Real.log A - Real.log B) + (p y - (A / B) * q y)) =
      A * (Real.log A - Real.log B) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hid : A - (A / B) * B = 0 := by field_simp [hB.ne']; ring
    linarith
  linarith

/-- Binary entropy lower bound: `a log a + (1 − a) log(1 − a) ≥ −log 2` for `a ∈ [0, 1]`. -/
private lemma neg_binary_entropy_ge {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    -Real.log 2 ≤ a * Real.log a + (1 - a) * Real.log (1 - a) := by
  have hterm : ∀ t : ℝ, 0 ≤ t → t - 1 / 2 ≤ t * Real.log (2 * t) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp
    · have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * t) by positivity)
      rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub] at h
      have hm := mul_le_mul_of_nonneg_left (neg_le_neg h) htpos.le
      have hid : t * -(1 / (2 * t) - 1) = t - 1 / 2 := by field_simp [htpos.ne']; ring
      linarith
  have h1 := hterm a ha₀
  have h2 := hterm (1 - a) (by linarith)
  have heq : a * Real.log (2 * a) + (1 - a) * Real.log (2 * (1 - a)) =
      Real.log 2 + a * Real.log a + (1 - a) * Real.log (1 - a) := by
    have ha_eq : a * Real.log (2 * a) = a * Real.log 2 + a * Real.log a := by
      rcases eq_or_lt_of_le ha₀ with rfl | hapos
      · simp
      · rw [Real.log_mul (by norm_num) hapos.ne']; ring
    have h1a_eq : (1 - a) * Real.log (2 * (1 - a)) =
        (1 - a) * Real.log 2 + (1 - a) * Real.log (1 - a) := by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - a by linarith) with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_mul (by norm_num) hpos.ne']; ring
    linarith
  linarith

/-- Classical Fano lower bound relative to an arbitrary reference distribution `Q` (with no
strict-positivity requirement beyond absolute continuity `Q y = 0 → P i y = 0`): if every
hypothesis `i ∈ Fin K` (`K ≥ 2`) is recovered by `Ψ` with probability at least `2/3`, then
`(2/3) log K − log 2 ≤ (1/K) ∑_i D_KL(P_i ‖ Q)`. -/
theorem fano_kl_reference {Y : Type*} [Fintype Y] [DecidableEq Y] {K : ℕ} (hK : 2 ≤ K)
    (P : Fin K → ProbDistribution Y) (Q : ProbDistribution Y) (Ψ : Y → Fin K)
    (hac : ∀ i y, (Q y : ℝ) = 0 → (P i y : ℝ) = 0)
    (hsucc : ∀ i : Fin K, (2 / 3 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y => Ψ y = i), (P i y : ℝ)) :
    (2 / 3 : ℝ) * Real.log (K : ℝ) - Real.log 2 ≤
      (1 / (K : ℝ)) * ∑ i : Fin K,
        ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let E : Fin K → Finset Y := fun i => Finset.univ.filter fun y => Ψ y = i
  let b : Fin K → ℝ := fun i => ∑ y ∈ E i, (Q y : ℝ)
  have hb_sum : ∑ i : Fin K, b i = 1 := by
    have hpart : ∑ i : Fin K, ∑ y ∈ E i, (Q y : ℝ) = ∑ y : Y, (Q y : ℝ) := by
      simpa [E] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := Ψ) (f := fun y => (Q y : ℝ)) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    exact_mod_cast Q.normalized
  have hb_pos : ∀ i : Fin K, 0 < b i := by
    intro i
    by_contra hcon
    have hb0 : b i = 0 := le_antisymm (not_lt.mp hcon)
      (Finset.sum_nonneg fun y _ => Prob.zero_le_coe)
    have hq0 : ∀ y ∈ E i, (Q y : ℝ) = 0 := fun y hy =>
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Prob.zero_le_coe).mp hb0 y hy
    have hp0 : ∑ y ∈ E i, (P i y : ℝ) = 0 :=
      Finset.sum_eq_zero fun y hy => hac i y (hq0 y hy)
    linarith [hsucc i]
  have hb_le1 : ∀ i : Fin K, b i ≤ 1 := by
    intro i
    have hle : b i ≤ ∑ j : Fin K, b j :=
      Finset.single_le_sum (f := b) (fun j _ => Finset.sum_nonneg fun _ _ => Prob.zero_le_coe)
        (Finset.mem_univ i)
    linarith
  have hper : ∀ i : Fin K,
      -(2 / 3 : ℝ) * Real.log (b i) - Real.log 2 ≤
        ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) := by
    intro i
    let a : ℝ := ∑ y ∈ E i, (P i y : ℝ)
    have ha_ge : (2 / 3 : ℝ) ≤ a := hsucc i
    have ha_pos : 0 < a := by linarith
    have ha_le1 : a ≤ 1 := by
      have h1 : ∑ y ∈ E i, (P i y : ℝ) ≤ ∑ y : Y, (P i y : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Prob.zero_le_coe
      have h2 : ∑ y : Y, (P i y : ℝ) = 1 := by exact_mod_cast (P i).normalized
      linarith
    have hsplit : ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) =
        (∑ y ∈ E i, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ))) +
        (∑ y ∈ (E i)ᶜ, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ))) :=
      (Finset.sum_add_sum_compl (E i) _).symm
    have h1 := log_sum_subset (E i) (fun y => (P i y : ℝ)) (fun y => (Q y : ℝ))
      (fun _ _ => Prob.zero_le_coe) (fun _ _ => Prob.zero_le_coe) (fun y _ h => hac i y h)
      ha_pos (hb_pos i)
    have hAc : ∑ y ∈ (E i)ᶜ, (P i y : ℝ) = 1 - a := by
      have htot := Finset.sum_add_sum_compl (E i) (fun y => (P i y : ℝ))
      have h2 : ∑ y : Y, (P i y : ℝ) = 1 := by exact_mod_cast (P i).normalized
      linarith
    have hBc : ∑ y ∈ (E i)ᶜ, (Q y : ℝ) = 1 - b i := by
      have htot := Finset.sum_add_sum_compl (E i) (fun y => (Q y : ℝ))
      have h2 : ∑ y : Y, (Q y : ℝ) = 1 := by exact_mod_cast Q.normalized
      linarith
    have h2 : (1 - a) * Real.log (1 - a) ≤
        ∑ y ∈ (E i)ᶜ, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) := by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - a by linarith) with h0 | hpos
      · have hsum0 : ∑ y ∈ (E i)ᶜ, (P i y : ℝ) = 0 := by linarith
        have hpz : ∀ y ∈ (E i)ᶜ, (P i y : ℝ) = 0 := fun y hy =>
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Prob.zero_le_coe).mp hsum0 y hy
        have hz : ∑ y ∈ (E i)ᶜ, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) = 0 :=
          Finset.sum_eq_zero fun y hy => by rw [hpz y hy, zero_mul]
        rw [← h0, hz]; simp
      · have hBc_pos : 0 < ∑ y ∈ (E i)ᶜ, (Q y : ℝ) := by
          by_contra hcon
          have hqsum0 : ∑ y ∈ (E i)ᶜ, (Q y : ℝ) = 0 :=
            le_antisymm (not_lt.mp hcon) (Finset.sum_nonneg fun _ _ => Prob.zero_le_coe)
          have hqz : ∀ y ∈ (E i)ᶜ, (Q y : ℝ) = 0 := fun y hy =>
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Prob.zero_le_coe).mp hqsum0 y hy
          have hpsum0 : ∑ y ∈ (E i)ᶜ, (P i y : ℝ) = 0 :=
            Finset.sum_eq_zero fun y hy => hac i y (hqz y hy)
          linarith
        have hsub := log_sum_subset (E i)ᶜ (fun y => (P i y : ℝ)) (fun y => (Q y : ℝ))
          (fun _ _ => Prob.zero_le_coe) (fun _ _ => Prob.zero_le_coe) (fun y _ h => hac i y h)
          (by linarith) hBc_pos
        rw [hAc, hBc] at hsub
        have hlogBc : Real.log (1 - b i) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [hb_pos i])
        have hdrop : (1 - a) * Real.log (1 - a) ≤ (1 - a) * (Real.log (1 - a) - Real.log (1 - b i)) := by
          nlinarith
        exact hdrop.trans hsub
    have hlogb : Real.log (b i) ≤ 0 := Real.log_nonpos (hb_pos i).le (hb_le1 i)
    have hab : -(2 / 3 : ℝ) * Real.log (b i) ≤ -a * Real.log (b i) := by nlinarith
    have hbin := neg_binary_entropy_ge ha_pos.le ha_le1
    rw [hsplit]
    linarith
  have hlogK_sum : ∑ i : Fin K, Real.log (b i) ≤ -(K : ℝ) * Real.log (K : ℝ) := by
    have hpt : ∀ i : Fin K, Real.log ((K : ℝ) * b i) ≤ (K : ℝ) * b i - 1 :=
      fun i => Real.log_le_sub_one_of_pos (mul_pos hKpos (hb_pos i))
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hlhs : ∑ i : Fin K, Real.log ((K : ℝ) * b i) =
        (K : ℝ) * Real.log (K : ℝ) + ∑ i : Fin K, Real.log (b i) := by
      have hcon : ∀ i : Fin K, Real.log ((K : ℝ) * b i) = Real.log (K : ℝ) + Real.log (b i) :=
        fun i => Real.log_mul hKpos.ne' (hb_pos i).ne'
      simp_rw [hcon]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrhs : ∑ i : Fin K, ((K : ℝ) * b i - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hb_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hsum_per := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
  have hlhs_per : ∑ i : Fin K, (-(2 / 3 : ℝ) * Real.log (b i) - Real.log 2) =
      -(2 / 3 : ℝ) * (∑ i : Fin K, Real.log (b i)) - (K : ℝ) * Real.log 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hcomb : (K : ℝ) * ((2 / 3 : ℝ) * Real.log (K : ℝ) - Real.log 2) ≤
      ∑ i : Fin K, ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (K : ℝ))
  have hid : (1 / (K : ℝ)) * ((K : ℝ) * ((2 / 3 : ℝ) * Real.log (K : ℝ) - Real.log 2)) =
      (2 / 3 : ℝ) * Real.log (K : ℝ) - Real.log 2 := by field_simp [hKpos.ne']
  linarith

/-- Theorem 19 (Section 6.2, pp. 23–24), hard-instance form: for any `QuantumHalfFamily N K`
(`K ≥ 2`), any `ε ∈ (0, 1/6)`, any joint `T`-copy POVM `Λ : POVM Y (copySpace N T)`, and any
classical estimator `est : Y → Fin K → ℝ` that estimates every `Re Tr(P_j σ_i)` within `±ε` with
probability at least `2/3` under every `σ_i^{⊗T}`, we have
`T ≥ ((2/3) log K − log 2) / (36 ε²)`. -/
theorem theorem19_hard_instance {Y : Type} [Fintype Y] [DecidableEq Y] {N K T : ℕ}
    (hK : 2 ≤ K) (F : QuantumHalfFamily N K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 6)
    (Λ : POVM Y (copySpace N T)) (est : Y → Fin K → ℝ)
    (hest : ∀ i : Fin K,
      (2 / 3 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y =>
        ∀ j, |est y j - ((F.proj j).mat * sigmaMat (F.proj i) ε).trace.re| ≤ ε),
        (Λ.measure (copyPow (sigmaState (F.proj i) F.N_pos hε₀.le hε₁.le) T) y : ℝ)) :
    ((2 / 3 : ℝ) * Real.log (K : ℝ) - Real.log 2) / (36 * ε ^ 2) ≤ (T : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, F.N_pos⟩⟩
  let σ : Fin K → MState (Fin N) := fun i => sigmaState (F.proj i) F.N_pos hε₀.le hε₁.le
  let P : Fin K → ProbDistribution Y := fun i => Λ.measure (copyPow (σ i) T)
  let Q : ProbDistribution Y := Λ.measure (copyPow (MState.uniform (d := Fin N)) T)
  have hdpi : ∀ i : Fin K,
      (∀ y : Y, (Q y : ℝ) = 0 → (P i y : ℝ) = 0) ∧
      ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) ≤ 36 * (T : ℝ) * ε ^ 2 := by
    intro i
    have hq_le : 𝐃(copyPow (σ i) T‖copyPow (MState.uniform (d := Fin N)) T) ≤
        ENNReal.ofReal (36 * (T : ℝ) * ε ^ 2) := by
      rw [qRelativeEnt_copyPow]
      have h1 := sigmaState_qRelativeEnt_uniform_le (F.proj i) F.N_pos hε₀.le hε₁
      calc (T : ℝ≥0∞) * 𝐃(σ i‖MState.uniform)
          ≤ (T : ℝ≥0∞) * ENNReal.ofReal (36 * ε ^ 2) := by gcongr
        _ = ENNReal.ofReal (T : ℝ) * ENNReal.ofReal (36 * ε ^ 2) := by rw [ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((T : ℝ) * (36 * ε ^ 2)) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg T)).symm
        _ = ENNReal.ofReal (36 * (T : ℝ) * ε ^ 2) := by ring_nf
    have hmeas_le : 𝐃(MState.ofClassical (P i)‖MState.ofClassical Q) ≤
        ENNReal.ofReal (36 * (T : ℝ) * ε ^ 2) := by
      have h1 := sandwichedRenyiEntropy_DPI_eq_one (copyPow (σ i) T)
        (copyPow (MState.uniform (d := Fin N)) T) Λ.measureDiscard
      rw [POVM.measureDiscard_apply, POVM.measureDiscard_apply] at h1
      exact h1.trans hq_le
    have hclass := relative_entropy_density_bridge.2.2.2 Y (P i) Q
    have hac_i : ∀ y : Y, (Q y : ℝ) = 0 → (P i y : ℝ) = 0 := by
      by_contra hnot
      rw [ite_eq_right hnot] at hclass
      rw [hclass] at hmeas_le
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hmeas_le)
    rw [ite_eq_left hac_i] at hclass
    rw [hclass] at hmeas_le
    have hkl_le : ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) ≤
        36 * (T : ℝ) * ε ^ 2 := by
      have hnn : 0 ≤ 36 * (T : ℝ) * ε ^ 2 := by positivity
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hmeas_le
    exact ⟨hac_i, hkl_le⟩
  let Ψ : Y → Fin K := quantumThresholdIndex (by omega) ε est
  have hsucc : ∀ i : Fin K,
      (2 / 3 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y => Ψ y = i), (P i y : ℝ) := by
    intro i
    refine (hest i).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Prob.zero_le_coe)
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact F.threshold_recovers (by omega) hε₀ est y i hy
  have hfano := fano_kl_reference hK P Q Ψ (fun i => (hdpi i).1) hsucc
  have havg_le : (1 / (K : ℝ)) * ∑ i : Fin K,
      ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) ≤
      36 * (T : ℝ) * ε ^ 2 := by
    have hsum : ∑ i : Fin K, ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ)) ≤
        (K : ℝ) * (36 * (T : ℝ) * ε ^ 2) := by
      calc ∑ i : Fin K, ∑ y : Y, (P i y : ℝ) * (Real.log (P i y : ℝ) - Real.log (Q y : ℝ))
          ≤ ∑ _i : Fin K, (36 * (T : ℝ) * ε ^ 2) := Finset.sum_le_sum fun i _ => (hdpi i).2
        _ = (K : ℝ) * (36 * (T : ℝ) * ε ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))
    have hid : (1 / (K : ℝ)) * ((K : ℝ) * (36 * (T : ℝ) * ε ^ 2)) = 36 * (T : ℝ) * ε ^ 2 := by
      field_simp [hKpos.ne']
    linarith
  have hcomb : (2 / 3 : ℝ) * Real.log (K : ℝ) - Real.log 2 ≤ 36 * (T : ℝ) * ε ^ 2 :=
    hfano.trans havg_le
  rw [div_le_iff₀ (by positivity : 0 < 36 * ε ^ 2)]
  linarith

/-- For `1 < c ≤ 2` and `2^(N²) ≤ M` (i.e. `N ≤ √(log₂ M)`), the `K = ⌊c^(N²)⌋` hypotheses of
Theorem 19 fit inside `M` measurements. -/
theorem theorem19_hypotheses_le_measurements {N M : ℕ} {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) (hNM : 2 ^ (N ^ 2) ≤ M) :
    Nat.floor (c ^ (N ^ 2)) ≤ M := by
  have h1 : c ^ (N ^ 2) ≤ (2 : ℝ) ^ (N ^ 2) := pow_le_pow_left₀ hc₀ hc₂ (N ^ 2)
  have h2 : (Nat.floor (c ^ (N ^ 2)) : ℝ) ≤ c ^ (N ^ 2) := Nat.floor_le (by positivity)
  have h3 : (Nat.floor (c ^ (N ^ 2)) : ℝ) ≤ ((2 ^ (N ^ 2) : ℕ) : ℝ) := by
    push_cast; exact h2.trans h1
  have h4 : ((2 ^ (N ^ 2) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  exact_mod_cast h3.trans h4

/-- Theorem 19 (Section 6.2, pp. 23–24), `Ω(min{D², log M} / ε²)` form: for any `N` with
`N ≤ D` and `2^(N²) ≤ M` and any `QuantumHalfFamily N K` with `K = ⌊c^(N²)⌋ ≥ 2` (`c^(N²) ≥ 2`),
every joint `T`-copy POVM strategy achieving `±ε` accuracy with probability at least `2/3` requires
`T ≥ ((2/3) N² log c − (5/3) log 2) / (36 ε²)`. -/
theorem theorem19_copy_lower_bound {Y : Type} [Fintype Y] [DecidableEq Y] {N K T : ℕ} {c ε : ℝ}
    (hc : 1 < c) (hcN : 2 ≤ c ^ (N ^ 2)) (hK_eq : K = Nat.floor (c ^ (N ^ 2)))
    (F : QuantumHalfFamily N K) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 6)
    (Λ : POVM Y (copySpace N T)) (est : Y → Fin K → ℝ)
    (hest : ∀ i : Fin K,
      (2 / 3 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y =>
        ∀ j, |est y j - ((F.proj j).mat * sigmaMat (F.proj i) ε).trace.re| ≤ ε),
        (Λ.measure (copyPow (sigmaState (F.proj i) F.N_pos hε₀.le hε₁.le) T) y : ℝ)) :
    ((2 / 3 : ℝ) * (N : ℝ) ^ 2 * Real.log c - (5 / 3 : ℝ) * Real.log 2) / (36 * ε ^ 2) ≤ (T : ℝ) := by
  have hK2 : 2 ≤ K := by
    rw [hK_eq]
    exact Nat.le_floor hcN
  have hbase := theorem19_hard_instance hK2 F hε₀ hε₁ Λ est hest
  have hfloor : c ^ (N ^ 2) / 2 ≤ (K : ℝ) := by
    rw [hK_eq]
    have hlt := Nat.lt_floor_add_one (c ^ (N ^ 2))
    linarith
  have hlog : (N : ℝ) ^ 2 * Real.log c - Real.log 2 ≤ Real.log (K : ℝ) := by
    have h1 := Real.log_le_log (by positivity : 0 < c ^ (N ^ 2) / 2) hfloor
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
    push_cast at h1
    exact h1
  refine le_trans ?_ hbase
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

end QatlibClassicalShadows.Papers.ShadowTomoAar18.QuantumLowerBound
