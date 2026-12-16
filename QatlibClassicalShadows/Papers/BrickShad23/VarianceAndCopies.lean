/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian
public import QatlibClassicalShadows.Papers.BrickShad23.ComparisonThresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Brickwork 3-design second moments, centered variance erratum, and fresh-copy budgets

Formalizes [BrickShad23], §2.2 & §3.2 Proposition 2 (Eqs. (12)–(13)), Appendix C (Lemma 7
Eqs. (60)–(61), Pauli flip expansion Eq. (64) & char-2 remark Eq. (73), Lemma 8 Eq. (66),
Proposition 9 Eqs. (67)–(72)), and the fresh-copy sample-complexity & circuit-resource ledger
for §4 (`c004`, `c011`, `c012`):

1. **Proposition 2 & Erratum `e002`**: For any Pauli-diagonal ensemble whose mixed three-outcome
   moments vanish (proved unconditionally for every right-Pauli-invariant ensemble, including
   24-element Local Cliffords, periodic brickwork, and open brickwork), the raw second moment of
   the inverse-frame Pauli estimator is strictly state-independent: `E[f_{W(v)}²] = (v | S | v)⁻¹`.
   The centered variance is `Var[f_{W(v)}] = (v | S | v)⁻¹ - (Re Tr(W(v) ρ))² ≤ (v | S | v)⁻¹`,
   which genuinely depends on `ρ` (machine-checked counterexample `3 ≠ 2` on 1-qubit Local
   Cliffords and `λ⁻¹ ≠ λ⁻¹ - 1` on any right-Pauli-invariant ensemble, refuting the literal
   "depends only on `v`" wording for `σ²(v, ρ)` in Prop. 2 Eq. (13) and Prop. 9).
2. **Appendix C (Lemmas 7–8 & Proposition 9)**: Exact `Sym³` partial trace
   `Tr₃(P_sym³) = ((d + 2) / 6)(1 + F)` for arbitrary dimension `d` (Lemma 8), qubit Pauli
   expansion `F = (1/d) ∑_w W(w) ⊗ W(w)` (Eqs. (64)/(73)), unitary 3-design interface (instantiated
   concretely by our 24-element 1-qubit Clifford group `clifford1Dist`), Lemma 7 Eqs. (60)–(61),
   and the 3-design periodic brickwork proof of Proposition 9 Eqs. (67)–(72).
3. **Fresh-copy sample complexity & resource ledger**: Single-observable Chebyshev fresh-copy
   guarantees, multi-observable shared-record median-of-means guarantees via
   `Qatlib.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian`, monotonic budget comparison
   under Eq. (40), and explicit depth-2 / gate-count / copy-count resource ledgers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
open QatlibClassicalShadows.Papers.BrickShad23.ComparisonThresholds

namespace QatlibClassicalShadows.Papers.BrickShad23.VarianceAndCopies

/-! ## Section 1: Three-outcome moments and Proposition 2 (Eqs. (12)–(13)) -/

/-- The trace of a product of two Hermitian operators is real. -/
theorem trace_mul_hermitian_real {n : ℕ} {A E : Matrix (QubitWord n) (QubitWord n) ℂ}
    (hA : Aᴴ = A) (hE : Eᴴ = E) : ((A * E).trace).im = 0 := by
  have hH : (A * E)ᴴ = E * A := by rw [Matrix.conjTranspose_mul, hA, hE]
  have hconj : (A * E).trace = star ((A * E).trace) := by
    rw [← Matrix.trace_conjTranspose, hH, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj.symm)

/-- Every computational measurement effect `E_{x, U} = U† |x⟩⟨x| U` of a unitary `U` has trace 1. -/
theorem effect_trace {n : ℕ} (U : Matrix (QubitWord n) (QubitWord n) ℂ) (x : QubitWord n)
    (hU : Uᴴ * U = 1) : (effect U x).trace = 1 := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have h := congrFun (congrFun hU' x) x
  simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, Matrix.conjTranspose_apply] at h
  simp only [Matrix.trace, Matrix.diag, effect, Matrix.of_apply]
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The identity Pauli word acts as the identity matrix `1`. -/
theorem pauliOp_id (n : ℕ) : pauliOp (pauliId n) = 1 := by
  ext x y
  simp only [pauliOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    have hi : ∀ b : Fin 2, pauli1 pauliId1 b b = 1 := by
      intro b; fin_cases b <;> simp [pauliId1, pauli1]
    simpa [pauliId] using hi (x i)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h0 : ∀ a b : Fin 2, a ≠ b → pauli1 pauliId1 a b = 0 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [pauliId1, pauli1]
    exact h0 (x i) (y i) hi

/-- Three-outcome moment
`Θ(A, B, C) = ∑_g μ(g) ∑_x Tr(A E_{x,g}) Tr(B E_{x,g}) Tr(C E_{x,g})`. -/
def thirdMoment {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (A B C : Matrix (QubitWord n) (QubitWord n) ℂ) : ℂ :=
  ∑ g : G, (μ.prob g : ℂ) * ∑ x : QubitWord n,
    (A * effect (U g) x).trace * ((B * effect (U g) x).trace * (C * effect (U g) x).trace)

/-- The identity-insertion third moment `Θ(1, W(v), W(v))` equals `2ⁿ · (v | S | v)`. -/
theorem thirdMoment_one {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (v : PauliWord n) :
    thirdMoment μ U 1 (pauliOp v) (pauliOp v) = (2 : ℂ) ^ n * frameEntry μ U v v := by
  have hcancel : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [frameEntry_eq_sum, mul_comm, div_mul_cancel₀ _ hcancel]
  unfold thirdMoment
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.one_mul, effect_trace _ _ (hU g), pauliOp_hermitian, one_mul,
    Matrix.trace_mul_comm (effect (U g) x) (pauliOp v)]

private theorem sum3_exchange {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  have h : ∀ a : α, (∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ b : β, f a b c :=
    fun a => Finset.sum_comm
  simp only [h]
  exact Finset.sum_comm

/-- Pauli expansion of the raw second moment `E[f_{W(v)}²]` on any density matrix `ρ`:
`E[f²] = λ⁻² ∑_u (2⁻ⁿ Re Tr(W(u) ρ)) · Re Θ(W(u), W(v), W(v))`. -/
theorem expect_pauliScore_sq {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) (lam : ℝ) :
    (snapshotLaw μ U hU ρ hρ ht).expect (fun gx => (pauliScore U v lam gx) ^ 2) =
      (lam ^ 2)⁻¹ * ∑ u : PauliWord n,
        (((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re) *
          (thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v)).re := by
  classical
  have hre : ∀ (g : G) (x : QubitWord n) (w : PauliWord n),
      ((pauliOp w * effect (U g) x).trace).im = 0 := fun g x w =>
    trace_mul_hermitian_real (pauliOp_hermitian w) (effect_hermitian _ _)
  have hcr : ∀ u : PauliWord n, ((pauliOp u * ρ).trace).im = 0 := fun u =>
    trace_mul_hermitian_real (pauliOp_hermitian u) hρ.isHermitian
  have hz : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz0 =>
    Complex.ext (by simp) (by simp [hz0])
  have hborn : ∀ (g : G) (x : QubitWord n),
      ((effect (U g) x * ρ).trace).re =
        ∑ u : PauliWord n, ((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re *
          ((pauliOp u * effect (U g) x).trace).re := by
    intro g x
    have htr : (effect (U g) x * ρ).trace =
        ∑ u : PauliWord n, ((pauliOp u * ρ).trace / (2 : ℂ) ^ n) *
          (pauliOp u * effect (U g) x).trace := by
      conv_lhs => rw [pauliOp_expansion ρ]
      simp only [pauliOp_hermitian, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.trace_mul_comm (effect (U g) x) (pauliOp u)]
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hz1 := hz ((pauliOp u * ρ).trace) (hcr u)
    have hz2 := hz ((pauliOp u * effect (U g) x).trace) (hre g x u)
    have hmul : ((pauliOp u * ρ).trace / (2 : ℂ) ^ n) * (pauliOp u * effect (U g) x).trace =
        ((((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re *
          ((pauliOp u * effect (U g) x).trace).re : ℝ) : ℂ) := by
      rw [← hz1, ← hz2]
      push_cast
      rw [div_eq_inv_mul]
      simp
    rw [hmul, Complex.ofReal_re]
  unfold FinDist.expect snapshotLaw pauliScore
  rw [Fintype.sum_prod_type]
  simp_rw [hborn]
  have htm : ∀ u : PauliWord n,
      (thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v)).re =
        ∑ g : G, μ.prob g * ∑ x : QubitWord n,
          ((pauliOp u * effect (U g) x).trace).re *
            ((pauliOp v * effect (U g) x).trace).re ^ 2 := by
    intro u
    unfold thirdMoment
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hz1 := hz ((pauliOp u * effect (U g) x).trace) (hre g x u)
    have hz2 := hz ((pauliOp v * effect (U g) x).trace) (hre g x v)
    have hprod : (pauliOp u * effect (U g) x).trace *
        ((pauliOp v * effect (U g) x).trace * (pauliOp v * effect (U g) x).trace) =
        ((((pauliOp u * effect (U g) x).trace).re *
          ((pauliOp v * effect (U g) x).trace).re ^ 2 : ℝ) : ℂ) := by
      rw [← hz1, ← hz2]
      push_cast
      simp [pow_two]
    rw [hprod, Complex.ofReal_re]
  simp_rw [htm]
  have hsq : ∀ t : ℝ, (lam⁻¹ * t) ^ 2 = (lam ^ 2)⁻¹ * t ^ 2 := fun t => by
    rw [mul_pow, inv_pow]
  simp_rw [hsq]
  have hstep : ∀ (g : G) (x : QubitWord n),
      μ.prob g *
          (∑ u : PauliWord n, ((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re *
            ((pauliOp u * effect (U g) x).trace).re) *
          ((lam ^ 2)⁻¹ * ((pauliOp v * effect (U g) x).trace).re ^ 2) =
        ∑ u : PauliWord n, (lam ^ 2)⁻¹ *
          (((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re *
            (μ.prob g * (((pauliOp u * effect (U g) x).trace).re *
              ((pauliOp v * effect (U g) x).trace).re ^ 2))) := by
    intro g x
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by ring
  simp_rw [hstep]
  rw [sum3_exchange (fun (g : G) (x : QubitWord n) (u : PauliWord n) => (lam ^ 2)⁻¹ *
    (((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re *
      (μ.prob g * (((pauliOp u * effect (U g) x).trace).re *
        ((pauliOp v * effect (U g) x).trace).re ^ 2))))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ∀ a : G,
      (∑ b : QubitWord n, (lam ^ 2)⁻¹ *
        (((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re *
          (μ.prob a * (((pauliOp u * effect (U a) b).trace).re *
            ((pauliOp v * effect (U a) b).trace).re ^ 2)))) =
      (lam ^ 2)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re *
        (μ.prob a * ∑ b : QubitWord n,
          ((pauliOp u * effect (U a) b).trace).re *
            ((pauliOp v * effect (U a) b).trace).re ^ 2)) := by
    intro a
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Proposition 2 (Eqs. (12)–(13)), raw second moment: if all mixed third moments with a
non-identity Pauli insertion vanish, then `E[f_{W(v)}²] = λ⁻¹` identically for every state `ρ`. -/
theorem expect_pauliScore_sq_eq_inv {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) (lam : ℝ) (hlam : lam ≠ 0)
    (hdiag : ∀ u : PauliWord n, frameEntry μ U u v = if u = v then (lam : ℂ) else 0)
    (hzero : ∀ u : PauliWord n, u ≠ pauliId n →
      thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) = 0) :
    (snapshotLaw μ U hU ρ hρ ht).expect (fun gx => (pauliScore U v lam gx) ^ 2) = lam⁻¹ := by
  rw [expect_pauliScore_sq μ U hU ρ hρ ht v lam]
  have hsum : ∑ u : PauliWord n,
      (((2 : ℝ) ^ n)⁻¹ * ((pauliOp u * ρ).trace).re) *
        (thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v)).re =
      (((2 : ℝ) ^ n)⁻¹ * ((pauliOp (pauliId n) * ρ).trace).re) *
        (thirdMoment μ U (pauliOp (pauliId n)) (pauliOp v) (pauliOp v)).re := by
    rw [Finset.sum_eq_single (pauliId n)]
    · intro u _ hu
      rw [hzero u hu]
      simp
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [hsum, pauliOp_id, Matrix.one_mul, ht, Complex.one_re, mul_one,
    thirdMoment_one μ U hU v, hdiag v]
  simp only [↓reduceIte]
  have hre : ((2 : ℂ) ^ n * (lam : ℂ)).re = (2 : ℝ) ^ n * lam := by
    rw [show (2 : ℂ) ^ n * (lam : ℂ) = (((2 : ℝ) ^ n * lam : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hre]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hlam, h2ne]

/-- Proposition 2 (Eq. (12)): exact centered single-snapshot variance
`Var[f_{W(v)}] = λ⁻¹ - (Re Tr(W(v) ρ))²`. -/
theorem pauliVariance_eq {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) (lam : ℝ) (hlam : lam ≠ 0)
    (hdiag : ∀ u : PauliWord n, frameEntry μ U u v = if u = v then (lam : ℂ) else 0)
    (hzero : ∀ u : PauliWord n, u ≠ pauliId n →
      thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) = 0) :
    (snapshotLaw μ U hU ρ hρ ht).variance (pauliScore U v lam) =
      lam⁻¹ - ((pauliOp v * ρ).trace).re ^ 2 := by
  classical
  rw [FinDist.variance_eq_expect_sq_sub,
    expect_pauliScore_sq_eq_inv μ U hU ρ hρ ht v lam hlam hdiag hzero,
    pauliScore_unbiased_of_entry μ U hU ρ hρ ht v lam hlam hdiag]

/-- Proposition 2 (Eq. (13)): the centered variance is bounded above by the inverse frame
eigenvalue `λ⁻¹`, uniformly over all quantum states `ρ`. -/
theorem pauliVariance_le {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) (lam : ℝ) (hlam : lam ≠ 0)
    (hdiag : ∀ u : PauliWord n, frameEntry μ U u v = if u = v then (lam : ℂ) else 0)
    (hzero : ∀ u : PauliWord n, u ≠ pauliId n →
      thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) = 0) :
    (snapshotLaw μ U hU ρ hρ ht).variance (pauliScore U v lam) ≤ lam⁻¹ := by
  rw [pauliVariance_eq μ U hU ρ hρ ht v lam hlam hdiag hzero]
  exact sub_le_self _ (sq_nonneg _)

/-- Erratum `e002` general criterion: while the raw second moment `E[f²] = λ⁻¹` is independent
of `ρ`, the centered variance `Var[f] = λ⁻¹ - (Re Tr(W(v) ρ))²` differs strictly on any two
states with distinct squared Pauli expectations. -/
theorem pauliVariance_ne_of_sq_expectation_ne {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ₁ ρ₂ : Matrix (QubitWord n) (QubitWord n) ℂ)
    (hρ₁ : ρ₁.PosSemidef) (ht₁ : ρ₁.trace = 1) (hρ₂ : ρ₂.PosSemidef) (ht₂ : ρ₂.trace = 1)
    (v : PauliWord n) (lam : ℝ) (hlam : lam ≠ 0)
    (hdiag : ∀ u : PauliWord n, frameEntry μ U u v = if u = v then (lam : ℂ) else 0)
    (hzero : ∀ u : PauliWord n, u ≠ pauliId n →
      thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) = 0)
    (hne : ((pauliOp v * ρ₁).trace).re ^ 2 ≠ ((pauliOp v * ρ₂).trace).re ^ 2) :
    (snapshotLaw μ U hU ρ₁ hρ₁ ht₁).variance (pauliScore U v lam) ≠
      (snapshotLaw μ U hU ρ₂ hρ₂ ht₂).variance (pauliScore U v lam) := by
  rw [pauliVariance_eq μ U hU ρ₁ hρ₁ ht₁ v lam hlam hdiag hzero,
    pauliVariance_eq μ U hU ρ₂ hρ₂ ht₂ v lam hlam hdiag hzero]
  intro hcon
  exact hne (by linarith)

/-! ## Section 2: Right-Pauli-invariant ensembles, Local Cliffords, open brickwork & Erratum `e002` -/

/-- Ensemble-level right-Pauli invariance up to global phase: for every `n`-qubit Pauli `W(a)`,
right-multiplying `U g` by `W(a)` permutes `G` preserving `μ` up to a unit-modulus scalar. -/
def PauliEnsembleInvariant {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ) : Prop :=
  ∀ a : PauliWord n, ∃ (σ : G ≃ G) (φ : G → ℂ),
    (∀ g, μ.prob (σ g) = μ.prob g) ∧
    (∀ g, star (φ g) * φ g = 1) ∧
    (∀ g, U (σ g) = φ g • (U g * pauliOp a))

private theorem effect_smul_unit {n : ℕ} (φ : ℂ) (hφ : star φ * φ = 1)
    (U : Matrix (QubitWord n) (QubitWord n) ℂ) (x : QubitWord n) :
    effect (φ • U) x = effect U x := by
  ext a b
  simp only [effect, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
  calc
    star φ * star (U x a) * (φ * U x b)
        = (star φ * φ) * (star (U x a) * U x b) := by ring
    _ = star (U x a) * U x b := by rw [hφ, one_mul]

private theorem pauliSympSign_sq {n : ℕ} (a v : PauliWord n) :
    pauliSympSign a v * pauliSympSign a v = 1 := by
  unfold pauliSympSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  cases symp1 (a i) (v i) <;> simp [pSign]

/-- Ensemble-level right-Pauli invariance implies frame-operator `RightPauliInvariant`. -/
theorem pauliEnsembleInvariant_rightPauliInvariant {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ) (hinv : PauliEnsembleInvariant μ U) :
    RightPauliInvariant μ U := by
  intro a ρ
  obtain ⟨σ, φ, hprob, hφ, hU⟩ := hinv a
  unfold frameOp
  refine (Fintype.sum_equiv σ (fun g => (μ.prob g : ℂ) • ∑ x : QubitWord n,
      ((effect (U g * pauliOp a) x * ρ).trace) • effect (U g * pauliOp a) x)
    (fun g => (μ.prob g : ℂ) • ∑ x : QubitWord n,
      ((effect (U g) x * ρ).trace) • effect (U g) x) ?_)
  intro g
  rw [hprob g, hU g]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [effect_smul_unit (φ g) (hφ g)]

/-- Proposition 2 ([19, Prop. 3]): for ANY right-Pauli-invariant ensemble, every mixed
three-outcome moment `Θ(W(u), W(v), W(v))` with `u ≠ I` vanishes identically. -/
theorem thirdMoment_eq_zero_of_pauliEnsembleInvariant {n : ℕ} {G : Type} [Fintype G]
    (μ : FinDist G) (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hinv : PauliEnsembleInvariant μ U) {u : PauliWord n} (hu : u ≠ pauliId n)
    (v : PauliWord n) :
    thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) = 0 := by
  obtain ⟨a, ha⟩ := pauliOp_exists_anticomm hu
  have ha_id : pauliSympSign a (pauliId n) = 1 := by
    unfold pauliSympSign
    refine Finset.prod_eq_one fun i _ => ?_
    simp [pauliId, pauliId1, symp1, pSign]
  rw [ha_id, mul_one] at ha
  obtain ⟨σ, φ, hprob, hφ, hU⟩ := hinv a
  have hconj_tr : ∀ (w : PauliWord n) (E : Matrix (QubitWord n) (QubitWord n) ℂ),
      (pauliOp w * (pauliOp a * E * pauliOp a)).trace =
        pauliSympSign a w * (pauliOp w * E).trace := by
    intro w E
    have hcyc : (pauliOp w * (pauliOp a * E * pauliOp a)).trace =
        (pauliOp a * pauliOp w * pauliOp a * E).trace := by
      calc
        (pauliOp w * (pauliOp a * E * pauliOp a)).trace
            = ((pauliOp w * pauliOp a * E) * pauliOp a).trace := by simp only [Matrix.mul_assoc]
        _ = (pauliOp a * (pauliOp w * pauliOp a * E)).trace := Matrix.trace_mul_comm _ _
        _ = (pauliOp a * pauliOp w * pauliOp a * E).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    have hc := pauliOp_conj a w
    rw [pauliOp_hermitian] at hc
    rw [hc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hneg : thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) =
      -thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) := by
    unfold thirdMoment
    calc
      (∑ g : G, (μ.prob g : ℂ) * ∑ x : QubitWord n,
          (pauliOp u * effect (U g) x).trace *
            ((pauliOp v * effect (U g) x).trace * (pauliOp v * effect (U g) x).trace))
          = ∑ g : G, (μ.prob (σ g) : ℂ) * ∑ x : QubitWord n,
              (pauliOp u * effect (U (σ g)) x).trace *
                ((pauliOp v * effect (U (σ g)) x).trace *
                  (pauliOp v * effect (U (σ g)) x).trace) :=
        (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
      _ = ∑ g : G, (μ.prob g : ℂ) * ∑ x : QubitWord n,
            -( (pauliOp u * effect (U g) x).trace *
              ((pauliOp v * effect (U g) x).trace * (pauliOp v * effect (U g) x).trace)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hprob g, hU g]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [effect_smul_unit (φ g) (hφ g), effect_right_mul, pauliOp_hermitian,
          hconj_tr u, hconj_tr v, ha]
        have hsq := pauliSympSign_sq a v
        calc
          (-1 : ℂ) * (pauliOp u * effect (U g) x).trace *
              (pauliSympSign a v * (pauliOp v * effect (U g) x).trace *
                (pauliSympSign a v * (pauliOp v * effect (U g) x).trace))
              = -( (pauliSympSign a v * pauliSympSign a v) *
                  ((pauliOp u * effect (U g) x).trace *
                    ((pauliOp v * effect (U g) x).trace *
                      (pauliOp v * effect (U g) x).trace))) := by ring
          _ = -((pauliOp u * effect (U g) x).trace *
                ((pauliOp v * effect (U g) x).trace * (pauliOp v * effect (U g) x).trace)) := by
            rw [hsq, one_mul]
      _ = -(∑ g : G, (μ.prob g : ℂ) * ∑ x : QubitWord n,
            (pauliOp u * effect (U g) x).trace *
              ((pauliOp v * effect (U g) x).trace * (pauliOp v * effect (U g) x).trace)) := by
        simp only [Finset.sum_neg_distrib, mul_neg]
  linear_combination (1 / 2 : ℂ) * hneg

/-- Single-qubit Pauli multiplication up to phase: `W(p) W(a) = φ • W(p ⊕ a)` with `|φ|² = 1`. -/
private def pauli1Xor (p a : Pauli1) : Pauli1 := (xor p.1 a.1, xor p.2 a.2)

private def pauli1Phase (p a : Pauli1) : ℂ :=
  match p, a with
  | (false, true), (true, false) => -Complex.I
  | (true, false), (false, true) => Complex.I
  | (false, true), (true, true) => Complex.I
  | (true, true), (false, true) => -Complex.I
  | (true, false), (true, true) => -Complex.I
  | (true, true), (true, false) => Complex.I
  | _, _ => 1

private theorem pauli1_mul_phase (p a : Pauli1) :
    star (pauli1Phase p a) * pauli1Phase p a = 1 ∧
      pauli1 (pauli1Xor p a) = star (pauli1Phase p a) • (pauli1 p * pauli1 a) := by
  rcases p with ⟨zp, xp⟩; rcases a with ⟨za, xa⟩
  cases zp <;> cases xp <;> cases za <;> cases xa <;>
    refine ⟨by simp [pauli1Phase], ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli1Xor, pauli1Phase]

private def pauli1XorEquiv (a : Pauli1) : Pauli1 ≃ Pauli1 where
  toFun p := pauli1Xor p a
  invFun p := pauli1Xor p a
  left_inv p := by rcases p with ⟨z, x⟩; rcases a with ⟨za, xa⟩; cases z <;> cases x <;> cases za <;> cases xa <;> rfl
  right_inv p := by rcases p with ⟨z, x⟩; rcases a with ⟨za, xa⟩; cases z <;> cases x <;> cases za <;> cases xa <;> rfl

/-- The explicit `n`-qubit 24-element Local Clifford ensemble is right-Pauli invariant. -/
theorem localClifford_pauliEnsembleInvariant (n : ℕ) :
    PauliEnsembleInvariant (localCliffordDist n) localCliffordOp := by
  intro a
  let σ : (Fin n → Clifford1) ≃ (Fin n → Clifford1) :=
    Equiv.piCongrRight fun i => Equiv.prodCongr (Equiv.refl (Fin 6)) (pauli1XorEquiv (a i))
  let φ : (Fin n → Clifford1) → ℂ := fun g => ∏ i : Fin n, star (pauli1Phase (g i).2 (a i))
  refine ⟨σ, φ, fun _ => rfl, ?_, ?_⟩
  · intro g
    dsimp [φ]
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    exact (pauli1_mul_phase (g i).2 (a i)).1
  · intro g
    ext x y
    simp only [localCliffordOp, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.mul_apply,
      pauliOp, φ]
    have hmul : (∑ z : QubitWord n,
        (∏ i : Fin n, clifford1Op (g i) (x i) (z i)) *
          (∏ i : Fin n, pauli1 (a i) (z i) (y i))) =
        ∏ i : Fin n, (clifford1Op (g i) * pauli1 (a i)) (x i) (y i) := by
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun i b => clifford1Op (g i) (x i) b * pauli1 (a i) b (y i))]
      rfl
    rw [hmul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change clifford1Op ((g i).1, pauli1Xor (g i).2 (a i)) (x i) (y i) = _
    unfold clifford1Op
    rw [(pauli1_mul_phase (g i).2 (a i)).2, Matrix.mul_smul, Matrix.mul_assoc]
    simp [Matrix.smul_apply, smul_eq_mul]

/-- Local Clifford exact raw second moment (Appendix A.1 + Prop. 2):
`E[f_{W(v)}²] = 3^{|supp_LC(v)|}` for every state `ρ` and every `n`-qubit Pauli `W(v)`. -/
theorem localClifford_second_moment {n : ℕ}
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) :
    (snapshotLaw (localCliffordDist n) localCliffordOp localCliffordOp_unitary ρ hρ ht).expect
      (fun gx => (pauliScore localCliffordOp v ((1 / 3 : ℝ) ^ pauliWeight v) gx) ^ 2) =
      (3 : ℝ) ^ pauliWeight v := by
  have hlam : ((1 / 3 : ℝ) ^ pauliWeight v) ≠ 0 := by positivity
  have hdiag : ∀ u : PauliWord n,
      frameEntry (localCliffordDist n) localCliffordOp u v =
        if u = v then (((1 / 3 : ℝ) ^ pauliWeight v : ℝ) : ℂ) else 0 := by
    intro u
    rw [localClifford_frameEntry]
    split_ifs <;> push_cast <;> rfl
  have hzero : ∀ u : PauliWord n, u ≠ pauliId n →
      thirdMoment (localCliffordDist n) localCliffordOp (pauliOp u) (pauliOp v) (pauliOp v) = 0 :=
    fun u hu => thirdMoment_eq_zero_of_pauliEnsembleInvariant _ _
      (localClifford_pauliEnsembleInvariant n) hu v
  rw [expect_pauliScore_sq_eq_inv _ _ _ ρ hρ ht v _ hlam hdiag hzero]
  rw [one_div, inv_pow, inv_inv]

/-- Local Clifford exact centered variance and upper bound:
`Var[f_{W(v)}] = 3^{|supp_LC(v)|} - (Re Tr(W(v) ρ))² ≤ 3^{|supp_LC(v)|}`. -/
theorem localClifford_variance_eq {n : ℕ}
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) :
    (snapshotLaw (localCliffordDist n) localCliffordOp localCliffordOp_unitary ρ hρ ht).variance
      (pauliScore localCliffordOp v ((1 / 3 : ℝ) ^ pauliWeight v)) =
      (3 : ℝ) ^ pauliWeight v - ((pauliOp v * ρ).trace).re ^ 2 := by
  have hlam : ((1 / 3 : ℝ) ^ pauliWeight v) ≠ 0 := by positivity
  have hdiag : ∀ u : PauliWord n,
      frameEntry (localCliffordDist n) localCliffordOp u v =
        if u = v then (((1 / 3 : ℝ) ^ pauliWeight v : ℝ) : ℂ) else 0 := by
    intro u
    rw [localClifford_frameEntry]
    split_ifs <;> push_cast <;> rfl
  have hzero : ∀ u : PauliWord n, u ≠ pauliId n →
      thirdMoment (localCliffordDist n) localCliffordOp (pauliOp u) (pauliOp v) (pauliOp v) = 0 :=
    fun u hu => thirdMoment_eq_zero_of_pauliEnsembleInvariant _ _
      (localClifford_pauliEnsembleInvariant n) hu v
  rw [pauliVariance_eq _ _ _ ρ hρ ht v _ hlam hdiag hzero]
  rw [one_div, inv_pow, inv_inv]

/-- Local Clifford centered variance bound `Var[f_{W(v)}] ≤ 3^{|supp_LC(v)|}`. -/
theorem localClifford_variance_le {n : ℕ}
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) :
    (snapshotLaw (localCliffordDist n) localCliffordOp localCliffordOp_unitary ρ hρ ht).variance
      (pauliScore localCliffordOp v ((1 / 3 : ℝ) ^ pauliWeight v)) ≤
      (3 : ℝ) ^ pauliWeight v := by
  rw [localClifford_variance_eq ρ hρ ht v]
  exact sub_le_self _ (sq_nonneg _)

/-- Maximally mixed `n`-qubit state `ρ_mix = 2⁻ⁿ · I`. -/
def maxMixedState (n : ℕ) : Matrix (QubitWord n) (QubitWord n) ℂ :=
  ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) • (1 : Matrix (QubitWord n) (QubitWord n) ℂ)

/-- Computational basis zero state `|0…0⟩⟨0…0|`. -/
def zeroCompState (n : ℕ) : Matrix (QubitWord n) (QubitWord n) ℂ :=
  effect (1 : Matrix (QubitWord n) (QubitWord n) ℂ) (fun _ => 0)

theorem maxMixedState_posSemidef (n : ℕ) : (maxMixedState n).PosSemidef := by
  unfold maxMixedState
  have hnn : (0 : ℂ) ≤ ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [Complex.le_def]
    exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
           by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  exact Matrix.PosSemidef.one.smul hnn

theorem maxMixedState_trace (n : ℕ) : (maxMixedState n).trace = 1 := by
  unfold maxMixedState
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have hcard : Fintype.card (QubitWord n) = 2 ^ n := by
    simp [QubitWord]
  rw [hcard]
  push_cast
  have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hne]

theorem zeroCompState_posSemidef (n : ℕ) : (zeroCompState n).PosSemidef := by
  unfold zeroCompState
  have heq : effect (1 : Matrix (QubitWord n) (QubitWord n) ℂ) (fun _ => 0) =
      Matrix.vecMulVec (fun a : QubitWord n => if a = fun _ => 0 then (1 : ℂ) else 0)
        (star (fun a : QubitWord n => if a = fun _ => 0 then (1 : ℂ) else 0)) := by
    ext a b
    simp only [effect, Matrix.of_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases ha : a = fun _ => 0 <;> by_cases hb : b = fun _ => 0 <;>
      simp [ha, hb, eq_comm]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem zeroCompState_trace (n : ℕ) : (zeroCompState n).trace = 1 :=
  effect_trace 1 (fun _ => 0) (by simp)

/-- Single-qubit `Z` word on wire 0 (`Z ⊗ I^{⊗(n-1)}`), used for state-dependence counterexamples. -/
def wordZ0 (n : ℕ) : PauliWord n :=
  fun q => if q.val = 0 then (true, false) else pauliId1

/-- Concrete machine-checked Erratum `e002` counterexample on the explicit 24-element 1-qubit
Local Clifford ensemble (`W(v) = Z`):
- Raw second moment is state-independent: `E[f_Z²](I/2) = 3 = E[f_Z²](|0⟩⟨0|)`.
- Centered variance IS state-dependent: `Var[f_Z](I/2) = 3 ≠ 2 = Var[f_Z](|0⟩⟨0|)`.
This refutes the literal claim in Proposition 2 (Eqs. (12)–(13)) and Proposition 9 that the
centered variance `σ²(v, ρ)` depends only on `v`. -/
theorem localClifford_n1_variance_erratum :
    let v : PauliWord 1 := wordZ0 1
    let lam : ℝ := (1 / 3 : ℝ) ^ pauliWeight v
    let lawMix := snapshotLaw (localCliffordDist 1) localCliffordOp localCliffordOp_unitary
      (maxMixedState 1) (maxMixedState_posSemidef 1) (maxMixedState_trace 1)
    let lawZero := snapshotLaw (localCliffordDist 1) localCliffordOp localCliffordOp_unitary
      (zeroCompState 1) (zeroCompState_posSemidef 1) (zeroCompState_trace 1)
    lawMix.expect (fun gx => (pauliScore localCliffordOp v lam gx) ^ 2) = 3 ∧
      lawZero.expect (fun gx => (pauliScore localCliffordOp v lam gx) ^ 2) = 3 ∧
      lawMix.variance (pauliScore localCliffordOp v lam) = 3 ∧
      lawZero.variance (pauliScore localCliffordOp v lam) = 2 ∧
      lawMix.variance (pauliScore localCliffordOp v lam) ≠
        lawZero.variance (pauliScore localCliffordOp v lam) := by
  dsimp only
  have hw : pauliWeight (wordZ0 1) = 1 := by decide
  have htr_mix : ((pauliOp (wordZ0 1) * maxMixedState 1).trace).re = 0 := by
    have hne : wordZ0 1 ≠ pauliId 1 := by
      intro h
      have h0 := congrFun h 0
      simp [wordZ0, pauliId, pauliId1] at h0
    unfold maxMixedState
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, pauliOp_trace, ite_eq_right hne,
      smul_zero, Complex.zero_re]
  have htr_zero : ((pauliOp (wordZ0 1) * zeroCompState 1).trace).re = 1 := by
    have hval : (pauliOp (wordZ0 1) * zeroCompState 1).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zeroCompState, effect,
        Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => (0 : Fin 2))]
      · rw [Finset.sum_eq_single (fun _ : Fin 1 => (0 : Fin 2))]
        · simp [pauliOp, wordZ0, pauli1]
        · intro b _ hb
          have hnb : (fun _ : Fin 1 => (0 : Fin 2)) ≠ b := hb.symm
          simp [hnb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        have hna : (fun _ : Fin 1 => (0 : Fin 2)) ≠ a := ha.symm
        simp [hna]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hval, Complex.one_re]
  have hm1 := localClifford_second_moment (maxMixedState 1) (maxMixedState_posSemidef 1)
    (maxMixedState_trace 1) (wordZ0 1)
  have hm2 := localClifford_second_moment (zeroCompState 1) (zeroCompState_posSemidef 1)
    (zeroCompState_trace 1) (wordZ0 1)
  have hv1 := localClifford_variance_eq (maxMixedState 1) (maxMixedState_posSemidef 1)
    (maxMixedState_trace 1) (wordZ0 1)
  have hv2 := localClifford_variance_eq (zeroCompState 1) (zeroCompState_posSemidef 1)
    (zeroCompState_trace 1) (wordZ0 1)
  rw [htr_mix] at hv1
  rw [htr_zero] at hv2
  refine ⟨by rw [hm1, hw]; norm_num, by rw [hm2, hw]; norm_num,
    by rw [hv1, hw]; norm_num, by rw [hv2, hw]; norm_num,
    by rw [hv1, hv2, hw]; norm_num⟩

/-- Two-qubit brick right-Pauli invariance up to global phase. -/
def PauliBrickInvariant {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op) : Prop :=
  ∀ p q : Pauli1, ∃ (σ : G ≃ G) (φ : G → ℂ),
    (∀ g, μ.prob (σ g) = μ.prob g) ∧
    (∀ g, star (φ g) * φ g = 1) ∧
    (∀ g, U (σ g) = φ g • (U g * pauliBrick p q))

private theorem matchedLayer_mul_pauliOp {k : ℕ} {G : Type}
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))) (U : G → Op)
    (g : Fin (k + 1) → G) (a : PauliWord (2 * (k + 1))) :
    matchedLayer e U g * pauliOp a =
      Matrix.of fun x y => ∏ i : Fin (k + 1),
        (U (g i) * pauliBrick (a (e (i, 0))) (a (e (i, 1))))
          (x (e (i, 0)), x (e (i, 1))) (y (e (i, 0)), y (e (i, 1))) := by
  let wb : QubitWord (2 * (k + 1)) ≃ (Fin (k + 1) → Brick) :=
    { toFun := fun x i => (x (e (i, 0)), x (e (i, 1)))
      invFun := fun f q => if (e.symm q).2 = 0 then (f (e.symm q).1).1 else (f (e.symm q).1).2
      left_inv := fun x => by
        funext q
        rcases h : e.symm q with ⟨i, b⟩
        have hq : q = e (i, b) := by
          have := congrArg e h
          simpa using this
        fin_cases b <;> simp [hq]
      right_inv := fun f => by funext i; simp }
  ext x y
  simp only [Matrix.mul_apply, matchedLayer, pauliOp, Matrix.of_apply]
  have hpauli (z : QubitWord (2 * (k + 1))) :
      (∏ q : Fin (2 * (k + 1)), pauli1 (a q) (z q) (y q)) =
        ∏ i : Fin (k + 1),
          pauliBrick (a (e (i, 0))) (a (e (i, 1))) (wb z i) (wb y i) := by
    refine (Fintype.prod_equiv e.symm _ (fun p : Fin (k + 1) × Fin 2 =>
      pauli1 (a (e p)) (z (e p)) (y (e p))) fun q => by simp).trans ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  simp_rw [hpauli]
  change ∑ z : QubitWord (2 * (k + 1)),
      (∏ i : Fin (k + 1), U (g i) (wb x i) (wb z i)) *
        (∏ i : Fin (k + 1), pauliBrick (a (e (i, 0))) (a (e (i, 1))) (wb z i) (wb y i)) = _
  simp_rw [← Finset.prod_mul_distrib]
  refine (Fintype.sum_equiv wb _
    (fun f : Fin (k + 1) → Brick => ∏ i : Fin (k + 1),
      U (g i) (wb x i) (f i) * pauliBrick (a (e (i, 0))) (a (e (i, 1))) (f i) (wb y i))
    fun _ => rfl).trans ?_
  symm
  refine (Fintype.prod_sum fun (i : Fin (k + 1)) (j : Brick) =>
    U (g i) (wb x i) j * pauliBrick (a (e (i, 0))) (a (e (i, 1))) j (wb y i))

/-- Any periodic two-layer brickwork whose shifted layer has right-Pauli-invariant bricks is
globally right-Pauli invariant (`PauliEnsembleInvariant`). -/
theorem periodicBrick_pauliEnsembleInvariant {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (ν : FinDist H) (V : H → Op)
    (hinvV : PauliBrickInvariant ν V) :
    PauliEnsembleInvariant (periodicBrickDist k μ ν) (periodicBrickOp U V) := by
  intro a
  choose σi φi hpi hφi hVi using fun i : Fin (k + 1) =>
    hinvV (a (periodicShiftedIdx k (i, 0))) (a (periodicShiftedIdx k (i, 1)))
  let σ : ((Fin (k + 1) → G) × (Fin (k + 1) → H)) ≃ ((Fin (k + 1) → G) × (Fin (k + 1) → H)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight σi)
  let φ : ((Fin (k + 1) → G) × (Fin (k + 1) → H)) → ℂ := fun gh => ∏ i : Fin (k + 1), φi i (gh.2 i)
  refine ⟨σ, φ, ?_, ?_, ?_⟩
  · intro gh
    simp only [periodicBrickDist, FinDist.independentPair, prodDist, σ, Equiv.prodCongr_apply]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hpi i (gh.2 i)
  · intro gh
    dsimp [φ]
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hφi i (gh.2 i)
  · intro gh
    unfold periodicBrickOp
    rw [Matrix.mul_assoc]
    have hlayer : periodicShiftedLayer V (fun i => σi i (gh.2 i)) =
        (∏ i : Fin (k + 1), φi i (gh.2 i)) • (periodicShiftedLayer V gh.2 * pauliOp a) := by
      unfold periodicShiftedLayer
      rw [matchedLayer_mul_pauliOp (periodicShiftedIdx k) V gh.2 a]
      ext x y
      simp only [matchedLayer, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hVi i (gh.2 i)]
      simp [Matrix.smul_apply, smul_eq_mul]
    change unshiftedLayer U gh.1 * periodicShiftedLayer V (fun i => σi i (gh.2 i)) = _
    rw [hlayer, Matrix.mul_smul]

/-- Any open-boundary two-layer brickwork whose Layer-1 and Layer-2 bricks are right-Pauli
invariant is globally right-Pauli invariant (`PauliEnsembleInvariant`), because endpoint Paulis
on wires `0` and `2k+1` commute past the open shifted layer onto Layer 1. -/
theorem openBrick_pauliEnsembleInvariant {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (hinvU : PauliBrickInvariant μ U)
    (ν : FinDist H) (V : H → Op) (hinvV : PauliBrickInvariant ν V) :
    PauliEnsembleInvariant (openBrickDist k μ ν) (openBrickOp U V) := by
  intro a
  let aEnd : PauliWord (2 * (k + 1)) := fun q =>
    if q.val = 0 ∨ q.val = 2 * k + 1 then a q else pauliId1
  let aInt : PauliWord (2 * (k + 1)) := fun q =>
    if q.val = 0 ∨ q.val = 2 * k + 1 then pauliId1 else a q
  have ha_split : pauliOp aEnd * pauliOp aInt = pauliOp a := by
    ext x y
    simp only [Matrix.mul_apply, pauliOp, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun q b => pauli1 (aEnd q) (x q) b * pauli1 (aInt q) b (y q))]
    refine Finset.prod_congr rfl fun q _ => ?_
    change (pauli1 (aEnd q) * pauli1 (aInt q)) (x q) (y q) = pauli1 (a q) (x q) (y q)
    dsimp only [aEnd, aInt]
    split_ifs
    · have hid : pauli1 pauliId1 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliId1, pauli1]
      rw [hid, Matrix.mul_one]
    · have hid : pauli1 pauliId1 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliId1, pauli1]
      rw [hid, Matrix.one_mul]
  have hcomm_end (h : Fin k → H) :
      openShiftedLayer V h * pauliOp aEnd = pauliOp aEnd * openShiftedLayer V h := by
    let wob : QubitWord (2 * (k + 1)) ≃ (Fin 2 × (Fin k → Brick) × Fin 2) :=
      { toFun := fun x =>
          (x (0 : Fin (2 * (k + 1))),
           fun i => (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
                     x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))),
           x ⟨2 * k + 1, by omega⟩)
        invFun := fun t q =>
          match (openShiftedIdx k).symm q with
          | Sum.inl () => t.1
          | Sum.inr (Sum.inl (i, b)) => if b = 0 then (t.2.1 i).1 else (t.2.1 i).2
          | Sum.inr (Sum.inr ()) => t.2.2
        left_inv := fun x => by
          funext q
          rcases hq : (openShiftedIdx k).symm q with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
          · have h1 : q = (0 : Fin (2 * (k + 1))) := by
              have h2 : q = openShiftedIdx k (Sum.inl ()) := by
                have := congrArg (openShiftedIdx k) hq; simpa using this
              exact h2
            dsimp only; rw [hq, h1]
          · have h1 : q = openShiftedIdx k (Sum.inr (Sum.inl (i, b))) := by
              have := congrArg (openShiftedIdx k) hq; simpa using this
            fin_cases b <;> simp [h1]
          · have h1 : q = ⟨2 * k + 1, by omega⟩ := by
              have h2 : q = openShiftedIdx k (Sum.inr (Sum.inr ())) := by
                have := congrArg (openShiftedIdx k) hq; simpa using this
              exact h2
            dsimp only; rw [hq, h1]
        right_inv := fun ⟨a0, f, b0⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · have h0 : (openShiftedIdx k).symm (0 : Fin (2 * (k + 1))) = Sum.inl () := by
              change (openShiftedIdx k).symm (openShiftedIdx k (Sum.inl ())) = Sum.inl ()
              exact (openShiftedIdx k).symm_apply_apply _
            dsimp only; rw [h0]
          · funext i; simp
          · have hl : (openShiftedIdx k).symm ⟨2 * k + 1, by omega⟩ = Sum.inr (Sum.inr ()) := by
              change (openShiftedIdx k).symm (openShiftedIdx k (Sum.inr (Sum.inr ()))) = _
              exact (openShiftedIdx k).symm_apply_apply _
            dsimp only; rw [hl] }
    have hpauliEnd (x y : QubitWord (2 * (k + 1))) :
        pauliOp aEnd x y =
          pauli1 (a (0 : Fin (2 * (k + 1)))) (wob x).1 (wob y).1 *
            (∏ i : Fin k, if (wob x).2.1 i = (wob y).2.1 i then (1 : ℂ) else 0) *
            pauli1 (a ⟨2 * k + 1, by omega⟩) (wob x).2.2 (wob y).2.2 := by
      unfold pauliOp
      simp only [Matrix.of_apply]
      refine (Fintype.prod_equiv (openShiftedIdx k).symm _
        (fun s => pauli1 (aEnd (openShiftedIdx k s))
          (x (openShiftedIdx k s)) (y (openShiftedIdx k s))) fun q => by simp).trans ?_
      simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
      have h0 : aEnd (openShiftedIdx k (Sum.inl ())) = a (0 : Fin (2 * (k + 1))) := by
        simp [aEnd, openShiftedIdx]
      have hl : aEnd (openShiftedIdx k (Sum.inr (Sum.inr ()))) = a ⟨2 * k + 1, by omega⟩ := by
        simp [aEnd, openShiftedIdx]
      have hmid : (∏ i : Fin k, ∏ b : Fin 2,
          pauli1 (aEnd (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (x (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (y (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))) =
          ∏ i : Fin k, if (wob x).2.1 i = (wob y).2.1 i then (1 : ℂ) else 0 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.prod_univ_two]
        have hi0 : aEnd (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))) = pauliId1 := by
          dsimp only [aEnd]
          rw [ite_eq_right]
          change ¬ (2 * i.val + 1 + 0 = 0 ∨ 2 * i.val + 1 + 0 = 2 * k + 1)
          omega
        have hi1 : aEnd (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))) = pauliId1 := by
          dsimp only [aEnd]
          rw [ite_eq_right]
          change ¬ (2 * i.val + 1 + 1 = 0 ∨ 2 * i.val + 1 + 1 = 2 * k + 1)
          omega
        rw [hi0, hi1]
        have h1 (r c : Fin 2) : pauli1 pauliId1 r c = if r = c then (1 : ℂ) else 0 := by
          fin_cases r <;> fin_cases c <;> simp [pauliId1, pauli1]
        rw [h1, h1]
        change (if ((wob x).2.1 i).1 = ((wob y).2.1 i).1 then (1 : ℂ) else 0) *
            (if ((wob x).2.1 i).2 = ((wob y).2.1 i).2 then (1 : ℂ) else 0) = _
        rcases (wob x).2.1 i with ⟨r1, r2⟩
        rcases (wob y).2.1 i with ⟨c1, c2⟩
        by_cases h1' : r1 = c1 <;> by_cases h2' : r2 = c2 <;> simp [h1', h2']
      change pauli1 (aEnd (openShiftedIdx k (Sum.inl ()))) (wob x).1 (wob y).1 *
        ((∏ i : Fin k, ∏ b : Fin 2,
          pauli1 (aEnd (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (x (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (y (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))) *
          pauli1 (aEnd (openShiftedIdx k (Sum.inr (Sum.inr ())))) (wob x).2.2 (wob y).2.2) = _
      rw [h0, hl, hmid]
      ring
    ext x y
    simp only [Matrix.mul_apply]
    have hL : (∑ z : QubitWord (2 * (k + 1)), openShiftedLayer V h x z * pauliOp aEnd z y) =
        pauli1 (a 0) (wob x).1 (wob y).1 *
          (∏ i : Fin k, V (h i) ((wob x).2.1 i) ((wob y).2.1 i)) *
          pauli1 (a ⟨2 * k + 1, by omega⟩) (wob x).2.2 (wob y).2.2 := by
      simp_rw [hpauliEnd]
      refine (Fintype.sum_equiv wob _ (fun t : Fin 2 × (Fin k → Brick) × Fin 2 =>
          ((if (wob x).1 = t.1 then (1 : ℂ) else 0) *
            (∏ i : Fin k, V (h i) ((wob x).2.1 i) (t.2.1 i)) *
            (if (wob x).2.2 = t.2.2 then (1 : ℂ) else 0)) *
          (pauli1 (a 0) t.1 (wob y).1 *
            (∏ i : Fin k, if t.2.1 i = (wob y).2.1 i then (1 : ℂ) else 0) *
            pauli1 (a ⟨2 * k + 1, by omega⟩) t.2.2 (wob y).2.2))
        fun z => rfl).trans ?_
      rw [Finset.sum_eq_single ((wob x).1, (wob y).2.1, (wob x).2.2)]
      · simp; ring
      · intro ⟨t1, tf, t2⟩ _ hne
        by_cases h1 : (wob x).1 = t1
        · by_cases h2 : (wob x).2.2 = t2
          · have hf : tf ≠ (wob y).2.1 := fun hf => hne (by simp [h1, h2, hf])
            obtain ⟨i, hi⟩ : ∃ i, tf i ≠ (wob y).2.1 i := by
              by_contra hall; push Not at hall; exact hf (funext hall)
            have hz : (∏ j : Fin k, if tf j = (wob y).2.1 j then (1 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
            simp [hz]
          · simp [h2]
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hR : (∑ z : QubitWord (2 * (k + 1)), pauliOp aEnd x z * openShiftedLayer V h z y) =
        pauli1 (a 0) (wob x).1 (wob y).1 *
          (∏ i : Fin k, V (h i) ((wob x).2.1 i) ((wob y).2.1 i)) *
          pauli1 (a ⟨2 * k + 1, by omega⟩) (wob x).2.2 (wob y).2.2 := by
      simp_rw [hpauliEnd]
      refine (Fintype.sum_equiv wob _ (fun t : Fin 2 × (Fin k → Brick) × Fin 2 =>
          (pauli1 (a 0) (wob x).1 t.1 *
            (∏ i : Fin k, if (wob x).2.1 i = t.2.1 i then (1 : ℂ) else 0) *
            pauli1 (a ⟨2 * k + 1, by omega⟩) (wob x).2.2 t.2.2) *
          ((if t.1 = (wob y).1 then (1 : ℂ) else 0) *
            (∏ i : Fin k, V (h i) (t.2.1 i) ((wob y).2.1 i)) *
            (if t.2.2 = (wob y).2.2 then (1 : ℂ) else 0)))
        fun z => rfl).trans ?_
      rw [Finset.sum_eq_single ((wob y).1, (wob x).2.1, (wob y).2.2)]
      · simp; ring
      · intro ⟨t1, tf, t2⟩ _ hne
        by_cases h1 : t1 = (wob y).1
        · by_cases h2 : t2 = (wob y).2.2
          · have hf : (wob x).2.1 ≠ tf := fun hf => hne (by simp [h1, h2, hf])
            obtain ⟨i, hi⟩ : ∃ i, (wob x).2.1 i ≠ tf i := by
              by_contra hall; push Not at hall; exact hf (funext hall)
            have hz : (∏ j : Fin k, if (wob x).2.1 j = tf j then (1 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
            simp [hz]
          · simp [h2]
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, hR]
  have hopen_int (h : Fin k → H) :
      openShiftedLayer V h * pauliOp aInt =
        Matrix.of fun x y =>
          (if x 0 = y 0 then (1 : ℂ) else 0) *
          (∏ i : Fin k,
            (V (h i) *
              pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                         (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))))
              (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
               x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
              (y (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
               y (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
          (if x ⟨2 * k + 1, by omega⟩ = y ⟨2 * k + 1, by omega⟩ then (1 : ℂ) else 0) := by
    let wob : QubitWord (2 * (k + 1)) ≃ (Fin 2 × (Fin k → Brick) × Fin 2) :=
      { toFun := fun x =>
          (x (0 : Fin (2 * (k + 1))),
           fun i => (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
                     x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))),
           x ⟨2 * k + 1, by omega⟩)
        invFun := fun t q =>
          match (openShiftedIdx k).symm q with
          | Sum.inl () => t.1
          | Sum.inr (Sum.inl (i, b)) => if b = 0 then (t.2.1 i).1 else (t.2.1 i).2
          | Sum.inr (Sum.inr ()) => t.2.2
        left_inv := fun x => by
          funext q
          rcases hq : (openShiftedIdx k).symm q with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
          · have h1 : q = (0 : Fin (2 * (k + 1))) := by
              have h2 : q = openShiftedIdx k (Sum.inl ()) := by
                have := congrArg (openShiftedIdx k) hq; simpa using this
              exact h2
            dsimp only; rw [hq, h1]
          · have h1 : q = openShiftedIdx k (Sum.inr (Sum.inl (i, b))) := by
              have := congrArg (openShiftedIdx k) hq; simpa using this
            fin_cases b <;> simp [h1]
          · have h1 : q = ⟨2 * k + 1, by omega⟩ := by
              have h2 : q = openShiftedIdx k (Sum.inr (Sum.inr ())) := by
                have := congrArg (openShiftedIdx k) hq; simpa using this
              exact h2
            dsimp only; rw [hq, h1]
        right_inv := fun ⟨a0, f, b0⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · have h0 : (openShiftedIdx k).symm (0 : Fin (2 * (k + 1))) = Sum.inl () := by
              change (openShiftedIdx k).symm (openShiftedIdx k (Sum.inl ())) = Sum.inl ()
              exact (openShiftedIdx k).symm_apply_apply _
            dsimp only; rw [h0]
          · funext i; simp
          · have hl : (openShiftedIdx k).symm ⟨2 * k + 1, by omega⟩ = Sum.inr (Sum.inr ()) := by
              change (openShiftedIdx k).symm (openShiftedIdx k (Sum.inr (Sum.inr ()))) = _
              exact (openShiftedIdx k).symm_apply_apply _
            dsimp only; rw [hl] }
    have hpauliInt (z y : QubitWord (2 * (k + 1))) :
        pauliOp aInt z y =
          (if (wob z).1 = (wob y).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k,
            pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                       (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
              ((wob z).2.1 i) ((wob y).2.1 i)) *
          (if (wob z).2.2 = (wob y).2.2 then (1 : ℂ) else 0) := by
      unfold pauliOp
      simp only [Matrix.of_apply]
      refine (Fintype.prod_equiv (openShiftedIdx k).symm _
        (fun s => pauli1 (aInt (openShiftedIdx k s))
          (z (openShiftedIdx k s)) (y (openShiftedIdx k s))) fun q => by simp).trans ?_
      simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
      have h0 : aInt (openShiftedIdx k (Sum.inl ())) = pauliId1 := by
        simp [aInt, openShiftedIdx]
      have hl : aInt (openShiftedIdx k (Sum.inr (Sum.inr ()))) = pauliId1 := by
        simp [aInt, openShiftedIdx]
      have h1 (r c : Fin 2) : pauli1 pauliId1 r c = if r = c then (1 : ℂ) else 0 := by
        fin_cases r <;> fin_cases c <;> simp [pauliId1, pauli1]
      have hmid : (∏ i : Fin k, ∏ b : Fin 2,
          pauli1 (aInt (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (z (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (y (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))) =
          ∏ i : Fin k,
            pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                       (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
              ((wob z).2.1 i) ((wob y).2.1 i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.prod_univ_two]
        have hi0 : aInt (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))) =
            a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))) := by
          dsimp only [aInt]
          rw [ite_eq_right]
          change ¬ (2 * i.val + 1 + 0 = 0 ∨ 2 * i.val + 1 + 0 = 2 * k + 1)
          omega
        have hi1 : aInt (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))) =
            a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))) := by
          dsimp only [aInt]
          rw [ite_eq_right]
          change ¬ (2 * i.val + 1 + 1 = 0 ∨ 2 * i.val + 1 + 1 = 2 * k + 1)
          omega
        rw [hi0, hi1]
        rfl
      change pauli1 (aInt (openShiftedIdx k (Sum.inl ()))) (wob z).1 (wob y).1 *
        ((∏ i : Fin k, ∏ b : Fin 2,
          pauli1 (aInt (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (z (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
            (y (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))) *
          pauli1 (aInt (openShiftedIdx k (Sum.inr (Sum.inr ())))) (wob z).2.2 (wob y).2.2) = _
      rw [h0, hl, h1, h1, hmid]
      ring
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp_rw [hpauliInt]
    refine (Fintype.sum_equiv wob _ (fun t : Fin 2 × (Fin k → Brick) × Fin 2 =>
        ((if (wob x).1 = t.1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, V (h i) ((wob x).2.1 i) (t.2.1 i)) *
          (if (wob x).2.2 = t.2.2 then (1 : ℂ) else 0)) *
        ((if t.1 = (wob y).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k,
            pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                       (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
              (t.2.1 i) ((wob y).2.1 i)) *
          (if t.2.2 = (wob y).2.2 then (1 : ℂ) else 0)))
      fun z => rfl).trans ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (wob x).1]
    · simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type]
      have hinner (tf : Fin k → Brick) :
          (∑ t2 : Fin 2,
            ((∏ i : Fin k, V (h i) ((wob x).2.1 i) (tf i)) *
              (if (wob x).2.2 = t2 then (1 : ℂ) else 0)) *
            ((if (wob x).1 = (wob y).1 then (1 : ℂ) else 0) *
              (∏ i : Fin k,
                pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                           (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                  (tf i) ((wob y).2.1 i)) *
              (if t2 = (wob y).2.2 then (1 : ℂ) else 0))) =
          (if (wob x).1 = (wob y).1 then (1 : ℂ) else 0) *
            (∏ i : Fin k, V (h i) ((wob x).2.1 i) (tf i) *
              pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                         (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                (tf i) ((wob y).2.1 i)) *
            (if (wob x).2.2 = (wob y).2.2 then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single (wob x).2.2]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.prod_mul_distrib]
          ring
        · intro t2 _ ht2
          have : (wob x).2.2 ≠ t2 := ht2.symm
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      congr 1
      symm
      exact Fintype.prod_sum fun (i : Fin k) (j : Brick) =>
        V (h i) ((wob x).2.1 i) j *
          pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                     (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) j ((wob y).2.1 i)
    · intro t1 _ ht1
      refine Finset.sum_eq_zero fun _ _ => ?_
      have : (wob x).1 ≠ t1 := ht1.symm
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  choose σU φU hpU hφU hUi using fun i : Fin (k + 1) =>
    hinvU (aEnd (unshiftedIdx k (i, 0))) (aEnd (unshiftedIdx k (i, 1)))
  choose σV φV hpV hφV hVi using fun i : Fin k =>
    hinvV (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
          (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
  let σ : ((Fin (k + 1) → G) × (Fin k → H)) ≃ ((Fin (k + 1) → G) × (Fin k → H)) :=
    Equiv.prodCongr (Equiv.piCongrRight σU) (Equiv.piCongrRight σV)
  let φ : ((Fin (k + 1) → G) × (Fin k → H)) → ℂ :=
    fun gh => (∏ i : Fin (k + 1), φU i (gh.1 i)) * (∏ i : Fin k, φV i (gh.2 i))
  refine ⟨σ, φ, ?_, ?_, ?_⟩
  · intro gh
    simp only [openBrickDist, FinDist.independentPair, prodDist, σ, Equiv.prodCongr_apply]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => hpU i (gh.1 i)
    · exact Finset.prod_congr rfl fun i _ => hpV i (gh.2 i)
  · intro gh
    dsimp [φ]
    rw [map_mul, map_prod, map_prod]
    calc
      (∏ i : Fin (k + 1), star (φU i (gh.1 i))) * (∏ i : Fin k, star (φV i (gh.2 i))) *
          ((∏ i : Fin (k + 1), φU i (gh.1 i)) * (∏ i : Fin k, φV i (gh.2 i)))
          = ((∏ i : Fin (k + 1), star (φU i (gh.1 i)) * φU i (gh.1 i)) *
             (∏ i : Fin k, star (φV i (gh.2 i)) * φV i (gh.2 i))) := by
        simp only [Finset.prod_mul_distrib]; ring
      _ = 1 := by
        rw [Finset.prod_eq_one fun i _ => hφU i (gh.1 i),
            Finset.prod_eq_one fun i _ => hφV i (gh.2 i), mul_one]
  · intro gh
    unfold openBrickOp
    have hUlayer : unshiftedLayer U (fun i => σU i (gh.1 i)) =
        (∏ i : Fin (k + 1), φU i (gh.1 i)) • (unshiftedLayer U gh.1 * pauliOp aEnd) := by
      unfold unshiftedLayer
      rw [matchedLayer_mul_pauliOp (unshiftedIdx k) U gh.1 aEnd]
      ext x y
      simp only [matchedLayer, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hUi i (gh.1 i)]
      simp [Matrix.smul_apply, smul_eq_mul]
    have hVlayer : openShiftedLayer V (fun i => σV i (gh.2 i)) =
        (∏ i : Fin k, φV i (gh.2 i)) • (openShiftedLayer V gh.2 * pauliOp aInt) := by
      rw [hopen_int gh.2]
      ext x y
      simp only [openShiftedLayer, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hprod : (∏ i : Fin k,
          V (σV i (gh.2 i))
            (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
             x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
            (y (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
             y (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) =
          (∏ i : Fin k, φV i (gh.2 i)) *
          (∏ i : Fin k,
            (V (gh.2 i) *
              pauliBrick (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                         (a (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))))
              (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
               x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
              (y (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
               y (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hVi i (gh.2 i)]
        simp [Matrix.smul_apply, smul_eq_mul]
      rw [hprod]
      ring
    change unshiftedLayer U (fun i => σU i (gh.1 i)) * openShiftedLayer V (fun i => σV i (gh.2 i)) = _
    rw [hUlayer, hVlayer, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc
      unshiftedLayer U gh.1 * pauliOp aEnd * (openShiftedLayer V gh.2 * pauliOp aInt)
          = unshiftedLayer U gh.1 * (pauliOp aEnd * openShiftedLayer V gh.2) * pauliOp aInt := by
        simp only [Matrix.mul_assoc]
      _ = unshiftedLayer U gh.1 * (openShiftedLayer V gh.2 * pauliOp aEnd) * pauliOp aInt := by
        rw [hcomm_end gh.2]
      _ = unshiftedLayer U gh.1 * openShiftedLayer V gh.2 * (pauliOp aEnd * pauliOp aInt) := by
        simp only [Matrix.mul_assoc]
      _ = unshiftedLayer U gh.1 * openShiftedLayer V gh.2 * pauliOp a := by rw [ha_split]

/-- Open-boundary brickwork exact raw second moment and centered variance (Proposition 2 for
open boundaries, arbitrary endpoints and support). -/
theorem openBrick_variance_eq {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U) (hinvU : PauliBrickInvariant μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) (hinvV : PauliBrickInvariant ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (v : PauliWord (2 * (k + 1))) :
    let la := decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1)
    let ra := decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1)
    let lam := openChainVal la ra (openSupportBits v)
    let law := snapshotLaw (openBrickDist k μ ν) (openBrickOp U V)
      (openBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht
    law.expect (fun gx => (pauliScore (openBrickOp U V) v lam gx) ^ 2) = lam⁻¹ ∧
      law.variance (pauliScore (openBrickOp U V) v lam) =
        lam⁻¹ - ((pauliOp v * ρ).trace).re ^ 2 ∧
      law.variance (pauliScore (openBrickOp U V) v lam) ≤ lam⁻¹ := by
  dsimp only
  have hlam : openChainVal (decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1))
      (decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (openSupportBits v) ≠ 0 :=
    (openChainVal_pos _ _ _).ne'
  have hdiag : ∀ u, frameEntry (openBrickDist k μ ν) (openBrickOp U V) u v =
      if u = v then (openChainVal (decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1))
        (decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (openSupportBits v) : ℂ) else 0 :=
    fun u => openBrick_frameEntry μ U h2U ν V h2V u v
  have hzero : ∀ u, u ≠ pauliId (2 * (k + 1)) →
      thirdMoment (openBrickDist k μ ν) (openBrickOp U V) (pauliOp u) (pauliOp v) (pauliOp v) = 0 :=
    fun u hu => thirdMoment_eq_zero_of_pauliEnsembleInvariant _ _
      (openBrick_pauliEnsembleInvariant μ U hinvU ν V hinvV) hu v
  exact ⟨expect_pauliScore_sq_eq_inv _ _ _ ρ hρ ht v _ hlam hdiag hzero,
    pauliVariance_eq _ _ _ ρ hρ ht v _ hlam hdiag hzero,
    pauliVariance_le _ _ _ ρ hρ ht v _ hlam hdiag hzero⟩

/-- Periodic brickwork exact raw second moment and centered variance (Proposition 2 for
periodic boundaries, arbitrary support). -/
theorem periodicBrick_variance_eq {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (hinvV : PauliBrickInvariant ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (v : PauliWord (2 * (k + 1))) :
    let lam := (chainMatrix (periodicSupportBits v)).trace
    let law := snapshotLaw (periodicBrickDist k μ ν) (periodicBrickOp U V)
      (periodicBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht
    law.expect (fun gx => (pauliScore (periodicBrickOp U V) v lam gx) ^ 2) = lam⁻¹ ∧
      law.variance (pauliScore (periodicBrickOp U V) v lam) =
        lam⁻¹ - ((pauliOp v * ρ).trace).re ^ 2 ∧
      law.variance (pauliScore (periodicBrickOp U V) v lam) ≤ lam⁻¹ := by
  dsimp only
  have hne : periodicSupportBits v ≠ [] := by simp [periodicSupportBits]
  have hlam : (chainMatrix (periodicSupportBits v)).trace ≠ 0 := (periodic_chain_pos _ hne).ne'
  have hdiag : ∀ u, frameEntry (periodicBrickDist k μ ν) (periodicBrickOp U V) u v =
      if u = v then ((chainMatrix (periodicSupportBits v)).trace : ℂ) else 0 :=
    fun u => periodicBrick_frameEntry μ U h2U ν V h2V u v
  have hzero : ∀ u, u ≠ pauliId (2 * (k + 1)) →
      thirdMoment (periodicBrickDist k μ ν) (periodicBrickOp U V) (pauliOp u) (pauliOp v)
        (pauliOp v) = 0 :=
    fun u hu => thirdMoment_eq_zero_of_pauliEnsembleInvariant _ _
      (periodicBrick_pauliEnsembleInvariant μ U ν V hinvV) hu v
  exact ⟨expect_pauliScore_sq_eq_inv _ _ _ ρ hρ ht v _ hlam hdiag hzero,
    pauliVariance_eq _ _ _ ρ hρ ht v _ hlam hdiag hzero,
    pauliVariance_le _ _ _ ρ hρ ht v _ hlam hdiag hzero⟩

/-! ## Section 3: Fresh-copy sample complexity (§4) -/

/-- Chebyshev fresh-copy budget for one Pauli observable at inverse frame eigenvalue `lam⁻¹`:
`M = max 1 ⌈lam⁻¹ / (ε² δ)⌉₊` independent snapshot records. -/
def chebyshevCopies (lam ε δ : ℝ) : ℕ := max 1 ⌈lam⁻¹ / (ε ^ 2 * δ)⌉₊

theorem chebyshevCopies_pos (lam ε δ : ℝ) : 0 < chebyshevCopies lam ε δ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Chebyshev fresh-copy guarantee: with `M = chebyshevCopies lam ε δ` independent snapshot
records, the sample mean of `f_{W(v)}` deviates from `Re Tr(W(v) ρ)` by more than `ε` with
probability at most `δ`. -/
theorem chebyshevCopies_spec {n : ℕ} {G : Type} [Fintype G] [DecidableEq G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) (lam : ℝ) (hlam : lam ≠ 0)
    (hdiag : ∀ u : PauliWord n, frameEntry μ U u v = if u = v then (lam : ℂ) else 0)
    (hzero : ∀ u : PauliWord n, u ≠ pauliId n →
      thirdMoment μ U (pauliOp u) (pauliOp v) (pauliOp v) = 0)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    FinDist.probEvent (L := chebyshevCopies lam ε δ) (snapshotLaw μ U hU ρ hρ ht)
      (fun ω => ε < |FinDist.avg (pauliScore U v lam) ω -
        (snapshotLaw μ U hU ρ hρ ht).expect (pauliScore U v lam)|) ≤ δ := by
  have hL : 0 < chebyshevCopies lam ε δ := chebyshevCopies_pos lam ε δ
  have hcheb := FinDist.chebyshev_avg (snapshotLaw μ U hU ρ hρ ht) (pauliScore U v lam) hL ε hε
  refine hcheb.trans ?_
  have hvar := pauliVariance_le μ U hU ρ hρ ht v lam hlam hdiag hzero
  have hpos : 0 < (chebyshevCopies lam ε δ : ℝ) * ε ^ 2 := by
    have : (0 : ℝ) ≤ (chebyshevCopies lam ε δ : ℝ) := by exact_mod_cast hL.le
    positivity
  rw [div_le_iff₀ hpos]
  have hceil : lam⁻¹ / (ε ^ 2 * δ) ≤ (chebyshevCopies lam ε δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hpos2 : 0 < ε ^ 2 * δ := by positivity
  have h := mul_le_mul_of_nonneg_right hceil hpos2.le
  rw [div_mul_cancel₀ lam⁻¹ hpos2.ne'] at h
  calc
    (snapshotLaw μ U hU ρ hρ ht).variance (pauliScore U v lam) ≤ lam⁻¹ := hvar
    _ ≤ (chebyshevCopies lam ε δ : ℝ) * (ε ^ 2 * δ) := h
    _ = δ * ((chebyshevCopies lam ε δ : ℝ) * ε ^ 2) := by ring

/-- Copy budgets are monotone in the inverse frame eigenvalue: a smaller variance bound never
costs more fresh copies. -/
theorem chebyshevCopies_mono {lam₁ lam₂ : ℝ} (h : lam₁⁻¹ ≤ lam₂⁻¹) (ε δ : ℝ)
    (hpos : 0 ≤ ε ^ 2 * δ) :
    chebyshevCopies lam₁ ε δ ≤ chebyshevCopies lam₂ ε δ :=
  max_le_max (le_refl _) (Nat.ceil_mono (div_le_div_of_nonneg_right h hpos))

/-- Shared-record median-of-means fresh-copy budget for a family of Pauli observables with a
common inverse-frame variance ceiling `lamMax`. -/
def sharedSnapshotBudget (observables : ℕ) (lamMax ε δ : ℝ) : ℕ :=
  medianShotBudget observables lamMax ε δ

theorem sharedSnapshotBudget_eq (observables : ℕ) (lamMax ε δ : ℝ) :
    sharedSnapshotBudget observables lamMax ε δ =
      (2 * medianHalfWidth observables δ + 1) * medianBlockSize lamMax ε :=
  rfl

theorem sharedSnapshotBudget_mono (observables : ℕ) {v₁ v₂ : ℝ} (h : v₁ ≤ v₂)
    (ε δ : ℝ) :
    sharedSnapshotBudget observables v₁ ε δ ≤ sharedSnapshotBudget observables v₂ ε δ := by
  unfold sharedSnapshotBudget medianShotBudget medianBlockSize
  refine Nat.mul_le_mul_left _ (max_le_max (le_refl _) (Nat.ceil_mono ?_))
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)

/-- Median-of-means fresh-copy guarantee: one shared stream of
`sharedSnapshotBudget |Z| lamMax ε δ` snapshot records simultaneously estimates every Pauli
observable `W(v_z)` to accuracy `ε` with total failure probability at most `δ`. -/
theorem sharedSnapshot_median_confidence {n : ℕ} {G Z : Type} [Fintype G] [DecidableEq G]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (μ : FinDist G) (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (vs : Z → PauliWord n) (lams : Z → ℝ) (hlams : ∀ z, lams z ≠ 0)
    (hdiag : ∀ (z : Z) (u : PauliWord n),
      frameEntry μ U u (vs z) = if u = vs z then (lams z : ℂ) else 0)
    (hzero : ∀ (z : Z) (u : PauliWord n), u ≠ pauliId n →
      thirdMoment μ U (pauliOp u) (pauliOp (vs z)) (pauliOp (vs z)) = 0)
    (lamMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hlamMax : ∀ z, (lams z)⁻¹ ≤ lamMax) :
    let m := medianBlockSize lamMax ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (fun gx => pauliScore U (vs z) (lams z) gx) r m record -
          ((pauliOp (vs z) * ρ).trace).re|),
        (sharedShotLaw (snapshotLaw μ U hU ρ hρ ht) r m).prob record) ≤ δ :=
  shared_shot_median_confidence (snapshotLaw μ U hU ρ hρ ht)
    (fun z gx => pauliScore U (vs z) (lams z) gx) (fun z => ((pauliOp (vs z) * ρ).trace).re)
    hε hδ
    (fun z => pauliScore_unbiased_of_entry μ U hU ρ hρ ht (vs z) (lams z) (hlams z) (hdiag z))
    (fun z => (pauliVariance_le μ U hU ρ hρ ht (vs z) (lams z) (hlams z) (hdiag z)
      (hzero z)).trans (hlamMax z))

/-- Multi-observable simultaneous median-of-means guarantee for the explicit 24-element Local
Clifford ensemble (`localCliffordDist n`). -/
theorem localClifford_median_confidence {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (vs : Z → PauliWord n) (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hvMax : ∀ z, (3 : ℝ) ^ pauliWeight (vs z) ≤ vMax) :
    let m := medianBlockSize vMax ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian
          (fun gx => pauliScore localCliffordOp (vs z) ((1 / 3 : ℝ) ^ pauliWeight (vs z)) gx)
          r m record - ((pauliOp (vs z) * ρ).trace).re|),
        (sharedShotLaw
          (snapshotLaw (localCliffordDist n) localCliffordOp localCliffordOp_unitary ρ hρ ht)
          r m).prob record) ≤ δ := by
  refine sharedSnapshot_median_confidence (localCliffordDist n) localCliffordOp
    localCliffordOp_unitary ρ hρ ht vs (fun z => (1 / 3 : ℝ) ^ pauliWeight (vs z))
    (fun _ => by positivity) ?_ ?_ vMax ε δ hε hδ ?_
  · intro z u
    rw [localClifford_frameEntry]
    split_ifs <;> push_cast <;> rfl
  · intro z u hu
    exact thirdMoment_eq_zero_of_pauliEnsembleInvariant _ _
      (localClifford_pauliEnsembleInvariant n) hu (vs z)
  · intro z
    rw [one_div, inv_pow, inv_inv]
    exact hvMax z

/-- Multi-observable simultaneous median-of-means guarantee for periodic two-layer brickwork
circuits with right-Pauli-invariant 2-design bricks (Proposition 2 + Theorem 1 + §4). -/
theorem periodicBrick_median_confidence {k : ℕ} {G H Z : Type}
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) (hinvV : PauliBrickInvariant ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (vs : Z → PauliWord (2 * (k + 1))) (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hvMax : ∀ z, ((chainMatrix (periodicSupportBits (vs z))).trace)⁻¹ ≤ vMax) :
    let m := medianBlockSize vMax ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian
          (fun gx => pauliScore (periodicBrickOp U V) (vs z)
            ((chainMatrix (periodicSupportBits (vs z))).trace) gx)
          r m record - ((pauliOp (vs z) * ρ).trace).re|),
        (sharedShotLaw
          (snapshotLaw (periodicBrickDist k μ ν) (periodicBrickOp U V)
            (periodicBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht)
          r m).prob record) ≤ δ := by
  refine sharedSnapshot_median_confidence (periodicBrickDist k μ ν) (periodicBrickOp U V)
    (periodicBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht vs
    (fun z => (chainMatrix (periodicSupportBits (vs z))).trace)
    (fun z => (periodic_chain_pos _ (by simp [periodicSupportBits])).ne')
    (fun z u => periodicBrick_frameEntry μ U h2U ν V h2V u (vs z))
    (fun z u hu => thirdMoment_eq_zero_of_pauliEnsembleInvariant _ _
      (periodicBrick_pauliEnsembleInvariant μ U ν V hinvV) hu (vs z))
    vMax ε δ hε hδ hvMax

/-- Multi-observable simultaneous median-of-means guarantee for open-boundary two-layer brickwork
circuits with right-Pauli-invariant 2-design bricks (including exact active endpoints). -/
theorem openBrick_median_confidence {k : ℕ} {G H Z : Type}
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U) (hinvU : PauliBrickInvariant μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) (hinvV : PauliBrickInvariant ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (vs : Z → PauliWord (2 * (k + 1))) (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hvMax : ∀ z, (openChainVal (decide (vs z (0 : Fin (2 * (k + 1))) ≠ pauliId1))
        (decide (vs z ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (openSupportBits (vs z)))⁻¹ ≤ vMax) :
    let m := medianBlockSize vMax ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian
          (fun gx => pauliScore (openBrickOp U V) (vs z)
            (openChainVal (decide (vs z (0 : Fin (2 * (k + 1))) ≠ pauliId1))
              (decide (vs z ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (openSupportBits (vs z))) gx)
          r m record - ((pauliOp (vs z) * ρ).trace).re|),
        (sharedShotLaw
          (snapshotLaw (openBrickDist k μ ν) (openBrickOp U V)
            (openBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht)
          r m).prob record) ≤ δ := by
  refine sharedSnapshot_median_confidence (openBrickDist k μ ν) (openBrickOp U V)
    (openBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht vs
    (fun z => openChainVal (decide (vs z (0 : Fin (2 * (k + 1))) ≠ pauliId1))
      (decide (vs z ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (openSupportBits (vs z)))
    (fun z => (openChainVal_pos _ _ _).ne')
    (fun z u => openBrick_frameEntry μ U h2U ν V h2V u (vs z))
    (fun z u hu => thirdMoment_eq_zero_of_pauliEnsembleInvariant _ _
      (openBrick_pauliEnsembleInvariant μ U hinvU ν V hinvV) hu (vs z))
    vMax ε δ hε hδ hvMax

/-! ## Section 4: Circuit resource ledger & Eq. (40) fresh-copy comparison -/

/-- One periodic brickwork round on `2(k+1)` qubits uses `2(k+1)` two-qubit gates
(`k+1` unshifted + `k+1` shifted) in circuit depth 2. -/
def periodicGateCount (k : ℕ) : ℕ := 2 * (k + 1)

/-- One open-boundary brickwork round on `2(k+1)` qubits uses `2k+1` two-qubit gates
(`k+1` unshifted + `k` shifted, with two idle boundary wires) in circuit depth 2. -/
def openGateCount (k : ℕ) : ℕ := 2 * k + 1

/-- Total two-qubit gate count of the full median-of-means Pauli estimation experiment built on
one periodic brickwork round: `copies × gates`. -/
def periodicTotalGates (k L : ℕ) (lamMax ε δ : ℝ) : ℕ :=
  sharedSnapshotBudget L lamMax ε δ * periodicGateCount k

/-- Total two-qubit gate count of the full median-of-means Pauli estimation experiment built on
one open-boundary brickwork round: `copies × (n - 1)`. -/
def openTotalGates (k L : ℕ) (lamMax ε δ : ℝ) : ℕ :=
  sharedSnapshotBudget L lamMax ε δ * openGateCount k

theorem periodicTotalGates_eq (k L : ℕ) (lamMax ε δ : ℝ) :
    periodicTotalGates k L lamMax ε δ =
      (2 * medianHalfWidth L δ + 1) * medianBlockSize lamMax ε * (2 * (k + 1)) := by
  simp [periodicTotalGates, sharedSnapshotBudget, medianShotBudget, periodicGateCount]

theorem openTotalGates_eq (k L : ℕ) (lamMax ε δ : ℝ) :
    openTotalGates k L lamMax ε δ =
      (2 * medianHalfWidth L δ + 1) * medianBlockSize lamMax ε * (2 * k + 1) := by
  simp [openTotalGates, sharedSnapshotBudget, medianShotBudget, openGateCount]

/-- Eq. (40) sample-complexity comparison (Chebyshev): whenever a Pauli word `v` satisfies
Eq. (40) (`|supp_LC(v)| ≥ 0.8 |part_BW(v)| + 1.4 |ṽ|`), the periodic brickwork Chebyshev
fresh-copy budget is at most the Local Clifford Chebyshev fresh-copy budget. -/
theorem chebyshevCopies_periodicBrick_le_localClifford {k : ℕ} (v : PauliWord (2 * (k + 1)))
    (hw : (4 / 5 : ℝ) * ((periodicPart (periodicSupportBits v)).length : ℝ) +
      (7 / 5 : ℝ) * (((periodicSupportBits v).count true : ℕ) : ℝ) ≤ (pauliWeight v : ℝ))
    (ε δ : ℝ) (hpos : 0 ≤ ε ^ 2 * δ) :
    chebyshevCopies ((chainMatrix (periodicSupportBits v)).trace) ε δ ≤
      chebyshevCopies ((1 / 3 : ℝ) ^ pauliWeight v) ε δ := by
  refine chebyshevCopies_mono ?_ ε δ hpos
  rw [one_div, inv_pow, inv_inv]
  exact general_threshold_periodic_eq40 v hw

/-- Eq. (40) sample-complexity comparison (shared median-of-means): whenever a Pauli word `v`
satisfies Eq. (40), the periodic brickwork median-of-means fresh-copy budget for `L` observables
is at most the Local Clifford budget at weight `|supp_LC(v)|`. -/
theorem sharedSnapshotBudget_periodicBrick_le_localClifford {k : ℕ} (v : PauliWord (2 * (k + 1)))
    (hw : (4 / 5 : ℝ) * ((periodicPart (periodicSupportBits v)).length : ℝ) +
      (7 / 5 : ℝ) * (((periodicSupportBits v).count true : ℕ) : ℝ) ≤ (pauliWeight v : ℝ))
    (L : ℕ) (ε δ : ℝ) :
    sharedSnapshotBudget L ((chainMatrix (periodicSupportBits v)).trace)⁻¹ ε δ ≤
      sharedSnapshotBudget L ((3 : ℝ) ^ pauliWeight v) ε δ :=
  sharedSnapshotBudget_mono L (general_threshold_periodic_eq40 v hw) ε δ

/-- Concrete `n = 2` periodic brickwork Erratum `e002` counterexample: for ANY independent
2-qubit unitary 2-designs `(μ, U)` and `(ν, V)` with right-Pauli-invariant `(ν, V)`, estimating
`W(v) = Z ⊗ I` has state-independent raw second moment `5` on both `I/4` and `|00⟩⟨00|`, but
strictly different centered variances `5 ≠ 4`. -/
theorem periodicBrick_n2_variance_erratum {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) (hinvV : PauliBrickInvariant ν V) :
    let v : PauliWord 2 := wordZ0 2
    let lam : ℝ := (chainMatrix (periodicSupportBits (k := 0) v)).trace
    let lawMix := snapshotLaw (periodicBrickDist 0 μ ν) (periodicBrickOp U V)
      (periodicBrickOp_unitary U V h2U.1 h2V.1)
      (maxMixedState 2) (maxMixedState_posSemidef 2) (maxMixedState_trace 2)
    let lawZero := snapshotLaw (periodicBrickDist 0 μ ν) (periodicBrickOp U V)
      (periodicBrickOp_unitary U V h2U.1 h2V.1)
      (zeroCompState 2) (zeroCompState_posSemidef 2) (zeroCompState_trace 2)
    lam = 1 / 5 ∧
      lawMix.expect (fun gx => (pauliScore (periodicBrickOp U V) v lam gx) ^ 2) = 5 ∧
      lawZero.expect (fun gx => (pauliScore (periodicBrickOp U V) v lam gx) ^ 2) = 5 ∧
      lawMix.variance (pauliScore (periodicBrickOp U V) v lam) = 5 ∧
      lawZero.variance (pauliScore (periodicBrickOp U V) v lam) = 4 ∧
      lawMix.variance (pauliScore (periodicBrickOp U V) v lam) ≠
        lawZero.variance (pauliScore (periodicBrickOp U V) v lam) := by
  dsimp only
  have hbits : periodicSupportBits (k := 0) (wordZ0 2) = [true] := by decide
  have hlam : (chainMatrix (periodicSupportBits (k := 0) (wordZ0 2))).trace = 1 / 5 := by
    rw [hbits]
    have h1 : (chainMatrix [true]).trace = periodicFactor 0 := chainMatrix_trace_all_true 0
    rw [h1]
    norm_num [periodicFactor, Qatlib.Papers.BrickShad23.TraceRecurrence.periodicTrace,
      Qatlib.Papers.BrickShad23.TraceRecurrence.periodicAux]
  have htr_mix : ((pauliOp (wordZ0 2) * maxMixedState 2).trace).re = 0 := by
    have hne : wordZ0 2 ≠ pauliId 2 := by
      intro h
      have h0 := congrFun h 0
      simp [wordZ0, pauliId, pauliId1] at h0
    unfold maxMixedState
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, pauliOp_trace, ite_eq_right hne,
      smul_zero, Complex.zero_re]
  have htr_zero : ((pauliOp (wordZ0 2) * zeroCompState 2).trace).re = 1 := by
    have hval : (pauliOp (wordZ0 2) * zeroCompState 2).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zeroCompState, effect,
        Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 2 => (0 : Fin 2))]
      · rw [Finset.sum_eq_single (fun _ : Fin 2 => (0 : Fin 2))]
        · simp [pauliOp, wordZ0, pauliId1, pauli1, Fin.prod_univ_two]
        · intro b _ hb
          have hnb : (fun _ : Fin 2 => (0 : Fin 2)) ≠ b := hb.symm
          simp [hnb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        have hna : (fun _ : Fin 2 => (0 : Fin 2)) ≠ a := ha.symm
        simp [hna]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hval, Complex.one_re]
  have hm := periodicBrick_variance_eq (k := 0) μ U h2U ν V h2V hinvV
    (maxMixedState 2) (maxMixedState_posSemidef 2) (maxMixedState_trace 2) (wordZ0 2)
  have hz := periodicBrick_variance_eq (k := 0) μ U h2U ν V h2V hinvV
    (zeroCompState 2) (zeroCompState_posSemidef 2) (zeroCompState_trace 2) (wordZ0 2)
  refine ⟨hlam, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm.1, hlam]; norm_num
  · rw [hz.1, hlam]; norm_num
  · rw [hm.2.1, hlam, htr_mix]; norm_num
  · rw [hz.2.1, hlam, htr_zero]; norm_num
  · rw [hm.2.1, hz.2.1, hlam, htr_mix, htr_zero]; norm_num

end QatlibClassicalShadows.Papers.BrickShad23.VarianceAndCopies
