/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.BlochAndTomography
public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Higher-order Rényi moments, U-statistic error scaling, and measurement resource budgets

Formalizes [ElbenRandMeas19] (`1812.02624v2`), Appendix A Eqs. (A1)–(A4), §IV.B Eqs. (31)–(32)
statistical-error analysis, simultaneous subsystem dataset reuse, and resource comparison against
full quantum state tomography:
1. **Appendix A higher-order moments & Rényi entropies (Eqs. (A1)–(A4))**:
   - Permutation operators `permOp σ` (Eq. (16)) and `k`-fold tensor powers `tensorPow k A`.
   - Exact identity `Tr(W_σ |s⟩⟨s|^⊗k) = 1` for all `σ ∈ S_k`.
   - `k`-design projective moment identity `E_U[P_U(s)^k] = (1 / D_k) ∑_{σ ∈ S_k} Tr(W_σ ρ^⊗k)`
     (Eq. (A3)), proved to follow automatically from `IsUnitary1Design` (`k = 1`) and
     `IsUnitary2Design` (`k = 2`).
   - Explicit cycle-type expansions for `k = 1, 2, 3` (Eqs. (A1)–(A2), (A4)):
     `E[P_U(s)] = Tr(ρ) / D`, `E[P_U(s)²] = (Tr(ρ)² + Tr(ρ²)) / (D(D+1))`,
     `E[P_U(s)³] = (Tr(ρ)³ + 3 Tr(ρ) Tr(ρ²) + 2 Tr(ρ³)) / (D(D+1)(D+2))`,
     explicit recursive recovery of `Tr(ρ³)`, and `k`-th order Rényi entropy `S^(k)(ρ)`.
2. **Two-stage finite-data U-statistic estimator & exact variance decomposition (§IV.B)**:
   - Unbiased U-statistic `uStat K ω` over `N_M ≥ 2` i.i.d. computational-basis shots per unitary.
   - Exact conditional mean (`uStat_mean`) and exact Hoeffding U-statistic variance formula
     `Var(uStat K) = (4(N_M - 2) / (N_M(N_M - 1))) ζ₁ + (2 / (N_M(N_M - 1))) ζ₂` (`uStat_variance_eq`).
   - Exact two-stage law of total variance (`twoStage_variance_eq`) over `N_U` random unitaries
     and `N_M` shots per unitary.
   - Rigorous global collision variance bound (`global_ustat_total_variance_le`) yielding the
     birthday-paradox `O(D / (N_U N_M²))` term of Eq. (31), plus exact maximally-mixed zero
     unitary-fluctuation variance `2(D+1)²(D-1) / (D² N_U N_M (N_M - 1))` (`global_ustat_maximally_mixed_variance`).
3. **Simultaneous subsystem dataset reuse & measurement resource ledger (§II.A, §IV.B)**:
   - Shared-record median-of-means confidence guarantee showing ONE single local-protocol dataset
     simultaneously estimates all `2^{N_A}` subsystem purities `Tr(ρ_{A'}²)` (`A' ⊆ A`) with
     logarithmic overhead `O(N_A + log(1/δ))` in the number of subsystems (`local_subsystem_reuse_confidence`).
   - Explicit resource ledger comparing global (`O(√D)` shots per unitary at `N_M = ⌈√D⌉`),
     local (depth-1, `N_A` single-qudit gates, 0 entangling gates, `2^{N_A}`-subsystem reuse),
     and standard full tomography (`d^{2 N_A}` settings).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.ElbenRandMeas19.MainResults
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
open QatlibClassicalShadows.Papers.ElbenRandMeas19.BlochAndTomography

namespace QatlibClassicalShadows.Papers.ElbenRandMeas19.HigherMomentsAndError

/-! ## Section 1: Appendix A — Higher-Order Rényi Moments (Eqs. (A1)–(A4)) -/

/-- Copy-permutation operator `W_σ` on `k` copies of `Fin D`:
`(permOp σ) x y = 1` iff `x = y ∘ σ` (§III.A Eq. (16)). -/
def permOp {k D : ℕ} (σ : Equiv.Perm (Fin k)) :
    Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ :=
  Matrix.of fun x y => if x = y ∘ σ then 1 else 0

/-- `k`-fold tensor power `A^⊗k` on `Fin k → Fin D`. -/
def tensorPow {k D : ℕ} (A : Operator D) :
    Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ :=
  Matrix.of fun x y => ∏ i : Fin k, A (x i) (y i)

/-- Rising factorial denominator `D_k = ∏_{i=0}^{k-1} (D + i)` (Appendix A Eq. (A1)). -/
def risingDim (D k : ℕ) : ℂ :=
  ∏ i : Fin k, ((D : ℂ) + (i : ℂ))

/-- `k`-th order Rényi entropy `S^(k)(ρ) = (1 / (1 - k)) log₂ Tr(ρ^k)` (Appendix A p. 13). -/
def renyiK (k : ℕ) {D : ℕ} (ρ : Operator D) : ℝ :=
  (1 / (1 - (k : ℝ))) * Real.logb 2 (ρ ^ k).trace.re

theorem renyiK_two_eq_renyi2 {D : ℕ} (ρ : Operator D) :
    renyiK 2 ρ = renyi2 ρ := by
  unfold renyiK renyi2
  rw [pow_two]
  norm_num

/-- Appendix A p. 13: for EVERY `k`, EVERY `σ ∈ S_k`, and EVERY computational basis state `b`,
`Tr(W_σ |b⟩⟨b|^⊗k) = 1`. -/
theorem trace_permOp_proj_pow {k D : ℕ} (σ : Equiv.Perm (Fin k)) (b : Fin D) :
    (permOp σ * tensorPow (k := k) (Projector ({b} : Finset (Fin D)))).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permOp, tensorPow, Matrix.of_apply]
  have hinner (x : Fin k → Fin D) :
      (∑ y : Fin k → Fin D, (if x = y ∘ σ then (1 : ℂ) else 0) *
        ∏ i : Fin k, Projector ({b} : Finset (Fin D)) (y i) (x i)) =
      ∏ i : Fin k, Projector ({b} : Finset (Fin D)) (x (σ.symm i)) (x i) := by
    rw [Finset.sum_eq_single (x ∘ σ.symm)]
    · have hcomp : x = (x ∘ σ.symm) ∘ σ := by
        funext i; simp [Function.comp]
      rw [ite_eq_left hcomp, one_mul]
      rfl
    · intro y _ hy
      have hne : x ≠ y ∘ σ := by
        intro heq; apply hy; funext i; rw [heq]; simp [Function.comp]
      rw [ite_eq_right hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  rw [Finset.sum_eq_single (fun _ : Fin k => b)]
  · simp [Projector]
  · intro x _ hx
    have hex : ∃ i : Fin k, x i ≠ b := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases heq : x (σ.symm i) = x i
    · rw [heq]; simp [Projector, hi]
    · simp [Projector, heq]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `k`-th projective moment condition for a global unitary `k`-design (Appendix A Eq. (A3)):
`E_U[(U† |b⟩⟨b| U)^⊗k] = (1 / D_k) ∑_{σ ∈ S_k} W_σ`. -/
def HasUnitaryKDesignProjMoment {S : Type} [Fintype S] {D : ℕ} (k : ℕ)
    (μ : FinDist S) (U : S → Operator D) : Prop :=
  ∀ b : Fin D,
    (∑ s : S, (μ.prob s : ℂ) • tensorPow (k := k) (ensembleProjector U (s, b))) =
      (1 / risingDim D k) • ∑ σ : Equiv.Perm (Fin k), permOp σ

/-- Any unitary 1-design satisfies `HasUnitaryKDesignProjMoment 1`. -/
theorem unitary1Design_hasKDesignProjMoment1 {S : Type} [Fintype S] {D : ℕ} (hD : 1 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h1 : IsUnitary1Design μ U) :
    HasUnitaryKDesignProjMoment 1 μ U := by
  intro b
  have htw := h1.2 (Projector ({b} : Finset (Fin D)))
  have htr : (Projector ({b} : Finset (Fin D))).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Projector, Matrix.diagonal_apply_eq, Finset.mem_singleton]
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [htr, Fintype.card_fin] at htw
  have hris : risingDim D 1 = (D : ℂ) := by
    simp [risingDim]
  rw [hris]
  have _ := hD
  ext x y
  have h1s : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPow, Matrix.of_apply,
    Fin.prod_univ_one, h1s, Finset.sum_singleton, permOp, Equiv.Perm.coe_one, Function.comp_id]
  have heval := congrFun (congrFun htw (x 0)) (y 0)
  simp only [twirl1, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at heval
  have hiff : x = y ↔ x 0 = y 0 :=
    ⟨fun h => by rw [h], fun h => funext fun i => by rw [Subsingleton.elim i 0, h]⟩
  simp only [hiff]
  simpa [ensembleProjector] using heval

/-- Any unitary 2-design (`2 ≤ D`) satisfies `HasUnitaryKDesignProjMoment 2`. -/
theorem unitary2Design_hasKDesignProjMoment2 {S : Type} [Fintype S] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h2 : IsUnitary2Design μ U) :
    HasUnitaryKDesignProjMoment 2 μ U := by
  intro b
  have hmom := unitary2Design_hasProjectiveMoment hD μ U h2 b
  have hris : risingDim D 2 = (D : ℂ) * ((D : ℂ) + 1) := by
    simp [risingDim, Fin.prod_univ_two]
  rw [hris]
  ext x y
  have heval := congrFun (congrFun hmom (x 0, x 1)) (y 0, y 1)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.add_apply, Matrix.one_apply, permMatrix, Prod.mk.injEq] at heval
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPow, Matrix.of_apply,
    Fin.prod_univ_two, one_div]
  have hperm2 :
      (∑ σ : Equiv.Perm (Fin 2), permOp σ x y) =
      (if x 0 = y 0 ∧ x 1 = y 1 then (1 : ℂ) else 0) +
      (if x 0 = y 1 ∧ x 1 = y 0 then (1 : ℂ) else 0) := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    rw [huniv, Finset.sum_pair hne]
    simp only [permOp, Matrix.of_apply]
    have h1 : (x = y ∘ (1 : Equiv.Perm (Fin 2))) ↔ (x 0 = y 0 ∧ x 1 = y 1) := by
      constructor
      · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    have h2 : (x = y ∘ Equiv.swap (0 : Fin 2) 1) ↔ (x 0 = y 1 ∧ x 1 = y 0) := by
      constructor
      · intro h
        have a0 := congrFun h 0
        have a1 := congrFun h 1
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right] at a0 a1
        exact ⟨a0, a1⟩
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i
        · simp [Function.comp, h0]
        · simp [Function.comp, h1]
    simp only [h1, h2]
  rw [hperm2]
  simpa using heval

/-- Appendix A Eq. (A3): under any global unitary `k`-design, the `k`-th moment of the Born
probability `P_U(b) = Tr(ρ U† |b⟩⟨b| U)` equals `(1 / D_k) ∑_{σ ∈ S_k} Tr(W_σ ρ^⊗k)`. -/
theorem kth_moment_perm_sum {S : Type} [Fintype S] {D k : ℕ}
    (μ : FinDist S) (U : S → Operator D) (hk : HasUnitaryKDesignProjMoment k μ U)
    (ρ : Operator D) (b : Fin D) :
    (∑ s : S, (μ.prob s : ℂ) * ((ρ * ensembleProjector U (s, b)).trace) ^ k) =
      (1 / risingDim D k) * ∑ σ : Equiv.Perm (Fin k), (permOp σ * tensorPow (k := k) ρ).trace := by
  have htr_pow (A B : Operator D) :
      ((A * B).trace) ^ k = (tensorPow (k := k) A * tensorPow (k := k) B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPow, Matrix.of_apply]
    have hmul : (∑ i : Fin D, ∑ j : Fin D, A i j * B j i) ^ k =
        ∏ _ : Fin k, ∑ p : Fin D × Fin D, A p.1 p.2 * B p.2 p.1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type]
    rw [hmul, Fintype.prod_sum]
    have hbij :
        (∑ f : Fin k → Fin D × Fin D, ∏ i : Fin k, A (f i).1 (f i).2 * B (f i).2 (f i).1) =
        ∑ x : Fin k → Fin D, ∑ y : Fin k → Fin D,
          (∏ i : Fin k, A (x i) (y i)) * (∏ i : Fin k, B (y i) (x i)) := by
      rw [← Fintype.sum_prod_type']
      let e : (Fin k → Fin D × Fin D) ≃ ((Fin k → Fin D) × (Fin k → Fin D)) :=
        { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          invFun := fun ⟨x, y⟩ i => (x i, y i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ fun f => ?_
      simp [e, Finset.prod_mul_distrib]
    exact hbij
  simp_rw [htr_pow]
  have hLHS :
      (∑ s : S, (μ.prob s : ℂ) *
        (tensorPow (k := k) ρ * tensorPow (k := k) (ensembleProjector U (s, b))).trace) =
      (tensorPow (k := k) ρ *
        ∑ s : S, (μ.prob s : ℂ) • tensorPow (k := k) (ensembleProjector U (s, b))).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hLHS, hk b, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
    Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Matrix.trace_mul_comm _ _

private def pick3 {D : ℕ} (a : Fin 3) (x0 x1 x2 : Fin D) : Fin D :=
  match a with | 0 => x0 | 1 => x1 | 2 => x2

private theorem trace_permOp_fin3_cases {D : ℕ} (ρ : Operator D) (σ : Equiv.Perm (Fin 3)) :
    (permOp σ * tensorPow (k := 3) ρ).trace =
      if σ = 1 then ρ.trace ^ 3
      else if σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 then
        ρ.trace * (ρ ^ 2).trace
      else (ρ ^ 3).trace := by
  have heval : (permOp σ * tensorPow (k := 3) ρ).trace =
      ∑ x : Fin 3 → Fin D, ∏ i : Fin 3, ρ (x (σ.symm i)) (x i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permOp, tensorPow, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (x ∘ σ.symm)]
    · have hcomp : x = (x ∘ σ.symm) ∘ σ := by funext i; simp [Function.comp]
      rw [ite_eq_left hcomp, one_mul]; rfl
    · intro y _ hy
      have hne : x ≠ y ∘ σ := by intro h; apply hy; funext i; rw [h]; simp [Function.comp]
      rw [ite_eq_right hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [heval]
  have h3 (a b c : Fin 3) (hperm : σ.symm 0 = a ∧ σ.symm 1 = b ∧ σ.symm 2 = c) :
      (∑ x : Fin 3 → Fin D, ∏ i : Fin 3, ρ (x (σ.symm i)) (x i)) =
      ∑ x0 : Fin D, ∑ x1 : Fin D, ∑ x2 : Fin D,
        ρ (pick3 a x0 x1 x2) x0 * ρ (pick3 b x0 x1 x2) x1 * ρ (pick3 c x0 x1 x2) x2 := by
    let e : (Fin 3 → Fin D) ≃ (Fin D × Fin D × Fin D) :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun ⟨u, v, w⟩ i => pick3 i u v w
        left_inv := fun x => funext fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun t =>
      ρ (pick3 a t.1 t.2.1 t.2.2) t.1 *
      ρ (pick3 b t.1 t.2.1 t.2.2) t.2.1 *
      ρ (pick3 c t.1 t.2.1 t.2.2) t.2.2)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x0 _ => Fintype.sum_prod_type _
    · intro x
      rw [Fin.prod_univ_three, hperm.1, hperm.2.1, hperm.2.2]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [e, pick3]
  have htr1 : ρ.trace = ∑ x : Fin D, ρ x x := rfl
  have htr2 : (ρ ^ 2).trace = ∑ x : Fin D, ∑ y : Fin D, ρ x y * ρ y x := by
    simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have htr3 : (ρ ^ 3).trace = ∑ x : Fin D, ∑ y : Fin D, ∑ z : Fin D, ρ x y * ρ y z * ρ z x := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hall_gen : ∀ τ : Equiv.Perm (Fin 3),
      τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 2 ∨
      τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  rcases hall_gen σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte]
    rw [h3 0 1 2 (by decide), pow_three, htr1]
    simp_rw [pick3, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun x2 _ => by ring
  · have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
    simp only [hne, ↓reduceIte, true_or]
    rw [h3 1 0 2 (by decide), htr1, htr2]
    simp_rw [pick3, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
  · have hne : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
    simp only [hne, ↓reduceIte, true_or, or_true]
    rw [h3 2 1 0 (by decide), htr1, htr2]
    simp_rw [pick3, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun x2 _ => by ring
  · have hne : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
    simp only [hne, ↓reduceIte, or_true]
    rw [h3 0 2 1 (by decide), htr1, htr2]
    simp_rw [pick3, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun x2 _ => by ring
  · have hne1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1 := by decide
    have hne2 : ¬(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 1 ∨
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 2 ∨
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2) := by decide
    simp only [hne1, hne2, ↓reduceIte]
    rw [h3 2 0 1 (by decide), htr3]
    simp_rw [pick3]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun x2 _ => by ring
  · have hne1 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠ 1 := by decide
    have hne2 : ¬(Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 ∨
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 2 ∨
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 1 2) := by decide
    simp only [hne1, hne2, ↓reduceIte]
    rw [h3 1 2 0 (by decide), htr3]
    simp_rw [pick3]
    conv_rhs =>
      arg 2; ext x0; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun x2 _ => by ring

/-- Appendix A Eqs. (A1)–(A4) for `k = 3`: under any global unitary 3-design,
`E_U[P_U(b)³] = (Tr(ρ)³ + 3 Tr(ρ) Tr(ρ²) + 2 Tr(ρ³)) / (D(D+1)(D+2))`, and for any unit-trace
state `ρ` (`Tr(ρ) = 1`), `Tr(ρ³)` is reconstructed recursively from `E_U[P_U(b)³]` and `Tr(ρ²)`. -/
theorem third_moment_and_recursive_trace_cube {S : Type} [Fintype S] {D : ℕ} (hD : 1 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h3 : HasUnitaryKDesignProjMoment 3 μ U)
    (ρ : Operator D) (b : Fin D) :
    (∑ s : S, (μ.prob s : ℂ) * ((ρ * ensembleProjector U (s, b)).trace) ^ 3) =
      (ρ.trace ^ 3 + 3 * ρ.trace * (ρ ^ 2).trace + 2 * (ρ ^ 3).trace) /
        ((D : ℂ) * ((D : ℂ) + 1) * ((D : ℂ) + 2)) ∧
    (ρ.trace = 1 →
      (ρ ^ 3).trace = (1 / 2 : ℂ) *
        ((D : ℂ) * ((D : ℂ) + 1) * ((D : ℂ) + 2) *
          (∑ s : S, (μ.prob s : ℂ) * ((ρ * ensembleProjector U (s, b)).trace) ^ 3) -
          3 * (ρ ^ 2).trace - 1)) := by
  have hmom := kth_moment_perm_sum μ U h3 ρ b
  have hris : risingDim D 3 = (D : ℂ) * ((D : ℂ) + 1) * ((D : ℂ) + 2) := by
    simp [risingDim, Fin.prod_univ_three]
  have hsum6 : (∑ σ : Equiv.Perm (Fin 3), (permOp σ * tensorPow (k := 3) ρ).trace) =
      ρ.trace ^ 3 + 3 * ρ.trace * (ρ ^ 2).trace + 2 * (ρ ^ 3).trace := by
    simp_rw [trace_permOp_fin3_cases]
    have hlist : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
         Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
    rw [hlist]
    have hd1 : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
    have hd2 : Equiv.swap (0 : Fin 3) 1 ∉ ({Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
    have hd3 : Equiv.swap (0 : Fin 3) 2 ∉ ({Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
    have hd4 : Equiv.swap (1 : Fin 3) 2 ∉ ({Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} : Finset _) := by decide
    have hd5 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_insert hd4, Finset.sum_pair hd5]
    have c1 : ¬(Equiv.swap (0 : Fin 3) 1 = 1) := by decide
    have c2 : ¬(Equiv.swap (0 : Fin 3) 2 = 1) := by decide
    have c3 : ¬(Equiv.swap (1 : Fin 3) 2 = 1) := by decide
    have c4 : ¬(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = 1) := by decide
    have c5 : ¬(Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = 1) := by decide
    have c4b : ¬(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 1 ∨
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 2 ∨
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2) := by decide
    have c5b : ¬(Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 ∨
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 2 ∨
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 1 2) := by decide
    simp only [↓reduceIte, c1, c2, c3, c4, c5, c4b, c5b, true_or, or_true]
    ring
  rw [hris, hsum6, one_div_mul_eq_div] at hmom
  refine ⟨hmom, fun htr => ?_⟩
  rw [hmom, htr, one_pow, mul_one]
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD1 : (D : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero D)
  have hD2 : (D : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (D + 1))
  have hden : (D : ℂ) * ((D : ℂ) + 1) * ((D : ℂ) + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hD0 hD1) hD2
  rw [mul_div_cancel₀ _ hden]
  ring

/-! ## Section 2: Unbiased U-Statistic Estimator, Two-Stage Variance, and Eq. (31) Scaling (§IV.B) -/

/-- Unbiased two-shot U-statistic for a symmetric pair kernel `K` over `N_M ≥ 2` i.i.d.
computational-basis measurement outcomes (§IV.B p. 9). -/
def uStat {α : Type} {N_M : ℕ} (K : α → α → ℝ) (ω : Fin N_M → α) : ℝ :=
  (1 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) *
    ∑ i : Fin N_M, ∑ j : Fin N_M, if i ≠ j then K (ω i) (ω j) else 0

/-- Exact pair mean `μ_K = ∑_{a,b} p(a) p(b) K(a, b)` for a fixed setting's outcome law `p`. -/
def pairMean {α : Type} [Fintype α] (p : FinDist α) (K : α → α → ℝ) : ℝ :=
  ∑ a : α, ∑ b : α, p.prob a * p.prob b * K a b

/-- Centered first-order projection variance `ζ₁ = E_a[(E_b[K(a, b)] - μ_K)²]`. -/
def uStatZeta1 {α : Type} [Fintype α] (p : FinDist α) (K : α → α → ℝ) : ℝ :=
  ∑ a : α, p.prob a * ((∑ b : α, p.prob b * K a b) - pairMean p K) ^ 2

/-- Centered pair variance `ζ₂ = E_{a,b}[(K(a, b) - μ_K)²]`. -/
def uStatZeta2 {α : Type} [Fintype α] (p : FinDist α) (K : α → α → ℝ) : ℝ :=
  ∑ a : α, ∑ b : α, p.prob a * p.prob b * (K a b - pairMean p K) ^ 2

/-- `N`-fold i.i.d. product distribution of `p` on `Fin N → α`. -/
def iidLaw {α : Type} [Fintype α] (p : FinDist α) (N : ℕ) : FinDist (Fin N → α) where
  prob ω := p.probOf ω
  nonneg ω := Finset.prod_nonneg fun i _ => p.nonneg (ω i)
  sum_one := p.sum_probOf N

theorem iidLaw_variance_avg {α : Type} [Fintype α] [DecidableEq α]
    (p : FinDist α) (f : α → ℝ) {L : ℕ} (hL : 0 < L) :
    (iidLaw p L).variance (FinDist.avg f) = p.variance f / (L : ℝ) := by
  unfold FinDist.variance FinDist.expect iidLaw
  change (∑ ω : Fin L → α,
      p.probOf ω * (FinDist.avg f ω - ∑ ω' : Fin L → α, p.probOf ω' * FinDist.avg f ω') ^ 2) = _
  rw [FinDist.expect_avg p f hL]
  exact FinDist.expect_avg_sub_sq p f hL

private theorem iid_prod_factor {α : Type} [Fintype α] (p : FinDist α) {N : ℕ}
    (f : Fin N → α → ℝ) :
    (iidLaw p N).expect (fun ω => ∏ i : Fin N, f i (ω i)) =
      ∏ i : Fin N, p.expect (f i) :=
  FinDist.expect_prod p f

private theorem iid_expect_pair {α : Type} [Fintype α] (p : FinDist α) {N : ℕ}
    (i j : Fin N) (hij : i ≠ j) (g : α → α → ℝ) :
    (iidLaw p N).expect (fun ω => g (ω i) (ω j)) =
      ∑ a : α, ∑ b : α, p.prob a * p.prob b * g a b := by
  have hdecomp (a b : α) :
      (iidLaw p N).expect (fun ω => (if ω i = a then (1 : ℝ) else 0) *
        (if ω j = b then (1 : ℝ) else 0)) = p.prob a * p.prob b := by
    have hprod (ω : Fin N → α) :
        (if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) =
        ∏ k : Fin N, if k = i then (if ω k = a then 1 else 0)
                     else if k = j then (if ω k = b then 1 else 0) else 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hjmem, ite_eq_right hij.symm, ite_eq_left rfl]
      have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
          if k = i then (if ω k = a then (1 : ℝ) else 0)
          else if k = j then (if ω k = b then 1 else 0) else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
      rw [hrest, mul_one]
    simp_rw [hprod]
    rw [iid_prod_factor p (fun k x => if k = i then (if x = a then (1 : ℝ) else 0)
                                     else if k = j then (if x = b then 1 else 0) else 1)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hjmem]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
        p.expect (fun x => if k = i then (if x = a then (1 : ℝ) else 0)
                           else if k = j then (if x = b then 1 else 0) else 1)) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj, FinDist.expect, p.sum_one]
    have hi1 : p.expect (fun x => if i = i then (if x = a then (1 : ℝ) else 0)
        else if i = j then (if x = b then 1 else 0) else 1) = p.prob a := by
      simp only [↓reduceIte, FinDist.expect]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hj1 : p.expect (fun x => if j = i then (if x = a then (1 : ℝ) else 0)
        else if j = j then (if x = b then 1 else 0) else 1) = p.prob b := by
      simp only [hij.symm, ↓reduceIte, FinDist.expect]
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hi1, hj1, hrest, mul_one]
  have hpoint (ω : Fin N → α) :
      g (ω i) (ω j) = ∑ a : α, ∑ b : α,
        ((if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0)) * g a b := by
    rw [Finset.sum_eq_single (ω i)]
    · rw [Finset.sum_eq_single (ω j)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hpoint]
  unfold FinDist.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hpull : (∑ ω : Fin N → α, (iidLaw p N).prob ω *
      (((if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0)) * g a b)) =
      (iidLaw p N).expect (fun ω => (if ω i = a then (1 : ℝ) else 0) *
        (if ω j = b then (1 : ℝ) else 0)) * g a b := by
    unfold FinDist.expect
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hpull, hdecomp a b]

private theorem iid_expect_triple {α : Type} [Fintype α] (p : FinDist α) {N : ℕ}
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (g : α → α → α → ℝ) :
    (iidLaw p N).expect (fun ω => g (ω i) (ω j) (ω k)) =
      ∑ a : α, ∑ b : α, ∑ c : α, p.prob a * p.prob b * p.prob c * g a b c := by
  have hdecomp (a b c : α) :
      (iidLaw p N).expect (fun ω => (if ω i = a then (1 : ℝ) else 0) *
        (if ω j = b then (1 : ℝ) else 0) * (if ω k = c then (1 : ℝ) else 0)) =
      p.prob a * p.prob b * p.prob c := by
    have hprod (ω : Fin N → α) :
        (if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
          (if ω k = c then (1 : ℝ) else 0) =
        ∏ t : Fin N, if t = i then (if ω t = a then 1 else 0)
                     else if t = j then (if ω t = b then 1 else 0)
                     else if t = k then (if ω t = c then 1 else 0) else 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hjmem, ite_eq_right hij.symm, ite_eq_left rfl]
      have hkmem : k ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
      rw [← Finset.mul_prod_erase _ _ hkmem, ite_eq_right hik.symm, ite_eq_right hjk.symm,
        ite_eq_left rfl]
      have hrest : (∏ t ∈ ((Finset.univ.erase i).erase j).erase k,
          if t = i then (if ω t = a then (1 : ℝ) else 0)
          else if t = j then (if ω t = b then 1 else 0)
          else if t = k then (if ω t = c then 1 else 0) else 1) = 1 :=
        Finset.prod_eq_one fun t ht => by
          have htk : t ≠ k := (Finset.mem_erase.mp ht).1
          have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
          simp [hti, htj, htk]
      rw [hrest, mul_one, mul_assoc]
    simp_rw [hprod]
    rw [iid_prod_factor p (fun t x => if t = i then (if x = a then (1 : ℝ) else 0)
                                     else if t = j then (if x = b then 1 else 0)
                                     else if t = k then (if x = c then 1 else 0) else 1)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hjmem]
    have hkmem : k ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
    rw [← Finset.mul_prod_erase _ _ hkmem]
    have hrest : (∏ t ∈ ((Finset.univ.erase i).erase j).erase k,
        p.expect (fun x => if t = i then (if x = a then (1 : ℝ) else 0)
                           else if t = j then (if x = b then 1 else 0)
                           else if t = k then (if x = c then 1 else 0) else 1)) = 1 :=
      Finset.prod_eq_one fun t ht => by
        have htk : t ≠ k := (Finset.mem_erase.mp ht).1
        have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
        simp [hti, htj, htk, FinDist.expect, p.sum_one]
    have hi1 : p.expect (fun x => if i = i then (if x = a then (1 : ℝ) else 0)
        else if i = j then (if x = b then 1 else 0)
        else if i = k then (if x = c then 1 else 0) else 1) = p.prob a := by
      simp only [↓reduceIte, FinDist.expect]
      rw [Finset.sum_eq_single a] <;> simp +contextual
    have hj1 : p.expect (fun x => if j = i then (if x = a then (1 : ℝ) else 0)
        else if j = j then (if x = b then 1 else 0)
        else if j = k then (if x = c then 1 else 0) else 1) = p.prob b := by
      simp only [hij.symm, ↓reduceIte, FinDist.expect]
      rw [Finset.sum_eq_single b] <;> simp +contextual
    have hk1 : p.expect (fun x => if k = i then (if x = a then (1 : ℝ) else 0)
        else if k = j then (if x = b then 1 else 0)
        else if k = k then (if x = c then 1 else 0) else 1) = p.prob c := by
      simp only [hik.symm, hjk.symm, ↓reduceIte, FinDist.expect]
      rw [Finset.sum_eq_single c] <;> simp +contextual
    rw [hi1, hj1, hk1, hrest, mul_one, mul_assoc]
  have hpoint (ω : Fin N → α) :
      g (ω i) (ω j) (ω k) = ∑ a : α, ∑ b : α, ∑ c : α,
        ((if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
          (if ω k = c then (1 : ℝ) else 0)) * g a b c := by
    rw [Finset.sum_eq_single (ω i)]
    · rw [Finset.sum_eq_single (ω j)]
      · rw [Finset.sum_eq_single (ω k)] <;> simp +contextual [eq_comm]
      · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [Ne.symm ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hpoint]
  unfold FinDist.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpull : (∑ ω : Fin N → α, (iidLaw p N).prob ω *
      (((if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
        (if ω k = c then (1 : ℝ) else 0)) * g a b c)) =
      (iidLaw p N).expect (fun ω => (if ω i = a then (1 : ℝ) else 0) *
        (if ω j = b then (1 : ℝ) else 0) * (if ω k = c then (1 : ℝ) else 0)) * g a b c := by
    unfold FinDist.expect
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hpull, hdecomp a b c]

private theorem iid_expect_disjoint_pairs {α : Type} [Fintype α] (p : FinDist α) {N : ℕ}
    (i j k l : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (g₁ g₂ : α → α → ℝ) :
    (iidLaw p N).expect (fun ω => g₁ (ω i) (ω j) * g₂ (ω k) (ω l)) =
      (∑ a : α, ∑ b : α, p.prob a * p.prob b * g₁ a b) *
      (∑ c : α, ∑ d : α, p.prob c * p.prob d * g₂ c d) := by
  have hdecomp (a b c d : α) :
      (iidLaw p N).expect (fun ω =>
        (if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
        (if ω k = c then (1 : ℝ) else 0) * (if ω l = d then (1 : ℝ) else 0)) =
      p.prob a * p.prob b * p.prob c * p.prob d := by
    have hprod (ω : Fin N → α) :
        (if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
        (if ω k = c then (1 : ℝ) else 0) * (if ω l = d then (1 : ℝ) else 0) =
        ∏ t : Fin N, if t = i then (if ω t = a then 1 else 0)
                     else if t = j then (if ω t = b then 1 else 0)
                     else if t = k then (if ω t = c then 1 else 0)
                     else if t = l then (if ω t = d then 1 else 0) else 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hjmem, ite_eq_right hij.symm, ite_eq_left rfl]
      have hkmem : k ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
      rw [← Finset.mul_prod_erase _ _ hkmem, ite_eq_right hik.symm, ite_eq_right hjk.symm,
        ite_eq_left rfl]
      have hlmem : l ∈ ((Finset.univ.erase i).erase j).erase k :=
        Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_erase.mpr ⟨hjl.symm,
          Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩⟩⟩
      rw [← Finset.mul_prod_erase _ _ hlmem, ite_eq_right hil.symm, ite_eq_right hjl.symm,
        ite_eq_right hkl.symm, ite_eq_left rfl]
      have hrest : (∏ t ∈ (((Finset.univ.erase i).erase j).erase k).erase l,
          if t = i then (if ω t = a then (1 : ℝ) else 0)
          else if t = j then (if ω t = b then 1 else 0)
          else if t = k then (if ω t = c then 1 else 0)
          else if t = l then (if ω t = d then 1 else 0) else 1) = 1 :=
        Finset.prod_eq_one fun t ht => by
          have htl : t ≠ l := (Finset.mem_erase.mp ht).1
          have htk : t ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp ht).2).2).2).1
          simp [hti, htj, htk, htl]
      rw [hrest, mul_one]; ring
    simp_rw [hprod]
    rw [iid_prod_factor p (fun t x => if t = i then (if x = a then (1 : ℝ) else 0)
                                     else if t = j then (if x = b then 1 else 0)
                                     else if t = k then (if x = c then 1 else 0)
                                     else if t = l then (if x = d then 1 else 0) else 1)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hjmem]
    have hkmem : k ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
    rw [← Finset.mul_prod_erase _ _ hkmem]
    have hlmem : l ∈ ((Finset.univ.erase i).erase j).erase k :=
      Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_erase.mpr ⟨hjl.symm,
        Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩⟩⟩
    rw [← Finset.mul_prod_erase _ _ hlmem]
    have hrest : (∏ t ∈ (((Finset.univ.erase i).erase j).erase k).erase l,
        p.expect (fun x => if t = i then (if x = a then (1 : ℝ) else 0)
                           else if t = j then (if x = b then 1 else 0)
                           else if t = k then (if x = c then 1 else 0)
                           else if t = l then (if x = d then 1 else 0) else 1)) = 1 :=
      Finset.prod_eq_one fun t ht => by
        have htl : t ≠ l := (Finset.mem_erase.mp ht).1
        have htk : t ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp ht).2).2).2).1
        simp [hti, htj, htk, htl, FinDist.expect, p.sum_one]
    have hi1 : p.expect (fun x => if i = i then (if x = a then (1 : ℝ) else 0)
        else if i = j then (if x = b then 1 else 0)
        else if i = k then (if x = c then 1 else 0)
        else if i = l then (if x = d then 1 else 0) else 1) = p.prob a := by
      simp only [↓reduceIte, FinDist.expect]; rw [Finset.sum_eq_single a] <;> simp +contextual
    have hj1 : p.expect (fun x => if j = i then (if x = a then (1 : ℝ) else 0)
        else if j = j then (if x = b then 1 else 0)
        else if j = k then (if x = c then 1 else 0)
        else if j = l then (if x = d then 1 else 0) else 1) = p.prob b := by
      simp only [hij.symm, ↓reduceIte, FinDist.expect]; rw [Finset.sum_eq_single b] <;> simp +contextual
    have hk1 : p.expect (fun x => if k = i then (if x = a then (1 : ℝ) else 0)
        else if k = j then (if x = b then 1 else 0)
        else if k = k then (if x = c then 1 else 0)
        else if k = l then (if x = d then 1 else 0) else 1) = p.prob c := by
      simp only [hik.symm, hjk.symm, ↓reduceIte, FinDist.expect]; rw [Finset.sum_eq_single c] <;> simp +contextual
    have hl1 : p.expect (fun x => if l = i then (if x = a then (1 : ℝ) else 0)
        else if l = j then (if x = b then 1 else 0)
        else if l = k then (if x = c then 1 else 0)
        else if l = l then (if x = d then 1 else 0) else 1) = p.prob d := by
      simp only [hil.symm, hjl.symm, hkl.symm, ↓reduceIte, FinDist.expect]
      rw [Finset.sum_eq_single d] <;> simp +contextual
    rw [hi1, hj1, hk1, hl1, hrest, mul_one]; ring
  have hpoint (ω : Fin N → α) :
      g₁ (ω i) (ω j) * g₂ (ω k) (ω l) = ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
        ((if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
         (if ω k = c then (1 : ℝ) else 0) * (if ω l = d then (1 : ℝ) else 0)) *
          (g₁ a b * g₂ c d) := by
    rw [Finset.sum_eq_single (ω i)]
    · rw [Finset.sum_eq_single (ω j)]
      · rw [Finset.sum_eq_single (ω k)]
        · rw [Finset.sum_eq_single (ω l)] <;> simp +contextual [eq_comm]
        · intro c _ hc; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun d _ => by simp [Ne.symm ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hpoint]
  unfold FinDist.expect
  conv_lhs => dsimp only; simp only [Finset.mul_sum]
  calc
    (∑ ω : Fin N → α, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
      (iidLaw p N).prob ω *
        (((if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
          (if ω k = c then (1 : ℝ) else 0) * (if ω l = d then (1 : ℝ) else 0)) *
            (g₁ a b * g₂ c d)))
        = ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
            (p.prob a * p.prob b * p.prob c * p.prob d) * (g₁ a b * g₂ c d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hpull : (∑ ω : Fin N → α, (iidLaw p N).prob ω *
              (((if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
                (if ω k = c then (1 : ℝ) else 0) * (if ω l = d then (1 : ℝ) else 0)) *
                  (g₁ a b * g₂ c d))) =
              (iidLaw p N).expect (fun ω =>
                (if ω i = a then (1 : ℝ) else 0) * (if ω j = b then (1 : ℝ) else 0) *
                (if ω k = c then (1 : ℝ) else 0) * (if ω l = d then (1 : ℝ) else 0)) *
                (g₁ a b * g₂ c d) := by
            unfold FinDist.expect; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => by ring
          rw [hpull, hdecomp a b c d]
    _ = (∑ a : α, ∑ b : α, p.prob a * p.prob b * g₁ a b) *
        (∑ c : α, ∑ d : α, p.prob c * p.prob d * g₂ c d) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- §IV.B p. 9: for EVERY fixed outcome law `p`, EVERY kernel `K`, and EVERY `N_M ≥ 2`, the
U-statistic `uStat K` is strictly unbiased for `pairMean p K = ∑_{a,b} p(a) p(b) K(a, b)`. -/
theorem uStat_mean {α : Type} [Fintype α] (p : FinDist α) {N_M : ℕ} (hM : 2 ≤ N_M)
    (K : α → α → ℝ) :
    (iidLaw p N_M).expect (uStat K) = pairMean p K := by
  unfold uStat FinDist.expect
  simp_rw [← mul_assoc]
  have hswap :
      (∑ ω : Fin N_M → α, (iidLaw p N_M).prob ω * (1 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) *
        ∑ i : Fin N_M, ∑ j : Fin N_M, if i ≠ j then K (ω i) (ω j) else 0) =
      (1 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) *
        ∑ i : Fin N_M, ∑ j : Fin N_M,
          if i ≠ j then (iidLaw p N_M).expect (fun ω => K (ω i) (ω j)) else 0 := by
    rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext ω; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext ω; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij]
      simp_rw [ite_eq_left hij]
      unfold FinDist.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by ring
    · rw [ite_eq_right hij, mul_zero]
      refine Finset.sum_eq_zero fun ω _ => by simp [hij]
  rw [hswap]
  have hterm (i j : Fin N_M) :
      (if i ≠ j then (iidLaw p N_M).expect (fun ω => K (ω i) (ω j)) else 0) =
      if i ≠ j then pairMean p K else 0 := by
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij]
      exact iid_expect_pair p i j hij K
    · rw [ite_eq_right hij, ite_eq_right hij]
  simp_rw [hterm]
  have hcount (i : Fin N_M) :
      (∑ j : Fin N_M, if i ≠ j then pairMean p K else 0) = ((N_M : ℝ) - 1) * pairMean p K := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (not_not.mpr rfl), zero_add]
    have h1 : (∑ j ∈ Finset.univ.erase i, if i ≠ j then pairMean p K else 0) =
        ∑ _j ∈ Finset.univ.erase i, pairMean p K :=
      Finset.sum_congr rfl fun j hj => ite_eq_left (Ne.symm (Finset.mem_erase.mp hj).1)
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N_M), Nat.cast_one]
  simp_rw [hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMreal : (2 : ℝ) ≤ (N_M : ℝ) := by exact_mod_cast hM
  have hM0 : (N_M : ℝ) ≠ 0 := by linarith
  have hMm1 : (N_M : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hM0, hMm1]

/-- Exact Hoeffding U-statistic variance formula for ANY symmetric kernel `K` and ANY `N_M ≥ 2`:
`Var(uStat K) = (4(N_M - 2) / (N_M(N_M - 1))) ζ₁ + (2 / (N_M(N_M - 1))) ζ₂`. -/
theorem uStat_variance_eq {α : Type} [Fintype α] (p : FinDist α) {N_M : ℕ} (hM : 2 ≤ N_M)
    (K : α → α → ℝ) (hKsym : ∀ a b, K a b = K b a) :
    (iidLaw p N_M).variance (uStat K) =
      (4 * ((N_M : ℝ) - 2) / ((N_M : ℝ) * ((N_M : ℝ) - 1))) * uStatZeta1 p K +
      (2 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) * uStatZeta2 p K := by
  let Kc : α → α → ℝ := fun a b => K a b - pairMean p K
  have hKcsym (a b : α) : Kc a b = Kc b a := by simp [Kc, hKsym a b]
  have hKc_mean : pairMean p Kc = 0 := by
    unfold pairMean Kc
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hp1 : (∑ a : α, ∑ b : α, p.prob a * p.prob b) = 1 := by
      simp_rw [← Finset.mul_sum, p.sum_one, mul_one, p.sum_one]
    unfold pairMean
    rw [hp1, one_mul, sub_self]
  have hMreal : (2 : ℝ) ≤ (N_M : ℝ) := by exact_mod_cast hM
  have hM0 : (N_M : ℝ) ≠ 0 := by linarith
  have hMm1 : (N_M : ℝ) - 1 ≠ 0 := by linarith
  have hden : (N_M : ℝ) * ((N_M : ℝ) - 1) ≠ 0 := mul_ne_zero hM0 hMm1
  have hdiff (ω : Fin N_M → α) : uStat K ω - pairMean p K = uStat Kc ω := by
    unfold uStat Kc
    have hcount : (∑ i : Fin N_M, ∑ j : Fin N_M, if i ≠ j then pairMean p K else 0) =
        (N_M : ℝ) * ((N_M : ℝ) - 1) * pairMean p K := by
      have hi (i : Fin N_M) : (∑ j : Fin N_M, if i ≠ j then pairMean p K else 0) =
          ((N_M : ℝ) - 1) * pairMean p K := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (not_not.mpr rfl), zero_add]
        have h1 : (∑ j ∈ Finset.univ.erase i, if i ≠ j then pairMean p K else 0) =
            ∑ _j ∈ Finset.univ.erase i, pairMean p K :=
          Finset.sum_congr rfl fun j hj => ite_eq_left (Ne.symm (Finset.mem_erase.mp hj).1)
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N_M), Nat.cast_one]
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsub : (∑ i : Fin N_M, ∑ j : Fin N_M, if i ≠ j then K (ω i) (ω j) - pairMean p K else 0) =
        (∑ i : Fin N_M, ∑ j : Fin N_M, if i ≠ j then K (ω i) (ω j) else 0) -
        (∑ i : Fin N_M, ∑ j : Fin N_M, if i ≠ j then pairMean p K else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : i ≠ j <;> simp [h]
    rw [hsub, hcount, mul_sub]
    field_simp [hM0, hMm1]
  have hvar : (iidLaw p N_M).variance (uStat K) = (iidLaw p N_M).expect (fun ω => (uStat Kc ω) ^ 2) := by
    unfold FinDist.variance
    rw [uStat_mean p hM K]
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hdiff ω]
  rw [hvar]
  -- Pair covariance function cov(i, j, k, l) = E[Kc(ω i, ω j) * Kc(ω k, ω l)] for i ≠ j, k ≠ l.
  have hcov (i j k l : Fin N_M) (hij : i ≠ j) (hkl : k ≠ l) :
      (iidLaw p N_M).expect (fun ω => Kc (ω i) (ω j) * Kc (ω k) (ω l)) =
        if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
        else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K
        else 0 := by
    have hz1_eq : (∑ a : α, ∑ b : α, ∑ c : α, p.prob a * p.prob b * p.prob c * (Kc a b * Kc a c)) =
        uStatZeta1 p K := by
      unfold uStatZeta1 Kc
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfactor : (∑ b : α, ∑ c : α, p.prob a * p.prob b * p.prob c *
            ((K a b - pairMean p K) * (K a c - pairMean p K))) =
          p.prob a * ((∑ b : α, p.prob b * (K a b - pairMean p K)) *
                      (∑ c : α, p.prob c * (K a c - pairMean p K))) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hfactor, ← pow_two]
      congr 2
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    by_cases h2ov : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · rw [ite_eq_left h2ov]
      rcases h2ov with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h := iid_expect_pair p i j hij (fun a b => Kc a b * Kc a b)
        simpa [uStatZeta2, Kc, pow_two] using h
      · have h := iid_expect_pair p i j hij (fun a b => Kc a b * Kc b a)
        simp_rw [hKcsym] at h ⊢
        simpa [uStatZeta2, Kc, pow_two] using h
    · rw [ite_eq_right h2ov]
      by_cases h1ov : i = k ∨ i = l ∨ j = k ∨ j = l
      · rw [ite_eq_left h1ov]
        rcases h1ov with rfl | rfl | rfl | rfl
        · have hjl : j ≠ l := fun h => h2ov (Or.inl ⟨rfl, h⟩)
          simpa [hz1_eq] using iid_expect_triple p i j l hij hkl hjl (fun a b c => Kc a b * Kc a c)
        · have hjk : j ≠ k := fun h => h2ov (Or.inr ⟨rfl, h⟩)
          have h := iid_expect_triple p i j k hij hkl.symm hjk (fun a b c => Kc a b * Kc c a)
          rw [h, ← hz1_eq]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by rw [hKcsym c a]
        · have hil : i ≠ l := fun h => h2ov (Or.inr ⟨h, rfl⟩)
          have h := iid_expect_triple p j i l hij.symm hkl hil (fun a b c => Kc b a * Kc a c)
          rw [h, ← hz1_eq]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by rw [hKcsym b a]
        · have hik : i ≠ k := fun h => h2ov (Or.inl ⟨h, rfl⟩)
          have h := iid_expect_triple p j i k hij.symm hkl.symm hik (fun a b c => Kc b a * Kc c a)
          rw [h, ← hz1_eq]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by rw [hKcsym b a, hKcsym c a]
      · rw [ite_eq_right h1ov]
        push Not at h1ov
        rcases h1ov with ⟨hik, hil, hjk, hjl⟩
        rw [iid_expect_disjoint_pairs p i j k l hij hik hil hjk hjl hkl Kc Kc]
        change pairMean p Kc * pairMean p Kc = 0
        rw [hKc_mean, mul_zero]
  -- Expand E[(uStat Kc)²] into the 4-fold sum over (i, j, k, l).
  have hexpand :
      (iidLaw p N_M).expect (fun ω => (uStat Kc ω) ^ 2) =
      (1 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) ^ 2 *
        ∑ i : Fin N_M, ∑ j : Fin N_M, ∑ k : Fin N_M, ∑ l : Fin N_M,
          if i ≠ j ∧ k ≠ l then
            (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
             else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
          else 0 := by
    have hsq (ω : Fin N_M → α) :
        (uStat Kc ω) ^ 2 = (1 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) ^ 2 *
          ∑ i : Fin N_M, ∑ j : Fin N_M, ∑ k : Fin N_M, ∑ l : Fin N_M,
            if i ≠ j ∧ k ≠ l then Kc (ω i) (ω j) * Kc (ω k) (ω l) else 0 := by
      unfold uStat
      rw [mul_pow]
      congr 1
      rw [pow_two]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          split_ifs with h1 h2 h3 <;> simp_all
    simp_rw [hsq]
    unfold FinDist.expect
    simp_rw [← mul_assoc]
    have hpull :
        (∑ ω : Fin N_M → α, (iidLaw p N_M).prob ω * (1 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) ^ 2 *
          ∑ i : Fin N_M, ∑ j : Fin N_M, ∑ k : Fin N_M, ∑ l : Fin N_M,
            if i ≠ j ∧ k ≠ l then Kc (ω i) (ω j) * Kc (ω k) (ω l) else 0) =
        (1 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) ^ 2 *
          ∑ i : Fin N_M, ∑ j : Fin N_M, ∑ k : Fin N_M, ∑ l : Fin N_M,
            if i ≠ j ∧ k ≠ l then
              (iidLaw p N_M).expect (fun ω => Kc (ω i) (ω j) * Kc (ω k) (ω l))
            else 0 := by
      rw [Finset.mul_sum]
      conv_lhs => arg 2; ext ω; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      conv_lhs => arg 2; ext ω; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      conv_lhs => arg 2; ext ω; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      conv_lhs => arg 2; ext ω; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : i ≠ j ∧ k ≠ l
      · rw [ite_eq_left h]
        simp_rw [ite_eq_left h]
        unfold FinDist.expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      · rw [ite_eq_right h, mul_zero]
        refine Finset.sum_eq_zero fun ω _ => by simp [h]
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : i ≠ j ∧ k ≠ l
    · rw [ite_eq_left h, ite_eq_left h]
      exact hcov i j k l h.1 h.2
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hexpand]
  -- Count exact multiplicities for each fixed ordered pair (i, j) with i ≠ j:
  -- 2 pairs (k, l) give ζ₂, and 4(N_M - 2) pairs (k, l) give ζ₁.
  have hinner_count (i j : Fin N_M) (hij : i ≠ j) :
      (∑ k : Fin N_M, ∑ l : Fin N_M,
        if i ≠ j ∧ k ≠ l then
          (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
           else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
        else 0) =
      2 * uStatZeta2 p K + 4 * ((N_M : ℝ) - 2) * uStatZeta1 p K := by
    have hsplit (k : Fin N_M) :
        (∑ l : Fin N_M,
          if i ≠ j ∧ k ≠ l then
            (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
             else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
          else 0) =
        if k = i then uStatZeta2 p K + ((N_M : ℝ) - 2) * uStatZeta1 p K
        else if k = j then uStatZeta2 p K + ((N_M : ℝ) - 2) * uStatZeta1 p K
        else 2 * uStatZeta1 p K := by
      have hcard_er2 (a b : Fin N_M) (hab : a ≠ b) :
          (((Finset.univ.erase a).erase b).card : ℝ) = (N_M : ℝ) - 2 := by
        have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
        have h1 : 1 ≤ N_M := by omega
        have h2 : 1 ≤ N_M - 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]
        push_cast; ring
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_left rfl]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        have h0 : (if k ≠ j ∧ k ≠ k then
            (if (k = k ∧ j = k) ∨ (k = k ∧ j = k) then uStatZeta2 p K
             else if k = k ∨ k = k ∨ j = k ∨ j = k then uStatZeta1 p K else 0) else 0) = 0 := by simp
        have h1 : (if k ≠ j ∧ k ≠ j then
            (if (k = k ∧ j = j) ∨ (k = j ∧ j = k) then uStatZeta2 p K
             else if k = k ∨ k = j ∨ j = k ∨ j = j then uStatZeta1 p K else 0) else 0) =
            uStatZeta2 p K := by simp [hij]
        have hrest : (∑ l ∈ (Finset.univ.erase k).erase j,
            if k ≠ j ∧ k ≠ l then
              (if (k = k ∧ j = l) ∨ (k = l ∧ j = k) then uStatZeta2 p K
               else if k = k ∨ k = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
            else 0) = ((N_M : ℝ) - 2) * uStatZeta1 p K := by
          have heq : (∑ l ∈ (Finset.univ.erase k).erase j,
              if k ≠ j ∧ k ≠ l then
                (if (k = k ∧ j = l) ∨ (k = l ∧ j = k) then uStatZeta2 p K
                 else if k = k ∨ k = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
              else 0) = ∑ _l ∈ (Finset.univ.erase k).erase j, uStatZeta1 p K :=
            Finset.sum_congr rfl fun l hl => by
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp [hij, hlk.symm, hlj.symm]
          rw [heq, Finset.sum_const, nsmul_eq_mul, hcard_er2 k j hij]
        rw [h0, h1, hrest, zero_add]
      · rw [ite_eq_right hki]
        by_cases hkj : k = j
        · subst hkj
          rw [ite_eq_left rfl]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have himem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
          rw [← Finset.add_sum_erase _ _ himem]
          have h0 : (if i ≠ k ∧ k ≠ k then
              (if (i = k ∧ k = k) ∨ (i = k ∧ k = k) then uStatZeta2 p K
               else if i = k ∨ i = k ∨ k = k ∨ k = k then uStatZeta1 p K else 0) else 0) = 0 := by simp
          have h1 : (if i ≠ k ∧ k ≠ i then
              (if (i = k ∧ k = i) ∨ (i = i ∧ k = k) then uStatZeta2 p K
               else if i = k ∨ i = i ∨ k = k ∨ k = i then uStatZeta1 p K else 0) else 0) =
              uStatZeta2 p K := by simp [hij, hij.symm]
          have hrest : (∑ l ∈ (Finset.univ.erase k).erase i,
              if i ≠ k ∧ k ≠ l then
                (if (i = k ∧ k = l) ∨ (i = l ∧ k = k) then uStatZeta2 p K
                 else if i = k ∨ i = l ∨ k = k ∨ k = l then uStatZeta1 p K else 0)
              else 0) = ((N_M : ℝ) - 2) * uStatZeta1 p K := by
            have heq : (∑ l ∈ (Finset.univ.erase k).erase i,
                if i ≠ k ∧ k ≠ l then
                  (if (i = k ∧ k = l) ∨ (i = l ∧ k = k) then uStatZeta2 p K
                   else if i = k ∨ i = l ∨ k = k ∨ k = l then uStatZeta1 p K else 0)
                else 0) = ∑ _l ∈ (Finset.univ.erase k).erase i, uStatZeta1 p K :=
              Finset.sum_congr rfl fun l hl => by
                have hli : l ≠ i := (Finset.mem_erase.mp hl).1
                have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                simp [hij, hlk.symm, hli.symm]
            rw [heq, Finset.sum_const, nsmul_eq_mul, hcard_er2 k i hij.symm]
          rw [h0, h1, hrest, zero_add]
        · rw [ite_eq_right hkj]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          have hli : (if i ≠ j ∧ k ≠ i then
              (if (i = k ∧ j = i) ∨ (i = i ∧ j = k) then uStatZeta2 p K
               else if i = k ∨ i = i ∨ j = k ∨ j = i then uStatZeta1 p K else 0) else 0) =
              uStatZeta1 p K := by simp [hij, hki, Ne.symm hki, Ne.symm hkj]
          have hlj : (if i ≠ j ∧ k ≠ j then
              (if (i = k ∧ j = j) ∨ (i = j ∧ j = k) then uStatZeta2 p K
               else if i = k ∨ i = j ∨ j = k ∨ j = j then uStatZeta1 p K else 0) else 0) =
              uStatZeta1 p K := by simp [hij, Ne.symm hki, hkj]
          have hrest : (∑ l ∈ (Finset.univ.erase i).erase j,
              if i ≠ j ∧ k ≠ l then
                (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
                 else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
              else 0) = 0 :=
            Finset.sum_eq_zero fun l hl => by
              have hlj' : l ≠ j := (Finset.mem_erase.mp hl).1
              have hli' : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              by_cases hkl : k ≠ l <;>
                simp [hij, hkl, Ne.symm hki, Ne.symm hkj, hli'.symm, hlj'.symm]
          rw [hli, hlj, hrest, add_zero]; ring
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hjmem, ite_eq_right hij.symm, ite_eq_left rfl]
    have hrest : (∑ k ∈ (Finset.univ.erase i).erase j,
        if k = i then uStatZeta2 p K + ((N_M : ℝ) - 2) * uStatZeta1 p K
        else if k = j then uStatZeta2 p K + ((N_M : ℝ) - 2) * uStatZeta1 p K
        else 2 * uStatZeta1 p K) = ((N_M : ℝ) - 2) * (2 * uStatZeta1 p K) := by
      have heq : (∑ k ∈ (Finset.univ.erase i).erase j,
          if k = i then uStatZeta2 p K + ((N_M : ℝ) - 2) * uStatZeta1 p K
          else if k = j then uStatZeta2 p K + ((N_M : ℝ) - 2) * uStatZeta1 p K
          else 2 * uStatZeta1 p K) = ∑ _k ∈ (Finset.univ.erase i).erase j, 2 * uStatZeta1 p K :=
        Finset.sum_congr rfl fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
      have hcard : (((Finset.univ.erase i).erase j).card : ℝ) = (N_M : ℝ) - 2 := by
        rw [Finset.card_erase_of_mem hjmem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        have h1 : 1 ≤ N_M := by omega
        have h2 : 1 ≤ N_M - 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
      rw [hcard]
    rw [hrest]; ring
  have houter :
      (∑ i : Fin N_M, ∑ j : Fin N_M, ∑ k : Fin N_M, ∑ l : Fin N_M,
        if i ≠ j ∧ k ≠ l then
          (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
           else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
        else 0) =
      (N_M : ℝ) * ((N_M : ℝ) - 1) * (2 * uStatZeta2 p K + 4 * ((N_M : ℝ) - 2) * uStatZeta1 p K) := by
    have hrow (i : Fin N_M) :
        (∑ j : Fin N_M, ∑ k : Fin N_M, ∑ l : Fin N_M,
          if i ≠ j ∧ k ≠ l then
            (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
             else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
          else 0) =
        ((N_M : ℝ) - 1) * (2 * uStatZeta2 p K + 4 * ((N_M : ℝ) - 2) * uStatZeta1 p K) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h0 : (∑ k : Fin N_M, ∑ l : Fin N_M,
          if i ≠ i ∧ k ≠ l then
            (if (i = k ∧ i = l) ∨ (i = l ∧ i = k) then uStatZeta2 p K
             else if i = k ∨ i = l ∨ i = k ∨ i = l then uStatZeta1 p K else 0) else 0) = 0 := by simp
      rw [h0, zero_add]
      have hrest : (∑ j ∈ Finset.univ.erase i, ∑ k : Fin N_M, ∑ l : Fin N_M,
          if i ≠ j ∧ k ≠ l then
            (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uStatZeta2 p K
             else if i = k ∨ i = l ∨ j = k ∨ j = l then uStatZeta1 p K else 0)
          else 0) = ∑ _j ∈ Finset.univ.erase i,
            (2 * uStatZeta2 p K + 4 * ((N_M : ℝ) - 2) * uStatZeta1 p K) :=
        Finset.sum_congr rfl fun j hj => hinner_count i j (Ne.symm (Finset.mem_erase.mp hj).1)
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N_M), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [houter]
  field_simp [hden]
  ring

/-- Two-stage joint distribution `μ ⋉ q` on `S × β` (draw setting `s ~ μ`, then sample `y ~ q s`). -/
def twoStageLaw {S β : Type} [Fintype S] [Fintype β]
    (μ : FinDist S) (q : S → FinDist β) : FinDist (S × β) where
  prob x := μ.prob x.1 * (q x.1).prob x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) ((q x.1).nonneg x.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (q _).sum_one, mul_one]
    exact μ.sum_one

/-- Exact tower expectation & law of total variance for any two-stage randomized measurement
`twoStageLaw μ q`: `Var(f) = Var_s(E[f | s]) + E_s[Var(f | s)]`. -/
theorem twoStage_mean_and_variance {S β : Type} [Fintype S] [Fintype β]
    (μ : FinDist S) (q : S → FinDist β) (f : S × β → ℝ) :
    (twoStageLaw μ q).expect f = μ.expect (fun s => (q s).expect (fun y => f (s, y))) ∧
    (twoStageLaw μ q).variance f =
      μ.variance (fun s => (q s).expect (fun y => f (s, y))) +
      μ.expect (fun s => (q s).variance (fun y => f (s, y))) := by
  have hmean : (twoStageLaw μ q).expect f =
      μ.expect (fun s => (q s).expect (fun y => f (s, y))) := by
    unfold FinDist.expect twoStageLaw
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  refine ⟨hmean, ?_⟩
  let m : S → ℝ := fun s => (q s).expect (fun y => f (s, y))
  let M : ℝ := μ.expect m
  have hvar_split (s : S) :
      (∑ y : β, (q s).prob y * (f (s, y) - M) ^ 2) =
      (q s).variance (fun y => f (s, y)) + (m s - M) ^ 2 := by
    have hsq (y : β) : (f (s, y) - M) ^ 2 =
        (f (s, y) - m s) ^ 2 + 2 * (m s - M) * (f (s, y) - m s) + (m s - M) ^ 2 := by ring
    simp_rw [hsq, mul_add, Finset.sum_add_distrib]
    have hcross : (∑ y : β, (q s).prob y * (2 * (m s - M) * (f (s, y) - m s))) = 0 := by
      have hpull : (∑ y : β, (q s).prob y * (2 * (m s - M) * (f (s, y) - m s))) =
          2 * (m s - M) * ((∑ y : β, (q s).prob y * f (s, y)) - (∑ y : β, (q s).prob y) * m s) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hpull, (q s).sum_one, one_mul]
      change 2 * (m s - M) * (m s - m s) = 0
      ring
    have hconst : (∑ y : β, (q s).prob y * (m s - M) ^ 2) = (m s - M) ^ 2 := by
      rw [← Finset.sum_mul, (q s).sum_one, one_mul]
    rw [hcross, hconst, add_zero]
    rfl
  unfold FinDist.variance
  rw [hmean]
  unfold FinDist.expect twoStageLaw
  change (∑ x : S × β, μ.prob x.1 * (q x.1).prob x.2 * (f x - M) ^ 2) =
    (∑ s : S, μ.prob s * (m s - M) ^ 2) + ∑ s : S, μ.prob s * (q s).variance (fun y => f (s, y))
  rw [Fintype.sum_prod_type]
  have hrearr (s : S) :
      (∑ y : β, μ.prob s * (q s).prob y * (f (s, y) - M) ^ 2) =
      μ.prob s * ((q s).variance (fun y => f (s, y)) + (m s - M) ^ 2) := by
    rw [← hvar_split s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hrearr, mul_add, Finset.sum_add_distrib]
  ring

/-- Global collision kernel `K_G(a, b) = if a = b then D else -1` (Eq. (4)). -/
def globalCollisionKernel (D : ℕ) (a b : Fin D) : ℝ :=
  if a = b then (D : ℝ) else -1

/-- §IV.B Eq. (31) rigorous two-stage variance bound for global 2-design purity estimation with
`N_U ≥ 1` independent random unitaries and `N_M ≥ 2` independent computational-basis shots per
unitary:
- Strictly unbiased for `Tr(ρ²)`.
- Exact two-stage variance decomposition bounded by
  `(1 / N_U) · (Var_U(m_U) + (4 / N_M) E_U[ζ₁(U)] + 4 (D + 1) / (N_M (N_M - 1)))`,
  exhibiting the `O(D / (N_U N_M²))` birthday-paradox scaling of Eq. (31). -/
theorem global_ustat_total_variance_le {S : Type} [Fintype S] [DecidableEq S] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h2 : IsUnitary2Design μ U)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) {N_U N_M : ℕ} (hU_pos : 1 ≤ N_U) (hM : 2 ≤ N_M) :
    let q : S → FinDist (Fin N_M → Fin D) := fun s =>
      iidLaw (rotatedBornLaw U (fun t => unitary_mem_unitaryGroup (U t) (h2.1 t)) ρ hρ s) N_M
    let law := twoStageLaw μ q
    let est : S × (Fin N_M → Fin D) → ℝ := fun x => uStat (globalCollisionKernel D) x.2
    law.expect est = (ρ ^ 2).trace.re ∧
    (iidLaw law N_U).variance (FinDist.avg est) ≤
      (1 / (N_U : ℝ)) *
        (μ.variance (fun s => pairMean
            (rotatedBornLaw U (fun t => unitary_mem_unitaryGroup (U t) (h2.1 t)) ρ hρ s)
            (globalCollisionKernel D)) +
         (4 / (N_M : ℝ)) * μ.expect (fun s => uStatZeta1
            (rotatedBornLaw U (fun t => unitary_mem_unitaryGroup (U t) (h2.1 t)) ρ hρ s)
            (globalCollisionKernel D)) +
         (4 * ((D : ℝ) + 1) / ((N_M : ℝ) * ((N_M : ℝ) - 1)))) := by
  dsimp only
  let born : S → FinDist (Fin D) :=
    rotatedBornLaw U (fun t => unitary_mem_unitaryGroup (U t) (h2.1 t)) ρ hρ
  let q : S → FinDist (Fin N_M → Fin D) := fun s => iidLaw (born s) N_M
  let law := twoStageLaw μ q
  let est : S × (Fin N_M → Fin D) → ℝ := fun x => uStat (globalCollisionKernel D) x.2
  have hsym : ∀ a b : Fin D, globalCollisionKernel D a b = globalCollisionKernel D b a := by
    intro a b; by_cases h : a = b <;> simp [globalCollisionKernel, h, eq_comm]
  have hcond_mean (s : S) : (q s).expect (fun y => est (s, y)) = pairMean (born s) (globalCollisionKernel D) :=
    uStat_mean (born s) hM (globalCollisionKernel D)
  have hpur_mean : μ.expect (fun s => pairMean (born s) (globalCollisionKernel D)) = (ρ ^ 2).trace.re := by
    have hglob := global_2design_purity hD μ U h2 ρ hρ
    rw [← hglob]
    unfold FinDist.expect pairMean
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [shared_setting_pair_prob]
    simp only [born, globalCollisionKernel, mul_assoc]
  have hmean : law.expect est = (ρ ^ 2).trace.re := by
    rw [(twoStage_mean_and_variance μ q est).1]
    simp_rw [hcond_mean]
    exact hpur_mean
  refine ⟨hmean, ?_⟩
  rw [iidLaw_variance_avg law est (by omega : 0 < N_U), div_eq_inv_mul,
    (twoStage_mean_and_variance μ q est).2]
  simp_rw [hcond_mean, one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcond_var (s : S) :
      (q s).variance (fun y => est (s, y)) ≤
        (4 / (N_M : ℝ)) * uStatZeta1 (born s) (globalCollisionKernel D) +
        (2 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) * uStatZeta2 (born s) (globalCollisionKernel D) := by
    rw [uStat_variance_eq (born s) hM (globalCollisionKernel D) hsym]
    have hz1_nn : 0 ≤ uStatZeta1 (born s) (globalCollisionKernel D) :=
      Finset.sum_nonneg fun a _ => mul_nonneg ((born s).nonneg a) (sq_nonneg _)
    have hMreal : (2 : ℝ) ≤ (N_M : ℝ) := by exact_mod_cast hM
    have hcoeff : 4 * ((N_M : ℝ) - 2) / ((N_M : ℝ) * ((N_M : ℝ) - 1)) ≤ 4 / (N_M : ℝ) := by
      have hN0 : (0 : ℝ) < (N_M : ℝ) := by linarith
      have hNm1 : (0 : ℝ) < (N_M : ℝ) - 1 := by linarith
      rw [div_le_div_iff₀ (mul_pos hN0 hNm1) hN0]
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hcoeff hz1_nn]
  have hexp_var :
      μ.expect (fun s => (q s).variance (fun y => est (s, y))) ≤
        (4 / (N_M : ℝ)) * μ.expect (fun s => uStatZeta1 (born s) (globalCollisionKernel D)) +
        (2 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) *
          μ.expect (fun s => uStatZeta2 (born s) (globalCollisionKernel D)) := by
    have h1 : μ.expect (fun s => (q s).variance (fun y => est (s, y))) ≤
        μ.expect (fun s => (4 / (N_M : ℝ)) * uStatZeta1 (born s) (globalCollisionKernel D) +
          (2 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) * uStatZeta2 (born s) (globalCollisionKernel D)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcond_var s) (μ.nonneg s)
    refine h1.trans (le_of_eq ?_)
    unfold FinDist.expect
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  -- Bound E_U[ζ₂(U)] ≤ 2(D + 1) using E_U[∑_s P_U(s)²] = (1 + Tr(ρ²))/(D + 1) ≤ 2/(D + 1).
  have hzeta2_le (s : S) :
      uStatZeta2 (born s) (globalCollisionKernel D) ≤
        ((D : ℝ) ^ 2 - 1) * (∑ a : Fin D, (born s).prob a ^ 2) + 1 := by
    have hexp_sq :
        uStatZeta2 (born s) (globalCollisionKernel D) =
        (∑ a : Fin D, ∑ b : Fin D, (born s).prob a * (born s).prob b *
          (globalCollisionKernel D a b) ^ 2) -
        (pairMean (born s) (globalCollisionKernel D)) ^ 2 := by
      unfold uStatZeta2
      have hterm (a b : Fin D) :
          (born s).prob a * (born s).prob b * (globalCollisionKernel D a b -
            pairMean (born s) (globalCollisionKernel D)) ^ 2 =
          (born s).prob a * (born s).prob b * (globalCollisionKernel D a b) ^ 2 -
          2 * pairMean (born s) (globalCollisionKernel D) *
            ((born s).prob a * (born s).prob b * globalCollisionKernel D a b) +
          (born s).prob a * (born s).prob b * (pairMean (born s) (globalCollisionKernel D)) ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have hp1 : (∑ a : Fin D, ∑ b : Fin D, (born s).prob a * (born s).prob b) = 1 := by
        simp_rw [← Finset.mul_sum, (born s).sum_one, mul_one, (born s).sum_one]
      have hpm : (∑ a : Fin D, ∑ b : Fin D, (born s).prob a * (born s).prob b *
          globalCollisionKernel D a b) = pairMean (born s) (globalCollisionKernel D) := rfl
      rw [hp1, one_mul, hpm]; ring
    have hKsq :
        (∑ a : Fin D, ∑ b : Fin D, (born s).prob a * (born s).prob b *
          (globalCollisionKernel D a b) ^ 2) =
        ((D : ℝ) ^ 2 - 1) * (∑ a : Fin D, (born s).prob a ^ 2) + 1 := by
      have hsplit (a b : Fin D) :
          (born s).prob a * (born s).prob b * (globalCollisionKernel D a b) ^ 2 =
          (if b = a then ((D : ℝ) ^ 2 - 1) * (born s).prob a ^ 2 else 0) +
          (born s).prob a * (born s).prob b := by
        by_cases h : b = a
        · subst h; simp [globalCollisionKernel]; ring
        · simp [globalCollisionKernel, h, Ne.symm h]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, (born s).sum_one, mul_one]
    rw [hexp_sq, hKsq]
    linarith [sq_nonneg (pairMean (born s) (globalCollisionKernel D))]
  have hsum_sq_eq (s : S) :
      pairMean (born s) (globalCollisionKernel D) =
        ((D : ℝ) + 1) * (∑ a : Fin D, (born s).prob a ^ 2) - 1 := by
    unfold pairMean
    have hsplit (a b : Fin D) :
        (born s).prob a * (born s).prob b * globalCollisionKernel D a b =
        (if b = a then ((D : ℝ) + 1) * (born s).prob a ^ 2 else 0) -
        (born s).prob a * (born s).prob b := by
      by_cases h : b = a
      · subst h; simp [globalCollisionKernel]; ring
      · simp [globalCollisionKernel, h, Ne.symm h]
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, (born s).sum_one, mul_one]
  have hpurity_le_one : (ρ ^ 2).trace.re ≤ 1 := by
    have hpsd : ρ.PosSemidef := hρ.1
    have htr1 : ρ.trace = 1 := hρ.2
    have heig := hpsd.isHermitian.spectral_theorem
    have htr_eig : (∑ i : Fin D, hpsd.isHermitian.eigenvalues i) = 1 := by
      have h := hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [htr1] at h
      have hre := congrArg Complex.re h
      simpa using hre.symm
    have heig_nn : ∀ i : Fin D, 0 ≤ hpsd.isHermitian.eigenvalues i :=
      fun i => hpsd.eigenvalues_nonneg i
    have heig_le1 : ∀ i : Fin D, hpsd.isHermitian.eigenvalues i ≤ 1 := fun i => by
      rw [← htr_eig]
      exact Finset.single_le_sum (fun j _ => heig_nn j) (Finset.mem_univ i)
    set Ueig : Operator D := hpsd.isHermitian.eigenvectorUnitary.val
    set diagL : Operator D := Matrix.diagonal (RCLike.ofReal ∘ hpsd.isHermitian.eigenvalues)
    have hUstar : star Ueig * Ueig = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hpsd.isHermitian.eigenvectorUnitary.prop
    have hρ_eq : ρ = Ueig * diagL * star Ueig := heig
    have hρ2 : ρ ^ 2 = Ueig * (diagL * diagL) * star Ueig := by
      rw [pow_two, hρ_eq]
      calc
        Ueig * diagL * star Ueig * (Ueig * diagL * star Ueig)
            = Ueig * diagL * (star Ueig * Ueig) * diagL * star Ueig := by
              simp only [Matrix.mul_assoc]
        _ = Ueig * (diagL * diagL) * star Ueig := by
              rw [hUstar, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr_sq : (ρ ^ 2).trace = ∑ i : Fin D, ((hpsd.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      rw [hρ2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUstar, Matrix.one_mul]
      simp [diagL, Matrix.trace, Matrix.diag, pow_two]
    have hre_sq : (ρ ^ 2).trace.re = ∑ i : Fin D, hpsd.isHermitian.eigenvalues i ^ 2 := by
      rw [htr_sq, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    rw [hre_sq, ← htr_eig]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := heig_nn i
    have h1 := heig_le1 i
    nlinarith
  have hE_sum_sq :
      μ.expect (fun s => ∑ a : Fin D, (born s).prob a ^ 2) = ((ρ ^ 2).trace.re + 1) / ((D : ℝ) + 1) := by
    have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
    have h1 := hpur_mean
    simp_rw [hsum_sq_eq] at h1
    have hlin : μ.expect (fun s => ((D : ℝ) + 1) * (∑ a : Fin D, (born s).prob a ^ 2) - 1) =
        ((D : ℝ) + 1) * μ.expect (fun s => ∑ a : Fin D, (born s).prob a ^ 2) - 1 := by
      unfold FinDist.expect
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, μ.sum_one]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hlin] at h1
    field_simp [hD1]
    linarith
  have hE_zeta2 : μ.expect (fun s => uStatZeta2 (born s) (globalCollisionKernel D)) ≤
      2 * ((D : ℝ) + 1) := by
    have hstep : μ.expect (fun s => uStatZeta2 (born s) (globalCollisionKernel D)) ≤
        μ.expect (fun s => ((D : ℝ) ^ 2 - 1) * (∑ a : Fin D, (born s).prob a ^ 2) + 1) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hzeta2_le s) (μ.nonneg s)
    have hlin : μ.expect (fun s => ((D : ℝ) ^ 2 - 1) * (∑ a : Fin D, (born s).prob a ^ 2) + 1) =
        ((D : ℝ) ^ 2 - 1) * μ.expect (fun s => ∑ a : Fin D, (born s).prob a ^ 2) + 1 := by
      unfold FinDist.expect
      simp_rw [mul_add, Finset.sum_add_distrib, mul_one, μ.sum_one]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hlin, hE_sum_sq] at hstep
    have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
    have hsimp : ((D : ℝ) ^ 2 - 1) * (((ρ ^ 2).trace.re + 1) / ((D : ℝ) + 1)) + 1 =
        ((D : ℝ) - 1) * ((ρ ^ 2).trace.re + 1) + 1 := by
      have hfac : (D : ℝ) ^ 2 - 1 = ((D : ℝ) - 1) * ((D : ℝ) + 1) := by ring
      rw [hfac]
      field_simp [hD1]
    rw [hsimp] at hstep
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    nlinarith
  have hMreal : (2 : ℝ) ≤ (N_M : ℝ) := by exact_mod_cast hM
  have hpos_coeff : 0 ≤ 2 / ((N_M : ℝ) * ((N_M : ℝ) - 1)) := by
    have : 0 < (N_M : ℝ) * ((N_M : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    positivity
  have hfin : (2 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) *
      μ.expect (fun s => uStatZeta2 (born s) (globalCollisionKernel D)) ≤
      4 * ((D : ℝ) + 1) / ((N_M : ℝ) * ((N_M : ℝ) - 1)) := by
    calc
      (2 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) *
          μ.expect (fun s => uStatZeta2 (born s) (globalCollisionKernel D))
          ≤ (2 / ((N_M : ℝ) * ((N_M : ℝ) - 1))) * (2 * ((D : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hE_zeta2 hpos_coeff
      _ = 4 * ((D : ℝ) + 1) / ((N_M : ℝ) * ((N_M : ℝ) - 1)) := by ring
  linarith

/-- Maximally mixed state `ρ_mix = I / D` on `Fin D`. -/
def maxMixed (D : ℕ) : Operator D :=
  (1 / (D : ℂ)) • (1 : Operator D)

theorem maxMixed_isDensity {D : ℕ} (hD : 1 ≤ D) : IsDensityOperator (maxMixed D) := by
  refine ⟨?_, ?_⟩
  · have heq : maxMixed D = (1 / (D : ℝ)) • (1 : Operator D) := by
      ext i j; by_cases hij : i = j <;> simp [maxMixed, hij, Complex.real_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ 1 / (D : ℝ))
  · have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [maxMixed, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hD0]

/-- §IV.B p. 9 exact closed-form variance and Chebyshev tail bound for the maximally mixed state
`ρ = I / D`: for ANY finite ensemble of unitaries `U` (even without a 2-design!), unitary
fluctuations and first-order shot fluctuations `ζ₁` vanish identically, leaving the pure
birthday-paradox variance `2(D+1)²(D-1) / (D² N_U N_M (N_M - 1))` and Chebyshev tail bound. -/
theorem global_ustat_maximally_mixed_variance {S : Type} [Fintype S] [DecidableEq S]
    {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (hU : ∀ s : S, U s ∈ Matrix.unitaryGroup (Fin D) ℂ)
    {N_U N_M : ℕ} (hU_pos : 1 ≤ N_U) (hM : 2 ≤ N_M) :
    let hρ := maxMixed_isDensity (by omega : 1 ≤ D)
    let born : S → FinDist (Fin D) := rotatedBornLaw U hU (maxMixed D) hρ
    let q : S → FinDist (Fin N_M → Fin D) := fun s => iidLaw (born s) N_M
    let law := twoStageLaw μ q
    let est : S × (Fin N_M → Fin D) → ℝ := fun x => uStat (globalCollisionKernel D) x.2
    law.expect est = 1 / (D : ℝ) ∧
    (iidLaw law N_U).variance (FinDist.avg est) =
      2 * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) - 1) /
        ((D : ℝ) ^ 2 * (N_U : ℝ) * (N_M : ℝ) * ((N_M : ℝ) - 1)) ∧
    ∀ ε : ℝ, 0 < ε →
      FinDist.probEvent (L := N_U) law (fun ω => ε < |FinDist.avg est ω - 1 / (D : ℝ)|) ≤
        2 * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) - 1) /
          ((D : ℝ) ^ 2 * (N_U : ℝ) * (N_M : ℝ) * ((N_M : ℝ) - 1) * ε ^ 2) := by
  dsimp only
  let hρ := maxMixed_isDensity (by omega : 1 ≤ D)
  let born : S → FinDist (Fin D) := rotatedBornLaw U hU (maxMixed D) hρ
  let q : S → FinDist (Fin N_M → Fin D) := fun s => iidLaw (born s) N_M
  let law := twoStageLaw μ q
  let est : S × (Fin N_M → Fin D) → ℝ := fun x => uStat (globalCollisionKernel D) x.2
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  have hMreal : (2 : ℝ) ≤ (N_M : ℝ) := by exact_mod_cast hM
  have hUreal : (1 : ℝ) ≤ (N_U : ℝ) := by exact_mod_cast hU_pos
  have hMne : (N_M : ℝ) ≠ 0 := by linarith
  have hMm1ne : (N_M : ℝ) - 1 ≠ 0 := by linarith
  have hUne : (N_U : ℝ) ≠ 0 := by linarith
  have hprob (s : S) (a : Fin D) : (born s).prob a = 1 / (D : ℝ) := by
    rw [rotated_born_prob]
    have hUU : U s * (U s)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU s)
    unfold maxMixed
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    simp
  have hpair (s : S) : pairMean (born s) (globalCollisionKernel D) = 1 / (D : ℝ) := by
    unfold pairMean
    simp_rw [hprob]
    have hrow (a : Fin D) :
        (∑ b : Fin D, 1 / (D : ℝ) * (1 / (D : ℝ)) * globalCollisionKernel D a b) =
        1 / (D : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hdiag : 1 / (D : ℝ) * (1 / (D : ℝ)) * globalCollisionKernel D a a = 1 / (D : ℝ) := by
        simp [globalCollisionKernel]; field_simp [hDne]
      have hoff : (∑ b ∈ Finset.univ.erase a,
          1 / (D : ℝ) * (1 / (D : ℝ)) * globalCollisionKernel D a b) =
          -((D : ℝ) - 1) / (D : ℝ) ^ 2 := by
        have h1 : (∑ b ∈ Finset.univ.erase a,
            1 / (D : ℝ) * (1 / (D : ℝ)) * globalCollisionKernel D a b) =
            ∑ _b ∈ Finset.univ.erase a, (-(1 / (D : ℝ) ^ 2)) :=
          Finset.sum_congr rfl fun b hb => by
            have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
            simp [globalCollisionKernel, hne]; ring
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
        ring
      rw [hdiag, hoff]
      field_simp [hDne]
      ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hDne]
  have hz1 (s : S) : uStatZeta1 (born s) (globalCollisionKernel D) = 0 := by
    unfold uStatZeta1
    rw [hpair s]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hinner : (∑ b : Fin D, (born s).prob b * globalCollisionKernel D a b) = 1 / (D : ℝ) := by
      simp_rw [hprob]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hdiag : 1 / (D : ℝ) * globalCollisionKernel D a a = 1 := by
        simp [globalCollisionKernel, hDne]
      have hoff : (∑ b ∈ Finset.univ.erase a, 1 / (D : ℝ) * globalCollisionKernel D a b) =
          -((D : ℝ) - 1) / (D : ℝ) := by
        have h1 : (∑ b ∈ Finset.univ.erase a, 1 / (D : ℝ) * globalCollisionKernel D a b) =
            ∑ _b ∈ Finset.univ.erase a, (-(1 / (D : ℝ))) :=
          Finset.sum_congr rfl fun b hb => by
            have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
            simp [globalCollisionKernel, hne]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
        ring
      rw [hdiag, hoff]
      field_simp [hDne]
      ring
    rw [hinner, sub_self, zero_pow (by norm_num), mul_zero]
  have hz2 (s : S) :
      uStatZeta2 (born s) (globalCollisionKernel D) =
        ((D : ℝ) + 1) ^ 2 * ((D : ℝ) - 1) / (D : ℝ) ^ 2 := by
    unfold uStatZeta2
    rw [hpair s]
    simp_rw [hprob]
    have hrow (a : Fin D) :
        (∑ b : Fin D, 1 / (D : ℝ) * (1 / (D : ℝ)) *
          (globalCollisionKernel D a b - 1 / (D : ℝ)) ^ 2) =
        ((D : ℝ) + 1) ^ 2 * ((D : ℝ) - 1) / (D : ℝ) ^ 3 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hdiag : 1 / (D : ℝ) * (1 / (D : ℝ)) *
          (globalCollisionKernel D a a - 1 / (D : ℝ)) ^ 2 =
          ((D : ℝ) ^ 2 - 1) ^ 2 / (D : ℝ) ^ 4 := by
        simp [globalCollisionKernel]
        field_simp [hDne]
      have hoff : (∑ b ∈ Finset.univ.erase a,
          1 / (D : ℝ) * (1 / (D : ℝ)) * (globalCollisionKernel D a b - 1 / (D : ℝ)) ^ 2) =
          ((D : ℝ) - 1) * ((D : ℝ) + 1) ^ 2 / (D : ℝ) ^ 4 := by
        have h1 : (∑ b ∈ Finset.univ.erase a,
            1 / (D : ℝ) * (1 / (D : ℝ)) * (globalCollisionKernel D a b - 1 / (D : ℝ)) ^ 2) =
            ∑ _b ∈ Finset.univ.erase a, (((D : ℝ) + 1) ^ 2 / (D : ℝ) ^ 4) :=
          Finset.sum_congr rfl fun b hb => by
            have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
            simp [globalCollisionKernel, hne]
            field_simp [hDne]
            ring
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
        ring
      rw [hdiag, hoff]
      field_simp [hDne]
      ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hDne]
  have hsym : ∀ a b : Fin D, globalCollisionKernel D a b = globalCollisionKernel D b a := by
    intro a b; by_cases h : a = b <;> simp [globalCollisionKernel, h, eq_comm]
  have hcond_mean (s : S) : (q s).expect (fun y => est (s, y)) = 1 / (D : ℝ) := by
    rw [uStat_mean (born s) hM (globalCollisionKernel D), hpair s]
  have hmean : law.expect est = 1 / (D : ℝ) := by
    rw [(twoStage_mean_and_variance μ q est).1]
    simp_rw [hcond_mean]
    unfold FinDist.expect
    rw [← Finset.sum_mul, μ.sum_one, one_mul]
  have hlaw_var : law.variance est =
      2 * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) - 1) /
        ((D : ℝ) ^ 2 * (N_M : ℝ) * ((N_M : ℝ) - 1)) := by
    rw [(twoStage_mean_and_variance μ q est).2]
    simp_rw [hcond_mean]
    have hvarU : μ.variance (fun _ => (1 / (D : ℝ))) = 0 := by
      unfold FinDist.variance FinDist.expect
      have hconst : (∑ x : S, μ.prob x * (1 / (D : ℝ))) = 1 / (D : ℝ) := by
        rw [← Finset.sum_mul, μ.sum_one, one_mul]
      rw [hconst]
      simp
    have hcond_var (s : S) : (q s).variance (fun y => est (s, y)) =
        2 * ((D : ℝ) + 1) ^ 2 * ((D : ℝ) - 1) /
          ((D : ℝ) ^ 2 * (N_M : ℝ) * ((N_M : ℝ) - 1)) := by
      rw [uStat_variance_eq (born s) hM (globalCollisionKernel D) hsym, hz1 s, hz2 s, mul_zero,
        zero_add]
      field_simp [hDne, hMne, hMm1ne]
    simp_rw [hvarU, zero_add, hcond_var]
    unfold FinDist.expect
    rw [← Finset.sum_mul, μ.sum_one, one_mul]
  refine ⟨hmean, ?_, ?_⟩
  · rw [iidLaw_variance_avg law est (by omega : 0 < N_U), hlaw_var]
    field_simp [hDne, hUne, hMne, hMm1ne]
  · intro ε hε
    have hcheb := FinDist.chebyshev_avg (L := N_U) law est (by omega : 0 < N_U) ε hε
    rw [hmean, hlaw_var] at hcheb
    have hεne : ε ≠ 0 := ne_of_gt hε
    refine hcheb.trans (le_of_eq ?_)
    field_simp [hDne, hUne, hMne, hMm1ne, hεne]

/-! ## Section 3: Simultaneous Subsystem Dataset Reuse and Resource Ledger (§II.A, §IV.B) -/

/-- Local Hamming kernel evaluated on any chosen subsystem `A' ⊆ Fin n` from full-system outcome
strings `s₁, s₂ : Fin n → Fin d` (reusing one dataset across all `2^n` subsystems, §II.A & §IV.B). -/
def subsysHammingKernel {n d : ℕ} (A' : Finset (Fin n)) (s₁ s₂ : Fin n → Fin d) : ℝ :=
  (d : ℝ) ^ A'.card * (-(d : ℝ)) ^ (-((A'.filter (fun i => s₁ i ≠ s₂ i)).card : ℤ))

/-- Simultaneous shared-record median-of-means confidence guarantee across ALL `2^n` subsystems
`A' : Finset (Fin n)`: ONE single local-protocol dataset of `2r + 1` blocks of `m` rounds
simultaneously estimates every subsystem purity `μ_sub A'` to additive error `ε` with failure
probability at most `δ` (logarithmic `O(n + log(1/δ))` overhead over all `2^n` subsystems). -/
theorem local_subsystem_reuse_confidence {n d N_M : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (law : FinDist (S × (Fin N_M → Fin n → Fin d)))
    (μ_sub : Finset (Fin n) → ℝ)
    (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hmean : ∀ A' : Finset (Fin n),
      law.expect (fun x => uStat (subsysHammingKernel A') x.2) = μ_sub A')
    (hvar : ∀ A' : Finset (Fin n),
      law.variance (fun x => uStat (subsysHammingKernel A') x.2) ≤ vMax) :
    let m := medianBlockSize vMax ε
    let r := medianHalfWidth (2 ^ n) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ A' : Finset (Fin n),
          ε < |sharedShotMedian
              (fun x : S × (Fin N_M → Fin n → Fin d) => uStat (subsysHammingKernel A') x.2)
              r m record - μ_sub A'|),
      (sharedShotLaw law r m).prob record) ≤ δ := by
  dsimp only
  have hcard : Fintype.card (Finset (Fin n)) = 2 ^ n := by simp
  have hconf := shared_shot_median_confidence (Z := Finset (Fin n)) law
    (fun A' (x : S × (Fin N_M → Fin n → Fin d)) => uStat (subsysHammingKernel A') x.2)
    μ_sub hε hδ hmean hvar
  dsimp only at hconf
  generalize Fintype.card (Finset (Fin n)) = N at hconf hcard
  subst hcard
  exact hconf

/-- Resource ledger: local randomized measurement uses depth `1` (`n` single-qudit gates, `0`
entangling gates per setting) and simultaneously covers all `2^n` subsystems; standard full
tomography requires at least `d^(2n)` settings (§II p. 2), strictly exceeding the global protocol's
`√(d^n)` birthday-paradox shot factor for all `d ≥ 2`, `n ≥ 1`. -/
def localCircuitDepth : ℕ := 1
def localEntanglingGates : ℕ := 0
def localSingleQuditGates (n : ℕ) : ℕ := n
def standardTomographySettings (d n : ℕ) : ℕ := d ^ (2 * n)

theorem resource_ledger_comparison (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    localCircuitDepth = 1 ∧
    localEntanglingGates = 0 ∧
    localSingleQuditGates n = n ∧
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
    Real.sqrt ((d : ℝ) ^ n) < (standardTomographySettings d n : ℝ) := by
  refine ⟨rfl, rfl, rfl, by simp, ?_⟩
  unfold standardTomographySettings
  have h1 : (1 : ℝ) < (d : ℝ) ^ n := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact one_lt_pow₀ hd1 (by omega)
  have hpos : (0 : ℝ) ≤ (d : ℝ) ^ n := by positivity
  calc
    Real.sqrt ((d : ℝ) ^ n) < (d : ℝ) ^ n := by
      have hsq : Real.sqrt ((d : ℝ) ^ n) < Real.sqrt ((d : ℝ) ^ n) * Real.sqrt ((d : ℝ) ^ n) := by
        have hs1 : 1 < Real.sqrt ((d : ℝ) ^ n) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) h1
        nlinarith
      rwa [Real.mul_self_sqrt hpos] at hsq
    _ < ((d ^ (2 * n) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, mul_comm 2 n, pow_mul, pow_two]
      nlinarith

end QatlibClassicalShadows.Papers.ElbenRandMeas19.HigherMomentsAndError
