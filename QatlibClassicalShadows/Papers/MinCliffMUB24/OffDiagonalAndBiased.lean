/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel
public import QatlibClassicalShadows.Papers.ShadowTomog26.EnergyEstimate.SharedShotMedian
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Off-diagonal coherence bounds and biased-MCM shadow estimation

Formalizes [MinCliffMUB24], §V Theorem 1–2 & Appendix C.1–C.4 (`c003`, `c004`) and
§VI Eqs. (17)–(21) & Theorem 3 & Appendix D.1–D.2 (`c005`):
1. **General observable centering, Theorem 1 Cases I–IV & fresh-copy budgets (`c003`)**:
   Extends `MatrixMoments` from traceless observables to arbitrary Hermitian `O` via
   `centeredOp d O = O - (Tr(O)/d) • 1`, proves Appendix C.2 Cases I–IV (Eqs. (C7)–(C9)), and
   derives single-observable Chebyshev and multi-observable shared-record median-of-means fresh-copy
   guarantees.
2. **Theorem 2 Eq. (16), separate diagonal/off-diagonal strategy & GHZ fidelity (`c004`)**:
   Introduces `MubVectors d` (and instantiates it for the concrete finite-field S/CZ/H frame
   `fieldMubVectors b k`), proves `Var_MCM(O_F) ≤ ((d + 1) / d) · C_{ℓ₁}(O)²` for any chosen MUB
   basis `j₀`, formalizes the separate diagonal + off-diagonal paired measurement strategy, and
   verifies the `n`-qubit GHZ fidelity (`C_{ℓ₁}(|GHZ⟩⟨GHZ|) = 1`, constant off-diagonal variance
   `≤ (2^n + 1)/2^n ≤ 2` vs. exponential `Θ(2^n)` full uniform MCM variance).
3. **Biased-MCM shadow estimation, Theorem 3 & optimality (`c005`)**:
   Derives the canonical MUB decomposition Eq. (18), handles scalar observables by a zero-variance
   constant score and general non-constant observables by omitting zero-weight bases (`p_U = 0` when
   `B_U = 0`), proves unbiasedness (Eqs. (D1), (D7)), the state-independent variance upper bound
   `∑ B_U² / p_U` (Eq. (D4)), Cauchy–Schwarz optimality of `p_U = B_U / ∑ B_{U'}` (Eq. (19), (D5)),
   the stabilizer-norm bound `∑ B_U ≤ D(O₀)` and `Var ≤ (∑ B_U)² ≤ D(O₀)²` (Eq. (21), (D6)) for the
   concrete finite-field MUB ensemble, and fresh-copy biased-MCM sample complexity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Module Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MinCliffMUB24.SettingMinimum
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open Qatlib.Papers.MUBShadowWC23.UniformChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
open QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout
open QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram
open QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement
open QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
open QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments
open QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.OffDiagonalAndBiased

/-! ## Section 1: General observable centering, Theorem 1 Cases I–IV, and fresh-copy budgets -/

/-- Traceless part `O₀ = O - (Tr(O) / d) · I` of an observable `O` on `Fin d` (Appendix C.1). -/
def centeredOp (d : ℕ) (O : Operator d) : Operator d :=
  O - (O.trace / (d : ℂ)) • (1 : Operator d)

theorem trace_hermitian_real {d : ℕ} (O : Operator d) (hO : Oᴴ = O) :
    (O.trace.re : ℂ) = O.trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hO]

theorem centeredOp_hermitian {d : ℕ} (O : Operator d) (hO : Oᴴ = O) :
    (centeredOp d O)ᴴ = centeredOp d O := by
  unfold centeredOp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hO]
  congr 1
  have htr : star (O.trace / (d : ℂ)) = O.trace / (d : ℂ) := by
    rw [star_div₀, Complex.star_def, ← Complex.star_def, ← Matrix.trace_conjTranspose, hO,
      Complex.star_def, Complex.conj_natCast]
  rw [htr]

theorem centeredOp_trace {d : ℕ} (hd : 0 < d) (O : Operator d) :
    (centeredOp d O).trace = 0 := by
  have hdn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [centeredOp, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  field_simp [hdn]
  ring

theorem centeredOp_overlap {d : ℕ} (frame : MubProjectors d) (O : Operator d) (hO : Oᴴ = O)
    (x : Outcome d) :
    overlap frame (centeredOp d O) x = overlap frame O x - O.trace.re / (d : ℝ) := by
  unfold overlap centeredOp
  rw [sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul, frame.atomTrace,
    smul_eq_mul, mul_one, Complex.sub_re]
  congr 1
  rw [← trace_hermitian_real O hO]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Full uniform MCM shadow estimator `Ô = (d + 1) Tr(O₀ Φ_{U,b}) + Tr(O) / d` for an arbitrary
(not necessarily traceless) observable `O`. -/
def uniformScore {d : ℕ} (frame : MubProjectors d) (O : Operator d) (x : Outcome d) : ℝ :=
  ((d : ℝ) + 1) * overlap frame (centeredOp d O) x + O.trace.re / (d : ℝ)

private theorem expect_add_const {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) (c : ℝ) :
    p.expect (fun x => f x + c) = p.expect f + c := by
  unfold FinDist.expect
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one, one_mul]

private theorem variance_add_const {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) (c : ℝ) :
    p.variance (fun x => f x + c) = p.variance f := by
  unfold FinDist.variance
  rw [expect_add_const]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  ring

theorem uniformScore_mean {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (O state : Operator d) (hO : Oᴴ = O) (hstate : stateᴴ = state)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) :
    (bornLaw frame state htrace hborn).expect (uniformScore frame O) = (O * state).trace.re := by
  unfold uniformScore
  rw [expect_add_const, born_score_mean frame hd effects (centeredOp d O) state
    (centeredOp_hermitian O hO) hstate (centeredOp_trace hd O) htrace hborn]
  unfold centeredOp
  rw [sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul, htrace,
    smul_eq_mul, mul_one, Complex.sub_re, ← trace_hermitian_real O hO]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

theorem uniformScore_variance_eq {d : ℕ} (frame : MubProjectors d) (O state : Operator d)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) :
    (bornLaw frame state htrace hborn).variance (uniformScore frame O) =
      (bornLaw frame state htrace hborn).variance
        (fun x => ((d : ℝ) + 1) * overlap frame (centeredOp d O) x) :=
  variance_add_const _ _ _

theorem uniformScore_variance_le {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (O state : Operator d) (hO : Oᴴ = O) (hstate : stateᴴ = state)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) :
    (bornLaw frame state htrace hborn).variance (uniformScore frame O) ≤
      ((d : ℝ) + 1) * (centeredOp d O * centeredOp d O).trace.re := by
  rw [uniformScore_variance_eq, FinDist.variance_eq_expect_sq_sub]
  have h2 := born_second_le frame hd effects (centeredOp d O) state
    (centeredOp_hermitian O hO) (centeredOp_trace hd O) htrace hborn
  have hsq : 0 ≤ ((bornLaw frame state htrace hborn).expect
      (fun x => ((d : ℝ) + 1) * overlap frame (centeredOp d O) x)) ^ 2 := sq_nonneg _
  have _ := hstate
  linarith

theorem sum_overlap_eq_one {d : ℕ} (frame : MubProjectors d) (state : Operator d)
    (htrace : state.trace = 1) (j : Fin (d + 1)) :
    (∑ k : Fin d, overlap frame state (j, k)) = 1 := by
  have hs : (∑ k : Fin d, (state * frame.atom j k).trace) = 1 := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, frame.complete, Matrix.mul_one, htrace]
  have hr := congrArg Complex.reAddGroupHom hs
  rw [map_sum] at hr
  simpa [overlap] using hr

/-- Appendix C.2 Case I (Eq. (C7)): if some basis projector `x` has `a₁ ≤ ⟨ρ⟩_x` and
`a₂ ≤ |⟨O₀⟩_x|`, then `(d + 1) a₂² a₁ - (Re Tr(O₀ ρ))² ≤ Var(Ô)`. -/
theorem caseI_variance_lower {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (O₀ state : Operator d) (hO : O₀ᴴ = O₀) (hstate : stateᴴ = state) (hT : O₀.trace = 0)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    (x : Outcome d) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hρ : a₁ ≤ overlap frame state x) (hobs : a₂ ≤ |overlap frame O₀ x|) :
    ((d : ℝ) + 1) * a₂ ^ 2 * a₁ - ((O₀ * state).trace.re) ^ 2 ≤
      (bornLaw frame state htrace hborn).variance (fun y => ((d : ℝ) + 1) * overlap frame O₀ y) := by
  rw [born_score_variance frame hd effects O₀ state hO hstate hT htrace hborn]
  apply sub_le_sub_right
  have hterm : a₂ ^ 2 * a₁ ≤ (overlap frame O₀ x) ^ 2 * overlap frame state x := by
    have hsq : a₂ ^ 2 ≤ (overlap frame O₀ x) ^ 2 := by
      have := mul_self_le_mul_self ha₂ hobs
      simpa [pow_two, sq_abs] using this
    exact mul_le_mul hsq hρ ha₁ (sq_nonneg _)
  have hsingle : (overlap frame O₀ x) ^ 2 * overlap frame state x ≤
      ∑ y : Outcome d, (overlap frame O₀ y) ^ 2 * overlap frame state y :=
    Finset.single_le_sum (fun y _ => mul_nonneg (sq_nonneg _) (hborn y)) (Finset.mem_univ x)
  have hmul := mul_le_mul_of_nonneg_left (hterm.trans hsingle) (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
  linarith

/-- Appendix C.2 Case II (Eq. (C8)): if `|⟨O₀⟩_{U,b}| ≤ a / d` for all `(U, b)`, then the uniform
MCM second moment is bounded by `((d + 1) / d)² a²` (dimension-independent `O(1)` when `a = O(1)`). -/
theorem caseII_second_le {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (O₀ state : Operator d) (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    {a : ℝ} (hobs : ∀ x, |overlap frame O₀ x| ≤ a / (d : ℝ)) :
    (bornLaw frame state htrace hborn).expect
        (fun x => (((d : ℝ) + 1) * overlap frame O₀ x) ^ 2) ≤
      (((d : ℝ) + 1) / (d : ℝ)) ^ 2 * a ^ 2 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [uniform_second_moment _ (overlap frame state) (overlap frame O₀) hdpos (fun _ => rfl),
    Fintype.sum_prod_type]
  have hinner (j : Fin (d + 1)) :
      (∑ k : Fin d, (overlap frame O₀ (j, k)) ^ 2 * overlap frame state (j, k)) ≤
        (a / (d : ℝ)) ^ 2 := by
    calc
      (∑ k : Fin d, (overlap frame O₀ (j, k)) ^ 2 * overlap frame state (j, k))
          ≤ ∑ k : Fin d, (a / (d : ℝ)) ^ 2 * overlap frame state (j, k) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hborn (j, k))
        have := mul_self_le_mul_self (abs_nonneg _) (hobs (j, k))
        simpa [pow_two, sq_abs] using this
      _ = (a / (d : ℝ)) ^ 2 * ∑ k : Fin d, overlap frame state (j, k) := by rw [← Finset.mul_sum]
      _ = (a / (d : ℝ)) ^ 2 := by rw [sum_overlap_eq_one frame state htrace j, mul_one]
  calc
    ((d : ℝ) + 1) * ∑ j : Fin (d + 1), ∑ k : Fin d,
        (overlap frame O₀ (j, k)) ^ 2 * overlap frame state (j, k)
        ≤ ((d : ℝ) + 1) * ∑ _j : Fin (d + 1), (a / (d : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hinner j) (by positivity)
    _ = (((d : ℝ) + 1) / (d : ℝ)) ^ 2 * a ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      have hdn : (d : ℝ) ≠ 0 := hdpos.ne'
      field_simp [hdn]

/-- Appendix C.2 Case III (Eq. (C9)): if `⟨ρ⟩_{U,b} ≤ b / d` for all `(U, b)`, then the uniform
MCM second moment is bounded by `b · ((d + 1) / d) · Tr(O₀²)` (matching locally scrambled scale). -/
theorem caseIII_second_le {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (O₀ state : Operator d) (hO : O₀ᴴ = O₀) (hT : O₀.trace = 0)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    {b : ℝ} (hρ : ∀ x, overlap frame state x ≤ b / (d : ℝ)) :
    (bornLaw frame state htrace hborn).expect
        (fun x => (((d : ℝ) + 1) * overlap frame O₀ x) ^ 2) ≤
      b * (((d : ℝ) + 1) / (d : ℝ)) * (O₀ * O₀).trace.re := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [uniform_second_moment _ (overlap frame state) (overlap frame O₀) hdpos (fun _ => rfl)]
  calc
    ((d : ℝ) + 1) * ∑ x : Outcome d, (overlap frame O₀ x) ^ 2 * overlap frame state x
        ≤ ((d : ℝ) + 1) * ∑ x : Outcome d, (overlap frame O₀ x) ^ 2 * (b / (d : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hρ x) (sq_nonneg _)) (by positivity)
    _ = ((d : ℝ) + 1) * ((∑ x : Outcome d, (overlap frame O₀ x) ^ 2) * (b / (d : ℝ))) := by
      rw [← Finset.sum_mul]
    _ = b * (((d : ℝ) + 1) / (d : ℝ)) * (O₀ * O₀).trace.re := by
      rw [square_overlap frame hd effects O₀ hO hT]
      ring

/-- Single-observable Chebyshev fresh-copy budget for variance bound `vMax`, error `ε`, failure `δ`. -/
def chebyshevShots (vMax ε δ : ℝ) : ℕ :=
  max 1 ⌈vMax / (ε ^ 2 * δ)⌉₊

/-- Multi-observable shared-record median-of-means fresh-copy guarantee for uniform MCM shadows. -/
theorem uniform_median_confidence {d : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (state : Operator d) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap frame state x)
    (Os : Z → Operator d) (hOs : ∀ z, (Os z)ᴴ = Os z)
    (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hv : ∀ z, ((d : ℝ) + 1) * (centeredOp d (Os z) * centeredOp d (Os z)).trace.re ≤ vMax) :
    let m := medianBlockSize vMax ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (uniformScore frame (Os z)) r m record -
          (Os z * state).trace.re|),
      (sharedShotLaw (bornLaw frame state htrace hborn) r m).prob record) ≤ δ :=
  shared_shot_median_confidence (bornLaw frame state htrace hborn)
    (fun z => uniformScore frame (Os z)) (fun z => (Os z * state).trace.re)
    hε hδ
    (fun z => uniformScore_mean frame hd effects (Os z) state (hOs z) hstate htrace hborn)
    (fun z => (uniformScore_variance_le frame hd effects (Os z) state (hOs z) hstate htrace hborn).trans
      (hv z))

/-! ## Section 2: Theorem 2 Eq. (16) — Off-diagonal `ℓ₁` coherence bound and GHZ fidelity -/

/-- Rank-one orthonormal vector realization of a complete MUB family on `Fin d`. -/
structure MubVectors (d : ℕ) where
  vec : Fin (d + 1) → Fin d → (Fin d → ℂ)
  ortho : ∀ j b₁ b₂, (∑ r : Fin d, star (vec j b₁ r) * vec j b₂ r) = if b₁ = b₂ then 1 else 0
  unbiased : ∀ j₁ j₂ b₁ b₂, j₁ ≠ j₂ →
    ‖∑ r : Fin d, star (vec j₁ b₁ r) * vec j₂ b₂ r‖ ^ 2 = 1 / (d : ℝ)
  complete : ∀ j, (∑ b : Fin d, Matrix.of fun r c => vec j b r * star (vec j b c)) = 1

/-- Outer-product rank-one projector `|v⟩⟨w|` on `Fin d`. -/
def ketBra {d : ℕ} (v w : Fin d → ℂ) : Operator d :=
  Matrix.of fun r c => v r * star (w c)

private theorem ketBra_trace {d : ℕ} (v w : Fin d → ℂ) :
    (ketBra v w).trace = ∑ r : Fin d, star (w r) * v r := by
  simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

private theorem ketBra_mul_ketBra {d : ℕ} (u v w z : Fin d → ℂ) :
    ketBra u v * ketBra w z = (∑ r : Fin d, star (v r) * w r) • ketBra u z := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  have h1 (x : Fin d) : u r * star (v x) * (w x * star (z c)) =
      star (v x) * w x * (u r * star (z c)) := by ring
  simp_rw [h1]

/-- Projective `MubProjectors d` induced by a rank-one `MubVectors d` family. -/
def MubVectors.toFrame {d : ℕ} (mv : MubVectors d) : MubProjectors d where
  atom j b := ketBra (mv.vec j b) (mv.vec j b)
  complete j := mv.complete j
  atomTrace j b := by rw [ketBra_trace, mv.ortho, ite_eq_left rfl]
  gram a b j k := by
    rw [ketBra_mul_ketBra, Matrix.trace_smul, ketBra_trace, smul_eq_mul]
    by_cases hja : j = a
    · subst hja
      rw [ite_eq_left rfl, mv.ortho, mv.ortho]
      by_cases hkb : k = b
      · subst hkb; simp
      · have hbk : b ≠ k := Ne.symm hkb
        simp [hkb, hbk]
    · rw [ite_eq_right hja]
      have hconj : (∑ r : Fin d, star (mv.vec j k r) * mv.vec a b r) =
          star (∑ r : Fin d, star (mv.vec a b r) * mv.vec j k r) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [star_mul', star_star, mul_comm]
      rw [hconj]
      have hnorm : (∑ r : Fin d, star (mv.vec a b r) * mv.vec j k r) *
          star (∑ r : Fin d, star (mv.vec a b r) * mv.vec j k r) =
          ((‖∑ r : Fin d, star (mv.vec a b r) * mv.vec j k r‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, mv.unbiased a j b k (Ne.symm hja)]
      simp

theorem MubVectors.toFrame_hermitian {d : ℕ} (mv : MubVectors d) (j : Fin (d + 1)) (b : Fin d) :
    (mv.toFrame.atom j b)ᴴ = mv.toFrame.atom j b := by
  ext r c
  simp [MubVectors.toFrame, ketBra, Matrix.conjTranspose_apply, mul_comm]

/-- Concrete rank-one `MubVectors (2^n)` realizing the finite-field S/CZ/H circuits and Z basis,
whose induced frame `toFrame` equals `FieldMeasurement.fieldFrame b k`. -/
def fieldMubVectors {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) : MubVectors (2 ^ n) where
  vec j out coord :=
    match settings b j with
    | none => if words n coord = words n out then 1 else 0
    | some v => star (circuit (mask b k v) (words n out) (words n coord))
  ortho j b₁ b₂ := by
    cases h : settings b j with
    | none =>
      rw [Finset.sum_eq_single b₁]
      · by_cases heq : b₁ = b₂
        · subst heq; simp
        · have hne : words n b₁ ≠ words n b₂ := fun hc => heq ((words n).injective hc)
          simp [heq, hne]
      · intro r _ hr
        have hne : words n r ≠ words n b₁ := fun hc => hr ((words n).injective hc)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | some v =>
      simp only [star_star]
      have hsum : (∑ r : Fin (2 ^ n),
          circuit (mask b k v) (words n b₁) (words n r) *
            star (circuit (mask b k v) (words n b₂) (words n r))) =
          ((circuit (mask b k v) * (circuit (mask b k v))ᴴ) (words n b₁) (words n b₂)) := by
        rw [Matrix.mul_apply]
        refine Fintype.sum_equiv (words n) _ _ fun r => by simp [Matrix.conjTranspose_apply]
      rw [hsum, mul_eq_one_comm.mp (circuit_unitary (mask b k v)), Matrix.one_apply]
      by_cases heq : b₁ = b₂
      · subst heq; simp
      · have hne : words n b₁ ≠ words n b₂ := fun hc => heq ((words n).injective hc)
        simp [heq, hne]
  unbiased j₁ j₂ b₁ b₂ hne := by
    have htr : (((fieldFrame b k).atom j₁ b₁ * (fieldFrame b k).atom j₂ b₂).trace) =
        1 / (2 : ℂ) ^ n := by
      have hg := (fieldFrame b k).gram j₁ b₁ j₂ b₂
      rw [ite_eq_right (Ne.symm hne)] at hg
      simpa using hg
    have hatom (j : Fin (2 ^ n + 1)) (out : Fin (2 ^ n)) (r c : Fin (2 ^ n)) :
        (fieldFrame b k).atom j out r c =
          (match settings b j with
           | none => if words n r = words n out then (1 : ℂ) else 0
           | some v => star (circuit (mask b k v) (words n out) (words n r))) *
          star (match settings b j with
           | none => if words n c = words n out then (1 : ℂ) else 0
           | some v => star (circuit (mask b k v) (words n out) (words n c))) := by
      unfold fieldFrame physical
      simp only [Matrix.submatrix_apply]
      cases settings b j with
      | none =>
        simp only [Matrix.single, Matrix.of_apply]
        by_cases h1 : out = r <;> by_cases h2 : out = c
        · subst h1 h2; simp
        · subst h1
          have h2' : words n c ≠ words n out := fun hc => h2 ((words n).injective hc).symm
          simp [h2, h2']
        · subst h2
          have h1' : words n r ≠ words n out := fun hc => h1 ((words n).injective hc).symm
          simp [h1, h1']
        · have h1' : words n r ≠ words n out := fun hc => h1 ((words n).injective hc).symm
          have h2' : words n c ≠ words n out := fun hc => h2 ((words n).injective hc).symm
          simp [h1, h2, h1', h2']
      | some v =>
        simp only [star_star]
        exact (circuit_effect (mask b k v) (words n out) (words n r) (words n c)).symm
    have heq_tr : ((fieldFrame b k).atom j₁ b₁ * (fieldFrame b k).atom j₂ b₂).trace =
        ((‖∑ r : Fin (2 ^ n),
          star (match settings b j₁ with
            | none => if words n r = words n b₁ then (1 : ℂ) else 0
            | some v => star (circuit (mask b k v) (words n b₁) (words n r))) *
          (match settings b j₂ with
            | none => if words n r = words n b₂ then (1 : ℂ) else 0
            | some v => star (circuit (mask b k v) (words n b₂) (words n r)))‖ ^ 2 : ℝ) : ℂ) := by
      let v1 : Fin (2 ^ n) → ℂ := fun r => match settings b j₁ with
        | none => if words n r = words n b₁ then 1 else 0
        | some v => star (circuit (mask b k v) (words n b₁) (words n r))
      let v2 : Fin (2 ^ n) → ℂ := fun r => match settings b j₂ with
        | none => if words n r = words n b₂ then 1 else 0
        | some v => star (circuit (mask b k v) (words n b₂) (words n r))
      have ha1 : (fieldFrame b k).atom j₁ b₁ = ketBra v1 v1 := by
        ext r c; exact hatom j₁ b₁ r c
      have ha2 : (fieldFrame b k).atom j₂ b₂ = ketBra v2 v2 := by
        ext r c; exact hatom j₂ b₂ r c
      rw [ha1, ha2, ketBra_mul_ketBra, Matrix.trace_smul, ketBra_trace, smul_eq_mul]
      have hconj : (∑ r : Fin (2 ^ n), star (v2 r) * v1 r) =
          star (∑ r : Fin (2 ^ n), star (v1 r) * v2 r) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [star_mul', star_star, mul_comm]
      rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    have hc : ((‖∑ r : Fin (2 ^ n),
          star (match settings b j₁ with
            | none => if words n r = words n b₁ then (1 : ℂ) else 0
            | some v => star (circuit (mask b k v) (words n b₁) (words n r))) *
          (match settings b j₂ with
            | none => if words n r = words n b₂ then (1 : ℂ) else 0
            | some v => star (circuit (mask b k v) (words n b₂) (words n r)))‖ ^ 2 : ℝ) : ℂ) =
        ((1 / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [← heq_tr, htr]
      simp
    exact Complex.ofReal_injective hc
  complete j := by
    have hcomp := (fieldFrame b k).complete j
    rw [← hcomp]
    refine Finset.sum_congr rfl fun out _ => ?_
    ext r c
    unfold fieldFrame physical
    simp only [Matrix.of_apply, Matrix.submatrix_apply]
    cases settings b j with
    | none =>
      simp only [Matrix.single, Matrix.of_apply]
      by_cases h1 : out = r <;> by_cases h2 : out = c
      · subst h1 h2; simp
      · subst h1
        have h2' : words n c ≠ words n out := fun hc => h2 ((words n).injective hc).symm
        simp [h2, h2']
      · subst h2
        have h1' : words n r ≠ words n out := fun hc => h1 ((words n).injective hc).symm
        simp [h1, h1']
      · have h1' : words n r ≠ words n out := fun hc => h1 ((words n).injective hc).symm
        have h2' : words n c ≠ words n out := fun hc => h2 ((words n).injective hc).symm
        simp [h1, h2, h1', h2']
    | some v =>
      simp only [star_star]
      exact circuit_effect (mask b k v) (words n out) (words n r) (words n c)

theorem fieldMubVectors_toFrame {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) :
    (fieldMubVectors b k).toFrame = fieldFrame b k := by
  have hatom : (fieldMubVectors b k).toFrame.atom = (fieldFrame b k).atom := by
    funext j out
    ext r c
    unfold MubVectors.toFrame ketBra fieldMubVectors fieldFrame physical
    simp only [Matrix.of_apply, Matrix.submatrix_apply]
    cases settings b j with
    | none =>
      simp only [Matrix.single, Matrix.of_apply]
      by_cases h1 : out = r <;> by_cases h2 : out = c
      · subst h1 h2; simp
      · subst h1
        have h2' : words n c ≠ words n out := fun hc => h2 ((words n).injective hc).symm
        simp [h2, h2']
      · subst h2
        have h1' : words n r ≠ words n out := fun hc => h1 ((words n).injective hc).symm
        simp [h1, h1']
      · have h1' : words n r ≠ words n out := fun hc => h1 ((words n).injective hc).symm
        have h2' : words n c ≠ words n out := fun hc => h2 ((words n).injective hc).symm
        simp [h1, h2, h1', h2']
    | some v =>
      simp only [star_star]
      exact circuit_effect (mask b k v) (words n out) (words n r) (words n c)
  cases hf : (fieldMubVectors b k).toFrame
  cases fg : fieldFrame b k
  simp only [hf, fg] at hatom
  subst hatom
  rfl

/-- Matrix element `O_{b₁, b₂} = ⟨Φ_{j₀, b₁} | O | Φ_{j₀, b₂}⟩` of `O` in MUB basis `j₀`. -/
def basisEntry {d : ℕ} (mv : MubVectors d) (j₀ : Fin (d + 1)) (O : Operator d)
    (b₁ b₂ : Fin d) : ℂ :=
  ∑ r : Fin d, ∑ c : Fin d, star (mv.vec j₀ b₁ r) * O r c * mv.vec j₀ b₂ c

/-- Diagonal part `O_D = ∑_b O_{b,b} |Φ_{j₀,b}⟩⟨Φ_{j₀,b}|` of `O` in MUB basis `j₀`. -/
def diagPart {d : ℕ} (mv : MubVectors d) (j₀ : Fin (d + 1)) (O : Operator d) : Operator d :=
  ∑ b : Fin d, basisEntry mv j₀ O b b • ketBra (mv.vec j₀ b) (mv.vec j₀ b)

/-- Off-diagonal part `O_F = ∑_{b₁ ≠ b₂} O_{b₁, b₂} |Φ_{j₀, b₁}⟩⟨Φ_{j₀, b₂}|` of `O` in MUB
basis `j₀` (Theorem 2). -/
def offDiagPart {d : ℕ} (mv : MubVectors d) (j₀ : Fin (d + 1)) (O : Operator d) : Operator d :=
  ∑ b₁ : Fin d, ∑ b₂ : Fin d,
    if b₁ ≠ b₂ then basisEntry mv j₀ O b₁ b₂ • ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₂) else 0

/-- Entrywise `ℓ₁`-norm of coherence `C_{ℓ₁}(O) = ∑_{b₁ ≠ b₂} |O_{b₁, b₂}|` in MUB basis `j₀`
(Theorem 2 Eq. (16)). -/
def l1Coherence {d : ℕ} (mv : MubVectors d) (j₀ : Fin (d + 1)) (O : Operator d) : ℝ :=
  ∑ b₁ : Fin d, ∑ b₂ : Fin d, if b₁ ≠ b₂ then ‖basisEntry mv j₀ O b₁ b₂‖ else 0

theorem diagPart_add_offDiagPart {d : ℕ} (mv : MubVectors d) (j₀ : Fin (d + 1)) (O : Operator d) :
    diagPart mv j₀ O + offDiagPart mv j₀ O = O := by
  have hsum : diagPart mv j₀ O + offDiagPart mv j₀ O =
      ∑ b₁ : Fin d, ∑ b₂ : Fin d,
        basisEntry mv j₀ O b₁ b₂ • ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₂) := by
    unfold diagPart offDiagPart
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← Finset.add_sum_erase _
      (fun b₂ => if b₁ ≠ b₂ then basisEntry mv j₀ O b₁ b₂ • ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₂) else 0)
      (Finset.mem_univ b₁)]
    rw [← Finset.add_sum_erase _
      (fun b₂ => basisEntry mv j₀ O b₁ b₂ • ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₂))
      (Finset.mem_univ b₁)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun b₂ hb₂ => ?_
    rw [ite_eq_left (Ne.symm (Finset.mem_erase.mp hb₂).1)]
  rw [hsum]
  have hcomp : (∑ b : Fin d, ketBra (mv.vec j₀ b) (mv.vec j₀ b)) = 1 := mv.complete j₀
  calc
    (∑ b₁ : Fin d, ∑ b₂ : Fin d,
        basisEntry mv j₀ O b₁ b₂ • ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₂))
        = (∑ b₁ : Fin d, ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₁)) * O *
            (∑ b₂ : Fin d, ketBra (mv.vec j₀ b₂) (mv.vec j₀ b₂)) := by
      have hterm (b₁ b₂ : Fin d) :
          basisEntry mv j₀ O b₁ b₂ • ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₂) =
            ketBra (mv.vec j₀ b₁) (mv.vec j₀ b₁) * O * ketBra (mv.vec j₀ b₂) (mv.vec j₀ b₂) := by
        ext r c
        simp only [Matrix.smul_apply, Matrix.mul_apply, ketBra, basisEntry, Matrix.of_apply,
          smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hterm, ← Matrix.mul_sum, ← Matrix.sum_mul]
    _ = 1 * O * 1 := by rw [hcomp]
    _ = O := by simp

theorem offDiagPart_trace {d : ℕ} (mv : MubVectors d) (j₀ : Fin (d + 1)) (O : Operator d) :
    (offDiagPart mv j₀ O).trace = 0 := by
  unfold offDiagPart
  simp only [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
  by_cases h : b₁ ≠ b₂
  · rw [ite_eq_left h, Matrix.trace_smul, ketBra_trace, mv.ortho, ite_eq_right (Ne.symm h),
      smul_zero]
  · rw [ite_eq_right h, Matrix.trace_zero]

theorem offDiagPart_hermitian {d : ℕ} (mv : MubVectors d) (j₀ : Fin (d + 1))
    (O : Operator d) (hO : Oᴴ = O) :
    (offDiagPart mv j₀ O)ᴴ = offDiagPart mv j₀ O := by
  have hent (b₁ b₂ : Fin d) : star (basisEntry mv j₀ O b₁ b₂) = basisEntry mv j₀ O b₂ b₁ := by
    unfold basisEntry
    rw [star_sum]
    simp_rw [star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
    have hc := congrFun (congrFun hO c) r
    simp only [Matrix.conjTranspose_apply] at hc
    rw [hc]; ring
  unfold offDiagPart
  rw [Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  by_cases h : b₂ ≠ b₁
  · rw [ite_eq_left h, ite_eq_left (Ne.symm h), Matrix.conjTranspose_smul, hent]
    congr 1
    ext r c
    simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Ne.symm h')), Matrix.conjTranspose_zero]

/-- Appendix C.2 Eqs. (C10)–(C12): in the reference basis `j₀`, every overlap of `O_F` vanishes;
in any other MUB basis `j' ≠ j₀`, `|Tr(O_F Φ_{j', b})| ≤ C_{ℓ₁}(O) / d`. -/
theorem offDiagPart_overlap_bounds {d : ℕ} (mv : MubVectors d) (hd : 0 < d) (j₀ : Fin (d + 1))
    (O : Operator d) (j' : Fin (d + 1)) (b : Fin d) :
    (j' = j₀ → overlap mv.toFrame (offDiagPart mv j₀ O) (j', b) = 0) ∧
    (j' ≠ j₀ → |overlap mv.toFrame (offDiagPart mv j₀ O) (j', b)| ≤
      l1Coherence mv j₀ O / (d : ℝ)) := by
  have htr : (offDiagPart mv j₀ O * mv.toFrame.atom j' b).trace =
      ∑ b₁ : Fin d, ∑ b₂ : Fin d,
        if b₁ ≠ b₂ then
          basisEntry mv j₀ O b₁ b₂ *
            (∑ r : Fin d, star (mv.vec j₀ b₂ r) * mv.vec j' b r) *
            (∑ r : Fin d, star (mv.vec j' b r) * mv.vec j₀ b₁ r)
        else 0 := by
    unfold offDiagPart MubVectors.toFrame
    simp only [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases h : b₁ ≠ b₂
    · rw [ite_eq_left h, ite_eq_left h, Matrix.smul_mul, Matrix.trace_smul, ketBra_mul_ketBra,
        Matrix.trace_smul, ketBra_trace, smul_eq_mul, smul_eq_mul]
      ring
    · rw [ite_eq_right h, ite_eq_right h, Matrix.zero_mul, Matrix.trace_zero]
  refine ⟨?_, ?_⟩
  · rintro rfl
    unfold overlap
    rw [htr]
    have h0 : (∑ b₁ : Fin d, ∑ b₂ : Fin d,
        if b₁ ≠ b₂ then
          basisEntry mv j' O b₁ b₂ *
            (∑ r : Fin d, star (mv.vec j' b₂ r) * mv.vec j' b r) *
            (∑ r : Fin d, star (mv.vec j' b r) * mv.vec j' b₁ r)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      by_cases h : b₁ ≠ b₂
      · rw [ite_eq_left h, mv.ortho, mv.ortho]
        by_cases hb : b₂ = b
        · subst hb; rw [ite_eq_right h.symm, mul_zero]
        · rw [ite_eq_right hb, mul_zero, zero_mul]
      · rw [ite_eq_right h]
    rw [h0, Complex.zero_re]
  · intro hne
    have habs : |overlap mv.toFrame (offDiagPart mv j₀ O) (j', b)| ≤
        ‖(offDiagPart mv j₀ O * mv.toFrame.atom j' b).trace‖ :=
      Complex.abs_re_le_norm _
    refine habs.trans ?_
    rw [htr]
    have htri :
        ‖∑ b₁ : Fin d, ∑ b₂ : Fin d,
          if b₁ ≠ b₂ then
            basisEntry mv j₀ O b₁ b₂ *
              (∑ r : Fin d, star (mv.vec j₀ b₂ r) * mv.vec j' b r) *
              (∑ r : Fin d, star (mv.vec j' b r) * mv.vec j₀ b₁ r)
          else 0‖ ≤
        ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          if b₁ ≠ b₂ then ‖basisEntry mv j₀ O b₁ b₂‖ * (1 / (d : ℝ)) else 0 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b₁ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b₂ _ => ?_))
      by_cases h : b₁ ≠ b₂
      · rw [ite_eq_left h, ite_eq_left h, norm_mul, norm_mul]
        have hu1 : ‖∑ r : Fin d, star (mv.vec j₀ b₂ r) * mv.vec j' b r‖ =
            Real.sqrt (1 / (d : ℝ)) := by
          have hsq := mv.unbiased j₀ j' b₂ b (Ne.symm hne)
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        have hu2 : ‖∑ r : Fin d, star (mv.vec j' b r) * mv.vec j₀ b₁ r‖ =
            Real.sqrt (1 / (d : ℝ)) := by
          have hsq := mv.unbiased j' j₀ b b₁ hne
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        rw [hu1, hu2, mul_assoc, Real.mul_self_sqrt (by positivity)]
      · rw [ite_eq_right h, ite_eq_right h, norm_zero]
    refine htri.trans ?_
    unfold l1Coherence
    refine le_of_eq ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases h : b₁ ≠ b₂ <;> simp [h, div_eq_mul_inv]

/-- Theorem 2 Eq. (16) (Appendix C.2): for any chosen MUB basis `j₀` and any observable
`O`, the uniform MCM variance of estimating its off-diagonal part `O_F = offDiagPart mv j₀ O` is
at most `((d + 1) / d) · C_{ℓ₁}(O)²` for EVERY density state `state`. -/
theorem theorem2_offDiag_variance_le {d : ℕ} (mv : MubVectors d) (hd : 0 < d) (j₀ : Fin (d + 1))
    (O state : Operator d) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap mv.toFrame state x) :
    (bornLaw mv.toFrame state htrace hborn).variance
        (fun x => ((d : ℝ) + 1) * overlap mv.toFrame (offDiagPart mv j₀ O) x) ≤
      (((d : ℝ) + 1) / (d : ℝ)) * (l1Coherence mv j₀ O) ^ 2 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [FinDist.variance_eq_expect_sq_sub]
  have hsub : 0 ≤ ((bornLaw mv.toFrame state htrace hborn).expect
      (fun x => ((d : ℝ) + 1) * overlap mv.toFrame (offDiagPart mv j₀ O) x)) ^ 2 := sq_nonneg _
  suffices hsec :
      (bornLaw mv.toFrame state htrace hborn).expect
        (fun x => (((d : ℝ) + 1) * overlap mv.toFrame (offDiagPart mv j₀ O) x) ^ 2) ≤
      (((d : ℝ) + 1) / (d : ℝ)) * (l1Coherence mv j₀ O) ^ 2 by
    linarith
  rw [uniform_second_moment _ (overlap mv.toFrame state)
    (overlap mv.toFrame (offDiagPart mv j₀ O)) hdpos (fun _ => rfl), Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hzero : (∑ k : Fin d,
      (overlap mv.toFrame (offDiagPart mv j₀ O) (j₀, k)) ^ 2 *
        overlap mv.toFrame state (j₀, k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(offDiagPart_overlap_bounds mv hd j₀ O j₀ k).1 rfl]
    ring
  rw [hzero, zero_add]
  have hother (j : Fin (d + 1)) (hj : j ≠ j₀) :
      (∑ k : Fin d,
        (overlap mv.toFrame (offDiagPart mv j₀ O) (j, k)) ^ 2 *
          overlap mv.toFrame state (j, k)) ≤
      (l1Coherence mv j₀ O / (d : ℝ)) ^ 2 := by
    calc
      (∑ k : Fin d,
          (overlap mv.toFrame (offDiagPart mv j₀ O) (j, k)) ^ 2 *
            overlap mv.toFrame state (j, k))
          ≤ ∑ k : Fin d, (l1Coherence mv j₀ O / (d : ℝ)) ^ 2 * overlap mv.toFrame state (j, k) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hborn (j, k))
        have hb := (offDiagPart_overlap_bounds mv hd j₀ O j k).2 hj
        have hsq := mul_self_le_mul_self (abs_nonneg _) hb
        simpa [pow_two, sq_abs] using hsq
      _ = (l1Coherence mv j₀ O / (d : ℝ)) ^ 2 * ∑ k : Fin d, overlap mv.toFrame state (j, k) := by
        rw [← Finset.mul_sum]
      _ = (l1Coherence mv j₀ O / (d : ℝ)) ^ 2 := by
        rw [sum_overlap_eq_one mv.toFrame state htrace j, mul_one]
  have hcard : (Finset.univ.erase j₀ : Finset (Fin (d + 1))).card = d := by simp
  calc
    ((d : ℝ) + 1) * ∑ j ∈ Finset.univ.erase j₀, ∑ k : Fin d,
        (overlap mv.toFrame (offDiagPart mv j₀ O) (j, k)) ^ 2 *
          overlap mv.toFrame state (j, k)
        ≤ ((d : ℝ) + 1) * ∑ _j ∈ Finset.univ.erase j₀, (l1Coherence mv j₀ O / (d : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j hj => hother j (Finset.mem_erase.mp hj).1) (by positivity)
    _ = (((d : ℝ) + 1) / (d : ℝ)) * (l1Coherence mv j₀ O) ^ 2 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hdn : (d : ℝ) ≠ 0 := hdpos.ne'
      field_simp [hdn]

/-- Direct measurement distribution in a single MUB basis `j₀` (for the diagonal part `O_D`). -/
def fixedBasisLaw {d : ℕ} (frame : MubProjectors d) (j₀ : Fin (d + 1)) (state : Operator d)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x) : FinDist (Fin d) where
  prob b := overlap frame state (j₀, b)
  nonneg b := hborn (j₀, b)
  sum_one := sum_overlap_eq_one frame state htrace j₀

/-- Separate diagonal/off-diagonal paired strategy (§V p. 7): measuring `O_D` directly in basis `j₀`
and `O_F` by independent uniform MCM shadow yields an unbiased estimator of `Tr(O ρ)` whose
variance equals `Var_{j₀}(O_D) + Var_MCM(O_F) ≤ Var_{j₀}(O_D) + ((d+1)/d) C_{ℓ₁}(O)²`. -/
theorem separate_diag_offDiag_strategy {d : ℕ} (mv : MubVectors d) (hd : 0 < d) (j₀ : Fin (d + 1))
    (O state : Operator d) (hO : Oᴴ = O) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap mv.toFrame state x) :
    let lawD := fixedBasisLaw mv.toFrame j₀ state htrace hborn
    let lawF := bornLaw mv.toFrame state htrace hborn
    let scoreD : Fin d → ℝ := fun b => (basisEntry mv j₀ O b b).re
    let scoreF : Outcome d → ℝ := fun x => ((d : ℝ) + 1) * overlap mv.toFrame (offDiagPart mv j₀ O) x
    (lawD.independentPair lawF).expect (fun p => scoreD p.1 + scoreF p.2) = (O * state).trace.re ∧
      (lawD.independentPair lawF).variance (fun p => scoreD p.1 + scoreF p.2) ≤
        lawD.variance scoreD + (((d : ℝ) + 1) / (d : ℝ)) * (l1Coherence mv j₀ O) ^ 2 := by
  dsimp only
  have hmeanD : (fixedBasisLaw mv.toFrame j₀ state htrace hborn).expect
      (fun b => (basisEntry mv j₀ O b b).re) = (diagPart mv j₀ O * state).trace.re := by
    have hdiag_real (b : Fin d) : ((basisEntry mv j₀ O b b).re : ℂ) = basisEntry mv j₀ O b b := by
      apply Complex.conj_eq_iff_re.mp
      rw [← Complex.star_def]
      unfold basisEntry
      rw [star_sum]
      simp_rw [star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
      have hc := congrFun (congrFun hO c) r
      simp only [Matrix.conjTranspose_apply] at hc
      rw [hc]; ring
    have hpair_real (b : Fin d) :
        ((overlap mv.toFrame state (j₀, b) : ℂ)) = (state * mv.toFrame.atom j₀ b).trace := by
      apply Complex.conj_eq_iff_re.mp
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hstate,
        mv.toFrame_hermitian j₀ b, Matrix.trace_mul_comm]
    unfold FinDist.expect fixedBasisLaw diagPart
    rw [Matrix.sum_mul, Matrix.trace_sum]
    have hre := Complex.re_sum (s := Finset.univ)
      (f := fun b : Fin d => (basisEntry mv j₀ O b b • ketBra (mv.vec j₀ b) (mv.vec j₀ b) * state).trace)
    rw [hre]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
    change overlap mv.toFrame state (j₀, b) * (basisEntry mv j₀ O b b).re =
      (basisEntry mv j₀ O b b * (state * mv.toFrame.atom j₀ b).trace).re
    rw [← hdiag_real b, ← hpair_real b, ← Complex.ofReal_mul]
    simp [Complex.ofReal_re, mul_comm]
  have hmeanF : (bornLaw mv.toFrame state htrace hborn).expect
      (fun x => ((d : ℝ) + 1) * overlap mv.toFrame (offDiagPart mv j₀ O) x) =
      (offDiagPart mv j₀ O * state).trace.re :=
    born_score_mean mv.toFrame hd mv.toFrame_hermitian (offDiagPart mv j₀ O) state
      (offDiagPart_hermitian mv j₀ O hO) hstate (offDiagPart_trace mv j₀ O) htrace hborn
  have hexp_pair (p : FinDist (Fin d)) (q : FinDist (Outcome d)) (f : Fin d → ℝ) (g : Outcome d → ℝ) :
      (p.independentPair q).expect (fun xy => f xy.1 + g xy.2) = p.expect f + q.expect g := by
    unfold FinDist.expect FinDist.independentPair
    rw [Fintype.sum_prod_type]
    have h1 (a : Fin d) :
        (∑ b : Outcome d, p.prob a * q.prob b * (f a + g b)) =
        p.prob a * f a * (∑ b, q.prob b) + p.prob a * (∑ b, q.prob b * g b) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1, q.sum_one, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
  have hvar_pair (p : FinDist (Fin d)) (q : FinDist (Outcome d)) (f : Fin d → ℝ) (g : Outcome d → ℝ) :
      (p.independentPair q).variance (fun xy => f xy.1 + g xy.2) = p.variance f + q.variance g := by
    unfold FinDist.variance
    rw [hexp_pair p q f g]
    unfold FinDist.expect FinDist.independentPair
    rw [Fintype.sum_prod_type]
    have h0g : (∑ b : Outcome d, q.prob b * (g b - ∑ y, q.prob y * g y)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_one, one_mul, sub_self]
    have h1 (a : Fin d) :
        (∑ b : Outcome d, p.prob a * q.prob b *
          (f a + g b - ((∑ x, p.prob x * f x) + ∑ y, q.prob y * g y)) ^ 2) =
        p.prob a * (f a - ∑ x, p.prob x * f x) ^ 2 * (∑ b, q.prob b) +
          2 * p.prob a * (f a - ∑ x, p.prob x * f x) *
            (∑ b, q.prob b * (g b - ∑ y, q.prob y * g y)) +
          p.prob a * (∑ b, q.prob b * (g b - ∑ y, q.prob y * g y) ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1, q.sum_one, mul_one, h0g, mul_zero, add_zero, Finset.sum_add_distrib,
      ← Finset.sum_mul, p.sum_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hexp_pair _ _ (fun b => (basisEntry mv j₀ O b b).re)
      (fun x => ((d : ℝ) + 1) * overlap mv.toFrame (offDiagPart mv j₀ O) x),
      hmeanD, hmeanF, ← Complex.add_re, ← Matrix.trace_add, ← add_mul,
      diagPart_add_offDiagPart]
  · rw [hvar_pair _ _ (fun b => (basisEntry mv j₀ O b b).re)
      (fun x => ((d : ℝ) + 1) * overlap mv.toFrame (offDiagPart mv j₀ O) x)]
    exact add_le_add le_rfl (theorem2_offDiag_variance_le mv hd j₀ O state htrace hborn)

/-- `n`-qubit GHZ state vector `(|0^n⟩ + |1^n⟩) / √2` on `Fin (2^n)`. -/
def ghzVec (n : ℕ) : Fin (2 ^ n) → ℂ :=
  fun r =>
    if r = ⟨0, by positivity⟩ ∨ r = ⟨2 ^ n - 1, Nat.sub_lt (by positivity) (by omega)⟩
    then (1 / (Real.sqrt 2 : ℂ)) else 0

/-- `n`-qubit GHZ state density matrix `|GHZ_n⟩⟨GHZ_n|` on `Fin (2^n)`. -/
def ghzOp (n : ℕ) : Operator (2 ^ n) :=
  ketBra (ghzVec n) (ghzVec n)

/-- §V p. 7 GHZ fidelity verification (Theorem 2 & Fig. 4(b)): in the computational Z-basis (`j₀ = 0`)
of `fieldMubVectors b k`, the `n`-qubit GHZ density matrix (`n ≥ 1`) has exact coherence
`C_{ℓ₁}(|GHZ_n⟩⟨GHZ_n|) = 1`, so its off-diagonal MCM variance is at most `(2^n + 1) / 2^n ≤ 2`
independently of `n`. -/
theorem ghz_l1Coherence_eq_one {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) :
    l1Coherence (fieldMubVectors b k) 0 (ghzOp n) = 1 ∧
      ∀ (state : Operator (2 ^ n)) (htrace : state.trace = 1)
        (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x),
        (bornLaw (fieldFrame b k) state htrace hborn).variance
            (fun x => ((2 : ℝ) ^ n + 1) *
              overlap (fieldFrame b k) (offDiagPart (fieldMubVectors b k) 0 (ghzOp n)) x) ≤
          ((2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n := by
  have hd2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  let i0 : Fin (2 ^ n) := ⟨0, by omega⟩
  let i1 : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
  have hne01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hset0 : settings b 0 = none := by
    simp [settings]
  have hvec0 (out coord : Fin (2 ^ n)) :
      (fieldMubVectors b k).vec 0 out coord = if coord = out then 1 else 0 := by
    unfold fieldMubVectors
    simp only [hset0]
    by_cases h : coord = out
    · subst h; simp
    · have h' : words n coord ≠ words n out := fun hc => h ((words n).injective hc)
      simp [h, h']
  have hent (b₁ b₂ : Fin (2 ^ n)) :
      basisEntry (fieldMubVectors b k) 0 (ghzOp n) b₁ b₂ =
        if (b₁ = i0 ∨ b₁ = i1) ∧ (b₂ = i0 ∨ b₂ = i1) then (1 / 2 : ℂ) else 0 := by
    unfold basisEntry ghzOp ketBra
    simp_rw [hvec0]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, star_one, one_mul, mul_one, Matrix.of_apply, ghzVec]
        have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        by_cases h1 : b₁ = i0 ∨ b₁ = i1 <;> by_cases h2 : b₂ = i0 ∨ b₂ = i1
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, star_div₀, star_one,
            Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, one_mul, hsqrt]
        · rw [ite_eq_left h1, ite_eq_right h2, star_zero, mul_zero,
            ite_eq_right (fun hc => h2 hc.2)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hc => h1 hc.1)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hc => h1 hc.1)]
      · intro c _ hc; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => by simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hl1 : l1Coherence (fieldMubVectors b k) 0 (ghzOp n) = 1 := by
    unfold l1Coherence
    simp_rw [hent]
    rw [Finset.sum_eq_add i0 i1 hne01]
    · have hi0 : (∑ b₂ : Fin (2 ^ n),
          if i0 ≠ b₂ then ‖if (i0 = i0 ∨ i0 = i1) ∧ (b₂ = i0 ∨ b₂ = i1) then (1 / 2 : ℂ) else 0‖
          else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single i1]
        · rw [ite_eq_left hne01, ite_eq_left ⟨Or.inl rfl, Or.inr rfl⟩]
          norm_num
        · intro b₂ _ hb₂
          by_cases h0 : i0 ≠ b₂
          · rw [ite_eq_left h0, ite_eq_right (by rintro ⟨_, rfl | rfl⟩; exact h0 rfl; exact hb₂ rfl),
              norm_zero]
          · rw [ite_eq_right h0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hi1 : (∑ b₂ : Fin (2 ^ n),
          if i1 ≠ b₂ then ‖if (i1 = i0 ∨ i1 = i1) ∧ (b₂ = i0 ∨ b₂ = i1) then (1 / 2 : ℂ) else 0‖
          else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single i0]
        · rw [ite_eq_left hne01.symm, ite_eq_left ⟨Or.inr rfl, Or.inl rfl⟩]
          norm_num
        · intro b₂ _ hb₂
          by_cases h0 : i1 ≠ b₂
          · rw [ite_eq_left h0, ite_eq_right (by rintro ⟨_, rfl | rfl⟩; exact hb₂ rfl; exact h0 rfl),
              norm_zero]
          · rw [ite_eq_right h0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hi0, hi1]; norm_num
    · intro b₁ _ hb₁
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      by_cases h : b₁ ≠ b₂
      · rw [ite_eq_left h, ite_eq_right (by rintro ⟨rfl | rfl, _⟩; exact hb₁.1 rfl; exact hb₁.2 rfl),
          norm_zero]
      · rw [ite_eq_right h]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨hl1, fun state htrace hborn => ?_⟩
  have hthm := theorem2_offDiag_variance_le (fieldMubVectors b k) (by positivity) 0
    (ghzOp n) state htrace (by rw [fieldMubVectors_toFrame]; exact hborn)
  have htr : ∀ (F₁ F₂ : MubProjectors (2 ^ n)) (hF : F₁ = F₂)
      (hb₁ : ∀ x, 0 ≤ overlap F₁ state x) (hb₂ : ∀ x, 0 ≤ overlap F₂ state x),
      (bornLaw F₁ state htrace hb₁).variance
          (fun x => ((2 : ℝ) ^ n + 1) *
            overlap F₁ (offDiagPart (fieldMubVectors b k) 0 (ghzOp n)) x) =
      (bornLaw F₂ state htrace hb₂).variance
          (fun x => ((2 : ℝ) ^ n + 1) *
            overlap F₂ (offDiagPart (fieldMubVectors b k) 0 (ghzOp n)) x) := by
    rintro F _ rfl _ _; rfl
  rw [← htr (fieldMubVectors b k).toFrame (fieldFrame b k) (fieldMubVectors_toFrame b k)
    (by rw [fieldMubVectors_toFrame]; exact hborn) hborn]
  rw [hl1, one_pow, mul_one] at hthm
  simpa using hthm

/-! ## Section 3: §VI Eqs. (17)–(21), Theorem 3, and Appendix D.1–D.2 — Biased-MCM -/

/-- §VI Eq. (18): canonical MUB decomposition of any operator `O` on `Fin d` (`0 < d`),
`O = ∑_{U, b} Tr(O Φ_{U, b}) Φ_{U, b} - Tr(O) · I`. -/
theorem canonical_mub_decomp {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O : Operator d) :
    O = (∑ j : Fin (d + 1), ∑ b : Fin d, (O * frame.atom j b).trace • frame.atom j b) -
      O.trace • (1 : Operator d) := by
  have hnum : numerator frame O = O + O.trace • (1 : Operator d) := by
    cases d with
    | zero => exact absurd hd (lt_irrefl 0)
    | succ m => rw [numerator_all]; rfl
  have hexp : numerator frame O =
      ∑ j : Fin (d + 1), ∑ b : Fin d, (O * frame.atom j b).trace • frame.atom j b := by
    simp only [numerator, LinearMap.sum_apply, basis_map_apply]
  rw [← hexp, hnum, add_sub_cancel_right]

/-- §VI Eq. (20): per-basis maximum traceless overlap `B_U = max_b |Tr(O₀ Φ_{U, b})|`. -/
def basisBound {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O₀ : Operator d)
    (j : Fin (d + 1)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun b => |overlap frame O₀ (j, b)|)

/-- Sum of per-basis bounds `∑_{U ∈ E_MUB} B_U`. -/
def totalBasisBound {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O₀ : Operator d) : ℝ :=
  ∑ j : Fin (d + 1), basisBound frame hd O₀ j

theorem basisBound_nonneg {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O₀ : Operator d)
    (j : Fin (d + 1)) : 0 ≤ basisBound frame hd O₀ j :=
  le_trans (abs_nonneg _)
    (Finset.le_sup' (fun b => |overlap frame O₀ (j, b)|) (Finset.mem_univ ⟨0, hd⟩))

theorem abs_overlap_le_basisBound {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O₀ : Operator d)
    (j : Fin (d + 1)) (b : Fin d) :
    |overlap frame O₀ (j, b)| ≤ basisBound frame hd O₀ j :=
  Finset.le_sup' (fun b => |overlap frame O₀ (j, b)|) (Finset.mem_univ b)

theorem overlap_eq_zero_of_basisBound_eq_zero {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (O₀ : Operator d) (j : Fin (d + 1)) (hz : basisBound frame hd O₀ j = 0) (b : Fin d) :
    overlap frame O₀ (j, b) = 0 := by
  have hle := abs_overlap_le_basisBound frame hd O₀ j b
  rw [hz] at hle
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- Joint setting-outcome distribution for biased-MCM sampling a basis `j` with probability
`p.prob j` and recording Born outcome `b` with conditional probability `Tr(ρ Φ_{j,b})`. -/
def biasedLaw {d : ℕ} (frame : MubProjectors d) (state : Operator d)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    (p : FinDist (Fin (d + 1))) : FinDist (Outcome d) where
  prob x := p.prob x.1 * overlap frame state x
  nonneg x := mul_nonneg (p.nonneg x.1) (hborn x)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_overlap_eq_one frame state htrace, mul_one]
    exact p.sum_one

/-- §VI Eq. (17): biased-MCM estimator `Ô = (Tr(O₀ Φ_{U, b}) / p_U) + Tr(O) / d`, cleanly omitting
zero-weight bases (`p_U = 0`) by outputting `0` for the traceless contribution (Appendix D.2 Eq. (D7)). -/
def biasedScore {d : ℕ} (frame : MubProjectors d) (O : Operator d)
    (p : FinDist (Fin (d + 1))) (x : Outcome d) : ℝ :=
  (if p.prob x.1 = 0 then 0 else overlap frame (centeredOp d O) x / p.prob x.1) +
    O.trace.re / (d : ℝ)

/-- Scalar-observable boundary case (§VI): if `O` is proportional to identity (`centeredOp d O = 0`),
the constant score `Tr(O) / d` is unbiased with zero variance for any sampling law. -/
theorem biased_scalar_observable {d : ℕ} (frame : MubProjectors d)
    (O state : Operator d) (hO : Oᴴ = O) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap frame state x) (p : FinDist (Fin (d + 1)))
    (hscalar : centeredOp d O = 0) :
    (biasedLaw frame state htrace hborn p).expect (fun _ => O.trace.re / (d : ℝ)) =
        (O * state).trace.re ∧
      (biasedLaw frame state htrace hborn p).variance (fun _ => O.trace.re / (d : ℝ)) = 0 := by
  have hOeq : O = (O.trace / (d : ℂ)) • (1 : Operator d) := sub_eq_zero.mp hscalar
  have hmean : O.trace.re / (d : ℝ) = (O * state).trace.re := by
    conv_rhs => rw [hOeq]
    rw [smul_mul_assoc, one_mul, Matrix.trace_smul, htrace, smul_eq_mul, mul_one,
      ← trace_hermitian_real O hO]
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_div]
  refine ⟨?_, ?_⟩
  · unfold FinDist.expect
    rw [← Finset.sum_mul, (biasedLaw frame state htrace hborn p).sum_one, one_mul, hmean]
  · unfold FinDist.variance FinDist.expect
    have hconst : (∑ x, (biasedLaw frame state htrace hborn p).prob x * (O.trace.re / (d : ℝ))) =
        O.trace.re / (d : ℝ) := by
      rw [← Finset.sum_mul, (biasedLaw frame state htrace hborn p).sum_one, one_mul]
    simp [hconst]

/-- Appendix D.1 Eq. (D1) & Appendix D.2 Eq. (D7): biased-MCM unbiasedness for ANY sampling
distribution `p` supporting every basis with `B_U ≠ 0` (zero-weight bases with `B_U = 0` are
safely omitted). -/
theorem biased_score_mean {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (O state : Operator d) (hO : Oᴴ = O) (hstate : stateᴴ = state)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    (p : FinDist (Fin (d + 1)))
    (hsupp : ∀ j, basisBound frame hd (centeredOp d O) j ≠ 0 → p.prob j ≠ 0) :
    (biasedLaw frame state htrace hborn p).expect (biasedScore frame O p) =
      (O * state).trace.re := by
  unfold biasedScore
  rw [expect_add_const]
  have hcentered :
      (biasedLaw frame state htrace hborn p).expect
        (fun x => if p.prob x.1 = 0 then 0 else overlap frame (centeredOp d O) x / p.prob x.1) =
      (centeredOp d O * state).trace.re := by
    unfold FinDist.expect biasedLaw
    rw [Fintype.sum_prod_type]
    have hterm (j : Fin (d + 1)) (b : Fin d) :
        p.prob j * overlap frame state (j, b) *
          (if p.prob j = 0 then 0 else overlap frame (centeredOp d O) (j, b) / p.prob j) =
        overlap frame state (j, b) * overlap frame (centeredOp d O) (j, b) := by
      by_cases hp : p.prob j = 0
      · have hB0 : basisBound frame hd (centeredOp d O) j = 0 := by
          by_contra hne; exact hsupp j hne hp
        rw [ite_eq_left hp, mul_zero,
          overlap_eq_zero_of_basisBound_eq_zero frame hd (centeredOp d O) j hB0 b, mul_zero]
      · rw [ite_eq_right hp]
        field_simp [hp]
    simp_rw [hterm]
    rw [← Fintype.sum_prod_type (f := fun x : Outcome d =>
      overlap frame state x * overlap frame (centeredOp d O) x)]
    have hunif := born_score_mean frame hd effects (centeredOp d O) state
      (centeredOp_hermitian O hO) hstate (centeredOp_trace hd O) htrace hborn
    unfold FinDist.expect bornLaw at hunif
    have hdn : ((d : ℝ) + 1) ≠ 0 := by positivity
    have heq : (∑ x : Outcome d, overlap frame state x * overlap frame (centeredOp d O) x) =
        ∑ x : Outcome d, overlap frame state x / ((d : ℝ) + 1) *
          (((d : ℝ) + 1) * overlap frame (centeredOp d O) x) := by
      refine Finset.sum_congr rfl fun x _ => by field_simp [hdn]
    rw [heq, hunif]
  rw [hcentered]
  unfold centeredOp
  rw [sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul, htrace,
    smul_eq_mul, mul_one, Complex.sub_re, ← trace_hermitian_real O hO]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

/-- Appendix D.2 Eq. (D4): state-independent variance upper bound for biased-MCM under any
distribution `p` supporting `B_U ≠ 0`. -/
theorem biased_variance_le_sum {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (O state : Operator d) (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    (p : FinDist (Fin (d + 1))) :
    (biasedLaw frame state htrace hborn p).variance (biasedScore frame O p) ≤
      ∑ j : Fin (d + 1),
        if p.prob j = 0 then 0 else (basisBound frame hd (centeredOp d O) j) ^ 2 / p.prob j := by
  unfold biasedScore
  rw [variance_add_const, FinDist.variance_eq_expect_sq_sub]
  have hsq : 0 ≤ ((biasedLaw frame state htrace hborn p).expect
      (fun x => if p.prob x.1 = 0 then 0 else overlap frame (centeredOp d O) x / p.prob x.1)) ^ 2 :=
    sq_nonneg _
  suffices hsec :
      (biasedLaw frame state htrace hborn p).expect
        (fun x => (if p.prob x.1 = 0 then 0 else overlap frame (centeredOp d O) x / p.prob x.1) ^ 2) ≤
      ∑ j : Fin (d + 1),
        if p.prob j = 0 then 0 else (basisBound frame hd (centeredOp d O) j) ^ 2 / p.prob j by
    linarith
  unfold FinDist.expect biasedLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hp : p.prob j = 0
  · simp [hp]
  · rw [ite_eq_right hp]
    simp_rw [ite_eq_right hp]
    have hppos : 0 < p.prob j := lt_of_le_of_ne (p.nonneg j) (Ne.symm hp)
    calc
      (∑ b : Fin d, p.prob j * overlap frame state (j, b) *
          (overlap frame (centeredOp d O) (j, b) / p.prob j) ^ 2)
          = ∑ b : Fin d, overlap frame state (j, b) *
              ((overlap frame (centeredOp d O) (j, b)) ^ 2 / p.prob j) := by
        refine Finset.sum_congr rfl fun b _ => by field_simp [hp]
      _ ≤ ∑ b : Fin d, overlap frame state (j, b) *
            ((basisBound frame hd (centeredOp d O) j) ^ 2 / p.prob j) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hborn (j, b))
        refine div_le_div_of_nonneg_right ?_ hppos.le
        have := mul_self_le_mul_self (abs_nonneg _)
          (abs_overlap_le_basisBound frame hd (centeredOp d O) j b)
        simpa [pow_two, sq_abs] using this
      _ = (∑ b : Fin d, overlap frame state (j, b)) *
            ((basisBound frame hd (centeredOp d O) j) ^ 2 / p.prob j) := by rw [← Finset.sum_mul]
      _ = (basisBound frame hd (centeredOp d O) j) ^ 2 / p.prob j := by
        rw [sum_overlap_eq_one frame state htrace j, one_mul]

/-- §VI Eq. (19): optimal biased-MCM basis distribution `p_U = B_U / ∑_{U'} B_{U'}` for any
non-constant observable (`0 < totalBasisBound`). -/
def optBasisDist {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O₀ : Operator d)
    (hpos : 0 < totalBasisBound frame hd O₀) : FinDist (Fin (d + 1)) where
  prob j := basisBound frame hd O₀ j / totalBasisBound frame hd O₀
  nonneg j := div_nonneg (basisBound_nonneg frame hd O₀ j) hpos.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hpos.ne'

theorem optBasisDist_supports {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O₀ : Operator d)
    (hpos : 0 < totalBasisBound frame hd O₀) (j : Fin (d + 1))
    (hB : basisBound frame hd O₀ j ≠ 0) :
    (optBasisDist frame hd O₀ hpos).prob j ≠ 0 :=
  div_ne_zero hB hpos.ne'

/-- Theorem 3 first inequality (Eq. (21)): under the optimal distribution `optBasisDist`,
`Var_biased(Ô) ≤ (∑_U B_U)²` for every density state `state`. -/
theorem biased_opt_variance_le {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (O state : Operator d) (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    (hpos : 0 < totalBasisBound frame hd (centeredOp d O)) :
    (biasedLaw frame state htrace hborn
        (optBasisDist frame hd (centeredOp d O) hpos)).variance
      (biasedScore frame O (optBasisDist frame hd (centeredOp d O) hpos)) ≤
      (totalBasisBound frame hd (centeredOp d O)) ^ 2 := by
  refine (biased_variance_le_sum frame hd O state htrace hborn _).trans ?_
  have hsum : (∑ j : Fin (d + 1),
      if (optBasisDist frame hd (centeredOp d O) hpos).prob j = 0 then 0
      else (basisBound frame hd (centeredOp d O) j) ^ 2 /
        (optBasisDist frame hd (centeredOp d O) hpos).prob j) =
      (totalBasisBound frame hd (centeredOp d O)) ^ 2 := by
    have hterm (j : Fin (d + 1)) :
        (if (optBasisDist frame hd (centeredOp d O) hpos).prob j = 0 then 0
         else (basisBound frame hd (centeredOp d O) j) ^ 2 /
           (optBasisDist frame hd (centeredOp d O) hpos).prob j) =
        basisBound frame hd (centeredOp d O) j * totalBasisBound frame hd (centeredOp d O) := by
      by_cases hB : basisBound frame hd (centeredOp d O) j = 0
      · simp [optBasisDist, hB]
      · have hp : (optBasisDist frame hd (centeredOp d O) hpos).prob j ≠ 0 :=
          optBasisDist_supports frame hd (centeredOp d O) hpos j hB
        rw [ite_eq_right hp]
        simp only [optBasisDist]
        have htot : totalBasisBound frame hd (centeredOp d O) ≠ 0 := hpos.ne'
        field_simp [hB, htot]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    unfold totalBasisBound
    ring
  exact le_of_eq hsum

/-- Appendix D.2 Eq. (D5) optimality: among ALL basis distributions `p` supporting every `B_U > 0`,
`optBasisDist` minimizes the state-independent variance upper bound `∑ B_U² / p_U` (Cauchy–Schwarz). -/
theorem biased_opt_minimizes_bound {d : ℕ} (frame : MubProjectors d) (hd : 0 < d) (O₀ : Operator d)
    (p : FinDist (Fin (d + 1))) (hsupp : ∀ j, basisBound frame hd O₀ j ≠ 0 → p.prob j ≠ 0) :
    (totalBasisBound frame hd O₀) ^ 2 ≤
      ∑ j : Fin (d + 1), if p.prob j = 0 then 0 else (basisBound frame hd O₀ j) ^ 2 / p.prob j := by
  let f : Fin (d + 1) → ℝ := fun j =>
    if p.prob j = 0 then 0 else basisBound frame hd O₀ j / Real.sqrt (p.prob j)
  let g : Fin (d + 1) → ℝ := fun j => Real.sqrt (p.prob j)
  have hprod (j : Fin (d + 1)) : f j * g j = basisBound frame hd O₀ j := by
    dsimp only [f, g]
    by_cases hp : p.prob j = 0
    · have hB0 : basisBound frame hd O₀ j = 0 := by
        by_contra hne; exact hsupp j hne hp
      simp [hp, hB0]
    · rw [ite_eq_right hp]
      have hsq : Real.sqrt (p.prob j) ≠ 0 := (Real.sqrt_pos.mpr
        (lt_of_le_of_ne (p.nonneg j) (Ne.symm hp))).ne'
      exact div_mul_cancel₀ _ hsq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1))) f g
  have hfg : (∑ j : Fin (d + 1), f j * g j) = totalBasisBound frame hd O₀ :=
    Finset.sum_congr rfl fun j _ => hprod j
  have hgg : (∑ j : Fin (d + 1), g j ^ 2) = 1 := by
    have hg2 (j : Fin (d + 1)) : g j ^ 2 = p.prob j := Real.sq_sqrt (p.nonneg j)
    simp_rw [hg2]
    exact p.sum_one
  have hff : (∑ j : Fin (d + 1), f j ^ 2) =
      ∑ j : Fin (d + 1), if p.prob j = 0 then 0 else (basisBound frame hd O₀ j) ^ 2 / p.prob j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    by_cases hp : p.prob j = 0
    · simp [hp]
    · rw [ite_eq_right hp, ite_eq_right hp, div_pow, Real.sq_sqrt (p.nonneg j)]
  rw [hfg, hff, hgg, mul_one] at hcs
  exact hcs

/-- Stabilizer norm (non-stabilizerness / magic) `D(A) = 2^{-n} ∑_{P ∈ P_n} |Re Tr(P A)|`
(§VI Eq. (21) & Appendix D.2 Eq. (D6)). -/
def stabNorm {n : ℕ} (A : Matrix (Word n) (Word n) ℂ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Word n, ∑ z : Word n, |(pauliOp x z * A).trace.re|

/-- Appendix D.2 Eq. (D6) & Theorem 3 second inequality Eq. (21): for the concrete finite-field
MUB ensemble `fieldFrame b k`, every Hermitian traceless `O₀` (reindexed to `Word n`) satisfies
`∑_U B_U ≤ D(O₀)` and therefore `Var_biased(Ô) ≤ (∑_U B_U)² ≤ D(O₀)²`. -/
theorem sum_basisBound_le_stabNorm {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (O₀ : Matrix (Word n) (Word n) ℂ) (hO : O₀ᴴ = O₀) (hT : O₀.trace = 0) :
    let O₀' : Operator (2 ^ n) := O₀.submatrix (words n) (words n)
    totalBasisBound (fieldFrame b k) (by positivity) O₀' ≤ stabNorm O₀ := by
  dsimp only
  have htrace_sub (s : Option K) (out : Word n) :
      (O₀.submatrix (words n) (words n) *
        (fieldFrame b k).atom ((settings b).symm s) ((words n).symm out)).trace =
      (O₀ * ((fieldCliffordSetting b k s).unitaryᴴ * Matrix.single out out (1 : ℂ) *
        (fieldCliffordSetting b k s).unitary)).trace := by
    have hmat : (fieldFrame b k).atom ((settings b).symm s) ((words n).symm out) =
        ((fieldCliffordSetting b k s).unitaryᴴ * Matrix.single out out (1 : ℂ) *
          (fieldCliffordSetting b k s).unitary).submatrix (words n) (words n) := by
      unfold fieldFrame physical fieldCliffordSetting
      simp only [Equiv.apply_symm_apply]
      cases s with
      | none => simp
      | some v =>
        ext r c
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.single, Matrix.of_apply]
        rw [Finset.sum_eq_single out]
        · rw [Finset.sum_eq_single out]
          · simp only [and_self, ite_true, mul_one]
            exact (circuit_effect (mask b k v) out (words n r) (words n c)).symm
          · intro w _ hw; simp [hw.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro w _ hw
          simp [hw.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hmat, Matrix.submatrix_mul_equiv O₀ _ (words n) (words n) (words n)]
    exact Fintype.sum_equiv (words n) _ _ fun _ => rfl
  have hper_s (s : Option K) :
      basisBound (fieldFrame b k) (by positivity) (O₀.submatrix (words n) (words n))
          ((settings b).symm s) ≤
        (1 / (2 : ℝ) ^ n) * ∑ m ∈ Finset.univ.erase (0 : Word n),
          |(pauliOp ((fieldCliffordSetting b k s).xLab m)
            ((fieldCliffordSetting b k s).zLab m) * O₀).trace.re| := by
    unfold basisBound
    refine Finset.sup'_le _ _ fun out_fin _ => ?_
    let out := words n out_fin
    have htr_eq : overlap (fieldFrame b k) (O₀.submatrix (words n) (words n))
        ((settings b).symm s, out_fin) =
        (O₀ * ((fieldCliffordSetting b k s).unitaryᴴ * Matrix.single out out (1 : ℂ) *
          (fieldCliffordSetting b k s).unitary)).trace.re := by
      unfold overlap
      have hsub := htrace_sub s out
      simp only [out, Equiv.symm_apply_apply] at hsub
      rw [hsub]
    rw [htr_eq, cliffordProj_eq_stabilizer_sum]
    simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Word n))]
    have hz0 : zPauli (0 : Word n) = 1 := by rw [← pauliOp_zero_left, pauliOp_zero_zero]
    have h0term : walsh out (0 : Word n) *
        (O₀ * ((fieldCliffordSetting b k s).unitaryᴴ * zPauli 0 *
          (fieldCliffordSetting b k s).unitary)).trace = 0 := by
      rw [hz0, Matrix.mul_one, (fieldCliffordSetting b k s).isUnitary, Matrix.mul_one, hT,
        mul_zero]
    rw [h0term, zero_add]
    have hre_div : ((1 / (2 : ℂ) ^ n) * ∑ m ∈ Finset.univ.erase (0 : Word n),
        walsh out m * (O₀ * ((fieldCliffordSetting b k s).unitaryᴴ * zPauli m *
          (fieldCliffordSetting b k s).unitary)).trace).re =
        (1 / (2 : ℝ) ^ n) * ∑ m ∈ Finset.univ.erase (0 : Word n),
          (walsh out m * (O₀ * ((fieldCliffordSetting b k s).unitaryᴴ * zPauli m *
            (fieldCliffordSetting b k s).unitary)).trace).re := by
      have h1 : (1 / (2 : ℂ) ^ n) = (((1 / (2 : ℝ) ^ n) : ℝ) : ℂ) := by simp
      rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [(fieldCliffordSetting b k s).heisenberg m, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm]
    have hs_real : |(walsh out m * ((fieldCliffordSetting b k s).signPhase m *
        (pauliOp ((fieldCliffordSetting b k s).xLab m)
          ((fieldCliffordSetting b k s).zLab m) * O₀).trace)).re| ≤
        |(pauliOp ((fieldCliffordSetting b k s).xLab m)
          ((fieldCliffordSetting b k s).zLab m) * O₀).trace.re| := by
      have htr_real : (((pauliOp ((fieldCliffordSetting b k s).xLab m)
          ((fieldCliffordSetting b k s).zLab m) * O₀).trace.re : ℂ)) =
          (pauliOp ((fieldCliffordSetting b k s).xLab m)
            ((fieldCliffordSetting b k s).zLab m) * O₀).trace := by
        apply Complex.conj_eq_iff_re.mp
        rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hO,
          pauliOp_hermitian, Matrix.trace_mul_comm]
      have hpm : walsh out m = 1 ∨ walsh out m = -1 := by
        by_cases h : dot out m = 0 <;> simp [walsh, sign, h]
      have hsp : (fieldCliffordSetting b k s).signPhase m = 1 ∨
          (fieldCliffordSetting b k s).signPhase m = -1 := by
        have hsq := (fieldCliffordSetting b k s).signPhase_sq m
        exact sq_eq_one_iff.mp hsq
      rw [← htr_real]
      rcases hpm with h1 | h1 <;> rcases hsp with h2 | h2 <;>
        simp [h1, h2]
    exact hs_real
  unfold totalBasisBound
  rw [← Fintype.sum_equiv (settings b).symm
    (fun s => basisBound (fieldFrame b k) (by positivity) (O₀.submatrix (words n) (words n))
      ((settings b).symm s))
    (fun j => basisBound (fieldFrame b k) (by positivity) (O₀.submatrix (words n) (words n)) j)
    (fun _ => rfl)]
  refine (Finset.sum_le_sum fun s _ => hper_s s).trans ?_
  rw [← Finset.mul_sum]
  unfold stabNorm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpart :
      (∑ s : Option K, ∑ m ∈ Finset.univ.erase (0 : Word n),
        |(pauliOp ((fieldCliffordSetting b k s).xLab m)
          ((fieldCliffordSetting b k s).zLab m) * O₀).trace.re|) =
      ∑ P ∈ (Finset.univ : Finset (PauliWord n)).erase (identityWord n),
        |(pauliOp ((pauliLabelEquiv n).symm P).1 ((pauliLabelEquiv n).symm P).2 * O₀).trace.re| := by
    have hinj (s : Option K) :
        (∑ m ∈ Finset.univ.erase (0 : Word n),
          |(pauliOp ((fieldCliffordSetting b k s).xLab m)
            ((fieldCliffordSetting b k s).zLab m) * O₀).trace.re|) =
        ∑ P ∈ visiblePaulis (fieldCliffordSetting b k s),
          |(pauliOp ((pauliLabelEquiv n).symm P).1 ((pauliLabelEquiv n).symm P).2 * O₀).trace.re| := by
      unfold visiblePaulis
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ => by simp
      · intro m1 _ m2 _ heq
        exact cliffordSetting_label_injective _ ((pauliLabelEquiv n).injective heq)
    simp_rw [hinj]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext P
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨?_, trivial⟩
        intro hPid
        unfold visiblePaulis at hs
        rcases Finset.mem_image.mp hs with ⟨m, hm, heq⟩
        have h0 := (pauliLabelEquiv n).injective (heq.trans (hPid.trans (pauliLabelEquiv_zero n).symm))
        have hmx := (Prod.mk.inj h0).1
        have hmz := (Prod.mk.inj h0).2
        have h00 := cliffordSetting_zero_label (fieldCliffordSetting b k s)
        exact (Finset.mem_erase.mp hm).1
          (cliffordSetting_label_injective (fieldCliffordSetting b k s)
            (Prod.ext (hmx.trans h00.1.symm) (hmz.trans h00.2.symm)))
      · rintro ⟨hPne, _⟩
        obtain ⟨s, hs, _⟩ := fieldClifford_unique_setting b k P hPne
        exact ⟨s, hs⟩
    · intro s1 _ s2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P h1 h2
      have hPne : P ≠ identityWord n := by
        intro hPid
        unfold visiblePaulis at h1
        rcases Finset.mem_image.mp h1 with ⟨m, hm, heq⟩
        have h0 := (pauliLabelEquiv n).injective (heq.trans (hPid.trans (pauliLabelEquiv_zero n).symm))
        have h00 := cliffordSetting_zero_label (fieldCliffordSetting b k s1)
        exact (Finset.mem_erase.mp hm).1
          (cliffordSetting_label_injective (fieldCliffordSetting b k s1)
            (Prod.ext ((Prod.mk.inj h0).1.trans h00.1.symm) ((Prod.mk.inj h0).2.trans h00.2.symm)))
      obtain ⟨_, _, huniq⟩ := fieldClifford_unique_setting b k P hPne
      exact hne ((huniq s1 h1).trans (huniq s2 h2).symm)
  rw [hpart]
  have hfull :
      (∑ x : Word n, ∑ z : Word n, |(pauliOp x z * O₀).trace.re|) =
      ∑ P : PauliWord n,
        |(pauliOp ((pauliLabelEquiv n).symm P).1 ((pauliLabelEquiv n).symm P).2 * O₀).trace.re| := by
    rw [← Fintype.sum_prod_type (f := fun xz : Word n × Word n => |(pauliOp xz.1 xz.2 * O₀).trace.re|)]
    exact Fintype.sum_equiv (pauliLabelEquiv n) _ _ fun xz => by simp
  rw [hfull]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _

/-- Theorem 3 complete variance chain (Eq. (21)): for any non-constant Hermitian observable `O` on
`Word n` (`O' = O.submatrix (words n) (words n)`), the optimal biased-MCM variance satisfies
`Var_biased(Ô) ≤ (∑_U B_U)² ≤ D(O₀)²` for every density matrix `state`. -/
theorem biased_opt_variance_le_stabNorm {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (O : Matrix (Word n) (Word n) ℂ) (hO : Oᴴ = O)
    (state : Operator (2 ^ n)) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x)
    (hpos : 0 < totalBasisBound (fieldFrame b k) (by positivity)
      (centeredOp (2 ^ n) (O.submatrix (words n) (words n)))) :
    let O' : Operator (2 ^ n) := O.submatrix (words n) (words n)
    let O₀ : Matrix (Word n) (Word n) ℂ := O - (O.trace / (2 : ℂ) ^ n) • 1
    let pOpt := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) O') hpos
    (biasedLaw (fieldFrame b k) state htrace hborn pOpt).variance (biasedScore (fieldFrame b k) O' pOpt) ≤
      (totalBasisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) O')) ^ 2 ∧
      (totalBasisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) O')) ^ 2 ≤
        (stabNorm O₀) ^ 2 := by
  dsimp only
  have h1 := biased_opt_variance_le (fieldFrame b k) (by positivity)
    (O.submatrix (words n) (words n)) state htrace hborn hpos
  have htr_eq : (O.submatrix (words n) (words n)).trace = O.trace :=
    Fintype.sum_equiv (words n) _ _ fun _ => rfl
  have hsub_eq : centeredOp (2 ^ n) (O.submatrix (words n) (words n)) =
      (O - (O.trace / (2 : ℂ) ^ n) • 1).submatrix (words n) (words n) := by
    ext r c
    simp only [centeredOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.one_apply, smul_eq_mul, htr_eq, Nat.cast_pow, Nat.cast_ofNat]
    by_cases h : r = c
    · subst h; simp
    · have h' : words n r ≠ words n c := fun hc => h ((words n).injective hc)
      simp [h, h']
  have hO0_herm : (O - (O.trace / (2 : ℂ) ^ n) • 1)ᴴ = O - (O.trace / (2 : ℂ) ^ n) • 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hO]
    congr 1
    have htr : star (O.trace / (2 : ℂ) ^ n) = O.trace / (2 : ℂ) ^ n := by
      have htrR : (O.trace.re : ℂ) = O.trace := by
        apply Complex.conj_eq_iff_re.mp
        rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hO]
      rw [← htrR]
      simp
    rw [htr]
  have hO0_tr : (O - (O.trace / (2 : ℂ) ^ n) • 1).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi]
    simp only [Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, smul_eq_mul]
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2]
    ring
  have hle := sum_basisBound_le_stabNorm b k _ hO0_herm hO0_tr
  rw [← hsub_eq] at hle
  refine ⟨h1, ?_⟩
  exact mul_self_le_mul_self hpos.le hle |> fun h => by simpa [pow_two] using h

/-- Single-observable Chebyshev fresh-copy guarantee for biased-MCM under any supported law `p`. -/
theorem biased_chebyshev_copies {d : ℕ} (frame : MubProjectors d) (hd : 0 < d)
    (effects : ∀ j k, (frame.atom j k)ᴴ = frame.atom j k)
    (O state : Operator d) (hO : Oᴴ = O) (hstate : stateᴴ = state)
    (htrace : state.trace = 1) (hborn : ∀ x, 0 ≤ overlap frame state x)
    (p : FinDist (Fin (d + 1)))
    (hsupp : ∀ j, basisBound frame hd (centeredOp d O) j ≠ 0 → p.prob j ≠ 0)
    (vMax ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hv : (∑ j : Fin (d + 1),
        if p.prob j = 0 then 0 else (basisBound frame hd (centeredOp d O) j) ^ 2 / p.prob j) ≤ vMax) :
    let law := biasedLaw frame state htrace hborn p
    let N := chebyshevShots vMax ε δ
    law.probEvent (L := N)
      (fun ω => ε < |FinDist.avg (biasedScore frame O p) ω - (O * state).trace.re|) ≤ δ := by
  dsimp only
  have hNpos : 0 < chebyshevShots vMax ε δ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hcheb := FinDist.chebyshev_avg (biasedLaw frame state htrace hborn p)
    (biasedScore frame O p) hNpos ε hε
  rw [biased_score_mean frame hd effects O state hO hstate htrace hborn p hsupp] at hcheb
  refine hcheb.trans ?_
  have hvar := (biased_variance_le_sum frame hd O state htrace hborn p).trans hv
  have hNreal : vMax / (ε ^ 2 * δ) ≤ (chebyshevShots vMax ε δ : ℝ) := by
    have h1 : (⌈vMax / (ε ^ 2 * δ)⌉₊ : ℝ) ≤ (chebyshevShots vMax ε δ : ℝ) := by
      unfold chebyshevShots
      exact Nat.cast_le.mpr (le_max_right 1 ⌈vMax / (ε ^ 2 * δ)⌉₊)
    exact (Nat.le_ceil _).trans h1
  have hN0 : (0 : ℝ) < (chebyshevShots vMax ε δ : ℝ) := Nat.cast_pos.mpr hNpos
  have hden : 0 < (chebyshevShots vMax ε δ : ℝ) * ε ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  calc
    (biasedLaw frame state htrace hborn p).variance (biasedScore frame O p) ≤ vMax := hvar
    _ = (vMax / (ε ^ 2 * δ)) * (ε ^ 2 * δ) := by
      have hne : ε ^ 2 * δ ≠ 0 := by positivity
      field_simp [hne]
    _ ≤ (chebyshevShots vMax ε δ : ℝ) * (ε ^ 2 * δ) :=
      mul_le_mul_of_nonneg_right hNreal (by positivity)
    _ = δ * ((chebyshevShots vMax ε δ : ℝ) * ε ^ 2) := by ring

end QatlibClassicalShadows.Papers.MinCliffMUB24.OffDiagonalAndBiased
