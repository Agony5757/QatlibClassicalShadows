/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteInformationDivergence
public import QatlibClassicalShadows.Papers.SketchTomo26.LocalPerturbationAndGlobalBound
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Information-theoretic minimax lower bound for random Pauli shadow tomography of tensor trains

This module formalizes Section 2.2 (Proposition 2 and the linear-vs-quadratic `n` scaling remark)
and Appendix F (Definition 4, Proposition 6, Lemmas 3–4, Theorems 7–8, Remark 2, Eqs. (F48)–(F74))
of Tang, Chen, Khoo, and Ying, *Sketch Tomography: Hybridizing Classical Shadow and Matrix Product
State* (`arXiv:2512.03333v2`), reusing locked upstream
`Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteInformationDivergence`.

* **Part 1 (Definition 4 & Lemmas 3–4)**: Formalizes complex computational-basis tensor trains
  `ComplexTT n` and the bounded-rank, bounded-Frobenius class `InTTClass n R C` (Eqs. (F48)–(F49)),
  records the machine-checked erratum that Eq. (F58) states `σ, ω` have nonreal off-diagonal entries
  (requiring complex computational-basis cores or real Pauli-basis cores rather than the real
  computational-basis cores written in Definition 4), and proves Lemma 3 (tensor-product closure
  Eqs. (F51)–(F53)) and constructive Lemma 4 (universal rank bound `≤ 2^m`, Eq. (F54)).
* **Part 2 (Theorem 8 — Varshamov–Gilbert Lemma)**: Proves Eq. (F57) from scratch via weighted
  binomial counting and greedy packing: for every `D = 8 m ≥ 8`, there exist `2^(D/8) + 1` binary
  strings in `{0, 1}^D` with `τ^(0) = 0` and pairwise Hamming distance `≥ D / 8`.
* **Part 3 (Theorem 7 — Finite Fano's Method)**: Proves the finite log-sum inequality, binary KL
  data processing, convexity/monotonicity of `bernoulliKL`, the standard Fano lower bound, exact
  paper Theorem 7 Eq. (F56), and the numerical specialization Eq. (F70) `≥ 1 / 20`.
* **Part 4 (Hard packing `σ, ω, ρ^(j)`, Eqs. (F58)–(F65))**: Verifies pure density operator
  structure, exact overlap `⟨σ, ω⟩_F = 1 - γ` (Eq. (F64)), membership `ρ^(j) ∈ M_n(r, 1)`
  (Eqs. (F61)–(F62)), and pairwise Frobenius separation `‖ρ^(j) - ρ^(k)‖_F² ≥ γ n / 8` (Eq. (F65)).
* **Part 5 (Random Pauli measurement laws & KL bound, Eqs. (F66)–(F69))**: Constructs exact
  single-qubit, `n`-qubit, and `B`-shot random Pauli measurement distributions, proves
  `log((1 + t)/(1 - t)) ≤ 2 t / (1 - t²)` and Eq. (F68) `≤ 4 γ`, and applies `kl_records` and
  product KL additivity to obtain Eq. (F69) `(1/M) ∑ D_KL(P_j, P_0) ≤ 4 n B γ = n / 400`.
* **Part 6 (Proposition 6, Proposition 2 / Remark 2, and asymptotic comparison)**: Combines Fano's
  method with nearest-neighbor reduction and Markov's inequality (Eqs. (F71)–(F74)) to prove
  Proposition 6 Eq. (F50) (`Ω(√(n / B))`), inverts it for Proposition 2 / Remark 2 (`Ω(n / ε²)`),
  and proves the `O(n log n)` upper-vs-lower scaling ratio via `Filter.Tendsto`.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound

open Matrix Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
open QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation
open QatlibClassicalShadows.Papers.SketchTomo26.LocalPerturbationAndGlobalBound
open scoped BigOperators ComplexOrder Classical Kronecker

noncomputable section

/-! ### Part 1: Definition 4 (Tensor-Train Class `M_n(R, C)`) and Lemmas 3–4 (Eqs. (F48)–(F54)) -/

/-- Reindex a complex matrix along dimension equalities `a = c` and `b = d`. -/
def matCast {a b c d : ℕ} (ha : a = c) (hb : b = d) (M : Matrix (Fin a) (Fin b) ℂ) :
    Matrix (Fin c) (Fin d) ℂ :=
  fun i j => M (i.cast ha.symm) (j.cast hb.symm)

theorem matCast_apply {a b c d : ℕ} (ha : a = c) (hb : b = d)
    (M : Matrix (Fin a) (Fin b) ℂ) (i : Fin c) (j : Fin d) :
    matCast ha hb M i j = M (i.cast ha.symm) (j.cast hb.symm) := rfl

theorem matCast_mul {a b c a' b' c' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c')
    (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    matCast ha hb M * matCast hb hc N = matCast ha hc (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, matCast_apply]
  refine Fintype.sum_equiv (finCongr hb.symm) _ _ fun k => ?_
  rfl

theorem matCast_one {a a' : ℕ} (ha : a = a') :
    matCast ha ha (1 : Matrix (Fin a) (Fin a) ℂ) = 1 := by
  ext i j
  simp only [matCast_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_cast]

private theorem matCast_core_congr {r : ℕ → ℕ}
    (G : ∀ k : ℕ, Fin 2 → Fin 2 → Matrix (Fin (r k)) (Fin (r (k + 1))) ℂ)
    {k1 k2 c d : ℕ} (hk : k1 = k2) (a b : Fin 2)
    (h1 : r k1 = c) (h2 : r (k1 + 1) = d) (h1' : r k2 = c) (h2' : r (k2 + 1) = d) :
    matCast h1 h2 (G k1 a b) = matCast h1' h2' (G k2 a b) := by
  subst hk
  rfl

/-- Prefix matrix-chain product of complex computational-basis tensor-train cores
`G_0(x_0, y_0) ⋯ G_{m-1}(x_{m-1}, y_{m-1})` (Definition 4, Eq. (F48)). -/
def complexTTChainPrefix (r : ℕ → ℕ)
    (G : ∀ k : ℕ, Fin 2 → Fin 2 → Matrix (Fin (r k)) (Fin (r (k + 1))) ℂ) :
    (m : ℕ) → (Fin m → Fin 2) → (Fin m → Fin 2) → Matrix (Fin (r 0)) (Fin (r m)) ℂ
  | 0, _, _ => 1
  | m + 1, x, y =>
      complexTTChainPrefix r G m (fun j => x j.castSucc) (fun j => y j.castSucc) *
        G m (x (Fin.last m)) (y (Fin.last m))

/-- Complex computational-basis tensor train of length `n` with boundary ranks `r_0 = r_n = 1`
(Definition 4, Eq. (F48), using `ℂ` cores so complex density matrices such as Eq. (F58) `σ, ω`
are faithfully represented). -/
structure ComplexTT (n : ℕ) where
  rank : ℕ → ℕ
  rank_zero : rank 0 = 1
  rank_last : rank n = 1
  core : ∀ k : ℕ, Fin 2 → Fin 2 → Matrix (Fin (rank k)) (Fin (rank (k + 1))) ℂ

/-- Operator evaluation `ρ ∈ Operator (2 ^ n)` of a complex tensor train (Eq. (F48)). -/
def ComplexTT.eval {n : ℕ} (T : ComplexTT n) : Operator (2 ^ n) :=
  Matrix.of fun r c =>
    complexTTChainPrefix T.rank T.core n (bitEquiv n r) (bitEquiv n c)
      ⟨0, by rw [T.rank_zero]; omega⟩ ⟨0, by rw [T.rank_last]; omega⟩

/-- Definition 4 Eq. (F49): the tensor-train density-matrix class `M_n(R, C)` of `n`-qubit
density matrices with `‖ρ‖_F ≤ C` admitting a TT decomposition of bond ranks `r_k ≤ R`. -/
def InTTClass (n R : ℕ) (C : ℝ) (ρ : Operator (2 ^ n)) : Prop :=
  IsDensityOperator ρ ∧ frobNorm ρ ≤ C ∧
    ∃ T : ComplexTT n, T.eval = ρ ∧ ∀ k : ℕ, k ≤ n → T.rank k ≤ R

/-- Equivalence splitting `Fin (n1 + n2) → Fin 2` into left (`Fin n1`) and right (`Fin n2`) bits. -/
def finBitsAddEquiv (n1 n2 : ℕ) : (Fin (n1 + n2) → Fin 2) ≃ (Fin n1 → Fin 2) × (Fin n2 → Fin 2) where
  toFun x := (fun i => x (Fin.castAdd n2 i), fun j => x (Fin.natAdd n1 j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext k
    by_cases hk : k.val < n1
    · have h1 : k = Fin.castAdd n2 ⟨k.val, hk⟩ := by ext; simp
      rw [h1]
      exact Fin.append_left _ _ _
    · have h2 : k = Fin.natAdd n1 ⟨k.val - n1, by omega⟩ := by ext; simp; omega
      rw [h2]
      exact Fin.append_right _ _ _
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Canonical bit-splitting bijection `Fin (2 ^ (n1 + n2)) ≃ Fin (2 ^ n1) × Fin (2 ^ n2)`
aligned with `bitEquiv`. -/
def splitBitsEquiv (n1 n2 : ℕ) : Fin (2 ^ (n1 + n2)) ≃ Fin (2 ^ n1) × Fin (2 ^ n2) :=
  (bitEquiv (n1 + n2)).trans
    ((finBitsAddEquiv n1 n2).trans (Equiv.prodCongr (bitEquiv n1).symm (bitEquiv n2).symm))

/-- Tensor (Kronecker) product `ρ₁ ⊗ ρ₂ ∈ Operator (2 ^ (n1 + n2))` aligned with `bitEquiv`. -/
def kronOp {n1 n2 : ℕ} (A : Operator (2 ^ n1)) (B : Operator (2 ^ n2)) :
    Operator (2 ^ (n1 + n2)) :=
  (A ⊗ₖ B).submatrix (splitBitsEquiv n1 n2) (splitBitsEquiv n1 n2)

theorem kronOp_apply {n1 n2 : ℕ} (A : Operator (2 ^ n1)) (B : Operator (2 ^ n2))
    (r c : Fin (2 ^ (n1 + n2))) :
    kronOp A B r c =
      A (splitBitsEquiv n1 n2 r).1 (splitBitsEquiv n1 n2 c).1 *
        B (splitBitsEquiv n1 n2 r).2 (splitBitsEquiv n1 n2 c).2 := rfl

theorem isDensityOperator_kronOp {n1 n2 : ℕ} {A : Operator (2 ^ n1)} {B : Operator (2 ^ n2)}
    (hA : IsDensityOperator A) (hB : IsDensityOperator B) :
    IsDensityOperator (kronOp A B) := by
  refine ⟨(hA.1.kronecker hB.1).submatrix (splitBitsEquiv n1 n2), ?_⟩
  unfold kronOp Matrix.trace Matrix.diag
  simp only [Matrix.submatrix_apply]
  have hsum :
      (∑ i : Fin (2 ^ (n1 + n2)), (A ⊗ₖ B) (splitBitsEquiv n1 n2 i) (splitBitsEquiv n1 n2 i)) =
        ∑ p : Fin (2 ^ n1) × Fin (2 ^ n2), (A ⊗ₖ B) p p :=
    Fintype.sum_equiv (splitBitsEquiv n1 n2) _ _ fun _ => rfl
  rw [hsum]
  change Matrix.trace (A ⊗ₖ B) = 1
  rw [Matrix.trace_kronecker, hA.2, hB.2, mul_one]

theorem hsInner_kronOp {n1 n2 : ℕ} (A1 A2 : Operator (2 ^ n1)) (B1 B2 : Operator (2 ^ n2)) :
    hsInner (kronOp A1 B1) (kronOp A2 B2) = hsInner A1 A2 * hsInner B1 B2 := by
  rw [hsInner_eq_sum, hsInner_eq_sum, hsInner_eq_sum]
  have h1 :
      (∑ r : Fin (2 ^ (n1 + n2)), ∑ c : Fin (2 ^ (n1 + n2)),
          star (kronOp A1 B1 r c) * kronOp A2 B2 r c) =
      ∑ p : Fin (2 ^ n1) × Fin (2 ^ n2), ∑ q : Fin (2 ^ n1) × Fin (2 ^ n2),
        (star (A1 p.1 q.1) * A2 p.1 q.1) * (star (B1 p.2 q.2) * B2 p.2 q.2) := by
    refine Fintype.sum_equiv (splitBitsEquiv n1 n2) _ _ fun r => ?_
    refine Fintype.sum_equiv (splitBitsEquiv n1 n2) _ _ fun c => ?_
    simp only [kronOp_apply, star_mul']
    ring
  rw [h1]
  simp only [Fintype.sum_prod_type]
  calc
    ∑ r1 : Fin (2 ^ n1), ∑ r2 : Fin (2 ^ n2), ∑ c1 : Fin (2 ^ n1), ∑ c2 : Fin (2 ^ n2),
        (star (A1 r1 c1) * A2 r1 c1) * (star (B1 r2 c2) * B2 r2 c2)
      = ∑ r1 : Fin (2 ^ n1), ∑ c1 : Fin (2 ^ n1), ∑ r2 : Fin (2 ^ n2), ∑ c2 : Fin (2 ^ n2),
          (star (A1 r1 c1) * A2 r1 c1) * (star (B1 r2 c2) * B2 r2 c2) := by
        apply Finset.sum_congr rfl; intro r1 _
        exact Finset.sum_comm
    _ = (∑ r1 : Fin (2 ^ n1), ∑ c1 : Fin (2 ^ n1), star (A1 r1 c1) * A2 r1 c1) *
        (∑ r2 : Fin (2 ^ n2), ∑ c2 : Fin (2 ^ n2), star (B1 r2 c2) * B2 r2 c2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

theorem frobNormSq_kronOp {n1 n2 : ℕ} (A : Operator (2 ^ n1)) (B : Operator (2 ^ n2)) :
    frobNormSq (kronOp A B) = frobNormSq A * frobNormSq B := by
  have hre : ∀ X : Operator (2 ^ n1), (hsInner X X).im = 0 := fun X => by
    rw [hsInner_eq_sum, Complex.im_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [Complex.im_sum]
    apply Finset.sum_eq_zero; intro j _
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  have hreB : (hsInner B B).im = 0 := by
    rw [hsInner_eq_sum, Complex.im_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [Complex.im_sum]
    apply Finset.sum_eq_zero; intro j _
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  unfold frobNormSq
  rw [hsInner_kronOp, Complex.mul_re, hre A, hreB]
  ring

theorem frobNorm_kronOp {n1 n2 : ℕ} (A : Operator (2 ^ n1)) (B : Operator (2 ^ n2)) :
    frobNorm (kronOp A B) = frobNorm A * frobNorm B := by
  unfold frobNorm
  rw [frobNormSq_kronOp, Real.sqrt_mul (frobNormSq_nonneg A)]

/-- Tensor-train concatenation (Appendix F, Lemma 3 Eqs. (F52)–(F53)). -/
def ComplexTT.concat {n1 n2 : ℕ} (T1 : ComplexTT n1) (T2 : ComplexTT n2) : ComplexTT (n1 + n2) where
  rank k := if k ≤ n1 then T1.rank k else T2.rank (k - n1)
  rank_zero := by simp [T1.rank_zero]
  rank_last := by
    by_cases h2 : n2 = 0
    · subst h2; simp [T1.rank_last]
    · have hgt : ¬ (n1 + n2 ≤ n1) := by omega
      simp [hgt, T2.rank_last]
  core k a b :=
    if hk : k < n1 then
      matCast (by simp [show k ≤ n1 by omega])
        (by simp [show k + 1 ≤ n1 by omega]) (T1.core k a b)
    else if hk' : k = n1 then
      matCast (by subst hk'; simp [T1.rank_last, T2.rank_zero])
        (by subst hk'; simp) (T2.core 0 a b)
    else
      matCast (by simp [show ¬ (k ≤ n1) by omega])
        (by
          have h1 : ¬ (k + 1 ≤ n1) := by omega
          have h2 : k + 1 - n1 = k - n1 + 1 := by omega
          simp [h1, h2])
        (T2.core (k - n1) a b)

theorem ComplexTT.concat_eval {n1 n2 : ℕ} (T1 : ComplexTT n1) (T2 : ComplexTT n2) :
    (T1.concat T2).eval = kronOp T1.eval T2.eval := by
  let T := T1.concat T2
  have hprefix_left : ∀ (m : ℕ) (hm : m ≤ n1) (x y : Fin m → Fin 2),
      complexTTChainPrefix T.rank T.core m x y =
        matCast (by simp [T, ComplexTT.concat]) (by simp [T, ComplexTT.concat, hm])
          (complexTTChainPrefix T1.rank T1.core m x y) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _
      simp [complexTTChainPrefix, matCast_one]
    | succ m ih =>
      intro hm x y
      simp only [complexTTChainPrefix]
      rw [ih (by omega)]
      have hcore : T.core m (x (Fin.last m)) (y (Fin.last m)) =
          matCast (by simp [T, ComplexTT.concat, show m ≤ n1 by omega])
            (by simp [T, ComplexTT.concat, hm])
            (T1.core m (x (Fin.last m)) (y (Fin.last m))) := by
        simp [T, ComplexTT.concat, show m < n1 by omega]
      rw [hcore, matCast_mul]
  have hprefix_right : ∀ (m : ℕ) (x y : Fin (n1 + m) → Fin 2),
      complexTTChainPrefix T.rank T.core (n1 + m) x y =
        (complexTTChainPrefix T1.rank T1.core n1
          (fun i => x (Fin.castAdd m i)) (fun i => y (Fin.castAdd m i))
            ⟨0, by rw [T1.rank_zero]; omega⟩ ⟨0, by rw [T1.rank_last]; omega⟩) •
          matCast (by simp [T, ComplexTT.concat, T1.rank_zero, T2.rank_zero])
            (by
              by_cases hm0 : m = 0
              · subst hm0; simp [T, ComplexTT.concat, T1.rank_last, T2.rank_zero]
              · have hgt : ¬ (n1 + m ≤ n1) := by omega
                simp [T, ComplexTT.concat, hgt])
            (complexTTChainPrefix T2.rank T2.core m
              (fun j => x (Fin.natAdd n1 j)) (fun j => y (Fin.natAdd n1 j))) := by
    intro m
    induction m with
    | zero =>
      intro x y
      have hL := hprefix_left n1 le_rfl x y
      ext i j
      have hi : i = ⟨0, by simp [T, ComplexTT.concat, T1.rank_zero]⟩ := by
        ext; have := i.isLt; simp [T, ComplexTT.concat, T1.rank_zero] at this; omega
      have hj : j = ⟨0, by simp [T, ComplexTT.concat, T1.rank_last]⟩ := by
        ext; have := j.isLt; simp [T, ComplexTT.concat, T1.rank_last] at this; omega
      subst hi hj
      change complexTTChainPrefix T.rank T.core n1 x y _ _ = _
      rw [hL]
      simp only [matCast_apply, Matrix.smul_apply, smul_eq_mul, complexTTChainPrefix]
      have hone : ∀ a b : Fin (T2.rank 0),
          (1 : Matrix (Fin (T2.rank 0)) (Fin (T2.rank 0)) ℂ) a b = 1 := by
        intro a b
        have hab : a = b := by
          ext
          have ha : a.val < 1 := T2.rank_zero ▸ a.isLt
          have hb : b.val < 1 := T2.rank_zero ▸ b.isLt
          omega
        subst hab; simp
      rw [hone, mul_one]
      rfl
    | succ m ih =>
      intro x y
      change complexTTChainPrefix T.rank T.core (n1 + m)
          (fun j => x j.castSucc) (fun j => y j.castSucc) *
        T.core (n1 + m) (x (Fin.last (n1 + m))) (y (Fin.last (n1 + m))) = _
      rw [ih]
      have hcore : T.core (n1 + m) (x (Fin.last (n1 + m))) (y (Fin.last (n1 + m))) =
          matCast
            (by
              by_cases hm0 : m = 0
              · subst hm0; simp [T, ComplexTT.concat, T1.rank_last, T2.rank_zero]
              · have hgt : ¬ (n1 + m ≤ n1) := by omega
                simp [T, ComplexTT.concat, hgt])
            (by
              have hsub : n1 + m + 1 - n1 = m + 1 := by omega
              simp [T, ComplexTT.concat, hsub])
            (T2.core m (x (Fin.last (n1 + m))) (y (Fin.last (n1 + m)))) := by
        by_cases hm0 : m = 0
        · subst hm0
          simp [T, ComplexTT.concat]
        · have h1 : ¬ (n1 + m < n1) := by omega
          simp only [T, ComplexTT.concat, h1, hm0, add_eq_left, dite_false]
          exact matCast_core_congr T2.core (Nat.add_sub_cancel_left n1 m) _ _ _ _ _ _
      rw [hcore, Matrix.smul_mul, matCast_mul]
      have hL_eq :
          complexTTChainPrefix T1.rank T1.core n1
              (fun i => x (Fin.castAdd m i).castSucc) (fun i => y (Fin.castAdd m i).castSucc) =
            complexTTChainPrefix T1.rank T1.core n1
              (fun i => x (Fin.castAdd (m + 1) i)) (fun i => y (Fin.castAdd (m + 1) i)) := by
        rfl
      have hR_eq :
          complexTTChainPrefix T2.rank T2.core m
              (fun j => x (Fin.natAdd n1 j).castSucc) (fun j => y (Fin.natAdd n1 j).castSucc) *
            T2.core m (x (Fin.last (n1 + m))) (y (Fin.last (n1 + m))) =
            complexTTChainPrefix T2.rank T2.core (m + 1)
              (fun j => x (Fin.natAdd n1 j)) (fun j => y (Fin.natAdd n1 j)) := by
        simp only [complexTTChainPrefix]
        refine congrArg₂ (· * ·)
          (congrArg₂ (complexTTChainPrefix T2.rank T2.core m) ?_ ?_)
          (congrArg₂ (T2.core m) ?_ ?_)
        · funext j; congr 1
        · funext j; congr 1
        · congr 1
        · congr 1
      rw [hL_eq, hR_eq]
  ext r c
  change complexTTChainPrefix T.rank T.core (n1 + n2) (bitEquiv (n1 + n2) r) (bitEquiv (n1 + n2) c)
    ⟨0, by rw [T.rank_zero]; omega⟩ ⟨0, by rw [T.rank_last]; omega⟩ =
    kronOp T1.eval T2.eval r c
  rw [hprefix_right n2 (bitEquiv (n1 + n2) r) (bitEquiv (n1 + n2) c)]
  simp only [Matrix.smul_apply, smul_eq_mul, matCast_apply, kronOp_apply, ComplexTT.eval,
    Matrix.of_apply, splitBitsEquiv, Equiv.trans_apply, finBitsAddEquiv, Equiv.coe_fn_mk,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_symm_apply]
  rfl

/-- Appendix F, Lemma 3 (pp. 32–33, Eqs. (F51)–(F53)): tensor-product closure of `M_n(R, C)`.
Proved for all `0 ≤ C₁, C₂` (covering both `C₁, C₂ ∈ (0, 1)` and the `C₁ = C₂ = 1` case used
in Eq. (F62)). -/
theorem lemma_3_tt_tensor_product {n1 n2 R1 R2 : ℕ} {C1 C2 : ℝ}
    (hC1 : 0 ≤ C1)
    {ρ1 : Operator (2 ^ n1)} {ρ2 : Operator (2 ^ n2)}
    (h1 : InTTClass n1 R1 C1 ρ1) (h2 : InTTClass n2 R2 C2 ρ2) :
    InTTClass (n1 + n2) (max R1 R2) (C1 * C2) (kronOp ρ1 ρ2) := by
  rcases h1 with ⟨hd1, hf1, T1, hT1eval, hT1r⟩
  rcases h2 with ⟨hd2, hf2, T2, hT2eval, hT2r⟩
  refine ⟨isDensityOperator_kronOp hd1 hd2, ?_, T1.concat T2, ?_, ?_⟩
  · rw [frobNorm_kronOp]
    exact mul_le_mul hf1 hf2 (frobNorm_nonneg ρ2) hC1
  · rw [ComplexTT.concat_eval, hT1eval, hT2eval]
  · intro k hk
    change (if k ≤ n1 then T1.rank k else T2.rank (k - n1)) ≤ max R1 R2
    split_ifs with hkn
    · exact (hT1r k hkn).trans (le_max_left R1 R2)
    · exact (hT2r (k - n1) (by omega)).trans (le_max_right R1 R2)

/-- Appendix F, Lemma 4 Eq. (F54): for any `k ≤ m`, every `4^k × 4^(m - k)` unfolding matrix
`A_k` satisfies `rank(A_k) ≤ min(4^k, 4^(m - k)) ≤ 2^m`. -/
theorem lemma_4_unfolding_rank_bound {m k : ℕ} (hk : k ≤ m)
    (A : Matrix (Fin (4 ^ k)) (Fin (4 ^ (m - k))) ℂ) :
    A.rank ≤ min (4 ^ k) (4 ^ (m - k)) ∧ min (4 ^ k) (4 ^ (m - k)) ≤ 2 ^ m := by
  refine ⟨le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width), ?_⟩
  by_cases hhalf : 2 * k ≤ m
  · exact (min_le_left _ _).trans (by
      calc
        4 ^ k = (2 ^ 2) ^ k := by norm_num
        _ = 2 ^ (2 * k) := by rw [← pow_mul]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hhalf)
  · exact (min_le_right _ _).trans (by
      calc
        4 ^ (m - k) = (2 ^ 2) ^ (m - k) := by norm_num
        _ = 2 ^ (2 * (m - k)) := by rw [← pow_mul]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Canonical bijection `Fin (4 ^ t) ≃ (Fin t → Fin 2) × (Fin t → Fin 2)` used in the constructive
proof of Lemma 4. -/
def pairBitsEquiv (t : ℕ) : Fin (4 ^ t) ≃ (Fin t → Fin 2) × (Fin t → Fin 2) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun]
    rw [← mul_pow]
    norm_num)

/-- Constructive universal tensor-train representation of an arbitrary `m`-qubit operator
`ρ : Operator (2 ^ m)` (`m ≥ 1`) with bond ranks `r_k = min(4^k, 4^(m - k)) ≤ 2^m`. -/
def ComplexTT.ofOperator {m : ℕ} (hm : 1 ≤ m) (ρ : Operator (2 ^ m)) : ComplexTT m :=
  let mid : ℕ := m / 2
  let r : ℕ → ℕ := fun k => if k ≤ mid then 4 ^ k else if k ≤ m then 4 ^ (m - k) else 1
  { rank := r
    rank_zero := by simp [r]
    rank_last := by
      have hmid_lt : mid < m := Nat.div_lt_self (by omega) (by norm_num)
      have hnot : ¬ (m ≤ mid) := by omega
      simp [r, hnot]
    core := fun k a b =>
      if hk : k < mid then
        matCast (by simp [r, show k ≤ mid by omega])
          (by simp [r, show k + 1 ≤ mid by omega])
          (Matrix.of fun (α : Fin (4 ^ k)) (β : Fin (4 ^ (k + 1))) =>
            let pα := pairBitsEquiv k α
            let pβ := pairBitsEquiv (k + 1) β
            if (∀ j : Fin k, pβ.1 j.castSucc = pα.1 j ∧ pβ.2 j.castSucc = pα.2 j) ∧
                pβ.1 (Fin.last k) = a ∧ pβ.2 (Fin.last k) = b then 1 else 0)
      else if hk' : k = mid then
        matCast (by subst hk'; simp [r])
          (by
            subst hk'
            have hmid_lt : mid < m := Nat.div_lt_self (by omega) (by norm_num)
            have hnot : ¬ (mid + 1 ≤ mid) := by omega
            have hle : mid + 1 ≤ m := by omega
            simp [r, hnot, hle])
          (Matrix.of fun (α : Fin (4 ^ mid)) (β : Fin (4 ^ (m - (mid + 1)))) =>
            let pα := pairBitsEquiv mid α
            let pβ := pairBitsEquiv (m - (mid + 1)) β
            let x : Fin m → Fin 2 := fun j =>
              if hj1 : j.val < mid then pα.1 ⟨j.val, hj1⟩
              else if hj2 : j.val = mid then a
              else pβ.1 ⟨j.val - (mid + 1), by omega⟩
            let y : Fin m → Fin 2 := fun j =>
              if hj1 : j.val < mid then pα.2 ⟨j.val, hj1⟩
              else if hj2 : j.val = mid then b
              else pβ.2 ⟨j.val - (mid + 1), by omega⟩
            ρ ((bitEquiv m).symm x) ((bitEquiv m).symm y))
      else if hk'' : k < m then
        matCast (by simp [r, show ¬ (k ≤ mid) by omega, show k ≤ m by omega])
          (by simp [r, show ¬ (k + 1 ≤ mid) by omega, show k + 1 ≤ m by omega])
          (Matrix.of fun (α : Fin (4 ^ (m - k))) (β : Fin (4 ^ (m - (k + 1)))) =>
            let pα := pairBitsEquiv (m - k) α
            let pβ := pairBitsEquiv (m - (k + 1)) β
            if pα.1 ⟨0, by omega⟩ = a ∧ pα.2 ⟨0, by omega⟩ = b ∧
                (∀ j : Fin (m - (k + 1)),
                  pα.1 ⟨j.val + 1, by omega⟩ = pβ.1 j ∧ pα.2 ⟨j.val + 1, by omega⟩ = pβ.2 j)
            then 1 else 0)
      else 0 }

theorem ComplexTT.ofOperator_rank_le {m : ℕ} (hm : 1 ≤ m) (ρ : Operator (2 ^ m))
    (k : ℕ) (hk : k ≤ m) : (ComplexTT.ofOperator hm ρ).rank k ≤ 2 ^ m := by
  dsimp only [ComplexTT.ofOperator]
  split_ifs with h1
  · calc
      4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc
      4 ^ (m - k) = 2 ^ (2 * (m - k)) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem ComplexTT.ofOperator_eval {m : ℕ} (hm : 1 ≤ m) (ρ : Operator (2 ^ m)) :
    (ComplexTT.ofOperator hm ρ).eval = ρ := by
  let T := ComplexTT.ofOperator hm ρ
  let mid : ℕ := m / 2
  have hmid_lt : mid < m := Nat.div_lt_self (by omega) (by norm_num)
  have hrank_le : ∀ t : ℕ, t ≤ mid → T.rank t = 4 ^ t := fun t ht => by
    change (if t ≤ m / 2 then 4 ^ t else if t ≤ m then 4 ^ (m - t) else 1) = 4 ^ t
    have ht' : t ≤ m / 2 := ht
    simp only [ht', ite_true]
  have hrank_gt : ∀ t : ℕ, mid < t → t ≤ m → T.rank t = 4 ^ (m - t) := fun t ht1 ht2 => by
    change (if t ≤ m / 2 then 4 ^ t else if t ≤ m then 4 ^ (m - t) else 1) = 4 ^ (m - t)
    have hnot : ¬ (t ≤ m / 2) := by omega
    simp only [hnot, ht2, ite_false, ite_true]
  have hleft : ∀ (t : ℕ) (ht : t ≤ mid) (x y : Fin t → Fin 2)
      (β : Fin (T.rank t)),
      complexTTChainPrefix T.rank T.core t x y ⟨0, by rw [T.rank_zero]; omega⟩ β =
        if pairBitsEquiv t (β.cast (hrank_le t ht)) = (x, y) then 1 else 0 := by
    intro t
    induction t with
    | zero =>
      intro ht x y β
      have hβ : β = ⟨0, by rw [T.rank_zero]; omega⟩ := by
        ext
        dsimp only
        have hlt : β.val < 1 := T.rank_zero ▸ β.isLt
        omega
      subst hβ
      have hpair : pairBitsEquiv 0 (Fin.cast (hrank_le 0 ht) ⟨0, by rw [T.rank_zero]; omega⟩) = (x, y) := by
        ext i <;> exact Fin.elim0 i
      simp only [complexTTChainPrefix, Matrix.one_apply_eq, hpair, ite_true]
    | succ t ih =>
      intro ht x y β
      simp only [complexTTChainPrefix, Matrix.mul_apply]
      have htl : t ≤ mid := by omega
      have htk : t < mid := by omega
      have hr_t : T.rank t = 4 ^ t := hrank_le t htl
      have hr_ts : T.rank (t + 1) = 4 ^ (t + 1) := hrank_le (t + 1) ht
      let xprev : Fin t → Fin 2 := fun j => x j.castSucc
      let yprev : Fin t → Fin 2 := fun j => y j.castSucc
      let α0 : Fin (T.rank t) := ((pairBitsEquiv t).symm (xprev, yprev)).cast hr_t.symm
      rw [Finset.sum_eq_single α0]
      · rw [ih htl xprev yprev α0]
        have hα0_eq : pairBitsEquiv t (α0.cast hr_t) = (xprev, yprev) := by simp [α0]
        simp only [hα0_eq, ite_true, one_mul]
        have hcore :
            T.core t (x (Fin.last t)) (y (Fin.last t)) α0 β =
              if (∀ j : Fin t,
                    (pairBitsEquiv (t + 1) (β.cast hr_ts)).1 j.castSucc = xprev j ∧
                    (pairBitsEquiv (t + 1) (β.cast hr_ts)).2 j.castSucc = yprev j) ∧
                  (pairBitsEquiv (t + 1) (β.cast hr_ts)).1 (Fin.last t) = x (Fin.last t) ∧
                  (pairBitsEquiv (t + 1) (β.cast hr_ts)).2 (Fin.last t) = y (Fin.last t)
              then 1 else 0 := by
          have htk' : t < m / 2 := htk
          dsimp only [T, ComplexTT.ofOperator]
          simp only [htk', dite_true]
          change (if (∀ j : Fin t,
              (pairBitsEquiv (t + 1) (β.cast hr_ts)).1 j.castSucc = (pairBitsEquiv t (α0.cast hr_t)).1 j ∧
              (pairBitsEquiv (t + 1) (β.cast hr_ts)).2 j.castSucc = (pairBitsEquiv t (α0.cast hr_t)).2 j) ∧
            (pairBitsEquiv (t + 1) (β.cast hr_ts)).1 (Fin.last t) = x (Fin.last t) ∧
            (pairBitsEquiv (t + 1) (β.cast hr_ts)).2 (Fin.last t) = y (Fin.last t) then 1 else 0) = _
          rw [hα0_eq]
          rfl
        rw [hcore]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · apply Prod.ext
          · funext j; exact Fin.lastCases h.2.1 (fun k => (h.1 k).1) j
          · funext j; exact Fin.lastCases h.2.2 (fun k => (h.1 k).2) j
        · rw [h]
          exact ⟨fun j => ⟨rfl, rfl⟩, rfl, rfl⟩
      · intro α _ hne
        rw [ih htl xprev yprev α]
        have hne' : pairBitsEquiv t (α.cast hr_t) ≠ (xprev, yprev) := by
          intro heq
          apply hne
          have h1 : α.cast hr_t = (pairBitsEquiv t).symm (xprev, yprev) :=
            (pairBitsEquiv t).injective (by simpa using heq)
          ext; simpa [α0] using congrArg Fin.val h1
        simp only [hne', ite_false, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hright : ∀ (t : ℕ) (ht1 : mid + 1 ≤ t) (ht2 : t ≤ m)
      (x y : Fin t → Fin 2) (β : Fin (T.rank t)),
      complexTTChainPrefix T.rank T.core t x y ⟨0, by rw [T.rank_zero]; omega⟩ β =
        let pβ := pairBitsEquiv (m - t) (β.cast (hrank_gt t (by omega) ht2))
        let xfull : Fin m → Fin 2 := fun j =>
          if hj : j.val < t then x ⟨j.val, hj⟩ else pβ.1 ⟨j.val - t, by omega⟩
        let yfull : Fin m → Fin 2 := fun j =>
          if hj : j.val < t then y ⟨j.val, hj⟩ else pβ.2 ⟨j.val - t, by omega⟩
        ρ ((bitEquiv m).symm xfull) ((bitEquiv m).symm yfull) := by
    intro t
    induction t with
    | zero => intro ht1; omega
    | succ t ih =>
      intro ht1 ht2 x y β
      simp only [complexTTChainPrefix, Matrix.mul_apply]
      by_cases htmid : t = mid
      · subst htmid
        have hr_mid : T.rank mid = 4 ^ mid := hrank_le mid le_rfl
        have hr_ms : T.rank (mid + 1) = 4 ^ (m - (mid + 1)) := hrank_gt (mid + 1) (by omega) ht2
        let xprev : Fin mid → Fin 2 := fun j => x j.castSucc
        let yprev : Fin mid → Fin 2 := fun j => y j.castSucc
        let α0 : Fin (T.rank mid) := ((pairBitsEquiv mid).symm (xprev, yprev)).cast hr_mid.symm
        rw [Finset.sum_eq_single α0]
        · rw [hleft mid le_rfl xprev yprev α0]
          have hα0_eq : pairBitsEquiv mid (α0.cast hr_mid) = (xprev, yprev) := by simp [α0]
          simp only [hα0_eq, ite_true, one_mul]
          have hcore :
              T.core mid (x (Fin.last mid)) (y (Fin.last mid)) α0 β =
                let pβ := pairBitsEquiv (m - (mid + 1)) (β.cast hr_ms)
                let xfull : Fin m → Fin 2 := fun j =>
                  if hj1 : j.val < mid then xprev ⟨j.val, hj1⟩
                  else if hj2 : j.val = mid then x (Fin.last mid)
                  else pβ.1 ⟨j.val - (mid + 1), by omega⟩
                let yfull : Fin m → Fin 2 := fun j =>
                  if hj1 : j.val < mid then yprev ⟨j.val, hj1⟩
                  else if hj2 : j.val = mid then y (Fin.last mid)
                  else pβ.2 ⟨j.val - (mid + 1), by omega⟩
                ρ ((bitEquiv m).symm xfull) ((bitEquiv m).symm yfull) := by
            dsimp only [T, ComplexTT.ofOperator]
            simp only [mid, lt_irrefl, dite_false, dite_true]
            change ρ ((bitEquiv m).symm fun j =>
                if hj1 : j.val < mid then (pairBitsEquiv mid (α0.cast hr_mid)).1 ⟨j.val, hj1⟩
                else if hj2 : j.val = mid then x (Fin.last mid)
                else (pairBitsEquiv (m - (mid + 1)) (β.cast hr_ms)).1 ⟨j.val - (mid + 1), by omega⟩)
              ((bitEquiv m).symm fun j =>
                if hj1 : j.val < mid then (pairBitsEquiv mid (α0.cast hr_mid)).2 ⟨j.val, hj1⟩
                else if hj2 : j.val = mid then y (Fin.last mid)
                else (pairBitsEquiv (m - (mid + 1)) (β.cast hr_ms)).2 ⟨j.val - (mid + 1), by omega⟩) = _
            rw [hα0_eq]
            rfl
          rw [hcore]
          dsimp only
          have hx_eq :
              (fun j : Fin m =>
                if hj1 : j.val < mid then xprev ⟨j.val, hj1⟩
                else if hj2 : j.val = mid then x (Fin.last mid)
                else (pairBitsEquiv (m - (mid + 1)) (β.cast hr_ms)).1 ⟨j.val - (mid + 1), by omega⟩) =
              (fun j : Fin m =>
                if hj : j.val < mid + 1 then x ⟨j.val, hj⟩
                else (pairBitsEquiv (m - (mid + 1)) (β.cast hr_ms)).1 ⟨j.val - (mid + 1), by omega⟩) := by
            funext j
            split_ifs <;> try omega
            · rfl
            · congr 1; ext; simp only [Fin.val_last]; omega
          have hy_eq :
              (fun j : Fin m =>
                if hj1 : j.val < mid then yprev ⟨j.val, hj1⟩
                else if hj2 : j.val = mid then y (Fin.last mid)
                else (pairBitsEquiv (m - (mid + 1)) (β.cast hr_ms)).2 ⟨j.val - (mid + 1), by omega⟩) =
              (fun j : Fin m =>
                if hj : j.val < mid + 1 then y ⟨j.val, hj⟩
                else (pairBitsEquiv (m - (mid + 1)) (β.cast hr_ms)).2 ⟨j.val - (mid + 1), by omega⟩) := by
            funext j
            split_ifs <;> try omega
            · rfl
            · congr 1; ext; simp only [Fin.val_last]; omega
          rw [hx_eq, hy_eq]
        · intro α _ hne
          rw [hleft mid le_rfl xprev yprev α]
          have hne' : pairBitsEquiv mid (α.cast hr_mid) ≠ (xprev, yprev) := by
            intro heq
            apply hne
            have h1 : α.cast hr_mid = (pairBitsEquiv mid).symm (xprev, yprev) :=
              (pairBitsEquiv mid).injective (by simpa using heq)
            ext; simpa [α0] using congrArg Fin.val h1
          simp only [hne', ite_false, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have ht_ge : mid + 1 ≤ t := by omega
        have ht_lt : t < m := by omega
        have hr_t : T.rank t = 4 ^ (m - t) := hrank_gt t (by omega) (by omega)
        have hr_ts : T.rank (t + 1) = 4 ^ (m - (t + 1)) := hrank_gt (t + 1) (by omega) ht2
        let pβ := pairBitsEquiv (m - (t + 1)) (β.cast hr_ts)
        let α_x : Fin (m - t) → Fin 2 := fun j =>
          if hj : j.val = 0 then x (Fin.last t) else pβ.1 ⟨j.val - 1, by omega⟩
        let α_y : Fin (m - t) → Fin 2 := fun j =>
          if hj : j.val = 0 then y (Fin.last t) else pβ.2 ⟨j.val - 1, by omega⟩
        let α0 : Fin (T.rank t) := ((pairBitsEquiv (m - t)).symm (α_x, α_y)).cast hr_t.symm
        rw [Finset.sum_eq_single α0]
        · have hα0_eq : pairBitsEquiv (m - t) (α0.cast hr_t) = (α_x, α_y) := by simp [α0]
          have hcore1 : T.core t (x (Fin.last t)) (y (Fin.last t)) α0 β = 1 := by
            have hnt1 : ¬ (t < m / 2) := by omega
            have hnt2 : t ≠ m / 2 := htmid
            dsimp only [T, ComplexTT.ofOperator]
            simp only [hnt1, hnt2, ht_lt, dite_false, dite_true]
            change (if (pairBitsEquiv (m - t) (α0.cast hr_t)).1 ⟨0, by omega⟩ = x (Fin.last t) ∧
                (pairBitsEquiv (m - t) (α0.cast hr_t)).2 ⟨0, by omega⟩ = y (Fin.last t) ∧
                (∀ j : Fin (m - (t + 1)),
                  (pairBitsEquiv (m - t) (α0.cast hr_t)).1 ⟨j.val + 1, by omega⟩ = pβ.1 j ∧
                  (pairBitsEquiv (m - t) (α0.cast hr_t)).2 ⟨j.val + 1, by omega⟩ = pβ.2 j)
                then 1 else 0) = 1
            rw [hα0_eq]
            have hcond : α_x ⟨0, by omega⟩ = x (Fin.last t) ∧ α_y ⟨0, by omega⟩ = y (Fin.last t) ∧
                (∀ j : Fin (m - (t + 1)),
                  α_x ⟨j.val + 1, by omega⟩ = pβ.1 j ∧ α_y ⟨j.val + 1, by omega⟩ = pβ.2 j) :=
              ⟨by simp [α_x], by simp [α_y], fun j => by simp [α_x, α_y]⟩
            simp [hcond]
          rw [hcore1, mul_one, ih ht_ge (by omega)]
          dsimp only
          rw [hα0_eq]
          have hx_eq :
              (fun j : Fin m =>
                if hj : j.val < t then x (⟨j.val, hj⟩ : Fin t).castSucc
                else α_x ⟨j.val - t, by omega⟩) =
              (fun j : Fin m =>
                if hj : j.val < t + 1 then x ⟨j.val, hj⟩
                else pβ.1 ⟨j.val - (t + 1), by omega⟩) := by
            funext j
            dsimp only [α_x]
            split_ifs <;> try omega
            · rfl
            · congr 1; ext; simp only [Fin.val_last]; omega
            · congr 1
          have hy_eq :
              (fun j : Fin m =>
                if hj : j.val < t then y (⟨j.val, hj⟩ : Fin t).castSucc
                else α_y ⟨j.val - t, by omega⟩) =
              (fun j : Fin m =>
                if hj : j.val < t + 1 then y ⟨j.val, hj⟩
                else pβ.2 ⟨j.val - (t + 1), by omega⟩) := by
            funext j
            dsimp only [α_y]
            split_ifs <;> try omega
            · rfl
            · congr 1; ext; simp only [Fin.val_last]; omega
            · congr 1
          rw [hx_eq, hy_eq]
        · intro α _ hne
          have hcore0 : T.core t (x (Fin.last t)) (y (Fin.last t)) α β = 0 := by
            have hnt1 : ¬ (t < m / 2) := by omega
            have hnt2 : t ≠ m / 2 := htmid
            dsimp only [T, ComplexTT.ofOperator]
            simp only [hnt1, hnt2, ht_lt, dite_false, dite_true]
            change (if (pairBitsEquiv (m - t) (α.cast hr_t)).1 ⟨0, by omega⟩ = x (Fin.last t) ∧
                (pairBitsEquiv (m - t) (α.cast hr_t)).2 ⟨0, by omega⟩ = y (Fin.last t) ∧
                (∀ j : Fin (m - (t + 1)),
                  (pairBitsEquiv (m - t) (α.cast hr_t)).1 ⟨j.val + 1, by omega⟩ = pβ.1 j ∧
                  (pairBitsEquiv (m - t) (α.cast hr_t)).2 ⟨j.val + 1, by omega⟩ = pβ.2 j)
                then 1 else 0) = 0
            refine ite_eq_right fun hcond => False.elim (hne ?_)
            have hpeq : pairBitsEquiv (m - t) (α.cast hr_t) = (α_x, α_y) := by
              apply Prod.ext
              · funext j
                by_cases hj0 : j.val = 0
                · have hj : j = ⟨0, by omega⟩ := by ext; exact hj0
                  rw [hj]; simpa [α_x] using hcond.1
                · have hj : j = ⟨(j.val - 1) + 1, by omega⟩ := by ext; simp; omega
                  rw [hj]; simpa [α_x, hj0, pβ] using (hcond.2.2 ⟨j.val - 1, by omega⟩).1
              · funext j
                by_cases hj0 : j.val = 0
                · have hj : j = ⟨0, by omega⟩ := by ext; exact hj0
                  rw [hj]; simpa [α_y] using hcond.2.1
                · have hj : j = ⟨(j.val - 1) + 1, by omega⟩ := by ext; simp; omega
                  rw [hj]; simpa [α_y, hj0, pβ] using (hcond.2.2 ⟨j.val - 1, by omega⟩).2
            have hinv : α.cast hr_t = (pairBitsEquiv (m - t)).symm (α_x, α_y) :=
              (pairBitsEquiv (m - t)).injective (by simpa using hpeq)
            ext; simpa [α0] using congrArg Fin.val hinv
          rw [hcore0, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
  ext r c
  change complexTTChainPrefix T.rank T.core m (bitEquiv m r) (bitEquiv m c)
    ⟨0, by rw [T.rank_zero]; omega⟩ ⟨0, by rw [T.rank_last]; omega⟩ = ρ r c
  rw [hright m (by omega) le_rfl (bitEquiv m r) (bitEquiv m c)]
  dsimp only
  refine congrArg₂ ρ ?_ ?_
  · exact Eq.trans (congrArg ((bitEquiv m).symm) (by funext j; simp [j.isLt]))
      (Equiv.symm_apply_apply _ r)
  · exact Eq.trans (congrArg ((bitEquiv m).symm) (by funext j; simp [j.isLt]))
      (Equiv.symm_apply_apply _ c)

/-- Appendix F, Lemma 4 (p. 34): every `m`-qubit density matrix (`m ≥ 1`) belongs to
`M_m(2^m, ‖ρ‖_F)`. -/
theorem lemma_4_tt_universal_rank_bound {m : ℕ} (hm : 1 ≤ m) {ρ : Operator (2 ^ m)}
    (hρ : IsDensityOperator ρ) :
    InTTClass m (2 ^ m) (frobNorm ρ) ρ :=
  ⟨hρ, le_rfl, ComplexTT.ofOperator hm ρ, ComplexTT.ofOperator_eval hm ρ,
    ComplexTT.ofOperator_rank_le hm ρ⟩

/-- `n`-qubit tensor-product operator `v_0 ⊗ v_1 ⊗ ⋯ ⊗ v_{n-1} ∈ Operator (2 ^ n)` aligned with
`bitEquiv`. -/
def productDensity (n : ℕ) (v : Fin n → Operator 2) : Operator (2 ^ n) :=
  Matrix.of fun r c => ∏ ℓ : Fin n, v ℓ (bitEquiv n r ℓ) (bitEquiv n c ℓ)

theorem hsInner_productDensity {n : ℕ} (u v : Fin n → Operator 2) :
    hsInner (productDensity n u) (productDensity n v) = ∏ ℓ : Fin n, hsInner (u ℓ) (v ℓ) := by
  rw [hsInner_eq_sum]
  have h1 :
      (∑ r : Fin (2 ^ n), ∑ c : Fin (2 ^ n),
          star (productDensity n u r c) * productDensity n v r c) =
      ∑ br : Fin n → Fin 2, ∑ bc : Fin n → Fin 2,
        ∏ ℓ : Fin n, star (u ℓ (br ℓ) (bc ℓ)) * v ℓ (br ℓ) (bc ℓ) := by
    refine Fintype.sum_equiv (bitEquiv n) _ _ fun r => ?_
    refine Fintype.sum_equiv (bitEquiv n) _ _ fun c => ?_
    simp only [productDensity, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [h1]
  have h2 :
      (∑ br : Fin n → Fin 2, ∑ bc : Fin n → Fin 2,
        ∏ ℓ : Fin n, star (u ℓ (br ℓ) (bc ℓ)) * v ℓ (br ℓ) (bc ℓ)) =
      ∏ ℓ : Fin n, ∑ p : Fin 2 × Fin 2, star (u ℓ p.1 p.2) * v ℓ p.1 p.2 := by
    rw [Fintype.prod_sum]
    let e : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm
    rw [← Fintype.sum_prod_type (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
      ∏ ℓ : Fin n, star (u ℓ (p.1 ℓ) (p.2 ℓ)) * v ℓ (p.1 ℓ) (p.2 ℓ))]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [h2]
  apply Finset.prod_congr rfl
  intro ℓ _
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← hsInner_eq_sum]

theorem productDensity_one_eq_submatrix (σ : Operator 2) :
    productDensity 1 (fun _ => σ) =
      σ.submatrix (fun i : Fin (2 ^ 1) => bitEquiv 1 i 0) (fun i : Fin (2 ^ 1) => bitEquiv 1 i 0) := by
  ext r c
  simp [productDensity]

theorem productDensity_one_inTTClass {σ : Operator 2} {R : ℕ} (hR : 2 ≤ R)
    (hσ : IsDensityOperator σ) (hf : frobNorm σ ≤ 1) :
    InTTClass 1 R 1 (productDensity 1 (fun _ => σ)) := by
  let e1 : Fin (2 ^ 1) ≃ Fin 2 := (bitEquiv 1).trans (Equiv.funUnique (Fin 1) (Fin 2))
  have hsub : productDensity 1 (fun _ => σ) = σ.submatrix e1 e1 := productDensity_one_eq_submatrix σ
  have hdens : IsDensityOperator (productDensity 1 (fun _ => σ)) := by
    rw [hsub]
    refine ⟨hσ.1.submatrix e1, ?_⟩
    unfold Matrix.trace Matrix.diag
    have hsum : (∑ i : Fin (2 ^ 1), σ (e1 i) (e1 i)) = ∑ j : Fin 2, σ j j :=
      Fintype.sum_equiv e1 _ _ fun _ => rfl
    exact hsum.trans hσ.2
  have hfrob : frobNorm (productDensity 1 (fun _ => σ)) = frobNorm σ := by
    unfold frobNorm frobNormSq
    rw [hsInner_productDensity]
    simp
  have hL4 := lemma_4_tt_universal_rank_bound (m := 1) le_rfl hdens
  rcases hL4 with ⟨hd, _, T, hTe, hTr⟩
  exact ⟨hd, by linarith [hfrob], T, hTe, fun k hk => (hTr k hk).trans (by omega)⟩

theorem productDensity_succ (n : ℕ) (v : Fin (n + 1) → Operator 2) :
    productDensity (n + 1) v =
      kronOp (productDensity n (fun i => v i.castSucc)) (productDensity 1 (fun _ => v (Fin.last n))) := by
  ext r c
  simp only [productDensity, kronOp_apply, Matrix.of_apply, splitBitsEquiv, Equiv.trans_apply,
    finBitsAddEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.apply_symm_apply, Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
  rfl

/-- Membership of arbitrary `n`-qubit product density matrices in `M_n(R, 1)` for `n ≥ 1`, `R ≥ 2`
(Appendix F Eqs. (F61)–(F62) via Lemmas 3 and 4). -/
theorem productDensity_inTTClass {n R : ℕ} (hn : 1 ≤ n) (hR : 2 ≤ R)
    (v : Fin n → Operator 2) (hd : ∀ ℓ, IsDensityOperator (v ℓ)) (hf : ∀ ℓ, frobNorm (v ℓ) ≤ 1) :
    InTTClass n R 1 (productDensity n v) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hv : v = fun _ => v 0 := by funext ℓ; fin_cases ℓ; rfl
      rw [hv]
      exact productDensity_one_inTTClass hR (hd 0) (hf 0)
    | succ k =>
      rw [productDensity_succ]
      have hleft := ih (by omega) (fun i => v i.castSucc) (fun i => hd i.castSucc) (fun i => hf i.castSucc)
      have hright := productDensity_one_inTTClass hR (hd (Fin.last (k + 1))) (hf (Fin.last (k + 1)))
      have hprod := lemma_3_tt_tensor_product zero_le_one hleft hright
      simpa using hprod

/-! ### Part 2: Theorem 8 — Varshamov–Gilbert Lemma (Appendix F, Eq. (F57)) -/

/-- Hamming (`ℓ₁`) distance between two binary strings in `{0, 1}^D`. -/
def bitHammingDist {D : ℕ} (x y : Fin D → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin D => x i ≠ y i).card

theorem bitHammingDist_self {D : ℕ} (x : Fin D → Bool) : bitHammingDist x x = 0 := by
  simp [bitHammingDist]

theorem bitHammingDist_comm {D : ℕ} (x y : Fin D → Bool) :
    bitHammingDist x y = bitHammingDist y x := by
  unfold bitHammingDist
  congr 1; ext i; simp [ne_comm]

theorem card_hammingSphere_eq_choose {D : ℕ} (c : Fin D → Bool) (k : ℕ) :
    (Finset.univ.filter fun y : Fin D → Bool => bitHammingDist c y = k).card = Nat.choose D k := by
  have hcard : Nat.choose D k = (Finset.powersetCard k (Finset.univ : Finset (Fin D))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_nbij'
    (fun y => Finset.univ.filter fun i : Fin D => c i ≠ y i)
    (fun s i => if i ∈ s then !(c i) else c i) ?_ ?_ ?_ ?_
  · intro y hy
    have hy' : bitHammingDist c y = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy'⟩)
  · intro s hs
    have hs' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    unfold bitHammingDist
    have hfilt : (Finset.univ.filter fun i : Fin D => c i ≠ if i ∈ s then !(c i) else c i) = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [hfilt, hs'.2]
  · intro y _
    funext i
    by_cases h : c i ≠ y i
    · have : y i = !(c i) := by cases hc : c i <;> cases hy : y i <;> simp_all
      simp [this]
    · push Not at h
      simp [h]
  · intro s _
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

theorem card_hammingBall_eq_sum_choose {D : ℕ} (c : Fin D → Bool) (m : ℕ) :
    (Finset.univ.filter fun y : Fin D → Bool => bitHammingDist c y < m).card =
      ∑ k ∈ Finset.range m, Nat.choose D k := by
  have hpart :
      (Finset.univ.filter fun y : Fin D → Bool => bitHammingDist c y < m) =
        (Finset.range m).biUnion (fun k => Finset.univ.filter fun y : Fin D → Bool => bitHammingDist c y = k) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h => ⟨bitHammingDist c y, h, rfl⟩, fun ⟨k, hk, heq⟩ => heq ▸ hk⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ => card_hammingSphere_eq_choose c k
  · intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    exact hne (hy1.symm.trans hy2)

/-- Weighted binomial bound for Varshamov–Gilbert: for `m ≥ 1`,
`∑_{k < m} C(8 m, k) < 2^(7 m)`. -/
theorem sum_choose_lt_two_pow_seven_mul {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, Nat.choose (8 * m) k < 2 ^ (7 * m) := by
  have h1 :
      3 ^ (7 * m + 1) * ∑ k ∈ Finset.range m, Nat.choose (8 * m) k ≤ 4 ^ (8 * m) := by
    rw [Finset.mul_sum]
    have hsub : Finset.range m ⊆ Finset.range (8 * m + 1) :=
      Finset.range_mono (by omega)
    calc
      ∑ k ∈ Finset.range m, 3 ^ (7 * m + 1) * Nat.choose (8 * m) k
          ≤ ∑ k ∈ Finset.range m, 1 ^ k * 3 ^ (8 * m - k) * Nat.choose (8 * m) k := by
        apply Finset.sum_le_sum
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [one_pow, one_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ ∑ k ∈ Finset.range (8 * m + 1), 1 ^ k * 3 ^ (8 * m - k) * Nat.choose (8 * m) k :=
        Finset.sum_le_sum_of_subset hsub
      _ = (1 + 3) ^ (8 * m) := (add_pow 1 3 (8 * m)).symm
      _ = 4 ^ (8 * m) := by norm_num
  have h2 : 4 ^ (8 * m) < 3 ^ (7 * m + 1) * 2 ^ (7 * m) := by
    have hbase : (4 ^ 8 : ℕ) < (3 ^ 7 * 2 ^ 7 : ℕ) := by norm_num
    have hpow : (4 ^ 8) ^ m < (3 ^ 7 * 2 ^ 7) ^ m := Nat.pow_lt_pow_left hbase (by omega)
    have hL : (4 ^ 8) ^ m = 4 ^ (8 * m) := by rw [← pow_mul]
    have hR : (3 ^ 7 * 2 ^ 7) ^ m = 3 ^ (7 * m) * 2 ^ (7 * m) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hL, hR] at hpow
    have h3 : 3 ^ (7 * m) * 2 ^ (7 * m) ≤ 3 ^ (7 * m + 1) * 2 ^ (7 * m) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num))
    exact lt_of_lt_of_le hpow h3
  have hstrict : 3 ^ (7 * m + 1) * ∑ k ∈ Finset.range m, Nat.choose (8 * m) k <
      3 ^ (7 * m + 1) * 2 ^ (7 * m) := lt_of_le_of_lt h1 h2
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- Appendix F, Theorem 8 (Varshamov–Gilbert Lemma, p. 34, Eq. (F57)):
for every `D = 8 m` with `m ≥ 1`, there exists a packing `τ : Fin (2^m + 1) → (Fin D → Bool)`
with `τ 0 = 0` and pairwise Hamming distance `bitHammingDist (τ j) (τ k) ≥ D / 8 = m` for `j ≠ k`. -/
theorem theorem_8_varshamov_gilbert {m : ℕ} (hm : 1 ≤ m) :
    ∃ τ : Fin (2 ^ m + 1) → (Fin (8 * m) → Bool),
      τ 0 = (fun _ => false) ∧
      ∀ j k : Fin (2 ^ m + 1), j ≠ k → m ≤ bitHammingDist (τ j) (τ k) := by
  have hball_lt : ∀ c : Fin (8 * m) → Bool,
      (Finset.univ.filter fun y : Fin (8 * m) → Bool => bitHammingDist c y < m).card < 2 ^ (7 * m) := by
    intro c
    rw [card_hammingBall_eq_sum_choose]
    exact sum_choose_lt_two_pow_seven_mul hm
  have hbuild : ∀ (t : ℕ) (ht1 : 1 ≤ t), t ≤ 2 ^ m + 1 →
      ∃ τ : Fin t → (Fin (8 * m) → Bool),
        τ ⟨0, by omega⟩ = (fun _ => false) ∧
        ∀ j k : Fin t, j ≠ k → m ≤ bitHammingDist (τ j) (τ k) := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro _ htle
      cases t with
      | zero =>
        refine ⟨fun _ => fun _ => false, rfl, fun j k hne => ?_⟩
        exact (hne (Fin.ext (by omega))).elim
      | succ s =>
        obtain ⟨τ, hτ0, hτsep⟩ := ih (by omega) (by omega)
        let bad : Finset (Fin (8 * m) → Bool) :=
          (Finset.univ : Finset (Fin (s + 1))).biUnion fun i =>
            Finset.univ.filter fun y : Fin (8 * m) → Bool => bitHammingDist (τ i) y < m
        have hbad_lt : bad.card < (Finset.univ : Finset (Fin (8 * m) → Bool)).card := by
          have hcard_univ : (Finset.univ : Finset (Fin (8 * m) → Bool)).card = 2 ^ (8 * m) := by
            simp
          rw [hcard_univ]
          have h1 : bad.card ≤ ∑ i : Fin (s + 1),
              (Finset.univ.filter fun y : Fin (8 * m) → Bool => bitHammingDist (τ i) y < m).card :=
            Finset.card_biUnion_le
          have h2 : (∑ i : Fin (s + 1),
              (Finset.univ.filter fun y : Fin (8 * m) → Bool => bitHammingDist (τ i) y < m).card) <
              ∑ _i : Fin (s + 1), 2 ^ (7 * m) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hball_lt (τ i)
          have h3 : ∑ _i : Fin (s + 1), 2 ^ (7 * m) = (s + 1) * 2 ^ (7 * m) := by simp
          have h4 : (s + 1) * 2 ^ (7 * m) ≤ 2 ^ m * 2 ^ (7 * m) :=
            Nat.mul_le_mul_right _ (by omega)
          have h5 : 2 ^ m * 2 ^ (7 * m) = 2 ^ (8 * m) := by
            rw [← pow_add]; congr 1; omega
          omega
        have hex : ∃ y : Fin (8 * m) → Bool, y ∉ bad := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin (8 * m) → Bool)) ⊆ bad := fun y _ => hall y
          have hle := Finset.card_le_card hsub
          omega
        obtain ⟨ynew, hynew⟩ := hex
        have hysep : ∀ i : Fin (s + 1), m ≤ bitHammingDist (τ i) ynew := by
          intro i
          by_contra hlt
          push Not at hlt
          apply hynew
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        let τ' : Fin (s + 2) → (Fin (8 * m) → Bool) := Fin.snoc τ ynew
        refine ⟨τ', ?_, ?_⟩
        · have h0 : (⟨0, by omega⟩ : Fin (s + 2)) = (⟨0, by omega⟩ : Fin (s + 1)).castSucc := rfl
          rw [h0]
          simpa [τ'] using hτ0
        · intro j k
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · refine Fin.lastCases (fun h => (h rfl).elim) (fun k' _ => ?_) k
            simpa [τ', bitHammingDist_comm] using hysep k'
          · refine Fin.lastCases (fun _ => ?_) (fun k' hne' => ?_) k
            · simpa [τ'] using hysep j'
            · have hjk : j' ≠ k' := fun h => hne' (congrArg Fin.castSucc h)
              simpa [τ'] using hτsep j' k' hjk
  obtain ⟨τ, h0, hsep⟩ := hbuild (2 ^ m + 1) (Nat.succ_le_succ (Nat.zero_le _)) le_rfl
  exact ⟨τ, h0, hsep⟩

/-! ### Part 3: Theorem 7 — Finite Fano's Method (Appendix F, Eqs. (F55)–(F56), (F70)) -/

/-- Event probability mass `P(E) = ∑_{ω ∈ E} P(ω)` on any finite sample space `Ω`. -/
def eventMass {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (E : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if E ω then p.prob ω else 0

theorem eventMass_nonneg {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (E : Ω → Prop) :
    0 ≤ eventMass p E :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact p.nonneg ω; exact le_rfl]

theorem eventMass_le_one {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (E : Ω → Prop) :
    eventMass p E ≤ 1 := by
  rw [← p.sum_one]
  exact Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact p.nonneg ω]

theorem eventMass_compl {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (E : Ω → Prop) :
    eventMass p (fun ω => ¬ E ω) = 1 - eventMass p E := by
  have hsum : eventMass p E + eventMass p (fun ω => ¬ E ω) = 1 := by
    unfold eventMass
    rw [← Finset.sum_add_distrib, ← p.sum_one]
    exact Finset.sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [hE]
  linarith

theorem eventMass_mono {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {E₁ E₂ : Ω → Prop}
    (h : ∀ ω, E₁ ω → E₂ ω) : eventMass p E₁ ≤ eventMass p E₂ := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases h1 : E₁ ω
  · simp [h1, h ω h1]
  · simp only [h1, ite_false]
    split_ifs <;> [exact p.nonneg ω; exact le_rfl]

theorem prob_le_eventMass {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {E : Ω → Prop}
    {ω : Ω} (hω : E ω) : p.prob ω ≤ eventMass p E := by
  unfold eventMass
  have hterm : p.prob ω = if E ω then p.prob ω else 0 := by simp [hω]
  rw [hterm]
  have hnn : ∀ x ∈ (Finset.univ : Finset Ω), 0 ≤ if E x then p.prob x else 0 := by
    intro x _
    split_ifs <;> [exact p.nonneg x; exact le_rfl]
  exact Finset.single_le_sum hnn (Finset.mem_univ ω)

theorem eventMass_eq_zero_of_forall_not {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {E : Ω → Prop}
    (h : ∀ ω, ¬ E ω) : eventMass p E = 0 := by
  unfold eventMass
  exact Finset.sum_eq_zero fun ω _ => by simp [h ω]

theorem eventMass_eq_one_of_forall {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {E : Ω → Prop}
    (h : ∀ ω, E ω) : eventMass p E = 1 := by
  unfold eventMass
  rw [← p.sum_one]
  exact Finset.sum_congr rfl fun ω _ => by simp [h ω]

/-- Single KL contribution `a log(a / b)` with the standard `0 log(0 / b) = 0` convention. -/
def klTerm (a b : ℝ) : ℝ :=
  if a = 0 then 0 else a * (Real.log a - Real.log b)

/-- Binary KL divergence `D_KL(Ber(a) ‖ Ber(b))` with `0 log 0 = 0`. -/
def bernoulliKL (a b : ℝ) : ℝ :=
  klTerm a b + klTerm (1 - a) (1 - b)

/-- Finite log-sum inequality: for `a_i ≥ 0`, `b_i > 0` (whenever `a_i > 0`),
`klTerm (∑ a_i) (∑ b_i) ≤ ∑ klTerm (a_i) (b_i)`. -/
theorem log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (habs : ∀ i ∈ s, 0 < a i → 0 < b i) :
    klTerm (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, klTerm (a i) (b i) := by
  let A : ℝ := ∑ i ∈ s, a i
  let B : ℝ := ∑ i ∈ s, b i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg ha
  have hB_nn : 0 ≤ B := Finset.sum_nonneg hb
  by_cases hA0 : A = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0
    have hsum0 : ∑ i ∈ s, klTerm (a i) (b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [klTerm, ha0 i hi]
    change klTerm A B ≤ ∑ i ∈ s, klTerm (a i) (b i)
    rw [hsum0]
    simp [klTerm, hA0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hex : ∃ i ∈ s, 0 < a i := by
      by_contra hno
      push Not at hno
      apply hA0
      exact Finset.sum_eq_zero fun i hi => le_antisymm (hno i hi) (ha i hi)
    obtain ⟨i0, hi0, hai0⟩ := hex
    have hB_pos : 0 < B :=
      lt_of_lt_of_le (habs i0 hi0 hai0) (Finset.single_le_sum hb hi0)
    have hterm : ∀ i ∈ s,
        a i * (Real.log A - Real.log B) + a i - (A / B) * b i ≤ klTerm (a i) (b i) := by
      intro i hi
      by_cases hai : a i = 0
      · simp only [klTerm, hai, ite_true, zero_mul, add_zero, zero_sub]
        have : 0 ≤ (A / B) * b i := mul_nonneg (div_nonneg hA_nn hB_nn) (hb i hi)
        linarith
      · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
        have hbi_pos : 0 < b i := habs i hi hai_pos
        simp only [klTerm, hai, ite_false]
        have hratio_pos : 0 < (A * b i) / (B * a i) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hA_pos.ne' hbi_pos.ne', Real.log_mul hB_pos.ne' hai_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hai_pos.le
        have hsimp : a i * ((A * b i) / (B * a i) - 1) = (A / B) * b i - a i := by
          field_simp [hB_pos.ne', hai_pos.ne']
        rw [hsimp] at hmul
        linarith
    have hsum := Finset.sum_le_sum hterm
    have hlhs :
        (∑ i ∈ s, (a i * (Real.log A - Real.log B) + a i - (A / B) * b i)) =
          A * (Real.log A - Real.log B) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change A * (Real.log A - Real.log B) + A - (A / B) * B = A * (Real.log A - Real.log B)
      rw [div_mul_cancel₀ A hB_pos.ne']
      ring
    rw [hlhs] at hsum
    change klTerm A B ≤ ∑ i ∈ s, klTerm (a i) (b i)
    simp only [klTerm, hA0, ite_false]
    exact hsum

/-- Data processing for binary events: `D_KL(Ber(P(E)) ‖ Ber(Q(E))) ≤ D_KL(P ‖ Q)`. -/
theorem bernoulliKL_le_kl {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (p q : FinDist Ω) (hp : ∀ ω, 0 < p.prob ω) (hq : ∀ ω, 0 < q.prob ω) (E : Ω → Prop) :
    bernoulliKL (eventMass p E) (eventMass q E) ≤ kl p q := by
  let a1 : Ω → ℝ := fun ω => if E ω then p.prob ω else 0
  let b1 : Ω → ℝ := fun ω => if E ω then q.prob ω else 0
  let a2 : Ω → ℝ := fun ω => if ¬ E ω then p.prob ω else 0
  let b2 : Ω → ℝ := fun ω => if ¬ E ω then q.prob ω else 0
  have h1 := log_sum_ineq (Finset.univ : Finset Ω) a1 b1
    (fun ω _ => by dsimp only [a1]; by_cases hE : E ω <;> simp [hE, (hp ω).le])
    (fun ω _ => by dsimp only [b1]; by_cases hE : E ω <;> simp [hE, (hq ω).le])
    (fun ω _ hpos => by dsimp only [a1, b1] at hpos ⊢; by_cases hE : E ω <;> simp_all [hq ω])
  have h2 := log_sum_ineq (Finset.univ : Finset Ω) a2 b2
    (fun ω _ => by dsimp only [a2]; by_cases hE : E ω <;> simp [hE, (hp ω).le])
    (fun ω _ => by dsimp only [b2]; by_cases hE : E ω <;> simp [hE, (hq ω).le])
    (fun ω _ hpos => by dsimp only [a2, b2] at hpos ⊢; by_cases hE : E ω <;> simp_all [hq ω])
  have hadd := add_le_add h1 h2
  have hsum :
      (∑ ω : Ω, klTerm (a1 ω) (b1 ω)) + (∑ ω : Ω, klTerm (a2 ω) (b2 ω)) = kl p q := by
    rw [← Finset.sum_add_distrib]
    unfold kl
    apply Finset.sum_congr rfl
    intro ω _
    dsimp only [a1, b1, a2, b2]
    by_cases hE : E ω <;> simp [klTerm, hE, (hp ω).ne']
  have ha1 : eventMass p E = ∑ ω : Ω, a1 ω :=
    Finset.sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [a1, hE]
  have hb1 : eventMass q E = ∑ ω : Ω, b1 ω :=
    Finset.sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [b1, hE]
  have ha2 : eventMass p (fun ω => ¬ E ω) = ∑ ω : Ω, a2 ω :=
    Finset.sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [a2, hE]
  have hb2 : eventMass q (fun ω => ¬ E ω) = ∑ ω : Ω, b2 ω :=
    Finset.sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [b2, hE]
  unfold bernoulliKL
  rw [← eventMass_compl p E, ← eventMass_compl q E, ha1, hb1, ha2, hb2]
  exact hadd.trans_eq hsum

/-- Joint convexity (averaging) of `bernoulliKL` over `M ≥ 1` pairs `(a_j, b_j)`. -/
theorem bernoulliKL_avg_le {M : ℕ} (hM : 0 < M) (a b : Fin M → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1)
    (habs0 : ∀ j, 0 < a j → 0 < b j) (habs1 : ∀ j, a j < 1 → b j < 1) :
    bernoulliKL ((∑ j : Fin M, a j) / (M : ℝ)) ((∑ j : Fin M, b j) / (M : ℝ)) ≤
      (∑ j : Fin M, bernoulliKL (a j) (b j)) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 := log_sum_ineq (Finset.univ : Finset (Fin M))
    (fun j => a j / (M : ℝ)) (fun j => b j / (M : ℝ))
    (fun j _ => div_nonneg (ha0 j) hMpos.le) (fun j _ => div_nonneg (hb0 j) hMpos.le)
    (fun j _ hj => div_pos (habs0 j (by
      by_contra h; push Not at h
      have : a j / (M : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hMpos.le
      linarith)) hMpos)
  have h2 := log_sum_ineq (Finset.univ : Finset (Fin M))
    (fun j => (1 - a j) / (M : ℝ)) (fun j => (1 - b j) / (M : ℝ))
    (fun j _ => div_nonneg (by linarith [ha1 j]) hMpos.le)
    (fun j _ => div_nonneg (by linarith [hb1 j]) hMpos.le)
    (fun j _ hj => div_pos (by
      have hlt : a j < 1 := by
        by_contra h; push Not at h
        have : (1 - a j) / (M : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hMpos.le
        linarith
      linarith [habs1 j hlt]) hMpos)
  have hkl_div : ∀ x y : ℝ, 0 ≤ x → (0 < x → 0 < y) →
      klTerm (x / (M : ℝ)) (y / (M : ℝ)) = klTerm x y / (M : ℝ) := by
    intro x y hxnn hxy
    by_cases hx0 : x = 0
    · simp [klTerm, hx0]
    · have hxpos : 0 < x := lt_of_le_of_ne hxnn (Ne.symm hx0)
      have hypos := hxy hxpos
      simp only [klTerm, hx0, div_eq_zero_iff, hMpos.ne', or_false, ite_false]
      rw [Real.log_div hxpos.ne' hMpos.ne', Real.log_div hypos.ne' hMpos.ne']
      ring
  have hsum1 : (∑ j : Fin M, a j / (M : ℝ)) = (∑ j : Fin M, a j) / (M : ℝ) := by
    rw [← Finset.sum_div]
  have hsum2 : (∑ j : Fin M, b j / (M : ℝ)) = (∑ j : Fin M, b j) / (M : ℝ) := by
    rw [← Finset.sum_div]
  have hsum1c : (∑ j : Fin M, (1 - a j) / (M : ℝ)) = 1 - (∑ j : Fin M, a j) / (M : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hMpos.ne']
  have hsum2c : (∑ j : Fin M, (1 - b j) / (M : ℝ)) = 1 - (∑ j : Fin M, b j) / (M : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hMpos.ne']
  rw [hsum1, hsum2] at h1
  rw [hsum1c, hsum2c] at h2
  have hr1 : ∑ j : Fin M, klTerm (a j / (M : ℝ)) (b j / (M : ℝ)) =
      (∑ j : Fin M, klTerm (a j) (b j)) / (M : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => hkl_div (a j) (b j) (ha0 j) (habs0 j)
  have hr2 : ∑ j : Fin M, klTerm ((1 - a j) / (M : ℝ)) ((1 - b j) / (M : ℝ)) =
      (∑ j : Fin M, klTerm (1 - a j) (1 - b j)) / (M : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ =>
      hkl_div (1 - a j) (1 - b j) (by linarith [ha1 j]) (fun h => by linarith [habs1 j (by linarith)])
  rw [hr1] at h1
  rw [hr2] at h2
  unfold bernoulliKL
  rw [Finset.sum_add_distrib, add_div]
  exact add_le_add h1 h2

/-- Binary KL convexity for a 2-point convex combination `t ∈ [0, 1]`. -/
theorem bernoulliKL_convex_two {a₁ b₁ a₂ b₂ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha10 : 0 ≤ a₁) (ha11 : a₁ ≤ 1) (hb10 : 0 ≤ b₁) (hb11 : b₁ ≤ 1)
    (ha20 : 0 ≤ a₂) (ha21 : a₂ ≤ 1) (hb20 : 0 ≤ b₂) (hb21 : b₂ ≤ 1)
    (h10 : 0 < a₁ → 0 < b₁) (h11 : a₁ < 1 → b₁ < 1)
    (h20 : 0 < a₂ → 0 < b₂) (h21 : a₂ < 1 → b₂ < 1) :
    bernoulliKL (t * a₁ + (1 - t) * a₂) (t * b₁ + (1 - t) * b₂) ≤
      t * bernoulliKL a₁ b₁ + (1 - t) * bernoulliKL a₂ b₂ := by
  have hscale : ∀ c x y : ℝ, 0 ≤ c → 0 ≤ x → (0 < x → 0 < y) →
      klTerm (c * x) (c * y) = c * klTerm x y := by
    intro c x y hc hxnn hxy
    by_cases hc0 : c = 0
    · simp [klTerm, hc0]
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      by_cases hx0 : x = 0
      · simp [klTerm, hx0]
      · have hxpos : 0 < x := lt_of_le_of_ne hxnn (Ne.symm hx0)
        have hypos := hxy hxpos
        simp only [klTerm, hx0, mul_eq_zero, hc0, false_or, ite_false]
        rw [Real.log_mul hcpos.ne' hxpos.ne', Real.log_mul hcpos.ne' hypos.ne']
        ring
  have h1 := log_sum_ineq (Finset.univ : Finset Bool)
    (fun z => if z then t * a₁ else (1 - t) * a₂)
    (fun z => if z then t * b₁ else (1 - t) * b₂)
    (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> nlinarith)
    (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> nlinarith)
    (fun z _ hz => by
      cases z
      · simp only [Bool.false_eq_true, ite_false] at hz ⊢
        have h1mt : 0 < 1 - t := by nlinarith
        have ha2p : 0 < a₂ := by nlinarith
        exact mul_pos h1mt (h20 ha2p)
      · simp only [ite_true] at hz ⊢
        have htp : 0 < t := by nlinarith
        have ha1p : 0 < a₁ := by nlinarith
        exact mul_pos htp (h10 ha1p))
  have h2 := log_sum_ineq (Finset.univ : Finset Bool)
    (fun z => if z then t * (1 - a₁) else (1 - t) * (1 - a₂))
    (fun z => if z then t * (1 - b₁) else (1 - t) * (1 - b₂))
    (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> nlinarith)
    (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> nlinarith)
    (fun z _ hz => by
      cases z
      · simp only [Bool.false_eq_true, ite_false] at hz ⊢
        have h1mt : 0 < 1 - t := by nlinarith
        have ha2p : a₂ < 1 := by nlinarith
        exact mul_pos h1mt (by linarith [h21 ha2p])
      · simp only [ite_true] at hz ⊢
        have htp : 0 < t := by nlinarith
        have ha1p : a₁ < 1 := by nlinarith
        exact mul_pos htp (by linarith [h11 ha1p]))
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false] at h1 h2
  rw [hscale t a₁ b₁ ht0 ha10 h10, hscale (1 - t) a₂ b₂ (by linarith) ha20 h20] at h1
  rw [hscale t (1 - a₁) (1 - b₁) ht0 (by linarith) (fun h => by linarith [h11 (by linarith)]),
    hscale (1 - t) (1 - a₂) (1 - b₂) (by linarith) (by linarith) (fun h => by linarith [h21 (by linarith)])] at h2
  have hc1 : t * (1 - a₁) + (1 - t) * (1 - a₂) = 1 - (t * a₁ + (1 - t) * a₂) := by ring
  have hc2 : t * (1 - b₁) + (1 - t) * (1 - b₂) = 1 - (t * b₁ + (1 - t) * b₂) := by ring
  rw [hc1, hc2] at h2
  unfold bernoulliKL
  linarith

theorem bernoulliKL_self (a : ℝ) : bernoulliKL a a = 0 := by
  simp [bernoulliKL, klTerm]

/-- Monotonicity of `bernoulliKL` toward the diagonal: if `0 < b ≤ b' ≤ a' ≤ a ≤ 1` with
`b' < 1`, then `bernoulliKL a' b' ≤ bernoulliKL a b`. -/
theorem bernoulliKL_mono_inward {a a' b b' : ℝ}
    (hb : 0 < b) (hbb' : b ≤ b') (hb'a' : b' ≤ a') (ha'a : a' ≤ a) (ha1 : a ≤ 1) (hb'1 : b' < 1) :
    bernoulliKL a' b' ≤ bernoulliKL a b := by
  have step1 : bernoulliKL a' b ≤ bernoulliKL a b := by
    by_cases hba : b = a
    · have : a' = a := by linarith
      rw [this]
    · have hpos : 0 < a - b := sub_pos.mpr (lt_of_le_of_ne (by linarith) hba)
      let t : ℝ := (a' - b) / (a - b)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hconv := bernoulliKL_convex_two (a₁ := a) (b₁ := b) (a₂ := b) (b₂ := b) (t := t)
        ht0 ht1 (by linarith) ha1 hb.le (by linarith) hb.le (by linarith) hb.le (by linarith)
        (fun _ => hb) (fun _ => by linarith) (fun _ => hb) (fun _ => by linarith)
      have hta : t * a + (1 - t) * b = a' := by
        dsimp only [t]; field_simp [hpos.ne']; ring
      have htb : t * b + (1 - t) * b = b := by ring
      rw [hta, htb, bernoulliKL_self, mul_zero, add_zero] at hconv
      have hnn : 0 ≤ bernoulliKL a b := by
        have hls := log_sum_ineq (Finset.univ : Finset Bool)
          (fun z => if z then a else 1 - a) (fun z => if z then b else 1 - b)
          (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)
          (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)
          (fun z _ _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)
        simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false] at hls
        have hs1 : a + (1 - a) = 1 := by ring
        have hs2 : b + (1 - b) = 1 := by ring
        rw [hs1, hs2] at hls
        simpa [bernoulliKL, klTerm] using hls
      exact hconv.trans (mul_le_of_le_one_left hnn ht1)
  have step2 : bernoulliKL a' b' ≤ bernoulliKL a' b := by
    by_cases hba' : b = a'
    · have : b' = b := by linarith
      rw [this]
    · have hpos : 0 < a' - b := sub_pos.mpr (lt_of_le_of_ne (by linarith) hba')
      let t : ℝ := (a' - b') / (a' - b)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hconv := bernoulliKL_convex_two (a₁ := a') (b₁ := b) (a₂ := a') (b₂ := a') (t := t)
        ht0 ht1 (by linarith) (by linarith) hb.le (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (fun _ => hb) (fun _ => by linarith) (fun h => h) (fun h => h)
      have hta : t * a' + (1 - t) * a' = a' := by ring
      have htb : t * b + (1 - t) * a' = b' := by
        dsimp only [t]; field_simp [hpos.ne']; ring
      rw [hta, htb, bernoulliKL_self, mul_zero, add_zero] at hconv
      have hnn : 0 ≤ bernoulliKL a' b := by
        have hls := log_sum_ineq (Finset.univ : Finset Bool)
          (fun z => if z then a' else 1 - a') (fun z => if z then b else 1 - b)
          (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)
          (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)
          (fun z _ _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)
        simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false] at hls
        have hs1 : a' + (1 - a') = 1 := by ring
        have hs2 : b + (1 - b) = 1 := by ring
        rw [hs1, hs2] at hls
        simpa [bernoulliKL, klTerm] using hls
      exact hconv.trans (mul_le_of_le_one_left hnn ht1)
  exact step2.trans step1

/-- Binary Bernoulli finite distribution `Ber(a)` on `Bool`. -/
def bernoulliDist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : FinDist Bool where
  prob b := if b then a else 1 - a
  nonneg b := by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith
  sum_one := by simp

/-- Squared total-variation lower bound `(a - b)² ≤ bernoulliKL a b` via upstream `tv_sq_le_kl`. -/
theorem bernoulliKL_ge_sq_sub {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    (a - b) ^ 2 ≤ bernoulliKL a b := by
  let pa := bernoulliDist a ha0.le ha1.le
  let pb := bernoulliDist b hb0.le hb1.le
  have hpa : ∀ z, 0 < pa.prob z := fun z => by cases z <;> dsimp [pa, bernoulliDist] <;> linarith
  have hpb : ∀ z, 0 < pb.prob z := fun z => by cases z <;> dsimp [pb, bernoulliDist] <;> linarith
  have htv := tv_sq_le_kl pa pb hpa hpb
  have htv_eq : tv pa pb = |a - b| := by
    unfold tv
    simp only [Fintype.sum_bool, pa, pb, bernoulliDist, Bool.false_eq_true, ite_true, ite_false]
    have h1 : 1 - a - (1 - b) = -(a - b) := by ring
    rw [h1, abs_neg]
    ring
  have hkl_eq : kl pa pb = bernoulliKL a b := by
    unfold kl bernoulliKL klTerm
    simp only [Fintype.sum_bool, pa, pb, bernoulliDist, Bool.false_eq_true, ite_true, ite_false,
      ha0.ne', (sub_pos.mpr ha1).ne']
  rw [htv_eq, sq_abs, hkl_eq] at htv
  exact htv

/-- Elementary binary-entropy upper bound: for `p ∈ (0, 1)`,
`-(p log p + (1 - p) log (1 - p)) ≤ log 2`. -/
theorem binary_neg_entropy_ge_neg_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -Real.log 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have hls := log_sum_ineq (Finset.univ : Finset Bool)
    (fun z => if z then p else 1 - p) (fun _ => (1 / 2 : ℝ))
    (fun z _ => by cases z <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith)
    (fun _ _ => by norm_num) (fun _ _ _ => by norm_num)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false] at hls
  have hs1 : p + (1 - p) = 1 := by ring
  have hs2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [hs1, hs2] at hls
  simp only [klTerm, one_ne_zero, ite_false, Real.log_one, sub_self, mul_zero,
    hp0.ne', (sub_pos.mpr hp1).ne'] at hls
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hloghalf] at hls
  linarith

/-- Sharp lower bound on `bernoulliKL (1 - p) (p / M)` for `p ∈ (0, 1)`, `M ≥ 2`. -/
theorem bernoulliKL_fano_decomp {p : ℝ} {M : ℕ} (hM : 2 ≤ M) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * Real.log (M : ℝ) + (1 - p) * Real.log (1 - p) + (2 * p - 1) * Real.log p ≤
      bernoulliKL (1 - p) (p / (M : ℝ)) ∧
    (1 - p) * Real.log (M : ℝ) - Real.log 2 ≤ bernoulliKL (1 - p) (p / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hpM_lt1 : p / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith)
  have h1p_pos : 0 < 1 - p := by linarith
  have h1pM_pos : 0 < 1 - p / (M : ℝ) := by linarith
  have h1pM_le1 : 1 - p / (M : ℝ) ≤ 1 := by
    have : 0 ≤ p / (M : ℝ) := div_nonneg hp0.le hMpos.le
    linarith
  have hlog_neg : Real.log (1 - p / (M : ℝ)) ≤ 0 := Real.log_nonpos h1pM_pos.le h1pM_le1
  have hexp :
      bernoulliKL (1 - p) (p / (M : ℝ)) =
        (1 - p) * Real.log (M : ℝ) + (1 - p) * Real.log (1 - p) +
          (2 * p - 1) * Real.log p - p * Real.log (1 - p / (M : ℝ)) := by
    unfold bernoulliKL klTerm
    have h1p_ne : 1 - p ≠ 0 := h1p_pos.ne'
    have hsub : 1 - (1 - p) = p := by ring
    rw [ite_eq_right (fun h => (h1p_ne h).elim), hsub, ite_eq_right (fun h => (hp0.ne' h).elim),
      Real.log_div hp0.ne' hMpos.ne']
    ring
  have hge1 :
      (1 - p) * Real.log (M : ℝ) + (1 - p) * Real.log (1 - p) + (2 * p - 1) * Real.log p ≤
        bernoulliKL (1 - p) (p / (M : ℝ)) := by
    rw [hexp]
    have : 0 ≤ -(p * Real.log (1 - p / (M : ℝ))) := by nlinarith
    linarith
  have hge2 : (1 - p) * Real.log (M : ℝ) - Real.log 2 ≤ bernoulliKL (1 - p) (p / (M : ℝ)) := by
    have hent := binary_neg_entropy_ge_neg_log_two hp0 hp1
    have hlogp_neg : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1.le
    have hnonneg : 0 ≤ -(1 - p) * Real.log p := by nlinarith
    linarith
  exact ⟨hge1, hge2⟩

/-- Core Bernoulli-KL Fano reduction: for `M ≥ 2` and any classifier `Ψ : Ω → Fin (M + 1)` with
max error `p_err = max_j P_j(Ψ ≠ j)` and average KL `≤ α*`, either `p_err ≥ M / (M + 1)` or
`bernoulliKL (1 - p_err) (p_err / M) ≤ α*`. -/
theorem fano_core_bernoulliKL {Ω : Type} [Fintype Ω] [DecidableEq Ω] {M : ℕ} (hM : 2 ≤ M)
    (P : Fin (M + 1) → FinDist Ω) (hpos : ∀ j ω, 0 < (P j).prob ω)
    {α : ℝ} (hkl : (∑ j : Fin M, kl (P j.succ) (P 0)) / (M : ℝ) ≤ α)
    (Ψ : Ω → Fin (M + 1)) :
    let p_err := (Finset.univ.image (fun j : Fin (M + 1) => eventMass (P j) (fun ω => Ψ ω ≠ j))).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    (∀ j : Fin (M + 1), eventMass (P j) (fun ω => Ψ ω ≠ j) ≤ p_err) ∧
    (∃ j : Fin (M + 1), eventMass (P j) (fun ω => Ψ ω ≠ j) = p_err) ∧
    0 < p_err ∧ p_err ≤ 1 ∧
    (p_err < (M : ℝ) / ((M : ℝ) + 1) → bernoulliKL (1 - p_err) (p_err / (M : ℝ)) ≤ α) := by
  intro p_err
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hle_perr : ∀ j : Fin (M + 1), eventMass (P j) (fun ω => Ψ ω ≠ j) ≤ p_err := fun j =>
    Finset.le_max'
      (Finset.univ.image (fun i : Fin (M + 1) => eventMass (P i) (fun ω => Ψ ω ≠ i)))
      (eventMass (P j) (fun ω => Ψ ω ≠ j))
      (Finset.mem_image_of_mem (fun i : Fin (M + 1) => eventMass (P i) (fun ω => Ψ ω ≠ i))
        (Finset.mem_univ j))
  have hex_perr : ∃ j : Fin (M + 1), eventMass (P j) (fun ω => Ψ ω ≠ j) = p_err := by
    have hmem := Finset.max'_mem
      (Finset.univ.image (fun j : Fin (M + 1) => eventMass (P j) (fun ω => Ψ ω ≠ j)))
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  have hperr_le1 : p_err ≤ 1 := by
    obtain ⟨j, hj⟩ := hex_perr
    rw [← hj]
    exact eventMass_le_one _ _
  have hperr_pos : 0 < p_err := by
    have hne : (Finset.univ : Finset Ω).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := (P 0).sum_one
      rw [hempty, Finset.sum_empty] at h1
      norm_num at h1
    obtain ⟨ω₀, _⟩ := hne
    let j0 : Fin (M + 1) := if Ψ ω₀ = 0 then ⟨1, by omega⟩ else 0
    have hneq : Ψ ω₀ ≠ j0 := by
      dsimp only [j0]
      split_ifs with h0
      · rw [h0]; simp
      · exact h0
    have hmass_pos : 0 < eventMass (P j0) (fun ω => Ψ ω ≠ j0) :=
      lt_of_lt_of_le (hpos j0 ω₀) (prob_le_eventMass (P j0) hneq)
    exact lt_of_lt_of_le hmass_pos (hle_perr j0)
  refine ⟨hle_perr, hex_perr, hperr_pos, hperr_le1, fun hlt => ?_⟩
  let a : Fin M → ℝ := fun j => eventMass (P j.succ) (fun ω => Ψ ω = j.succ)
  let b : Fin M → ℝ := fun j => eventMass (P 0) (fun ω => Ψ ω = j.succ)
  have hdp : ∀ j : Fin M, bernoulliKL (a j) (b j) ≤ kl (P j.succ) (P 0) := fun j =>
    bernoulliKL_le_kl (P j.succ) (P 0) (hpos j.succ) (hpos 0) (fun ω => Ψ ω = j.succ)
  have habs0 : ∀ j : Fin M, 0 < a j → 0 < b j := by
    intro j haj
    have hexω : ∃ ω : Ω, Ψ ω = j.succ := by
      by_contra hno; push Not at hno
      have : a j = 0 := eventMass_eq_zero_of_forall_not (P j.succ) hno
      linarith
    obtain ⟨ω, hω⟩ := hexω
    exact lt_of_lt_of_le (hpos 0 ω) (prob_le_eventMass (P 0) hω)
  have habs1 : ∀ j : Fin M, a j < 1 → b j < 1 := by
    intro j haj
    have hexω : ∃ ω : Ω, Ψ ω ≠ j.succ := by
      by_contra hno; push Not at hno
      have : a j = 1 := eventMass_eq_one_of_forall (P j.succ) hno
      linarith
    obtain ⟨ω, hω⟩ := hexω
    have hcomp : 0 < eventMass (P 0) (fun ω => ¬ Ψ ω = j.succ) :=
      lt_of_lt_of_le (hpos 0 ω) (prob_le_eventMass (P 0) hω)
    rw [eventMass_compl] at hcomp
    dsimp only [b]; linarith
  have havg := bernoulliKL_avg_le (by omega : 0 < M) a b
    (fun j => eventMass_nonneg _ _) (fun j => eventMass_le_one _ _)
    (fun j => eventMass_nonneg _ _) (fun j => eventMass_le_one _ _) habs0 habs1
  have havg_le_α : bernoulliKL ((∑ j : Fin M, a j) / (M : ℝ)) ((∑ j : Fin M, b j) / (M : ℝ)) ≤ α := by
    have hsum_le : (∑ j : Fin M, bernoulliKL (a j) (b j)) / (M : ℝ) ≤
        (∑ j : Fin M, kl (P j.succ) (P 0)) / (M : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hdp j) hMpos.le
    exact havg.trans (hsum_le.trans hkl)
  have ha_ge : 1 - p_err ≤ (∑ j : Fin M, a j) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    calc
      (1 - p_err) * (M : ℝ) = ∑ _j : Fin M, (1 - p_err) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin M, a j := by
        apply Finset.sum_le_sum
        intro j _
        have hc := eventMass_compl (P j.succ) (fun ω => Ψ ω = j.succ)
        have hle := hle_perr j.succ
        dsimp only [a]; linarith
  have hb_sum_eq : ∑ j : Fin M, b j = eventMass (P 0) (fun ω => Ψ ω ≠ 0) := by
    unfold b eventMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h0 : Ψ ω = 0
    · simp only [h0, ne_eq, not_true_eq_false, ite_false]
      exact Finset.sum_eq_zero fun j _ => by simp [(Fin.succ_ne_zero j).symm]
    · simp only [h0, ne_eq, not_false_eq_true, ite_true]
      have hnz : (Ψ ω).val ≠ 0 := fun hv => h0 (Fin.ext hv)
      let j0 : Fin M := ⟨(Ψ ω).val - 1, by have := (Ψ ω).isLt; omega⟩
      have hj0 : Ψ ω = j0.succ := by ext; simp only [j0, Fin.val_succ]; omega
      rw [Finset.sum_eq_single j0]
      · simp [hj0]
      · intro j _ hne
        have hne' : Ψ ω ≠ j.succ := fun heq => hne (Fin.succ_injective _ (hj0.symm.trans heq)).symm
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hb_le : (∑ j : Fin M, b j) / (M : ℝ) ≤ p_err / (M : ℝ) := by
    rw [hb_sum_eq]
    exact div_le_div_of_nonneg_right (hle_perr 0) hMpos.le
  have ha_le1 : (∑ j : Fin M, a j) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMpos]
    calc
      ∑ j : Fin M, a j ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => eventMass_le_one _ _
      _ = (M : ℝ) := by simp
  have hpM_le : p_err / (M : ℝ) ≤ 1 - p_err := by
    have h1 : p_err * ((M : ℝ) + 1) < (M : ℝ) := (lt_div_iff₀ (by positivity)).mp hlt
    rw [div_le_iff₀ hMpos]
    linarith
  have hpM_lt1 : p_err / (M : ℝ) < 1 := by
    rw [div_lt_one hMpos]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hb_pos : 0 < (∑ j : Fin M, b j) / (M : ℝ) := by
    have ha_pos : 0 < (∑ j : Fin M, a j) / (M : ℝ) := by
      have h1mp : 0 < 1 - p_err := by
        have hlt1 : (M : ℝ) / ((M : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      linarith
    have hexj : ∃ j : Fin M, 0 < a j := by
      by_contra hno; push Not at hno
      have : ∑ j : Fin M, a j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hno j) (eventMass_nonneg _ _)
      rw [this, zero_div] at ha_pos; linarith
    obtain ⟨j, hj⟩ := hexj
    exact div_pos (lt_of_lt_of_le (habs0 j hj)
      (Finset.single_le_sum (f := b) (fun i _ => eventMass_nonneg _ _) (Finset.mem_univ j))) hMpos
  exact (bernoulliKL_mono_inward hb_pos hb_le hpM_le ha_ge ha_le1 hpM_lt1).trans havg_le_α

/-- Standard finite Fano lower bound (Tsybakov Theorem 2.5):
`max_{0 ≤ j ≤ M} P_j(Ψ ≠ j) ≥ 1 - (α* + log 2) / log M`. -/
theorem fano_standard_lower {Ω : Type} [Fintype Ω] [DecidableEq Ω] {M : ℕ} (hM : 2 ≤ M)
    (P : Fin (M + 1) → FinDist Ω) (hpos : ∀ j ω, 0 < (P j).prob ω)
    {α : ℝ} (hα : 0 ≤ α) (hkl : (∑ j : Fin M, kl (P j.succ) (P 0)) / (M : ℝ) ≤ α)
    (Ψ : Ω → Fin (M + 1)) :
    ∃ j : Fin (M + 1),
      1 - (α + Real.log 2) / Real.log (M : ℝ) ≤ eventMass (P j) (fun ω => Ψ ω ≠ j) := by
  have hcore := fano_core_bernoulliKL hM P hpos hkl Ψ
  dsimp only at hcore
  rcases hcore with ⟨_, ⟨j, hj⟩, hperr_pos, hperr_le1, hber⟩
  refine ⟨j, ?_⟩
  rw [hj]
  set p_err := (Finset.univ.image (fun j : Fin (M + 1) => eventMass (P j) (fun ω => Ψ ω ≠ j))).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  by_cases hlt : p_err < (M : ℝ) / ((M : ℝ) + 1)
  · have hperr_lt1 : p_err < 1 := lt_trans hlt ((div_lt_one (by positivity)).mpr (by linarith))
    have hlb := (bernoulliKL_fano_decomp hM hperr_pos hperr_lt1).2
    have hle := hlb.trans (hber hlt)
    have h1 : 1 - p_err ≤ (α + Real.log 2) / Real.log (M : ℝ) :=
      (le_div_iff₀ hlogM_pos).mpr (by linarith)
    linarith
  · push Not at hlt
    have hlogM_ge : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) hM2
    have hfrac : 1 / ((M : ℝ) + 1) ≤ (α + Real.log 2) / Real.log (M : ℝ) := by
      have hlog_half : Real.log (M : ℝ) ≤ (M : ℝ) / 2 := by
        have h1 : Real.log ((M : ℝ) / 2) ≤ (M : ℝ) / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        have h2 : Real.log ((M : ℝ) / 2) = Real.log (M : ℝ) - Real.log 2 :=
          Real.log_div (by linarith) (by norm_num)
        have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [div_le_div_iff₀ (by positivity) hlogM_pos]
      nlinarith
    have hMdiv : 1 - 1 / ((M : ℝ) + 1) = (M : ℝ) / ((M : ℝ) + 1) := by
      field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith

/-- Auxiliary analytic inequality for exact Theorem 7 Eq. (F56):
for every `M ≥ 2` and `p ∈ (0, √M / (1 + √M)]`,
`(1 - p - p / √M) * log M ≤ 3 * bernoulliKL (1 - p) (p / M) + 1 / 2`. -/
private theorem fano_eqF56_analytic {M : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (hp0 : 0 < p) (hp_ub : p ≤ Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ))) :
    (1 - p - p / Real.sqrt (M : ℝ)) * Real.log (M : ℝ) ≤
      3 * bernoulliKL (1 - p) (p / (M : ℝ)) + 1 / 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog2_gt : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hp1 : p < 1 := lt_of_le_of_lt hp_ub ((div_lt_one (by positivity)).mpr (by linarith))
  have hdec := bernoulliKL_fano_decomp hM hp0 hp1
  set K : ℝ := bernoulliKL (1 - p) (p / (M : ℝ))
  have hK_nn : 0 ≤ K := by
    have htv := bernoulliKL_ge_sq_sub (a := 1 - p) (b := p / (M : ℝ))
      (by linarith) (by linarith) (div_pos hp0 hMpos) ((div_lt_one hMpos).mpr (by linarith))
    exact (sq_nonneg _).trans htv
  by_cases hK_big : (1 / 10 : ℝ) ≤ K
  · have hp_div_nn : 0 ≤ p / Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by positivity
    have h1 : (1 - p) * Real.log (M : ℝ) ≤ K + Real.log 2 := by linarith [hdec.2]
    linarith
  · push Not at hK_big
    by_cases hM_large : 256 ≤ M
    · -- `M ≥ 256`: `log M ≥ 8 log 2 > 5.545`, so `q = 1 - p < 3/20`, where `g(1-q) ≥ -1/2`.
      have hlogM_ge : 8 * Real.log 2 ≤ Real.log (M : ℝ) := by
        have h256 : (2 : ℝ) ^ 8 ≤ (M : ℝ) := by
          have hM256 : (256 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_large
          linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
        have h := Real.log_le_log (by positivity) h256
        rwa [Real.log_pow] at h
      set q : ℝ := 1 - p
      have hq_pos : 0 < q := by linarith
      have hq_le : q ≤ (3 / 20 : ℝ) := by
        have hqlog : q * Real.log (M : ℝ) ≤ K + Real.log 2 := by linarith [hdec.2]
        nlinarith
      have hqlog_bound : -(q * Real.log q) ≤ 1 / 7 + q * (3 * Real.log 2 - 1) := by
        have h1 : Real.log (1 / (7 * q)) ≤ 1 / (7 * q) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : q * Real.log (1 / (7 * q)) ≤ 1 / 7 - q := by
          have hm := mul_le_mul_of_nonneg_left h1 hq_pos.le
          have hs : q * (1 / (7 * q) - 1) = 1 / 7 - q := by field_simp [hq_pos.ne']
          rwa [hs] at hm
        have h3 : Real.log (1 / (7 * q)) = -Real.log 7 - Real.log q := by
          rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq_pos.ne']; ring
        have hlog7_le : Real.log 7 ≤ 3 * Real.log 2 := by
          have h := Real.log_le_log (by norm_num : (0 : ℝ) < 7) (show (7 : ℝ) ≤ 2 ^ 3 by norm_num)
          rwa [Real.log_pow] at h
        rw [h3] at h2
        nlinarith
      have h12q_bound : -((1 - 2 * q) * Real.log (1 - q)) ≤ q := by
        have hlog1q : -Real.log (1 - q) ≤ q / (1 - q) := by
          have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - q) by
            have : 0 < 1 - q := by linarith
            positivity)
          rw [one_div, Real.log_inv] at h
          have hs : (1 - q)⁻¹ - 1 = q / (1 - q) := by
            have : 1 - q ≠ 0 := by linarith
            field_simp [this]; ring
          linarith
        have h12q_nn : 0 ≤ 1 - 2 * q := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlog1q h12q_nn
        have hfrac : (1 - 2 * q) * (q / (1 - q)) ≤ q := by
          have h1mq : 0 < 1 - q := by linarith
          have hrew : (1 - 2 * q) * (q / (1 - q)) = q * ((1 - 2 * q) / (1 - q)) := by ring
          rw [hrew]
          have hle1 : (1 - 2 * q) / (1 - q) ≤ 1 := (div_le_one h1mq).mpr (by linarith)
          nlinarith
        linarith
      have hg_ge : -(1 / 2 : ℝ) ≤ q * Real.log q + (1 - 2 * q) * Real.log (1 - q) := by
        nlinarith
      have h2p : 2 * p - 1 = 1 - 2 * q := by dsimp [q]; ring
      have h1q : 1 - q = p := by dsimp [q]; ring
      rw [h1q] at hg_ge
      have hK_ge : q * Real.log (M : ℝ) - 1 / 2 ≤ K := by
        have := hdec.1
        rw [h2p] at this
        linarith
      have hp_div_nn : 0 ≤ p / Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by positivity
      linarith
    · -- `2 ≤ M < 256` and `K < 1/10`: by `tv_sq_le_kl`, `p * (1 + 1/M) > 2/3`, so
      -- `(p / √M) * log M > log 2 - 1/2`.
      push Not at hM_large
      have htv := bernoulliKL_ge_sq_sub (a := 1 - p) (b := p / (M : ℝ))
        (by linarith) (by linarith) (div_pos hp0 hMpos) ((div_lt_one hMpos).mpr (by linarith))
      have hdiff_lt : 1 - p - p / (M : ℝ) < 1 / 3 := by
        have hsq : (1 - p - p / (M : ℝ)) ^ 2 < (1 / 3 : ℝ) ^ 2 := by linarith [htv]
        nlinarith
      have hp_lb : (2 * (M : ℝ)) / (3 * ((M : ℝ) + 1)) < p := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_right hdiff_lt hMpos
        have hs : (1 - p - p / (M : ℝ)) * (M : ℝ) = (M : ℝ) - p * ((M : ℝ) + 1) := by
          field_simp [hMpos.ne']; ring
        rw [hs] at hmul
        linarith
      -- It suffices to show `Real.log 2 - 1 / 2 ≤ p / √M * log M`, since `K ≥ (1 - p) log M - log 2`.
      suffices hgap : Real.log 2 - 1 / 2 ≤ (p / Real.sqrt (M : ℝ)) * Real.log (M : ℝ) by
        linarith [hdec.2]
      have hgap_from : ∀ (lo hi : ℕ), lo ≤ M → M ≤ hi →
          (Real.log 2 - 1 / 2) * Real.sqrt (hi : ℝ) ≤
            ((2 * (lo : ℝ)) / (3 * ((lo : ℝ) + 1))) * Real.log (lo : ℝ) →
          Real.log 2 - 1 / 2 ≤ (p / Real.sqrt (M : ℝ)) * Real.log (M : ℝ) := by
        intro lo hi hlo hhi hcheck
        have hlo_r : (lo : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlo
        have hhi_r : (M : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
        have hlo_pos : (0 : ℝ) < (lo : ℝ) := by
          have : 0 < lo := by
            by_contra h0
            have hlo0 : lo = 0 := by omega
            subst hlo0
            simp only [Nat.cast_zero, mul_zero, zero_div, Real.log_zero] at hcheck
            have hhi_nn : 0 ≤ Real.sqrt (hi : ℝ) := Real.sqrt_nonneg _
            have hhi_pos : 0 < Real.sqrt (hi : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < hi by omega))
            nlinarith
          exact_mod_cast this
        have hlog_ge : Real.log (lo : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log hlo_pos hlo_r
        have hsqrt_le : Real.sqrt (M : ℝ) ≤ Real.sqrt (hi : ℝ) := Real.sqrt_le_sqrt hhi_r
        have hp_lo : (2 * (lo : ℝ)) / (3 * ((lo : ℝ) + 1)) ≤ p := by
          have hmono : (2 * (lo : ℝ)) / (3 * ((lo : ℝ) + 1)) ≤ (2 * (M : ℝ)) / (3 * ((M : ℝ) + 1)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        have hlog_lo_nn : 0 ≤ Real.log (lo : ℝ) := Real.log_nonneg (by
          have : 1 ≤ lo := by
            by_contra h0
            have hlo0 : lo = 0 := by omega
            subst hlo0
            have hhi_pos : 0 < Real.sqrt (hi : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < hi by omega))
            simp only [Nat.cast_zero, mul_zero, zero_div, Real.log_zero] at hcheck
            nlinarith
          exact_mod_cast this)
        have hprod : ((2 * (lo : ℝ)) / (3 * ((lo : ℝ) + 1))) * Real.log (lo : ℝ) ≤ p * Real.log (M : ℝ) :=
          mul_le_mul hp_lo hlog_ge hlog_lo_nn hp0.le
        have hmul_s : (Real.log 2 - 1 / 2) * Real.sqrt (M : ℝ) ≤ (Real.log 2 - 1 / 2) * Real.sqrt (hi : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
        rw [div_mul_eq_mul_div, le_div_iff₀ hsM_pos]
        linarith
      have hlog_pow2 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := fun k => by
        push_cast; exact Real.log_pow 2 k
      have hlog3_gt : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      by_cases h2 : M = 2
      · refine hgap_from 2 2 (by omega) (by omega) ?_
        have hs : Real.sqrt 2 ≤ 1.42 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        norm_num; nlinarith
      · by_cases h3 : M = 3
        · refine hgap_from 3 3 (by omega) (by omega) ?_
          have hs : Real.sqrt 3 ≤ 1.74 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          norm_num; nlinarith
        · by_cases h7 : M ≤ 7
          · refine hgap_from 4 7 (by omega) h7 ?_
            have hs : Real.sqrt 7 ≤ 2.65 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            have hl : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              simpa using hlog_pow2 2
            norm_num; rw [hl]; nlinarith
          · by_cases h15 : M ≤ 15
            · refine hgap_from 8 15 (by omega) h15 ?_
              have hs : Real.sqrt 15 ≤ 3.88 := by
                rw [Real.sqrt_le_left (by norm_num)]; norm_num
              have hl : Real.log (8 : ℝ) = 3 * Real.log 2 := by
                simpa using hlog_pow2 3
              norm_num; rw [hl]; nlinarith
            · by_cases h31 : M ≤ 31
              · refine hgap_from 16 31 (by omega) h31 ?_
                have hs : Real.sqrt 31 ≤ 5.57 := by
                  rw [Real.sqrt_le_left (by norm_num)]; norm_num
                have hl : Real.log (16 : ℝ) = 4 * Real.log 2 := by
                  simpa using hlog_pow2 4
                norm_num; rw [hl]; nlinarith
              · by_cases h63 : M ≤ 63
                · refine hgap_from 32 63 (by omega) h63 ?_
                  have hs : Real.sqrt 63 ≤ 7.94 := by
                    rw [Real.sqrt_le_left (by norm_num)]; norm_num
                  have hl : Real.log (32 : ℝ) = 5 * Real.log 2 := by
                    simpa using hlog_pow2 5
                  norm_num; rw [hl]; nlinarith
                · by_cases h127 : M ≤ 127
                  · refine hgap_from 64 127 (by omega) h127 ?_
                    have hs : Real.sqrt 127 ≤ 11.27 := by
                      rw [Real.sqrt_le_left (by norm_num)]; norm_num
                    have hl : Real.log (64 : ℝ) = 6 * Real.log 2 := by
                      simpa using hlog_pow2 6
                    norm_num; rw [hl]; nlinarith
                  · refine hgap_from 128 255 (by omega) (by omega) ?_
                    have hs : Real.sqrt 255 ≤ 15.97 := by
                      rw [Real.sqrt_le_left (by norm_num)]; norm_num
                    have hl : Real.log (128 : ℝ) = 7 * Real.log 2 := by
                      simpa using hlog_pow2 7
                    norm_num; rw [hl]; nlinarith

/-- Appendix F, Theorem 7 (Fano's Method, p. 34, Eqs. (F55)–(F56)):
for `M ≥ 2`, strictly positive distributions `P_0, …, P_M` on a finite space `Ω` with average KL
`(1 / M) ∑_{j=1}^M D_KL(P_j, P_0) ≤ α*`, and every classifier `Ψ : Ω → Fin (M + 1)`,
`max_{0 ≤ j ≤ M} P_j(Ψ ≠ j) ≥ (√M / (1 + √M)) * (1 - 3 α* / log M - 1 / (2 log M))`. -/
theorem theorem_7_fano_method {Ω : Type} [Fintype Ω] [DecidableEq Ω] {M : ℕ} (hM : 2 ≤ M)
    (P : Fin (M + 1) → FinDist Ω) (hpos : ∀ j ω, 0 < (P j).prob ω)
    {α : ℝ} (hα : 0 < α) (hkl : (∑ j : Fin M, kl (P j.succ) (P 0)) / (M : ℝ) ≤ α)
    (Ψ : Ω → Fin (M + 1)) :
    ∃ j : Fin (M + 1),
      (Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ))) *
          (1 - 3 * α / Real.log (M : ℝ) - 1 / (2 * Real.log (M : ℝ))) ≤
        eventMass (P j) (fun ω => Ψ ω ≠ j) := by
  have hcore := fano_core_bernoulliKL hM P hpos hkl Ψ
  dsimp only at hcore
  rcases hcore with ⟨_, ⟨j, hj⟩, hperr_pos, _, hber⟩
  refine ⟨j, ?_⟩
  rw [hj]
  set p_err := (Finset.univ.image (fun j : Fin (M + 1) => eventMass (P j) (fun ω => Ψ ω ≠ j))).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  by_cases hge : Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ)) ≤ p_err
  · have hsub_le1 : 1 - 3 * α / Real.log (M : ℝ) - 1 / (2 * Real.log (M : ℝ)) ≤ 1 := by
      have h1 : 0 ≤ 3 * α / Real.log (M : ℝ) := by positivity
      have h2 : 0 ≤ 1 / (2 * Real.log (M : ℝ)) := by positivity
      linarith
    have hcoeff_nn : 0 ≤ Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ)) := by positivity
    exact (mul_le_of_le_one_right hcoeff_nn hsub_le1).trans hge
  · push Not at hge
    have hsM_gt1 : 1 < Real.sqrt (M : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hlt_M : p_err < (M : ℝ) / ((M : ℝ) + 1) := by
      refine lt_trans hge ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
      nlinarith
    have hK_le : bernoulliKL (1 - p_err) (p_err / (M : ℝ)) ≤ α := hber hlt_M
    have han := fano_eqF56_analytic hM hperr_pos hge.le
    have h1 : (1 - p_err - p_err / Real.sqrt (M : ℝ)) * Real.log (M : ℝ) ≤ 3 * α + 1 / 2 := by
      linarith
    have h2 : 1 - p_err * (1 + Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) ≤
        3 * α / Real.log (M : ℝ) + 1 / (2 * Real.log (M : ℝ)) := by
      have hrew : 1 - p_err - p_err / Real.sqrt (M : ℝ) =
          1 - p_err * (1 + Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) := by
        field_simp [hsM_pos.ne']; ring
      rw [hrew] at h1
      have hdiv := (le_div_iff₀ hlogM_pos).mpr h1
      have hrew2 : (3 * α + 1 / 2) / Real.log (M : ℝ) =
          3 * α / Real.log (M : ℝ) + 1 / (2 * Real.log (M : ℝ)) := by
        field_simp [hlogM_pos.ne']
      linarith
    have h3 : 1 - 3 * α / Real.log (M : ℝ) - 1 / (2 * Real.log (M : ℝ)) ≤
        p_err * ((1 + Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ)) := by
      have : p_err * (1 + Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) =
          p_err * ((1 + Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ)) by positivity)
    have hcancel :
        Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ)) *
          (p_err * ((1 + Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ))) = p_err := by
      field_simp [hsM_pos.ne', (show 1 + Real.sqrt (M : ℝ) ≠ 0 by positivity)]
    linarith

/-- Appendix F Eq. (F70): numerical specialization of Theorem 7 with `n = 8 m` (`m ≥ 1`),
`M = 2^m`, and `α* = n / 400`, establishing the exact `1 / 20` misclassification lower bound. -/
theorem fano_eqF70_one_twentieth {m : ℕ} (hm : 1 ≤ m) :
    let M : ℕ := 2 ^ m
    let α : ℝ := ((8 * m : ℕ) : ℝ) / 400
    (1 / 20 : ℝ) ≤
      (Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ))) *
        (1 - 3 * α / Real.log (M : ℝ) - 1 / (2 * Real.log (M : ℝ))) := by
  intro M α
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by
    have : 2 ≤ M := by
      change 2 ≤ 2 ^ m
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    exact_mod_cast this
  have hsM_ge1 : 1 ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hpref : (1 / 2 : ℝ) ≤ Real.sqrt (M : ℝ) / (1 + Real.sqrt (M : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hlogM : Real.log (M : ℝ) = (m : ℝ) * Real.log 2 := by
    change Real.log ((2 ^ m : ℕ) : ℝ) = _
    push_cast
    exact Real.log_pow 2 m
  have hlog2_gt : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by rw [hlogM]; positivity
  have hterm1 : 3 * α / Real.log (M : ℝ) = 3 / (50 * Real.log 2) := by
    dsimp only [α]
    rw [hlogM]
    push_cast
    field_simp [hm_pos.ne', (show Real.log 2 ≠ 0 by linarith)]
    ring
  have hterm2 : 1 / (2 * Real.log (M : ℝ)) ≤ 1 / (2 * Real.log 2) := by
    rw [hlogM]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hinner : (1 / 10 : ℝ) ≤ 1 - 3 * α / Real.log (M : ℝ) - 1 / (2 * Real.log (M : ℝ)) := by
    rw [hterm1]
    have h1 : 3 / (50 * Real.log 2) < (1 / 10 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : 1 / (2 * Real.log 2) < (4 / 5 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  nlinarith

/-! ### Part 4: Hard Packing Construction `σ, ω, ρ^(j)` (Appendix F, Eqs. (F58)–(F65)) -/

/-- Single-qubit state `σ = (1/2)(I - √γ X + √(1 - γ) Y)` (Appendix F, Eq. (F58)). -/
def sigmaState (γ : ℝ) : Operator 2 :=
  let a : ℂ := ((1 / 2 : ℝ) : ℂ)
  let x : ℂ := ((Real.sqrt γ / 2 : ℝ) : ℂ)
  let y : ℂ := ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ)
  !![a, -x - Complex.I * y; -x + Complex.I * y, a]

/-- Single-qubit state `ω = (1/2)(I + √γ X + √(1 - γ) Y)` (Appendix F, Eq. (F58)). -/
def omegaState (γ : ℝ) : Operator 2 :=
  let a : ℂ := ((1 / 2 : ℝ) : ℂ)
  let x : ℂ := ((Real.sqrt γ / 2 : ℝ) : ℂ)
  let y : ℂ := ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ)
  !![a, x - Complex.I * y; x + Complex.I * y, a]

/-- Exact agreement of `sigmaState` and `omegaState` with the Pauli expansion Eq. (F58). -/
theorem sigmaState_omegaState_eqF58 (γ : ℝ) :
    sigmaState γ =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • normPauli 0 -
        ((Real.sqrt 2 * Real.sqrt γ / 2 : ℝ) : ℂ) • normPauli 1 +
        ((Real.sqrt 2 * Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) • normPauli 2 ∧
    omegaState γ =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • normPauli 0 +
        ((Real.sqrt 2 * Real.sqrt γ / 2 : ℝ) : ℂ) • normPauli 1 +
        ((Real.sqrt 2 * Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) • normPauli 2 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaState, omegaState, normPauli] <;>
      (ring_nf; simp only [mul_assoc, hs2, mul_one]; try ring))

/-- Machine-checked erratum witness for Definition 4 (p. 32): Eq. (F48) specifies real tensor cores
`G_k ∈ ℝ^{r_{k-1} × 2 × 2 × r_k}`, yet for every `γ < 1` the states `σ, ω` in Eq. (F58) have
strictly nonzero imaginary off-diagonal entry `-(1/2) √(1 - γ) ≠ 0`, so no real computational-basis
tensor train can evaluate to `σ` or `ω`. Complex computational-basis cores (as in `ComplexTT`) or
real Pauli-basis cores resolve the inconsistency while keeping bond rank `1`. -/
theorem sigmaState_nonreal_entry {γ : ℝ} (hγ : γ < 1) :
    (sigmaState γ 0 1).im ≠ 0 ∧ (omegaState γ 0 1).im ≠ 0 := by
  have hpos : 0 < Real.sqrt (1 - γ) / 2 := by
    have : 0 < 1 - γ := by linarith
    positivity
  constructor
  · simp [sigmaState]; linarith
  · simp [omegaState]; linarith

/-- Rank-1 factorization `σ = v_σᴴ v_σ` and `ω = v_ωᴴ v_ω` proving pure density-operator
properties (`PosSemidef`, trace 1, idempotence, and `‖σ‖_F = ‖ω‖_F = 1`). -/
theorem sigmaState_isPureDensityOperator {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsPureDensityOperator (sigmaState γ) ∧ frobNorm (sigmaState γ) = 1 := by
  let s : ℝ := Real.sqrt (1 / 2 : ℝ)
  let c : ℂ := -((Real.sqrt γ : ℝ) : ℂ) - Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)
  let v : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j =>
    match j with
    | ⟨0, _⟩ => (s : ℂ)
    | ⟨1, _⟩ => (s : ℂ) * c
  have hs2 : ((s : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  have hcc : star c * c = 1 := by
    dsimp only [c]
    simp only [Complex.star_def, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    have h1 : ((Real.sqrt γ : ℝ) : ℂ) ^ 2 = (γ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hγ0]
    have h2 : ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 2 = ((1 - γ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    rw [h1, h2]
    push_cast; ring
  have hfac : sigmaState γ = vᴴ * v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaState, v, c, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · rw [← sq, hs2]; norm_num
    · rw [← mul_assoc, ← sq, hs2]; push_cast; ring
    · have hrew :
          (s : ℂ) * (-((Real.sqrt γ : ℝ) : ℂ) + Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) * (s : ℂ) =
            (s : ℂ) ^ 2 * (-((Real.sqrt γ : ℝ) : ℂ) + Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) := by ring
      rw [hrew, hs2]; push_cast; ring
    · have hrew :
          (s : ℂ) * (-((Real.sqrt γ : ℝ) : ℂ) + Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) *
            ((s : ℂ) * (-((Real.sqrt γ : ℝ) : ℂ) - Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ))) =
            (s : ℂ) ^ 2 * (star c * c) := by
        dsimp only [c]
        simp only [Complex.star_def, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hrew, hs2, hcc, mul_one]; norm_num
  have hpsd : (sigmaState γ).PosSemidef := by
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self v
  have htr : Matrix.trace (sigmaState γ) = 1 := by
    simp [sigmaState, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hvv : v * vᴴ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.star_def, map_mul, Complex.conj_ofReal]
    have h1 : (s : ℂ) * (s : ℂ) + (s : ℂ) * c * ((s : ℂ) * starRingEnd ℂ c) =
        (s : ℂ) ^ 2 * (1 + star c * c) := by
      rw [Complex.star_def]; ring
    rw [h1, hs2, hcc]; norm_num
  have hidem : sigmaState γ * sigmaState γ = sigmaState γ := by
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc v vᴴ v, hvv, Matrix.one_mul]
  have hf1 : frobNorm (sigmaState γ) = 1 := by
    unfold frobNorm frobNormSq hsInner
    rw [hpsd.1.eq, hidem, htr, Complex.one_re, Real.sqrt_one]
  exact ⟨⟨⟨hpsd, htr⟩, hidem⟩, hf1⟩

theorem omegaState_isPureDensityOperator {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsPureDensityOperator (omegaState γ) ∧ frobNorm (omegaState γ) = 1 := by
  let s : ℝ := Real.sqrt (1 / 2 : ℝ)
  let c : ℂ := ((Real.sqrt γ : ℝ) : ℂ) - Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)
  let v : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j =>
    match j with
    | ⟨0, _⟩ => (s : ℂ)
    | ⟨1, _⟩ => (s : ℂ) * c
  have hs2 : ((s : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  have hcc : star c * c = 1 := by
    dsimp only [c]
    simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    have h1 : ((Real.sqrt γ : ℝ) : ℂ) ^ 2 = (γ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hγ0]
    have h2 : ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 2 = ((1 - γ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    rw [h1, h2]
    push_cast; ring
  have hfac : omegaState γ = vᴴ * v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [omegaState, v, c, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · rw [← sq, hs2]; norm_num
    · rw [← mul_assoc, ← sq, hs2]; push_cast; ring
    · have hrew :
          (s : ℂ) * (((Real.sqrt γ : ℝ) : ℂ) + Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) * (s : ℂ) =
            (s : ℂ) ^ 2 * (((Real.sqrt γ : ℝ) : ℂ) + Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) := by ring
      rw [hrew, hs2]; push_cast; ring
    · have hrew :
          (s : ℂ) * (((Real.sqrt γ : ℝ) : ℂ) + Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) *
            ((s : ℂ) * (((Real.sqrt γ : ℝ) : ℂ) - Complex.I * ((Real.sqrt (1 - γ) : ℝ) : ℂ))) =
            (s : ℂ) ^ 2 * (star c * c) := by
        dsimp only [c]
        simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hrew, hs2, hcc, mul_one]; norm_num
  have hpsd : (omegaState γ).PosSemidef := by
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self v
  have htr : Matrix.trace (omegaState γ) = 1 := by
    simp [omegaState, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hvv : v * vᴴ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.star_def, map_mul, Complex.conj_ofReal]
    have h1 : (s : ℂ) * (s : ℂ) + (s : ℂ) * c * ((s : ℂ) * starRingEnd ℂ c) =
        (s : ℂ) ^ 2 * (1 + star c * c) := by
      rw [Complex.star_def]; ring
    rw [h1, hs2, hcc]; norm_num
  have hidem : omegaState γ * omegaState γ = omegaState γ := by
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc v vᴴ v, hvv, Matrix.one_mul]
  have hf1 : frobNorm (omegaState γ) = 1 := by
    unfold frobNorm frobNormSq hsInner
    rw [hpsd.1.eq, hidem, htr, Complex.one_re, Real.sqrt_one]
  exact ⟨⟨⟨hpsd, htr⟩, hidem⟩, hf1⟩

/-- Appendix F Eq. (F64): exact Hilbert–Schmidt inner product `⟨σ, ω⟩_F = 1 - γ`. -/
theorem hsInner_sigma_omega {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    hsInner (sigmaState γ) (omegaState γ) = ((1 - γ : ℝ) : ℂ) ∧
    hsInner (omegaState γ) (sigmaState γ) = ((1 - γ : ℝ) : ℂ) := by
  have h1 : ((Real.sqrt γ : ℝ) : ℂ) ^ 2 = (γ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hγ0]
  have h2 : ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 2 = ((1 - γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have hso : hsInner (sigmaState γ) (omegaState γ) = ((1 - γ : ℝ) : ℂ) := by
    rw [hsInner_eq_sum]
    simp [sigmaState, omegaState, Fin.sum_univ_two, map_ofNat]
    ring_nf
    rw [Complex.I_sq, h1, h2]
    push_cast; ring
  refine ⟨hso, ?_⟩
  rw [← hsInner_conj_symm, hso]
  simp

/-- Appendix F Eq. (F60): `n`-qubit packing density matrix `ρ^(τ)` associated with binary string
`τ : Fin n → Bool`, placing `σ` where `τ_ℓ = true` and `ω` where `τ_ℓ = false`. -/
def packingState (n : ℕ) (γ : ℝ) (τ : Fin n → Bool) : Operator (2 ^ n) :=
  productDensity n fun ℓ => if τ ℓ then sigmaState γ else omegaState γ

/-- Appendix F Eqs. (F61)–(F62): every packing state `ρ^(τ)` belongs to `M_n(r, 1)` for `n ≥ 1`,
`r ≥ 2`, `0 ≤ γ ≤ 1`, and satisfies `‖ρ^(τ)‖_F = 1`. -/
theorem packingState_inTTClass {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (τ : Fin n → Bool) :
    InTTClass n r 1 (packingState n γ τ) ∧ frobNorm (packingState n γ τ) = 1 := by
  have hsig := sigmaState_isPureDensityOperator hγ0 hγ1
  have homg := omegaState_isPureDensityOperator hγ0 hγ1
  refine ⟨productDensity_inTTClass hn hr _
    (fun ℓ => by by_cases h : τ ℓ <;> simp [h, hsig.1.1, homg.1.1])
    (fun ℓ => by by_cases h : τ ℓ <;> simp [h, hsig.2, homg.2]), ?_⟩
  unfold frobNorm frobNormSq packingState
  rw [hsInner_productDensity]
  have hfac : ∀ ℓ : Fin n,
      hsInner (if τ ℓ then sigmaState γ else omegaState γ)
        (if τ ℓ then sigmaState γ else omegaState γ) = 1 := by
    intro ℓ
    by_cases h : τ ℓ
    · simp only [h, ite_true]
      unfold hsInner
      rw [hsig.1.1.1.1.eq, hsig.1.2, hsig.1.1.2]
    · simp only [h, Bool.false_eq_true, ite_false]
      unfold hsInner
      rw [homg.1.1.1.1.eq, homg.1.2, homg.1.1.2]
  simp [hfac]

/-- Appendix F Eq. (F63): exact squared Frobenius separation between two packing states,
`‖ρ^(τ₁) - ρ^(τ₂)‖_F² = 2 - 2 (1 - γ)^{d_H(τ₁, τ₂)}`. -/
theorem packingState_frobNormSq_sub {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (τ₁ τ₂ : Fin n → Bool) :
    frobNormSq (packingState n γ τ₁ - packingState n γ τ₂) =
      2 - 2 * (1 - γ) ^ bitHammingDist τ₁ τ₂ := by
  have hsig := sigmaState_isPureDensityOperator hγ0 hγ1
  have homg := omegaState_isPureDensityOperator hγ0 hγ1
  have hso := hsInner_sigma_omega hγ0 hγ1
  have hnorm1 : frobNormSq (packingState n γ τ₁) = 1 := by
    unfold frobNormSq packingState
    rw [hsInner_productDensity]
    have hfac : ∀ ℓ : Fin n,
        hsInner (if τ₁ ℓ then sigmaState γ else omegaState γ)
          (if τ₁ ℓ then sigmaState γ else omegaState γ) = 1 := fun ℓ => by
      by_cases h : τ₁ ℓ <;> simp only [h, Bool.false_eq_true, ite_true, ite_false, hsInner]
      · rw [hsig.1.1.1.1.eq, hsig.1.2, hsig.1.1.2]
      · rw [homg.1.1.1.1.eq, homg.1.2, homg.1.1.2]
    simp [hfac]
  have hnorm2 : frobNormSq (packingState n γ τ₂) = 1 := by
    unfold frobNormSq packingState
    rw [hsInner_productDensity]
    have hfac : ∀ ℓ : Fin n,
        hsInner (if τ₂ ℓ then sigmaState γ else omegaState γ)
          (if τ₂ ℓ then sigmaState γ else omegaState γ) = 1 := fun ℓ => by
      by_cases h : τ₂ ℓ <;> simp only [h, Bool.false_eq_true, ite_true, ite_false, hsInner]
      · rw [hsig.1.1.1.1.eq, hsig.1.2, hsig.1.1.2]
      · rw [homg.1.1.1.1.eq, homg.1.2, homg.1.1.2]
    simp [hfac]
  have hcross : hsInner (packingState n γ τ₁) (packingState n γ τ₂) =
      (((1 - γ) ^ bitHammingDist τ₁ τ₂ : ℝ) : ℂ) := by
    unfold packingState
    rw [hsInner_productDensity]
    have hfac : ∀ ℓ : Fin n,
        hsInner (if τ₁ ℓ then sigmaState γ else omegaState γ)
          (if τ₂ ℓ then sigmaState γ else omegaState γ) =
        if τ₁ ℓ ≠ τ₂ ℓ then ((1 - γ : ℝ) : ℂ) else 1 := by
      intro ℓ
      cases h1 : τ₁ ℓ <;> cases h2 : τ₂ ℓ <;> simp only [Bool.false_eq_true, ne_eq,
        not_false_eq_true, not_true_eq_false, ite_true, ite_false]
      · unfold hsInner; rw [homg.1.1.1.1.eq, homg.1.2, homg.1.1.2]
      · exact hso.2
      · exact hso.1
      · unfold hsInner; rw [hsig.1.1.1.1.eq, hsig.1.2, hsig.1.1.2]
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    push_cast
    rfl
  rw [frobNormSq_sub, hnorm1, hnorm2, hcross, Complex.ofReal_re]
  ring

/-- Auxiliary Bonferroni inequality used in Appendix F Eq. (F65) (p. 36):
for every `k : ℕ` and `t ≥ 0` with `k * t ≤ 1`, `(1 - t)^k ≤ 1 - k * t / 2`. -/
theorem pow_one_sub_le_one_sub_half_mul (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (hkt : (k : ℝ) * t ≤ 1) :
    (1 - t) ^ k ≤ 1 - (k : ℝ) * t / 2 := by
  have hbonf : ∀ m : ℕ, (m : ℝ) * t ≤ 1 →
      (1 - t) ^ m ≤ 1 - (m : ℝ) * t + ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmt
      have hmt_prev : (m : ℝ) * t ≤ 1 := by
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have h1mt : 0 ≤ 1 - t := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have hprev := ih hmt_prev
      calc
        (1 - t) ^ (m + 1) = (1 - t) ^ m * (1 - t) := pow_succ (1 - t) m
        _ ≤ (1 - (m : ℝ) * t + ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 2) * (1 - t) :=
          mul_le_mul_of_nonneg_right hprev h1mt
        _ = 1 - ((m + 1 : ℕ) : ℝ) * t + (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * t ^ 2 -
              ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 3 := by push_cast; ring
        _ ≤ 1 - ((m + 1 : ℕ) : ℝ) * t + (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * t ^ 2 := by
          have hnn : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 3 := by
            cases m with
            | zero => simp
            | succ r =>
              have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              have hm1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
              have : 0 ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / 2 := by nlinarith
              exact mul_nonneg this (pow_nonneg ht0 3)
          linarith
  have h1 := hbonf k hkt
  have h2 : ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2 ≤ (k : ℝ) * t / 2 := by
    have hk_sub : ((k : ℝ) - 1) * t ≤ 1 := by nlinarith
    have hkt_nn : 0 ≤ (k : ℝ) * t := by positivity
    nlinarith
  linarith

/-- Appendix F Eq. (F65): pairwise Frobenius separation of the VG packing states:
for `n = 8 m` (`m ≥ 1`), `B ≥ n`, `γ = 1 / (1600 B)`, and `d_H(τ₁, τ₂) ≥ m`,
`‖ρ^(τ₁) - ρ^(τ₂)‖_F² ≥ γ n / 8` (hence `‖ρ^(τ₁) - ρ^(τ₂)‖_F ≥ √(γ n / 8)`). -/
theorem packingState_separation_eqF65 {m B : ℕ} (hm : 1 ≤ m) (hB : 8 * m ≤ B)
    {τ₁ τ₂ : Fin (8 * m) → Bool} (hdist : m ≤ bitHammingDist τ₁ τ₂) :
    let γ : ℝ := 1 / (1600 * (B : ℝ))
    γ * ((8 * m : ℕ) : ℝ) / 8 ≤ frobNormSq (packingState (8 * m) γ τ₁ - packingState (8 * m) γ τ₂) ∧
    Real.sqrt (γ * ((8 * m : ℕ) : ℝ) / 8) ≤ frobNorm (packingState (8 * m) γ τ₁ - packingState (8 * m) γ τ₂) := by
  intro γ
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hγ0 : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγ1 : γ ≤ 1 := by
    dsimp only [γ]
    rw [div_le_one (by positivity)]
    have : (8 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 8 ≤ B by omega)
    linarith
  have hmt : (m : ℝ) * γ ≤ 1 := by
    dsimp only [γ]
    rw [mul_one_div, div_le_one (by positivity)]
    have : (8 * m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hpow_le : (1 - γ) ^ bitHammingDist τ₁ τ₂ ≤ (1 - γ) ^ m :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hdist
  have hbonf := pow_one_sub_le_one_sub_half_mul m hγ0 hmt
  have hsq : γ * ((8 * m : ℕ) : ℝ) / 8 ≤
      frobNormSq (packingState (8 * m) γ τ₁ - packingState (8 * m) γ τ₂) := by
    rw [packingState_frobNormSq_sub hγ0 hγ1]
    have hrew : γ * ((8 * m : ℕ) : ℝ) / 8 = (m : ℝ) * γ := by push_cast; ring
    rw [hrew]
    linarith
  exact ⟨hsq, Real.sqrt_le_sqrt hsq⟩

/-! ### Part 5: Random Pauli Measurement Laws & KL Bound (Appendix F, Eqs. (F66)–(F69)) -/

/-- Single-qubit random Pauli basis (`0 = X, 1 = Y, 2 = Z`, uniform `1/3`) and outcome
(`false = +1, true = -1`) Born distribution for `sigmaState γ` (`0 < γ < 1`):
- `X` basis: `((1 - √γ)/2, (1 + √γ)/2)`
- `Y` basis: `((1 + √(1 - γ))/2, (1 - √(1 - γ))/2)`
- `Z` basis: `(1/2, 1/2)`. -/
def singleQubitPauliLawSigma (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : FinDist (Fin 3 × Bool) where
  prob bs :=
    match bs.1, bs.2 with
    | ⟨0, _⟩, false => (1 / 3 : ℝ) * ((1 - Real.sqrt γ) / 2)
    | ⟨0, _⟩, true  => (1 / 3 : ℝ) * ((1 + Real.sqrt γ) / 2)
    | ⟨1, _⟩, false => (1 / 3 : ℝ) * ((1 + Real.sqrt (1 - γ)) / 2)
    | ⟨1, _⟩, true  => (1 / 3 : ℝ) * ((1 - Real.sqrt (1 - γ)) / 2)
    | ⟨2, _⟩, false => (1 / 3 : ℝ) * (1 / 2)
    | ⟨2, _⟩, true  => (1 / 3 : ℝ) * (1 / 2)
  nonneg bs := by
    have hs1 : Real.sqrt γ ≤ 1 := by rw [Real.sqrt_le_one]; exact hγ1
    have hs2 : Real.sqrt (1 - γ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have hs1_nn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
    have hs2_nn : 0 ≤ Real.sqrt (1 - γ) := Real.sqrt_nonneg _
    rcases bs with ⟨b, s⟩
    fin_cases b <;> cases s <;> dsimp only <;> nlinarith
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fintype.sum_bool]
    ring

/-- Single-qubit random Pauli measurement Born distribution for `omegaState γ`:
identical to `sigmaState γ` in `Y` and `Z` bases, and swapped in the `X` basis. -/
def singleQubitPauliLawOmega (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : FinDist (Fin 3 × Bool) where
  prob bs :=
    match bs.1, bs.2 with
    | ⟨0, _⟩, false => (1 / 3 : ℝ) * ((1 + Real.sqrt γ) / 2)
    | ⟨0, _⟩, true  => (1 / 3 : ℝ) * ((1 - Real.sqrt γ) / 2)
    | ⟨1, _⟩, false => (1 / 3 : ℝ) * ((1 + Real.sqrt (1 - γ)) / 2)
    | ⟨1, _⟩, true  => (1 / 3 : ℝ) * ((1 - Real.sqrt (1 - γ)) / 2)
    | ⟨2, _⟩, false => (1 / 3 : ℝ) * (1 / 2)
    | ⟨2, _⟩, true  => (1 / 3 : ℝ) * (1 / 2)
  nonneg bs := by
    have hs1 : Real.sqrt γ ≤ 1 := by rw [Real.sqrt_le_one]; exact hγ1
    have hs2 : Real.sqrt (1 - γ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have hs1_nn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
    have hs2_nn : 0 ≤ Real.sqrt (1 - γ) := Real.sqrt_nonneg _
    rcases bs with ⟨b, s⟩
    fin_cases b <;> cases s <;> dsimp only <;> nlinarith
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fintype.sum_bool]
    ring

/-- Verification that `singleQubitPauliLawSigma` and `singleQubitPauliLawOmega` match the exact
quantum Born rule `(1/3) · (1 + (±1) Re Tr(P_b ρ)) / 2` on `sigmaState γ` and `omegaState γ`. -/
theorem singleQubitPauliLaw_matches_born {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∀ (b : Fin 3) (s : Bool),
      (singleQubitPauliLawSigma γ hγ0 hγ1).prob (b, s) =
        (1 / 3 : ℝ) * ((1 + (if s then -1 else 1) *
          (Real.sqrt 2 * (hsInner (normPauli b.succ) (sigmaState γ)).re)) / 2)) ∧
    (∀ (b : Fin 3) (s : Bool),
      (singleQubitPauliLawOmega γ hγ0 hγ1).prob (b, s) =
        (1 / 3 : ℝ) * ((1 + (if s then -1 else 1) *
          (Real.sqrt 2 * (hsInner (normPauli b.succ) (omegaState γ)).re)) / 2)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpauli := sigmaState_omegaState_eqF58 γ
  have hre : ∀ (b : Fin 3),
      Real.sqrt 2 * (hsInner (normPauli b.succ) (sigmaState γ)).re =
        match b with | ⟨0, _⟩ => -Real.sqrt γ | ⟨1, _⟩ => Real.sqrt (1 - γ) | ⟨2, _⟩ => 0 := by
    intro b
    rw [hpauli.1, hsInner_add_right, hsInner_sub_right, hsInner_smul_right, hsInner_smul_right,
      hsInner_smul_right, normPauli_hsInner, normPauli_hsInner, normPauli_hsInner]
    fin_cases b
    · simp; ring_nf; rw [hs2]; ring
    · simp; ring_nf; rw [hs2]; ring
    · simp
  have hreO : ∀ (b : Fin 3),
      Real.sqrt 2 * (hsInner (normPauli b.succ) (omegaState γ)).re =
        match b with | ⟨0, _⟩ => Real.sqrt γ | ⟨1, _⟩ => Real.sqrt (1 - γ) | ⟨2, _⟩ => 0 := by
    intro b
    rw [hpauli.2, hsInner_add_right, hsInner_add_right, hsInner_smul_right, hsInner_smul_right,
      hsInner_smul_right, normPauli_hsInner, normPauli_hsInner, normPauli_hsInner]
    fin_cases b
    · simp; ring_nf; rw [hs2]; ring
    · simp; ring_nf; rw [hs2]; ring
    · simp
  refine ⟨fun b s => ?_, fun b s => ?_⟩
  · rw [hre b]; fin_cases b <;> cases s <;> simp [singleQubitPauliLawSigma] <;> ring
  · rw [hreO b]; fin_cases b <;> cases s <;> simp [singleQubitPauliLawOmega] <;> ring

theorem singleQubitPauliLaw_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ bs, 0 < (singleQubitPauliLawSigma γ hγ0.le hγ1.le).prob bs) ∧
    (∀ bs, 0 < (singleQubitPauliLawOmega γ hγ0.le hγ1.le).prob bs) := by
  have hs1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hs2 : Real.sqrt (1 - γ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hs1_nn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hs2_nn : 0 ≤ Real.sqrt (1 - γ) := Real.sqrt_nonneg _
  constructor <;> (intro ⟨b, s⟩; fin_cases b <;> cases s <;>
    dsimp [singleQubitPauliLawSigma, singleQubitPauliLawOmega] <;> nlinarith)

/-- Elementary logarithmic inequality used in Appendix F Eq. (F68) (p. 37):
for every `t ∈ [0, 1)`, `log((1 + t) / (1 - t)) ≤ 2 t / (1 - t²)`. -/
theorem log_one_add_div_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t ^ 2) := by
  let f : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - Real.log (1 + x) + Real.log (1 - x)
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    intro x hx
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    exact ((((continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub (continuousAt_id.pow 2)) h1x2).sub
      ((continuousAt_const.add continuousAt_id).log h1px)).add
      ((continuousAt_const.sub continuousAt_id).log h1mx)).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt f (4 * x ^ 2 / (1 - x ^ 2) ^ 2) (interior (Set.Ico (0 : ℝ) 1)) x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have hdq : HasDerivAt (fun y : ℝ => 2 * y / (1 - y ^ 2))
        ((2 * (1 - x ^ 2) - (2 * x) * (-(2 * x))) / (1 - x ^ 2) ^ 2) x :=
      hd1.div hd2 h1x2
    have hdl1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1px
      simpa [one_div] using this
    have hdl2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1mx
      simpa using this
    have htot := (hdq.sub hdl1).add hdl2
    have hval :
        (2 * (1 - x ^ 2) - 2 * x * -(2 * x)) / (1 - x ^ 2) ^ 2 - 1 / (1 + x) + -1 / (1 - x) =
          4 * x ^ 2 / (1 - x ^ 2) ^ 2 := by
      field_simp [h1px, h1mx, h1x2]
      ring
    rw [hval] at htot
    exact htot.hasDerivWithinAt
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv (fun x _ => by positivity)
  have hf0 : f 0 = 0 := by simp [f]
  have hft : f 0 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hf0] at hft
  have hdiv : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [f] at hft
  linarith

/-- Appendix F Eq. (F68): exact Bernoulli KL computation and `≤ 2 γ / (1 - γ) ≤ 4 γ` bound
for `0 < γ ≤ 1/2`. -/
theorem bernoulliKL_eqF68 {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2) :
    bernoulliKL ((1 - Real.sqrt γ) / 2) ((1 + Real.sqrt γ) / 2) =
      Real.sqrt γ * Real.log ((1 + Real.sqrt γ) / (1 - Real.sqrt γ)) ∧
    bernoulliKL ((1 - Real.sqrt γ) / 2) ((1 + Real.sqrt γ) / 2) ≤ 2 * γ / (1 - γ) ∧
    2 * γ / (1 - γ) ≤ 4 * γ := by
  have hs_nn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hs_lt1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h1ms : 0 < 1 - Real.sqrt γ := by linarith
  have h1ps : 0 < 1 + Real.sqrt γ := by linarith
  have heq : bernoulliKL ((1 - Real.sqrt γ) / 2) ((1 + Real.sqrt γ) / 2) =
      Real.sqrt γ * Real.log ((1 + Real.sqrt γ) / (1 - Real.sqrt γ)) := by
    unfold bernoulliKL klTerm
    have hsub1 : 1 - (1 - Real.sqrt γ) / 2 = (1 + Real.sqrt γ) / 2 := by ring
    have hsub2 : 1 - (1 + Real.sqrt γ) / 2 = (1 - Real.sqrt γ) / 2 := by ring
    rw [hsub1, hsub2, ite_eq_right (fun h => (show (1 - Real.sqrt γ) / 2 ≠ 0 by positivity) h),
      ite_eq_right (fun h => (show (1 + Real.sqrt γ) / 2 ≠ 0 by positivity) h),
      Real.log_div h1ms.ne' (by norm_num), Real.log_div h1ps.ne' (by norm_num),
      Real.log_div h1ps.ne' h1ms.ne']
    ring
  have h1 : Real.sqrt γ * Real.log ((1 + Real.sqrt γ) / (1 - Real.sqrt γ)) ≤ 2 * γ / (1 - γ) := by
    have hlog := log_one_add_div_one_sub_le hs_nn hs_lt1
    have hmul := mul_le_mul_of_nonneg_left hlog hs_nn
    have hrew : Real.sqrt γ * (2 * Real.sqrt γ / (1 - Real.sqrt γ ^ 2)) = 2 * γ / (1 - γ) := by
      rw [Real.sq_sqrt hγ0.le]
      have : Real.sqrt γ * (2 * Real.sqrt γ) = 2 * (Real.sqrt γ ^ 2) := by ring
      rw [mul_div_assoc', this, Real.sq_sqrt hγ0.le]
    rwa [hrew] at hmul
  have h2 : 2 * γ / (1 - γ) ≤ 4 * γ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact ⟨heq, heq ▸ h1, h2⟩

/-- Exact single-qubit random Pauli KL divergence between `σ` and `ω`:
`Y` and `Z` bases match identically, so `D_KL = (1/3) D_KL(Ber((1-√γ)/2), Ber((1+√γ)/2)) ≤ 4 γ`. -/
theorem kl_singleQubitPauli_sigma_omega {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2) :
    kl (singleQubitPauliLawSigma γ hγ0.le (by linarith))
        (singleQubitPauliLawOmega γ hγ0.le (by linarith)) =
      (1 / 3 : ℝ) * bernoulliKL ((1 - Real.sqrt γ) / 2) ((1 + Real.sqrt γ) / 2) ∧
    kl (singleQubitPauliLawSigma γ hγ0.le (by linarith))
        (singleQubitPauliLawOmega γ hγ0.le (by linarith)) ≤ 4 * γ := by
  have hs_lt1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h1ms : 0 < 1 - Real.sqrt γ := by linarith
  have h1ps : 0 < 1 + Real.sqrt γ := by positivity
  have hkl_eq :
      kl (singleQubitPauliLawSigma γ hγ0.le (by linarith))
          (singleQubitPauliLawOmega γ hγ0.le (by linarith)) =
        (1 / 3 : ℝ) * bernoulliKL ((1 - Real.sqrt γ) / 2) ((1 + Real.sqrt γ) / 2) := by
    unfold kl
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fintype.sum_bool, singleQubitPauliLawSigma,
      singleQubitPauliLawOmega, sub_self, mul_zero, add_zero]
    unfold bernoulliKL klTerm
    have hsub1 : 1 - (1 - Real.sqrt γ) / 2 = (1 + Real.sqrt γ) / 2 := by ring
    have hsub2 : 1 - (1 + Real.sqrt γ) / 2 = (1 - Real.sqrt γ) / 2 := by ring
    rw [hsub1, hsub2, ite_eq_right (fun h => (show (1 - Real.sqrt γ) / 2 ≠ 0 by positivity) h),
      ite_eq_right (fun h => (show (1 + Real.sqrt γ) / 2 ≠ 0 by positivity) h),
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring
  have hf68 := bernoulliKL_eqF68 hγ0 hγ_half
  have hnn : 0 ≤ bernoulliKL ((1 - Real.sqrt γ) / 2) ((1 + Real.sqrt γ) / 2) := by
    rw [hf68.1]
    have hge1 : 1 ≤ (1 + Real.sqrt γ) / (1 - Real.sqrt γ) := (one_le_div h1ms).mpr (by linarith [Real.sqrt_nonneg γ])
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hge1)
  refine ⟨hkl_eq, ?_⟩
  rw [hkl_eq]
  linarith [hf68.2.1, hf68.2.2]

/-- Heterogeneous product KL additivity (Appendix F Eq. (F67)):
`D_KL(∏_{ℓ=1}^n p_ℓ ‖ ∏_{ℓ=1}^n q_ℓ) = ∑_{ℓ=1}^n D_KL(p_ℓ ‖ q_ℓ)`. -/
theorem kl_independentSampleLaw {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (p q : Fin n → FinDist X) (hp : ∀ ℓ x, 0 < (p ℓ).prob x) (hq : ∀ ℓ x, 0 < (q ℓ).prob x) :
    kl (independentSampleLaw p) (independentSampleLaw q) = ∑ ℓ : Fin n, kl (p ℓ) (q ℓ) := by
  have hlog : ∀ w : Fin n → X,
      Real.log ((independentSampleLaw p).prob w) - Real.log ((independentSampleLaw q).prob w) =
        ∑ ℓ : Fin n, (Real.log ((p ℓ).prob (w ℓ)) - Real.log ((q ℓ).prob (w ℓ))) := by
    intro w
    change Real.log (∏ ℓ, (p ℓ).prob (w ℓ)) - Real.log (∏ ℓ, (q ℓ).prob (w ℓ)) = _
    rw [Real.log_prod (fun ℓ _ => (hp ℓ _).ne'), Real.log_prod (fun ℓ _ => (hq ℓ _).ne'),
      Finset.sum_sub_distrib]
  calc
    kl (independentSampleLaw p) (independentSampleLaw q)
        = ∑ ℓ : Fin n, ∑ w : Fin n → X, (independentSampleLaw p).prob w *
            (Real.log ((p ℓ).prob (w ℓ)) - Real.log ((q ℓ).prob (w ℓ))) := by
      simp only [kl, hlog, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ ℓ : Fin n, kl (p ℓ) (q ℓ) := by
      apply Finset.sum_congr rfl
      intro ℓ _
      exact independentSampleLaw_expect_coord p ℓ
        (fun x => Real.log ((p ℓ).prob x) - Real.log ((q ℓ).prob x))

/-- Single-shot `n`-qubit random Pauli measurement distribution for packing state `ρ^(τ)` (Eq. (F66)). -/
def multiQubitPauliLaw (n : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (τ : Fin n → Bool) :
    FinDist (Fin n → Fin 3 × Bool) :=
  independentSampleLaw fun ℓ =>
    if τ ℓ then singleQubitPauliLawSigma γ hγ0 hγ1 else singleQubitPauliLawOmega γ hγ0 hγ1

/-- `B`-shot i.i.d. random Pauli shadow dataset law `P_τ = (P_single(ρ^(τ)))^{⊗ B}` (Eq. (F66)). -/
def shadowDatasetLaw (n B : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (τ : Fin n → Bool) :
    FinDist (Fin B → Fin n → Fin 3 × Bool) :=
  records (multiQubitPauliLaw n hγ0 hγ1 τ) B

theorem shadowDatasetLaw_pos (n B : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (τ : Fin n → Bool)
    (D : Fin B → Fin n → Fin 3 × Bool) :
    0 < (shadowDatasetLaw n B hγ0.le hγ1.le τ).prob D := by
  have hsp := singleQubitPauliLaw_pos hγ0 hγ1
  change 0 < ∏ b : Fin B, ∏ ℓ : Fin n,
    (if τ ℓ then singleQubitPauliLawSigma γ hγ0.le hγ1.le
      else singleQubitPauliLawOmega γ hγ0.le hγ1.le).prob (D b ℓ)
  refine Finset.prod_pos fun b _ => Finset.prod_pos fun ℓ _ => ?_
  by_cases h : τ ℓ
  · simp [h, hsp.1]
  · simp [h, hsp.2]

/-- Appendix F Eqs. (F67)–(F69): exact `B`-shot `n`-qubit KL upper bound
`D_KL(P_τ ‖ P_0) ≤ 4 n B γ`, specializing at `γ = 1 / (1600 B)` to `≤ n / 400`. -/
theorem kl_shadowDatasetLaw_eqF69 (n B : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2)
    (τ : Fin n → Bool) :
    kl (shadowDatasetLaw n B hγ0.le (by linarith) τ)
        (shadowDatasetLaw n B hγ0.le (by linarith) (fun _ => false)) ≤
      4 * (n : ℝ) * (B : ℝ) * γ := by
  have hsp := singleQubitPauliLaw_pos hγ0 (by linarith : γ < 1)
  have hmp : ∀ (σ : Fin n → Bool) (x : Fin n → Fin 3 × Bool),
      0 < (multiQubitPauliLaw n hγ0.le (by linarith) σ).prob x := by
    intro σ x
    change 0 < ∏ ℓ : Fin n,
      (if σ ℓ then singleQubitPauliLawSigma γ hγ0.le (by linarith)
        else singleQubitPauliLawOmega γ hγ0.le (by linarith)).prob (x ℓ)
    refine Finset.prod_pos fun ℓ _ => ?_
    by_cases h : σ ℓ <;> simp [h, hsp.1, hsp.2]
  unfold shadowDatasetLaw
  rw [kl_records _ _ (hmp τ) (hmp (fun _ => false)) B]
  unfold multiQubitPauliLaw
  rw [kl_independentSampleLaw _ _
    (fun ℓ x => by by_cases h : τ ℓ <;> simp [h, hsp.1, hsp.2])
    (fun ℓ x => by simp [hsp.2])]
  have hsite : ∀ ℓ : Fin n,
      kl (if τ ℓ then singleQubitPauliLawSigma γ hγ0.le (by linarith)
            else singleQubitPauliLawOmega γ hγ0.le (by linarith))
         (singleQubitPauliLawOmega γ hγ0.le (by linarith)) ≤ 4 * γ := by
    intro ℓ
    by_cases h : τ ℓ
    · simp only [h, ite_true]
      exact (kl_singleQubitPauli_sigma_omega hγ0 hγ_half).2
    · simp only [h, Bool.false_eq_true, ite_false, kl_self]
      linarith
  have hsum : (∑ ℓ : Fin n,
      kl (if τ ℓ then singleQubitPauliLawSigma γ hγ0.le (by linarith)
            else singleQubitPauliLawOmega γ hγ0.le (by linarith))
         (if false = true then singleQubitPauliLawSigma γ hγ0.le (by linarith)
            else singleQubitPauliLawOmega γ hγ0.le (by linarith))) ≤ (n : ℝ) * (4 * γ) := by
    calc
      _ ≤ ∑ _ℓ : Fin n, (4 * γ) := Finset.sum_le_sum fun ℓ _ => by simpa using hsite ℓ
      _ = (n : ℝ) * (4 * γ) := by simp
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg B)
  linarith

/-! ### Part 6: Proposition 6 (Eq. (F50)), Proposition 2 / Remark 2, and Asymptotic Gap -/

/-- Markov's inequality for nonnegative observables on any finite distribution `FinDist Ω`. -/
theorem finDist_markov {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (t : ℝ) :
    t * eventMass p (fun ω => t ≤ f ω) ≤ p.expect f := by
  unfold eventMass FinDist.expect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hle : t ≤ f ω
  · simp only [hle, ite_true]
    nlinarith [p.nonneg ω]
  · simp only [hle, ite_false, mul_zero]
    exact mul_nonneg (p.nonneg ω) (hf ω)

/-- Appendix F Eq. (F71)–(F72): nearest-neighbor classifier reduction for a `δ`-separated packing.
For any estimator `Θ_hat` and any `δ`-separated family `ρ_0, …, ρ_M`, defining
`Ψ(D) ∈ argmin_j ‖Θ_hat(D) - ρ_j‖_F` ensures `Ψ(D) ≠ j ⇒ ‖Θ_hat(D) - ρ_j‖_F ≥ δ / 2`. -/
theorem nearestNeighbor_reduction_eqF72 {Ω : Type*} {d M : ℕ}
    (ρ : Fin (M + 1) → Operator d) {δ : ℝ}
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → δ ≤ frobNorm (ρ j - ρ k))
    (Θ_hat : Ω → Operator d) :
    ∃ Ψ : Ω → Fin (M + 1),
      ∀ (D : Ω) (j : Fin (M + 1)), Ψ D ≠ j → δ / 2 ≤ frobNorm (Θ_hat D - ρ j) := by
  have hex : ∀ D : Ω, ∃ k : Fin (M + 1),
      ∀ j : Fin (M + 1), frobNorm (Θ_hat D - ρ k) ≤ frobNorm (Θ_hat D - ρ j) := fun D => by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (M + 1)))
      (fun j => frobNorm (Θ_hat D - ρ j)) Finset.univ_nonempty
    exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩
  choose Ψ hΨ using hex
  refine ⟨Ψ, fun D j hne => ?_⟩
  have htri : frobNorm (ρ (Ψ D) - ρ j) ≤
      frobNorm (Θ_hat D - ρ (Ψ D)) + frobNorm (Θ_hat D - ρ j) := by
    have hsplit : ρ (Ψ D) - ρ j = (Θ_hat D - ρ j) - (Θ_hat D - ρ (Ψ D)) := by abel
    rw [hsplit]
    linarith [frobNorm_sub_le (Θ_hat D - ρ j) (Θ_hat D - ρ (Ψ D))]
  have h1 := hsep (Ψ D) j hne
  have h2 := hΨ D j
  linarith

/-- Appendix F, Proposition 6 (Formal version of the information-theoretic lower bound,
p. 32 Eq. (F50) & pp. 34–38 Eqs. (F58)–(F74)):
for every `n = 8 m` (`m ≥ 1`), random Pauli measurement budget `B ≥ n`, tensor-train rank bound
`r ≥ 2`, and EVERY estimator `Θ_hat : (Fin B → Fin n → Fin 3 × Bool) → Operator (2 ^ n)`, there
exists a packing density matrix `ρ = packingState n γ τ ∈ M_n(r, 1)` (with `γ = 1 / (1600 B)`)
such that
`𝔼_{P_τ}[‖Θ_hat(D) - ρ‖_F] ≥ (1 / 40) · √(n / (12800 B)) = Ω(√(n / B))`. -/
theorem proposition_6_minimax_lower_bound {m B r : ℕ} (hm : 1 ≤ m) (hB : 8 * m ≤ B) (hr : 2 ≤ r)
    (Θ_hat : (Fin B → Fin (8 * m) → Fin 3 × Bool) → Operator (2 ^ (8 * m))) :
    let n : ℕ := 8 * m
    let γ : ℝ := 1 / (1600 * (B : ℝ))
    ∃ (τ : Fin n → Bool) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1),
      InTTClass n r 1 (packingState n γ τ) ∧
      (1 / 40 : ℝ) * Real.sqrt ((n : ℝ) / (12800 * (B : ℝ))) ≤
        (shadowDatasetLaw n B hγ0 hγ1 τ).expect (fun D => frobNorm (Θ_hat D - packingState n γ τ)) := by
  intro n γ
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_half : γ ≤ 1 / 2 := by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (8 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 8 ≤ B by omega)
    linarith
  have hγ1 : γ < 1 := by linarith
  obtain ⟨τ, hτ0, hτsep⟩ := theorem_8_varshamov_gilbert hm
  let M : ℕ := 2 ^ m
  have hM2 : 2 ≤ M := by
    change 2 ≤ 2 ^ m
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  let ρ : Fin (M + 1) → Operator (2 ^ n) := fun j => packingState n γ (τ j)
  let P : Fin (M + 1) → FinDist (Fin B → Fin n → Fin 3 × Bool) :=
    fun j => shadowDatasetLaw n B hγ_pos.le hγ1.le (τ j)
  have hPpos : ∀ j D, 0 < (P j).prob D := fun j D =>
    shadowDatasetLaw_pos n B hγ_pos hγ1 (τ j) D
  let δ : ℝ := Real.sqrt (γ * (n : ℝ) / 8)
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hsep : ∀ j k : Fin (M + 1), j ≠ k → δ ≤ frobNorm (ρ j - ρ k) := fun j k hne =>
    (packingState_separation_eqF65 hm hB (hτsep j k hne)).2
  have hkl_avg : (∑ j : Fin M, kl (P j.succ) (P 0)) / (M : ℝ) ≤ (n : ℝ) / 400 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [div_le_iff₀ hMpos]
    calc
      ∑ j : Fin M, kl (P j.succ) (P 0)
          ≤ ∑ _j : Fin M, (4 * (n : ℝ) * (B : ℝ) * γ) := by
        apply Finset.sum_le_sum
        intro j _
        have hP0 : P 0 = shadowDatasetLaw n B hγ_pos.le (by linarith) (fun _ => false) := by
          dsimp only [P]
          rw [hτ0]
        rw [hP0]
        exact kl_shadowDatasetLaw_eqF69 n B hγ_pos hγ_half (τ j.succ)
      _ = ((n : ℝ) / 400) * (M : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [γ]
        field_simp [hB_pos.ne']
        ring
  obtain ⟨Ψ, hΨ⟩ := nearestNeighbor_reduction_eqF72 ρ hsep Θ_hat
  have hα_pos : 0 < (n : ℝ) / 400 := by
    have : 0 < n := by omega
    positivity
  obtain ⟨j, hj_fano⟩ := theorem_7_fano_method hM2 P hPpos hα_pos hkl_avg Ψ
  have h20 : (1 / 20 : ℝ) ≤ eventMass (P j) (fun D => Ψ D ≠ j) :=
    (fano_eqF70_one_twentieth hm).trans hj_fano
  have hmono : eventMass (P j) (fun D => Ψ D ≠ j) ≤
      eventMass (P j) (fun D => δ / 2 ≤ frobNorm (Θ_hat D - ρ j)) :=
    eventMass_mono (P j) fun D hne => hΨ D j hne
  have hmarkov := finDist_markov (P j) (fun D => frobNorm (Θ_hat D - ρ j))
    (fun D => frobNorm_nonneg _) (δ / 2)
  have hδ_eq : δ = Real.sqrt ((n : ℝ) / (12800 * (B : ℝ))) := by
    dsimp only [δ, γ]
    congr 1
    field_simp [hB_pos.ne']
    ring
  have hlb : (1 / 40 : ℝ) * Real.sqrt ((n : ℝ) / (12800 * (B : ℝ))) ≤
      (P j).expect (fun D => frobNorm (Θ_hat D - ρ j)) := by
    rw [← hδ_eq]
    have h1 : (δ / 2) * (1 / 20 : ℝ) ≤ (δ / 2) * eventMass (P j) (fun D => δ / 2 ≤ frobNorm (Θ_hat D - ρ j)) :=
      mul_le_mul_of_nonneg_left (h20.trans hmono) (by positivity)
    linarith
  exact ⟨τ j, hγ_pos.le, hγ1.le, (packingState_inTTClass (by omega) hr hγ_pos.le hγ1.le (τ j)).1, hlb⟩

/-- Section 2.2 Proposition 2 & Appendix F Remark 2 (pp. 5, 38):
inverting Proposition 6 shows that any random-Pauli estimator achieving worst-case expected
Frobenius error `≤ ε` over `M_n(r, 1)` (`n = 8 m ≥ 8`, `r ≥ 2`, `B ≥ n`) requires at least
`B ≥ n / (20480000 ε²) = Ω(n / ε²)` measurements. -/
theorem proposition_2_sample_complexity_lower_bound {m B r : ℕ} (hm : 1 ≤ m) (hB : 8 * m ≤ B)
    (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (Θ_hat : (Fin B → Fin (8 * m) → Fin 3 × Bool) → Operator (2 ^ (8 * m)))
    (hacc : ∀ (τ : Fin (8 * m) → Bool) (hγ0 : 0 ≤ (1 / (1600 * (B : ℝ))))
      (hγ1 : (1 / (1600 * (B : ℝ))) ≤ 1),
      InTTClass (8 * m) r 1 (packingState (8 * m) (1 / (1600 * (B : ℝ))) τ) →
      (shadowDatasetLaw (8 * m) B hγ0 hγ1 τ).expect
        (fun D => frobNorm (Θ_hat D - packingState (8 * m) (1 / (1600 * (B : ℝ))) τ)) ≤ ε) :
    ((8 * m : ℕ) : ℝ) / (20480000 * ε ^ 2) ≤ (B : ℝ) := by
  obtain ⟨τ, hγ0, hγ1, hin, hlb⟩ := proposition_6_minimax_lower_bound hm hB hr Θ_hat
  have hle : (1 / 40 : ℝ) * Real.sqrt (((8 * m : ℕ) : ℝ) / (12800 * (B : ℝ))) ≤ ε :=
    hlb.trans (hacc τ hγ0 hγ1 hin)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hsq : ((1 / 40 : ℝ) * Real.sqrt (((8 * m : ℕ) : ℝ) / (12800 * (B : ℝ)))) ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 20480000 * (B : ℝ) by positivity)
  have hsimp : (1 / 40 : ℝ) ^ 2 * (((8 * m : ℕ) : ℝ) / (12800 * (B : ℝ))) * (20480000 * (B : ℝ)) =
      ((8 * m : ℕ) : ℝ) := by
    field_simp [hB_pos.ne']
    ring
  linarith

/-- Explicit measurement lower-bound function `n / (20480000 ε²)` from Proposition 2 / Remark 2. -/
def prop2LowerBudget (n : ℕ) (ε : ℝ) : ℝ :=
  (n : ℝ) / (20480000 * ε ^ 2)

/-- Section 2.2 asymptotic comparison between the Proposition 1/5 upper bound
`W(n) · B_prop5(n) = Θ(n² log(n / δ) ε⁻²)` and the Proposition 2/6 lower bound
`B_prop2(n) = Ω(n ε⁻²)`: the upper-to-lower sample-complexity ratio normalized by `n log n`
converges to an explicit constant as `n → ∞`, quantifying the linear-vs-quadratic `n` gap
discussed in Section 2.2 (p. 5). -/
theorem proposition_1_vs_2_asymptotic_gap {L r_max D1 : ℕ} (hr : 1 ≤ r_max)
    {D2 c_G c_F c_Z ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let C_const := 128 * c_G ^ (2 * L) * c_F ^ 2 * cSConst D1 D2 *
      (r_max : ℝ) ^ 2 * c_Z ^ 2 * (c_G ^ 2 + 4)
    Tendsto
      (fun n : ℕ =>
        ((2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) *
            prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε) /
          prop2LowerBudget n ε) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (40960000 * C_const)) := by
  intro C_const
  have hup := proposition_1_total_sample_asymptotic (L := L) (D1 := D1) hr (D2 := D2)
    (c_G := c_G) (c_F := c_F) (c_Z := c_Z) hε hδ
  have hscaled := hup.const_mul (20480000 : ℝ)
  have hev :
      (fun n : ℕ =>
        20480000 *
          ((2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) *
              prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε) /
            ((n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2))) =ᶠ[atTop]
      (fun n : ℕ =>
        ((2 * Real.log (12 * (n : ℝ) * (r_max : ℝ) ^ 2 / δ) *
            prop5BlockBudget n L r_max D1 D2 c_G c_F c_Z ε) /
          prop2LowerBudget n ε) / ((n : ℝ) * Real.log (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    dsimp only [prop2LowerBudget]
    field_simp [hn_pos.ne', hlogn_pos.ne', hε.ne']
  have hlim : 20480000 * (2 * C_const) = 40960000 * C_const := by ring
  rw [hlim] at hscaled
  exact hscaled.congr' hev

end

end QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound
