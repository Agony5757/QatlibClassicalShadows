/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting Reduction, Dual Splitting, and the High-Precision Shadow Estimation Main Theorems

Formalizes Appendix D (Definitions D.1–D.2, Claims D.3–D.4, Theorem D.6) and the main
Theorem 2.1 of Sitan Chen, Jerry Li, and Allen Liu, *Optimal high-precision shadow estimation*
(`arXiv:2407.13874v1`).

* **Part 1 (Definitions D.1–D.2)**: the prefix comparability relation on binary strings, the
  split index type `SplitIndex b = ⋃_j {j} × {0,1}^{b_j}`, the linear map
  `Split_{b_1,…,b_d}(M)_{(j₁,s₁),(j₂,s₂)} = M_{j₁j₂} / 2^{max(b_{j₁}, b_{j₂})}` on
  prefix-comparable index pairs (and `0` otherwise), the dual map
  `DSplit_{b_1,…,b_d}(N)_{(j₁,s₁),(j₂,s₂)} = N_{j₁j₂}` on the same support, and the
  machine-checked `2 × 2` instance `Split_{2,1}` displayed on p. 15.
* **Part 2 (Claim D.3)**: from first principles,
  `‖Split(M)‖_F ≤ ‖M‖_F`, the exact dual pairing `⟨Split(M), DSplit(N)⟩ = ⟨M, N⟩`, and the
  dual Frobenius bound `‖DSplit(N)‖_F² ≤ 2 (Σ_j 2^{b_j}) · max(row, column energy)`, which
  specializes to `‖DSplit(N)‖_F ≤ √(2 Σ_j 2^{b_j}) ‖N‖_op` via the ℓ² operator norm.
* **Part 3 (Claim D.4, CPTP)**: an explicit Kraus decomposition
  `Split(M) = Σ_{t ∈ {0,1}^B} K_t M K_t†` with `K_t[(j,s), j'] = δ_{jj'} [s ≺ t] / √(2^B)`
  (`B = max_j b_j`), together with the trace-preservation identity `Σ_t K_t† K_t = I_d`,
  proving that `Split` is a completely positive trace-preserving quantum channel. The
  `2 × 2` instance `Split_{2,1}` is evaluated entry by entry against the displayed matrix.
* **Part 4 (reduction parameters, p. 17)**: `k = Σ_j 2^{b_j} ≤ 4d` whenever
  `2^{b_j} ≤ 1 + 2 d λ_j` for a probability vector `λ` (in particular for the minimal
  `b_j` with `2^{b_j} ≥ d λ_j`); `Split(diag λ)` is diagonal with entries `λ_j / 2^{b_j}` and
  the Loewner bound `(1/d) I_k − Split(ρ') ⪰ 0`; the recentered state
  `σ = (1/3)((4/k) I_k − Split(ρ'))` is positive semidefinite of trace one; the rebalanced
  state `ρ̃ = (3/4) σ + (1/4) Split(ρ)` satisfies the balance identity
  `ρ̃ − I_k/k = (1/4) Split(ρ − ρ')`; `‖DSplit(N)‖_F ≤ √(2 Σ_j 2^{b_j}) ‖N‖_F`; and
  **Theorem D.6**: the estimate `τ = ⟨O, ρ'⟩ + 4⟨DSplit(O), Ê⟩` satisfies the exact error
  identity `⟨O, ρ⟩ − τ = 4 (⟨DSplit O, ρ̃ − I_k/k⟩ − ⟨DSplit O, Ê⟩)`, hence
  `|⟨O, ρ⟩ − τ| ≤ 16 ε ‖O‖_F` when `Ê` is `4ε`-accurate on the rebalanced perturbation.
* **Part 5 (Theorem 2.1)**: Theorem C.6 transported to an arbitrary finite index type along
  an enumeration `ι ≃ Fin |ι|`; the analytic tail `3^{c/2} / 2^c ≤ δ` for `c ≥ 8 log(1/δ)`;
  the median-of-blocks amplification `median_blocks_amplification`; the median core
  `theorem_2_1_median_failure` (with the identity between the estimator error and the
  balanced perturbation as a hypothesis); and the assembled
  `theorem_2_1_high_precision_shadows`: under the per-repetition `1/10` balanced
  guarantee for `Ê`, the median of `c ≥ 8 log(1/δ)` repetitions deviates from `⟨O, ρ⟩` by
  `16 ε ‖O‖_F` or more with probability at most `δ`.
* **Part 6 (Theorem 2.1 ledgers)**: the union bound over `m` observables (`c ≥ 8 log(m/δ)`
  repetitions make all `m` estimates accurate with probability at least `1 − δ`), the
  dimension-free total copy bound `(8 log(1/δ) + 1) · 100001/ε²`, the classical storage bound
  `146 (log(1/δ) + 1) d²`, and the `Filter.Tendsto` comparison of the present rate
  `A log(m/δ)/ε²` with the prior `O(log²(m) log(d)/ε⁴)` and `O(d log(m)/ε²)` rates.
-/

@[expose] public section

namespace QatlibClassicalShadows.Papers.HighPrecShad24.SplittingAndMainTheorem

open scoped BigOperators ComplexOrder Matrix Kronecker Matrix.Norms.L2Operator
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows

/-! ### Part 1: Prefix Comparability, Split, and DSplit (Definitions D.1–D.2) -/

/-- `s : Fin n → Bool` is a prefix of `t : Fin B → Bool` (for `n ≤ B`):
`s i = t (castLE h i)` for all `i : Fin n`. -/
def isPrefixOf {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) (t : Fin B → Bool) : Bool :=
  decide (∀ i : Fin n, s i = t (Fin.castLE h i))

theorem isPrefixOf_eq_true_iff {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) (t : Fin B → Bool) :
    isPrefixOf h s t = true ↔ ∀ i : Fin n, s i = t (Fin.castLE h i) := by
  simp [isPrefixOf]

/-- Length-`n` truncation of a length-`B` string. -/
def truncate {n B : ℕ} (h : n ≤ B) (t : Fin B → Bool) : Fin n → Bool :=
  fun i => t (Fin.castLE h i)

theorem isPrefixOf_refl {n : ℕ} (s : Fin n → Bool) : isPrefixOf (le_refl n) s s = true := by
  rw [isPrefixOf_eq_true_iff]
  intro i
  rfl

theorem isPrefixOf_truncate {n B : ℕ} (h : n ≤ B) (t : Fin B → Bool) :
    isPrefixOf h (truncate h t) t = true := by
  rw [isPrefixOf_eq_true_iff]
  intro i
  rfl

theorem isPrefixOf_trans {n m B : ℕ} {h1 : n ≤ m} {h2 : m ≤ B}
    {s1 : Fin n → Bool} {s2 : Fin m → Bool} {s3 : Fin B → Bool}
    (h12 : isPrefixOf h1 s1 s2 = true) (h23 : isPrefixOf h2 s2 s3 = true) :
    isPrefixOf (h1.trans h2) s1 s3 = true := by
  rw [isPrefixOf_eq_true_iff] at h12 h23 ⊢
  intro i
  rw [h12 i, h23 (Fin.castLE h1 i)]
  rfl

/-- Prefix comparability: `s` and `t` are prefix-related when one is a prefix of the other
(the support condition of Definitions D.1–D.2, pp. 15–16). -/
def prefixRelated {n m : ℕ} (s : Fin n → Bool) (t : Fin m → Bool) : Bool :=
  if h : n ≤ m then isPrefixOf h s t else isPrefixOf (Nat.le_of_lt (Nat.not_le.mp h)) t s

/-- Index type of the split matrix: pairs `(j, s)` with `s ∈ {0,1}^{b_j}`. -/
abbrev SplitIndex (d : ℕ) (b : Fin d → ℕ) : Type := (j : Fin d) × (Fin (b j) → Bool)

/-- Dimension `k = Σ_j 2^{b_j}` of the split matrix. -/
def splitDim {d : ℕ} (b : Fin d → ℕ) : ℕ := ∑ j : Fin d, 2 ^ (b j)

theorem card_splitIndex {d : ℕ} (b : Fin d → ℕ) : Fintype.card (SplitIndex d b) = splitDim b := by
  simp only [splitDim, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- **Definition D.1** (Appendix D, p. 15): the linear splitting map
`Split_{b_1,…,b_d} : ℂ^{d×d} → ℂ^{k×k}` with entries
`Split(M)_{(j₁,s₁),(j₂,s₂)} = M_{j₁j₂} / 2^{max(b_{j₁}, b_{j₂})}` when `s₁` and `s₂` are
prefix-comparable, and `0` otherwise. -/
noncomputable def splitOp {d : ℕ} (b : Fin d → ℕ) (M : Operator d) :
    Matrix (SplitIndex d b) (SplitIndex d b) ℂ :=
  Matrix.of fun x y =>
    if prefixRelated x.2 y.2 = true then
      M x.1 y.1 / Complex.ofReal ((2 : ℝ) ^ max (b x.1) (b y.1))
    else 0

theorem splitOp_apply {d : ℕ} (b : Fin d → ℕ) (M : Operator d) (x y : SplitIndex d b) :
    splitOp b M x y =
      if prefixRelated x.2 y.2 = true then
        M x.1 y.1 / Complex.ofReal ((2 : ℝ) ^ max (b x.1) (b y.1))
      else 0 := rfl

/-- **Definition D.2** (Appendix D, p. 16): the dual splitting map
`DSplit_{b_1,…,b_d} : ℂ^{d×d} → ℂ^{k×k}` with entries `DSplit(N)_{(j₁,s₁),(j₂,s₂)} = N_{j₁j₂}`
on prefix-comparable pairs and `0` otherwise. -/
def dsplitOp {d : ℕ} (b : Fin d → ℕ) (N : Operator d) :
    Matrix (SplitIndex d b) (SplitIndex d b) ℂ :=
  Matrix.of fun x y => if prefixRelated x.2 y.2 = true then N x.1 y.1 else 0

theorem dsplitOp_apply {d : ℕ} (b : Fin d → ℕ) (N : Operator d) (x y : SplitIndex d b) :
    dsplitOp b N x y = if prefixRelated x.2 y.2 = true then N x.1 y.1 else 0 := rfl

/-! ### Elementary `star`/`ite` identities -/

/-- `star` (complex conjugation) fixes embedded reals. -/
theorem cplx_star_ofReal (r : ℝ) : star ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by simp

/-- `star` commutes with `if … then … else …`. -/
theorem cplx_star_ite {p : Prop} [Decidable p] {a b : ℂ} :
    star (if p then a else b) = if p then star a else star b := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Multiplication on the left pushes into `if … then … else 0`. -/
theorem mul_ite_zero_right {p : Prop} [Decidable p] {R : Type*} [MulZeroClass R] (a b : R) :
    a * (if p then b else 0) = if p then a * b else 0 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The powers of `2` in `ℝ` are at least `1`. -/
theorem one_le_two_pow (k : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ k :=
  pow_le_pow_right₀ (by norm_num) (Nat.zero_le k)

/-- A constant-weight indicator sum factors as `weight × (counting sum)`. -/
theorem sum_ite_const_weight {ι : Type*} [Fintype ι] {R : Type*} [CommSemiring R]
    (p : ι → Prop) [DecidablePred p] (a : R) :
    (∑ t : ι, if p t then a else 0) = (∑ t : ι, if p t then (1 : R) else 0) * a := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### Part 1b: Prefix combinatorics -/

theorem prefixRelated_eq_left {n m : ℕ} (h : n ≤ m) (s : Fin n → Bool) (t : Fin m → Bool) :
    prefixRelated s t = isPrefixOf h s t := dite_eq_left h

theorem prefixRelated_eq_right {n m : ℕ} (h : ¬ n ≤ m) (s : Fin n → Bool) (t : Fin m → Bool) :
    prefixRelated s t = isPrefixOf (Nat.le_of_lt (Nat.not_le.mp h)) t s := dite_eq_right h

theorem prefixRelated_of_le {n m : ℕ} (h : n ≤ m) {s : Fin n → Bool} {t : Fin m → Bool}
    (hp : isPrefixOf h s t = true) : prefixRelated s t = true := by
  rw [prefixRelated_eq_left h, hp]

theorem prefixRelated_of_lt {n m : ℕ} (h : m < n) {s : Fin n → Bool} {t : Fin m → Bool}
    (hp : isPrefixOf (Nat.le_of_lt h) t s = true) : prefixRelated s t = true := by
  rw [prefixRelated_eq_right (Nat.not_le.mpr h)]
  exact hp

/-- Prefixes of a fixed string form a chain: any two prefixes of `t` are prefix-comparable. -/
theorem prefix_chain {n1 n2 B : ℕ} {h1 : n1 ≤ B} {h2 : n2 ≤ B}
    (s1 : Fin n1 → Bool) (s2 : Fin n2 → Bool) (t : Fin B → Bool)
    (ht1 : isPrefixOf h1 s1 t = true) (ht2 : isPrefixOf h2 s2 t = true) :
    prefixRelated s1 s2 = true := by
  rw [isPrefixOf_eq_true_iff] at ht1 ht2
  by_cases h : n1 ≤ n2
  · refine prefixRelated_of_le h ?_
    rw [isPrefixOf_eq_true_iff]
    intro i
    rw [ht1 i, ht2 (Fin.castLE h i)]
    rfl
  · refine prefixRelated_of_lt (Nat.not_le.mp h) ?_
    rw [isPrefixOf_eq_true_iff]
    intro i
    rw [ht2 i, ht1 (Fin.castLE (Nat.le_of_lt (Nat.not_le.mp h)) i)]
    rfl

theorem prefixRelated_symm {n m : ℕ} {s : Fin n → Bool} {t : Fin m → Bool}
    (h : prefixRelated s t = true) : prefixRelated t s = true := by
  by_cases hnm : n ≤ m
  · rw [prefixRelated_eq_left hnm] at h
    by_cases hmn : m ≤ n
    · have hnm' : n = m := Nat.le_antisymm hnm hmn
      subst hnm'
      have hst : s = t := by
        funext i
        rw [isPrefixOf_eq_true_iff] at h
        exact h i
      rw [prefixRelated_eq_left hmn, hst]
      exact isPrefixOf_refl t
    · exact prefixRelated_of_lt (Nat.not_le.mp hmn) h
  · have hmn : m < n := Nat.not_le.mp hnm
    rw [prefixRelated_eq_right hnm] at h
    exact prefixRelated_of_le (Nat.le_of_lt hmn) h

/-- Extension of a prefix `s : Fin n → Bool` by a suffix `u : Fin (B - n) → Bool`. -/
def prefixExtend {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) (u : Fin (B - n) → Bool) :
    Fin B → Bool :=
  fun i => if h' : (i : ℕ) < n then s ⟨i, h'⟩ else u ⟨i - n, by omega⟩

theorem prefixExtend_apply_lt {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) (u : Fin (B - n) → Bool)
    {i : Fin B} (hi : (i : ℕ) < n) : prefixExtend h s u i = s ⟨i, hi⟩ := by
  simp only [prefixExtend]
  exact dite_eq_left hi

theorem prefixExtend_apply_ge {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) (u : Fin (B - n) → Bool)
    {i : Fin B} (hi : ¬ (i : ℕ) < n) : prefixExtend h s u i = u ⟨i - n, by omega⟩ := by
  simp only [prefixExtend]
  exact dite_eq_right hi

theorem isPrefixOf_prefixExtend {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) (u : Fin (B - n) → Bool) :
    isPrefixOf h s (prefixExtend h s u) = true := by
  rw [isPrefixOf_eq_true_iff]
  intro i
  rw [prefixExtend_apply_lt h s u (i := Fin.castLE h i) (by simp only [Fin.val_castLE]; exact i.isLt)]
  rfl

theorem prefixExtend_inj {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) {u u' : Fin (B - n) → Bool}
    (heq : prefixExtend h s u = prefixExtend h s u') : u = u' := by
  funext i
  have hi := i.isLt
  have hidx : n + (i : ℕ) < B := by omega
  have hge : ¬ ((⟨n + (i : ℕ), hidx⟩ : Fin B) : ℕ) < n := by
    simp only
    omega
  have key : ∀ w : Fin (B - n) → Bool,
      prefixExtend h s w ⟨n + (i : ℕ), hidx⟩ = w i := by
    intro w
    rw [prefixExtend_apply_ge h s w hge]
    apply congrArg w
    apply Fin.ext
    show n + (i : ℕ) - n = (i : ℕ)
    omega
  rw [← key u, ← key u', heq]

/-- The suffix of length `B - n` of a length-`B` string. -/
def suffixOf {n B : ℕ} (h : n ≤ B) (t : Fin B → Bool) : Fin (B - n) → Bool :=
  fun i => t ⟨n + (i : ℕ), by omega⟩

/-- Every string having `s` as a prefix is the extension of `s` by its own suffix. -/
theorem eq_prefixExtend {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) {t : Fin B → Bool}
    (ht : isPrefixOf h s t = true) : prefixExtend h s (suffixOf h t) = t := by
  rw [isPrefixOf_eq_true_iff] at ht
  funext i
  by_cases hlt : (i : ℕ) < n
  · have hi : i = Fin.castLE h ⟨(i : ℕ), hlt⟩ := rfl
    rw [hi]
    rw [prefixExtend_apply_lt h s _ (by simp only [Fin.val_castLE]; exact hlt)]
    exact ht ⟨(i : ℕ), hlt⟩
  · rw [prefixExtend_apply_ge h s _ hlt]
    simp only [suffixOf]
    apply congrArg t
    apply Fin.ext
    show n + ((i : ℕ) - n) = (i : ℕ)
    omega

/-- The prefix-extension bijection: suffixes of length `B - n` are in bijection with the
extensions of `s`. -/
noncomputable def prefixExtendEquiv {n B : ℕ} (h : n ≤ B) (s : Fin n → Bool) :
    (Fin (B - n) → Bool) ≃ {t : Fin B → Bool // isPrefixOf h s t = true} :=
  Equiv.ofBijective
    (fun u => ⟨prefixExtend h s u, isPrefixOf_prefixExtend h s u⟩)
    ⟨fun _u _u' hu => prefixExtend_inj h s (congrArg Subtype.val hu),
      fun t => ⟨suffixOf h t.1, Subtype.ext (eq_prefixExtend h s t.2)⟩⟩

/-- **Unique prefix**: for `n ≤ B` and `t : Fin B → Bool`, exactly one `s : Fin n → Bool`
is a prefix of `t` (namely the length-`n` truncation of `t`). -/
theorem sum_isPrefixOf_unique {n B : ℕ} {R : Type*} [AddCommMonoidWithOne R] (h : n ≤ B)
    (t : Fin B → Bool) :
    ∑ s : Fin n → Bool, (if isPrefixOf h s t = true then (1 : R) else 0) = 1 := by
  have hfun : ∀ s : Fin n → Bool, isPrefixOf h s t = true → s = truncate h t := by
    intro s hc
    rw [isPrefixOf_eq_true_iff] at hc
    funext i
    exact hc i
  rw [Finset.sum_eq_single (truncate h t)]
  · rw [isPrefixOf_truncate]
    simp
  · intro s _ hs
    rw [ite_eq_right (fun hc => hs (hfun s hc))]
  · intro hcontra
    exact absurd (Finset.mem_univ _) hcontra

/-- **Extension count**: for `n ≤ B` and `s : Fin n → Bool`, exactly `2^{B - n}` strings
`t : Fin B → Bool` extend `s`. -/
theorem sum_isPrefixOf_extend {n B : ℕ} {R : Type*} [CommSemiring R] (h : n ≤ B)
    (s : Fin n → Bool) :
    ∑ t : Fin B → Bool, (if isPrefixOf h s t = true then (1 : R) else 0) = (2 : R) ^ (B - n) := by
  rw [← Finset.sum_filter, Finset.sum_const]
  simp only [← Fintype.card_subtype, ← Fintype.card_congr (prefixExtendEquiv h s)]
  simp

/-- **Pair count**: the number of prefix-comparable pairs `(s₁, s₂)` with `s₁ : Fin n → Bool`
and `s₂ : Fin m → Bool` is `2^{max n m}`. -/
theorem prefix_pair_count {n m : ℕ} {R : Type*} [CommSemiring R] :
    (∑ s1 : Fin n → Bool, ∑ s2 : Fin m → Bool,
        (if prefixRelated s1 s2 = true then (1 : R) else 0)) = (2 : R) ^ max n m := by
  by_cases h : n ≤ m
  · simp only [prefixRelated_eq_left h]
    rw [Finset.sum_comm]
    simp only [sum_isPrefixOf_unique h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, max_eq_right h]
    simp
  · have hm : m ≤ n := Nat.le_of_lt (Nat.not_le.mp h)
    simp only [prefixRelated_eq_right h, sum_isPrefixOf_unique hm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      max_eq_left hm]
    simp

/-- **Weighted pair count**: `Σ_{s₁,s₂} [s₁ ~ s₂] c = c · 2^{max n m}`. -/
theorem sum_prefixRelated_const {n m : ℕ} {R : Type*} [CommSemiring R] (c : R) :
    (∑ s1 : Fin n → Bool, ∑ s2 : Fin m → Bool, (if prefixRelated s1 s2 = true then c else 0)) =
      c * (2 : R) ^ max n m := by
  have h : ∀ s1 : Fin n → Bool, ∀ s2 : Fin m → Bool,
      (if prefixRelated s1 s2 = true then c else 0) =
        c * (if prefixRelated s1 s2 = true then (1 : R) else 0) := by
    intro s1 s2
    by_cases hr : prefixRelated s1 s2 = true
    · rw [ite_eq_left hr, ite_eq_left hr, mul_one]
    · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]
  simp only [h]
  rw [← prefix_pair_count]
  simp only [Finset.mul_sum]

/-- **Common-extension count**: the number of strings `t : Fin B → Bool` extending both `s₁`
and `s₂` is `2^{B - max n m}` when `s₁` and `s₂` are prefix-comparable, and `0` otherwise. -/
theorem prefix_pair_count_ext {n m B : ℕ} {R : Type*} [CommSemiring R] (h1 : n ≤ B) (h2 : m ≤ B)
    (s1 : Fin n → Bool) (s2 : Fin m → Bool) :
    (∑ t : Fin B → Bool,
        (if isPrefixOf h1 s1 t = true ∧ isPrefixOf h2 s2 t = true then (1 : R) else 0)) =
      if prefixRelated s1 s2 = true then (2 : R) ^ (B - max n m) else 0 := by
  by_cases hrel : prefixRelated s1 s2 = true
  · rw [ite_eq_left hrel]
    by_cases h : n ≤ m
    · have hp : isPrefixOf h s1 s2 = true := by
        rw [prefixRelated_eq_left h] at hrel
        exact hrel
      have hpt : ∀ t : Fin B → Bool,
          (isPrefixOf h1 s1 t = true ∧ isPrefixOf h2 s2 t = true) ↔ (isPrefixOf h2 s2 t = true) :=
        fun t => ⟨fun hc => hc.2, fun hb => ⟨isPrefixOf_trans hp hb, hb⟩⟩
      simp only [hpt]
      rw [sum_isPrefixOf_extend h2 s2, max_eq_right h]
    · have hm : m ≤ n := Nat.le_of_lt (Nat.not_le.mp h)
      have hp : isPrefixOf hm s2 s1 = true := by
        rw [prefixRelated_eq_right h] at hrel
        exact hrel
      have hpt : ∀ t : Fin B → Bool,
          (isPrefixOf h1 s1 t = true ∧ isPrefixOf h2 s2 t = true) ↔ (isPrefixOf h1 s1 t = true) :=
        fun t => ⟨fun hc => hc.1, fun ha => ⟨ha, isPrefixOf_trans hp ha⟩⟩
      simp only [hpt]
      rw [sum_isPrefixOf_extend h1 s1, max_eq_left hm]
  · rw [ite_eq_right hrel]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right (fun hc => hrel (prefix_chain s1 s2 t hc.1 hc.2))]

/-! ### Part 2: Claim D.3 (Norm and Duality Identities) -/

/-- Squared Frobenius norm on an arbitrary finite index type. -/
def frobNormSqIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (Aᴴ * A).trace.re

theorem frobNormSqIdx_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    frobNormSqIdx A = ∑ x : ι, ∑ y : ι, Complex.normSq (A x y) := by
  unfold frobNormSqIdx
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [normSq_eq_conj_mul_re]

/-- Frobenius norm on an arbitrary finite index type. -/
noncomputable def frobNormIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (frobNormSqIdx A)

theorem frobNormIdx_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    frobNormIdx A ^ 2 = frobNormSqIdx A :=
  Real.sq_sqrt (by
    rw [frobNormSqIdx_eq_sum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem frobNormIdx_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ frobNormIdx A :=
  Real.sqrt_nonneg _

/-- Hilbert–Schmidt inner product on an arbitrary finite index type. -/
def hsInnerIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Real Hilbert–Schmidt inner product on an arbitrary finite index type. -/
def hsInnerReIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : ℝ :=
  (hsInnerIdx A B).re

theorem hsInnerIdx_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    hsInnerIdx A B = ∑ x : ι, ∑ y : ι, star (A x y) * B x y := by
  unfold hsInnerIdx
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem hsInnerReIdx_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    hsInnerReIdx A B = hsInnerReIdx B A := by
  unfold hsInnerReIdx hsInnerIdx
  have h1 : star ((Bᴴ * A).trace) = (Aᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  have h2 := congrArg Complex.re h1
  simp only [Complex.star_def, Complex.conj_re] at h2
  linarith

theorem hsInnerIdx_add_right {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    hsInnerIdx A (B + C) = hsInnerIdx A B + hsInnerIdx A C := by
  simp [hsInnerIdx, Matrix.mul_add, Matrix.trace_add]

theorem hsInnerIdx_sub_right {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    hsInnerIdx A (B - C) = hsInnerIdx A B - hsInnerIdx A C := by
  simp [hsInnerIdx, Matrix.mul_sub, Matrix.trace_sub]

theorem hsInnerIdx_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (A B : Matrix ι ι ℂ) :
    hsInnerIdx A (c • B) = c * hsInnerIdx A B := by
  simp [hsInnerIdx, Matrix.trace_smul]

theorem hsInnerReIdx_add_right {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    hsInnerReIdx A (B + C) = hsInnerReIdx A B + hsInnerReIdx A C := by
  unfold hsInnerReIdx
  rw [hsInnerIdx_add_right, Complex.add_re]

theorem hsInnerReIdx_sub_right {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    hsInnerReIdx A (B - C) = hsInnerReIdx A B - hsInnerReIdx A C := by
  unfold hsInnerReIdx
  rw [hsInnerIdx_sub_right, Complex.sub_re]

theorem hsInnerReIdx_ofReal_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (A B : Matrix ι ι ℂ) :
    hsInnerReIdx A (Complex.ofReal c • B) = c * hsInnerReIdx A B := by
  unfold hsInnerReIdx
  rw [hsInnerIdx_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp

theorem hsInnerReIdx_ofReal_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (A B : Matrix ι ι ℂ) :
    hsInnerReIdx (Complex.ofReal c • A) B = c * hsInnerReIdx A B := by
  rw [hsInnerReIdx_swap, hsInnerReIdx_ofReal_smul_right, hsInnerReIdx_swap]

/-- Push a `SplitIndex` double sum into nested `j`/`s` sums. -/
theorem sum_sigma_split {d : ℕ} (b : Fin d → ℕ) {M : Type*} [AddCommMonoid M]
    (F : SplitIndex d b → SplitIndex d b → M) :
    ∑ x : SplitIndex d b, ∑ y : SplitIndex d b, F x y =
      ∑ j1 : Fin d, ∑ s1 : Fin (b j1) → Bool, ∑ j2 : Fin d, ∑ s2 : Fin (b j2) → Bool,
        F ⟨j1, s1⟩ ⟨j2, s2⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j1 _ => ?_
  refine Finset.sum_congr rfl fun s1 _ => ?_
  rw [Fintype.sum_sigma]

/-- Row/column-sum interchange `(j₁, s₁, j₂, s₂) ↦ (j₁, j₂, s₁, s₂)` for split-index sums. -/
theorem sum_sigma_split_swap {d : ℕ} (b : Fin d → ℕ) {M : Type*} [AddCommMonoid M]
    (G : (j1 : Fin d) → (s1 : Fin (b j1) → Bool) → (j2 : Fin d) → (s2 : Fin (b j2) → Bool) → M) :
    (∑ j1 : Fin d, ∑ s1 : Fin (b j1) → Bool, ∑ j2 : Fin d, ∑ s2 : Fin (b j2) → Bool,
        G j1 s1 j2 s2) =
      ∑ j1 : Fin d, ∑ j2 : Fin d, ∑ s1 : Fin (b j1) → Bool, ∑ s2 : Fin (b j2) → Bool,
        G j1 s1 j2 s2 := by
  refine Finset.sum_congr rfl fun j1 _ => ?_
  rw [Finset.sum_comm]

/-- **Claim D.3, part 1** (Appendix D, p. 16): `‖Split(M)‖_F ≤ ‖M‖_F`, proved via the exact
entry expansion and the pair count `#{(s₁,s₂) : prefix-comparable} = 2^{max(b_{j₁},b_{j₂})}`. -/
theorem claim_D3_split_frobNormSq_le {d : ℕ} (b : Fin d → ℕ) (M : Operator d) :
    frobNormSqIdx (splitOp b M) ≤ frobNormSq M := by
  rw [frobNormSqIdx_eq_sum, frobNormSq_eq_sum_normSq, sum_sigma_split,
    sum_sigma_split_swap b
      (fun j1 s1 j2 s2 => Complex.normSq (splitOp b M ⟨j1, s1⟩ ⟨j2, s2⟩))]
  have hinner (j1 j2 : Fin d) :
      (∑ s1 : Fin (b j1) → Bool, ∑ s2 : Fin (b j2) → Bool,
          Complex.normSq (splitOp b M ⟨j1, s1⟩ ⟨j2, s2⟩)) =
      Complex.normSq (M j1 j2) / ((2 : ℝ) ^ max (b j1) (b j2)) := by
    have hsplit : ∀ s1 : Fin (b j1) → Bool, ∀ s2 : Fin (b j2) → Bool,
        Complex.normSq (splitOp b M ⟨j1, s1⟩ ⟨j2, s2⟩) =
        (if prefixRelated s1 s2 = true then
          Complex.normSq (M j1 j2) / ((2 : ℝ) ^ max (b j1) (b j2)) ^ 2 else 0) := by
      intro s1 s2
      rw [splitOp_apply]
      by_cases h : prefixRelated s1 s2 = true
      · rw [ite_eq_left h, ite_eq_left h, Complex.normSq_div, Complex.normSq_ofReal]
        congr 1
        ring
      · rw [ite_eq_right h, ite_eq_right h, Complex.normSq_zero]
    simp_rw [hsplit]
    rw [sum_prefixRelated_const]
    have hq : (2 : ℝ) ^ max (b j1) (b j2) ≠ 0 := by positivity
    field_simp [hq]
  simp_rw [hinner]
  exact Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ =>
    (div_le_iff₀ (by positivity)).mpr
      (le_mul_of_one_le_right (Complex.normSq_nonneg _) (one_le_two_pow _))

/-- **Claim D.3, part 2** (Appendix D, p. 16): the exact dual pairing
`⟨Split(M), DSplit(N)⟩ = ⟨M, N⟩`. -/
theorem claim_D3_dual_pairing {d : ℕ} (b : Fin d → ℕ) (M N : Operator d) :
    hsInnerIdx (splitOp b M) (dsplitOp b N) = hsInner M N := by
  have hstep : hsInnerIdx (splitOp b M) (dsplitOp b N) =
      ∑ x : SplitIndex d b, ∑ y : SplitIndex d b,
        star (splitOp b M x y) * dsplitOp b N x y := hsInnerIdx_eq_sum _ _
  rw [hstep, sum_sigma_split,
    sum_sigma_split_swap b
      (fun j1 s1 j2 s2 => star (splitOp b M ⟨j1, s1⟩ ⟨j2, s2⟩) * dsplitOp b N ⟨j1, s1⟩ ⟨j2, s2⟩)]
  have hinner (j1 j2 : Fin d) :
      (∑ s1 : Fin (b j1) → Bool, ∑ s2 : Fin (b j2) → Bool,
          star (splitOp b M ⟨j1, s1⟩ ⟨j2, s2⟩) * dsplitOp b N ⟨j1, s1⟩ ⟨j2, s2⟩) =
      star (M j1 j2) * N j1 j2 := by
    have hsplit : ∀ s1 : Fin (b j1) → Bool, ∀ s2 : Fin (b j2) → Bool,
        star (splitOp b M ⟨j1, s1⟩ ⟨j2, s2⟩) * dsplitOp b N ⟨j1, s1⟩ ⟨j2, s2⟩ =
        (if prefixRelated s1 s2 = true then
          star (M j1 j2) * N j1 j2 / Complex.ofReal ((2 : ℝ) ^ max (b j1) (b j2)) else 0) := by
      intro s1 s2
      rw [splitOp_apply, dsplitOp_apply]
      by_cases h : prefixRelated s1 s2 = true
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        rw [star_div₀, cplx_star_ofReal]
        ring
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        ring
    simp_rw [hsplit]
    rw [sum_prefixRelated_const]
    have hpow : Complex.ofReal ((2 : ℝ) ^ max (b j1) (b j2)) = (2 : ℂ) ^ max (b j1) (b j2) := by
      push_cast
      rfl
    rw [hpow]
    have hq : (2 : ℂ) ^ max (b j1) (b j2) ≠ 0 := by positivity
    field_simp [hq]
  simp_rw [hinner]
  rw [hsInner_eq_sum]

/-- **Claim D.3, part 3** (Appendix D, p. 16): `‖DSplit(N)‖_F² ≤ 2 (Σ_j 2^{b_j}) · c`
whenever every row and every column of `N` has squared ℓ² energy at most `c`. -/
theorem claim_D3_dsplit_frobNormSq_le {d : ℕ} (b : Fin d → ℕ) (N : Operator d) (c : ℝ)
    (hrow : ∀ j1, ∑ j2, Complex.normSq (N j1 j2) ≤ c)
    (hcol : ∀ j2, ∑ j1, Complex.normSq (N j1 j2) ≤ c) :
    frobNormSqIdx (dsplitOp b N) ≤ 2 * (∑ j, (2 : ℝ) ^ (b j)) * c := by
  rw [frobNormSqIdx_eq_sum, sum_sigma_split,
    sum_sigma_split_swap b
      (fun j1 s1 j2 s2 => Complex.normSq (dsplitOp b N ⟨j1, s1⟩ ⟨j2, s2⟩))]
  have hinner (j1 j2 : Fin d) :
      (∑ s1 : Fin (b j1) → Bool, ∑ s2 : Fin (b j2) → Bool,
          Complex.normSq (dsplitOp b N ⟨j1, s1⟩ ⟨j2, s2⟩)) =
      Complex.normSq (N j1 j2) * (2 : ℝ) ^ max (b j1) (b j2) := by
    have hsplit : ∀ s1 : Fin (b j1) → Bool, ∀ s2 : Fin (b j2) → Bool,
        Complex.normSq (dsplitOp b N ⟨j1, s1⟩ ⟨j2, s2⟩) =
        (if prefixRelated s1 s2 = true then Complex.normSq (N j1 j2) else 0) := by
      intro s1 s2
      rw [dsplitOp_apply]
      by_cases h : prefixRelated s1 s2 = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Complex.normSq_zero]
    simp_rw [hsplit]
    exact sum_prefixRelated_const _
  simp_rw [hinner]
  have hmax : ∀ j1 j2 : Fin d,
      (2 : ℝ) ^ max (b j1) (b j2) ≤ (2 : ℝ) ^ (b j1) + (2 : ℝ) ^ (b j2) := by
    intro j1 j2
    rcases le_total (b j1) (b j2) with h | h
    · rw [max_eq_right h]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (b j1) := by positivity
      linarith
    · rw [max_eq_left h]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (b j2) := by positivity
      linarith
  have hsplit2 : ∀ j1 j2 : Fin d,
      Complex.normSq (N j1 j2) * (2 : ℝ) ^ max (b j1) (b j2) ≤
        (2 : ℝ) ^ (b j1) * Complex.normSq (N j1 j2) + (2 : ℝ) ^ (b j2) * Complex.normSq (N j1 j2) := by
    intro j1 j2
    have hnn : 0 ≤ Complex.normSq (N j1 j2) := Complex.normSq_nonneg _
    calc Complex.normSq (N j1 j2) * (2 : ℝ) ^ max (b j1) (b j2)
        ≤ Complex.normSq (N j1 j2) * ((2 : ℝ) ^ (b j1) + (2 : ℝ) ^ (b j2)) :=
          mul_le_mul_of_nonneg_left (hmax j1 j2) hnn
      _ = (2 : ℝ) ^ (b j1) * Complex.normSq (N j1 j2) + (2 : ℝ) ^ (b j2) * Complex.normSq (N j1 j2) := by
          ring
  have e1 : (∑ j1 : Fin d, ∑ j2 : Fin d, (2 : ℝ) ^ (b j1) * Complex.normSq (N j1 j2)) =
      ∑ j1 : Fin d, (2 : ℝ) ^ (b j1) * (∑ j2 : Fin d, Complex.normSq (N j1 j2)) :=
    Finset.sum_congr rfl fun j1 _ => (Finset.mul_sum _ _ _).symm
  have e2 : (∑ j1 : Fin d, ∑ j2 : Fin d, (2 : ℝ) ^ (b j2) * Complex.normSq (N j1 j2)) =
      ∑ j2 : Fin d, (2 : ℝ) ^ (b j2) * (∑ j1 : Fin d, Complex.normSq (N j1 j2)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j2 _ => (Finset.mul_sum _ _ _).symm
  calc (∑ j1 : Fin d, ∑ j2 : Fin d, Complex.normSq (N j1 j2) * (2 : ℝ) ^ max (b j1) (b j2))
      ≤ ∑ j1 : Fin d, ∑ j2 : Fin d,
          ((2 : ℝ) ^ (b j1) * Complex.normSq (N j1 j2) + (2 : ℝ) ^ (b j2) * Complex.normSq (N j1 j2)) :=
        Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => hsplit2 j1 j2
    _ = (∑ j1 : Fin d, (2 : ℝ) ^ (b j1) * (∑ j2 : Fin d, Complex.normSq (N j1 j2))) +
        (∑ j2 : Fin d, (2 : ℝ) ^ (b j2) * (∑ j1 : Fin d, Complex.normSq (N j1 j2))) := by
        simp_rw [Finset.sum_add_distrib]
        rw [e1, e2]
    _ ≤ (∑ j1 : Fin d, (2 : ℝ) ^ (b j1) * c) + (∑ j2 : Fin d, (2 : ℝ) ^ (b j2) * c) := by
        have h1 : ∀ j1 : Fin d, (2 : ℝ) ^ (b j1) * (∑ j2 : Fin d, Complex.normSq (N j1 j2)) ≤
            (2 : ℝ) ^ (b j1) * c := fun j1 =>
          mul_le_mul_of_nonneg_left (hrow j1) (by positivity)
        have h2 : ∀ j2 : Fin d, (2 : ℝ) ^ (b j2) * (∑ j1 : Fin d, Complex.normSq (N j1 j2)) ≤
            (2 : ℝ) ^ (b j2) * c := fun j2 =>
          mul_le_mul_of_nonneg_left (hcol j2) (by positivity)
        exact add_le_add (Finset.sum_le_sum fun j1 _ => h1 j1) (Finset.sum_le_sum fun j2 _ => h2 j2)
    _ = 2 * (∑ j : Fin d, (2 : ℝ) ^ (b j)) * c := by
        simp_rw [← Finset.sum_mul]
        ring

/-- **Row energy**: the squared ℓ² norm of any row of `N` is at most `‖N‖_op²`. -/
theorem row_energy_le_l2_opNorm_sq {d : ℕ} (N : Operator d) (j : Fin d) :
    ∑ j2, ‖N j j2‖ ^ 2 ≤ (‖N‖) ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec (Nᴴ) ((EuclideanSpace.equiv (Fin d) ℂ).symm (Pi.single j 1))
  have hnorm1 : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (Pi.single j 1)‖ = 1 := by simp
  rw [hnorm1, mul_one] at h
  have hsq : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (Nᴴ *ᵥ ((EuclideanSpace.equiv (Fin d) ℂ).symm (Pi.single j 1)).ofLp)‖ ^ 2
      = ∑ j2, ‖(Nᴴ *ᵥ ((EuclideanSpace.equiv (Fin d) ℂ).symm (Pi.single j 1)).ofLp) j2‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have hentry : ∀ j2, (Nᴴ *ᵥ ((EuclideanSpace.equiv (Fin d) ℂ).symm (Pi.single j 1)).ofLp) j2 = (Nᴴ) j2 j := by
    intro j2
    simp [Matrix.mulVec]
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [hsq] at hle
  simp only [hentry] at hle
  rw [Matrix.l2_opNorm_conjTranspose] at hle
  calc ∑ j2, ‖N j j2‖ ^ 2 = ∑ j2, ‖(Nᴴ) j2 j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j2 _ => ?_
        simp [Matrix.conjTranspose_apply]
    _ ≤ _ := by nlinarith [hle]

/-- **Column energy**: the squared ℓ² norm of any column of `N` is at most `‖N‖_op²`. -/
theorem col_energy_le_l2_opNorm_sq {d : ℕ} (N : Operator d) (j : Fin d) :
    ∑ j1, ‖N j1 j‖ ^ 2 ≤ (‖N‖) ^ 2 := by
  have h := row_energy_le_l2_opNorm_sq (Nᴴ) j
  rw [Matrix.l2_opNorm_conjTranspose] at h
  calc ∑ j1, ‖N j1 j‖ ^ 2 = ∑ j1, ‖(Nᴴ) j j1‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j1 _ => ?_
        simp [Matrix.conjTranspose_apply]
    _ ≤ _ := h

/-- **Claim D.3, part 3** (operator-norm form, p. 16): `‖DSplit(N)‖_F ≤ √(2 Σ_j 2^{b_j}) ‖N‖_op`. -/
theorem claim_D3_dsplit_opNorm {d : ℕ} (b : Fin d → ℕ) (N : Operator d) :
    frobNormIdx (dsplitOp b N) ≤ Real.sqrt (2 * ∑ j, (2 : ℝ) ^ (b j)) * ‖N‖ := by
  have hrow : ∀ j1, ∑ j2, Complex.normSq (N j1 j2) ≤ (‖N‖) ^ 2 := by
    intro j1
    have := row_energy_le_l2_opNorm_sq N j1
    simpa [Complex.normSq_eq_norm_sq] using this
  have hcol : ∀ j2, ∑ j1, Complex.normSq (N j1 j2) ≤ (‖N‖) ^ 2 := by
    intro j2
    have := col_energy_le_l2_opNorm_sq N j2
    simpa [Complex.normSq_eq_norm_sq] using this
  have h := claim_D3_dsplit_frobNormSq_le b N (‖N‖ ^ 2) hrow hcol
  have hR : (Real.sqrt (2 * ∑ j, (2 : ℝ) ^ (b j)) * ‖N‖) ^ 2 =
      2 * (∑ j, (2 : ℝ) ^ (b j)) * ‖N‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc frobNormIdx (dsplitOp b N) = Real.sqrt (frobNormSqIdx (dsplitOp b N)) := rfl
    _ ≤ Real.sqrt ((Real.sqrt (2 * ∑ j, (2 : ℝ) ^ (b j)) * ‖N‖) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hR]
        exact h
    _ = Real.sqrt (2 * ∑ j, (2 : ℝ) ^ (b j)) * ‖N‖ := Real.sqrt_sq (by positivity)

/-! ### Part 3: Claim D.4 — Kraus decomposition and trace preservation -/

/-- Kraus amplitude `2^{-B/2}` of the uniform-length-`B` Kraus operators of `Split`. -/
noncomputable def krausScalar (B : ℕ) : ℝ := 1 / Real.sqrt ((2 : ℝ) ^ B)

theorem krausScalar_sq (B : ℕ) : krausScalar B ^ 2 = 1 / (2 : ℝ) ^ B := by
  rw [krausScalar, one_div, inv_pow, Real.sq_sqrt (by positivity), one_div]

/-- **Claim D.4** (Appendix D, p. 16): the Kraus operator
`K_t[(j,s), j'] = δ_{jj'} [s ≺ t] · 2^{-B/2}` for `t ∈ {0,1}^B` with `B ≥ max_j b_j`. -/
noncomputable def krausSplit {d : ℕ} (b : Fin d → ℕ) {B : ℕ} (hB : ∀ j, b j ≤ B)
    (t : Fin B → Bool) :
    Matrix (SplitIndex d b) (Fin d) ℂ :=
  Matrix.of fun x j' =>
    if x.1 = j' then
      (if isPrefixOf (hB x.1) x.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0)
    else 0

theorem krausSplit_apply {d B : ℕ} (b : Fin d → ℕ) (hB : ∀ j, b j ≤ B) (t : Fin B → Bool)
    (x : SplitIndex d b) (j' : Fin d) :
    krausSplit b hB t x j' =
      if x.1 = j' then
        (if isPrefixOf (hB x.1) x.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0)
      else 0 := rfl

theorem krausSplit_apply_mk {d B : ℕ} (b : Fin d → ℕ) (hB : ∀ j, b j ≤ B) (t : Fin B → Bool)
    (j : Fin d) (s : Fin (b j) → Bool) (j' : Fin d) :
    krausSplit b hB t ⟨j, s⟩ j' =
      if j = j' then
        (if isPrefixOf (hB j) s t = true then ((krausScalar B : ℝ) : ℂ) else 0)
      else 0 := rfl

/-- **Claim D.4**, Kraus form (Appendix D, p. 16): for `B ≥ max_j b_j`,
`Split_b(M) = Σ_{t ∈ {0,1}^B} K_t M K_t†`. -/
theorem split_eq_sum_kraus {d B : ℕ} (b : Fin d → ℕ) (hB : ∀ j, b j ≤ B) (M : Operator d)
    (x y : SplitIndex d b) :
    (∑ t : Fin B → Bool, (krausSplit b hB t * M * (krausSplit b hB t)ᴴ) x y) = splitOp b M x y := by
  have hentry : ∀ t : Fin B → Bool,
      (krausSplit b hB t * M * (krausSplit b hB t)ᴴ) x y =
        (if isPrefixOf (hB x.1) x.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0) * M x.1 y.1 *
          star (if isPrefixOf (hB y.1) y.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0) := by
    intro t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Finset.sum_mul]
    simp only [krausSplit_apply, ite_zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [cplx_star_ite, cplx_star_ofReal, star_zero]
    by_cases hx : isPrefixOf (hB x.1) x.2 t = true
    · simp only [ite_eq_left hx]
      simp only [mul_ite_zero_right, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [ite_eq_right hx]
      simp
  simp_rw [hentry]
  have hstar : ∀ t : Fin B → Bool,
      star (if isPrefixOf (hB y.1) y.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0) =
        (if isPrefixOf (hB y.1) y.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0) := by
    intro t
    rw [cplx_star_ite, cplx_star_ofReal, star_zero]
  simp_rw [hstar]
  have hterm : ∀ t : Fin B → Bool,
      ((if isPrefixOf (hB x.1) x.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0) * M x.1 y.1 *
        (if isPrefixOf (hB y.1) y.2 t = true then ((krausScalar B : ℝ) : ℂ) else 0)) =
      (if isPrefixOf (hB x.1) x.2 t = true ∧ isPrefixOf (hB y.1) y.2 t = true then
        ((krausScalar B * krausScalar B : ℝ) : ℂ) * M x.1 y.1 else 0) := by
    intro t
    by_cases hx : isPrefixOf (hB x.1) x.2 t = true
    · by_cases hy : isPrefixOf (hB y.1) y.2 t = true
      · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩]
        push_cast
        ring
      · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right (fun hc : _ ∧ _ => hy hc.2)]
        ring
    · rw [ite_eq_right hx, ite_eq_right (fun hc : _ ∧ _ => hx hc.1)]
      ring
  simp_rw [hterm]
  rw [sum_ite_const_weight]
  rw [prefix_pair_count_ext (hB x.1) (hB y.1) x.2 y.2]
  rw [splitOp_apply]
  have hmB : max (b x.1) (b y.1) ≤ B := max_le (hB x.1) (hB y.1)
  have hrc : ((2 : ℂ) ^ (B - max (b x.1) (b y.1))) * (Complex.ofReal (1 / (2 : ℝ) ^ B)) =
      Complex.ofReal (1 / (2 : ℝ) ^ max (b x.1) (b y.1)) := by
    have hr : (2 : ℝ) ^ (B - max (b x.1) (b y.1)) * (1 / (2 : ℝ) ^ B) =
        1 / (2 : ℝ) ^ max (b x.1) (b y.1) := by
      field_simp
      rw [← pow_add, Nat.sub_add_cancel hmB]
    exact_mod_cast hr
  by_cases hrel : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left hrel, ite_eq_left hrel]
    rw [show krausScalar B * krausScalar B = krausScalar B ^ 2 from (pow_two _).symm,
      krausScalar_sq, ← mul_assoc, hrc]
    push_cast
    ring
  · rw [ite_eq_right hrel, ite_eq_right hrel]
    ring

/-- **Claim D.4**, Kraus form (Appendix D, p. 16): `Split_b(M) = Σ_t K_t M K_t†` as matrices. -/
theorem claim_D4_split_eq_sum_kraus {d B : ℕ} (b : Fin d → ℕ) (hB : ∀ j, b j ≤ B)
    (M : Operator d) :
    splitOp b M = ∑ t : Fin B → Bool, krausSplit b hB t * M * (krausSplit b hB t)ᴴ := by
  apply Matrix.ext
  intro x y
  rw [Matrix.sum_apply]
  exact (split_eq_sum_kraus b hB M x y).symm

/-- **Claim D.4**, trace preservation (Appendix D, p. 16): `Σ_t K_t† K_t = I_d`. -/
theorem krausSplit_tp {d B : ℕ} (b : Fin d → ℕ) (hB : ∀ j, b j ≤ B) :
    ∑ t : Fin B → Bool, (krausSplit b hB t)ᴴ * krausSplit b hB t = 1 := by
  have hinner : ∀ (t : Fin B → Bool) (j : Fin d) (Q : Prop) [Decidable Q],
      (∑ s : Fin (b j) → Bool,
        (if (Q ∧ isPrefixOf (hB j) s t = true) then ((krausScalar B ^ 2 : ℝ) : ℂ) else 0)) =
      (if Q then ((krausScalar B ^ 2 : ℝ) : ℂ) else 0) := by
    intro t j Q
    by_cases hQ : Q
    · rw [ite_eq_left hQ]
      have hpt : ∀ s : Fin (b j) → Bool,
          (if (Q ∧ isPrefixOf (hB j) s t = true) then ((krausScalar B ^ 2 : ℝ) : ℂ) else 0) =
            ((krausScalar B ^ 2 : ℝ) : ℂ) *
              (if isPrefixOf (hB j) s t = true then (1 : ℂ) else 0) := by
        intro s
        by_cases hp : isPrefixOf (hB j) s t = true
        · rw [ite_eq_left ⟨hQ, hp⟩, ite_eq_left hp, mul_one]
        · rw [ite_eq_right (fun hc => hp hc.2), ite_eq_right hp, mul_zero]
      simp_rw [hpt]
      rw [← Finset.mul_sum, sum_isPrefixOf_unique, mul_one]
    · rw [ite_eq_right hQ]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right (fun hc => hQ hc.1)]
  apply Matrix.ext
  intro j' j''
  simp only [Matrix.sum_apply, Matrix.one_apply]
  have hentry : ∀ t : Fin B → Bool,
      ((krausSplit b hB t)ᴴ * krausSplit b hB t) j' j'' =
        (if j' = j'' then ((krausScalar B ^ 2 : ℝ) : ℂ) else 0) := by
    intro t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_sigma]
    have hpt : ∀ (j : Fin d) (s : Fin (b j) → Bool),
        star (krausSplit b hB t ⟨j, s⟩ j') * krausSplit b hB t ⟨j, s⟩ j'' =
          (if (j = j' ∧ j = j'') ∧ isPrefixOf (hB j) s t = true then
            ((krausScalar B ^ 2 : ℝ) : ℂ) else 0) := by
      intro j s
      rw [krausSplit_apply_mk, krausSplit_apply_mk, cplx_star_ite, cplx_star_ite,
        cplx_star_ofReal, star_zero]
      by_cases h1 : j = j'
      · by_cases h2 : j = j''
        · rw [ite_eq_left h1, ite_eq_left h2]
          by_cases hp : isPrefixOf (hB j) s t = true
          · rw [ite_eq_left hp, ite_eq_left ⟨⟨h1, h2⟩, hp⟩]
            push_cast
            ring
          · rw [ite_eq_right hp, ite_eq_right (fun hc : _ ∧ _ => hp hc.2)]
            ring
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc : _ ∧ _ => h2 hc.1.2)]
          ring
      · rw [ite_eq_right h1, ite_eq_right (fun hc : _ ∧ _ => h1 hc.1.1)]
        ring
    simp_rw [hpt]
    have hstep : ∀ j : Fin d,
        (∑ s : Fin (b j) → Bool,
          (if (j = j' ∧ j = j'') ∧ isPrefixOf (hB j) s t = true then
            ((krausScalar B ^ 2 : ℝ) : ℂ) else 0)) =
        (if j = j' ∧ j = j'' then ((krausScalar B ^ 2 : ℝ) : ℂ) else 0) :=
      fun j => hinner t j (j = j' ∧ j = j'')
    simp_rw [hstep]
    by_cases hj : j' = j''
    · subst hj
      simp only [and_self]
      rw [Finset.sum_ite_eq']
      simp
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (fun hc => hj (hc.1.symm.trans hc.2))]
  simp_rw [hentry]
  by_cases hj : j' = j''
  · subst hj
    simp only [ite_true]
    rw [Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, krausScalar_sq]
    push_cast
    have hq : (2 : ℂ) ^ B ≠ 0 := by positivity
    field_simp [hq]
  · simp only [ite_eq_right hj]
    simp

/-! ### Part 3b: Linearity, Hermiticity, Trace, and the Displayed `2 × 2` Instance -/

theorem splitOp_add {d : ℕ} (b : Fin d → ℕ) (M N : Operator d) :
    splitOp b (M + N) = splitOp b M + splitOp b N := by
  funext x y
  simp only [Matrix.add_apply, splitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, add_div]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    simp

theorem splitOp_sub {d : ℕ} (b : Fin d → ℕ) (M N : Operator d) :
    splitOp b (M - N) = splitOp b M - splitOp b N := by
  funext x y
  simp only [Matrix.sub_apply, splitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, sub_div]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    simp

theorem splitOp_smul {d : ℕ} (b : Fin d → ℕ) (c : ℂ) (M : Operator d) :
    splitOp b (c • M) = c • splitOp b M := by
  funext x y
  simp only [Matrix.smul_apply, smul_eq_mul, splitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h, ite_eq_left h, mul_div_assoc']
  · rw [ite_eq_right h, ite_eq_right h]
    simp

theorem splitOp_zero {d : ℕ} (b : Fin d → ℕ) : splitOp b 0 = 0 := by
  funext x y
  simp only [Matrix.zero_apply, splitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h, zero_div]
  · rw [ite_eq_right h]

theorem dsplitOp_add {d : ℕ} (b : Fin d → ℕ) (M N : Operator d) :
    dsplitOp b (M + N) = dsplitOp b M + dsplitOp b N := by
  funext x y
  simp only [Matrix.add_apply, dsplitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    simp

theorem dsplitOp_sub {d : ℕ} (b : Fin d → ℕ) (M N : Operator d) :
    dsplitOp b (M - N) = dsplitOp b M - dsplitOp b N := by
  funext x y
  simp only [Matrix.sub_apply, dsplitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    simp

theorem dsplitOp_smul {d : ℕ} (b : Fin d → ℕ) (c : ℂ) (M : Operator d) :
    dsplitOp b (c • M) = c • dsplitOp b M := by
  funext x y
  simp only [Matrix.smul_apply, smul_eq_mul, dsplitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    simp

theorem dsplitOp_zero {d : ℕ} (b : Fin d → ℕ) : dsplitOp b 0 = 0 := by
  funext x y
  simp only [Matrix.zero_apply, dsplitOp_apply]
  by_cases h : prefixRelated x.2 y.2 = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

/-- `Split` preserves Hermiticity. -/
theorem splitOp_conjTranspose {d : ℕ} (b : Fin d → ℕ) (M : Operator d) :
    (splitOp b M)ᴴ = splitOp b (Mᴴ) := by
  funext x y
  simp only [Matrix.conjTranspose_apply, splitOp_apply]
  rw [cplx_star_ite, star_div₀, cplx_star_ofReal]
  by_cases h : prefixRelated y.2 x.2 = true
  · rw [ite_eq_left h, ite_eq_left (prefixRelated_symm h), max_comm]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (prefixRelated_symm hc)), star_zero]

/-- `DSplit` preserves Hermiticity. -/
theorem dsplitOp_conjTranspose {d : ℕ} (b : Fin d → ℕ) (M : Operator d) :
    (dsplitOp b M)ᴴ = dsplitOp b (Mᴴ) := by
  funext x y
  simp only [Matrix.conjTranspose_apply, dsplitOp_apply]
  rw [cplx_star_ite]
  by_cases h : prefixRelated y.2 x.2 = true
  · rw [ite_eq_left h, ite_eq_left (prefixRelated_symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (prefixRelated_symm hc)), star_zero]

/-- Trace is preserved: `Tr Split_b(M) = Tr M`, since each entry `M_{jj}` is repeated
`2^{b_j}` times with weight `2^{-b_j}`. -/
theorem splitOp_trace {d : ℕ} (b : Fin d → ℕ) (M : Operator d) :
    (splitOp b M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, splitOp_apply, Fintype.sum_sigma]
  have hrel : ∀ (j : Fin d) (s : Fin (b j) → Bool), prefixRelated s s = true :=
    fun j s => prefixRelated_of_le (le_refl _) (isPrefixOf_refl s)
  simp only [hrel, ite_true, max_self]
  have hinner : ∀ j : Fin d,
      (∑ s : Fin (b j) → Bool, M j j / Complex.ofReal ((2 : ℝ) ^ (b j))) = M j j := by
    intro j
    rw [Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have hq : (2 : ℂ) ^ (b j) ≠ 0 := by positivity
    field_simp [hq]
  simp_rw [hinner]

/-- The parameter choice `b = (2, 1)` of the displayed `2 × 2` instance (p. 15). -/
def b21 : Fin 2 → ℕ := fun j => if j = 0 then 2 else 1

/-- The generic `2 × 2` matrix `[[a11, a12], [a21, a22]]`. -/
def m21 (a11 a12 a21 a22 : ℂ) : Operator 2 := ![![a11, a12], ![a21, a22]]

/-- Row/column enumeration of `SplitIndex b21`: `(0,00), (0,01), (0,10), (0,11), (1,0), (1,1)`. -/
def enum21 : Fin 6 → SplitIndex 2 b21 :=
  ![⟨0, ![false, false]⟩, ⟨0, ![false, true]⟩, ⟨0, ![true, false]⟩, ⟨0, ![true, true]⟩,
    ⟨1, ![false]⟩, ⟨1, ![true]⟩]

/-- The `6 × 6` matrix displayed on p. 15 for `Split_{2,1}`. -/
noncomputable def split21Expected (a11 a12 a21 a22 : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ![![a11 / 4, 0, 0, 0, a12 / 4, 0],
    ![0, a11 / 4, 0, 0, a12 / 4, 0],
    ![0, 0, a11 / 4, 0, 0, a12 / 4],
    ![0, 0, 0, a11 / 4, 0, a12 / 4],
    ![a21 / 4, a21 / 4, 0, 0, a22 / 2, 0],
    ![0, 0, a21 / 4, a21 / 4, 0, a22 / 2]]

/-- The displayed `2 × 2` instance of Definition D.1 (p. 15), machine-checked entry by entry. -/
theorem splitOp_two_by_two (a11 a12 a21 a22 : ℂ) (i j : Fin 6) :
    splitOp b21 (m21 a11 a12 a21 a22) (enum21 i) (enum21 j) =
      split21Expected a11 a12 a21 a22 i j := by
  fin_cases i <;> fin_cases j <;>
    rw [splitOp_apply] <;>
    simp [prefixRelated, isPrefixOf, b21, enum21, m21, split21Expected] <;> norm_num

/-! ### Part 4: Reduction Parameters (Theorem D.6 proof, p. 17) -/

/-- Nonnegativity in `ℂ` of an embedded nonnegative real. -/
theorem cplx_nonneg_ofReal {r : ℝ} (h : 0 ≤ r) : (0 : ℂ) ≤ Complex.ofReal r := by
  rw [Complex.le_def]
  exact ⟨by simpa using h, by simp⟩

/-- **Dimension bound** (p. 17): if `λ` is a probability vector on `[d]` and every `b_j`
satisfies `2^{b_j} ≤ 2 d λ_j` whenever `b_j ≥ 1`, then `k = Σ_j 2^{b_j} ≤ 4 d`. -/
theorem splitDim_le_four_mul_dim {d : ℕ} (b : Fin d → ℕ) (lam : Fin d → ℝ)
    (hnonneg : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1)
    (hkey : ∀ j, 1 ≤ b j → (2 : ℝ) ^ (b j) ≤ 2 * d * lam j) :
    splitDim b ≤ 4 * d := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hterm : ∀ j : Fin d, ((2 ^ (b j) : ℕ) : ℝ) ≤ 1 + 2 * (d : ℝ) * lam j := by
    intro j
    by_cases hb : b j = 0
    · rw [hb]
      simp only [Nat.pow_zero, Nat.cast_one]
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd) (hnonneg j)
      linarith
    · have h1 : 1 ≤ b j := Nat.one_le_iff_ne_zero.mpr hb
      have hle := hkey j h1
      push_cast
      linarith [hle]
  have hsum2 : (∑ j : Fin d, (1 + 2 * (d : ℝ) * lam j)) = (d : ℝ) + 2 * (d : ℝ) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    simp
  have hfinal : ((splitDim b : ℕ) : ℝ) ≤ ((4 * d : ℕ) : ℝ) := by
    calc ((splitDim b : ℕ) : ℝ) = ∑ j : Fin d, ((2 ^ (b j) : ℕ) : ℝ) := by
          push_cast [splitDim]
          rfl
      _ ≤ ∑ j : Fin d, (1 + 2 * (d : ℝ) * lam j) := Finset.sum_le_sum fun j _ => hterm j
      _ = (d : ℝ) + 2 * (d : ℝ) := hsum2
      _ ≤ ((4 * d : ℕ) : ℝ) := by push_cast; linarith
  exact (Nat.cast_le (α := ℝ)).mp hfinal

/-- **Dimension bound for the minimal choice**: if `b_j` is the least integer with
`2^{b_j} ≥ d λ_j`, i.e. `2^{b_j - 1} < d λ_j` for `b_j ≥ 1`, then `k ≤ 4 d`. -/
theorem splitDim_le_four_mul_dim_of_minimal {d : ℕ} (b : Fin d → ℕ) (lam : Fin d → ℝ)
    (hnonneg : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1)
    (hmin : ∀ j, 0 < b j → (2 : ℝ) ^ (b j - 1) < (d : ℝ) * lam j) :
    splitDim b ≤ 4 * d := by
  apply splitDim_le_four_mul_dim b lam hnonneg hsum
  intro j h1
  have hpos : 0 < b j := lt_of_lt_of_le Nat.zero_lt_one h1
  have hlt := hmin j hpos
  have hidx : b j - 1 + 1 = b j := by omega
  have hpow : (2 : ℝ) ^ (b j) = 2 * (2 : ℝ) ^ (b j - 1) := by
    conv_lhs => rw [← hidx]
    exact pow_succ' _ _
  rw [hpow]
  linarith

/-- For a diagonal state `ρ' = diag(λ)`, `Split(ρ')` is diagonal with entries `λ_j / 2^{b_j}`
(equal-length strings are prefix-comparable only when equal). -/
theorem splitOp_diagonal_apply {d : ℕ} (b : Fin d → ℕ) (lam : Fin d → ℝ) (x y : SplitIndex d b) :
    splitOp b (Matrix.diagonal (fun j => Complex.ofReal (lam j))) x y =
      if x = y then Complex.ofReal (lam x.1) / Complex.ofReal ((2 : ℝ) ^ (b x.1)) else 0 := by
  rcases x with ⟨j1, s1⟩
  rcases y with ⟨j2, s2⟩
  simp only [splitOp_apply, Matrix.diagonal_apply]
  by_cases h1 : j1 = j2
  · subst h1
    by_cases h2 : s1 = s2
    · subst h2
      have hrel : prefixRelated s1 s1 = true :=
        prefixRelated_of_le (le_refl _) (isPrefixOf_refl s1)
      simp only [ite_eq_left hrel, max_self, ite_true]
    · have hrel : ¬ prefixRelated s1 s2 = true := by
        intro hc
        have hp : isPrefixOf (le_refl (b j1)) s1 s2 = true := by
          rw [prefixRelated_eq_left (le_refl _)] at hc
          exact hc
        rw [isPrefixOf_eq_true_iff] at hp
        exact h2 (funext hp)
      rw [ite_eq_left rfl, ite_eq_right hrel]
      exact (ite_eq_right (fun hcon => h2 (eq_of_heq (Sigma.mk.inj_iff.mp hcon).2))).symm
  · rw [ite_eq_right h1, ite_eq_right (fun hcon => h1 (Sigma.mk.inj_iff.mp hcon).1)]
    split_ifs <;> simp

/-- **Diagonal Loewner bound** (p. 17): if `λ_j ≥ 0` and `d λ_j ≤ 2^{b_j}`, then for
`ρ' = diag(λ)` the difference `(1/d) I_k − Split(ρ')` is positive semidefinite. -/
theorem splitOp_diagonal_loewner {d : ℕ} (hd : 0 < d) (b : Fin d → ℕ) (lam : Fin d → ℝ)
    (_hnonneg : ∀ j, 0 ≤ lam j) (hkey : ∀ j, (d : ℝ) * lam j ≤ (2 : ℝ) ^ (b j)) :
    (Complex.ofReal (1 / (d : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) -
      splitOp b (Matrix.diagonal (fun j => Complex.ofReal (lam j)))).PosSemidef := by
  have heq : (Complex.ofReal (1 / (d : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) -
      splitOp b (Matrix.diagonal (fun j => Complex.ofReal (lam j)))) =
      Matrix.diagonal (fun x => Complex.ofReal (1 / (d : ℝ) - lam x.1 / (2 : ℝ) ^ (b x.1))) := by
    funext x y
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      splitOp_diagonal_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      push_cast
      ring
    · simp [hxy]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  intro x
  apply cplx_nonneg_ofReal
  have hq : (0 : ℝ) < (2 : ℝ) ^ (b x.1) := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [sub_nonneg, div_le_div_iff₀ hq hdR]
  calc lam x.1 * (d : ℝ) = (d : ℝ) * lam x.1 := mul_comm _ _
    _ ≤ (2 : ℝ) ^ (b x.1) := hkey x.1
    _ = 1 * (2 : ℝ) ^ (b x.1) := by ring

/-- The recentered state `σ = (1/3)((4/k) I_k − Split(ρ'))` (p. 17). -/
noncomputable def recenteredSigma {d : ℕ} (b : Fin d → ℕ) (k : ℕ) (ρ' : Operator d) :
    Matrix (SplitIndex d b) (SplitIndex d b) ℂ :=
  Complex.ofReal (1 / 3 : ℝ) • (Complex.ofReal (4 / (k : ℝ)) •
    (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) - splitOp b ρ')

/-- **Validity of σ** (p. 17): for `k ≤ 4d` and a diagonal `ρ' = diag(λ)` with
`d λ_j ≤ 2^{b_j}`, the recentered state `σ` is positive semidefinite. -/
theorem recenteredSigma_posSemidef {d : ℕ} (hd : 0 < d) (b : Fin d → ℕ) (k : ℕ)
    (hk0 : 0 < k) (hk : k ≤ 4 * d) (lam : Fin d → ℝ) (hnonneg : ∀ j, 0 ≤ lam j)
    (hkey : ∀ j, (d : ℝ) * lam j ≤ (2 : ℝ) ^ (b j)) :
    (recenteredSigma b k (Matrix.diagonal (fun j => Complex.ofReal (lam j)))).PosSemidef := by
  have hloew := splitOp_diagonal_loewner hd b lam hnonneg hkey
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hkR' : ((k : ℝ)) ≤ 4 * (d : ℝ) := by exact_mod_cast hk
  have hord : (1 : ℝ) / (d : ℝ) ≤ 4 / (k : ℝ) :=
    (div_le_div_iff₀ hdR hkR).mpr (by nlinarith)
  have hnn : (0 : ℝ) ≤ 4 / (k : ℝ) - 1 / (d : ℝ) := sub_nonneg.mpr hord
  have hsum : (Complex.ofReal (4 / (k : ℝ) - 1 / (d : ℝ)) •
        (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) +
      (Complex.ofReal (1 / (d : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) -
        splitOp b (Matrix.diagonal (fun j => Complex.ofReal (lam j))))).PosSemidef :=
    Matrix.PosSemidef.add (Matrix.PosSemidef.one.smul (cplx_nonneg_ofReal hnn)) hloew
  have heq : (Complex.ofReal (4 / (k : ℝ) - 1 / (d : ℝ)) •
        (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) +
      (Complex.ofReal (1 / (d : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) -
        splitOp b (Matrix.diagonal (fun j => Complex.ofReal (lam j))))) =
      Complex.ofReal (4 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) -
        splitOp b (Matrix.diagonal (fun j => Complex.ofReal (lam j))) := by
    push_cast
    module
  unfold recenteredSigma
  rw [← heq]
  exact Matrix.PosSemidef.smul hsum (cplx_nonneg_ofReal (by positivity))

/-- **Unit trace of σ**: if `Tr ρ' = 1` and `k` is the split dimension, then `Tr σ = 1`. -/
theorem recenteredSigma_trace {d : ℕ} (b : Fin d → ℕ) (k : ℕ) (hk : splitDim b = k)
    (hk0 : 0 < k) (ρ' : Operator d) (htr : ρ'.trace = 1) :
    (recenteredSigma b k ρ').trace = 1 := by
  unfold recenteredSigma
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, splitOp_trace,
    htr, card_splitIndex, hk]
  have hkR : ((k : ℝ) : ℂ) ≠ 0 := by
    intro hcon
    have h0 : (k : ℝ) = 0 := Complex.ofReal_eq_zero.mp hcon
    exact hk0.ne' (by exact_mod_cast h0)
  simp only [smul_eq_mul]
  push_cast
  field_simp [hkR]
  ring

/-- The rebalanced state `ρ̃ = (3/4) σ + (1/4) Split(ρ)` (p. 17). -/
noncomputable def rebalancedState {d : ℕ} (b : Fin d → ℕ)
    (σ : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) (ρ : Operator d) :
    Matrix (SplitIndex d b) (SplitIndex d b) ℂ :=
  Complex.ofReal (3 / 4 : ℝ) • σ + Complex.ofReal (1 / 4 : ℝ) • splitOp b ρ

/-- **Balance identity** (p. 17): `ρ̃ − I_k/k = (1/4) Split(ρ − ρ')`. -/
theorem rebalancedState_balance {d : ℕ} (b : Fin d → ℕ) (k : ℕ) (ρ ρ' : Operator d) :
    rebalancedState b (recenteredSigma b k ρ') ρ -
        Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) =
      Complex.ofReal (1 / 4 : ℝ) • splitOp b (ρ - ρ') := by
  unfold rebalancedState recenteredSigma
  rw [splitOp_sub]
  module

/-- `‖Split(X)‖_F ≤ ‖X‖_F` (Claim D.3, part 1, in norm form). -/
theorem frobNormIdx_splitOp_le {d : ℕ} (b : Fin d → ℕ) (X : Operator d) :
    frobNormIdx (splitOp b X) ≤ frobNorm X :=
  Real.sqrt_le_sqrt (claim_D3_split_frobNormSq_le b X)

/-- Squared Frobenius norm under scaling by an embedded real scalar. -/
theorem frobNormSqIdx_ofReal_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (A : Matrix ι ι ℂ) : frobNormSqIdx (Complex.ofReal c • A) = c ^ 2 * frobNormSqIdx A := by
  rw [frobNormSqIdx_eq_sum, frobNormSqIdx_eq_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Frobenius norm under scaling by a nonnegative real scalar. -/
theorem frobNormIdx_ofReal_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix ι ι ℂ) : frobNormIdx (Complex.ofReal c • A) = c * frobNormIdx A := by
  unfold frobNormIdx
  rw [frobNormSqIdx_ofReal_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **Frobenius bound for the rebalanced state** (p. 17):
`‖ρ̃ − I_k/k‖_F = (1/4) ‖Split(ρ − ρ')‖_F ≤ (1/4) ‖ρ − ρ'‖_F`. -/
theorem frobNormIdx_rebalanced_le {d : ℕ} (b : Fin d → ℕ) (k : ℕ) (ρ ρ' : Operator d) :
    frobNormIdx (rebalancedState b (recenteredSigma b k ρ') ρ -
        Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) ≤
      (1 / 4 : ℝ) * frobNorm (ρ - ρ') := by
  rw [rebalancedState_balance, frobNormIdx_ofReal_smul (by norm_num)]
  exact mul_le_mul_of_nonneg_left (frobNormIdx_splitOp_le b _) (by norm_num)

/-- **Claim D.3, part 3** (Frobenius form): `‖DSplit(N)‖_F² ≤ 2 (Σ_j 2^{b_j}) ‖N‖_F²`. -/
theorem claim_D3_dsplit_frobNormSq_le_frobNorm {d : ℕ} (b : Fin d → ℕ) (N : Operator d) :
    frobNormSqIdx (dsplitOp b N) ≤ 2 * (∑ j, (2 : ℝ) ^ (b j)) * frobNormSq N := by
  have hnonneg : ∀ j1 j2 : Fin d, 0 ≤ Complex.normSq (N j1 j2) := fun j1 j2 => Complex.normSq_nonneg _
  have hrow : ∀ j1, ∑ j2, Complex.normSq (N j1 j2) ≤ frobNormSq N := by
    intro j1
    rw [frobNormSq_eq_sum_normSq]
    exact Finset.single_le_sum (f := fun j2 => ∑ j2' : Fin d, Complex.normSq (N j2 j2'))
      (fun j _ => Finset.sum_nonneg fun j2 _ => hnonneg j j2) (Finset.mem_univ j1)
  have hcol : ∀ j2, ∑ j1, Complex.normSq (N j1 j2) ≤ frobNormSq N := by
    intro j2
    rw [frobNormSq_eq_sum_normSq]
    calc ∑ j1, Complex.normSq (N j1 j2)
        ≤ ∑ j1, ∑ j2' : Fin d, Complex.normSq (N j1 j2') :=
          Finset.sum_le_sum fun j1 _ =>
            Finset.single_le_sum (f := fun j2' => Complex.normSq (N j1 j2'))
              (fun j2' _ => hnonneg j1 j2') (Finset.mem_univ j2)
      _ = _ := rfl
  exact claim_D3_dsplit_frobNormSq_le b N (frobNormSq N) hrow hcol

/-! ### Part 5a: Theorem C.6 on an arbitrary finite index type -/

/-- Traceless part on an arbitrary finite index type: `A − (Tr A / |ι|) I`. -/
noncomputable def tracelessPartIdx {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A - (A.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ)

/-- Matrix reindexed along `e : ι ≃ Fin n`, with entries `A (e.symm i) (e.symm j)`. -/
def mapEquiv {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (A : Matrix ι ι ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A (e.symm i) (e.symm j)

theorem mapEquiv_apply {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (A : Matrix ι ι ℂ)
    (i j : Fin n) : mapEquiv e A i j = A (e.symm i) (e.symm j) := rfl

/-- Trace is invariant under reindexing. -/
theorem mapEquiv_trace {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (A : Matrix ι ι ℂ) :
    (mapEquiv e A).trace = A.trace := by
  simp only [Matrix.trace]
  exact Equiv.sum_comp e.symm (fun x => A x x)

/-- Hilbert–Schmidt inner product is invariant under simultaneous reindexing. -/
theorem mapEquiv_hsInner {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (A B : Matrix ι ι ℂ) : hsInner (mapEquiv e A) (mapEquiv e B) = hsInnerIdx A B := by
  rw [hsInner_eq_sum, hsInnerIdx_eq_sum]
  simp only [mapEquiv_apply]
  calc ∑ i : Fin n, ∑ j : Fin n, star (A (e.symm i) (e.symm j)) * B (e.symm i) (e.symm j)
      = ∑ x : ι, ∑ j : Fin n, star (A x (e.symm j)) * B x (e.symm j) :=
        Equiv.sum_comp e.symm (fun x => ∑ j : Fin n, star (A x (e.symm j)) * B x (e.symm j))
    _ = ∑ x : ι, ∑ y : ι, star (A x y) * B x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Equiv.sum_comp e.symm (fun y => star (A x y) * B x y)

/-- Squared Frobenius norm is invariant under simultaneous reindexing. -/
theorem mapEquiv_frobNormSq {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (A : Matrix ι ι ℂ) : frobNormSq (mapEquiv e A) = frobNormSqIdx A := by
  rw [frobNormSq_eq_sum_normSq, frobNormSqIdx_eq_sum]
  simp only [mapEquiv_apply]
  calc ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A (e.symm i) (e.symm j))
      = ∑ x : ι, ∑ j : Fin n, Complex.normSq (A x (e.symm j)) :=
        Equiv.sum_comp e.symm (fun x => ∑ j : Fin n, Complex.normSq (A x (e.symm j)))
    _ = ∑ x : ι, ∑ y : ι, Complex.normSq (A x y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Equiv.sum_comp e.symm (fun y => Complex.normSq (A x y))

/-- Reindexing preserves Hermitian conjugation. -/
theorem mapEquiv_conjTranspose {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (A : Matrix ι ι ℂ) : (mapEquiv e A)ᴴ = mapEquiv e (Aᴴ) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, mapEquiv_apply]

/-- Reindexing preserves subtraction. -/
theorem mapEquiv_sub {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (A B : Matrix ι ι ℂ) :
    mapEquiv e (A - B) = mapEquiv e A - mapEquiv e B := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, mapEquiv_apply]

/-- Traceless part commutes with reindexing. -/
theorem mapEquiv_tracelessPartIdx {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (A : Matrix ι ι ℂ) :
    mapEquiv e (tracelessPartIdx A) = tracelessPart (mapEquiv e A) := by
  have hcard : Fintype.card ι = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  apply Matrix.ext
  intro i j
  simp only [tracelessPartIdx, tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mapEquiv_apply, mapEquiv_trace, hcard,
    Equiv.apply_symm_apply, Equiv.symm_apply_eq]

/-- **Theorem C.6 on an arbitrary finite index type**: the balanced-state guarantee of
`theorem_C6_balanced_classical_shadows` transported along the enumeration `ι ≃ Fin |ι|`. -/
theorem theorem_C6_general_index {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) {m t : ℕ} (hd : 10 ≤ n)
    (hm : 0 < m)
    {ε θ : ℝ} (hε : 0 < ε)
    (ht_eq : (t : ℝ) = (n : ℝ) ^ 2 / 100)
    (hm_ge : (10 ^ 7 : ℝ) / (ε ^ 2 * (n : ℝ) ^ 2) ≤ (m : ℝ))
    (hθ_lo : ((t : ℝ) ^ (3 / 2 : ℝ)) / 4 ≤ θ)
    (p : FinDist Ω) (Ehat : Ω → Matrix ι ι ℂ) (E meanEhat : Matrix ι ι ℂ)
    (hE_tr : E.trace = 0)
    (hEhat_tr : ∀ ω, (Ehat ω).trace = 0)
    (hE_norm : frobNormIdx E ≤ Real.sqrt ε / (n : ℝ) ^ 5)
    (hbias : frobNormIdx (meanEhat - E) ≤ (10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNormIdx E ^ 2 / θ)
    (O : Matrix ι ι ℂ) (hO : Oᴴ = O) (hO_nz : 0 < frobNormIdx O)
    (hmean_inner : p.expect (fun ω => hsInnerReIdx (tracelessPartIdx O) (Ehat ω)) =
      hsInnerReIdx (tracelessPartIdx O) meanEhat)
    (hvar : p.expect (fun ω =>
        (hsInnerReIdx (tracelessPartIdx O) (Ehat ω) - hsInnerReIdx (tracelessPartIdx O) meanEhat) ^ 2) ≤
      (8 * frobNormSqIdx (tracelessPartIdx O) / ((m : ℝ) * θ ^ 2)) * (4 * (t : ℝ) ^ (3 / 2 : ℝ))) :
    (∑ ω ∈ Finset.univ.filter (fun ω =>
        ε * frobNormIdx O / Real.sqrt (n : ℝ) ≤
          |hsInnerReIdx O (Ehat ω) - hsInnerReIdx O E|),
        p.prob ω) ≤ (1 / 10 : ℝ) := by
  have htr (A : Matrix ι ι ℂ) : (mapEquiv e A).trace = A.trace := mapEquiv_trace e A
  have hre (A B : Matrix ι ι ℂ) : hsInnerRe (mapEquiv e A) (mapEquiv e B) = hsInnerReIdx A B := by
    unfold hsInnerRe hsInnerReIdx
    rw [← mapEquiv_hsInner e A B]
  have hfs (A : Matrix ι ι ℂ) : frobNormSq (mapEquiv e A) = frobNormSqIdx A :=
    mapEquiv_frobNormSq e A
  have hfn (A : Matrix ι ι ℂ) : frobNorm (mapEquiv e A) = frobNormIdx A := by
    unfold frobNorm frobNormIdx
    rw [hfs]
  have htl (A : Matrix ι ι ℂ) :
      mapEquiv e (tracelessPartIdx A) = tracelessPart (mapEquiv e A) :=
    mapEquiv_tracelessPartIdx e A
  have hmain := theorem_C6_balanced_classical_shadows (d := n) hd hm hε ht_eq hm_ge hθ_lo p
    (fun ω => mapEquiv e (Ehat ω)) (mapEquiv e E) (mapEquiv e meanEhat)
    (by rw [htr]; exact hE_tr)
    (fun ω => by rw [htr]; exact hEhat_tr ω)
    (by rw [hfn]; exact hE_norm)
    (by rw [← mapEquiv_sub, hfn (meanEhat - E), hfn E]; exact hbias)
    (mapEquiv e O) (by rw [mapEquiv_conjTranspose, hO]) (by rw [hfn]; exact hO_nz)
    (by rw [← htl]; simp only [hre]; exact hmean_inner)
    (by rw [← htl]; simp only [hfs, hre]; exact hvar)
  have hset : (Finset.univ.filter (fun ω =>
      ε * frobNormIdx O / Real.sqrt (n : ℝ) ≤
        |hsInnerReIdx O (Ehat ω) - hsInnerReIdx O E|)) =
      (Finset.univ.filter (fun ω =>
      ε * frobNorm (mapEquiv e O) / Real.sqrt (n : ℝ) ≤
        |hsInnerRe (mapEquiv e O) (mapEquiv e (Ehat ω)) - hsInnerRe (mapEquiv e O) (mapEquiv e E)|)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfn O, hre O (Ehat ω), hre O E]
  rw [hset]
  exact hmain

/-! ### Part 5b: Median-of-blocks amplification with a per-block failure hypothesis -/

/-- Pure analytic tail: `3^{B/2} / 2^B ≤ δ` whenever `8 log(1/δ) ≤ B`. -/
theorem median_tail_three_halves_pow {B : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hcount : 8 * Real.log (1 / δ) ≤ B) : (3 : ℝ) ^ (B / 2) / 2 ^ B ≤ δ := by
  have hp : (3 : ℝ) ^ (B / 2) ≤ ((7 / 4 : ℝ) ^ 2) ^ (B / 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc (3 : ℝ) ^ (B / 2) / 2 ^ B ≤ ((7 / 4 : ℝ) ^ 2) ^ (B / 2) / 2 ^ B :=
        div_le_div_of_nonneg_right hp (by positivity)
    _ = (7 / 4 : ℝ) ^ (2 * (B / 2)) / 2 ^ B := by rw [pow_mul]
    _ ≤ (7 / 4 : ℝ) ^ B / 2 ^ B :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = (7 / 8 : ℝ) ^ B := by rw [← div_pow]; norm_num
    _ ≤ (Real.exp (-1 / 8)) ^ B := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]) _
    _ = Real.exp ((B : ℝ) * (-1 / 8)) := (Real.exp_nat_mul _ _).symm
    _ ≤ δ := by
        rw [← Real.exp_log hδ, Real.exp_le_exp]
        rw [one_div, Real.log_inv] at hcount
        linarith

/-- **Median-of-blocks amplification**: if each independent block mean `avg f ω₀` deviates from
`μ` by more than `ε` with probability at most `1/4`, then the median of `M` independent block
means deviates by more than `ε` with probability at most `3^{M/2}/2^M`. -/
theorem median_blocks_amplification {X : Type} [Fintype X] [DecidableEq X] {L M : ℕ}
    (p : FinDist X) (f : X → ℝ) (hM : 0 < M) (μ ε : ℝ)
    (hbad : p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|) ≤ 1 / 4) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → Fin L → X => ε < |p.medianOfMeans f ω - μ|),
      ∏ m, p.probOf (ω m) ≤ 3 ^ (M / 2) / 2 ^ M := by
  set q : FinDist (Fin L → X) :=
    ⟨p.probOf, fun ω => Finset.prod_nonneg fun i _ => p.nonneg _, p.sum_probOf L⟩ with hq
  have hrnn : 0 ≤ p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|) :=
    Finset.sum_nonneg fun ω₀ _ => Finset.prod_nonneg fun i _ => p.nonneg _
  have hsub : (Finset.univ.filter
        (fun ω : Fin M → Fin L → X => ε < |p.medianOfMeans f ω - μ|))
      ⊆ (Finset.univ.filter
        (fun ω : Fin M → Fin L → X => M - M / 2 ≤
          (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨Finset.mem_univ ω, p.medianOfMeans_bad_imp_many_bad f hM μ ε ω hω.2⟩
  have hprob : ∀ ω : Fin M → Fin L → X,
      (if M - M / 2 ≤ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
          then (1 : ℝ) else 0)
        ≤ 3 ^ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
          / 3 ^ (M - M / 2) := by
    intro ω
    by_cases h : M - M / 2 ≤ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
    · rw [ite_eq_left h, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) _), one_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    · rw [ite_eq_right h]
      positivity
  have hpow : ∀ ω : Fin M → Fin L → X,
      (3 : ℝ) ^ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
        = ∏ m : Fin M, if ε < |FinDist.avg f (ω m) - μ| then (3 : ℝ) else 1 := by
    intro ω
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hfactor : ∀ m : Fin M,
      (∑ ω₀ : Fin L → X, q.prob ω₀ * (if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1))
        = 1 + 2 * p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|) := by
    intro m
    have h2 : ∀ ω₀ : Fin L → X,
        p.probOf ω₀ * (if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1)
          = (if ε < |FinDist.avg f ω₀ - μ| then 3 * p.probOf ω₀ else p.probOf ω₀) := by
      intro ω₀
      by_cases h : ε < |FinDist.avg f ω₀ - μ| <;> simp only [h, ite_true, ite_false] <;> ring
    have htot : (∑ ω₀ ∈ Finset.univ.filter
          (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|), p.probOf ω₀)
        + (∑ ω₀ ∈ Finset.univ.filter
          (fun ω₀ : Fin L → X => ¬ ε < |FinDist.avg f ω₀ - μ|), p.probOf ω₀) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact p.sum_probOf L
    calc ∑ ω₀ : Fin L → X, q.prob ω₀ * (if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1)
        = ∑ ω₀ : Fin L → X, p.probOf ω₀ * (if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1) :=
          Finset.sum_congr rfl fun ω₀ _ => rfl
      _ = ∑ ω₀ : Fin L → X,
            (if ε < |FinDist.avg f ω₀ - μ| then 3 * p.probOf ω₀ else p.probOf ω₀) :=
          Finset.sum_congr rfl fun ω₀ _ => h2 ω₀
      _ = (∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|),
              3 * p.probOf ω₀)
            + (∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin L → X => ¬ ε < |FinDist.avg f ω₀ - μ|),
              p.probOf ω₀) := Finset.sum_ite ..
      _ = 3 * (∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|),
              p.probOf ω₀)
            + (∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin L → X => ¬ ε < |FinDist.avg f ω₀ - μ|),
              p.probOf ω₀) := by rw [Finset.mul_sum]
      _ = 3 * p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|)
            + (1 - p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|)) := by
          have hpos : (∑ ω₀ ∈ Finset.univ.filter
                (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|), p.probOf ω₀)
              = p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|) := rfl
          have hnot : (∑ ω₀ ∈ Finset.univ.filter
                (fun ω₀ : Fin L → X => ¬ ε < |FinDist.avg f ω₀ - μ|), p.probOf ω₀)
              = 1 - p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|) := by
            show (∑ ω₀ ∈ Finset.univ.filter
                  (fun ω₀ : Fin L → X => ¬ ε < |FinDist.avg f ω₀ - μ|), p.probOf ω₀)
                = 1 - (∑ ω₀ ∈ Finset.univ.filter
                  (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|), p.probOf ω₀)
            linarith
          rw [hpos, hnot]
      _ = 1 + 2 * p.probEvent (fun ω₀ : Fin L → X => ε < |FinDist.avg f ω₀ - μ|) := by ring
  have hprod : ∏ m : Fin M,
        (∑ ω₀ : Fin L → X, q.prob ω₀ * (if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1))
      ≤ ((3 : ℝ) / 2) ^ M := by
    calc ∏ m : Fin M,
          (∑ ω₀ : Fin L → X, q.prob ω₀ * (if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1))
        ≤ ∏ _m : Fin M, (3 : ℝ) / 2 := by
          refine Finset.prod_le_prod₀ (fun m _ => ?_) (fun m _ => ?_)
          · rw [hfactor m]; linarith
          · rw [hfactor m]; linarith
      _ = ((3 : ℝ) / 2) ^ M := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin M → Fin L → X => ε < |p.medianOfMeans f ω - μ|),
        ∏ m, p.probOf (ω m)
      = ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin M → Fin L → X => ε < |p.medianOfMeans f ω - μ|),
        q.probOf ω := Finset.sum_congr rfl fun ω _ => rfl
    _ ≤ ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin M → Fin L → X => M - M / 2 ≤
            (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card),
          q.probOf ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun ω _ _ => Finset.prod_nonneg fun i _ => q.nonneg _)
    _ = ∑ ω : Fin M → Fin L → X, q.probOf ω *
          (if M - M / 2 ≤ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
              then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ => by rw [mul_ite, mul_one, mul_zero]
    _ ≤ ∑ ω : Fin M → Fin L → X, q.probOf ω *
          (3 ^ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
            / 3 ^ (M - M / 2)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hprob ω)
          (Finset.prod_nonneg fun i _ => q.nonneg _)
    _ = (∑ ω : Fin M → Fin L → X, q.probOf ω *
          3 ^ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card)
          / 3 ^ (M - M / 2) := by
        have step : ∀ ω : Fin M → Fin L → X,
            q.probOf ω *
                (3 ^ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
                  / 3 ^ (M - M / 2))
              = (q.probOf ω *
                  3 ^ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card)
                / 3 ^ (M - M / 2) :=
          fun ω => (mul_div_assoc _ _ _).symm
        rw [Finset.sum_congr rfl fun ω _ => step ω, Finset.sum_div]
    _ = (∏ m : Fin M, ∑ ω₀ : Fin L → X,
            q.prob ω₀ * (if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1))
          / 3 ^ (M - M / 2) := by
        congr 1
        have step : ∀ ω : Fin M → Fin L → X,
            q.probOf ω * 3 ^ (Finset.univ.filter fun m => ε < |FinDist.avg f (ω m) - μ|).card
              = q.probOf ω *
                ∏ m : Fin M, if ε < |FinDist.avg f (ω m) - μ| then (3 : ℝ) else 1 :=
          fun ω => by rw [hpow ω]
        rw [Finset.sum_congr rfl fun ω _ => step ω]
        exact q.expect_prod (fun _ ω₀ => if ε < |FinDist.avg f ω₀ - μ| then (3 : ℝ) else 1)
    _ ≤ ((3 : ℝ) / 2) ^ M / 3 ^ (M - M / 2) :=
        div_le_div_of_nonneg_right hprod (pow_nonneg (by norm_num) _)
    _ = 3 ^ (M / 2) / 2 ^ M := by
        have h3K : (3 : ℝ) ^ (M - M / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2M : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero _ (by norm_num)
        have h3M : (3 : ℝ) ^ M = 3 ^ (M / 2) * 3 ^ (M - M / 2) := by
          rw [← pow_add]; congr 1; omega
        rw [div_pow, div_div, h3M]
        field_simp

/-! ### Part 5c: Theorem D.6 and Theorem 2.1 -/

/-- The high-precision shadow estimate of Theorem D.6 (p. 17):
`τ = ⟨O, ρ'⟩ + 4 ⟨DSplit(O), Ê⟩`. -/
noncomputable def d6Estimate {d : ℕ} (b : Fin d → ℕ) (O ρ' : Operator d)
    (Ê : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) : ℝ :=
  hsInnerRe O ρ' + 4 * hsInnerReIdx (dsplitOp b O) Ê

/-- Dual pairing with `DSplit` in the first slot: `⟨DSplit(N), Split(M)⟩ = ⟨M, N⟩`. -/
theorem hsInnerReIdx_dsplit_split {d : ℕ} (b : Fin d → ℕ) (M N : Operator d) :
    hsInnerReIdx (dsplitOp b N) (splitOp b M) = hsInnerRe N M := by
  rw [hsInnerReIdx_swap]
  unfold hsInnerReIdx hsInnerRe
  rw [claim_D3_dual_pairing]
  exact hsInnerReIdx_swap M N

/-- Exact form of the Theorem D.6 estimator error:
`⟨O, ρ⟩ − τ = 4 (⟨DSplit O, ρ̃ − I_k/k⟩ − ⟨DSplit O, Ê⟩)`. -/
theorem theorem_D6_estimate_identity {d : ℕ} (b : Fin d → ℕ) (k : ℕ) (ρ ρ' O : Operator d)
    (Ê : Matrix (SplitIndex d b) (SplitIndex d b) ℂ) :
    hsInnerRe O ρ - d6Estimate b O ρ' Ê =
      4 * (hsInnerReIdx (dsplitOp b O)
            (rebalancedState b (recenteredSigma b k ρ') ρ -
              Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
          hsInnerReIdx (dsplitOp b O) Ê) := by
  have hbal := rebalancedState_balance b k ρ ρ'
  have hsub : hsInnerRe O (ρ - ρ') = hsInnerRe O ρ - hsInnerRe O ρ' :=
    hsInnerReIdx_sub_right O ρ ρ'
  rw [hbal, hsInnerReIdx_ofReal_smul_right, hsInnerReIdx_dsplit_split, hsub]
  unfold d6Estimate
  ring

/-- **Theorem D.6** (statement on p. 16, proof on p. 17), error decomposition: if the balanced estimate `Ê` is `4ε`-accurate
for the rebalanced perturbation `ρ̃ − I_k/k`, then the estimate
`τ = ⟨O, ρ'⟩ + 4⟨DSplit(O), Ê⟩` satisfies `|⟨O, ρ⟩ − τ| ≤ 16 ε ‖O‖_F`. -/
theorem theorem_D6_error_decomposition {d : ℕ} (b : Fin d → ℕ) (k : ℕ) (ρ ρ' O : Operator d)
    (ε : ℝ) (Ê : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)
    (hbal : |hsInnerReIdx (dsplitOp b O)
        (rebalancedState b (recenteredSigma b k ρ') ρ -
          Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
        hsInnerReIdx (dsplitOp b O) Ê| ≤ 4 * ε * frobNorm O) :
    |hsInnerRe O ρ - d6Estimate b O ρ' Ê| ≤ 16 * ε * frobNorm O := by
  rw [theorem_D6_estimate_identity b k ρ ρ' O Ê, abs_mul, abs_of_nonneg (by norm_num)]
  calc (4 : ℝ) * |hsInnerReIdx (dsplitOp b O)
          (rebalancedState b (recenteredSigma b k ρ') ρ -
            Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
        hsInnerReIdx (dsplitOp b O) Ê| ≤ 4 * (4 * ε * frobNorm O) := by gcongr
    _ = 16 * ε * frobNorm O := by ring

/-- The median over `c` independent repetitions of a per-repetition estimate `f : Ω → ℝ`. -/
noncomputable def medianRepetition {Ω : Type} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω)
    (f : Ω → ℝ) {c : ℕ} (ω : Fin c → Ω) : ℝ :=
  p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω r)

/-- Identification `(Fin 1 → X) ≃ X`. -/
def fin1Equiv {X : Type} : (Fin 1 → X) ≃ X :=
  ⟨fun ω => ω 0, fun x _ => x,
    fun ω => funext fun i => congrArg ω (Subsingleton.elim (0 : Fin 1) i), fun _ => rfl⟩

/-- Probability of a single-sample event, written as a `Fin 1`-block event. -/
theorem probEvent_fin1 {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (f : X → ℝ)
    (μ ε : ℝ) :
    p.probEvent (fun ω₀ : Fin 1 → X => ε < |FinDist.avg f ω₀ - μ|) =
      ∑ x ∈ Finset.univ.filter (fun x => ε < |f x - μ|), p.prob x := by
  have havg : ∀ ω₀ : Fin 1 → X, FinDist.avg f ω₀ = f (ω₀ 0) := by
    intro ω₀
    unfold FinDist.avg
    simp
  have hconv : (∑ ω₀ : Fin 1 → X, (if ε < |f (ω₀ 0) - μ| then p.prob (ω₀ 0) else 0)) =
      ∑ x : X, (if ε < |f x - μ| then p.prob x else 0) :=
    Fintype.sum_equiv fin1Equiv _ _ (fun ω₀ => rfl)
  unfold FinDist.probEvent
  simp only [havg, FinDist.probOf, Fin.prod_univ_one]
  rw [Finset.sum_filter, hconv, ← Finset.sum_filter]

/-- Identification `(Fin c → Fin 1 → Ω) ≃ (Fin c → Ω)`. -/
def fin1ProdEquiv {c : ℕ} {Ω : Type} : (Fin c → Fin 1 → Ω) ≃ (Fin c → Ω) :=
  ⟨fun ω r => ω r 0, fun ω r _ => ω r,
    fun ω => funext fun r => funext fun i => congrArg (ω r) (Subsingleton.elim (0 : Fin 1) i),
    fun _ω => rfl⟩

/-- **Theorem 2.1** (p. 5; the median repetition step is on p. 17), median core: let `ε > 0`, `δ > 0`,
and `c ≥ 8 log(1/δ)`
independent repetitions with per-repetition estimate `f` and target `μ`. Assume that
`μ − f x = 4 (⟨DSplit O, ρ̃ − I_k/k⟩ − ⟨DSplit O, Ê x⟩)` and that each repetition satisfies
`Pr[2√2 ε ‖DSplit(O)‖_F / √k ≤ |⟨DSplit O, ρ̃ − I_k/k⟩ − ⟨DSplit O, Ê⟩|] ≤ 1/10`.
Then the median of the `c` repetitions deviates from `μ` by `16 ε ‖O‖_F` or more with
probability at most `δ`. -/
theorem theorem_2_1_median_failure {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {d k c : ℕ} (b : Fin d → ℕ) (hk : splitDim b = k) (hk0 : 0 < k) (hc0 : 0 < c)
    (ρ ρ' O : Operator d) (f : Ω → ℝ) (μ : ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hcount : 8 * Real.log (1 / δ) ≤ c)
    (p : FinDist Ω) (Ehat : Ω → Matrix (SplitIndex d b) (SplitIndex d b) ℂ)
    (hid : ∀ x : Ω, μ - f x =
      4 * (hsInnerReIdx (dsplitOp b O)
            (rebalancedState b (recenteredSigma b k ρ') ρ -
              Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
          hsInnerReIdx (dsplitOp b O) (Ehat x)))
    (hrep : ∑ ω ∈ Finset.univ.filter (fun ω =>
        (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b O) / Real.sqrt (k : ℝ) ≤
          |hsInnerReIdx (dsplitOp b O)
              (rebalancedState b (recenteredSigma b k ρ') ρ -
                Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
            hsInnerReIdx (dsplitOp b O) (Ehat ω)|),
        p.prob ω ≤ 1 / 10) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
        16 * ε * frobNorm O < |medianRepetition p f ω - μ|),
      p.probOf ω ≤ δ := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  -- ‖DSplit(O)‖_F ≤ √(2k) ‖O‖_F
  have hsum : (∑ j, (2 : ℝ) ^ (b j)) = (k : ℝ) := by
    rw [← hk]
    push_cast [splitDim]
    rfl
  have h := claim_D3_dsplit_frobNormSq_le_frobNorm b O
  rw [hsum] at h
  have hnorm : frobNormIdx (dsplitOp b O) ≤ Real.sqrt (2 * (k : ℝ)) * frobNorm O := by
    have h1 : Real.sqrt (frobNormSqIdx (dsplitOp b O)) ≤
        Real.sqrt (2 * (k : ℝ) * frobNormSq O) := Real.sqrt_le_sqrt h
    have h2 : Real.sqrt (2 * (k : ℝ) * frobNormSq O) =
        Real.sqrt (2 * (k : ℝ)) * frobNorm O := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)), ← frobNorm_sq O,
        Real.sqrt_sq (frobNorm_nonneg O)]
    unfold frobNormIdx
    exact h1.trans_eq h2
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hkR' : Real.sqrt ((k : ℝ)) ≠ 0 := by positivity
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hnorm
  have hbound : (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b O) / Real.sqrt (k : ℝ) ≤
      4 * ε * frobNorm O := by
    calc (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b O) / Real.sqrt (k : ℝ)
        ≤ (2 * Real.sqrt 2 * ε) * (Real.sqrt 2 * Real.sqrt (k : ℝ) * frobNorm O) /
            Real.sqrt (k : ℝ) := by
          gcongr
      _ = (2 * (Real.sqrt 2 * Real.sqrt 2) * ε * (Real.sqrt (k : ℝ) / Real.sqrt (k : ℝ))) *
          frobNorm O := by ring
      _ = 4 * ε * frobNorm O := by rw [hs2, div_self hkR']; ring
  -- a bad repetition forces the balanced bad event
  have hbad_event : ∀ x : Ω, 16 * ε * frobNorm O < |f x - μ| →
      (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b O) / Real.sqrt (k : ℝ) ≤
        |hsInnerReIdx (dsplitOp b O)
            (rebalancedState b (recenteredSigma b k ρ') ρ -
              Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
          hsInnerReIdx (dsplitOp b O) (Ehat x)| := by
    intro x hx
    have habs : |f x - μ| = 4 * |hsInnerReIdx (dsplitOp b O)
        (rebalancedState b (recenteredSigma b k ρ') ρ -
          Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
        hsInnerReIdx (dsplitOp b O) (Ehat x)| := by
      have hfe : f x - μ = -(4 * (hsInnerReIdx (dsplitOp b O)
          (rebalancedState b (recenteredSigma b k ρ') ρ -
            Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
          hsInnerReIdx (dsplitOp b O) (Ehat x))) := by linarith [hid x]
      rw [hfe, abs_neg, abs_mul, abs_of_pos (by norm_num)]
    rw [habs] at hx
    linarith [hbound]
  have hsub : (Finset.univ.filter (fun x => 16 * ε * frobNorm O < |f x - μ|)) ⊆
      Finset.univ.filter (fun ω =>
        (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b O) / Real.sqrt (k : ℝ) ≤
          |hsInnerReIdx (dsplitOp b O)
              (rebalancedState b (recenteredSigma b k ρ') ρ -
                Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
            hsInnerReIdx (dsplitOp b O) (Ehat ω)|) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hbad_event x (Finset.mem_filter.mp hx).2⟩
  have hbad : p.probEvent (fun ω₀ : Fin 1 → Ω => 16 * ε * frobNorm O < |FinDist.avg f ω₀ - μ|) ≤
      1 / 4 := by
    rw [probEvent_fin1]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => p.nonneg x)) (le_trans hrep (by norm_num))
  have hamp := median_blocks_amplification (X := Ω) (L := 1) p f hc0 μ (16 * ε * frobNorm O) hbad
  have htail := median_tail_three_halves_pow (B := c) hδ hcount
  have hmed : ∀ ω' : Fin c → Fin 1 → Ω,
      p.medianOfMeans f ω' = p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω' r 0) := by
    intro ω'
    congr 1
    funext r
    funext i
    exact congrArg (ω' r) (Subsingleton.elim i 0)
  simp only [hmed] at hamp
  rw [Finset.sum_filter]
  have hconv : (∑ ω' : Fin c → Fin 1 → Ω,
      (if 16 * ε * frobNorm O <
          |p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω' r 0) - μ|
        then ∏ r, p.probOf (ω' r) else 0)) =
      ∑ ω : Fin c → Ω,
        (if 16 * ε * frobNorm O < |medianRepetition p f ω - μ| then p.probOf ω else 0) :=
    Fintype.sum_equiv fin1ProdEquiv _ _ (fun ω' => by
      show (if 16 * ε * frobNorm O <
            |p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω' r 0) - μ|
          then ∏ r, p.probOf (ω' r) else 0) =
        (if 16 * ε * frobNorm O <
            |p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω' r 0) - μ|
          then p.probOf (fun (r : Fin c) => ω' r 0) else 0)
      simp only [FinDist.probOf, Fin.prod_univ_one])
  rw [← hconv, ← Finset.sum_filter]
  exact hamp.trans htail

/-- **Theorem 2.1** (p. 5) with the Theorem D.6 estimator: under the per-repetition balanced
guarantee for `Ê`, the median over `c ≥ 8 log(1/δ)` repetitions of
`τ = ⟨O, ρ'⟩ + 4⟨DSplit O, Ê⟩` deviates from `⟨O, ρ⟩` by `16 ε ‖O‖_F` or more with
probability at most `δ`. -/
theorem theorem_2_1_high_precision_shadows {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {d k c : ℕ} (b : Fin d → ℕ) (hk : splitDim b = k) (hk0 : 0 < k) (hc0 : 0 < c)
    (ρ ρ' O : Operator d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hcount : 8 * Real.log (1 / δ) ≤ c)
    (p : FinDist Ω) (Ehat : Ω → Matrix (SplitIndex d b) (SplitIndex d b) ℂ)
    (hrep : ∑ ω ∈ Finset.univ.filter (fun ω =>
        (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b O) / Real.sqrt (k : ℝ) ≤
          |hsInnerReIdx (dsplitOp b O)
              (rebalancedState b (recenteredSigma b k ρ') ρ -
                Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
            hsInnerReIdx (dsplitOp b O) (Ehat ω)|),
        p.prob ω ≤ 1 / 10) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
        16 * ε * frobNorm O <
          |medianRepetition p (fun x => d6Estimate b O ρ' (Ehat x)) ω - hsInnerRe O ρ|),
      p.probOf ω ≤ δ :=
  theorem_2_1_median_failure b hk hk0 hc0 ρ ρ' O (fun x => d6Estimate b O ρ' (Ehat x))
    (hsInnerRe O ρ) hε hδ hcount p Ehat (fun x => theorem_D6_estimate_identity b k ρ ρ' O (Ehat x))
    hrep


/-! ### Part 6: Theorem 2.1 ledgers (many observables, copies, storage, asymptotic comparison) -/

/-- Nonnegativity of the product probability of an independent sample record. -/
theorem finDist_probOf_nonneg {X : Type} [Fintype X] (p : FinDist X) {L : ℕ} (ω : Fin L → X) :
    (0 : ℝ) ≤ p.probOf ω := by
  show (0 : ℝ) ≤ ∏ i, p.prob (ω i)
  refine Finset.prod_induction (fun i => p.prob (ω i)) (fun r : ℝ => 0 ≤ r) ?_ zero_le_one ?_
  · intro a b ha hb
    exact mul_nonneg ha hb
  · intro i _
    exact p.nonneg (ω i)

/-- Union bound over `m` events, in filter form, for any nonnegative weight. -/
theorem filter_exists_weight_le {Ω : Type} [Fintype Ω] {m : ℕ} (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (Bad : Fin m → Ω → Prop) [∀ i, DecidablePred (Bad i)] :
    (∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, Bad i ω), w ω) ≤
      ∑ i, ∑ ω ∈ Finset.univ.filter (Bad i), w ω := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hpt : ∀ ω ∈ (Finset.univ : Finset Ω),
      (if ∃ i, Bad i ω then w ω else 0) ≤ ∑ i, (if Bad i ω then w ω else 0) := by
    intro ω _
    by_cases h : ∃ i, Bad i ω
    · rw [ite_eq_left h]
      obtain ⟨i, hi⟩ := id h
      calc (w ω) = (if Bad i ω then w ω else 0) := (ite_eq_left hi).symm
        _ ≤ ∑ j, (if Bad j ω then w ω else 0) :=
            Finset.single_le_sum (f := fun j => if Bad j ω then w ω else 0)
              (fun j _ => by split_ifs <;> first | exact hw ω | exact le_rfl) (Finset.mem_univ i)
    · rw [ite_eq_right h]
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs <;> first | exact hw ω | exact le_rfl
  exact Finset.sum_le_sum hpt

/-- **Theorem 2.1** for `m` observables (p. 5; p. 6: the estimate "can be used to estimate any set
of `m` observables `O₁, …, O_m` with probability `1 − mδ`"): with `c ≥ 8 log(m/δ)` repetitions
and the per-repetition balanced guarantee for every observable `O_i`, the median estimates of all
`m` observables are simultaneously `16 ε ‖O_i‖_F`-accurate with probability at least `1 − δ`. -/
theorem theorem_2_1_many_observables {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {d k c r : ℕ} (b : Fin d → ℕ) (hk : splitDim b = k) (hk0 : 0 < k) (hc0 : 0 < c) (hr : 0 < r)
    (ρ ρ' : Operator d) (O : Fin r → Operator d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hcount : 8 * Real.log (r / δ) ≤ c)
    (p : FinDist Ω) (Ehat : Ω → Matrix (SplitIndex d b) (SplitIndex d b) ℂ)
    (hrep : ∀ i, ∑ ω ∈ Finset.univ.filter (fun ω =>
        (2 * Real.sqrt 2 * ε) * frobNormIdx (dsplitOp b (O i)) / Real.sqrt (k : ℝ) ≤
          |hsInnerReIdx (dsplitOp b (O i))
              (rebalancedState b (recenteredSigma b k ρ') ρ -
                Complex.ofReal (1 / (k : ℝ)) • (1 : Matrix (SplitIndex d b) (SplitIndex d b) ℂ)) -
            hsInnerReIdx (dsplitOp b (O i)) (Ehat ω)|),
        p.prob ω ≤ 1 / 10) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
        ∃ i, 16 * ε * frobNorm (O i) <
          |medianRepetition p (fun x => d6Estimate b (O i) ρ' (Ehat x)) ω - hsInnerRe (O i) ρ|),
      p.probOf ω ≤ δ := by
  have hδi : (0 : ℝ) < δ / r := div_pos hδ (by exact_mod_cast hr)
  have hcount' : 8 * Real.log (1 / (δ / r)) ≤ c := by
    rw [← one_div_div] at hcount
    exact hcount
  have hsingle := filter_exists_weight_le p.probOf (fun ω => finDist_probOf_nonneg p ω)
    (fun (i : Fin r) (ω : Fin c → Ω) =>
      16 * ε * frobNorm (O i) <
        |medianRepetition p (fun x => d6Estimate b (O i) ρ' (Ehat x)) ω - hsInnerRe (O i) ρ|)
  have hsum : (∑ i, ∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
      16 * ε * frobNorm (O i) <
        |medianRepetition p (fun x => d6Estimate b (O i) ρ' (Ehat x)) ω - hsInnerRe (O i) ρ|),
      p.probOf ω) ≤ δ := by
    calc (∑ i, ∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
        16 * ε * frobNorm (O i) <
          |medianRepetition p (fun x => d6Estimate b (O i) ρ' (Ehat x)) ω - hsInnerRe (O i) ρ|),
        p.probOf ω) ≤ ∑ i, δ / r :=
          Finset.sum_le_sum fun i _ =>
            theorem_2_1_high_precision_shadows b hk hk0 hc0 ρ ρ' (O i) hε hδi hcount' p Ehat (hrep i)
      _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        field_simp [Ne.symm (Nat.cast_ne_zero.mpr hr.ne')]
  exact hsingle.trans hsum

/-- Dimension-free copy bound of Theorem 2.1 (p. 5: the rate "is dimension independent"): with
`t = d²/100`, `m ≤ 10⁷/(ε²d²) + 1` and `c ≤ 8 log(1/δ) + 1` repetitions, the total number of
copies satisfies `c · m · t ≤ (8 log(1/δ) + 1) · 100001/ε²` for every `d ≥ 10` and `ε ≤ 1/d¹²`. -/
theorem theorem_2_1_total_copies {d m t c : ℕ} (hd : 10 ≤ d) {ε δ : ℝ} (hε : 0 < ε)
    (hε_hi : ε ≤ 1 / (d : ℝ) ^ 12) (ht_eq : (t : ℝ) = (d : ℝ) ^ 2 / 100)
    (hm_le : (m : ℝ) ≤ 10 ^ 7 / (ε ^ 2 * (d : ℝ) ^ 2) + 1)
    (hclo : (c : ℝ) ≤ 8 * Real.log (1 / δ) + 1) :
    ((c * (m * t) : ℕ) : ℝ) ≤ (8 * Real.log (1 / δ) + 1) * 100001 / ε ^ 2 := by
  have h := theorem_C6_total_copies_O_inv_eps_sq (d := d) hd hε hε_hi ht_eq hm_le
  rw [Nat.cast_mul] at h
  have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast (Nat.zero_le c)
  push_cast
  calc (c : ℝ) * ((m : ℝ) * t) ≤ (c : ℝ) * (100001 / ε ^ 2) :=
        mul_le_mul_of_nonneg_left h hc0
    _ ≤ (8 * Real.log (1 / δ) + 1) * (100001 / ε ^ 2) :=
        mul_le_mul_of_nonneg_right hclo (by positivity)
    _ = (8 * Real.log (1 / δ) + 1) * 100001 / ε ^ 2 := by ring

/-- Classical storage of Theorem D.6 (p. 16: "O(d² log(1/δ)) real numbers"): storing the
Hermitian `d × d` reference state `ρ′` (`d²` reals), the `d` integers `b_j`, and one Hermitian
`k × k` estimate (`k²` reals, `k ≤ 4d`) per repetition for `c ≤ 8 log(1/δ) + 1` repetitions takes
at most `146 (log(1/δ) + 1) d²` real numbers. -/
theorem theorem_D6_storage_bound {d k c : ℕ} (hd : 0 < d) (hk : k ≤ 4 * d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hclo : (c : ℝ) ≤ 8 * Real.log (1 / δ) + 1) :
    (c : ℝ) * (k : ℝ) ^ 2 + (d : ℝ) ^ 2 + d ≤
      146 * (Real.log (1 / δ) + 1) * (d : ℝ) ^ 2 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (k : ℝ) ≤ 4 * d := by exact_mod_cast hk
  have hk2 : (k : ℝ) ^ 2 ≤ 16 * (d : ℝ) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hkR)
      (add_nonneg (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ)) (by positivity : (0 : ℝ) ≤ (k : ℝ)))
    nlinarith
  have hinv : (1 : ℝ) ≤ 1 / δ := by
    rw [one_div]
    exact (one_le_inv₀ hδ0).mpr hδ
  have hL : (0 : ℝ) ≤ Real.log (1 / δ) := Real.log_nonneg hinv
  have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast (Nat.zero_le c)
  have h1 : (c : ℝ) * (k : ℝ) ^ 2 ≤ (8 * Real.log (1 / δ) + 1) * (16 * (d : ℝ) ^ 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left hk2 hc0) ?_
    exact mul_le_mul_of_nonneg_right hclo (by positivity)
  have h2 : (d : ℝ) ^ 2 + d ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
  have h3 : 0 ≤ Real.log (1 / δ) * (d : ℝ) ^ 2 := mul_nonneg hL (by positivity)
  nlinarith

/-- A positive constant times a square tends to infinity along `atTop`. -/
theorem const_mul_sq_tendsto_atTop {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun x : ℝ => C * x ^ 2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rcases le_or_gt 0 b with hb | hb
  · filter_upwards [Filter.eventually_ge_atTop (Real.sqrt (b / C) + 1)] with x hx
    have hxC : Real.sqrt (b / C) ≤ x := by linarith
    have hsq : b / C ≤ x ^ 2 := by
      refine le_trans (le_of_eq (Real.sq_sqrt (div_nonneg hb hC.le)).symm)
        ((sq_le_sq₀ (Real.sqrt_nonneg (b / C))
          (le_trans (Real.sqrt_nonneg (b / C)) hxC)).mpr hxC)
    calc b = C * (b / C) := by field_simp [ne_of_gt hC]
      _ ≤ C * x ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le
  · filter_upwards with x
    have h0 : (0 : ℝ) ≤ C * x ^ 2 := by positivity
    linarith

/-- Asymptotic advantage of Theorem 2.1 over the prior shadow-tomography bound
`O(log²(m) · log(d)/ε⁴)` (p. 3–4): as the inverse precision `x = 1/ε` grows, the ratio of that
bound to the present `A log(m/δ)/ε²` bound tends to infinity. -/
theorem prior_tomography_bound_ratio_tendsto {A d m δ : ℝ} (hA : 0 < A) (hd : 1 < d)
    (hm : 1 < m) (hδ : 0 < δ) (hδm : δ < m) :
    Filter.Tendsto (fun x : ℝ =>
      (Real.log m ^ 2 * Real.log d * x ^ 4) / (A * Real.log (m / δ) * x ^ 2))
      Filter.atTop Filter.atTop := by
  have hdpos : (0 : ℝ) < Real.log d := (Real.log_pos_iff (by linarith)).mpr hd
  have hmpos : (0 : ℝ) < Real.log m := (Real.log_pos_iff (by linarith)).mpr hm
  have hmp : (0 : ℝ) < Real.log (m / δ) := by
    apply (Real.log_pos_iff (div_pos (by linarith : (0 : ℝ) < m) hδ).le).mpr
    exact (one_lt_div_iff).mpr (Or.inl ⟨hδ, hδm⟩)
  have hconst : (0 : ℝ) < Real.log m ^ 2 * Real.log d / (A * Real.log (m / δ)) := by
    positivity
  have hrw : (fun x : ℝ =>
      (Real.log m ^ 2 * Real.log d * x ^ 4) / (A * Real.log (m / δ) * x ^ 2)) =
      fun x => (Real.log m ^ 2 * Real.log d / (A * Real.log (m / δ))) * x ^ 2 := by
    funext x
    field_simp [ne_of_gt hA, ne_of_gt hmp]
  rw [hrw]
  exact const_mul_sq_tendsto_atTop hconst

/-- Asymptotic advantage of Theorem 2.1 over the prior classical-shadows bound `O(d log(m)/ε²)`
(p. 3–4): as the dimension grows, the ratio of that bound to the present dimension-independent
bound `A log(m/δ)/ε²` tends to infinity. -/
theorem prior_classical_shadows_bound_ratio_tendsto {A ε m δ : ℝ} (hA : 0 < A) (hε : ε ≠ 0)
    (hm : 1 < m) (hδ : 0 < δ) (hδm : δ < m) :
    Filter.Tendsto (fun x : ℝ =>
      (x * Real.log m / ε ^ 2) / (A * Real.log (m / δ) / ε ^ 2)) Filter.atTop Filter.atTop := by
  have hmpos : (0 : ℝ) < Real.log m := (Real.log_pos_iff (by linarith)).mpr hm
  have hmp : (0 : ℝ) < Real.log (m / δ) := by
    apply (Real.log_pos_iff (div_pos (by linarith : (0 : ℝ) < m) hδ).le).mpr
    exact (one_lt_div_iff).mpr (Or.inl ⟨hδ, hδm⟩)
  have hconst : (0 : ℝ) < Real.log m / (A * Real.log (m / δ)) := by positivity
  have hrw : (fun x : ℝ =>
      (x * Real.log m / ε ^ 2) / (A * Real.log (m / δ) / ε ^ 2)) =
      fun x => (Real.log m / (A * Real.log (m / δ))) * x := by
    funext x
    field_simp [hε, ne_of_gt hA, ne_of_gt hmp]
  rw [hrw]
  exact Filter.Tendsto.const_mul_atTop hconst Filter.tendsto_id

end QatlibClassicalShadows.Papers.HighPrecShad24.SplittingAndMainTheorem
