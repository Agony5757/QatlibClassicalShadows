/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HighPrecShad24.SplittingAndMainTheorem
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Projection Reduction to the Medium-Accuracy Regime (Appendix E)

Formalizes the structural content of Appendix E and the informal Theorem 2.2 of Sitan Chen,
Jerry Li, and Allen Liu, *Optimal high-precision shadow estimation* (`arXiv:2407.13874v1`).

* **Part 1 (Definition E.1)**: the projected matrix `M_{V₁,…,Vₖ}` (`projMatrix`), whose
  `(i, j)` entry is `Tr(Vᵢ† M Vⱼ)` off the diagonal and `0` on the diagonal; Hermiticity for
  Hermitian `M`; the full compression `∑ₗ Aₗ M Aₗ†` (`projBlock`), which equals
  `M_V + diag(Tr(Vᵢ† M Vᵢ))`; and the vanishing of the pairing of a diagonal matrix with a
  projected matrix.
* **Part 2 (the block channel of Theorem E.7)**: the Kraus decomposition of the map
  `M ↦ blockdiag(R M R†, c · (Tr(Vᵢ† M Vⱼ))ᵢⱼ)` into `K₀ = [R; 0]` and `Kₗ = [0; √c Aₗ]`, its
  trace-preservation identity `K₀† K₀ + ∑ₗ Kₗ† Kₗ = R† R + c ∑ᵢ VᵢVᵢ† = I_d` for
  `R† R = Y = I_d − c ∑ᵢ VᵢVᵢ†`, and complete positivity.
* **Part 3 (the post-selected state)**: `ρ' = (ρ_V + diag(Tr(Vᵢ†ρVᵢ))) / α` has unit trace and
  is positive semidefinite; `⟨ρ', O_V⟩ = ⟨ρ_V, O_V⟩ / α`; `α ≥ c` under the concentration
  event `c I ⪯ ∑ᵢ VᵢVᵢ†`.
* **Part 4 (Theorem E.7, deterministic core)**: the estimate `τ = (5 d β / (k − 1)) τ'`, the
  error decomposition `|τ − (10β/α)⟨ρ,O⟩| ≤ (10β/α)·γ + (5dβ/(k−1))·η`, the `β`-step
  `|10β/α − 1| ≤ 0.1ε`, the final accuracy `|τ − ⟨ρ,O⟩| ≤ ε`, and the failure budget.
* **Part 5 (Claim E.2 and Corollary E.4, conditional forms)**: unbiasedness of `⟨M_V, N_V⟩`
  from the per-pair second moment, the Chebyshev tail `20 d / (k² γ²)` from a variance bound,
  and the `1/10` tail for `γ = 0.2ε` when `k ≥ 100 √d / ε`.
* **Part 5b (Claim E.2 from uncorrelated entries, pp. 17–18)**: the pairwise second moment
  `𝔼[conj(Tr(U† M U′)) Tr(U† N U′)] = m σ² ⟨M, N⟩` from entry-level hypotheses (common diagonal
  second moment `σ`, vanishing off-diagonal correlations, independence of the two sheets on
  pairs of entries), which yields the unbiasedness of Claim E.2 for any such family.
* **Part 6 (Theorem 2.2)**: the parameter arithmetic of the medium-accuracy regime.
* **Part 7 (Theorem E.7, assembled)**: the single-run failure union bound over the five failure
  events of the proof (total `0.23 ≤ 1/4`), the median amplification `c ≥ 8 log(1/δ)` giving
  failure probability at most `δ`, the kept-fraction lower bound `β ≥ 9/1000`, and the per-run and
  total copy budgets `(1000/9) f + C/ε²` and `(8 log(1/δ) + 1) ((1000/9) f + C/ε²)`.

The Gaussian computations themselves (the per-pair second moment of Claim E.2, the variance bound
of Claim E.3 and the matrix concentration of Claim E.5) are not formalized here; they enter as
explicit hypotheses, as do the kept-fraction concentration and the inner solver's guarantee.
-/

@[expose] public section

namespace QatlibClassicalShadows.Papers.HighPrecShad24.RandomProjectionReduction

open scoped BigOperators ComplexOrder Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows
open QatlibClassicalShadows.Papers.HighPrecShad24.SplittingAndMainTheorem

/-! ### Part 1: Definition E.1 (the projected matrix `M_{V₁,…,Vₖ}`) -/

/-- **Definition E.1** (p. 17): for `V₁, …, Vₖ ∈ ℂ^{d×m}` and `M ∈ ℂ^{d×d}`, `M_{V₁,…,Vₖ}`
is the `k × k` matrix whose `(i, j)` entry is `Tr(Vᵢ† M Vⱼ)` when `i ≠ j` and `0` otherwise. -/
def projMatrix {d k m : ℕ} (M : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if i = j then 0 else ((V i)ᴴ * M * V j).trace

theorem projMatrix_apply {d k m : ℕ} (M : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (i j : Fin k) :
    projMatrix M V i j = if i = j then 0 else ((V i)ᴴ * M * V j).trace := rfl

theorem projMatrix_diag_zero {d k m : ℕ} (M : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (i : Fin k) : projMatrix M V i i = 0 := by
  rw [projMatrix_apply, ite_eq_left rfl]

theorem projMatrix_offdiag {d k m : ℕ} (M : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    {i j : Fin k} (h : i ≠ j) : projMatrix M V i j = ((V i)ᴴ * M * V j).trace := by
  rw [projMatrix_apply, ite_eq_right h]

/-- Conjugation swaps the two matrices `Vᵢ, Vⱼ` in a projected trace of a Hermitian `M`. -/
theorem trace_proj_conj {d k m : ℕ} {M : Operator d} (hM : Mᴴ = M)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (i j : Fin k) :
    star (((V j)ᴴ * M * V i).trace) = ((V i)ᴴ * M * V j).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hM, Matrix.mul_assoc]

theorem projMatrix_conjTranspose {d k m : ℕ} {M : Operator d} (hM : Mᴴ = M)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) : (projMatrix M V)ᴴ = projMatrix M V := by
  funext i j
  simp only [Matrix.conjTranspose_apply, projMatrix_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.symm)]
    exact trace_proj_conj hM V i j

/-- Pairing of a projected matrix with a diagonal matrix vanishes: `M_{V₁,…,Vₖ}` has zero
diagonal (Theorem E.7: "`O_{V₁,…,Vₖ}` is 0 on the diagonal by definition"). -/
theorem hsInnerIdx_projMatrix_diagonal {d k m : ℕ} (g : Fin k → ℂ) (O : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    hsInnerIdx (projMatrix O V) (Matrix.diagonal g) = 0 := by
  rw [hsInnerIdx_eq_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp only [Matrix.diagonal_apply, projMatrix_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Row `i` of the `l`-th column operator `Aₗ`: `Aₗ[i, p] = conj(Vᵢ[p, l])`. -/
def projCol {d k m : ℕ} (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (l : Fin m) :
    Matrix (Fin k) (Fin d) ℂ :=
  Matrix.of fun i p => star (V i p l)

theorem projCol_apply {d k m : ℕ} (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (l : Fin m)
    (i : Fin k) (p : Fin d) : projCol V l i p = star (V i p l) := rfl

/-- The full compression `∑ₗ Aₗ M Aₗ†`, whose `(i, j)` entry is `Tr(Vᵢ† M Vⱼ)` with the
diagonal included. -/
def projBlock {d k m : ℕ} (M : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  ∑ l : Fin m, projCol V l * M * (projCol V l)ᴴ

theorem projCol_mul_mul_conjTranspose_apply {d k m : ℕ} (M : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (i j : Fin k) :
    ∀ l : Fin m, (projCol V l * M * (projCol V l)ᴴ) i j = ((V i)ᴴ * M * V j) l l := by
  intro l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projCol_apply, star_star,
    Finset.sum_mul]

theorem projBlock_apply {d k m : ℕ} (M : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (i j : Fin k) : projBlock M V i j = ((V i)ᴴ * M * V j).trace := by
  simp only [projBlock, Matrix.sum_apply, projCol_mul_mul_conjTranspose_apply, Matrix.trace,
    Matrix.diag_apply]

theorem projBlock_eq {d k m : ℕ} (M : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    projBlock M V = projMatrix M V + Matrix.diagonal fun i => ((V i)ᴴ * M * V i).trace := by
  funext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, projBlock_apply, projMatrix_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem projBlock_conjTranspose {d k m : ℕ} {M : Operator d} (hM : Mᴴ = M)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) : (projBlock M V)ᴴ = projBlock M V := by
  funext i j
  simp only [Matrix.conjTranspose_apply, projBlock_apply]
  exact trace_proj_conj hM V i j

theorem projBlock_posSemidef {d k m : ℕ} {M : Operator d} (hM : M.PosSemidef)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) : (projBlock M V).PosSemidef :=
  Matrix.posSemidef_sum _ fun l _ =>
    Matrix.PosSemidef.mul_mul_conjTranspose_same hM (projCol V l)

/-! ### Part 2: The Block Channel of Theorem E.7 -/

/-- The residual block weight `Y = I_d − c ∑ᵢ VᵢVᵢ†` (p. 20, with `c = 1/10`). -/
def yMatrix {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) : Operator d :=
  1 - Complex.ofReal c • ∑ i, V i * (V i)ᴴ

/-- Kraus operator `K₀ = [R; 0] : ℂ^d → ℂ^d ⊕ ℂ^k`. -/
def projKrausTop {d : ℕ} (k : ℕ) (R : Operator d) : Matrix (Fin d ⊕ Fin k) (Fin d) ℂ :=
  Matrix.of fun a p => Sum.elim (fun i => R i p) (fun _ => 0) a

/-- Kraus operator `Kₗ = [0; √c · Aₗ] : ℂ^d → ℂ^d ⊕ ℂ^k`. -/
noncomputable def projKrausBottom {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (l : Fin m) :
    Matrix (Fin d ⊕ Fin k) (Fin d) ℂ :=
  Matrix.of fun a p => Sum.elim (fun _ => (0 : ℂ))
    (fun i => Complex.ofReal (Real.sqrt c) * star (V i p l)) a

theorem projKrausTop_apply_inl {d k : ℕ} (R : Operator d) (i : Fin d) (p : Fin d) :
    projKrausTop k R (Sum.inl i) p = R i p := rfl

theorem projKrausTop_apply_inr {d k : ℕ} (R : Operator d) (a : Fin k) (p : Fin d) :
    projKrausTop k R (Sum.inr a) p = 0 := rfl

theorem projKrausBottom_apply_inl {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (l : Fin m) (i : Fin d) (p : Fin d) :
    projKrausBottom c V l (Sum.inl i) p = 0 := rfl

theorem projKrausBottom_apply_inr {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (l : Fin m) (a : Fin k) (p : Fin d) :
    projKrausBottom c V l (Sum.inr a) p = Complex.ofReal (Real.sqrt c) * star (V a p l) := rfl

/-- The channel of Theorem E.7 (p. 20): `M ↦ K₀ M K₀† + ∑ₗ Kₗ M Kₗ†`, the block diagonal
matrix with a `d × d` block `R M R†` and a `k × k` block `c · (Tr(Vᵢ† M Vⱼ))ᵢⱼ`. -/
noncomputable def projChannel {d k m : ℕ} (R : Operator d) (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (M : Operator d) : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℂ :=
  projKrausTop k R * M * (projKrausTop k R)ᴴ +
    ∑ l : Fin m, projKrausBottom c V l * M * (projKrausBottom c V l)ᴴ

theorem projKrausTop_block_inl_inl {d k : ℕ} (R M : Operator d) (i j : Fin d) :
    (projKrausTop k R * M * (projKrausTop k R)ᴴ) (Sum.inl i) (Sum.inl j) = (R * M * Rᴴ) i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projKrausTop_apply_inl]

theorem projKrausTop_block_zero_right {d k : ℕ} (R M : Operator d) (a : Fin d ⊕ Fin k)
    (b : Fin k) : (projKrausTop k R * M * (projKrausTop k R)ᴴ) a (Sum.inr b) = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projKrausTop_apply_inr, star_zero,
    mul_zero, Finset.sum_const_zero]

theorem projKrausTop_block_zero_left {d k : ℕ} (R M : Operator d) (a : Fin k)
    (b : Fin d ⊕ Fin k) : (projKrausTop k R * M * (projKrausTop k R)ᴴ) (Sum.inr a) b = 0 := by
  simp only [Matrix.mul_apply, projKrausTop_apply_inr, zero_mul, Finset.sum_const_zero]

theorem projKrausBottom_block_inr_inr {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (l : Fin m) (M : Operator d) (i j : Fin k) :
    (projKrausBottom c V l * M * (projKrausBottom c V l)ᴴ) (Sum.inr i) (Sum.inr j) =
      Complex.ofReal (Real.sqrt c) * ((V i)ᴴ * M * V j) l l * Complex.ofReal (Real.sqrt c) := by
  have hstar (q : Fin d) :
      star (Complex.ofReal (Real.sqrt c) * star (V j q l)) =
        V j q l * Complex.ofReal (Real.sqrt c) := by
    rw [star_mul, star_star, cplx_star_ofReal]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projKrausBottom_apply_inr, hstar]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

theorem projKrausBottom_block_inr_inr' {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (l : Fin m) (M : Operator d) (i j : Fin k) (hc : 0 ≤ c) :
    (projKrausBottom c V l * M * (projKrausBottom c V l)ᴴ) (Sum.inr i) (Sum.inr j) =
      Complex.ofReal c * ((V i)ᴴ * M * V j) l l := by
  rw [projKrausBottom_block_inr_inr]
  have hs : Complex.ofReal (Real.sqrt c) * Complex.ofReal (Real.sqrt c) = Complex.ofReal c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  calc Complex.ofReal (Real.sqrt c) * ((V i)ᴴ * M * V j) l l * Complex.ofReal (Real.sqrt c)
      = Complex.ofReal (Real.sqrt c) * Complex.ofReal (Real.sqrt c) * ((V i)ᴴ * M * V j) l l := by
        ring
    _ = Complex.ofReal c * ((V i)ᴴ * M * V j) l l := by rw [hs]

theorem projKrausBottom_block_zero {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (l : Fin m) (M : Operator d) (a : Fin d ⊕ Fin k) (b : Fin d) :
    (projKrausBottom c V l * M * (projKrausBottom c V l)ᴴ) a (Sum.inl b) = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projKrausBottom_apply_inl, star_zero,
    mul_zero, Finset.sum_const_zero]

theorem projKrausBottom_block_zero_left {d k m : ℕ} (c : ℝ) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    (l : Fin m) (M : Operator d) (a : Fin d) (b : Fin d ⊕ Fin k) :
    (projKrausBottom c V l * M * (projKrausBottom c V l)ᴴ) (Sum.inl a) b = 0 := by
  simp only [Matrix.mul_apply, projKrausBottom_apply_inl, zero_mul, Finset.sum_const_zero]

theorem projChannel_apply_inl_inl {d k m : ℕ} (R : Operator d) (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (M : Operator d) (i j : Fin d) :
    projChannel R c V M (Sum.inl i) (Sum.inl j) = (R * M * Rᴴ) i j := by
  simp only [projChannel, Matrix.add_apply, Matrix.sum_apply, projKrausTop_block_inl_inl,
    projKrausBottom_block_zero, Finset.sum_const_zero, add_zero]

theorem projChannel_apply_inl_inr {d k m : ℕ} (R : Operator d) (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (M : Operator d) (i : Fin d) (j : Fin k) :
    projChannel R c V M (Sum.inl i) (Sum.inr j) = 0 := by
  simp only [projChannel, Matrix.add_apply, Matrix.sum_apply, projKrausTop_block_zero_right,
    zero_add]
  exact Finset.sum_eq_zero fun l _ => projKrausBottom_block_zero_left c V l M i (Sum.inr j)

theorem projChannel_apply_inr_inl {d k m : ℕ} (R : Operator d) (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (M : Operator d) (i : Fin k) (j : Fin d) :
    projChannel R c V M (Sum.inr i) (Sum.inl j) = 0 := by
  simp only [projChannel, Matrix.add_apply, Matrix.sum_apply, projKrausTop_block_zero_left,
    zero_add]
  exact Finset.sum_eq_zero fun l _ => projKrausBottom_block_zero c V l M (Sum.inr i) j

theorem projChannel_apply_inr_inr {d k m : ℕ} (R : Operator d) (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (M : Operator d) (i j : Fin k) (hc : 0 ≤ c) :
    projChannel R c V M (Sum.inr i) (Sum.inr j) = Complex.ofReal c * ((V i)ᴴ * M * V j).trace := by
  simp only [projChannel, Matrix.add_apply, Matrix.sum_apply, projKrausTop_block_zero_left,
    zero_add]
  rw [Finset.sum_congr rfl fun l _ => projKrausBottom_block_inr_inr' c V l M i j hc]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact (Finset.mul_sum Finset.univ (fun l => ((V i)ᴴ * M * V j) l l) (Complex.ofReal c)).symm

/-- **Trace preservation**: `K₀† K₀ + ∑ₗ Kₗ† Kₗ = R† R + c ∑ᵢ VᵢVᵢ† = I_d`. -/
theorem projKrausTop_conjTranspose_mul {d k : ℕ} (R : Operator d) :
    (projKrausTop k R)ᴴ * projKrausTop k R = Rᴴ * R := by
  funext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projKrausTop_apply_inl,
    projKrausTop_apply_inr, Fintype.sum_sum_type, star_zero, zero_mul, Finset.sum_const_zero,
    add_zero]

theorem projKrausBottom_conjTranspose_mul_apply {d k m : ℕ} (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (l : Fin m) (p q : Fin d) :
    ((projKrausBottom c V l)ᴴ * projKrausBottom c V l) p q =
      ∑ i, (V i p l * Complex.ofReal (Real.sqrt c)) *
        (Complex.ofReal (Real.sqrt c) * star (V i q l)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_sum_type]
  have h1 : ∀ a : Fin d,
      star (projKrausBottom c V l (Sum.inl a) p) * projKrausBottom c V l (Sum.inl a) q = 0 := by
    intro a
    rw [projKrausBottom_apply_inl, star_zero, zero_mul]
  simp only [h1, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [projKrausBottom_apply_inr, projKrausBottom_apply_inr, star_mul, star_star, cplx_star_ofReal]

theorem projKrausBottom_sum_conjTranspose_mul {d k m : ℕ} (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (hc : 0 ≤ c) :
    ∑ l : Fin m, (projKrausBottom c V l)ᴴ * projKrausBottom c V l =
      Complex.ofReal c • ∑ i, V i * (V i)ᴴ := by
  have hs : Complex.ofReal (Real.sqrt c) * Complex.ofReal (Real.sqrt c) = Complex.ofReal c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  funext p q
  simp only [Matrix.sum_apply]
  simp only [projKrausBottom_conjTranspose_mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc (V i p l * Complex.ofReal (Real.sqrt c)) *
        (Complex.ofReal (Real.sqrt c) * star (V i q l))
      = (Complex.ofReal (Real.sqrt c) * Complex.ofReal (Real.sqrt c)) *
          (V i p l * star (V i q l)) := by ring
    _ = Complex.ofReal c * (V i p l * star (V i q l)) := by rw [hs]

theorem projChannel_trace_preserving {d k m : ℕ} (R : Operator d) (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (hc : 0 ≤ c) (hR : Rᴴ * R = yMatrix c V) :
    (projKrausTop k R)ᴴ * projKrausTop k R +
        ∑ l : Fin m, (projKrausBottom c V l)ᴴ * projKrausBottom c V l = 1 := by
  rw [projKrausTop_conjTranspose_mul, projKrausBottom_sum_conjTranspose_mul c V hc, hR]
  simp only [yMatrix, sub_add_cancel]

/-- **Complete positivity**: the channel maps positive semidefinite inputs to positive
semidefinite outputs. -/
theorem projChannel_posSemidef {d k m : ℕ} (R : Operator d) (c : ℝ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) {M : Operator d} (hM : M.PosSemidef) :
    (projChannel R c V M).PosSemidef :=
  (Matrix.PosSemidef.mul_mul_conjTranspose_same hM (projKrausTop k R)).add
    (Matrix.posSemidef_sum _ fun l _ =>
      Matrix.PosSemidef.mul_mul_conjTranspose_same hM (projKrausBottom c V l))

/-! ### Part 3: The Post-selected State -/

/-- `α = Σᵢ Tr(Vᵢ† ρ Vᵢ)`: the probability of the `k × k` block outcome on a copy of `ρ`. -/
def keptMass {d k m : ℕ} (ρ : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) : ℂ :=
  ∑ i, ((V i)ᴴ * ρ * V i).trace

theorem keptMass_eq_trace {d k m : ℕ} (ρ : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    keptMass ρ V = ((∑ i, V i * (V i)ᴴ) * ρ).trace := by
  simp only [keptMass, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem keptMass_eq_blockTrace {d k m : ℕ} (ρ : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    keptMass ρ V = (projBlock ρ V).trace := by
  simp only [keptMass, projBlock_apply, Matrix.trace, Matrix.diag_apply]

open scoped ComplexConjugate in
/-- `α` is real for Hermitian `ρ`. -/
theorem keptMass_conj_self {d k m : ℕ} {ρ : Operator d} (hρ : ρᴴ = ρ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) : conj (keptMass ρ V) = keptMass ρ V := by
  rw [keptMass, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact trace_proj_conj hρ V i i

theorem keptMass_eq_ofReal {d k m : ℕ} {ρ : Operator d} (hρ : ρᴴ = ρ)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    keptMass ρ V = Complex.ofReal (keptMass ρ V).re := by
  have h := keptMass_conj_self hρ V
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem trace_mul_eq_trace_conjTranspose_mul {n : ℕ} {A B S T : Matrix (Fin n) (Fin n) ℂ}
    (hA : S * S = A) (hB : T * T = B) (hS : Sᴴ = S) (hT : Tᴴ = T) :
    (A * B).trace = ((S * T)ᴴ * (S * T)).trace := by
  rw [← hA, ← hB, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.conjTranspose_mul, hS, hT, Matrix.trace_mul_comm]

open scoped MatrixOrder in
/-- The trace form is nonnegative on pairs of positive semidefinite matrices. -/
theorem trace_mul_posSemidef_re_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hA0 : 0 ≤ A := hA.nonneg
  have hB0 : 0 ≤ B := hB.nonneg
  have hsA : CFC.sqrt A * CFC.sqrt A = A := by
    rw [← pow_two, CFC.sq_sqrt A hA0]
  have hsB : CFC.sqrt B * CFC.sqrt B = B := by
    rw [← pow_two, CFC.sq_sqrt B hB0]
  have hhermA : (CFC.sqrt A)ᴴ = CFC.sqrt A := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have hhermB : (CFC.sqrt B)ᴴ = CFC.sqrt B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  rw [trace_mul_eq_trace_conjTranspose_mul hsA hsB hhermA hhermB]
  exact (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- **`α ≥ c` on the concentration event** (p. 20: "by (2), α ≥ 0.1"): if `c I ⪯ ∑ᵢ VᵢVᵢ†`,
then the kept mass of a state `ρ` is at least `c`. -/
theorem keptMass_re_ge {d k m : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) {c : ℝ}
    (hconc : ((∑ i, V i * (V i)ᴴ) - Complex.ofReal c • (1 : Operator d)).PosSemidef) :
    c ≤ (keptMass ρ V).re := by
  have hsplit : (∑ i, V i * (V i)ᴴ) = ((∑ i, V i * (V i)ᴴ) - Complex.ofReal c • (1 : Operator d)) +
      Complex.ofReal c • (1 : Operator d) := (sub_add_cancel _ _).symm
  rw [keptMass_eq_trace, hsplit, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have h1 := trace_mul_posSemidef_re_nonneg hconc hρ
  have h2 : ((Complex.ofReal c • (1 : Operator d)) * ρ).trace.re = c := by
    simp [Matrix.trace_smul, htr]
  rw [h2]
  linarith

/-- The post-selected state `ρ' = (ρ_V + diag(Tr(Vᵢ† ρ Vᵢ))) / α` of Theorem E.7 (p. 20). -/
noncomputable def keptState {d k m : ℕ} (ρ : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  (keptMass ρ V)⁻¹ • projBlock ρ V

theorem keptState_trace {d k m : ℕ} (ρ : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    {α : ℝ} (hα : 0 < α) (hαm : keptMass ρ V = Complex.ofReal α) :
    (keptState ρ V).trace = 1 := by
  unfold keptState
  rw [Matrix.trace_smul, ← keptMass_eq_blockTrace]
  have h : keptMass ρ V ≠ 0 := by
    rw [hαm]
    exact_mod_cast hα.ne'
  rw [smul_eq_mul, inv_mul_cancel₀ h]

theorem keptState_posSemidef {d k m : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) {α : ℝ} (hα : 0 < α)
    (hαm : keptMass ρ V = Complex.ofReal α) : (keptState ρ V).PosSemidef := by
  unfold keptState
  rw [hαm, ← Complex.ofReal_inv]
  exact Matrix.PosSemidef.smul (projBlock_posSemidef hρ V)
    (cplx_nonneg_ofReal (inv_nonneg.mpr hα.le))

theorem hsInnerReIdx_keptState {d k m : ℕ} (ρ : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ)
    {α : ℝ} (hαm : keptMass ρ V = Complex.ofReal α) (X : Matrix (Fin k) (Fin k) ℂ) :
    hsInnerReIdx (keptState ρ V) X = α⁻¹ * hsInnerReIdx (projBlock ρ V) X := by
  unfold keptState
  rw [hαm, ← Complex.ofReal_inv]
  exact hsInnerReIdx_ofReal_smul_left _ _ _

/-- The pairing identity of Theorem E.7: `⟨ρ', O_V⟩ = ⟨ρ_V, O_V⟩ / α` (the diagonal of the
compression pairs to zero because `O_V` has zero diagonal). -/
theorem hsInnerReIdx_projMatrix_keptState {d k m : ℕ} (ρ O : Operator d) (V : Fin k → Matrix (Fin d) (Fin m) ℂ) {α : ℝ}
    (hαm : keptMass ρ V = Complex.ofReal α) :
    hsInnerReIdx (keptState ρ V) (projMatrix O V) =
      α⁻¹ * hsInnerReIdx (projMatrix ρ V) (projMatrix O V) := by
  have hz : hsInnerReIdx (projMatrix O V)
      (Matrix.diagonal fun i => ((V i)ᴴ * ρ * V i).trace) = 0 := by
    unfold hsInnerReIdx
    rw [hsInnerIdx_projMatrix_diagonal]
    rfl
  rw [hsInnerReIdx_keptState ρ V hαm, projBlock_eq, hsInnerReIdx_swap, hsInnerReIdx_add_right,
    hz, add_zero]
  exact congrArg (fun x => α⁻¹ * x) (hsInnerReIdx_swap _ _)

/-! ### Part 4: Theorem E.7 (deterministic core) -/

/-- The estimate output by the reduction (p. 21): `τ = (5 d β / (k − 1)) τ'`. -/
noncomputable def reducedEstimate (d k : ℕ) (β τ' : ℝ) : ℝ :=
  5 * (d : ℝ) * β / ((k : ℝ) - 1) * τ'

/-- The scaled pairing identity behind the display on p. 21:
`(5 d β/(k−1)) ⟨ρ', O_V⟩ = (10 β/α) · (d/(2(k−1))) ⟨ρ_V, O_V⟩`. -/
theorem theorem_E7_scaled_pairing {d k m : ℕ} (ρ O : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) {α β : ℝ} (hα : α ≠ 0) (hk : k ≠ 1)
    (hαm : keptMass ρ V = Complex.ofReal α) :
    (5 * (d : ℝ) * β / ((k : ℝ) - 1)) * hsInnerReIdx (keptState ρ V) (projMatrix O V) =
      (10 * β / α) * ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ V) (projMatrix O V)) := by
  rw [hsInnerReIdx_projMatrix_keptState ρ O V hαm]
  have hkR : ((k : ℝ) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hk
  field_simp [hα, hkR]; ring

/-- **Theorem E.7**, error decomposition (p. 21): with `τ = (5 d β/(k−1)) τ'`,
`|τ − (10β/α)⟨ρ,O⟩| ≤ (10β/α)·γ + (5dβ/(k−1))·η` whenever `τ'` is `η`-accurate for
`⟨ρ', O_V⟩` and the scaled projected pairing is `γ`-accurate for `⟨ρ,O⟩`. -/
theorem theorem_E7_error_decomposition {d k m : ℕ} (ρ O : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (hk : 2 ≤ k)
    {α β τ' η γ : ℝ} (hα : 0 < α) (hαm : keptMass ρ V = Complex.ofReal α) (hβ : 0 ≤ β)
    (hτ' : |τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)| ≤ η)
    (hγ : |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ V) (projMatrix O V))| ≤ γ) :
    |reducedEstimate d k β τ' - (10 * β / α) * hsInnerRe O ρ| ≤
      (10 * β / α) * γ + (5 * (d : ℝ) * β / ((k : ℝ) - 1)) * η := by
  have hk1 : k ≠ 1 := by omega
  have hid := theorem_E7_scaled_pairing (β := β) ρ O V (ne_of_gt hα) hk1 hαm
  have hcalc : reducedEstimate d k β τ' - (10 * β / α) * hsInnerRe O ρ =
      (5 * (d : ℝ) * β / ((k : ℝ) - 1)) * (τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)) +
        (10 * β / α) * ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
          hsInnerReIdx (projMatrix ρ V) (projMatrix O V) - hsInnerRe O ρ) := by
    unfold reducedEstimate
    linear_combination hid
  have hkR : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  have ht2 : |τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)| ≤ η := hτ'
  have hg2 : |(d : ℝ) / (2 * ((k : ℝ) - 1)) * hsInnerReIdx (projMatrix ρ V) (projMatrix O V) -
      hsInnerRe O ρ| ≤ γ := by
    rw [show (d : ℝ) / (2 * ((k : ℝ) - 1)) * hsInnerReIdx (projMatrix ρ V) (projMatrix O V) -
        hsInnerRe O ρ = -(hsInnerRe O ρ - (d : ℝ) / (2 * ((k : ℝ) - 1)) *
          hsInnerReIdx (projMatrix ρ V) (projMatrix O V)) from by ring, abs_neg]
    exact hγ
  have hA : (0 : ℝ) ≤ 5 * (d : ℝ) * β / ((k : ℝ) - 1) := div_nonneg (by positivity) hkR.le
  have hB : (0 : ℝ) ≤ 10 * β / α := div_nonneg (by positivity) hα.le
  rw [hcalc]
  calc |5 * (d : ℝ) * β / ((k : ℝ) - 1) * (τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)) +
        (10 * β / α) * ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
          hsInnerReIdx (projMatrix ρ V) (projMatrix O V) - hsInnerRe O ρ)|
      ≤ |5 * (d : ℝ) * β / ((k : ℝ) - 1) * (τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V))| +
        |10 * β / α * ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
          hsInnerReIdx (projMatrix ρ V) (projMatrix O V) - hsInnerRe O ρ)| := abs_add_le _ _
    _ = 5 * (d : ℝ) * β / ((k : ℝ) - 1) *
          |τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)| +
        10 * β / α * |(d : ℝ) / (2 * ((k : ℝ) - 1)) *
          hsInnerReIdx (projMatrix ρ V) (projMatrix O V) - hsInnerRe O ρ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
    _ ≤ 5 * (d : ℝ) * β / ((k : ℝ) - 1) * η + 10 * β / α * γ :=
      add_le_add (mul_le_mul_of_nonneg_left ht2 hA) (mul_le_mul_of_nonneg_left hg2 hB)
    _ = 10 * β / α * γ + 5 * (d : ℝ) * β / ((k : ℝ) - 1) * η := add_comm _ _

/-- The `β`-step of Theorem E.7 (p. 21): `|10β/α − 1| ≤ 0.1ε` when `α ≥ 0.1` and
`|β − 0.1α| ≤ 0.001ε`. -/
theorem keptFraction_bias {α β ε : ℝ} (hα : 0.1 ≤ α) (hε : 0 < ε)
    (hβ : |β - 0.1 * α| ≤ 0.001 * ε) : |10 * β / α - 1| ≤ 0.1 * ε := by
  have hα0 : (0 : ℝ) < α := by linarith
  have heq : 10 * β / α - 1 = 10 * (β - 0.1 * α) / α := by
    field_simp [ne_of_gt hα0]; ring
  rw [heq, abs_div, abs_of_pos hα0]
  calc |10 * (β - 0.1 * α)| / α = 10 * |β - 0.1 * α| / α := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    _ ≤ 10 * (0.001 * ε) / α :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ (show (0 : ℝ) ≤ 10 by norm_num)) hα0.le
    _ ≤ 10 * (0.001 * ε) / 0.1 :=
        div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 10 * (0.001 * ε))
          (by norm_num : (0 : ℝ) < 0.1) hα
    _ = 0.1 * ε := by ring

/-- **Theorem E.7**, final estimate (p. 21): if the inner solver is `0.1εk/d`-accurate for
`⟨ρ', O_V⟩`, the scaled projected pairing is `0.2ε`-accurate for `⟨ρ,O⟩`, `|10β/α − 1| ≤ 0.1ε`,
`|⟨ρ,O⟩| ≤ 1` (as when `‖O‖_op ≤ 1`), `β ≤ 1`, `k ≥ 6`, and `ε ≤ 1`, then
`|τ − ⟨ρ,O⟩| ≤ ε` for `τ = (5 d β/(k−1)) τ'`. -/
theorem theorem_E7_estimate_accuracy {d k m : ℕ} (ρ O : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (hk : 6 ≤ k) (hd : 0 < d)
    {α β ε τ' : ℝ} (hα : 0 < α) (hαm : keptMass ρ V = Complex.ofReal α)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβ : |10 * β / α - 1| ≤ 0.1 * ε)
    (hτ' : |τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)| ≤ 0.1 * ε * (k : ℝ) / (d : ℝ))
    (hγ : |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ V) (projMatrix O V))| ≤ 0.2 * ε)
    (hρO : |hsInnerRe O ρ| ≤ 1) :
    |reducedEstimate d k β τ' - hsInnerRe O ρ| ≤ ε := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdec := theorem_E7_error_decomposition ρ O V hk2 hα hαm hβ0 hτ' hγ
  have hratio : 10 * β / α ≤ 1 + 0.1 * ε := by
    have h := (abs_le.mp hβ).2
    linarith
  have hratio0 : (0 : ℝ) ≤ 10 * β / α := div_nonneg (by positivity) hα.le
  have h1 : 10 * β / α * (0.2 * ε) ≤ 0.22 * ε := by
    have hA : (0.2 * ε) * (10 * β / α) ≤ (0.2 * ε) * (1 + 0.1 * ε) :=
      mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ 0.2 * ε by positivity)
    have hB : ε * ε ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left hε1 hε.le]
    nlinarith
  have hAη : (5 * (d : ℝ) * β / ((k : ℝ) - 1)) * (0.1 * ε * (k : ℝ) / (d : ℝ)) =
      0.5 * ε * β * ((k : ℝ) / ((k : ℝ) - 1)) := by
    field_simp [ne_of_gt hk1, ne_of_gt hdR]; ring
  have hkfrac : (k : ℝ) / ((k : ℝ) - 1) ≤ 6 / 5 := by
    rw [div_le_iff₀ hk1]
    nlinarith
  have h2 : (5 * (d : ℝ) * β / ((k : ℝ) - 1)) * (0.1 * ε * (k : ℝ) / (d : ℝ)) ≤ 0.6 * ε := by
    rw [hAη]
    calc 0.5 * ε * β * ((k : ℝ) / ((k : ℝ) - 1))
        ≤ 0.5 * ε * β * (6 / 5) :=
          mul_le_mul_of_nonneg_left hkfrac (show (0 : ℝ) ≤ 0.5 * ε * β by positivity)
      _ = 0.6 * ε * β := by ring
      _ ≤ 0.6 * ε := by
          have h : (0 : ℝ) ≤ 0.6 * ε * (1 - β) := mul_nonneg (by positivity) (by linarith)
          nlinarith
  have hA : (0 : ℝ) ≤ 5 * (d : ℝ) * β / ((k : ℝ) - 1) := div_nonneg (by positivity) hk1.le
  have hmulA : 5 * (d : ℝ) * β / ((k : ℝ) - 1) *
      |τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)| ≤
      5 * (d : ℝ) * β / ((k : ℝ) - 1) * (0.1 * ε * (k : ℝ) / (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hτ' hA
  have hmulB : 10 * β / α *
      |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ V) (projMatrix O V))| ≤ 10 * β / α * (0.2 * ε) :=
    mul_le_mul_of_nonneg_left hγ hratio0
  have hsum : |reducedEstimate d k β τ' - 10 * β / α * hsInnerRe O ρ| ≤ 0.22 * ε + 0.6 * ε := by
    linarith
  have h3 : |10 * β / α * hsInnerRe O ρ - hsInnerRe O ρ| ≤ 0.1 * ε := by
    have heq : 10 * β / α * hsInnerRe O ρ - hsInnerRe O ρ = (10 * β / α - 1) * hsInnerRe O ρ := by
      ring
    rw [heq, abs_mul]
    calc |10 * β / α - 1| * |hsInnerRe O ρ| ≤ |10 * β / α - 1| * 1 :=
          mul_le_mul_of_nonneg_left hρO (abs_nonneg _)
      _ ≤ 0.1 * ε := by simpa using hβ
  have hfinal := abs_sub_le (reducedEstimate d k β τ') (10 * β / α * hsInnerRe O ρ)
    (hsInnerRe O ρ)
  have hle : (0.92 : ℝ) * ε ≤ ε := by nlinarith
  linarith

/-- Failure budget of Theorem E.7 (p. 21): `0.01 + 0.01 + 0.01 + 0.1 + 0.1 < 1/3`. -/
theorem theorem_E7_failure_budget : (0.01 + 0.01 + 0.01 + 0.1 + 0.1 : ℝ) ≤ 1 / 3 := by
  norm_num

/-! ### Part 5: Claim E.2 and Corollary E.4 (conditional forms) -/

/-- Finite expectation commutes with a finite sum of functions. -/
theorem expect_finset_sum {Ω : Type} [Fintype Ω] [DecidableEq Ω] {ι : Type} [Fintype ι]
    [DecidableEq ι] (p : FinDist Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    p.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, p.expect (fun ω => f i ω) := by
  simp only [FinDist.expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Finite Chebyshev inequality, filter-sum form: the mass of the event
`γ ≤ |f − 𝔼f|` is at most `Var(f) / γ²`. -/
theorem chebyshev_filter {Ω : Type} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω) (f : Ω → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    (∑ ω ∈ Finset.univ.filter (fun ω => γ ≤ |f ω - p.expect f|), p.prob ω) ≤
      p.variance f / γ ^ 2 := by
  have hp : (0 : ℝ) < γ ^ 2 := sq_pos_of_pos hγ
  calc (∑ ω ∈ Finset.univ.filter (fun ω => γ ≤ |f ω - p.expect f|), p.prob ω)
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => γ ≤ |f ω - p.expect f|),
          p.prob ω * (f ω - p.expect f) ^ 2 / γ ^ 2 := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have hx := (Finset.mem_filter.mp hω).2
        have he : γ ^ 2 ≤ (f ω - p.expect f) ^ 2 := by
          nlinarith [sq_abs (f ω - p.expect f), abs_nonneg (f ω - p.expect f)]
        exact (le_div_iff₀ hp).2 (mul_le_mul_of_nonneg_left he (p.nonneg ω))
    _ = (∑ ω ∈ Finset.univ.filter (fun ω => γ ≤ |f ω - p.expect f|),
          p.prob ω * (f ω - p.expect f) ^ 2) / γ ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ ω, p.prob ω * (f ω - p.expect f) ^ 2) / γ ^ 2 :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (p.nonneg ω) (sq_nonneg _))) hp.le
    _ = p.variance f / γ ^ 2 := rfl

/-- **Claim E.2**, conditional form (p. 17): if every off-diagonal pair has second moment
`𝔼[conj(Tr(Vᵢ† M Vⱼ)) · Tr(Vᵢ† N Vⱼ)] = (m/d²)⟨M,N⟩`, then `⟨M_V, N_V⟩` is unbiased with mean
`k(k−1) m / d² · ⟨M,N⟩`. -/
theorem claim_E2_of_pair_moments {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d k m : ℕ}
    (p : FinDist Ω) {M N : Operator d} (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ)
    (hpair : ∀ i j : Fin k, i ≠ j →
      p.expect (fun ω => (star (((V ω i)ᴴ * M * V ω j).trace) *
        ((V ω i)ᴴ * N * V ω j).trace).re) = (m : ℝ) / (d : ℝ) ^ 2 * hsInnerRe M N) :
    p.expect (fun ω => hsInnerReIdx (projMatrix M (V ω)) (projMatrix N (V ω))) =
      ((k : ℝ) * ((k : ℝ) - 1) * m / (d : ℝ) ^ 2) * hsInnerRe M N := by
  have hexp : ∀ ω : Ω, hsInnerReIdx (projMatrix M (V ω)) (projMatrix N (V ω)) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (star (((V ω i)ᴴ * M * V ω j).trace) * ((V ω i)ᴴ * N * V ω j).trace).re := by
    intro ω
    unfold hsInnerReIdx
    rw [hsInnerIdx_eq_sum]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h
      simp [projMatrix_apply]
    · simp [projMatrix_apply, h, Ne.symm h]
  rw [show (fun ω => hsInnerReIdx (projMatrix M (V ω)) (projMatrix N (V ω))) =
    (fun ω => ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (star (((V ω i)ᴴ * M * V ω j).trace) * ((V ω i)ᴴ * N * V ω j).trace).re) from funext hexp]
  rw [expect_finset_sum]
  simp only [expect_finset_sum]
  have hfun : ∀ i : Fin k, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      p.expect (fun ω => (star (((V ω i)ᴴ * M * V ω j).trace) *
        ((V ω i)ᴴ * N * V ω j).trace).re)) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (m : ℝ) / (d : ℝ) ^ 2 * hsInnerRe M N :=
    fun i => Finset.sum_congr rfl fun j hj => hpair i j (Ne.symm (Finset.mem_filter.mp hj).2)
  simp only [hfun]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ x : Fin k, (Finset.univ.filter (fun j => j ≠ x)).card = k - 1 := by
    intro x
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_fin]
  simp only [hcard]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp
  · rw [Nat.cast_sub (show 1 ≤ k by omega)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv]
    ring

/-- Statistic of Corollary E.4: the rescaled projected pairing `(d/(2(k−1))) ⟨M_V, N_V⟩`. -/
noncomputable def scaledProjPairing {d k m : ℕ} (M N : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) : ℝ :=
  ((d : ℝ) / (2 * ((k : ℝ) - 1))) * hsInnerReIdx (projMatrix M V) (projMatrix N V)

/-- **Corollary E.4** (p. 19), conditional form: if the rescaled projected pairing is unbiased
(Claim E.2) and has variance at most `20 d / k²` (Claim E.3 with `m = 2d/k`, `‖M‖₁ ≤ 1`,
`‖N‖_op ≤ 1`), then the deviation event has mass at most `20 d / (k² γ²)`. -/
theorem corollary_E4 {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d k m : ℕ} (p : FinDist Ω)
    (M N : Operator d) (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ)
    (hmean : p.expect (fun ω => scaledProjPairing M N (V ω)) = hsInnerRe M N)
    (hvar : p.variance (fun ω => scaledProjPairing M N (V ω)) ≤ 20 * (d : ℝ) / (k : ℝ) ^ 2)
    {γ : ℝ} (hγ : 0 < γ) :
    (∑ ω ∈ Finset.univ.filter (fun ω => γ ≤ |scaledProjPairing M N (V ω) - hsInnerRe M N|),
      p.prob ω) ≤ 20 * (d : ℝ) / ((k : ℝ) ^ 2 * γ ^ 2) := by
  have h := chebyshev_filter p (fun ω => scaledProjPairing M N (V ω)) hγ
  rw [hmean] at h
  refine h.trans ?_
  exact (div_le_div_of_nonneg_right hvar (sq_nonneg γ)).trans_eq (div_div _ _ _)

/-- **Corollary E.4**, the `0.2ε` tail used in Theorem E.7: for `k ≥ 100 √d / ε` the
deviation of the rescaled projected pairing exceeds `0.2ε` with mass at most `1/10`. -/
theorem corollary_E4_tail {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d k m : ℕ} (p : FinDist Ω)
    (M N : Operator d) (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ)
    (hmean : p.expect (fun ω => scaledProjPairing M N (V ω)) = hsInnerRe M N)
    (hvar : p.variance (fun ω => scaledProjPairing M N (V ω)) ≤ 20 * (d : ℝ) / (k : ℝ) ^ 2)
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hk : 100 * Real.sqrt (d : ℝ) / ε ≤ (k : ℝ)) :
    (∑ ω ∈ Finset.univ.filter
        (fun ω => 0.2 * ε ≤ |scaledProjPairing M N (V ω) - hsInnerRe M N|),
      p.prob ω) ≤ 1 / 10 := by
  have h := corollary_E4 p M N V hmean hvar (show 0 < 0.2 * ε by positivity)
  refine h.trans ?_
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk' : 100 * Real.sqrt (d : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk
  have hs : (0 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hkε : (0 : ℝ) ≤ (k : ℝ) * ε := by positivity
  have h100 : (0 : ℝ) ≤ 100 * Real.sqrt (d : ℝ) := by positivity
  have hsquare := (sq_le_sq₀ h100 hkε).mpr hk'
  have hk4 : (10 ^ 4 : ℝ) * (d : ℝ) ≤ (k : ℝ) ^ 2 * ε ^ 2 := by
    have h1 : (100 * Real.sqrt (d : ℝ)) ^ 2 = (10 ^ 4 : ℝ) * (d : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hdR.le]
      norm_num
    rw [h1, mul_pow] at hsquare
    exact hsquare
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    rcases le_or_gt (k : ℝ) 0 with h | h
    · exfalso
      have hnonpos : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hε.le
      nlinarith [Real.sqrt_pos.2 hdR]
    · exact h
  rw [div_le_iff₀ (by positivity)]
  nlinarith


/-! ### Part 5b: Claim E.2 from uncorrelated entries -/

/-- Complex-valued expectation under a finite distribution. -/
noncomputable def expectC {Ω : Type} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℂ) : ℂ :=
  ∑ ω, p.prob ω • f ω

theorem expectC_re {Ω : Type} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℂ) :
    (expectC p f).re = p.expect (fun ω => (f ω).re) := by
  simp only [expectC, FinDist.expect, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_sum, zero_mul, sub_zero]

/-- Complex expectation commutes with a finite sum of functions. -/
theorem expectC_sum {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] (p : FinDist Ω)
    (s : Finset ι) (f : ι → Ω → ℂ) :
    expectC p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expectC p (fun ω => f i ω) := by
  simp only [expectC, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Constants factor out of the complex expectation. -/
theorem expectC_const_mul {Ω : Type} [Fintype Ω] (p : FinDist Ω) (c : ℂ) (f : Ω → ℂ) :
    expectC p (fun ω => c * f ω) = c * expectC p f := by
  simp only [expectC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [Complex.real_smul, Complex.real_smul]; ring

/-- Product of two double sums as a double sum of products. -/
theorem sum_sum_mul_sum_sum {ι κ α : Type*} [Fintype ι] [Fintype κ] [CommSemiring α]
    (f g : ι → κ → α) :
    (∑ a, ∑ b, f a b) * (∑ a', ∑ b', g a' b') =
      ∑ a, ∑ a', (∑ b, f a b) * (∑ b', g a' b') := by
  rw [Finset.sum_mul_sum]

/-- Product of two single sums as a double sum of products. -/
theorem sum_mul_sum_nested {κ α : Type*} [Fintype κ] [CommSemiring α] (u v : κ → α) :
    (∑ b, u b) * (∑ b', v b') = ∑ b, ∑ b', u b * v b' := by
  rw [Finset.sum_mul_sum]

/-- Entry expansion of the bilinear trace `Tr(U† M U′)` as a sum over index triples. -/
theorem trace_bilinear_eq_sum {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℂ) (M : Operator d)
    (U' : Matrix (Fin d) (Fin m) ℂ) :
    (Uᴴ * M * U').trace =
      ∑ b : Fin m, ∑ a : Fin d, ∑ c : Fin d, star (U c b) * M c a * U' a b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  exact (Finset.sum_mul Finset.univ (fun c => star (U c b) * M c a) (U' a b)).trans
    (Finset.sum_congr rfl fun c _ => by ring)

/-- **Pairwise second moment from uncorrelated entries** (the computation in the proof of
Claim E.2, pp. 17–18): if the entries of `U` and of `U′` each have second moment `σ` on the
diagonal and vanish off the diagonal, and the two sheets are independent on pairs of entries,
then `𝔼[conj(Tr(U† M U′)) · Tr(U† N U′)] = m σ² ⟨M, N⟩`. -/
theorem pair_second_moment_of_uncorrelated {Ω : Type} [Fintype Ω] {d m : ℕ} (p : FinDist Ω)
    {σ : ℝ} (U U' : Ω → Matrix (Fin d) (Fin m) ℂ) (M N : Operator d)
    (hU : ∀ c b c' b', expectC p (fun ω => U ω c b * star (U ω c' b')) =
      if c = c' ∧ b = b' then (σ : ℂ) else 0)
    (hU' : ∀ a b a' b', expectC p (fun ω => U' ω a b * star (U' ω a' b')) =
      if a = a' ∧ b = b' then (σ : ℂ) else 0)
    (hindep : ∀ c b c' b' a e a' e', expectC p (fun ω =>
      (U ω c b * star (U ω c' b')) * (U' ω a e * star (U' ω a' e'))) =
      expectC p (fun ω => U ω c b * star (U ω c' b')) *
        expectC p (fun ω => U' ω a e * star (U' ω a' e'))) :
    expectC p (fun ω => star ((U ω)ᴴ * M * U' ω).trace * ((U ω)ᴴ * N * U' ω).trace) =
      (m : ℂ) * σ * σ * hsInnerIdx M N := by
  have hstar : ∀ ω, star (∑ b : Fin m, ∑ a : Fin d, ∑ c : Fin d,
      star (U ω c b) * M c a * U' ω a b) =
      ∑ b : Fin m, ∑ a : Fin d, ∑ c : Fin d, U ω c b * star (M c a) * star (U' ω a b) := by
    intro ω
    simp only [star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  have hprod : ∀ ω, (∑ b : Fin m, ∑ a : Fin d, ∑ c : Fin d,
        U ω c b * star (M c a) * star (U' ω a b)) *
      (∑ b' : Fin m, ∑ a' : Fin d, ∑ c' : Fin d, star (U ω c' b') * N c' a' * U' ω a' b') =
      ∑ b : Fin m, ∑ b' : Fin m, ∑ a : Fin d, ∑ a' : Fin d, ∑ c : Fin d, ∑ c' : Fin d,
        (U ω c b * star (M c a) * star (U' ω a b)) *
          (star (U ω c' b') * N c' a' * U' ω a' b') := by
    intro ω
    rw [sum_sum_mul_sum_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [sum_sum_mul_sum_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [sum_mul_sum_nested]
  have hterm : ∀ (b b' : Fin m) (a a' c c' : Fin d),
      expectC p (fun ω => (U ω c b * star (M c a) * star (U' ω a b)) *
        (star (U ω c' b') * N c' a' * U' ω a' b')) =
        (if c = c' ∧ b = b' then (σ : ℂ) else 0) * (if a = a' ∧ b = b' then (σ : ℂ) else 0) *
          (star (M c a) * N c' a') := by
    intro b b' a a' c c'
    have hfun : (fun ω => (U ω c b * star (M c a) * star (U' ω a b)) *
        (star (U ω c' b') * N c' a' * U' ω a' b')) =
        (fun ω => star (M c a) * N c' a' *
          ((U ω c b * star (U ω c' b')) * (U' ω a' b' * star (U' ω a b)))) := by
      funext ω
      ring
    rw [hfun]
    rw [expectC_const_mul]
    rw [hindep c b c' b' a' b' a b]
    rw [hU c b c' b', hU' a' b' a b]
    by_cases hcb : c = c' ∧ b = b'
    · obtain ⟨rfl, rfl⟩ := id hcb
      by_cases hab : a = a' ∧ b = b
      · obtain ⟨rfl, -⟩ := id hab
        simp [mul_comm, mul_left_comm, mul_assoc]
      · have hab2 : ¬ (a' = a ∧ b = b) := fun h => hab ⟨h.1.symm, h.2⟩
        rw [ite_eq_right hab, ite_eq_right hab2]
        ring
    · rw [ite_eq_right hcb]
      simp only [zero_mul, mul_zero]
  have hsumc : ∀ (b b' : Fin m) (a a' c : Fin d),
      (∑ c' : Fin d, (if c = c' ∧ b = b' then (σ : ℂ) else 0) *
        (if a = a' ∧ b = b' then (σ : ℂ) else 0) * (star (M c a) * N c' a')) =
        (if b = b' then (if a = a' then (σ : ℂ) * σ else 0) else 0) * star (M c a) * N c a' := by
    intro b b' a a' c
    rw [Finset.sum_eq_single c]
    · simp only [true_and]
      by_cases hb : b = b'
      · by_cases ha : a = a'
        · simp [hb, ha, mul_comm, mul_left_comm]
        · simp [hb, ha, mul_comm, mul_left_comm]
      · simp [hb, mul_comm, mul_left_comm]
    · intro c' _ hc
      rw [ite_eq_right (fun h => hc h.1.symm), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ c) h
  have hsuma : ∀ (b b' : Fin m) (a c : Fin d),
      (∑ a' : Fin d, (if b = b' then (if a = a' then (σ : ℂ) * σ else 0) else 0) *
        star (M c a) * N c a') =
        (if b = b' then (σ : ℂ) * σ else 0) * star (M c a) * N c a := by
    intro b b' a c
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha
      have ha' : ¬ (a = a') := fun h => ha h.symm
      rw [ite_eq_right ha']
      split_ifs <;> ring
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsumb : ∀ (b : Fin m) (a c : Fin d),
      (∑ b' : Fin m, (if b = b' then (σ : ℂ) * σ else 0) * star (M c a) * N c a) =
        σ * σ * star (M c a) * N c a := by
    intro b a c
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      rw [ite_eq_right (fun h => hb h.symm), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ b) h
  rw [show (fun ω => star ((U ω)ᴴ * M * U' ω).trace * ((U ω)ᴴ * N * U' ω).trace) =
    (fun ω => ∑ b : Fin m, ∑ b' : Fin m, ∑ a : Fin d, ∑ a' : Fin d, ∑ c : Fin d, ∑ c' : Fin d,
      (U ω c b * star (M c a) * star (U' ω a b)) *
        (star (U ω c' b') * N c' a' * U' ω a' b')) from funext fun ω => by
          rw [trace_bilinear_eq_sum (U ω) M (U' ω), trace_bilinear_eq_sum (U ω) N (U' ω), hstar ω]
          exact hprod ω]
  have htr : (∑ a : Fin d, ∑ c : Fin d, σ * σ * star (M c a) * N c a) =
      σ * σ * hsInnerIdx M N := by
    rw [Finset.sum_comm, hsInnerIdx_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [expectC_sum, hterm]
  calc (∑ b : Fin m, ∑ b' : Fin m, ∑ a : Fin d, ∑ a' : Fin d, ∑ c : Fin d, ∑ c' : Fin d,
        (if c = c' ∧ b = b' then (σ : ℂ) else 0) * (if a = a' ∧ b = b' then (σ : ℂ) else 0) *
          (star (M c a) * N c' a')) =
      ∑ b : Fin m, ∑ b' : Fin m, ∑ a : Fin d, ∑ a' : Fin d, ∑ c : Fin d,
        (if b = b' then (if a = a' then (σ : ℂ) * σ else 0) else 0) * star (M c a) * N c a' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl
          fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c _ => hsumc b b' a a' c
    _ = ∑ b : Fin m, ∑ b' : Fin m, ∑ a : Fin d, ∑ c : Fin d, ∑ a' : Fin d,
        (if b = b' then (if a = a' then (σ : ℂ) * σ else 0) else 0) * star (M c a) * N c a' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl
          fun a _ => Finset.sum_comm
    _ = ∑ b : Fin m, ∑ b' : Fin m, ∑ a : Fin d, ∑ c : Fin d,
        (if b = b' then (σ : ℂ) * σ else 0) * star (M c a) * N c a :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl
          fun a _ => Finset.sum_congr rfl fun c _ => hsuma b b' a c
    _ = ∑ b : Fin m, ∑ a : Fin d, ∑ b' : Fin m, ∑ c : Fin d,
        (if b = b' then (σ : ℂ) * σ else 0) * star (M c a) * N c a :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : Fin m, ∑ a : Fin d, ∑ c : Fin d, ∑ b' : Fin m,
        (if b = b' then (σ : ℂ) * σ else 0) * star (M c a) * N c a :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b : Fin m, ∑ a : Fin d, ∑ c : Fin d, σ * σ * star (M c a) * N c a :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
          fun c _ => hsumb b a c
    _ = (m : ℂ) * ∑ a : Fin d, ∑ c : Fin d, σ * σ * star (M c a) * N c a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (m : ℂ) * (σ * σ * hsInnerIdx M N) := by rw [htr]
    _ = (m : ℂ) * σ * σ * hsInnerIdx M N := by ring

/-- **Claim E.2** (p. 17), from uncorrelated entries: if each sheet `V ω i` has entries with the
common second moment `𝔼[V_{ab} conj(V_{ab})] = 1/d`, uncorrelated off the diagonal, and two
distinct sheets are independent on pairs of entries, then every off-diagonal pair has second
moment `𝔼[conj(Tr(Vᵢ† M Vⱼ)) Tr(Vᵢ† N Vⱼ)] = (m/d²)⟨M, N⟩`. -/
theorem pair_moment_of_uncorrelated_entries {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {d k m : ℕ} (p : FinDist Ω) (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ)
    (hsec : ∀ (i : Fin k) (a : Fin d) (b : Fin m),
      expectC p (fun ω => V ω i a b * star (V ω i a b)) = ((1 / (d : ℝ) : ℝ) : ℂ))
    (hunc : ∀ (i : Fin k) (a a' : Fin d) (b b' : Fin m), (a, b) ≠ (a', b') →
      expectC p (fun ω => V ω i a b * star (V ω i a' b')) = 0)
    (hindep : ∀ (i j : Fin k), i ≠ j → ∀ (a a' c c' : Fin d) (b b' e e' : Fin m),
      expectC p (fun ω => (V ω i a b * star (V ω i a' b')) * (V ω j c e * star (V ω j c' e'))) =
        expectC p (fun ω => V ω i a b * star (V ω i a' b')) *
          expectC p (fun ω => V ω j c e * star (V ω j c' e')))
    {M N : Operator d} (i j : Fin k) (hij : i ≠ j) :
    p.expect (fun ω => (star (((V ω i)ᴴ * M * V ω j).trace) *
        ((V ω i)ᴴ * N * V ω j).trace).re) = (m : ℝ) / (d : ℝ) ^ 2 * hsInnerRe M N := by
  have hsec' : ∀ (i : Fin k) (c : Fin d) (b : Fin m) (c' : Fin d) (b' : Fin m),
      c = c' ∧ b = b' →
      expectC p (fun ω => V ω i c b * star (V ω i c' b')) =
        ((1 / (d : ℝ) : ℝ) : ℂ) := by
    intro i c b c' b' h
    obtain ⟨rfl, rfl⟩ := id h
    exact hsec i c b
  have hU : ∀ (i : Fin k) (c : Fin d) (b : Fin m) (c' : Fin d) (b' : Fin m),
      expectC p (fun ω => V ω i c b * star (V ω i c' b')) =
        if c = c' ∧ b = b' then ((1 / (d : ℝ) : ℝ) : ℂ) else 0 := by
    intro i c b c' b'
    by_cases h : c = c' ∧ b = b'
    · rw [ite_eq_left h]
      exact hsec' i c b c' b' h
    · rw [ite_eq_right h]
      exact hunc i c c' b b' (fun e => h (Prod.ext_iff.mp e))
  have hind : ∀ (c : Fin d) (b : Fin m) (c' : Fin d) (b' : Fin m) (a : Fin d) (ba : Fin m)
      (a' : Fin d) (bb : Fin m),
      expectC p (fun ω => (V ω i c b * star (V ω i c' b')) * (V ω j a ba * star (V ω j a' bb))) =
        expectC p (fun ω => V ω i c b * star (V ω i c' b')) *
          expectC p (fun ω => V ω j a ba * star (V ω j a' bb)) :=
    fun c b c' b' a ba a' bb => hindep i j hij c c' a a' b b' ba bb
  have hcore := pair_second_moment_of_uncorrelated p (σ := 1 / (d : ℝ))
    (fun ω => V ω i) (fun ω => V ω j) M N (hU i) (hU j) hind
  have hre := congrArg Complex.re hcore
  rw [expectC_re] at hre
  rw [hre, show ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) from (Complex.ofReal_natCast m).symm,
    ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hid : (hsInnerIdx M N).re = hsInnerRe M N := rfl
  rw [hid]
  have hd2 : ((m : ℝ) * (1 / (d : ℝ)) * (1 / (d : ℝ))) = m / (d : ℝ) ^ 2 := by
    rw [one_div, div_eq_mul_inv, sq, mul_inv, mul_assoc]
  rw [hd2]

/-- **Claim E.2** (p. 17), unbiasedness from uncorrelated entries: under the entry hypotheses of
`pair_moment_of_uncorrelated_entries`, `⟨M_V, N_V⟩` is unbiased with mean
`k(k−1) m / d² · ⟨M, N⟩`. -/
theorem claim_E2_of_uncorrelated_entries {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {d k m : ℕ} (p : FinDist Ω) (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ)
    (hsec : ∀ (i : Fin k) (a : Fin d) (b : Fin m),
      expectC p (fun ω => V ω i a b * star (V ω i a b)) = ((1 / (d : ℝ) : ℝ) : ℂ))
    (hunc : ∀ (i : Fin k) (a a' : Fin d) (b b' : Fin m), (a, b) ≠ (a', b') →
      expectC p (fun ω => V ω i a b * star (V ω i a' b')) = 0)
    (hindep : ∀ (i j : Fin k), i ≠ j → ∀ (a a' c c' : Fin d) (b b' e e' : Fin m),
      expectC p (fun ω => (V ω i a b * star (V ω i a' b')) * (V ω j c e * star (V ω j c' e'))) =
        expectC p (fun ω => V ω i a b * star (V ω i a' b')) *
          expectC p (fun ω => V ω j c e * star (V ω j c' e')))
    {M N : Operator d} :
    p.expect (fun ω => hsInnerReIdx (projMatrix M (V ω)) (projMatrix N (V ω))) =
      ((k : ℝ) * ((k : ℝ) - 1) * m / (d : ℝ) ^ 2) * hsInnerRe M N :=
  claim_E2_of_pair_moments p V
    (fun i j hij => pair_moment_of_uncorrelated_entries p V hsec hunc hindep i j hij)

/-! ### Part 6: Theorem 2.2 (the medium-accuracy parameter regime) -/

/-- **Theorem 2.2** (p. 6), parameter regime: for `ε ≥ 100/√d` the reduced dimension
`k = 100 √d / ε` does not exceed `d`. -/
theorem theorem_2_2_reduced_dimension {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hreg : 100 / Real.sqrt (d : ℝ) ≤ ε) : 100 * Real.sqrt (d : ℝ) / ε ≤ (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  rw [div_le_iff₀ hε]
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mp hreg) hs.le
  nlinarith [Real.sq_sqrt hdR.le]

/-- **Theorem 2.2**, the inner accuracy `0.1 ε k / d` is at least `10/√d` once
`k ≥ 100 √d / ε`. -/
theorem theorem_2_2_inner_accuracy {d k : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hk : 100 * Real.sqrt (d : ℝ) / ε ≤ (k : ℝ)) :
    10 / Real.sqrt (d : ℝ) ≤ 0.1 * ε * (k : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  have hk' : 100 * Real.sqrt (d : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk
  have h1 := mul_le_mul_of_nonneg_right hk' (show (0 : ℝ) ≤ 0.1 * Real.sqrt (d : ℝ) by
    positivity)
  rw [div_le_div_iff₀ hs hdR]
  nlinarith [Real.sq_sqrt hdR.le]

/-- **Theorem 2.2** (p. 6, informal form of Theorem E.7): in the regime `ε ≥ 100/√d` with a
reduced dimension `k ≥ 6`, the reduction turns an inner `(k, 0.1εk/d)` solver into an
`ε`-accurate estimate whenever `α ≥ 0.1`, `|β − 0.1α| ≤ 0.001ε`, the scaled projected pairing
is `0.2ε`-accurate and `|⟨ρ,O⟩| ≤ 1`. -/
theorem theorem_2_2_estimate_accuracy {d k m : ℕ} (ρ O : Operator d)
    (V : Fin k → Matrix (Fin d) (Fin m) ℂ) (hk : 6 ≤ k) (hd : 0 < d)
    {α β ε τ' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : 0.1 ≤ α) (hαm : keptMass ρ V = Complex.ofReal α) (hβ1 : β ≤ 1)
    (hβc : |β - 0.1 * α| ≤ 0.001 * ε)
    (hτ' : |τ' - hsInnerReIdx (keptState ρ V) (projMatrix O V)| ≤ 0.1 * ε * (k : ℝ) / (d : ℝ))
    (hγ : |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ V) (projMatrix O V))| ≤ 0.2 * ε)
    (hρO : |hsInnerRe O ρ| ≤ 1) :
    |reducedEstimate d k β τ' - hsInnerRe O ρ| ≤ ε := by
  have hεle : (0.001 : ℝ) * ε ≤ 0.001 * 1 :=
    mul_le_mul_of_nonneg_left hε1 (show (0 : ℝ) ≤ 0.001 by norm_num)
  have hβ0 : (0 : ℝ) ≤ β := by
    have h := (abs_le.mp hβc).1
    nlinarith
  exact theorem_E7_estimate_accuracy ρ O V hk hd (lt_of_lt_of_le (by norm_num) hα) hαm hε hε1
    hβ0 hβ1 (keptFraction_bias hα hε hβc) hτ' hγ hρO

/-! ### Part 7: Theorem E.7 assembled (failure budget, copy budget, median amplification) -/

/-- Union bound for two events, in filter form, for any nonnegative weight. -/
theorem filter_not_and_weight_le {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (E F : Ω → Prop) [DecidablePred E] [DecidablePred F] :
    (∑ ω ∈ Finset.univ.filter (fun ω => ¬ (E ω ∧ F ω)), w ω) ≤
      (∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), w ω) +
        ∑ ω ∈ Finset.univ.filter (fun ω => ¬ F ω), w ω := by
  simp only [Finset.sum_filter]
  have hpt : ∀ ω ∈ (Finset.univ : Finset Ω),
      (if ¬ (E ω ∧ F ω) then w ω else 0) ≤
        (if ¬ E ω then w ω else 0) + if ¬ F ω then w ω else 0 := by
    intro ω _
    split_ifs <;> first | linarith [hw ω] | simp_all
  refine le_trans (Finset.sum_le_sum hpt) (le_of_eq ?_)
  rw [Finset.sum_add_distrib]

/-- Median amplification over independent single-shot runs (the repetition step on pp. 17 and 21):
if each run of an estimate `f` deviates from `μ` by more than `E` with probability at most `1/4`,
then the median of `c ≥ 8 log(1/δ)` independent runs deviates by more than `E` with probability
at most `δ`. -/
theorem median_repetition_quarter_failure {Ω : Type} [Fintype Ω] [DecidableEq Ω] {c : ℕ}
    (hc0 : 0 < c) (p : FinDist Ω) (f : Ω → ℝ) (μ E δ : ℝ) (hδ : 0 < δ)
    (hcount : 8 * Real.log (1 / δ) ≤ c)
    (hbad : ∑ ω ∈ Finset.univ.filter (fun ω => E < |f ω - μ|), p.prob ω ≤ 1 / 4) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω => E < |medianRepetition p f ω - μ|),
      p.probOf ω ≤ δ := by
  have hbad' : p.probEvent (fun ω₀ : Fin 1 → Ω => E < |FinDist.avg f ω₀ - μ|) ≤ 1 / 4 := by
    rw [probEvent_fin1]
    exact hbad
  have hamp := median_blocks_amplification (X := Ω) (L := 1) p f hc0 μ E hbad'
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
      (if E < |p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω' r 0) - μ|
        then ∏ r, p.probOf (ω' r) else 0)) =
      ∑ ω : Fin c → Ω,
        (if E < |medianRepetition p f ω - μ| then p.probOf ω else 0) :=
    Fintype.sum_equiv fin1ProdEquiv _ _ (fun ω' => by
      show (if E < |p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω' r 0) - μ|
            then ∏ r, p.probOf (ω' r) else 0) =
          (if E < |p.medianOfMeans f (fun (r : Fin c) (_ : Fin 1) => ω' r 0) - μ|
            then p.probOf (fun (r : Fin c) => ω' r 0) else 0)
      simp only [FinDist.probOf, Fin.prod_univ_one])
  rw [← hconv, ← Finset.sum_filter]
  exact hamp.trans htail

/-- Failure budget of Theorem E.7 (p. 21), in the form used by the median step: the five failure
events of the proof (`0.01 + 0.01 + 0.01 + 0.1 + 0.1`) sum to `0.23 ≤ 1/4`. -/
theorem theorem_E7_failure_budget_quarter : (0.01 + 0.01 + 0.01 + 0.1 + 0.1 : ℝ) ≤ 1 / 4 := by
  norm_num

/-- **Theorem E.7**, single run (pp. 20–21): on one finite probability space carrying the random
matrices `V ω`, the kept fraction `β ω` and the inner estimate `τ' ω`, the estimate
`τ = 5dβτ'/(k − 1)` is `ε`-accurate for `⟨ρ, O⟩` whenever the concentration event `Conc` (which
gives `α ≥ 0.1`), the kept-fraction event `Frac`, the inner-solver event `Inner` and the
projected-pairing event `Pair` all hold. Hence the failure probability of a run is at most the
sum of the failure probabilities of these events and of the operator-norm event `Opok`. -/
theorem theorem_E7_single_run_failure {Ω : Type} [Fintype Ω]
    {d k m : ℕ} (ρ O : Operator d) (hρH : ρᴴ = ρ) (hk : 6 ≤ k) (hd : 0 < d)
    (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ) (β τ' : Ω → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hρO : |hsInnerRe O ρ| ≤ 1)
    (Conc Frac Inner Pair Opok : Ω → Prop)
    [DecidablePred Conc] [DecidablePred Frac] [DecidablePred Inner] [DecidablePred Pair]
    [DecidablePred Opok]
    (hConc : ∀ ω, Conc ω → 0.1 ≤ (keptMass ρ (V ω)).re)
    (hFrac : ∀ ω, Frac ω → |β ω - 0.1 * (keptMass ρ (V ω)).re| ≤ 0.001 * ε)
    (hβ0 : ∀ ω, 0 ≤ β ω) (hβ1 : ∀ ω, β ω ≤ 1)
    (hInner : ∀ ω, Inner ω →
      |τ' ω - hsInnerReIdx (keptState ρ (V ω)) (projMatrix O (V ω))| ≤ 0.1 * ε * (k : ℝ) / (d : ℝ))
    (hPair : ∀ ω, Pair ω →
      |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ (V ω)) (projMatrix O (V ω)))| ≤ 0.2 * ε)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) :
    (∑ ω ∈ Finset.univ.filter (fun ω =>
        ε < |reducedEstimate d k (β ω) (τ' ω) - hsInnerRe O ρ|), w ω) ≤
      (∑ ω ∈ Finset.univ.filter (fun ω => ¬ Conc ω), w ω) +
      ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Frac ω), w ω) +
      ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Inner ω), w ω) +
      ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Pair ω), w ω) +
        ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Opok ω), w ω))) := by
  have hgood : ∀ ω : Ω, Conc ω ∧ Frac ω ∧ Inner ω ∧ Pair ω →
      |reducedEstimate d k (β ω) (τ' ω) - hsInnerRe O ρ| ≤ ε := by
    intro ω h
    obtain ⟨hc, hf, hi, hp⟩ := h
    have hαle := hConc ω hc
    have hα : (0 : ℝ) < (keptMass ρ (V ω)).re := by linarith
    have hαm : keptMass ρ (V ω) = Complex.ofReal (keptMass ρ (V ω)).re :=
      keptMass_eq_ofReal hρH (V ω)
    have hβb : |10 * β ω / (keptMass ρ (V ω)).re - 1| ≤ 0.1 * ε :=
      keptFraction_bias hαle hε (hFrac ω hf)
    exact theorem_E7_estimate_accuracy ρ O (V ω) hk hd hα hαm hε hε1 (hβ0 ω) (hβ1 ω) hβb
      (hInner ω hi) (hPair ω hp) hρO
  have hsub : (Finset.univ.filter (fun ω =>
      ε < |reducedEstimate d k (β ω) (τ' ω) - hsInnerRe O ρ|)) ⊆
      Finset.univ.filter (fun ω => ¬ (Conc ω ∧ Frac ω ∧ Inner ω ∧ Pair ω)) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun h => ?_⟩
    have hle := hgood x h
    have hlt := (Finset.mem_filter.mp hx).2
    linarith
  calc (∑ ω ∈ Finset.univ.filter (fun ω =>
        ε < |reducedEstimate d k (β ω) (τ' ω) - hsInnerRe O ρ|), w ω) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => ¬ (Conc ω ∧ Frac ω ∧ Inner ω ∧ Pair ω)), w ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ¬ Conc ω), w ω) +
        ∑ ω ∈ Finset.univ.filter (fun ω => ¬ (Frac ω ∧ Inner ω ∧ Pair ω)), w ω :=
        filter_not_and_weight_le w hw Conc (fun ω => Frac ω ∧ Inner ω ∧ Pair ω)
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ¬ Conc ω), w ω) +
        ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Frac ω), w ω) +
          ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Inner ω), w ω) +
            ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Pair ω), w ω)) := by
      have h1 := filter_not_and_weight_le w hw Conc (fun ω => Frac ω ∧ Inner ω ∧ Pair ω)
      have h2 := filter_not_and_weight_le w hw Frac (fun ω => Inner ω ∧ Pair ω)
      have h3 := filter_not_and_weight_le w hw Inner Pair
      linarith
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ¬ Conc ω), w ω) +
        ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Frac ω), w ω) +
        ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Inner ω), w ω) +
        ((∑ ω ∈ Finset.univ.filter (fun ω => ¬ Pair ω), w ω) +
          ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Opok ω), w ω))) := by
      have hop : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Opok ω), w ω :=
        Finset.sum_nonneg fun ω _ => hw ω
      linarith

/-- **Theorem E.7** (pp. 20–21), median form: if the five failure events of the proof (the two
Claim E.5 concentration events, the kept-fraction concentration event, the inner solver's failure
and the Corollary E.4 tail) have probabilities at most `0.01, 0.01, 0.01, 0.1, 0.1`, then a run of
the reduction fails with probability at most `1/4`, and the median of `c ≥ 8 log(1/δ)` independent
runs is `ε`-accurate for `⟨ρ, O⟩` with probability at least `1 − δ`. -/
theorem theorem_E7_median_failure {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {d k m c : ℕ} (ρ O : Operator d) (hρH : ρᴴ = ρ) (hk : 6 ≤ k) (hd : 0 < d) (hc0 : 0 < c)
    (V : Ω → Fin k → Matrix (Fin d) (Fin m) ℂ) (β τ' : Ω → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hρO : |hsInnerRe O ρ| ≤ 1) (hδ : 0 < δ)
    (hcount : 8 * Real.log (1 / δ) ≤ c)
    (Conc Frac Inner Pair Opok : Ω → Prop)
    [DecidablePred Conc] [DecidablePred Frac] [DecidablePred Inner] [DecidablePred Pair]
    [DecidablePred Opok]
    (hConc : ∀ ω, Conc ω → 0.1 ≤ (keptMass ρ (V ω)).re)
    (hFrac : ∀ ω, Frac ω → |β ω - 0.1 * (keptMass ρ (V ω)).re| ≤ 0.001 * ε)
    (hβ0 : ∀ ω, 0 ≤ β ω) (hβ1 : ∀ ω, β ω ≤ 1)
    (hInner : ∀ ω, Inner ω →
      |τ' ω - hsInnerReIdx (keptState ρ (V ω)) (projMatrix O (V ω))| ≤ 0.1 * ε * (k : ℝ) / (d : ℝ))
    (hPair : ∀ ω, Pair ω →
      |hsInnerRe O ρ - ((d : ℝ) / (2 * ((k : ℝ) - 1)) *
        hsInnerReIdx (projMatrix ρ (V ω)) (projMatrix O (V ω)))| ≤ 0.2 * ε)
    (p : FinDist Ω)
    (hConcP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Conc ω), p.prob ω ≤ 0.01)
    (hFracP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Frac ω), p.prob ω ≤ 0.01)
    (hInnerP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Inner ω), p.prob ω ≤ 0.1)
    (hPairP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Pair ω), p.prob ω ≤ 0.1)
    (hOpokP : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Opok ω), p.prob ω ≤ 0.01) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin c → Ω =>
        ε < |medianRepetition p (fun ω => reducedEstimate d k (β ω) (τ' ω)) ω - hsInnerRe O ρ|),
      p.probOf ω ≤ δ := by
  have hrun := theorem_E7_single_run_failure ρ O hρH hk hd V β τ' hε hε1 hρO
    Conc Frac Inner Pair Opok hConc hFrac hβ0 hβ1 hInner hPair p.prob p.nonneg
  have hb := theorem_E7_failure_budget_quarter
  have hq : (∑ ω ∈ Finset.univ.filter (fun ω =>
      ε < |reducedEstimate d k (β ω) (τ' ω) - hsInnerRe O ρ|), p.prob ω) ≤ 1 / 4 := by
    linarith
  exact median_repetition_quarter_failure hc0 p (fun ω => reducedEstimate d k (β ω) (τ' ω))
    (hsInnerRe O ρ) ε δ hδ hcount hq

/-- Kept-fraction lower bound on the good event of Theorem E.7 (pp. 20–21): `α ≥ 0.1` and
`|β − 0.1α| ≤ 0.001ε` with `ε ≤ 1` force `β ≥ 9/1000`. -/
theorem keptFraction_lower {α β ε : ℝ} (hα : 0.1 ≤ α) (hβ : |β - 0.1 * α| ≤ 0.001 * ε)
    (hε : ε ≤ 1) : 9 / 1000 ≤ β := by
  have h1 := (abs_le.mp hβ).1
  have h2 : (0.001 : ℝ) * ε ≤ 0.001 := by
    simpa using mul_le_mul_of_nonneg_left hε (show (0 : ℝ) ≤ 0.001 by norm_num)
  linarith

/-- Per-run copy budget of Theorem E.7 (p. 20: "Since we have more than `O(1/ε²)` samples"): a run
on `n₀ = (1000/9) f + C/ε²` copies keeps at least `(9/1000) n₀ ≥ f` copies for an inner solver
needing `f` copies, and meets the kept-fraction concentration budget `C/ε²`. -/
theorem theorem_E7_run_copies {f C ε : ℝ} (hf : 0 ≤ f) (hC : 0 ≤ C) (hε : 0 < ε) :
    f ≤ (9 / 1000 : ℝ) * ((1000 / 9) * f + C / ε ^ 2) ∧
      C / ε ^ 2 ≤ (1000 / 9 : ℝ) * f + C / ε ^ 2 := by
  have h1 : ((9 / 1000 : ℝ)) * ((1000 / 9) * f + C / ε ^ 2) =
      f + (9 / 1000) * (C / ε ^ 2) := by
    rw [mul_add, ← mul_assoc]
    have hc : ((9 / 1000 : ℝ)) * (1000 / 9) = 1 := by norm_num
    rw [hc, one_mul]
  constructor
  · rw [h1]
    have h2 : (0 : ℝ) ≤ (9 / 1000) * (C / ε ^ 2) := by positivity
    linarith
  · have h2 : (0 : ℝ) ≤ (1000 / 9) * f := mul_nonneg (by norm_num) hf
    linarith

/-- Total copy budget of Theorem E.7: `c ≤ 8 log(1/δ) + 1` independent repetitions followed by
the median use at most `(8 log(1/δ) + 1) ((1000/9) f + C/ε²)` copies, that is
`O(f + 1/ε²) · log(1/δ)`. -/
theorem theorem_E7_total_copies {f C ε δ : ℝ} {c : ℕ} (hf : 0 ≤ f) (hC : 0 ≤ C) (hε : 0 < ε)
    (hclo : (c : ℝ) ≤ 8 * Real.log (1 / δ) + 1) :
    ((c : ℝ) * ((1000 / 9 : ℝ) * f + C / ε ^ 2)) ≤
      (8 * Real.log (1 / δ) + 1) * ((1000 / 9) * f + C / ε ^ 2) :=
  mul_le_mul_of_nonneg_right hclo
    (add_nonneg (mul_nonneg (by norm_num) hf) (div_nonneg hC (sq_pos_of_pos hε).le))

end QatlibClassicalShadows.Papers.HighPrecShad24.RandomProjectionReduction
