/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Block Hankel data, the Koopman operator, and the empirical `L²(µ)` Gram matrix

Formalizes Section III.B (Eqs. (12)–(13), (28)), Section IV.B (Eqs. (33)–(34), (37), (41)–(46))
and Appendix E (Eq. (E1)) of [ModmdShadow25] (`2409.13691v3`, Shen, Buzali, Hu, Klymko, Camps,
Yelin, Van Beeumen, "Efficient Measurement-Driven Eigenenergy Estimation with Classical Shadows"):

1. **Multi-observable signal (Eq. (12))**: the time-dependent expectation
   `⟨ϕ₀|O|ϕ₀(t)⟩` of a reference state `|ϕ₀⟩ = Σ_m α_m |ψ_m⟩` is the multi-frequency signal
   `Σ_n c_n e^{-iE_n t}` with `c_n = Σ_m α_m* α_n ⟨ψ_m|O|ψ_n⟩`.
2. **Block Hankel data and the block companion matrix (Eqs. (13), (28))**: for a signal obeying
   the block recurrence `s(t+d) = Σ_ℓ A_ℓ s(t+ℓ)`, the shifted data matrix is `X′ = A X`, where
   `A` is the block companion matrix whose first `d − 1` block rows are the shift and whose last
   block row is `−A₀ … −A_{d−1}`.
3. **Koopman operator (Eqs. (33)–(34))**: `K_Δt[f](|ϕ⟩) = f(e^{-iHΔt}|ϕ⟩)`; the overlaps
   `f_n(|ϕ⟩) = ⟨ψ_n|ϕ⟩` are Koopman eigenfunctions with eigenvalue `e^{-iE_nΔt}`, and the
   functions `f_{ψ,O}(|ϕ⟩) = ⟨ψ|O|ϕ⟩` lie in the invariant subspace they span.
4. **Empirical `L²(µ)` Gram matrix (Eqs. (37), (46))**: `Z = (1/(K+1)) Σ_k g⃗(|ϕ_k⟩) g⃗†(|ϕ_k⟩)`
   is Hermitian and positive semidefinite; for Koopman eigenfunctions on the orbit
   `|ϕ_k⟩ = e^{-iHkΔt}|ϕ₀⟩` its normalized entries are the Dirichlet kernel
   `|B_mn| = |sin((K+1)θ_mn/2)| / ((K+1)|sin(θ_mn/2)|)`, `θ_mn = (E_n − E_m)Δt`, with
   `B_nn ≡ 1` and `B_mn → 0` as `K → ∞`.
5. **Harmonic oscillator (Section IV.B)**: for `E_n − E_m = (n−m)ΔE` and `Δt = 2π/(NΔE)` the
   Gram matrix is circulant with spectrum `{0, N/(K+1)}`, it is a scaled orthogonal projection,
   and its intrinsic condition number is `‖B‖₂ ‖B⁺‖₂ = 1`.
6. **Degenerate energy subspaces (Appendix E)**: the effective eigenfunction
   `f̃₀ = Σ_{n: E_n=E₀} w_n ⟨ψ_n|·⟩` is a Koopman eigenfunction, and the Gram block of a
   degenerate subspace has rank at most one, so it cannot resolve the individual eigenstates.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder ComplexConjugate Matrix
open scoped Matrix.Norms.L2Operator
open QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows

namespace QatlibClassicalShadows.Papers.ModmdShadow25.KoopmanGramAndDMD

/-! ## Section 1: the multi-observable signal of Eq. (12) -/

/-- The oscillation amplitude `c_{n,i} = Σ_m α_m* α_n ⟨ψ_m|O_i|ψ_n⟩` of Eq. (12). -/
def signalCoeff {ι : Type*} [Fintype ι] {N : ℕ} (α : Fin N → ℂ) (O : Matrix ι ι ℂ)
    (ψ : Fin N → ι → ℂ) (n : Fin N) : ℂ :=
  ∑ m, conj (α m) * α n * ip (ψ m) (O *ᵥ ψ n)

/-- The real-time signal `s(t) = Σ_n c_n e^{-iE_n t}` of Eq. (12). -/
def signal {ι : Type*} [Fintype ι] {N : ℕ} (α : Fin N → ℂ) (O : Matrix ι ι ℂ)
    (ψ : Fin N → ι → ℂ) (E : Fin N → ℝ) (t : ℝ) : ℂ :=
  ∑ n, signalCoeff α O ψ n * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))

private theorem ip_sum_smul {ι : Type*} [Fintype ι] {ν : Type*} [Fintype ν]
    (a b : ν → ℂ) (u v : ν → ι → ℂ) :
    ip (∑ m, a m • u m) (∑ n, b n • v n) = ∑ m, ∑ n, conj (a m) * b n * ip (u m) (v n) := by
  rw [ip_sum_left]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ip_smul_left, ip_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ip_smul_right]
  ring

/-- Eq. (12): for `|ϕ₀⟩ = Σ_m α_m |ψ_m⟩` and `e^{-iHt}|ψ_n⟩ = e^{-iE_n t}|ψ_n⟩`, the
time-dependent expectation `⟨ϕ₀|O|ϕ₀(t)⟩` is the multi-frequency signal `Σ_n c_n e^{-iE_n t}`. -/
theorem signal_eq_expectation {ι : Type*} [Fintype ι] {N : ℕ} (α : Fin N → ℂ)
    (O U : Matrix ι ι ℂ) (ψ : Fin N → ι → ℂ) (E : Fin N → ℝ) (t : ℝ)
    (hU : ∀ n, U *ᵥ ψ n = Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) • ψ n)
    (ϕ₀ : ι → ℂ) (hϕ₀ : ϕ₀ = ∑ m, α m • ψ m) :
    ip ϕ₀ (O *ᵥ (U *ᵥ ϕ₀)) = signal α O ψ E t := by
  have h1 : U *ᵥ ϕ₀ = ∑ n, (α n * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))) • ψ n := by
    rw [hϕ₀, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hU, smul_smul]
  have h2 : O *ᵥ (U *ᵥ ϕ₀) =
      ∑ n, (α n * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))) • (O *ᵥ ψ n) := by
    rw [h1, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  rw [h2, hϕ₀, ip_sum_smul]
  simp only [signal, signalCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring

/-! ## Section 2: block Hankel data and the block companion matrix (Eqs. (13), (28)) -/

/-- The `j`-th column `s⃗_j, …, s⃗_{j+d−1}` of the block Hankel matrix `X` of Eq. (13). -/
def hankelCol {I : ℕ} (s : ℕ → Fin I → ℂ) (d j : ℕ) : Fin d × Fin I → ℂ :=
  fun p => s (p.1.val + j) p.2

/-- The block Hankel data matrix `X ∈ ℂ^{dI×(K+1)}` of Eq. (13). -/
def hankel {I : ℕ} (s : ℕ → Fin I → ℂ) (d K : ℕ) : Matrix (Fin d × Fin I) (Fin (K + 1)) ℂ :=
  Matrix.of fun p j => hankelCol s d j.val p

/-- The block companion (system) matrix `A` of Eq. (28): the first `d − 1` block rows are the
shift and the last block row is `−A₀ … −A_{d−1}`. -/
def blockCompanion {I d : ℕ} (a : Fin d → Matrix (Fin I) (Fin I) ℂ) :
    Matrix (Fin d × Fin I) (Fin d × Fin I) ℂ :=
  Matrix.of fun p q =>
    if h : p.1.val + 1 < d then
      if q.1 = ⟨p.1.val + 1, h⟩ then (1 : Matrix (Fin I) (Fin I) ℂ) p.2 q.2 else 0
    else
      -(∑ ℓ : Fin d, if q.1 = ℓ then a ℓ p.2 q.2 else 0)

private theorem blockCompanion_mulVec {I d : ℕ} (a : Fin d → Matrix (Fin I) (Fin I) ℂ)
    (v : Fin d × Fin I → ℂ) (p : Fin d × Fin I) :
    (blockCompanion a *ᵥ v) p =
      if h : p.1.val + 1 < d then v (⟨p.1.val + 1, h⟩, p.2)
      else -(∑ ℓ : Fin d, ∑ i' : Fin I, a ℓ p.2 i' * v (ℓ, i')) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockCompanion, Matrix.of_apply]
  by_cases h : p.1.val + 1 < d
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_comm]
    have hinner : ∀ q2 : Fin I, (∑ q1 : Fin d,
        (if q1 = ⟨p.1.val + 1, h⟩ then (1 : Matrix (Fin I) (Fin I) ℂ) p.2 q2 else 0) *
          v (q1, q2)) =
        (1 : Matrix (Fin I) (Fin I) ℂ) p.2 q2 * v (⟨p.1.val + 1, h⟩, q2) := by
      intro q2
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have hrow : (∑ q2 : Fin I, (1 : Matrix (Fin I) (Fin I) ℂ) p.2 q2 *
        v (⟨p.1.val + 1, h⟩, q2)) = v (⟨p.1.val + 1, h⟩, p.2) := by
      have h1 := congrFun (Matrix.one_mulVec (fun q2 : Fin I => v (⟨p.1.val + 1, h⟩, q2))) p.2
      simpa only [Matrix.mulVec, dotProduct] using h1
    exact hrow
  · simp only [h, ↓reduceDIte]
    have hinner : ∀ q1 : Fin d, (∑ q2 : Fin I,
        (-(∑ ℓ : Fin d, if q1 = ℓ then a ℓ p.2 q2 else 0)) * v (q1, q2)) =
        -(∑ q2 : Fin I, a q1 p.2 q2 * v (q1, q2)) := by
      intro q1
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
    simp_rw [hinner]
    rw [Finset.sum_neg_distrib]

/-- Eq. (13) with the block companion matrix of Eq. (28): if the signal satisfies the block
recurrence `s(t+d) = −Σ_ℓ A_ℓ s(t+ℓ)` (the Cayley–Hamilton recurrence of Eq. (29)), then the
shifted data matrix is `X′ = A X`. -/
theorem hankel_shift {I d K : ℕ} (a : Fin d → Matrix (Fin I) (Fin I) ℂ) (s : ℕ → Fin I → ℂ)
    (hs : ∀ t i, s (t + d) i = -(∑ ℓ : Fin d, ∑ i' : Fin I, a ℓ i i' * s (t + ℓ.val) i')) :
    blockCompanion a * hankel s d K = hankel (fun t => s (t + 1)) d K := by
  ext p j
  have hcol : (blockCompanion a *ᵥ hankelCol s d j.val) p = hankelCol s d (j.val + 1) p := by
    rw [blockCompanion_mulVec]
    by_cases h : p.1.val + 1 < d
    · simp only [h, ↓reduceDIte, hankelCol]
      rw [show p.1.val + 1 + j.val = p.1.val + (j.val + 1) by omega]
    · simp only [h, ↓reduceDIte, hankelCol]
      have h1 : s (p.1.val + (j.val + 1)) p.2 = s (j.val + d) p.2 := by
        rw [show p.1.val + (j.val + 1) = j.val + d by omega]
      rw [h1, hs j.val p.2]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i' _ => ?_)
      rw [add_comm]
  have hx : (blockCompanion a * hankel s d K) p j = (blockCompanion a *ᵥ hankelCol s d j.val) p :=
    rfl
  rw [hx, hcol]
  simp only [hankel, Matrix.of_apply, hankelCol]
  rw [show p.1.val + (j.val + 1) = p.1.val + j.val + 1 by omega]

/-! ## Section 3: the Koopman operator (Eqs. (33)–(34)) -/

/-- The Koopman operator of Eq. (33), `K_Δt[f](|ϕ⟩) = f(e^{-iHΔt}|ϕ⟩)`. -/
def koopman {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (f : (ι → ℂ) → ℂ) (ϕ : ι → ℂ) : ℂ :=
  f (U *ᵥ ϕ)

private theorem ip_self_eq {ι : Type*} [Fintype ι] (u : ι → ℂ) : ip u u = (nq u : ℂ) := by
  simp only [ip, nq]
  push_cast
  exact Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_conj_mul_self).symm

private theorem nq_eq_re_ip {ι : Type*} [Fintype ι] (u : ι → ℂ) : nq u = (ip u u).re := by
  rw [ip_self_eq, Complex.ofReal_re]

private theorem nq_smul_eq {ι : Type*} [Fintype ι] (c : ℂ) (u : ι → ℂ) :
    nq (c • u) = Complex.normSq c * nq u := by
  simp only [nq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

private theorem nq_mulVec_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (u : ι → ℂ) : nq (A *ᵥ u) = nq u := by
  simp only [nq_eq_re_ip, ip_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- Eq. (34): `f_n(|ϕ⟩) = ⟨ψ_n|ϕ⟩` is a Koopman eigenfunction with eigenvalue `μ_n` whenever
`U = e^{-iHΔt}` is unitary and `U|ψ_n⟩ = μ_n|ψ_n⟩`. -/
theorem koopman_eigenfunction {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (ψ : ι → ℂ) (μ : ℂ) (hψ : U *ᵥ ψ = μ • ψ) (hψ0 : nq ψ ≠ 0) (ϕ : ι → ℂ) :
    koopman U (ip ψ) ϕ = μ * ip ψ ϕ := by
  have h1 : nq (U *ᵥ ψ) = nq ψ := nq_mulVec_of_unitary U hU ψ
  rw [hψ, nq_smul_eq] at h1
  have hμ : Complex.normSq μ = 1 := by
    have h2 : (Complex.normSq μ - 1) * nq ψ = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hψ0
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, hμ, Complex.ofReal_one]
  have hconj : Uᴴ *ᵥ ψ = conj μ • ψ := by
    have h2 : Uᴴ *ᵥ (U *ᵥ ψ) = ψ := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [hψ, Matrix.mulVec_smul] at h2
    have h3 := congrArg (fun w => conj μ • w) h2
    rw [smul_smul, mul_comm (conj μ) μ, hμc, one_smul] at h3
    exact h3
  simp only [koopman, ip_mulVec, hconj, ip_smul_left, Complex.conj_conj]

/-- The scalar functions `f_{ψ,O}(|ϕ⟩) = ⟨ψ|O|ϕ⟩` of Section IV.B lie in the `K_Δt`-invariant
subspace spanned by the Koopman eigenfunctions `f_n = ⟨ψ_n|·⟩`. -/
theorem koopman_eigenfunction_expansion {ι : Type*} [Fintype ι] {N : ℕ} (U : Matrix ι ι ℂ)
    (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ) (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n)
    (complete : ∀ ϕ : ι → ℂ, ϕ = ∑ n, ip (ψ n) ϕ • ψ n)
    (O : Matrix ι ι ℂ) (ψ₀ ϕ : ι → ℂ) :
    koopman U (fun w => ip ψ₀ (O *ᵥ w)) ϕ =
      ∑ n, ip ψ₀ (O *ᵥ ψ n) * μ n * ip (ψ n) ϕ := by
  simp only [koopman]
  have hUϕ : U *ᵥ ϕ = ∑ n, (ip (ψ n) ϕ * μ n) • ψ n := by
    conv_lhs => rw [complete ϕ, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hψ, smul_smul]
  rw [hUϕ, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, ip_sum_right, ip_smul_right]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- The time-evolution operator `e^{-iHt}` is unitary for Hermitian `H`, which is the hypothesis
of Eq. (34) with `U = e^{-iHΔt}`. -/
theorem evolution_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (hH : Hᴴ = H) (t : ℝ) :
    (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H))ᴴ * NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) =
      1 := by
  set A : Matrix ι ι ℂ := -(Complex.I * (t : ℂ)) • H
  have hAH : Aᴴ = -A := by
    have hs : star (-(Complex.I * (t : ℂ))) = Complex.I * (t : ℂ) := by
      simp only [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    calc Aᴴ = star (-(Complex.I * (t : ℂ))) • Hᴴ := by simp only [A, Matrix.conjTranspose_smul]
      _ = (Complex.I * (t : ℂ)) • H := by rw [hs, hH]
      _ = -A := by simp only [A, neg_smul, neg_neg]
  have hexp : (NormedSpace.exp A)ᴴ = NormedSpace.exp (-A) := by
    rw [← Matrix.exp_conjTranspose, hAH]
  rw [hexp]
  have hcomm : Commute (-A) A := Commute.neg_left (Commute.refl A)
  rw [← Matrix.exp_add_of_commute (-A) A hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-! ## Section 4: the empirical `L²(µ)` Gram matrix and the Dirichlet kernel (Eqs. (37), (46)) -/

/-- The orbit `|ϕ_k⟩ = e^{-iHkΔt}|ϕ₀⟩` of Section IV.B. -/
def orbit {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (ϕ₀ : ι → ℂ) (k : ℕ) :
    ι → ℂ :=
  (U ^ k) *ᵥ ϕ₀

/-- The empirical `L²(µ)` Gram matrix `Z = (1/(K+1)) Σ_k g⃗(|ϕ_k⟩) g⃗†(|ϕ_k⟩)` of Eq. (37). -/
def empiricalGram {ι D : Type*} [Fintype D] (g : D → (ι → ℂ) → ℂ) (ϕ : ℕ → ι → ℂ) (K : ℕ) :
    Matrix D D ℂ :=
  Matrix.of fun i j => (1 / ((K : ℂ) + 1)) *
    ∑ k : Fin (K + 1), g i (ϕ k.val) * conj (g j (ϕ k.val))

private theorem sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    (∑ k : Fin N, f k.val) = ∑ k ∈ Finset.range N, f k := by
  refine Finset.sum_bij (fun (k : Fin N) _ => k.val) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_range.mpr k.isLt
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
  · intro k _
    rfl

theorem empiricalGram_isHermitian {ι D : Type*} [Fintype D] (g : D → (ι → ℂ) → ℂ)
    (ϕ : ℕ → ι → ℂ) (K : ℕ) : (empiricalGram g ϕ K).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, empiricalGram, Matrix.of_apply, Complex.star_def, map_mul,
    map_sum, map_div₀, map_one, map_add, Complex.conj_natCast, Complex.conj_conj]
  refine congrArg ((1 / ((K : ℂ) + 1)) * ·) (Finset.sum_congr rfl fun k _ => by ring)

theorem empiricalGram_posSemidef {ι D : Type*} [Fintype D] (g : D → (ι → ℂ) → ℂ)
    (ϕ : ℕ → ι → ℂ) (K : ℕ) : (empiricalGram g ϕ K).PosSemidef := by
  set c : ℝ := 1 / Real.sqrt ((K : ℝ) + 1)
  have hcr : c * c = 1 / ((K : ℝ) + 1) := by
    simp only [c]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  have hc : (c : ℂ) * (c : ℂ) = 1 / ((K : ℂ) + 1) := by
    have h1 : (c : ℂ) * (c : ℂ) = ((c * c : ℝ) : ℂ) := (Complex.ofReal_mul c c).symm
    rw [h1, hcr]
    push_cast
    rfl
  let G : Matrix D (Fin (K + 1)) ℂ := Matrix.of fun i k => (c : ℂ) * g i (ϕ k.val)
  have hZ : empiricalGram g ϕ K = G * Gᴴ := by
    ext i j
    simp only [empiricalGram, G, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hc]
    ring
  rw [hZ]
  have hG : G * Gᴴ = (Gᴴ)ᴴ * Gᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [hG]
  exact Matrix.posSemidef_conjTranspose_mul_self Gᴴ

private theorem ip_mulVec_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (ψ : ι → ℂ) (μ : ℂ) (hψ : U *ᵥ ψ = μ • ψ) (hψ0 : nq ψ ≠ 0) (ϕ : ι → ℂ) :
    ip ψ (U *ᵥ ϕ) = μ * ip ψ ϕ := koopman_eigenfunction U hU ψ μ hψ hψ0 ϕ

private theorem ip_orbit_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (ψ : ι → ℂ) (μ : ℂ) (hψ : U *ᵥ ψ = μ • ψ) (hψ0 : nq ψ ≠ 0)
    (ϕ₀ : ι → ℂ) (k : ℕ) : ip ψ (orbit U ϕ₀ k) = μ ^ k * ip ψ ϕ₀ := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [orbit, pow_succ', ← Matrix.mulVec_mulVec]
    change ip ψ (U *ᵥ (orbit U ϕ₀ k)) = μ ^ (k + 1) * ip ψ ϕ₀
    rw [ip_mulVec_eigen U hU ψ μ hψ hψ0 (orbit U ϕ₀ k), ih, pow_succ']
    ring

/-- For Koopman eigenfunctions on the orbit, the empirical Gram entries factorize into the
initial amplitudes and a geometric sum of eigenvalue ratios. -/
theorem empiricalGram_eigenfunction {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ)
    (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n) (hnq : ∀ n, nq (ψ n) ≠ 0) (ϕ₀ : ι → ℂ) (K : ℕ)
    (i j : Fin N) :
    empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K i j =
      ip (ψ i) ϕ₀ * conj (ip (ψ j) ϕ₀) *
        ((1 / ((K : ℂ) + 1)) * ∑ k : Fin (K + 1), (μ i * conj (μ j)) ^ k.val) := by
  simp only [empiricalGram, Matrix.of_apply]
  have hterm : ∀ k : Fin (K + 1), ip (ψ i) (orbit U ϕ₀ k.val) * conj (ip (ψ j) (orbit U ϕ₀ k.val)) =
      ip (ψ i) ϕ₀ * conj (ip (ψ j) ϕ₀) * (μ i * conj (μ j)) ^ k.val := by
    intro k
    rw [ip_orbit_pow U hU (ψ i) (μ i) (hψ i) (hnq i) ϕ₀ k.val,
      ip_orbit_pow U hU (ψ j) (μ j) (hψ j) (hnq j) ϕ₀ k.val]
    simp only [map_mul, map_pow, mul_pow]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

private theorem exp_ofReal_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem conj_exp_I_mul (x : ℝ) :
    conj (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  have h4 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h5 : Complex.I * ((-x : ℝ) : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [h4, h5, exp_ofReal_mul_I, exp_ofReal_mul_I]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * ‖Real.sin (θ / 2)‖ := by
  have hfac : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h2 : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) := by push_cast; ring
    have h3 : Complex.I * ((θ / 2 : ℝ) : ℂ) + -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = 0 := by ring
    rw [h2, h3, Complex.exp_zero]
  have hsin : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    have h4 : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
    have h5 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h5, h4, exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h2n : ‖(2 : ℂ)‖ = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
  have hnorm : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hfac, hsin, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, h2n, hnorm, one_mul,
    Complex.norm_real]

private theorem dirichlet_sum_norm (K : ℕ) (θ : ℝ) (hθ : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1) :
    ‖∑ k ∈ Finset.range (K + 1), Complex.exp (Complex.I * (θ : ℂ)) ^ k‖ =
      ‖Real.sin ((K + 1 : ℝ) * θ / 2)‖ / ‖Real.sin (θ / 2)‖ := by
  rw [geom_sum_eq hθ, norm_div]
  have hz : Complex.exp (Complex.I * (θ : ℂ)) ^ (K + 1) =
      Complex.exp (Complex.I * (((K + 1 : ℝ) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hz, norm_exp_I_sub_one ((K + 1 : ℝ) * θ), norm_exp_I_sub_one θ]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Eq. (46): for Koopman eigenfunctions `f_n = ⟨ψ_n|·⟩` with eigenvalues `e^{-iE_nΔt}` on the
orbit, the empirical Gram entry is `|f_m(ϕ₀)| |f_n(ϕ₀)|` times the Dirichlet kernel
`|sin((K+1)θ_mn/2)| / ((K+1)|sin(θ_mn/2)|)`, where `θ_mn = (E_n − E_m)Δt`. -/
theorem normalizedGram_entry_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ) (E : Fin N → ℝ)
    (Δt : ℝ) (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n)
    (hμ : ∀ n, μ n = Complex.exp (-Complex.I * (E n : ℂ) * (Δt : ℂ)))
    (hnq : ∀ n, nq (ψ n) ≠ 0) (ϕ₀ : ι → ℂ) (K : ℕ) (i j : Fin N)
    (hθ : Complex.exp (Complex.I * (((E j - E i) * Δt : ℝ) : ℂ)) ≠ 1) :
    ‖empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K i j‖ =
      ‖ip (ψ i) ϕ₀‖ * ‖ip (ψ j) ϕ₀‖ *
        (‖Real.sin ((K + 1 : ℝ) * (E j - E i) * Δt / 2)‖ /
          (((K : ℝ) + 1) * ‖Real.sin ((E j - E i) * Δt / 2)‖)) := by
  have hz : μ i * conj (μ j) = Complex.exp (Complex.I * (((E j - E i) * Δt : ℝ) : ℂ)) := by
    rw [hμ i, hμ j]
    have hcj : conj (Complex.exp (-Complex.I * (E j : ℂ) * (Δt : ℂ))) =
        Complex.exp (Complex.I * ((E j * Δt : ℝ) : ℂ)) := by
      have h1 : -Complex.I * (E j : ℂ) * (Δt : ℂ) = Complex.I * ((-(E j * Δt) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h1, conj_exp_I_mul]
      congr 1
      push_cast
      ring
    rw [hcj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [empiricalGram_eigenfunction U hU ψ μ hψ hnq ϕ₀ K i j, hz]
  rw [sum_fin_eq_sum_range (K + 1)
    (fun k => Complex.exp (Complex.I * (((E j - E i) * Δt : ℝ) : ℂ)) ^ k)]
  simp only [norm_mul, norm_div, norm_one, Complex.norm_conj]
  rw [dirichlet_sum_norm K ((E j - E i) * Δt) hθ]
  have hK : ‖((K : ℂ) + 1)‖ = (K : ℝ) + 1 := by
    have h1 : ((K : ℂ) + 1) = ((K + 1 : ℕ) : ℂ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [h1, RCLike.norm_natCast, Nat.cast_add, Nat.cast_one]
  rw [hK]
  have hsin1 : Real.sin ((K + 1 : ℝ) * ((E j - E i) * Δt) / 2) =
      Real.sin ((K + 1 : ℝ) * (E j - E i) * Δt / 2) := by ring
  have hsin2 : Real.sin (((E j - E i) * Δt) / 2) = Real.sin ((E j - E i) * Δt / 2) := by ring
  rw [hsin1, hsin2]
  refine congrArg (‖ip (ψ i) ϕ₀‖ * ‖ip (ψ j) ϕ₀‖ * ·) ?_
  rw [one_div_mul_eq_div, div_div, mul_comm ‖Real.sin ((E j - E i) * Δt / 2)‖ ((K : ℝ) + 1)]

/-- Eq. (46): `B_nn ≡ 1`, i.e. the empirical Gram entry of a Koopman eigenfunction on the orbit
is `|f_n(ϕ₀)|²`. -/
theorem empiricalGram_eigenfunction_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ) (E : Fin N → ℝ)
    (Δt : ℝ) (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n)
    (hμ : ∀ n, μ n = Complex.exp (-Complex.I * (E n : ℂ) * (Δt : ℂ)))
    (hnq : ∀ n, nq (ψ n) ≠ 0) (ϕ₀ : ι → ℂ) (K : ℕ) (i : Fin N) :
    empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K i i = Complex.normSq (ip (ψ i) ϕ₀) := by
  have h1 : μ i * conj (μ i) = 1 := by
    have hn : ‖μ i‖ = 1 := by
      rw [hμ i]
      have h2 : -Complex.I * (E i : ℂ) * (Δt : ℂ) = ((-(E i * Δt) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h2, Complex.norm_exp_ofReal_mul_I]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  rw [empiricalGram_eigenfunction U hU ψ μ hψ hnq ϕ₀ K i i, h1]
  have hsum : (∑ k : Fin (K + 1), (1 : ℂ) ^ k.val) = (K : ℂ) + 1 := by simp [one_pow]
  rw [hsum, one_div_mul_cancel (by exact_mod_cast Nat.succ_ne_zero K), mul_one, Complex.mul_conj]

/-- Eq. (46), limit: the off-diagonal entries of the normalized empirical Gram matrix of
Koopman eigenfunctions tend to `0` as the number of samples `K → ∞`, so `B → Id`. -/
theorem normalizedGram_entry_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ) (E : Fin N → ℝ)
    (Δt : ℝ) (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n)
    (hμ : ∀ n, μ n = Complex.exp (-Complex.I * (E n : ℂ) * (Δt : ℂ)))
    (hnq : ∀ n, nq (ψ n) ≠ 0) (ϕ₀ : ι → ℂ) (i j : Fin N)
    (hθ : Complex.exp (Complex.I * (((E j - E i) * Δt : ℝ) : ℂ)) ≠ 1)
    (hi : ip (ψ i) ϕ₀ ≠ 0) (hj : ip (ψ j) ϕ₀ ≠ 0) :
    Filter.Tendsto (fun K : ℕ => ‖empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K i j‖ /
      (‖ip (ψ i) ϕ₀‖ * ‖ip (ψ j) ϕ₀‖)) Filter.atTop (nhds 0) := by
  have hfun : ∀ K : ℕ, ‖empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K i j‖ /
      (‖ip (ψ i) ϕ₀‖ * ‖ip (ψ j) ϕ₀‖) =
      ‖Real.sin ((K + 1 : ℝ) * (E j - E i) * Δt / 2)‖ /
        (((K : ℝ) + 1) * ‖Real.sin ((E j - E i) * Δt / 2)‖) := by
    intro K
    rw [normalizedGram_entry_norm U hU ψ μ E Δt hψ hμ hnq ϕ₀ K i j hθ]
    have hx : ‖ip (ψ i) ϕ₀‖ * ‖ip (ψ j) ϕ₀‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)
    rw [mul_div_cancel_left₀ _ hx]
  have hsin0 : ‖Real.sin ((E j - E i) * Δt / 2)‖ ≠ 0 := by
    intro hz
    have h1 := norm_exp_I_sub_one ((E j - E i) * Δt)
    rw [hz, mul_zero] at h1
    exact hθ (sub_eq_zero.mp (norm_eq_zero.mp h1))
  simp_rw [hfun]
  refine squeeze_zero (g := fun K : ℕ =>
      1 / (((K + 1 : ℕ) : ℝ) * ‖Real.sin ((E j - E i) * Δt / 2)‖))
    (fun K => div_nonneg (norm_nonneg _) (by positivity)) (fun K => ?_) ?_
  · rw [Nat.cast_add, Nat.cast_one]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · have hlim : Filter.Tendsto
        (fun K : ℕ => (1 / ‖Real.sin ((E j - E i) * Δt / 2)‖) / ((K + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (Filter.tendsto_add_atTop_nat 1)
    have hfun2 : (fun K : ℕ =>
        1 / (((K + 1 : ℕ) : ℝ) * ‖Real.sin ((E j - E i) * Δt / 2)‖)) =
        (fun K : ℕ => (1 / ‖Real.sin ((E j - E i) * Δt / 2)‖) / ((K + 1 : ℕ) : ℝ)) := by
      ext K
      rw [div_div, mul_comm]
    rw [hfun2]
    exact hlim

/-! ## Section 5: the harmonic-oscillator Gram matrix (Section IV.B) -/

/-- The `N`-th root of unity `ω = e^{2πi/N}` of the harmonic-oscillator Gram matrix. -/
def gramRoot (N : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

/-- The phase `ω^r` of the harmonic-oscillator Gram matrix. -/
def omegaPow (N : ℕ) (r : ℤ) : ℂ := gramRoot N ^ r

/-- The `(K+1)`-column Fourier matrix `G_{nk} = ω^{-nk}` of the harmonic-oscillator Gram matrix. -/
def fourierMat (N K : ℕ) : Matrix (Fin N) (Fin (K + 1)) ℂ :=
  Matrix.of fun n k => omegaPow N (-((n.val : ℤ) * (k.val : ℤ)))

/-- The harmonic-oscillator Gram matrix `B_mn = (1/(K+1)) Σ_k e^{i(E_n−E_m)kΔt}` for
`E_n − E_m = (n−m)ΔE` and `Δt = 2π/(NΔE)`. -/
def harmonicGram (N K : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n => (1 / ((K : ℂ) + 1)) *
    ∑ k : Fin (K + 1), omegaPow N (((n.val : ℤ) - (m.val : ℤ)) * (k.val : ℤ))

private theorem omegaPow_add (N : ℕ) (r s : ℤ) : omegaPow N r * omegaPow N s = omegaPow N (r + s) :=
  (zpow_add₀ (Complex.exp_ne_zero _) r s).symm

private theorem omegaPow_zero (N : ℕ) : omegaPow N 0 = 1 := zpow_zero (gramRoot N)

private theorem omegaPow_eq_exp (N : ℕ) (r : ℤ) :
    omegaPow N r = Complex.exp (Complex.I * ((2 * Real.pi / (N : ℝ) * (r : ℝ) : ℝ) : ℂ)) := by
  simp only [omegaPow, gramRoot, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private theorem conj_omegaPow (N : ℕ) (r : ℤ) : conj (omegaPow N r) = omegaPow N (-r) := by
  rw [omegaPow_eq_exp, omegaPow_eq_exp, conj_exp_I_mul]
  congr 1
  push_cast
  ring

private theorem gramRoot_isPrimitiveRoot (N : ℕ) (hN : N ≠ 0) :
    IsPrimitiveRoot (gramRoot N) N := by
  have h := Complex.isPrimitiveRoot_exp_of_isCoprime 1 N hN isCoprime_one_left
  have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((1 : ℤ) : ℂ) / (N : ℂ))) = gramRoot N := by
    simp only [gramRoot, Int.cast_one]
    congr 1
    ring
  rwa [h2] at h

private theorem omegaPow_nat_mul (N : ℕ) (hN : N ≠ 0) (a : ℤ) :
    omegaPow N (a * (N : ℤ)) = 1 := by
  simp only [omegaPow]
  rw [mul_comm, zpow_mul, zpow_natCast, (gramRoot_isPrimitiveRoot N hN).pow_eq_one, one_zpow]

private theorem omegaPow_ne_one (N : ℕ) (hN : N ≠ 0) (a : ℤ) (ha0 : a ≠ 0)
    (ha : |a| < (N : ℤ)) : omegaPow N a ≠ 1 := by
  intro h
  have hdvd : (N : ℤ) ∣ a := ((gramRoot_isPrimitiveRoot N hN).zpow_eq_one_iff_dvd a).mp h
  obtain ⟨k, hk⟩ := hdvd
  have hlt : -(N : ℤ) < a ∧ a < (N : ℤ) := abs_lt.mp ha
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hk' | rfl | hk'
    · have hk1 : k ≤ -1 := by omega
      have h2 : a ≤ (N : ℤ) * (-1) := by
        rw [hk]
        exact mul_le_mul_of_nonneg_left hk1 (le_of_lt hNpos)
      rw [mul_neg_one] at h2
      linarith [hlt.1]
    · rfl
    · have hk1 : 1 ≤ k := by omega
      have h2 : (N : ℤ) * 1 ≤ a := by
        rw [hk]
        exact mul_le_mul_of_nonneg_left hk1 (le_of_lt hNpos)
      rw [mul_one] at h2
      linarith [hlt.2]
  rw [hk0, mul_zero] at hk
  exact ha0 hk

private theorem sum_omegaPow (N : ℕ) (hN : N ≠ 0) (a : ℤ) (ha : |a| < (N : ℤ)) :
    (∑ n ∈ Finset.range N, omegaPow N (a * (n : ℤ))) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, omegaPow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ↓reduceIte]
  · simp only [ha0, ↓reduceIte]
    have hz : omegaPow N a ≠ 1 := omegaPow_ne_one N hN a ha0 ha
    have hsum : (∑ n ∈ Finset.range N, omegaPow N (a * (n : ℤ))) =
        ∑ n ∈ Finset.range N, (omegaPow N a) ^ n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [omegaPow, zpow_mul, zpow_natCast]
    have hzN : (omegaPow N a) ^ N = 1 := by
      rw [← zpow_natCast (omegaPow N a) N]
      simp only [omegaPow, ← zpow_mul]
      exact omegaPow_nat_mul N hN a
    rw [hsum, geom_sum_eq hz, hzN, sub_self, zero_div]

/-- The harmonic-oscillator Gram matrix is the scaled Gram matrix of the Fourier matrix,
`B = (1/(K+1)) G Gᴴ`; in particular its entries depend only on `n − m`, i.e. `B` is circulant. -/
theorem harmonicGram_eq_fourierMat (N K : ℕ) :
    harmonicGram N K = (1 / ((K : ℂ) + 1)) • (fourierMat N K * (fourierMat N K)ᴴ) := by
  ext m n
  simp only [harmonicGram, fourierMat, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, Complex.star_def, conj_omegaPow]
  refine congrArg ((1 / ((K : ℂ) + 1)) * ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [omegaPow_add]
  congr 1
  ring

theorem harmonicGram_isHermitian (N K : ℕ) : (harmonicGram N K).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, harmonicGram, Matrix.of_apply, Complex.star_def, map_mul,
    map_sum, map_div₀, map_one, map_add, Complex.conj_natCast, conj_omegaPow]
  refine congrArg ((1 / ((K : ℂ) + 1)) * ·) (Finset.sum_congr rfl fun k _ => ?_)
  congr 1
  ring

private theorem fourierMat_conjTranspose_mul (N K : ℕ) (hN : N ≠ 0) (hK : K + 1 ≤ N) :
    (fourierMat N K)ᴴ * fourierMat N K = (N : ℂ) • (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) := by
  ext k k'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.star_def, conj_omegaPow]
  have hsum : (∑ n : Fin N, omegaPow N (-(-((n.val : ℤ) * (k.val : ℤ)))) *
        omegaPow N (-((n.val : ℤ) * (k'.val : ℤ)))) =
      ∑ n ∈ Finset.range N, omegaPow N (((k.val : ℤ) - (k'.val : ℤ)) * (n : ℤ)) := by
    rw [sum_fin_eq_sum_range N (fun n => omegaPow N (-(-((n : ℤ) * (k.val : ℤ)))) *
      omegaPow N (-((n : ℤ) * (k'.val : ℤ))))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [omegaPow_add]
    congr 1
    ring
  have habs : |(k.val : ℤ) - (k'.val : ℤ)| < (N : ℤ) := by
    rw [abs_lt]
    have hk := k.isLt
    have hk' := k'.isLt
    constructor <;> omega
  rw [hsum, sum_omegaPow N hN ((k.val : ℤ) - (k'.val : ℤ)) habs]
  by_cases hkk : k = k'
  · subst hkk
    simp
  · have hne : (k.val : ℤ) - (k'.val : ℤ) ≠ 0 := by
      intro h
      apply hkk
      ext
      omega
    simp [hkk, hne]

/-- Section IV.B: for the harmonic oscillator with `K + 1 ≤ N`, the Gram matrix is a scaled
orthogonal projection, `B² = (N/(K+1)) B`. -/
theorem harmonicGram_mul_self (N K : ℕ) (hN : N ≠ 0) (hK : K + 1 ≤ N) :
    harmonicGram N K * harmonicGram N K = ((N : ℂ) / ((K : ℂ) + 1)) • harmonicGram N K := by
  set G := fourierMat N K
  have h1 : Gᴴ * G = (N : ℂ) • 1 := fourierMat_conjTranspose_mul N K hN hK
  have h2 : (G * Gᴴ) * (G * Gᴴ) = (N : ℂ) • (G * Gᴴ) := by
    rw [Matrix.mul_assoc G Gᴴ (G * Gᴴ), ← Matrix.mul_assoc Gᴴ G Gᴴ, h1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  rw [harmonicGram_eq_fourierMat N K]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h2]
  simp only [smul_smul]
  congr 1
  ring

/-- The Fourier modes `v_j(n) = ω^{-jn}` of the circulant Gram matrix. -/
def fourierMode (N : ℕ) (j : Fin N) : Fin N → ℂ := fun n => omegaPow N (-((j.val : ℤ) * (n.val : ℤ)))

private theorem fourierMat_conjTranspose_mulVec_fourierMode (N K : ℕ) (hN : N ≠ 0)
    (hK : K + 1 ≤ N) (j : Fin N) :
    (fourierMat N K)ᴴ *ᵥ fourierMode N j = fun k => if k.val = j.val then (N : ℂ) else 0 := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, fourierMat, fourierMode,
    Matrix.of_apply, Complex.star_def, conj_omegaPow]
  have hsum : (∑ n : Fin N, omegaPow N (-(-((n.val : ℤ) * (k.val : ℤ)))) *
        omegaPow N (-((j.val : ℤ) * (n.val : ℤ)))) =
      ∑ n ∈ Finset.range N, omegaPow N (((k.val : ℤ) - (j.val : ℤ)) * (n : ℤ)) := by
    rw [sum_fin_eq_sum_range N (fun n => omegaPow N (-(-((n : ℤ) * (k.val : ℤ)))) *
      omegaPow N (-((j.val : ℤ) * (n : ℤ))))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [omegaPow_add]
    congr 1
    ring
  have habs : |(k.val : ℤ) - (j.val : ℤ)| < (N : ℤ) := by
    rw [abs_lt]
    have hk := k.isLt
    have hj := j.isLt
    constructor <;> omega
  rw [hsum, sum_omegaPow N hN ((k.val : ℤ) - (j.val : ℤ)) habs]
  by_cases hkj : k.val = j.val
  · simp [hkj]
  · have hne : (k.val : ℤ) - (j.val : ℤ) ≠ 0 := by
      intro h
      apply hkj
      omega
    simp [hkj, hne]

/-- Section IV.B: for the harmonic oscillator with `K + 1 ≤ N`, the Fourier modes are
eigenvectors of the Gram matrix with eigenvalues `N/(K+1)` (for `j ≤ K`) and `0` (for `j > K`),
so the spectrum of `B` is `{0, N/(K+1)}`. -/
theorem harmonicGram_mulVec_fourierMode (N K : ℕ) (hN : N ≠ 0) (hK : K + 1 ≤ N) (j : Fin N) :
    harmonicGram N K *ᵥ fourierMode N j =
      if j.val ≤ K then ((N : ℂ) / ((K : ℂ) + 1)) • fourierMode N j else 0 := by
  rw [harmonicGram_eq_fourierMat N K, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    fourierMat_conjTranspose_mulVec_fourierMode N K hN hK j]
  by_cases hj : j.val ≤ K
  · simp only [hj, ↓reduceIte]
    ext m
    simp only [Matrix.mulVec, dotProduct, fourierMat, fourierMode, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul]
    have hsum : (∑ k : Fin (K + 1), omegaPow N (-((m.val : ℤ) * (k.val : ℤ))) *
        (if k.val = j.val then (N : ℂ) else 0)) =
        omegaPow N (-((m.val : ℤ) * (j.val : ℤ))) * (N : ℂ) := by
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp
      · intro k _ hk
        have hk' : k.val ≠ j.val := fun h => hk (Fin.ext h)
        simp [hk']
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum]
    ring
  · simp only [hj, ↓reduceIte]
    ext m
    simp only [Matrix.mulVec, dotProduct, fourierMat, Matrix.of_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    have hsum : (∑ k : Fin (K + 1), omegaPow N (-((m.val : ℤ) * (k.val : ℤ))) *
        (if k.val = j.val then (N : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : k.val ≠ j.val := by
        have := k.isLt
        omega
      simp [hk]
    rw [hsum, mul_zero]

/-- The effective inverse `B⁺ = ((K+1)/N)² B` of the harmonic-oscillator Gram matrix. -/
def harmonicGramPinv (N K : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (((K : ℂ) + 1) / (N : ℂ)) ^ 2 • harmonicGram N K

theorem harmonicGram_pinv_mul (N K : ℕ) (hN : N ≠ 0) (hK : K + 1 ≤ N) :
    harmonicGram N K * harmonicGramPinv N K =
      (((K : ℂ) + 1) / (N : ℂ)) • harmonicGram N K := by
  simp only [harmonicGramPinv, Matrix.mul_smul]
  rw [harmonicGram_mul_self N K hN hK, smul_smul]
  refine congrArg (fun z : ℂ => z • harmonicGram N K) ?_
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hK0 : ((K : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
  field_simp

/-- The matrix `B⁺` satisfies the four Moore–Penrose conditions for `B`, so it is the
Moore–Penrose pseudo-inverse of the harmonic-oscillator Gram matrix. -/
theorem harmonicGram_pinv_moorePenrose (N K : ℕ) (hN : N ≠ 0) (hK : K + 1 ≤ N) :
    harmonicGram N K * harmonicGramPinv N K * harmonicGram N K = harmonicGram N K ∧
      harmonicGramPinv N K * harmonicGram N K * harmonicGramPinv N K = harmonicGramPinv N K ∧
      (harmonicGram N K * harmonicGramPinv N K)ᴴ = harmonicGram N K * harmonicGramPinv N K ∧
      (harmonicGramPinv N K * harmonicGram N K)ᴴ = harmonicGramPinv N K * harmonicGram N K := by
  have hB : (harmonicGram N K)ᴴ = harmonicGram N K := (harmonicGram_isHermitian N K).eq
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hK0 : ((K : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
  have h1 : harmonicGram N K * harmonicGramPinv N K =
      (((K : ℂ) + 1) / (N : ℂ)) • harmonicGram N K := harmonicGram_pinv_mul N K hN hK
  have h2 : harmonicGramPinv N K * harmonicGram N K =
      (((K : ℂ) + 1) / (N : ℂ)) • harmonicGram N K := by
    simp only [harmonicGramPinv, Matrix.smul_mul]
    rw [harmonicGram_mul_self N K hN hK, smul_smul]
    refine congrArg (fun z : ℂ => z • harmonicGram N K) ?_
    field_simp
  have hd : conj (((K : ℂ) + 1) / (N : ℂ)) = ((K : ℂ) + 1) / (N : ℂ) := by
    simp only [map_div₀, Complex.conj_natCast, map_add, map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, Matrix.smul_mul, harmonicGram_mul_self N K hN hK, smul_smul]
    have hdc : ((K : ℂ) + 1) / (N : ℂ) * ((N : ℂ) / ((K : ℂ) + 1)) = 1 := by
      field_simp
    rw [hdc, one_smul]
  · rw [h2, Matrix.smul_mul, h1, smul_smul, harmonicGramPinv]
    refine congrArg (fun z : ℂ => z • harmonicGram N K) ?_
    ring
  · rw [h1, Matrix.conjTranspose_smul, Complex.star_def, hd, hB]
  · rw [h2, Matrix.conjTranspose_smul, Complex.star_def, hd, hB]

/-- Section IV.B: for the harmonic oscillator, the intrinsic condition number of the Gram matrix
is `‖B‖₂ ‖B⁺‖₂ = 1`. -/
theorem harmonicGram_l2OpNorm_mul_pinv (N K : ℕ) (hN : N ≠ 0) (hK : K + 1 ≤ N) :
    ‖harmonicGram N K‖ * ‖harmonicGramPinv N K‖ = 1 := by
  set c : ℂ := (N : ℂ) / ((K : ℂ) + 1)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hK0 : ((K : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, div_eq_zero_iff, not_or]
    exact ⟨hN0, hK0⟩
  set P : Matrix (Fin N) (Fin N) ℂ := c⁻¹ • harmonicGram N K
  have hBB : harmonicGram N K * harmonicGram N K = c • harmonicGram N K :=
    harmonicGram_mul_self N K hN hK
  have hPP : P * P = P := by
    calc P * P = (c⁻¹ • harmonicGram N K) * (c⁻¹ • harmonicGram N K) := rfl
      _ = c⁻¹ • (c⁻¹ • (harmonicGram N K * harmonicGram N K)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = c⁻¹ • (c⁻¹ • (c • harmonicGram N K)) := by rw [hBB]
      _ = (c⁻¹ * (c⁻¹ * c)) • harmonicGram N K := by simp only [smul_smul]
      _ = c⁻¹ • harmonicGram N K := by rw [inv_mul_cancel₀ hc0, mul_one]
      _ = P := rfl
  have hPH : Pᴴ = P := by
    have hc : conj c = c := by simp only [c, map_div₀, Complex.conj_natCast, map_add, map_one]
    simp only [P, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, hc,
      (harmonicGram_isHermitian N K).eq]
  have hP0 : P ≠ 0 := by
    intro h
    have hB0 : harmonicGram N K = 0 := by
      have h2 := congrArg (fun M => c • M) h
      simp only [smul_smul, mul_inv_cancel₀ hc0, one_smul, smul_zero, P] at h2
      exact h2
    have hdiag : harmonicGram N K ⟨0, Nat.pos_of_ne_zero hN⟩ ⟨0, Nat.pos_of_ne_zero hN⟩ = 1 := by
      simp only [harmonicGram, Matrix.of_apply, sub_self, zero_mul, omegaPow_zero,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact one_div_mul_cancel (by exact_mod_cast Nat.succ_ne_zero K)
    rw [hB0] at hdiag
    simp at hdiag
  have hPnorm : ‖P‖ = 1 := by
    have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, hPH, hPP]
    have h0 : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr hP0
    have h1 : ‖P‖ * (‖P‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 h0
    · linarith
  have hB : harmonicGram N K = c • P := by
    simp only [P, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hBp : harmonicGramPinv N K = c⁻¹ • P := by
    simp only [harmonicGramPinv, P, smul_smul]
    refine congrArg (fun z : ℂ => z • harmonicGram N K) ?_
    simp only [c]
    field_simp
  have hnormB : ‖harmonicGram N K‖ = ‖c‖ * ‖P‖ := by rw [hB, norm_smul]
  have hnormBp : ‖harmonicGramPinv N K‖ = ‖c⁻¹‖ * ‖P‖ := by rw [hBp, norm_smul]
  calc ‖harmonicGram N K‖ * ‖harmonicGramPinv N K‖
      = (‖c‖ * ‖P‖) * (‖c⁻¹‖ * ‖P‖) := by rw [hnormB, hnormBp]
    _ = ‖c‖ * ‖c⁻¹‖ * (‖P‖ * ‖P‖) := by ring
    _ = ‖c‖ * ‖c⁻¹‖ * (1 * 1) := by rw [hPnorm]
    _ = ‖c‖ * ‖c⁻¹‖ := by ring
    _ = ‖c * c⁻¹‖ := (norm_mul c c⁻¹).symm
    _ = 1 := by rw [mul_inv_cancel₀ hc0, norm_one]

/-! ## Section 6: degenerate energy subspaces (Appendix E) -/

/-- Eq. (E1): the effective eigenfunction `f̃₀(|ϕ⟩) = Σ_{n: E_n=E₀} w_n ⟨ψ_n|ϕ⟩` of a degenerate
energy subspace. -/
def effectiveEigenfunction {ι : Type*} [Fintype ι] {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℂ)
    (ψ : Fin N → ι → ℂ) (ϕ : ι → ℂ) : ℂ :=
  ∑ n ∈ S, w n * ip (ψ n) ϕ

/-- Eq. (E1): the effective eigenfunction of a degenerate energy subspace is a Koopman
eigenfunction with the common eigenvalue. -/
theorem koopman_effectiveEigenfunction {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (S : Finset (Fin N)) (w : Fin N → ℂ)
    (ψ : Fin N → ι → ℂ) (μ : ℂ) (hψ : ∀ n ∈ S, U *ᵥ ψ n = μ • ψ n)
    (hnq : ∀ n ∈ S, nq (ψ n) ≠ 0) (ϕ : ι → ℂ) :
    koopman U (effectiveEigenfunction S w ψ) ϕ = μ * effectiveEigenfunction S w ψ ϕ := by
  simp only [koopman, effectiveEigenfunction]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [ip_mulVec_eigen U hU (ψ n) μ (hψ n hn) (hnq n hn) ϕ]
  ring

/-- Appendix E: within a degenerate energy subspace the empirical `L²(µ)` Gram entries are
independent of the number of samples `K` and factorize as `f_m(ϕ₀) ⟨f_n(ϕ₀)⟩*`. -/
theorem degenerate_gram_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ)
    (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n) (hnq : ∀ n, nq (ψ n) ≠ 0)
    (S : Finset (Fin N)) (μ₀ : ℂ) (hμS : ∀ n ∈ S, μ n = μ₀) (hμ1 : Complex.normSq μ₀ = 1)
    (ϕ₀ : ι → ℂ) (K : ℕ) (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) :
    empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K i j = ip (ψ i) ϕ₀ * conj (ip (ψ j) ϕ₀) := by
  have h1 : μ i * conj (μ j) = 1 := by
    rw [hμS i hi, hμS j hj, Complex.mul_conj, hμ1, Complex.ofReal_one]
  rw [empiricalGram_eigenfunction U hU ψ μ hψ hnq ϕ₀ K i j, h1]
  have hsum : (∑ k : Fin (K + 1), (1 : ℂ) ^ k.val) = (K : ℂ) + 1 := by simp [one_pow]
  rw [hsum, one_div_mul_cancel (by exact_mod_cast Nat.succ_ne_zero K), mul_one]

/-- The `S`-block of a matrix: the entries outside `S × S` are set to zero. -/
def gramBlock {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i ∈ S then (if j ∈ S then B i j else 0) else 0

private theorem outerProd_rank_le_one {N : ℕ} (v : Fin N → ℂ) :
    (Matrix.of fun i j : Fin N => v i * conj (v j)).rank ≤ 1 := by
  have h : (Matrix.of fun i j : Fin N => v i * conj (v j)) =
      (Matrix.of fun i (_ : Fin 1) => v i) * (Matrix.of fun (_ : Fin 1) j => conj (v j)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_le_card_width _).trans ?_
  simp

/-- Appendix E: the Gram block of a degenerate energy subspace has rank at most one, so the
individual eigenstates of a degenerate subspace cannot be resolved by a single-observable
signal. -/
theorem degenerate_block_rank_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : Fin N → ι → ℂ) (μ : Fin N → ℂ)
    (hψ : ∀ n, U *ᵥ ψ n = μ n • ψ n) (hnq : ∀ n, nq (ψ n) ≠ 0)
    (S : Finset (Fin N)) (μ₀ : ℂ) (hμS : ∀ n ∈ S, μ n = μ₀) (hμ1 : Complex.normSq μ₀ = 1)
    (ϕ₀ : ι → ℂ) (K : ℕ) :
    (gramBlock (empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K) S).rank ≤ 1 := by
  have hfac : gramBlock (empiricalGram (fun n => ip (ψ n)) (orbit U ϕ₀) K) S =
      Matrix.of fun i j : Fin N => (if i ∈ S then ip (ψ i) ϕ₀ else 0) *
        conj (if j ∈ S then ip (ψ j) ϕ₀ else 0) := by
    ext i j
    simp only [gramBlock, Matrix.of_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [hi, hj, degenerate_gram_entry U hU ψ μ hψ hnq S μ₀ hμS hμ1 ϕ₀ K i j hi hj]
      · simp [hi, hj]
    · simp [hi]
  rw [hfac]
  exact outerProd_rank_le_one _

end QatlibClassicalShadows.Papers.ModmdShadow25.KoopmanGramAndDMD
