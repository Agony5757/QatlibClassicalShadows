/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenTopo19.IsotropicTwirl
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Randomized-Measurement Protocols for Many-Body Topological Invariants

Formalizes [ElbenTopo19] (`1906.05011v1`), Main Text Eqs. (2)–(6), Appendix A.2–A.3 Eqs. (A5)–(A8),
and Appendix B.1–B.2 Eqs. (B1)–(B6), covering claims `c001`, `c002`, `c003`, `c004`, and `c005`:

1. **Partial reflection invariant `Z_R` (`c001`, pp. 2–3 Eqs. (2)–(3), App. A.2 Eq. (A5))**:
   - Reflection-symmetric local random unitaries `U_R = ⊗_{i=1}^{2n} U_i` with `U_i = U_{2n+1-i}`
     drawn independently across reflected pairs from arbitrary local unitary 2-designs.
   - Exact Hamming-distance identity `D[s, R(s)] = 2 · pairMismatches s`.
   - Exact one-shot unbiased expectation `E_R = Z_R = Tr(ρ R_I)` (both algebraic trace form and
     operational `FinDist` Born-law expectation, plus the concrete 24-Clifford instantiation).
2. **Half-system marginalization, reduced-state purity `Eq. (4)`, and normalizations (`c002`)**:
   - Marginalizing the *same* reflection (or time-reversal) records to either `n`-site half `I₁` or
     `I₂` induces independent local 2-design settings on that half and traces out the complement.
   - Conditional product of two fresh same-setting outcomes weighted by `2^n (-2)^{-D(s, s')}`
     averages to `Tr(ρ_{I₁}²)` and `Tr(ρ_{I₂}²)` respectively.
   - Arithmetic-mean normalization `(Tr(ρ_{I₁}²) + Tr(ρ_{I₂}²)) / 2` raised to `1/2` for `Z̃_R`
     and `3/2` for `Z̃_T`.
3. **Partial time-reversal invariant `Z_T` (`c003`, pp. 3–4 Eqs. (5)–(6), App. A.3 Eqs. (A6)–(A8))**:
   - Two sequential preparations conditional on independent local 2-design draws: `U_i σ_y` vs.
     `U_i*` on `I₁`, and matched `U_i` on `I₂`.
   - Exact sign cancellation `(u_T ρ u_T†)^{T₁} = u_T ρ^{T₁} u_T†` from `σ_yᵀ = -σ_y` and
     exact contraction `Tr[(𝕋_{I₁} ⊗ 𝕊_{I₂})(A ⊗ B)] = Tr(A^{T₁} B)`.
   - Unbiased expectation `E_T = Z_T = Tr(ρ u_T ρ^{T₁} u_T†)` (algebraic, operational
     `sharedSettingPair` Born law, and concrete 24-Clifford instantiation).
4. **Three-interval `D₂` invariant `Z_{D₂}` (`c004`, App. B.1 pp. 6–7 Eqs. (B1)–(B3))**:
   - Matched local settings on `I₁` and `I₃` with `σ_x` inserted on `I₁` in arm 1, identity
     settings and signed Pauli-`Z` computational readout on `I₂`.
   - Unbiased expectation `E_{D₂} = Z_{D₂}` for arbitrary interval sizes `(n₁, n₂, n₃)`, the
     printed `n₁ = n₃ = n` (`2^{2n}`) specialization, operational Born law, and 24-Clifford witness.
5. **Three-interval Klein-bottle invariant `Z_KB` (`c005`, App. B.2 p. 7 Eqs. (B4)–(B6))**:
   - `U_i σ_y` vs. `U_i*` on `I₁`, identity signed Pauli-`Z` readout on `I₂`, matched `U_i` on `I₃`.
   - Exact trace bridge from `𝕋_{I₁} ⊗ ℤ_{I₂} ⊗ 𝕊_{I₃}` on `ρ̄ ⊗ ρ` to `𝕊_{I₁} ⊗ ℤ_{I₂} ⊗ 𝕊_{I₃}`
     on `(u_T ρ^{T₁} u_T†) ⊗ ρ`.
   - Unbiased expectation `E_KB = Z_KB` for general `(n₁, n₂, n₃)`, printed `2^{2n}` specialization,
     operational Born law, and 24-Clifford witness.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Kronecker Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Papers.ElbenTopo19.MainResults
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
open QatlibClassicalShadows.Papers.ElbenTopo19.IsotropicTwirl

namespace QatlibClassicalShadows.Papers.ElbenTopo19.TopologicalInvariants

/-! ## Section 0: Shared Product-Space & Block-Twirl Infrastructure -/

/-- Multiplying two `productOperator` matrices acts sitewise. -/
theorem productOperator_mul {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (A B : I → Operator d) :
    productOperator A * productOperator B = productOperator (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, productOperator, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (t : Fin d) => A i (x i) t * B i t (y i))).symm

/-- Adjoint of a `productOperator` is the `productOperator` of adjoints. -/
theorem productOperator_conjTranspose {I : Type} [Fintype I] {d : ℕ} (A : I → Operator d) :
    (productOperator A)ᴴ = productOperator (fun i => (A i)ᴴ) := by
  ext x y
  simp [productOperator, Matrix.conjTranspose_apply]

/-- Transpose of a `productOperator` is the `productOperator` of transposes. -/
theorem productOperator_transpose {I : Type} [Fintype I] {d : ℕ} (A : I → Operator d) :
    (productOperator A)ᵀ = productOperator (fun i => (A i)ᵀ) := by
  ext x y
  simp [productOperator, Matrix.transpose_apply]

/-- Identity `productOperator` equals `1`. -/
theorem productOperator_one {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} :
    productOperator (fun _ : I => (1 : Operator d)) = 1 := by
  ext x y
  simp only [productOperator, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : I, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Tensor product of local unitaries is unitary on `I → Fin d`. -/
theorem productOperator_unitary {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (A : I → Operator d) (hA : ∀ i, A i ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    productOperator A * (productOperator A)ᴴ = 1 ∧
      (productOperator A)ᴴ * productOperator A = 1 := by
  have h1 (i : I) : A i * (A i)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hA i)
  have h2 (i : I) : (A i)ᴴ * A i = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hA i)
  refine ⟨?_, ?_⟩
  · rw [productOperator_conjTranspose, productOperator_mul]
    simp_rw [h1]; exact productOperator_one
  · rw [productOperator_conjTranspose, productOperator_mul]
    simp_rw [h2]; exact productOperator_one

/-- Diagonal computational-basis matrix on `I → Fin d` for the Hamming weight
`d^|I| · (-d)^{-mismatchCount s s'}` (two-copy operator `productTwoCopy (diagLocalKernelOp d)`). -/
theorem productTwoCopy_diagLocalKernelOp_entry {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (hd : 0 < d) (x₁ x₂ y₁ y₂ : I → Fin d) :
    productTwoCopy (fun _ : I => diagLocalKernelOp d) (x₁, x₂) (y₁, y₂) =
      if x₁ = y₁ ∧ x₂ = y₂ then
        (d : ℂ) ^ (Fintype.card I) * (-(d : ℂ)) ^ (-(mismatchCount x₁ x₂ : ℤ))
      else 0 := by
  have hsite (i : I) :
      diagLocalKernelOp d (x₁ i, x₂ i) (y₁ i, y₂ i) =
        if x₁ i = y₁ i ∧ x₂ i = y₂ i then symbolScore (x₁ i) (x₂ i) else 0 := by
    unfold diagLocalKernelOp
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    by_cases h : x₁ i = y₁ i ∧ x₂ i = y₂ i
    · rcases h with ⟨h1, h2⟩
      rw [h1, h2, ite_eq_left ⟨rfl, rfl⟩]
      rw [Finset.sum_eq_single (y₁ i)]
      · rw [Finset.sum_eq_single (y₂ i)]
        · simp [Projector]
        · intro c _ hc; simp [Projector, hc.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [Projector, hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      have h0 : Projector ({b} : Finset (Fin d)) (x₁ i) (y₁ i) *
          Projector ({c} : Finset (Fin d)) (x₂ i) (y₂ i) = 0 := by
        by_cases h1 : x₁ i = y₁ i
        · have h2 : x₂ i ≠ y₂ i := fun h2 => h ⟨h1, h2⟩
          simp [Projector, h2]
        · simp [Projector, h1]
      rw [h0, mul_zero]
  unfold productTwoCopy
  simp only [Matrix.of_apply, hsite]
  by_cases h : x₁ = y₁ ∧ x₂ = y₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hd0 : (-(d : ℂ)) ≠ 0 := by
      intro hz
      have hpos : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      exact hpos (neg_eq_zero.mp hz)
    have hterm (i : I) :
        symbolScore (x₁ i) (x₂ i) =
          (d : ℂ) * (if x₁ i ≠ x₂ i then (-(d : ℂ))⁻¹ else 1) := by
      by_cases hi : x₁ i = x₂ i
      · simp [symbolScore, hi]
      · simp only [symbolScore, hi, ↓reduceIte, ne_eq, not_false_eq_true]
        have hpos : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        field_simp [hpos]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, zpow_neg, zpow_natCast,
      inv_pow]
    rfl
  · rw [ite_eq_right h]
    have hex : ∃ i : I, ¬(x₁ i = y₁ i ∧ x₂ i = y₂ i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Equal-symbol operator `productTwoCopy (fun _ : I => equalSymbolOp d)` equals the multi-site
unnormalized equal-symbol projector `|x, x⟩⟨y, y|` on `I → Fin d`. -/
theorem productTwoCopy_equalSymbolOp_entry {I : Type} [Fintype I] {d : ℕ}
    (x₁ x₂ y₁ y₂ : I → Fin d) :
    productTwoCopy (fun _ : I => equalSymbolOp d) (x₁, x₂) (y₁, y₂) =
      if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  unfold productTwoCopy equalSymbolOp
  simp only [Matrix.of_apply]
  by_cases h : x₁ = x₂ ∧ y₁ = y₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : I, ¬(x₁ i = x₂ i ∧ y₁ i = y₂ i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Multi-site swap operator `productTwoCopy (fun _ : I => swapOp (Fin d))` equals
`swapOp (I → Fin d)`. -/
theorem productTwoCopy_swapOp_eq {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} :
    productTwoCopy (fun _ : I => swapOp (Fin d)) = swapOp (I → Fin d) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [productTwoCopy, swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : x₂ = y₁ ∧ x₁ = y₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : I, ¬(x₂ i = y₁ i ∧ x₁ i = y₂ i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Combine two two-copy block operators `A` on `H₁ × H₁` and `B` on `H₂ × H₂` into a single
two-copy operator on `(H₁ × H₂) × (H₁ × H₂)`. -/
def blockTwoCopy {H₁ H₂ : Type}
    (A : Matrix (H₁ × H₁) (H₁ × H₁) ℂ) (B : Matrix (H₂ × H₂) (H₂ × H₂) ℂ) :
    Matrix ((H₁ × H₂) × (H₁ × H₂)) ((H₁ × H₂) × (H₁ × H₂)) ℂ :=
  Matrix.of fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩ =>
    A (x₁, y₁) (x₁', y₁') * B (x₂, y₂) (x₂', y₂')

/-- General two-block conjugation identity for `blockTwoCopy`: conjugating `blockTwoCopy A B` by
`(U₁ ⊗ V₁) ⊗ (U₂ ⊗ V₂)` acts independently on each block. -/
theorem blockTwoCopy_conj {H₁ H₂ : Type} [Fintype H₁] [Fintype H₂]
    (U₁ U₂ : Matrix H₁ H₁ ℂ) (V₁ V₂ : Matrix H₂ H₂ ℂ)
    (A : Matrix (H₁ × H₁) (H₁ × H₁) ℂ) (B : Matrix (H₂ × H₂) (H₂ × H₂) ℂ) :
    (((U₁ ⊗ₖ V₁)ᴴ ⊗ₖ (U₂ ⊗ₖ V₂)ᴴ) * blockTwoCopy A B * ((U₁ ⊗ₖ V₁) ⊗ₖ (U₂ ⊗ₖ V₂))) =
      blockTwoCopy
        (((U₁ᴴ ⊗ₖ U₂ᴴ) * A * (U₁ ⊗ₖ U₂)))
        (((V₁ᴴ ⊗ₖ V₂ᴴ) * B * (V₁ ⊗ₖ V₂))) := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    blockTwoCopy, Matrix.of_apply, star_mul']
  have hL :
      (∑ z : (H₁ × H₂) × (H₁ × H₂),
        (∑ w : (H₁ × H₂) × (H₁ × H₂),
          (star (U₁ w.1.1 x₁) * star (V₁ w.1.2 x₂)) * (star (U₂ w.2.1 y₁) * star (V₂ w.2.2 y₂)) *
            (A (w.1.1, w.2.1) (z.1.1, z.2.1) * B (w.1.2, w.2.2) (z.1.2, z.2.2))) *
          ((U₁ z.1.1 x₁' * V₁ z.1.2 x₂') * (U₂ z.2.1 y₁' * V₂ z.2.2 y₂'))) =
      ∑ p : ((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂)),
        ((star (U₁ p.1.1.1 x₁) * star (U₂ p.1.1.2 y₁)) * A p.1.1 p.1.2 *
          (U₁ p.1.2.1 x₁' * U₂ p.1.2.2 y₁')) *
        ((star (V₁ p.2.1.1 x₂) * star (V₂ p.2.1.2 y₂)) * B p.2.1 p.2.2 *
          (V₁ p.2.2.1 x₂' * V₂ p.2.2.2 y₂')) := by
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let e : (((H₁ × H₂) × (H₁ × H₂)) × ((H₁ × H₂) × (H₁ × H₂))) ≃
        (((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂))) :=
      { toFun := fun ⟨z, w⟩ => (((w.1.1, w.2.1), (z.1.1, z.2.1)), ((w.1.2, w.2.2), (z.1.2, z.2.2)))
        invFun := fun ⟨⟨w₁, z₁⟩, ⟨w₂, z₂⟩⟩ =>
          (((z₁.1, z₂.1), (z₁.2, z₂.2)), ((w₁.1, w₂.1), (w₁.2, w₂.2)))
        left_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
        right_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨z, w⟩ => ?_
    simp only [e, Equiv.coe_fn_mk]
    ring
  have hR :
      (∑ z₁ : H₁ × H₁,
        (∑ w₁ : H₁ × H₁, (star (U₁ w₁.1 x₁) * star (U₂ w₁.2 y₁)) * A w₁ z₁) *
          (U₁ z₁.1 x₁' * U₂ z₁.2 y₁')) *
      (∑ z₂ : H₂ × H₂,
        (∑ w₂ : H₂ × H₂, (star (V₁ w₂.1 x₂) * star (V₂ w₂.2 y₂)) * B w₂ z₂) *
          (V₁ z₂.1 x₂' * V₂ z₂.2 y₂')) =
      ∑ p : ((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂)),
        ((star (U₁ p.1.1.1 x₁) * star (U₂ p.1.1.2 y₁)) * A p.1.1 p.1.2 *
          (U₁ p.1.2.1 x₁' * U₂ p.1.2.2 y₁')) *
        ((star (V₁ p.2.1.1 x₂) * star (V₂ p.2.1.2 y₂)) * B p.2.1 p.2.2 *
          (V₁ p.2.2.1 x₂' * V₂ p.2.2.2 y₂')) := by
    have h1 :
        (∑ z₁ : H₁ × H₁,
          (∑ w₁ : H₁ × H₁, (star (U₁ w₁.1 x₁) * star (U₂ w₁.2 y₁)) * A w₁ z₁) *
            (U₁ z₁.1 x₁' * U₂ z₁.2 y₁')) =
        ∑ p₁ : (H₁ × H₁) × (H₁ × H₁),
          (star (U₁ p₁.1.1 x₁) * star (U₂ p₁.1.2 y₁)) * A p₁.1 p₁.2 *
            (U₁ p₁.2.1 x₁' * U₂ p₁.2.2 y₁') := by
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
    have h2 :
        (∑ z₂ : H₂ × H₂,
          (∑ w₂ : H₂ × H₂, (star (V₁ w₂.1 x₂) * star (V₂ w₂.2 y₂)) * B w₂ z₂) *
            (V₁ z₂.1 x₂' * V₂ z₂.2 y₂')) =
        ∑ p₂ : (H₂ × H₂) × (H₂ × H₂),
          (star (V₁ p₂.1.1 x₂) * star (V₂ p₂.1.2 y₂)) * B p₂.1 p₂.2 *
            (V₁ p₂.2.1 x₂' * V₂ p₂.2.2 y₂') := by
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
    rw [h1, h2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
  have hL_eq :
      (∑ z : (H₁ × H₂) × (H₁ × H₂),
        (∑ w : (H₁ × H₂) × (H₁ × H₂),
          star (U₁ w.1.1 x₁) * star (V₁ w.1.2 x₂) * (star (U₂ w.2.1 y₁) * star (V₂ w.2.2 y₂)) *
            (A (w.1.1, w.2.1) (z.1.1, z.2.1) * B (w.1.2, w.2.2) (z.1.2, z.2.2))) *
          (U₁ z.1.1 x₁' * V₁ z.1.2 x₂' * (U₂ z.2.1 y₁' * V₂ z.2.2 y₂'))) =
      ∑ p : ((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂)),
        ((star (U₁ p.1.1.1 x₁) * star (U₂ p.1.1.2 y₁)) * A p.1.1 p.1.2 *
          (U₁ p.1.2.1 x₁' * U₂ p.1.2.2 y₁')) *
        ((star (V₁ p.2.1.1 x₂) * star (V₂ p.2.1.2 y₂)) * B p.2.1 p.2.2 *
          (V₁ p.2.2.1 x₂' * V₂ p.2.2.2 y₂')) := hL
  rw [hL_eq, hR]

/-- Linear expansion of `blockTwoCopy` over sums on either side. -/
theorem blockTwoCopy_sum_left {ι H₁ H₂ : Type} (s : Finset ι)
    (A : ι → Matrix (H₁ × H₁) (H₁ × H₁) ℂ) (B : Matrix (H₂ × H₂) (H₂ × H₂) ℂ) :
    blockTwoCopy (∑ i ∈ s, A i) B = ∑ i ∈ s, blockTwoCopy (A i) B := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩
  simp [blockTwoCopy, Matrix.sum_apply, Finset.sum_mul]

theorem blockTwoCopy_sum_right {ι H₁ H₂ : Type} (s : Finset ι)
    (A : Matrix (H₁ × H₁) (H₁ × H₁) ℂ) (B : ι → Matrix (H₂ × H₂) (H₂ × H₂) ℂ) :
    blockTwoCopy A (∑ i ∈ s, B i) = ∑ i ∈ s, blockTwoCopy A (B i) := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩
  simp [blockTwoCopy, Matrix.sum_apply, Finset.mul_sum]

theorem blockTwoCopy_smul_left {H₁ H₂ : Type} (c : ℂ)
    (A : Matrix (H₁ × H₁) (H₁ × H₁) ℂ) (B : Matrix (H₂ × H₂) (H₂ × H₂) ℂ) :
    blockTwoCopy (c • A) B = c • blockTwoCopy A B := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩
  simp [blockTwoCopy, mul_assoc]

theorem blockTwoCopy_smul_right {H₁ H₂ : Type} (c : ℂ)
    (A : Matrix (H₁ × H₁) (H₁ × H₁) ℂ) (B : Matrix (H₂ × H₂) (H₂ × H₂) ℂ) :
    blockTwoCopy A (c • B) = c • blockTwoCopy A B := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩
  simp [blockTwoCopy]; ring

/-- Independent two-block twirl factorization: averaging over independent settings `(u, v)` with
weights `w₁ u * w₂ v` factorizes `blockTwoCopy` into the `blockTwoCopy` of the two block twirls. -/
theorem blockTwoCopy_twirl_factorizes {H₁ H₂ S₁ S₂ : Type}
    [Fintype H₁] [Fintype H₂] [Fintype S₁] [Fintype S₂]
    (w₁ : S₁ → ℂ) (w₂ : S₂ → ℂ)
    (U₁ U₂ : S₁ → Matrix H₁ H₁ ℂ) (V₁ V₂ : S₂ → Matrix H₂ H₂ ℂ)
    (A : Matrix (H₁ × H₁) (H₁ × H₁) ℂ) (B : Matrix (H₂ × H₂) (H₂ × H₂) ℂ) :
    (∑ uv : S₁ × S₂, (w₁ uv.1 * w₂ uv.2) •
      (((U₁ uv.1 ⊗ₖ V₁ uv.2)ᴴ ⊗ₖ (U₂ uv.1 ⊗ₖ V₂ uv.2)ᴴ) * blockTwoCopy A B *
        ((U₁ uv.1 ⊗ₖ V₁ uv.2) ⊗ₖ (U₂ uv.1 ⊗ₖ V₂ uv.2)))) =
      blockTwoCopy
        (∑ u : S₁, w₁ u • (((U₁ u)ᴴ ⊗ₖ (U₂ u)ᴴ) * A * (U₁ u ⊗ₖ U₂ u)))
        (∑ v : S₂, w₂ v • (((V₁ v)ᴴ ⊗ₖ (V₂ v)ᴴ) * B * (V₁ v ⊗ₖ V₂ v))) := by
  rw [blockTwoCopy_sum_left, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [blockTwoCopy_smul_left, blockTwoCopy_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [blockTwoCopy_smul_right, smul_smul, blockTwoCopy_conj]

/-- Auxiliary: trace of a two-copy diagonal operator `D` (diagonal entries `f s s'`, zero off-diagonal)
conjugated by `U₁ ⊗ U₂` against `ρ ⊗ σ` equals the double sum of Born probabilities weighted by
`f s s'`. Does not require `[DecidableEq H]` in its signature. -/
theorem trace_conj_diag_twoCopy {H : Type} [Fintype H]
    (U₁ U₂ ρ σ : Matrix H H ℂ) (f : H → H → ℂ)
    (D : Matrix (H × H) (H × H) ℂ)
    (hD_eq : ∀ s s', D (s, s') (s, s') = f s s')
    (hD_ne : ∀ p q, p ≠ q → D p q = 0) :
    ((((U₁ᴴ ⊗ₖ U₂ᴴ) * D * (U₁ ⊗ₖ U₂)) * (ρ ⊗ₖ σ)).trace) =
      ∑ s : H, ∑ s' : H, f s s' * (U₁ * ρ * U₁ᴴ) s s * (U₂ * σ * U₂ᴴ) s' s' := by
  classical
  have h1 : ((U₁ᴴ ⊗ₖ U₂ᴴ) * D * (U₁ ⊗ₖ U₂) * (ρ ⊗ₖ σ)).trace =
      (D * ((U₁ * ρ * U₁ᴴ) ⊗ₖ (U₂ * σ * U₂ᴴ))).trace := by
    calc (((U₁ᴴ ⊗ₖ U₂ᴴ) * D * (U₁ ⊗ₖ U₂)) * (ρ ⊗ₖ σ)).trace
        = ((U₁ᴴ ⊗ₖ U₂ᴴ) * (D * ((U₁ ⊗ₖ U₂) * (ρ ⊗ₖ σ)))).trace := by simp only [Matrix.mul_assoc]
      _ = (D * ((U₁ ⊗ₖ U₂) * (ρ ⊗ₖ σ)) * (U₁ᴴ ⊗ₖ U₂ᴴ)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (D * ((U₁ * ρ * U₁ᴴ) ⊗ₖ (U₂ * σ * U₂ᴴ))).trace := by
            congr 1
            simp only [Matrix.mul_assoc]
            congr 1
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [h1]
  change ∑ p : H × H, (∑ q : H × H, D p q * ((U₁ * ρ * U₁ᴴ) ⊗ₖ (U₂ * σ * U₂ᴴ)) q p) = _
  have hdiag (p : H × H) :
      (∑ q : H × H, D p q * ((U₁ * ρ * U₁ᴴ) ⊗ₖ (U₂ * σ * U₂ᴴ)) q p) =
      f p.1 p.2 * (U₁ * ρ * U₁ᴴ) p.1 p.1 * (U₂ * σ * U₂ᴴ) p.2 p.2 := by
    rw [Finset.sum_eq_single p]
    · rcases p with ⟨s, s'⟩
      rw [hD_eq s s', Matrix.kroneckerMap_apply]
      ring
    · intro q _ hq
      rw [hD_ne p q hq.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]

/-- Auxiliary: one-copy trace of a conjugated diagonal operator `U† Diag(f) U ρ` equals
`∑ s, f s * (U ρ U†) s s`. -/
theorem trace_conj_diag_oneCopy {H : Type} [Fintype H] [DecidableEq H]
    (U ρ : Matrix H H ℂ) (f : H → ℂ) :
    ((Uᴴ * Matrix.diagonal f * U) * ρ).trace = ∑ s : H, f s * (U * ρ * Uᴴ) s s := by
  have h1 : ((Uᴴ * Matrix.diagonal f * U) * ρ).trace =
      (Matrix.diagonal f * (U * ρ * Uᴴ)).trace := by
    calc ((Uᴴ * Matrix.diagonal f * U) * ρ).trace
        = (Uᴴ * (Matrix.diagonal f * (U * ρ))).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal f * (U * ρ) * Uᴴ).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal f * (U * ρ * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Auxiliary: Born probability of a native-register density operator rotated by `U` equals the
complex diagonal entry `(U ρ U†) b b` (via `rotatedBornLaw`). -/
theorem rotatedBornLaw_prob_eq_diag {S : Type} {D : ℕ}
    (U : S → Operator D) (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (s : S) (b : Fin D) :
    (((rotatedBornLaw U hU ρ hρ s).prob b : ℝ) : ℂ) = (U s * ρ * (U s)ᴴ) b b := by
  have H := povmRecordLaw_prob_complex (rotatedBasisPOVM U hU s) ρ hρ b
  change (((rotatedBornLaw U hU ρ hρ s).prob b : ℝ) : ℂ) =
    ((U s)ᴴ * Projector ({b} : Finset (Fin D)) * U s * ρ).trace at H
  rw [H]
  have hcyc : ((U s)ᴴ * Projector ({b} : Finset (Fin D)) * U s * ρ).trace =
      (Projector ({b} : Finset (Fin D)) * (U s * ρ * (U s)ᴴ)).trace := by
    calc ((U s)ᴴ * Projector ({b} : Finset (Fin D)) * U s * ρ).trace
        = ((U s)ᴴ * (Projector ({b} : Finset (Fin D)) * (U s * ρ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Projector ({b} : Finset (Fin D)) * (U s * ρ) * (U s)ᴴ).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Projector ({b} : Finset (Fin D)) * (U s * ρ * (U s)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Projector, Matrix.diagonal_apply,
    Finset.mem_singleton, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Auxiliary: transport a rotated diagonal entry along a basis equivalence `e : Fin D ≃ H`. -/
theorem submatrix_rotated_diag {H : Type} [Fintype H] {D : ℕ} (e : Fin D ≃ H)
    (U : Matrix H H ℂ) (ρ : Operator D) (b : Fin D) :
    (U.submatrix e e * ρ * (U.submatrix e e)ᴴ) b b =
      (U * ρ.submatrix e.symm e.symm * Uᴴ) (e b) (e b) := by
  have h1 : (U.submatrix e e)ᴴ = Uᴴ.submatrix e e := by
    ext x y; simp [Matrix.conjTranspose_apply]
  rw [h1]
  have hmul : (U * ρ.submatrix e.symm e.symm * Uᴴ).submatrix e e =
      U.submatrix e e * ρ * Uᴴ.submatrix e e := by
    rw [Matrix.submatrix_mul _ _ e e e e.bijective, Matrix.submatrix_mul _ _ e e e e.bijective]
    have hinv : (ρ.submatrix e.symm e.symm).submatrix e e = ρ := by ext x y; simp
    rw [hinv]
  simpa only [Matrix.submatrix_apply] using congrArg (fun M => M b b) hmul.symm

/-- Auxiliary: conjugation of `U.submatrix e e` preserves unitarity. -/
theorem submatrix_unitary {H : Type} [Fintype H] [DecidableEq H] {D : ℕ} (e : Fin D ≃ H)
    (U : Matrix H H ℂ) (hU : U * Uᴴ = 1) :
    U.submatrix e e ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose]
  have h1 : (U.submatrix e e)ᴴ = Uᴴ.submatrix e e := by
    ext x y; simp [Matrix.conjTranspose_apply]
  rw [h1, ← Matrix.submatrix_mul _ _ e e e e.bijective, hU]
  ext x y
  simp [Matrix.one_apply, e.injective.eq_iff]

/-- Partial transpose `T₁` on the first partition `H₁` of a bipartite `H₁ × H₂` operator. -/
def partialTransposeI1 {H₁ H₂ : Type}
    (ρ : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) : Matrix (H₁ × H₂) (H₁ × H₂) ℂ :=
  Matrix.of fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ => ρ (b₁, a₂) (a₁, b₂)

/-- Exact trace-contraction bridge between `𝕋_{H₁} ⊠ M` on `A ⊗ B` and `𝕊_{H₁} ⊠ M` on `A^{T₁} ⊗ B`,
valid for ANY two-copy operator `M` on `H₂` (unifies Appendix A.3 Eq. (A8) and Appendix B.2 Eq. (B6)). -/
theorem trace_equalProj_block_eq_swap_partialTranspose {H₁ H₂ : Type}
    [Fintype H₁] [Fintype H₂] [DecidableEq H₁]
    (M : Matrix (H₂ × H₂) (H₂ × H₂) ℂ)
    (A B : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) :
    (blockTwoCopy
      (Matrix.of fun (x y : H₁ × H₁) => if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0)
      M * (A ⊗ₖ B)).trace =
    (blockTwoCopy (swapOp H₁) M * (partialTransposeI1 A ⊗ₖ B)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockTwoCopy, Matrix.of_apply,
    swapOp, Matrix.kroneckerMap_apply, partialTransposeI1]
  have hLHS :
      (∑ p : (H₁ × H₂) × (H₁ × H₂), ∑ q : (H₁ × H₂) × (H₁ × H₂),
        (if p.1.1 = p.2.1 ∧ q.1.1 = q.2.1 then (1 : ℂ) else 0) *
        M (p.1.2, p.2.2) (q.1.2, q.2.2) * (A q.1 p.1 * B q.2 p.2)) =
      ∑ x₁ : H₁, ∑ y₁ : H₁, ∑ p₂ : H₂ × H₂, ∑ q₂ : H₂ × H₂,
        M p₂ q₂ * (A (y₁, q₂.1) (x₁, p₂.1) * B (y₁, q₂.2) (x₁, p₂.2)) := by
    let eL : (((H₁ × H₂) × (H₁ × H₂)) × ((H₁ × H₂) × (H₁ × H₂))) ≃
        (((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂))) :=
      { toFun := fun ⟨p, q⟩ => (((p.1.1, p.2.1), (q.1.1, q.2.1)), ((p.1.2, p.2.2), (q.1.2, q.2.2)))
        invFun := fun ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩ =>
          (((p₁.1, p₂.1), (p₁.2, p₂.2)), ((q₁.1, q₂.1), (q₁.2, q₂.2)))
        left_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
        right_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl }
    rw [← Fintype.sum_prod_type']
    have hre :
        (∑ x : ((H₁ × H₂) × (H₁ × H₂)) × ((H₁ × H₂) × (H₁ × H₂)),
          (if x.1.1.1 = x.1.2.1 ∧ x.2.1.1 = x.2.2.1 then (1 : ℂ) else 0) *
          M (x.1.1.2, x.1.2.2) (x.2.1.2, x.2.2.2) * (A x.2.1 x.1.1 * B x.2.2 x.1.2)) =
        ∑ y : ((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂)),
          (if y.1.1.1 = y.1.1.2 ∧ y.1.2.1 = y.1.2.2 then (1 : ℂ) else 0) *
          M y.2.1 y.2.2 * (A (y.1.2.1, y.2.2.1) (y.1.1.1, y.2.1.1) *
            B (y.1.2.2, y.2.2.2) (y.1.1.2, y.2.1.2)) :=
      Fintype.sum_equiv eL _ _ fun _ => rfl
    rw [hre, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single x₁]
    · refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_eq_single y₁]
      · simp only [and_self, ↓reduceIte, one_mul]
      · intro y₁' _ hy₁'
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun f _ => ?_
        simp [hy₁'.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x₁' _ hx₁'
      refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₁' _ =>
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun f _ => ?_
      simp [hx₁'.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hRHS :
      (∑ p : (H₁ × H₂) × (H₁ × H₂), ∑ q : (H₁ × H₂) × (H₁ × H₂),
        (if (p.1.1, p.2.1).swap = (q.1.1, q.2.1) then (1 : ℂ) else 0) *
        M (p.1.2, p.2.2) (q.1.2, q.2.2) * (A (p.1.1, q.1.2) (q.1.1, p.1.2) * B q.2 p.2)) =
      ∑ x₁ : H₁, ∑ y₁ : H₁, ∑ p₂ : H₂ × H₂, ∑ q₂ : H₂ × H₂,
        M p₂ q₂ * (A (y₁, q₂.1) (x₁, p₂.1) * B (y₁, q₂.2) (x₁, p₂.2)) := by
    let eR : (((H₁ × H₂) × (H₁ × H₂)) × ((H₁ × H₂) × (H₁ × H₂))) ≃
        (((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂))) :=
      { toFun := fun ⟨p, q⟩ => (((p.2.1, p.1.1), (q.1.1, q.2.1)), ((p.1.2, p.2.2), (q.1.2, q.2.2)))
        invFun := fun ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩ =>
          (((p₁.2, p₂.1), (p₁.1, p₂.2)), ((q₁.1, q₂.1), (q₁.2, q₂.2)))
        left_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
        right_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl }
    rw [← Fintype.sum_prod_type']
    have hre :
        (∑ x : ((H₁ × H₂) × (H₁ × H₂)) × ((H₁ × H₂) × (H₁ × H₂)),
          (if (x.1.1.1, x.1.2.1).swap = (x.2.1.1, x.2.2.1) then (1 : ℂ) else 0) *
          M (x.1.1.2, x.1.2.2) (x.2.1.2, x.2.2.2) *
          (A (x.1.1.1, x.2.1.2) (x.2.1.1, x.1.1.2) * B x.2.2 x.1.2)) =
        ∑ y : ((H₁ × H₁) × (H₁ × H₁)) × ((H₂ × H₂) × (H₂ × H₂)),
          (if y.1.1 = y.1.2 then (1 : ℂ) else 0) *
          M y.2.1 y.2.2 * (A (y.1.1.2, y.2.2.1) (y.1.2.1, y.2.1.1) *
            B (y.1.2.2, y.2.2.2) (y.1.1.1, y.2.1.2)) :=
      Fintype.sum_equiv eR _ _ fun _ => rfl
    rw [hre, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single y₁]
      · simp only [↓reduceIte, one_mul]
      · intro q₂₁ _ hq₂₁
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun f _ => ?_
        have hne : (x₁, y₁) ≠ (x₁, q₂₁) := fun h => hq₂₁ (Prod.mk.inj h).2.symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro q₁₁ _ hq₁₁
      refine Finset.sum_eq_zero fun q₂₁ _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun f _ => ?_
      have hne : (x₁, y₁) ≠ (q₁₁, q₂₁) := fun h => hq₁₁ (Prod.mk.inj h).1.symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hLHS, hRHS]

/-- Independent product of two finite distributions. -/
def prodFinDist {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (μ₁ : FinDist S₁) (μ₂ : FinDist S₂) : FinDist (S₁ × S₂) where
  prob p := μ₁.prob p.1 * μ₂.prob p.2
  nonneg p := mul_nonneg (μ₁.nonneg p.1) (μ₂.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, μ₂.sum_one, mul_one]
    exact μ₁.sum_one

/-! ## Section 1: Partial Reflection Invariant `Z_R` (`c001`, Eqs. (2)–(3), App. A.2 Eq. (A5)) -/

/-- Reflected partner of site `i` in a `2n`-qubit interval `I = I₁ ∪ I₂`: `i ↦ 2n - 1 - i`. -/
def reflectIdx {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * n - 1 - i.1, by omega⟩

theorem reflectIdx_involutive {n : ℕ} (i : Fin (2 * n)) :
    reflectIdx (reflectIdx i) = i := by
  ext; simp only [reflectIdx]; omega

/-- Spatial reflection permutation `R_I` on `2n`-qubit computational-basis strings (p. 2). -/
def reflectBitstring {n : ℕ} (s : Fin (2 * n) → Fin 2) : Fin (2 * n) → Fin 2 :=
  fun i => s (reflectIdx i)

/-- Left and right sites of the `k`-th reflected pair `I[k] = (k, 2n - 1 - k)`. -/
def pairLeftIdx {n : ℕ} (k : Fin n) : Fin (2 * n) := ⟨k.1, by omega⟩

def pairRightIdx {n : ℕ} (k : Fin n) : Fin (2 * n) := ⟨2 * n - 1 - k.1, by omega⟩

/-- Pair index `k ∈ Fin n` owning site `i ∈ Fin (2 * n)` (`min(i, 2n - 1 - i)`). -/
def pairOfIdx {n : ℕ} (i : Fin (2 * n)) : Fin n :=
  if h : i.1 < n then ⟨i.1, h⟩ else ⟨2 * n - 1 - i.1, by omega⟩

theorem pairOfIdx_left {n : ℕ} (k : Fin n) : pairOfIdx (pairLeftIdx k) = k := by
  ext; simp [pairOfIdx, pairLeftIdx, k.isLt]

theorem pairOfIdx_right {n : ℕ} (k : Fin n) : pairOfIdx (pairRightIdx k) = k := by
  ext
  simp only [pairOfIdx, pairRightIdx]
  have hnot : ¬(2 * n - 1 - k.1 < n) := by omega
  simp only [hnot, ↓reduceDIte]
  omega

/-- Number of disagreeing reflected pairs `#{k < n | s_k ≠ s_{2n-1-k}}`. -/
def pairMismatches {n : ℕ} (s : Fin (2 * n) → Fin 2) : ℕ :=
  (Finset.univ.filter fun k : Fin n => s (pairLeftIdx k) ≠ s (pairRightIdx k)).card

/-- Exact Hamming-distance identity (p. 3, `c001`): the Hamming distance `D[s, R_I(s)]` on `2n`
qubits equals twice the number of disagreeing reflected pairs. -/
theorem hamming_reflect_eq_two_mul_pairMismatches {n : ℕ} (s : Fin (2 * n) → Fin 2) :
    mismatchCount s (reflectBitstring s) = 2 * pairMismatches s := by
  classical
  unfold mismatchCount pairMismatches
  let P := Finset.univ.filter fun i : Fin (2 * n) => s i ≠ reflectBitstring s i
  let L := P.filter fun i : Fin (2 * n) => i.1 < n
  let R := P.filter fun i : Fin (2 * n) => ¬(i.1 < n)
  have hsplit : P.card = L.card + R.card := by
    simpa only [L, R] using (Finset.card_filter_add_card_filter_not
      (s := P) (p := fun i : Fin (2 * n) => i.1 < n)).symm
  let Q := Finset.univ.filter fun k : Fin n => s (pairLeftIdx k) ≠ s (pairRightIdx k)
  have hL : L.card = Q.card := by
    refine Finset.card_bij (fun (i : Fin (2 * n)) (hi : i ∈ L) =>
        ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiP, hilt⟩
      have hne : s i ≠ s (reflectIdx i) := (Finset.mem_filter.mp hiP).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : pairLeftIdx ⟨i.1, hilt⟩ = i := by ext; rfl
      have h2 : pairRightIdx ⟨i.1, hilt⟩ = reflectIdx i := by ext; rfl
      rwa [h1, h2]
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro k hk
      have hne : s (pairLeftIdx k) ≠ s (pairRightIdx k) := (Finset.mem_filter.mp hk).2
      refine ⟨pairLeftIdx k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        k.isLt⟩, by ext; rfl⟩
      have h2 : reflectIdx (pairLeftIdx k) = pairRightIdx k := by ext; rfl
      simpa only [reflectBitstring, h2] using hne
  have hR : R.card = Q.card := by
    refine Finset.card_bij (fun (i : Fin (2 * n)) (hi : i ∈ R) =>
        ⟨2 * n - 1 - i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiP, hge⟩
      have hne : s i ≠ s (reflectIdx i) := (Finset.mem_filter.mp hiP).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : pairLeftIdx ⟨2 * n - 1 - i.1, by omega⟩ = reflectIdx i := by ext; rfl
      have h2 : pairRightIdx ⟨2 * n - 1 - i.1, by omega⟩ = i := by
        apply Fin.ext; dsimp [pairRightIdx]; have := i.isLt; omega
      rw [h1, h2]
      exact hne.symm
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv : 2 * n - 1 - i₁.1 = 2 * n - 1 - i₂.1 := Fin.mk.inj heq
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      exact Fin.ext (by omega)
    · intro k hk
      have hne : s (pairLeftIdx k) ≠ s (pairRightIdx k) := (Finset.mem_filter.mp hk).2
      have hklt := k.isLt
      refine ⟨pairRightIdx k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by dsimp [pairRightIdx]; omega⟩, by apply Fin.ext; dsimp [pairRightIdx]; omega⟩
      have h1 : reflectIdx (pairRightIdx k) = pairLeftIdx k := by
        apply Fin.ext; dsimp [reflectIdx, pairRightIdx, pairLeftIdx]; omega
      simpa only [reflectBitstring, h1] using hne.symm
  change P.card = 2 * Q.card
  omega

/-- One-shot partial-reflection estimator weight `2^n (-2)^{-D[s, R_I(s)] / 2}` of Eq. (3)
(using `pairMismatches s = D[s, R_I(s)] / 2`). -/
def reflectionWeight {n : ℕ} (s : Fin (2 * n) → Fin 2) : ℝ :=
  (2 : ℝ) ^ n * (-(2 : ℝ)) ^ (-(pairMismatches s : ℤ))

/-- Complex factorization of the Eq. (3) weight over reflected pairs (Eq. (A5)). -/
theorem reflectionWeight_complex_eq_prod {n : ℕ} (s : Fin (2 * n) → Fin 2) :
    (reflectionWeight s : ℂ) =
      ∏ k : Fin n, symbolScore (s (pairLeftIdx k)) (s (pairRightIdx k)) := by
  unfold reflectionWeight pairMismatches
  have hterm (k : Fin n) :
      symbolScore (s (pairLeftIdx k)) (s (pairRightIdx k)) =
        (2 : ℂ) * (if s (pairLeftIdx k) ≠ s (pairRightIdx k) then (-(2 : ℂ))⁻¹ else 1) := by
    by_cases h : s (pairLeftIdx k) = s (pairRightIdx k)
    · simp [symbolScore, h]
    · simp only [symbolScore, h, ↓reduceIte, ne_eq, not_false_eq_true]
      norm_num
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  push_cast
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Spatial reflection permutation operator `R_I` on `2n` qubits (Eq. (2), p. 2). -/
def partialReflectionOp (n : ℕ) :
    Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ :=
  Matrix.of fun x y => if reflectBitstring x = y then 1 else 0

/-- Partial reflection topological invariant `Z_R = Tr[ρ_I R_I]` (Eq. (2), p. 2). -/
def invariantZR {n : ℕ} (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) : ℂ :=
  (ρ * partialReflectionOp n).trace

/-- Reflection-symmetric local random unitary `U_R(u) = ⊗_{i=1}^{2n} U_{pair(i)}(u_{pair(i)})`
on `2n` qubits with `U_i = U_{2n-1-i}` (p. 2). -/
def reflectionSiteUnitary {S : Type} {n : ℕ}
    (U : Fin n → S → Operator 2) (u : Fin n → S) :
    Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ :=
  productOperator (fun i : Fin (2 * n) => U (pairOfIdx i) (u (pairOfIdx i)))

/-- Equivalence regrouping `2n` qubits into `n` reflected pairs `(i, 2n - 1 - i)`. -/
def pairEquiv (n : ℕ) : (Fin (2 * n) → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) where
  toFun s k := (s (pairLeftIdx k), s (pairRightIdx k))
  invFun p i := if h : i.1 < n then (p ⟨i.1, h⟩).1 else (p ⟨2 * n - 1 - i.1, by omega⟩).2
  left_inv s := by
    funext i
    by_cases h : i.1 < n
    · simp [h, pairLeftIdx]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp [pairRightIdx]; have := i.isLt; omega
  right_inv p := by
    funext k
    have hklt := k.isLt
    have h1 : (pairLeftIdx k).1 < n := hklt
    have h2 : ¬((pairRightIdx k).1 < n) := by dsimp [pairRightIdx]; omega
    refine Prod.ext ?_ ?_
    · simp only [dite_eq_left h1]
      congr 2
    · dsimp only
      rw [dite_eq_right h2]
      congr 2; apply Fin.ext; dsimp [pairRightIdx]; omega

/-- Diagonal operator `O_R` of Appendix A.2 Eq. (A5) on `2n` qubits. -/
def reflectionDiagOp (n : ℕ) :
    Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ :=
  Matrix.diagonal fun s : Fin (2 * n) → Fin 2 => (reflectionWeight s : ℂ)

/-- Pair-product factorization of `reflectionSiteUnitary` along `pairEquiv n`. -/
private theorem reflectionSiteUnitary_pair_entry {S : Type} {n : ℕ}
    (U : Fin n → S → Operator 2) (u : Fin n → S) (x y : Fin (2 * n) → Fin 2) :
    reflectionSiteUnitary U u x y =
      ∏ k : Fin n,
        U k (u k) (x (pairLeftIdx k)) (y (pairLeftIdx k)) *
        U k (u k) (x (pairRightIdx k)) (y (pairRightIdx k)) := by
  unfold reflectionSiteUnitary productOperator
  simp only [Matrix.of_apply]
  let P := (Finset.univ : Finset (Fin (2 * n)))
  have hsplit : (∏ i ∈ P, U (pairOfIdx i) (u (pairOfIdx i)) (x i) (y i)) =
      (∏ i ∈ P.filter (fun i : Fin (2 * n) => i.1 < n),
        U (pairOfIdx i) (u (pairOfIdx i)) (x i) (y i)) *
      (∏ i ∈ P.filter (fun i : Fin (2 * n) => ¬(i.1 < n)),
        U (pairOfIdx i) (u (pairOfIdx i)) (x i) (y i)) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun i : Fin (2 * n) => i.1 < n) _).symm
  rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_bij (fun (i : Fin (2 * n)) (hi : i ∈ P.filter fun i => i.1 < n) =>
        ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun k _ => ⟨pairLeftIdx k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, by ext; rfl⟩)
      ?_
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    have hp : pairOfIdx i = ⟨i.1, hlt⟩ := by apply Fin.ext; simp [pairOfIdx, hlt]
    have hl : pairLeftIdx ⟨i.1, hlt⟩ = i := by apply Fin.ext; rfl
    rw [hp, hl]
  · refine Finset.prod_bij (fun (i : Fin (2 * n)) (hi : i ∈ P.filter fun i => ¬(i.1 < n)) =>
        ⟨2 * n - 1 - i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : 2 * n - 1 - i₁.1 = 2 * n - 1 - i₂.1 := Fin.mk.inj h
        have hi1 := i₁.isLt; have hi2 := i₂.isLt
        exact Fin.ext (by omega))
      (fun k _ => ⟨pairRightIdx k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp [pairRightIdx]; have := k.isLt; omega⟩,
        by apply Fin.ext; dsimp [pairRightIdx]; have := k.isLt; omega⟩)
      ?_
    intro i hi
    have hge := (Finset.mem_filter.mp hi).2
    have hp : pairOfIdx i = ⟨2 * n - 1 - i.1, by omega⟩ := by
      apply Fin.ext; simp [pairOfIdx, hge]
    have hr : pairRightIdx ⟨2 * n - 1 - i.1, by omega⟩ = i := by
      apply Fin.ext; dsimp [pairRightIdx]; have := i.isLt; omega
    rw [hp, hr]

/-- Appendix A.2 operator identity: twirling the diagonal reflection operator `O_R` under
reflection-symmetric independent local unitary 2-designs yields the exact partial reflection
operator `R_I`. -/
theorem reflection_twirl_eq_partialReflectionOp {S : Type} [Fintype S] {n : ℕ}
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k)) :
    (∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) •
      ((reflectionSiteUnitary U u)ᴴ * reflectionDiagOp n * reflectionSiteUnitary U u)) =
      partialReflectionOp n := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, reflectionDiagOp]
  have hsingle (u : Fin n → S) :
      ((reflectionSiteUnitary U u)ᴴ *
        Matrix.diagonal (fun s : Fin (2 * n) → Fin 2 => (reflectionWeight s : ℂ)) *
        reflectionSiteUnitary U u) x y =
      ∏ k : Fin n,
        ((((U k (u k))ᴴ ⊗ₖ (U k (u k))ᴴ) * diagLocalKernelOp 2 * (U k (u k) ⊗ₖ U k (u k)))
          (x (pairLeftIdx k), x (pairRightIdx k))
          (y (pairLeftIdx k), y (pairRightIdx k))) := by
    have hLHS :
        ((reflectionSiteUnitary U u)ᴴ *
          Matrix.diagonal (fun s : Fin (2 * n) → Fin 2 => (reflectionWeight s : ℂ)) *
          reflectionSiteUnitary U u) x y =
        ∑ s : Fin (2 * n) → Fin 2,
          star (reflectionSiteUnitary U u s x) * (reflectionWeight s : ℂ) *
            reflectionSiteUnitary U u s y := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsite (k : Fin n) :
        ((((U k (u k))ᴴ ⊗ₖ (U k (u k))ᴴ) * diagLocalKernelOp 2 * (U k (u k) ⊗ₖ U k (u k)))
          (x (pairLeftIdx k), x (pairRightIdx k))
          (y (pairLeftIdx k), y (pairRightIdx k))) =
        ∑ p : Fin 2 × Fin 2,
          star (U k (u k) p.1 (x (pairLeftIdx k)) * U k (u k) p.2 (x (pairRightIdx k))) *
          symbolScore p.1 p.2 *
          (U k (u k) p.1 (y (pairLeftIdx k)) * U k (u k) p.2 (y (pairRightIdx k))) := by
      have hdiag : diagLocalKernelOp 2 =
          Matrix.diagonal (fun p : Fin 2 × Fin 2 => symbolScore p.1 p.2) := by
        ext ⟨a, b⟩ ⟨c, e⟩
        have h := productTwoCopy_diagLocalKernelOp_entry (I := Unit) (d := 2) (by norm_num)
          (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => e)
        by_cases h1 : a = c ∧ b = e
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [Matrix.diagonal_apply_eq, diagLocalKernelOp, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp [Projector]
            · intro j _ hj; simp [Projector, hj.symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [Projector, hi.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hne : (a, b) ≠ (c, e) := fun heq => h1 (Prod.mk.inj heq)
          rw [Matrix.diagonal_apply_ne _ hne]
          simp only [diagLocalKernelOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.kroneckerMap_apply]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases ha : a = c
          · have hb : b ≠ e := fun hb => h1 ⟨ha, hb⟩
            simp [Projector, hb]
          · simp [Projector, ha]
      rw [hdiag]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        star_mul']
    rw [hLHS]
    simp_rw [hsite]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (pairEquiv n) _ _ fun s => ?_
    rw [reflectionSiteUnitary_pair_entry U u s x, reflectionSiteUnitary_pair_entry U u s y,
      reflectionWeight_complex_eq_prod s, Complex.star_def, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hsingle, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin n) (s : S) =>
    ((μ k).prob s : ℂ) *
      ((((U k s)ᴴ ⊗ₖ (U k s)ᴴ) * diagLocalKernelOp 2 * (U k s ⊗ₖ U k s))
        (x (pairLeftIdx k), x (pairRightIdx k))
        (y (pairLeftIdx k), y (pairRightIdx k))))]
  have htw (k : Fin n) :
      (∑ s : S, ((μ k).prob s : ℂ) *
        ((((U k s)ᴴ ⊗ₖ (U k s)ᴴ) * diagLocalKernelOp 2 * (U k s ⊗ₖ U k s))
          (x (pairLeftIdx k), x (pairRightIdx k))
          (y (pairLeftIdx k), y (pairRightIdx k)))) =
      swapOp (Fin 2) (x (pairLeftIdx k), x (pairRightIdx k))
        (y (pairLeftIdx k), y (pairRightIdx k)) := by
    have h := congrArg (fun M => M (x (pairLeftIdx k), x (pairRightIdx k))
        (y (pairLeftIdx k), y (pairRightIdx k)))
      (diagLocalKernelOp_twirl_eq_swap (by norm_num) (μ k) (U k) (h2 k))
    simpa only [backTwirl2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  simp_rw [htw, swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  simp only [partialReflectionOp, Matrix.of_apply]
  by_cases h : reflectBitstring x = y
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun k _ => ?_
    have h1 : x (pairRightIdx k) = y (pairLeftIdx k) := by
      rw [← h]; rfl
    have h2' : x (pairLeftIdx k) = y (pairRightIdx k) := by
      rw [← h]; unfold reflectBitstring reflectIdx pairLeftIdx pairRightIdx
      congr 1; apply Fin.ext; dsimp; have := k.isLt; omega
    simp [h1, h2']
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin n,
        ¬(x (pairRightIdx k) = y (pairLeftIdx k) ∧ x (pairLeftIdx k) = y (pairRightIdx k)) := by
      by_contra hall
      push Not at hall
      apply h
      funext i
      by_cases hi : i.1 < n
      · have hL : pairLeftIdx ⟨i.1, hi⟩ = i := by ext; rfl
        have hR : pairRightIdx ⟨i.1, hi⟩ = reflectIdx i := by ext; rfl
        simpa only [reflectBitstring, hL, hR] using (hall ⟨i.1, hi⟩).1
      · have hL : pairLeftIdx ⟨2 * n - 1 - i.1, by omega⟩ = reflectIdx i := by ext; rfl
        have hR : pairRightIdx ⟨2 * n - 1 - i.1, by omega⟩ = i := by
          ext; simp [pairRightIdx]; omega
        simpa only [reflectBitstring, hL, hR] using (hall ⟨2 * n - 1 - i.1, by omega⟩).2
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

/-- Main Text Eq. (3) (`c001`, algebraic form): for any operator `ρ` on `2n` qubits and any
independent local unitary 2-designs `(μ_k, U_k)` applied symmetrically across reflected pairs,
the one-shot weighted average of computational-basis probabilities equals `Z_R = Tr[ρ R_I]`. -/
theorem partial_reflection_unbiased {S : Type} [Fintype S] {n : ℕ}
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k))
    (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) :
    (∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
      ∑ s : Fin (2 * n) → Fin 2,
        (reflectionWeight s : ℂ) *
          (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ) s s) =
      invariantZR ρ := by
  have htr :
      (∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
        ∑ s : Fin (2 * n) → Fin 2,
          (reflectionWeight s : ℂ) *
            (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ) s s) =
      ((∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) •
        ((reflectionSiteUnitary U u)ᴴ * reflectionDiagOp n * reflectionSiteUnitary U u)) *
        ρ).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact (trace_conj_diag_oneCopy (reflectionSiteUnitary U u) ρ
      (fun s => (reflectionWeight s : ℂ))).symm
  rw [htr, reflection_twirl_eq_partialReflectionOp μ U h2, Matrix.trace_mul_comm]
  rfl

/-- Native-register reflection-symmetric random unitary on `Fin D ≃ (Fin (2 * n) → Fin 2)`. -/
def reflectionRegUnitary {S : Type} {n D : ℕ} (e : Fin D ≃ (Fin (2 * n) → Fin 2))
    (U : Fin n → S → Operator 2) (u : Fin n → S) : Operator D :=
  (reflectionSiteUnitary U u).submatrix e e

theorem reflectionRegUnitary_valid {S : Type} {n D : ℕ} (e : Fin D ≃ (Fin (2 * n) → Fin 2))
    (U : Fin n → S → Operator 2) (hU : ∀ k s, U k s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (u : Fin n → S) :
    reflectionRegUnitary e U u ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  submatrix_unitary e (reflectionSiteUnitary U u)
    (productOperator_unitary _ (fun i => hU (pairOfIdx i) (u (pairOfIdx i)))).1

/-- Main Text Eq. (3) (`c001`, operational Born-law form): sampling one independent local 2-design
unitary per reflected pair and measuring a single copy of `ρ` in the computational basis gives
exact expectation `Re Z_R` for the one-shot weight `2^n (-2)^{-D(s, R(s))/2}`. -/
theorem partial_reflection_born_expect {S : Type} [Fintype S] [DecidableEq S] {n D : ℕ}
    (e : Fin D ≃ (Fin (2 * n) → Fin 2))
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (independentSampleLaw μ).expect (fun u =>
      (rotatedBornLaw (reflectionRegUnitary e U)
        (reflectionRegUnitary_valid e U
          (fun k s => unitary_mem_unitaryGroup (U k s) ((h2 k).1 s))) ρ hρ u).expect
        (fun b => reflectionWeight (e b))) =
      (invariantZR (ρ.submatrix e.symm e.symm)).re := by
  have hC :
      (((independentSampleLaw μ).expect (fun u =>
        (rotatedBornLaw (reflectionRegUnitary e U)
          (reflectionRegUnitary_valid e U
            (fun k s => unitary_mem_unitaryGroup (U k s) ((h2 k).1 s))) ρ hρ u).expect
          (fun b => reflectionWeight (e b))) : ℝ) : ℂ) =
      invariantZR (ρ.submatrix e.symm e.symm) := by
    rw [← partial_reflection_unbiased μ U h2 (ρ.submatrix e.symm e.symm)]
    unfold FinDist.expect
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, independentSampleLaw, Complex.ofReal_prod]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [rotatedBornLaw_prob_eq_diag, reflectionRegUnitary, submatrix_rotated_diag]
    ring
  exact congrArg Complex.re hC

/-- Concrete, assumption-free 24-element single-qubit Clifford instantiation of Eq. (3) (`c001`). -/
theorem clifford1_partial_reflection_born_expect {n D : ℕ} (e : Fin D ≃ (Fin (2 * n) → Fin 2))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (independentSampleLaw (fun _ : Fin n => clifford1Dist)).expect (fun u =>
      (rotatedBornLaw (reflectionRegUnitary e (fun _ => clifford1Op))
        (reflectionRegUnitary_valid e (fun _ => clifford1Op)
          (fun _ g => unitary_mem_unitaryGroup (clifford1Op g) (clifford1Op_unitary g))) ρ hρ u).expect
        (fun b => reflectionWeight (e b))) =
      (invariantZR (ρ.submatrix e.symm e.symm)).re :=
  partial_reflection_born_expect e (fun _ => clifford1Dist) (fun _ => clifford1Op)
    (fun _ => clifford1_isUnitary2Design) ρ hρ

/-! ## Section 2: Half-System Marginalization, Reduced-State Purity Eq. (4), and Normalizations (`c002`) -/

/-- Split a `2n`-qubit computational-basis string into its left half `I₁ = {0..n-1}` and right half
`I₂ = {n..2n-1}`. -/
def halfEquiv (n : ℕ) :
    (Fin (2 * n) → Fin 2) ≃ (Fin n → Fin 2) × (Fin n → Fin 2) where
  toFun s := (fun k => s ⟨k.1, by omega⟩, fun k => s ⟨n + k.1, by omega⟩)
  invFun p i := if h : i.1 < n then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - n, by omega⟩
  left_inv s := by
    funext i
    by_cases h : i.1 < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; have := i.isLt; omega
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp [k.isLt]
    · have hklt := k.isLt
      have hnot : ¬(n + k.1 < n) := by omega
      dsimp only
      rw [dite_eq_right hnot]
      congr 1; apply Fin.ext; dsimp; omega

/-- Reduced density matrix `ρ_{I₁} = Tr_{I₂}(ρ_I)` on the left `n`-qubit half `I₁`. -/
def reducedLeft {n : ℕ} (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∑ c : Fin n → Fin 2, ρ ((halfEquiv n).symm (a, c)) ((halfEquiv n).symm (b, c))

/-- Reduced density matrix `ρ_{I₂} = Tr_{I₁}(ρ_I)` on the right `n`-qubit half `I₂`. -/
def reducedRight {n : ℕ} (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∑ c : Fin n → Fin 2, ρ ((halfEquiv n).symm (c, a)) ((halfEquiv n).symm (c, b))

/-- General marginalization of a product-unitary Born probability onto the left half `H₁` traces
out `H₂` whenever the right-half factor `V` is unitary. -/
theorem marginal_left_born_eq {H₁ H₂ : Type} [Fintype H₁] [Fintype H₂] [DecidableEq H₂]
    (U : Matrix H₁ H₁ ℂ) (V : Matrix H₂ H₂ ℂ) (hV : Vᴴ * V = 1)
    (ρ : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) (s₁ : H₁) :
    (∑ s₂ : H₂, ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) (s₁, s₂) (s₁, s₂)) =
      (U * (Matrix.of fun a b => ∑ c : H₂, ρ (a, c) (b, c)) * Uᴴ) s₁ s₁ := by
  have h1 (s₂ : H₂) :
      ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) (s₁, s₂) (s₁, s₂) =
        ∑ p : (H₁ × H₂) × (H₁ × H₂),
          U s₁ p.1.1 * star (U s₁ p.2.1) * ρ p.1 p.2 * (star (V s₂ p.2.2) * V s₂ p.1.2) := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, star_mul']
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨x, y⟩ => ?_
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hpull (p : (H₁ × H₂) × (H₁ × H₂)) :
      (∑ s₂ : H₂,
        U s₁ p.1.1 * star (U s₁ p.2.1) * ρ p.1 p.2 * (star (V s₂ p.2.2) * V s₂ p.1.2)) =
      U s₁ p.1.1 * star (U s₁ p.2.1) * ρ p.1 p.2 * (if p.2.2 = p.1.2 then 1 else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    have h := congrArg (fun M : Matrix H₂ H₂ ℂ => M p.2.2 p.1.2) hV
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hpull]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcollapse :
      (∑ a : H₁, ∑ c : H₂, ∑ b : H₁, ∑ c' : H₂,
        U s₁ a * star (U s₁ b) * ρ (a, c) (b, c') * (if c' = c then 1 else 0)) =
      ∑ a : H₁, ∑ b : H₁, ∑ c : H₂, U s₁ a * ρ (a, c) (b, c) * star (U s₁ b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hcollapse]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- General marginalization of a product-unitary Born probability onto the right half `H₂` traces
out `H₁` whenever the left-half factor `U` is unitary. -/
theorem marginal_right_born_eq {H₁ H₂ : Type} [Fintype H₁] [Fintype H₂] [DecidableEq H₁]
    (U : Matrix H₁ H₁ ℂ) (hU : Uᴴ * U = 1) (V : Matrix H₂ H₂ ℂ)
    (ρ : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) (s₂ : H₂) :
    (∑ s₁ : H₁, ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) (s₁, s₂) (s₁, s₂)) =
      (V * (Matrix.of fun a b => ∑ c : H₁, ρ (c, a) (c, b)) * Vᴴ) s₂ s₂ := by
  let sw : H₁ × H₂ ≃ H₂ × H₁ := Equiv.prodComm H₁ H₂
  let ρ' : Matrix (H₂ × H₁) (H₂ × H₁) ℂ := ρ.submatrix sw.symm sw.symm
  have h := marginal_left_born_eq V U hU ρ' s₂
  have hLHS : (∑ s₁ : H₁, ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) (s₁, s₂) (s₁, s₂)) =
      ∑ s₁ : H₁, ((V ⊗ₖ U) * ρ' * (V ⊗ₖ U)ᴴ) (s₂, s₁) (s₂, s₁) := by
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    have hUV : (V ⊗ₖ U) = (U ⊗ₖ V).submatrix sw.symm sw.symm := by
      ext ⟨a₂, a₁⟩ ⟨b₂, b₁⟩; simp [sw, Matrix.kroneckerMap_apply, mul_comm]
    have hUVh : (V ⊗ₖ U)ᴴ = (U ⊗ₖ V)ᴴ.submatrix sw.symm sw.symm := by
      ext ⟨a₂, a₁⟩ ⟨b₂, b₁⟩; simp [sw, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, mul_comm]
    have hsub : (V ⊗ₖ U) * ρ' * (V ⊗ₖ U)ᴴ =
        ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ).submatrix sw.symm sw.symm := by
      rw [hUVh, hUV]
      dsimp only [ρ']
      rw [Matrix.submatrix_mul _ _ sw.symm sw.symm sw.symm sw.symm.bijective,
        Matrix.submatrix_mul _ _ sw.symm sw.symm sw.symm sw.symm.bijective]
    rw [hsub]
    rfl
  rw [hLHS, h]
  rfl

/-- Splitting `reflectionSiteUnitary` along `halfEquiv n` reveals independent local unitaries
`U k (u k)` on `I₁` and the reversed independent unitaries `U (n-1-k) (u (n-1-k))` on `I₂`. -/
theorem reflectionSiteUnitary_halfEquiv {S : Type} {n : ℕ}
    (U : Fin n → S → Operator 2) (u : Fin n → S) :
    (reflectionSiteUnitary U u).submatrix (halfEquiv n).symm (halfEquiv n).symm =
      productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
      productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.submatrix_apply, reflectionSiteUnitary, productOperator, Matrix.of_apply,
    Matrix.kroneckerMap_apply]
  let P := (Finset.univ : Finset (Fin (2 * n)))
  have hsplit := (Finset.prod_filter_mul_prod_filter_not P
    (fun i : Fin (2 * n) => i.1 < n)
    (fun i => U (pairOfIdx i) (u (pairOfIdx i))
      ((halfEquiv n).symm (a₁, a₂) i) ((halfEquiv n).symm (b₁, b₂) i))).symm
  rw [hsplit]
  congr 1
  · refine Finset.prod_bij (fun (i : Fin (2 * n)) (hi : i ∈ P.filter fun i => i.1 < n) =>
        ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, by ext; rfl⟩)
      ?_
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    have hp : pairOfIdx i = ⟨i.1, hlt⟩ := by apply Fin.ext; simp [pairOfIdx, hlt]
    have ha : (halfEquiv n).symm (a₁, a₂) i = a₁ ⟨i.1, hlt⟩ := by
      change (if h : i.1 < n then a₁ ⟨i.1, h⟩ else a₂ ⟨i.1 - n, by omega⟩) = a₁ ⟨i.1, hlt⟩
      rw [dite_eq_left hlt]
    have hb : (halfEquiv n).symm (b₁, b₂) i = b₁ ⟨i.1, hlt⟩ := by
      change (if h : i.1 < n then b₁ ⟨i.1, h⟩ else b₂ ⟨i.1 - n, by omega⟩) = b₁ ⟨i.1, hlt⟩
      rw [dite_eq_left hlt]
    rw [hp, ha, hb]
  · refine Finset.prod_bij (fun (i : Fin (2 * n)) (hi : i ∈ P.filter fun i => ¬(i.1 < n)) =>
        ⟨i.1 - n, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - n = i₂.1 - n := Fin.mk.inj h
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨n + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by apply Fin.ext; dsimp; omega⟩)
      ?_
    intro i hi
    have hge := (Finset.mem_filter.mp hi).2
    have hilt := i.isLt
    have hp : pairOfIdx i = ⟨n - 1 - (i.1 - n), by omega⟩ := by
      apply Fin.ext; dsimp [pairOfIdx]; rw [dite_eq_right hge]; dsimp; omega
    have ha : (halfEquiv n).symm (a₁, a₂) i = a₂ ⟨i.1 - n, by omega⟩ := by
      change (if h : i.1 < n then a₁ ⟨i.1, h⟩ else a₂ ⟨i.1 - n, by omega⟩) = a₂ ⟨i.1 - n, by omega⟩
      rw [dite_eq_right hge]
    have hb : (halfEquiv n).symm (b₁, b₂) i = b₂ ⟨i.1 - n, by omega⟩ := by
      change (if h : i.1 < n then b₁ ⟨i.1, h⟩ else b₂ ⟨i.1 - n, by omega⟩) = b₂ ⟨i.1 - n, by omega⟩
      rw [dite_eq_right hge]
    rw [hp, ha, hb]

/-- Submatrix transport of `reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ` along
`halfEquiv n`. -/
private theorem reflection_conj_submatrix_halfEquiv {S : Type} {n : ℕ}
    (U : Fin n → S → Operator 2)
    (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) (u : Fin n → S) :
    (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ).submatrix
        (halfEquiv n).symm (halfEquiv n).symm =
      (productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
        productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩))) *
      ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm *
      (productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
        productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)))ᴴ := by
  have hsub := reflectionSiteUnitary_halfEquiv U u
  have hsubh : (reflectionSiteUnitary U u)ᴴ.submatrix (halfEquiv n).symm (halfEquiv n).symm =
      (productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
        productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)))ᴴ := by
    rw [← hsub]; ext x y; simp [Matrix.conjTranspose_apply]
  rw [Matrix.submatrix_mul _ _ (halfEquiv n).symm (halfEquiv n).symm (halfEquiv n).symm
      (halfEquiv n).symm.bijective,
    Matrix.submatrix_mul _ _ (halfEquiv n).symm (halfEquiv n).symm (halfEquiv n).symm
      (halfEquiv n).symm.bijective, hsub, hsubh]

/-- Marginalizing the reflection-protocol Born probabilities to the left half `I₁` yields the exact
reduced Born probabilities on `ρ_{I₁}` with independent local unitaries `U k (u k)` (p. 3, `c002`). -/
theorem reflection_marginal_I1_prob {S : Type} {n : ℕ}
    (U : Fin n → S → Operator 2) (hU : ∀ k s, U k s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ)
    (u : Fin n → S) (s₁ : Fin n → Fin 2) :
    (∑ s₂ : Fin n → Fin 2,
      (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
        ((halfEquiv n).symm (s₁, s₂)) ((halfEquiv n).symm (s₁, s₂))) =
      (productOperator (fun k => U k (u k)) * reducedLeft ρ *
        (productOperator (fun k => U k (u k)))ᴴ) s₁ s₁ := by
  have hconj := reflection_conj_submatrix_halfEquiv U ρ u
  have hV₂ := (productOperator_unitary
    (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩))
    (fun k => hU ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩))).2
  have hLHS :
      (∑ s₂ : Fin n → Fin 2,
        (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
          ((halfEquiv n).symm (s₁, s₂)) ((halfEquiv n).symm (s₁, s₂))) =
      ∑ s₂ : Fin n → Fin 2,
        ((productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
          productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩))) *
          ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm *
          (productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
            productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)))ᴴ)
          (s₁, s₂) (s₁, s₂) := by
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    simpa only [Matrix.submatrix_apply] using congrArg (fun M => M (s₁, s₂) (s₁, s₂)) hconj
  have hred :
      (Matrix.of fun a b => ∑ c : Fin n → Fin 2,
        (ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm) (a, c) (b, c)) = reducedLeft ρ := by
    ext a b; rfl
  rw [hLHS, marginal_left_born_eq _ _ hV₂ (ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm) s₁, hred]

/-- Marginalizing the reflection-protocol Born probabilities to the right half `I₂` yields the exact
reduced Born probabilities on `ρ_{I₂}` with independent local unitaries in reversed order (p. 3, `c002`). -/
theorem reflection_marginal_I2_prob {S : Type} {n : ℕ}
    (U : Fin n → S → Operator 2) (hU : ∀ k s, U k s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ)
    (u : Fin n → S) (s₂ : Fin n → Fin 2) :
    (∑ s₁ : Fin n → Fin 2,
      (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
        ((halfEquiv n).symm (s₁, s₂)) ((halfEquiv n).symm (s₁, s₂))) =
      (productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)) *
        reducedRight ρ *
        (productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)))ᴴ)
        s₂ s₂ := by
  have hconj := reflection_conj_submatrix_halfEquiv U ρ u
  have hV₁ :
      (productOperator (fun k : Fin n => U k (u k)))ᴴ *
        productOperator (fun k : Fin n => U k (u k)) = 1 :=
    (productOperator_unitary _ (fun k => hU k (u k))).2
  have hLHS :
      (∑ s₁ : Fin n → Fin 2,
        (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
          ((halfEquiv n).symm (s₁, s₂)) ((halfEquiv n).symm (s₁, s₂))) =
      ∑ s₁ : Fin n → Fin 2,
        ((productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
          productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩))) *
          ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm *
          (productOperator (fun k : Fin n => U k (u k)) ⊗ₖ
            productOperator (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)))ᴴ)
          (s₁, s₂) (s₁, s₂) := by
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    simpa only [Matrix.submatrix_apply] using congrArg (fun M => M (s₁, s₂) (s₁, s₂)) hconj
  have hred :
      (Matrix.of fun a b => ∑ c : Fin n → Fin 2,
        (ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm) (c, a) (c, b)) = reducedRight ρ := by
    ext a b; rfl
  rw [hLHS, marginal_right_born_eq _ hV₁ _ (ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm) s₂, hred]

/-- General `n`-qubit local 2-design purity identity (Eq. (4), complex trace form): for any
`n`-qubit operator `σ` and independent local unitary 2-designs `(μ, U)`,
`∑_u μ(u) ∑_{s, s'} 2^n (-2)^{-D(s, s')} P_u(s) P_u(s') = Tr(σ²)`. -/
theorem local_qubit_purity_trace {S : Type} [Fintype S] {n : ℕ}
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k))
    (σ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
      ∑ s : Fin n → Fin 2, ∑ s' : Fin n → Fin 2,
        ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s s' : ℤ))) *
          (productOperator (fun k => U k (u k)) * σ * (productOperator (fun k => U k (u k)))ᴴ) s s *
          (productOperator (fun k => U k (u k)) * σ * (productOperator (fun k => U k (u k)))ᴴ) s' s') =
      (σ * σ).trace := by
  have hD_eq (s s' : Fin n → Fin 2) :
      productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2) (s, s') (s, s') =
        (2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s s' : ℤ)) := by
    rw [productTwoCopy_diagLocalKernelOp_entry (d := 2) (by norm_num)]
    simp only [and_self, ↓reduceIte, Fintype.card_fin, Nat.cast_ofNat]
  have hD_ne (p q : (Fin n → Fin 2) × (Fin n → Fin 2)) (hpq : p ≠ q) :
      productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2) p q = 0 := by
    rcases p with ⟨x₁, x₂⟩; rcases q with ⟨y₁, y₂⟩
    rw [productTwoCopy_diagLocalKernelOp_entry (d := 2) (by norm_num)]
    have hnot : ¬(x₁ = y₁ ∧ x₂ = y₂) := fun ⟨h1, h2⟩ => hpq (Prod.ext h1 h2)
    rw [ite_eq_right hnot]
  have htr :
      (∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
        ∑ s : Fin n → Fin 2, ∑ s' : Fin n → Fin 2,
          ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s s' : ℤ))) *
            (productOperator (fun k => U k (u k)) * σ * (productOperator (fun k => U k (u k)))ᴴ) s s *
            (productOperator (fun k => U k (u k)) * σ * (productOperator (fun k => U k (u k)))ᴴ) s' s') =
      (localTwirl2 μ U (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2)) * (σ ⊗ₖ σ)).trace := by
    unfold localTwirl2
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hV : productOperator (fun k => (U k (u k))ᴴ) = (productOperator (fun k => U k (u k)))ᴴ :=
      (productOperator_conjTranspose _).symm
    rw [hV]
    exact (trace_conj_diag_twoCopy _ _ σ σ _ _ hD_eq hD_ne).symm
  rw [htr, localDiagKernelOp_twirl_eq_swap (by norm_num) μ U h2]
  -- Tr(swapOp * (σ ⊗ σ)) = Tr(σ * σ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply,
    Matrix.kroneckerMap_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Main Text Eq. (4) for the left half `I₁` (`c002`): using the SAME reflection-protocol records
marginalized onto `I₁`, the conditional product of two fresh same-setting outcomes weighted by
`2^n (-2)^{-D(s₁, s₁')}` averages to `Tr(ρ_{I₁}²)`. -/
theorem reflection_marginal_I1_purity {S : Type} [Fintype S] {n : ℕ}
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k))
    (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) :
    (∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
      ∑ s₁ : Fin n → Fin 2, ∑ s₁' : Fin n → Fin 2,
        ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s₁ s₁' : ℤ))) *
          (∑ s₂ : Fin n → Fin 2,
            (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
              ((halfEquiv n).symm (s₁, s₂)) ((halfEquiv n).symm (s₁, s₂))) *
          (∑ s₂' : Fin n → Fin 2,
            (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
              ((halfEquiv n).symm (s₁', s₂')) ((halfEquiv n).symm (s₁', s₂')))) =
      (reducedLeft ρ * reducedLeft ρ).trace := by
  have hU : ∀ k s, U k s ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k s => unitary_mem_unitaryGroup (U k s) ((h2 k).1 s)
  simp_rw [reflection_marginal_I1_prob U hU ρ]
  exact local_qubit_purity_trace μ U h2 (reducedLeft ρ)

/-- Main Text Eq. (4) for the right half `I₂` (`c002`): using the SAME reflection-protocol records
marginalized onto `I₂`, the conditional product of two fresh same-setting outcomes weighted by
`2^n (-2)^{-D(s₂, s₂')}` averages to `Tr(ρ_{I₂}²)`. -/
theorem reflection_marginal_I2_purity {S : Type} [Fintype S] {n : ℕ}
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k))
    (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) :
    (∑ u : Fin n → S, (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
      ∑ s₂ : Fin n → Fin 2, ∑ s₂' : Fin n → Fin 2,
        ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s₂ s₂' : ℤ))) *
          (∑ s₁ : Fin n → Fin 2,
            (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
              ((halfEquiv n).symm (s₁, s₂)) ((halfEquiv n).symm (s₁, s₂))) *
          (∑ s₁' : Fin n → Fin 2,
            (reflectionSiteUnitary U u * ρ * (reflectionSiteUnitary U u)ᴴ)
              ((halfEquiv n).symm (s₁', s₂')) ((halfEquiv n).symm (s₁', s₂')))) =
      (reducedRight ρ * reducedRight ρ).trace := by
  have hU : ∀ k s, U k s ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k s => unitary_mem_unitaryGroup (U k s) ((h2 k).1 s)
  simp_rw [reflection_marginal_I2_prob U hU ρ]
  let rev : Fin n ≃ Fin n :=
    { toFun := fun k => ⟨n - 1 - k.1, by omega⟩
      invFun := fun k => ⟨n - 1 - k.1, by omega⟩
      left_inv := fun k => by ext; simp; omega
      right_inv := fun k => by ext; simp; omega }
  let reidx : (Fin n → S) ≃ (Fin n → S) := Equiv.arrowCongr rev (Equiv.refl S)
  have hsum := local_qubit_purity_trace (fun k => μ (rev k)) (fun k => U (rev k))
    (fun k => h2 (rev k)) (reducedRight ρ)
  rw [← hsum]
  refine Fintype.sum_equiv reidx _ _ fun u => ?_
  have hprod : (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) =
      ∏ k : Fin n, ((μ (rev k)).prob (reidx u k) : ℂ) := by
    refine Fintype.prod_equiv rev.symm _ _ fun k => ?_
    have hrev : rev.symm (rev.symm k) = k := by ext; dsimp [rev]; omega
    simp only [reidx, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      Equiv.apply_symm_apply, hrev]
  have harg : (fun k : Fin n => U ⟨n - 1 - k.1, by omega⟩ (u ⟨n - 1 - k.1, by omega⟩)) =
      (fun k : Fin n => U (rev k) (reidx u k)) := by
    funext k; rfl
  rw [hprod, harg]

/-- Operational `sharedSettingPair` form of Eq. (4) for the left half `I₁` (`c002`): two fresh
preparations measured under the same reflection-symmetric setting, scored on their `I₁` marginals,
average to `Tr(ρ_{I₁}²)`. -/
theorem reflection_marginal_I1_purity_expect {S : Type} [Fintype S] [DecidableEq S] {n D : ℕ}
    (e : Fin D ≃ (Fin (2 * n) → Fin 2))
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    let law := rotatedBornLaw (reflectionRegUnitary e U)
      (reflectionRegUnitary_valid e U
        (fun k s => unitary_mem_unitaryGroup (U k s) ((h2 k).1 s))) ρ hρ
    (sharedSettingPair (independentSampleLaw μ) law law).expect
      (fun t => (2 : ℝ) ^ n *
        (-(2 : ℝ)) ^ (-(mismatchCount (halfEquiv n (e t.2.1)).1 (halfEquiv n (e t.2.2)).1 : ℤ))) =
      (reducedLeft (ρ.submatrix e.symm e.symm) * reducedLeft (ρ.submatrix e.symm e.symm)).trace.re := by
  intro law
  have hC :
      (((sharedSettingPair (independentSampleLaw μ) law law).expect
        (fun t => (2 : ℝ) ^ n *
          (-(2 : ℝ)) ^ (-(mismatchCount (halfEquiv n (e t.2.1)).1 (halfEquiv n (e t.2.2)).1 : ℤ))) : ℝ) : ℂ) =
      (reducedLeft (ρ.submatrix e.symm e.symm) * reducedLeft (ρ.submatrix e.symm e.symm)).trace := by
    rw [← reflection_marginal_I1_purity μ U h2 (ρ.submatrix e.symm e.symm)]
    unfold FinDist.expect
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [shared_setting_pair_prob, independentSampleLaw, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    have hfactor :
        (∑ b : Fin D, ∑ c : Fin D,
          ((∏ k : Fin n, ((μ k).prob (u k) : ℂ)) * (((law u).prob b : ℂ) * ((law u).prob c : ℂ))) *
            ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount (halfEquiv n (e b)).1 (halfEquiv n (e c)).1 : ℤ)))) =
        (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
          ∑ b : Fin D, ∑ c : Fin D,
            ((law u).prob b : ℂ) * (((law u).prob c : ℂ) *
              ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount (halfEquiv n (e b)).1 (halfEquiv n (e c)).1 : ℤ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hfactor]
    congr 1
    let eH : Fin D ≃ (Fin n → Fin 2) × (Fin n → Fin 2) := e.trans (halfEquiv n)
    have hprob (b : Fin D) :
        ((law u).prob b : ℂ) =
          (reflectionSiteUnitary U u * ρ.submatrix e.symm e.symm * (reflectionSiteUnitary U u)ᴴ)
            (e b) (e b) := by
      rw [rotatedBornLaw_prob_eq_diag, reflectionRegUnitary, submatrix_rotated_diag]
    calc (∑ b : Fin D, ∑ c : Fin D,
            ((law u).prob b : ℂ) * (((law u).prob c : ℂ) *
              ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount (eH b).1 (eH c).1 : ℤ)))))
        = ∑ p : (Fin n → Fin 2) × (Fin n → Fin 2), ∑ q : (Fin n → Fin 2) × (Fin n → Fin 2),
            ((law u).prob (eH.symm p) : ℂ) * (((law u).prob (eH.symm q) : ℂ) *
              ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount p.1 q.1 : ℤ)))) := by
          refine Fintype.sum_equiv eH _ _ fun b => ?_
          refine Fintype.sum_equiv eH _ _ fun c => ?_
          simp
      _ = ∑ s₁ : Fin n → Fin 2, ∑ s₁' : Fin n → Fin 2,
            ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s₁ s₁' : ℤ))) *
              (∑ s₂ : Fin n → Fin 2, ((law u).prob (eH.symm (s₁, s₂)) : ℂ)) *
              (∑ s₂' : Fin n → Fin 2, ((law u).prob (eH.symm (s₁', s₂')) : ℂ)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁' _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₂' _ => ?_
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₁' _ => ?_
          simp_rw [hprob]
          have hsymm (p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
              e (eH.symm p) = (halfEquiv n).symm p := by
            simp [eH]
          simp_rw [hsymm]
  exact congrArg Complex.re hC

/-- Operational `sharedSettingPair` form of Eq. (4) for the right half `I₂` (`c002`). -/
theorem reflection_marginal_I2_purity_expect {S : Type} [Fintype S] [DecidableEq S] {n D : ℕ}
    (e : Fin D ≃ (Fin (2 * n) → Fin 2))
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator 2)
    (h2 : ∀ k, IsUnitary2Design (μ k) (U k))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    let law := rotatedBornLaw (reflectionRegUnitary e U)
      (reflectionRegUnitary_valid e U
        (fun k s => unitary_mem_unitaryGroup (U k s) ((h2 k).1 s))) ρ hρ
    (sharedSettingPair (independentSampleLaw μ) law law).expect
      (fun t => (2 : ℝ) ^ n *
        (-(2 : ℝ)) ^ (-(mismatchCount (halfEquiv n (e t.2.1)).2 (halfEquiv n (e t.2.2)).2 : ℤ))) =
      (reducedRight (ρ.submatrix e.symm e.symm) * reducedRight (ρ.submatrix e.symm e.symm)).trace.re := by
  intro law
  have hC :
      (((sharedSettingPair (independentSampleLaw μ) law law).expect
        (fun t => (2 : ℝ) ^ n *
          (-(2 : ℝ)) ^ (-(mismatchCount (halfEquiv n (e t.2.1)).2 (halfEquiv n (e t.2.2)).2 : ℤ))) : ℝ) : ℂ) =
      (reducedRight (ρ.submatrix e.symm e.symm) * reducedRight (ρ.submatrix e.symm e.symm)).trace := by
    rw [← reflection_marginal_I2_purity μ U h2 (ρ.submatrix e.symm e.symm)]
    unfold FinDist.expect
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [shared_setting_pair_prob, independentSampleLaw, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    have hfactor :
        (∑ b : Fin D, ∑ c : Fin D,
          ((∏ k : Fin n, ((μ k).prob (u k) : ℂ)) * (((law u).prob b : ℂ) * ((law u).prob c : ℂ))) *
            ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount (halfEquiv n (e b)).2 (halfEquiv n (e c)).2 : ℤ)))) =
        (∏ k : Fin n, ((μ k).prob (u k) : ℂ)) *
          ∑ b : Fin D, ∑ c : Fin D,
            ((law u).prob b : ℂ) * (((law u).prob c : ℂ) *
              ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount (halfEquiv n (e b)).2 (halfEquiv n (e c)).2 : ℤ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hfactor]
    congr 1
    let eH : Fin D ≃ (Fin n → Fin 2) × (Fin n → Fin 2) := e.trans (halfEquiv n)
    have hprob (b : Fin D) :
        ((law u).prob b : ℂ) =
          (reflectionSiteUnitary U u * ρ.submatrix e.symm e.symm * (reflectionSiteUnitary U u)ᴴ)
            (e b) (e b) := by
      rw [rotatedBornLaw_prob_eq_diag, reflectionRegUnitary, submatrix_rotated_diag]
    calc (∑ b : Fin D, ∑ c : Fin D,
            ((law u).prob b : ℂ) * (((law u).prob c : ℂ) *
              ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount (eH b).2 (eH c).2 : ℤ)))))
        = ∑ p : (Fin n → Fin 2) × (Fin n → Fin 2), ∑ q : (Fin n → Fin 2) × (Fin n → Fin 2),
            ((law u).prob (eH.symm p) : ℂ) * (((law u).prob (eH.symm q) : ℂ) *
              ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount p.2 q.2 : ℤ)))) := by
          refine Fintype.sum_equiv eH _ _ fun b => ?_
          refine Fintype.sum_equiv eH _ _ fun c => ?_
          simp
      _ = ∑ s₂ : Fin n → Fin 2, ∑ s₂' : Fin n → Fin 2,
            ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s₂ s₂' : ℤ))) *
              (∑ s₁ : Fin n → Fin 2, ((law u).prob (eH.symm (s₁, s₂)) : ℂ)) *
              (∑ s₁' : Fin n → Fin 2, ((law u).prob (eH.symm (s₁', s₂')) : ℂ)) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₂ _ => ?_
          simp_rw [Fintype.sum_prod_type]
          conv_lhs =>
            arg 2; ext s₁
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₂' _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₁' _ => ?_
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₂' _ => ?_
          simp_rw [hprob]
          have hsymm (p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
              e (eH.symm p) = (halfEquiv n).symm p := by
            simp [eH]
          simp_rw [hsymm]
  exact congrArg Complex.re hC

/-- Arithmetic mean of the two half-system purities `[Tr(ρ_{I₁}²) + Tr(ρ_{I₂}²)] / 2` used in the
normalizations of both `Z̃_R` and `Z̃_T` (pp. 2–3, `c002`). -/
def meanHalfPurity {n : ℕ} (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) : ℝ :=
  ((reducedLeft ρ * reducedLeft ρ).trace.re + (reducedRight ρ * reducedRight ρ).trace.re) / 2

/-- Normalized partial-reflection invariant `Z̃_R = Z_R / ([Tr(ρ_{I₁}²) + Tr(ρ_{I₂}²)] / 2)^{1/2}`
(p. 2, `c002`). -/
def normalizedZR {n : ℕ} (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) : ℝ :=
  (invariantZR ρ).re / (meanHalfPurity ρ) ^ (1 / 2 : ℝ)

theorem normalizedZR_eq_div_sqrt {n : ℕ}
    (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) :
    normalizedZR ρ = (invariantZR ρ).re / Real.sqrt (meanHalfPurity ρ) := by
  unfold normalizedZR
  rw [Real.sqrt_eq_rpow]

/-! ## Section 3: Partial Time-Reversal Invariant `Z_T` (`c003`, Eqs. (5)–(6), App. A.3 Eqs. (A6)–(A8)) -/

/-- `n`-qubit Pauli-`Y` tensor operator `u_T = ⊗_{i ∈ I₁} σ_i^y` (p. 3). -/
def uT (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  productOperator (fun _ : Fin n => pauliY)

theorem uT_herm (n : ℕ) : (uT n)ᴴ = uT n := by
  unfold uT
  rw [productOperator_conjTranspose]
  simp only [pauliY_herm]

theorem uT_sq (n : ℕ) : uT n * uT n = 1 := by
  unfold uT
  rw [productOperator_mul]
  simp only [pauliY_sq, productOperator_one]

/-- Transpose of `u_T = ⊗_{i=1}^n σ_y` picks up the global sign `(-1)^n`. -/
theorem uT_transpose (n : ℕ) : (uT n)ᵀ = ((-1 : ℂ) ^ n) • uT n := by
  unfold uT
  rw [productOperator_transpose]
  ext x y
  simp only [productOperator, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pauliY_transpose,
    Matrix.neg_apply]
  have hneg (k : Fin n) : -pauliY (x k) (y k) = (-1 : ℂ) * pauliY (x k) (y k) := by ring
  simp_rw [hneg]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Key sign-cancellation identity behind Appendix A.3 Eq. (A8):
`((u_T ⊗ 1) ρ (u_T† ⊗ 1))^{T₁} = (u_T ⊗ 1) ρ^{T₁} (u_T† ⊗ 1)` for every `n`, since the two
`(-1)^n` factors from `u_Tᵀ = (-1)^n u_T` multiply to `1`. -/
theorem partialTransposeI1_conj_uT {n : ℕ} {H₂ : Type} [Fintype H₂] [DecidableEq H₂]
    (ρ : Matrix ((Fin n → Fin 2) × H₂) ((Fin n → Fin 2) × H₂) ℂ) :
    partialTransposeI1 ((uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ)) * ρ * (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ))ᴴ) =
      (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ)) * partialTransposeI1 ρ * (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ))ᴴ := by
  have h1 : (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ))ᴴ = uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hH : star (uT n b₁ a₁) = uT n a₁ b₁ := by
      simpa only [Matrix.conjTranspose_apply] using congrArg (fun M => M a₁ b₁) (uT_herm n)
    rw [star_mul', hH]
    by_cases h : b₂ = a₂
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [h1]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [partialTransposeI1, Matrix.of_apply, Matrix.mul_apply]
  have hL :
      (∑ x : (Fin n → Fin 2) × H₂,
        (∑ y : (Fin n → Fin 2) × H₂,
          (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ)) (b₁, a₂) y * ρ y x) *
        (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ)) x (a₁, b₂)) =
      ∑ x₁ : Fin n → Fin 2, ∑ y₁ : Fin n → Fin 2,
        uT n b₁ y₁ * ρ (y₁, a₂) (x₁, b₂) * uT n x₁ a₁ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single b₂]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_eq_single a₂]
      · simp
      · intro y₂ _ hy₂; simp [Ne.symm hy₂]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x₂ _ hx₂; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx₂]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR :
      (∑ x : (Fin n → Fin 2) × H₂,
        (∑ y : (Fin n → Fin 2) × H₂,
          (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ)) (a₁, a₂) y * ρ (x.1, y.2) (y.1, x.2)) *
        (uT n ⊗ₖ (1 : Matrix H₂ H₂ ℂ)) x (b₁, b₂)) =
      ∑ x₁ : Fin n → Fin 2, ∑ y₁ : Fin n → Fin 2,
        uT n a₁ y₁ * ρ (x₁, a₂) (y₁, b₂) * uT n x₁ b₁ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single b₂]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_eq_single a₂]
      · simp
      · intro y₂ _ hy₂; simp [Ne.symm hy₂]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x₂ _ hx₂; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx₂]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
  have ht1 : uT n b₁ x₁ = (-1 : ℂ) ^ n * uT n x₁ b₁ := by
    simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M => M x₁ b₁) (uT_transpose n)
  have ht2 : uT n y₁ a₁ = (-1 : ℂ) ^ n * uT n a₁ y₁ := by
    simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M => M a₁ y₁) (uT_transpose n)
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [ht1, ht2]
  calc (-1 : ℂ) ^ n * uT n x₁ b₁ * ρ (x₁, a₂) (y₁, b₂) * ((-1 : ℂ) ^ n * uT n a₁ y₁)
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (uT n a₁ y₁ * ρ (x₁, a₂) (y₁, b₂) * uT n x₁ b₁) := by ring
    _ = uT n a₁ y₁ * ρ (x₁, a₂) (y₁, b₂) * uT n x₁ b₁ := by rw [hsq, one_mul]

/-- Partial time-reversal topological invariant `Z_T = Tr[ρ u_T ρ^{T₁} u_T†]` of Eq. (5) (p. 3),
on `I = I₁ × I₂`. -/
def invariantZT {n : ℕ}
    (ρ : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) : ℂ :=
  (ρ * ((uT n ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) * partialTransposeI1 ρ *
    (uT n ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))ᴴ)).trace

/-- Normalized partial time-reversal invariant `Z̃_T = Z_T / ([Tr(ρ_{I₁}²) + Tr(ρ_{I₂}²)] / 2)^{3/2}`
(p. 3, `c002`). -/
def normalizedZT {n : ℕ} (ρ : Matrix (Fin (2 * n) → Fin 2) (Fin (2 * n) → Fin 2) ℂ) : ℝ :=
  (invariantZT (ρ.submatrix (halfEquiv n).symm (halfEquiv n).symm)).re /
    (meanHalfPurity ρ) ^ (3 / 2 : ℝ)

/-- Appendix A.3 Eq. (A8) trace contraction: contracting `𝕋_{H₁} ⊠ 𝕊_{H₂}` against `A ⊗ B` yields
`Tr[A^{T₁} B]`. -/
theorem trace_equalProj_swap_mul_kron {H₁ H₂ : Type} [Fintype H₁] [Fintype H₂]
    [DecidableEq H₁] [DecidableEq H₂]
    (A B : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) :
    (blockTwoCopy
      (Matrix.of fun (x y : H₁ × H₁) => if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0)
      (swapOp H₂) * (A ⊗ₖ B)).trace = (partialTransposeI1 A * B).trace := by
  rw [trace_equalProj_block_eq_swap_partialTranspose (swapOp H₂) A B]
  have hsw : blockTwoCopy (swapOp H₁) (swapOp H₂) = swapOp (H₁ × H₂) := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩
    simp only [blockTwoCopy, swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases h : (y₁ = x₁' ∧ y₂ = x₂') ∧ (x₁ = y₁' ∧ x₂ = y₂')
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simp
    · rw [ite_eq_right h]
      by_cases h1 : y₁ = x₁' ∧ x₁ = y₁'
      · have h2 : ¬(y₂ = x₂' ∧ x₂ = y₂') := fun h2 => h ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [hsw]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Prod.swap_prod_mk, Matrix.kroneckerMap_apply]

/-- Experiment-1 local unitary `U_T^(1) = (⊗_{i ∈ I₁} U_i σ_y) ⊗ (⊗_{j ∈ I₂} U_j)` (p. 3). -/
def timeReversalArm1 {S : Type} {n : ℕ}
    (U₁ U₂ : Fin n → S → Operator 2) (u : (Fin n → S) × (Fin n → S)) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  productOperator (fun i => U₁ i (u.1 i) * pauliY) ⊗ₖ productOperator (fun j => U₂ j (u.2 j))

/-- Experiment-2 local unitary `U_T^(2) = (⊗_{i ∈ I₁} U_i*) ⊗ (⊗_{j ∈ I₂} U_j)` (p. 3). -/
def timeReversalArm2 {S : Type} {n : ℕ}
    (U₁ U₂ : Fin n → S → Operator 2) (u : (Fin n → S) × (Fin n → S)) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  productOperator (fun i => conjugateSetting (U₁ i (u.1 i))) ⊗ₖ
    productOperator (fun j => U₂ j (u.2 j))

/-- Two-outcome Hamming weight on a bipartite `2n`-qubit pair `(s₁, s₂)` vs. `(s₁', s₂')`:
`2^{2n} (-2)^{-(D(s₁, s₁') + D(s₂, s₂'))}` (Eq. (6), p. 3). -/
def bipartiteHammingWeight {n : ℕ}
    (s s' : (Fin n → Fin 2) × (Fin n → Fin 2)) : ℝ :=
  (2 : ℝ) ^ (2 * n) * (-(2 : ℝ)) ^ (-(mismatchCount s.1 s'.1 + mismatchCount s.2 s'.2 : ℤ))

/-- Main Text Eq. (6) & Appendix A.3 Eqs. (A6)–(A8) (`c003`, algebraic form): under independent
local unitary 2-designs on `I₁` and `I₂`, the cross-correlation of Experiment 1 (`U_i σ_y ⊗ U_j`)
and Experiment 2 (`U_i* ⊗ U_j`) weighted by `2^{2n} (-2)^{-D(s, s')}` equals `Z_T = Tr[ρ u_T ρ^{T₁} u_T†]`. -/
theorem partial_timeReversal_unbiased {S : Type} [Fintype S] {n : ℕ}
    (μ₁ μ₂ : Fin n → FinDist S) (U₁ U₂ : Fin n → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h2 : ∀ j, IsUnitary2Design (μ₂ j) (U₂ j))
    (ρ : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    (∑ u : (Fin n → S) × (Fin n → S),
      ((∏ i : Fin n, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ j : Fin n, ((μ₂ j).prob (u.2 j) : ℂ))) *
      ∑ s : (Fin n → Fin 2) × (Fin n → Fin 2), ∑ s' : (Fin n → Fin 2) × (Fin n → Fin 2),
        (bipartiteHammingWeight s s' : ℂ) *
          (timeReversalArm1 U₁ U₂ u * ρ * (timeReversalArm1 U₁ U₂ u)ᴴ) s s *
          (timeReversalArm2 U₁ U₂ u * ρ * (timeReversalArm2 U₁ U₂ u)ᴴ) s' s') =
      invariantZT ρ := by
  let ρtilde := (uT n ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) * ρ *
    (uT n ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))ᴴ
  have harm1 (u : (Fin n → S) × (Fin n → S)) :
      timeReversalArm1 U₁ U₂ u * ρ * (timeReversalArm1 U₁ U₂ u)ᴴ =
        (productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j))) *
        ρtilde *
        (productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j)))ᴴ := by
    have hfac : timeReversalArm1 U₁ U₂ u =
        (productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j))) *
        (uT n ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) := by
      unfold timeReversalArm1 uT
      rw [← Matrix.mul_kronecker_mul, productOperator_mul, Matrix.mul_one]
    rw [hfac, Matrix.conjTranspose_mul]
    simp only [ρtilde, Matrix.mul_assoc]
  simp_rw [harm1]
  have hD_eq (s s' : (Fin n → Fin 2) × (Fin n → Fin 2)) :
      blockTwoCopy
        (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2))
        (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2)) (s, s') (s, s') =
        (bipartiteHammingWeight s s' : ℂ) := by
    rcases s with ⟨x₁, x₂⟩; rcases s' with ⟨y₁, y₂⟩
    simp only [blockTwoCopy, Matrix.of_apply,
      productTwoCopy_diagLocalKernelOp_entry (d := 2) (by norm_num),
      and_self, ↓reduceIte, Fintype.card_fin, Nat.cast_ofNat, bipartiteHammingWeight]
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (-(2 : ℂ)) ≠ 0), two_mul, pow_add]
    ring
  have hD_ne (p q : ((Fin n → Fin 2) × (Fin n → Fin 2)) × ((Fin n → Fin 2) × (Fin n → Fin 2)))
      (hpq : p ≠ q) :
      blockTwoCopy
        (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2))
        (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2)) p q = 0 := by
    rcases p with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩; rcases q with ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩
    simp only [blockTwoCopy, Matrix.of_apply,
      productTwoCopy_diagLocalKernelOp_entry (d := 2) (by norm_num)]
    by_cases h1' : x₁ = x₁' ∧ y₁ = y₁'
    · have h2' : ¬(x₂ = x₂' ∧ y₂ = y₂') := fun h2' =>
        hpq (Prod.ext (Prod.ext h1'.1 h2'.1) (Prod.ext h1'.2 h2'.2))
      rw [ite_eq_right h2', mul_zero]
    · rw [ite_eq_right h1', zero_mul]
  have htr :
      (∑ u : (Fin n → S) × (Fin n → S),
        ((∏ i : Fin n, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ j : Fin n, ((μ₂ j).prob (u.2 j) : ℂ))) *
        ∑ s : (Fin n → Fin 2) × (Fin n → Fin 2), ∑ s' : (Fin n → Fin 2) × (Fin n → Fin 2),
          (bipartiteHammingWeight s s' : ℂ) *
            ((productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j))) *
              ρtilde *
              (productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j)))ᴴ)
              s s *
            (timeReversalArm2 U₁ U₂ u * ρ * (timeReversalArm2 U₁ U₂ u)ᴴ) s' s') =
      ((∑ u : (Fin n → S) × (Fin n → S),
        ((∏ i : Fin n, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ j : Fin n, ((μ₂ j).prob (u.2 j) : ℂ))) •
          (((productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j)))ᴴ ⊗ₖ
            (timeReversalArm2 U₁ U₂ u)ᴴ) *
            blockTwoCopy
              (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2))
              (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2)) *
            ((productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j))) ⊗ₖ
              timeReversalArm2 U₁ U₂ u))) * (ρtilde ⊗ₖ ρ)).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact (trace_conj_diag_twoCopy _ _ ρtilde ρ _ _ hD_eq hD_ne).symm
  rw [htr]
  have htw := blockTwoCopy_twirl_factorizes
    (fun u₁ : Fin n → S => ∏ i : Fin n, ((μ₁ i).prob (u₁ i) : ℂ))
    (fun u₂ : Fin n → S => ∏ j : Fin n, ((μ₂ j).prob (u₂ j) : ℂ))
    (fun u₁ => productOperator (fun i => U₁ i (u₁ i)))
    (fun u₁ => productOperator (fun i => conjugateSetting (U₁ i (u₁ i))))
    (fun u₂ => productOperator (fun j => U₂ j (u₂ j)))
    (fun u₂ => productOperator (fun j => U₂ j (u₂ j)))
    (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2))
    (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2))
  have htw1 :
      (∑ u₁ : Fin n → S, (∏ i : Fin n, ((μ₁ i).prob (u₁ i) : ℂ)) •
        (((productOperator (fun i => U₁ i (u₁ i)))ᴴ ⊗ₖ
          (productOperator (fun i => conjugateSetting (U₁ i (u₁ i))))ᴴ) *
          productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2) *
          (productOperator (fun i => U₁ i (u₁ i)) ⊗ₖ
            productOperator (fun i => conjugateSetting (U₁ i (u₁ i)))))) =
      Matrix.of fun (x y : (Fin n → Fin 2) × (Fin n → Fin 2)) =>
        if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0 := by
    have hml :
        (∑ u₁ : Fin n → S, (∏ i : Fin n, ((μ₁ i).prob (u₁ i) : ℂ)) •
          (((productOperator (fun i => U₁ i (u₁ i)))ᴴ ⊗ₖ
            (productOperator (fun i => conjugateSetting (U₁ i (u₁ i))))ᴴ) *
            productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2) *
            (productOperator (fun i => U₁ i (u₁ i)) ⊗ₖ
              productOperator (fun i => conjugateSetting (U₁ i (u₁ i)))))) =
        mixedLocalTwirl2 μ₁ U₁ (fun i s => conjugateSetting (U₁ i s))
          (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2)) := by
      unfold mixedLocalTwirl2
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [productOperator_conjTranspose, productOperator_conjTranspose]
    rw [hml, mixedLocalTwirl2_tensor_factorizes]
    have hsite (i : Fin n) :
        siteTwoCopyTwirl (μ₁ i) (U₁ i) (fun s => conjugateSetting (U₁ i s)) (diagLocalKernelOp 2) =
          equalSymbolOp 2 :=
      isotropicTwirl_diagLocalKernelOp_eq_equalSymbolOp (by norm_num) (μ₁ i) (U₁ i) (h1 i)
    simp_rw [hsite]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    exact productTwoCopy_equalSymbolOp_entry x₁ x₂ y₁ y₂
  have htw2 :
      (∑ u₂ : Fin n → S, (∏ j : Fin n, ((μ₂ j).prob (u₂ j) : ℂ)) •
        (((productOperator (fun j => U₂ j (u₂ j)))ᴴ ⊗ₖ
          (productOperator (fun j => U₂ j (u₂ j)))ᴴ) *
          productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2) *
          (productOperator (fun j => U₂ j (u₂ j)) ⊗ₖ
            productOperator (fun j => U₂ j (u₂ j))))) =
      swapOp (Fin n → Fin 2) := by
    have hml :
        (∑ u₂ : Fin n → S, (∏ j : Fin n, ((μ₂ j).prob (u₂ j) : ℂ)) •
          (((productOperator (fun j => U₂ j (u₂ j)))ᴴ ⊗ₖ
            (productOperator (fun j => U₂ j (u₂ j)))ᴴ) *
            productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2) *
            (productOperator (fun j => U₂ j (u₂ j)) ⊗ₖ
              productOperator (fun j => U₂ j (u₂ j))))) =
        localTwirl2 μ₂ U₂ (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2)) := by
      unfold localTwirl2
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [productOperator_conjTranspose]
    rw [hml]
    exact localDiagKernelOp_twirl_eq_swap (by norm_num) μ₂ U₂ h2
  change ((∑ uv : (Fin n → S) × (Fin n → S), _ • _) * (ρtilde ⊗ₖ ρ)).trace = _
  rw [show (∑ u : (Fin n → S) × (Fin n → S),
      ((∏ i : Fin n, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ j : Fin n, ((μ₂ j).prob (u.2 j) : ℂ))) •
        (((productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j)))ᴴ ⊗ₖ
          (timeReversalArm2 U₁ U₂ u)ᴴ) *
          blockTwoCopy
            (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2))
            (productTwoCopy (fun _ : Fin n => diagLocalKernelOp 2)) *
          ((productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ productOperator (fun j => U₂ j (u.2 j))) ⊗ₖ
            timeReversalArm2 U₁ U₂ u))) =
      blockTwoCopy
        (Matrix.of fun (x y : (Fin n → Fin 2) × (Fin n → Fin 2)) =>
          if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0)
        (swapOp (Fin n → Fin 2)) by
      rw [← htw1, ← htw2]
      exact htw]
  rw [trace_equalProj_swap_mul_kron ρtilde ρ, partialTransposeI1_conj_uT ρ, Matrix.trace_mul_comm]
  rfl

/-- Operational `sharedSettingPair` Born-law form of Eq. (6) (`c003`). -/
theorem partial_timeReversal_born_expect {S : Type} [Fintype S] [DecidableEq S] {n D : ℕ}
    (e : Fin D ≃ (Fin n → Fin 2) × (Fin n → Fin 2))
    (μ₁ μ₂ : Fin n → FinDist S) (U₁ U₂ : Fin n → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h2 : ∀ j, IsUnitary2Design (μ₂ j) (U₂ j))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    let V1 := fun u => (timeReversalArm1 U₁ U₂ u).submatrix e e
    let V2 := fun u => (timeReversalArm2 U₁ U₂ u).submatrix e e
    have hV1 : ∀ u, V1 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (timeReversalArm1 U₁ U₂ u) ?_
      unfold timeReversalArm1
      have hA : productOperator (fun i => U₁ i (u.1 i) * pauliY) *
          (productOperator (fun i => U₁ i (u.1 i) * pauliY))ᴴ = 1 :=
        (productOperator_unitary _ (fun i =>
          Submonoid.mul_mem _ (unitary_mem_unitaryGroup (U₁ i (u.1 i)) ((h1 i).1 (u.1 i)))
            pauliY_mem_unitaryGroup)).1
      have hB : productOperator (fun j => U₂ j (u.2 j)) *
          (productOperator (fun j => U₂ j (u.2 j)))ᴴ = 1 :=
        (productOperator_unitary _ (fun j =>
          unitary_mem_unitaryGroup (U₂ j (u.2 j)) ((h2 j).1 (u.2 j)))).1
      have hH (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]
    have hV2 : ∀ u, V2 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (timeReversalArm2 U₁ U₂ u) ?_
      unfold timeReversalArm2
      have hA : productOperator (fun i => conjugateSetting (U₁ i (u.1 i))) *
          (productOperator (fun i => conjugateSetting (U₁ i (u.1 i))))ᴴ = 1 :=
        (productOperator_unitary _ (fun i =>
          conjugate_setting_unitary _ (unitary_mem_unitaryGroup (U₁ i (u.1 i)) ((h1 i).1 (u.1 i))))).1
      have hB : productOperator (fun j => U₂ j (u.2 j)) *
          (productOperator (fun j => U₂ j (u.2 j)))ᴴ = 1 :=
        (productOperator_unitary _ (fun j =>
          unitary_mem_unitaryGroup (U₂ j (u.2 j)) ((h2 j).1 (u.2 j)))).1
      have hH (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]
    (sharedSettingPair (prodFinDist (independentSampleLaw μ₁) (independentSampleLaw μ₂))
      (rotatedBornLaw V1 hV1 ρ hρ) (rotatedBornLaw V2 hV2 ρ hρ)).expect
      (fun t => bipartiteHammingWeight (e t.2.1) (e t.2.2)) =
      (invariantZT (ρ.submatrix e.symm e.symm)).re := by
  intro V1 V2 hV1 hV2
  have hC :
      (((sharedSettingPair (prodFinDist (independentSampleLaw μ₁) (independentSampleLaw μ₂))
        (rotatedBornLaw V1 hV1 ρ hρ) (rotatedBornLaw V2 hV2 ρ hρ)).expect
        (fun t => bipartiteHammingWeight (e t.2.1) (e t.2.2)) : ℝ) : ℂ) =
      invariantZT (ρ.submatrix e.symm e.symm) := by
    rw [← partial_timeReversal_unbiased μ₁ μ₂ U₁ U₂ h1 h2 (ρ.submatrix e.symm e.symm)]
    unfold FinDist.expect
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [shared_setting_pair_prob, prodFinDist, independentSampleLaw, Complex.ofReal_mul,
      Complex.ofReal_prod]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun c => ?_
    rw [rotatedBornLaw_prob_eq_diag, rotatedBornLaw_prob_eq_diag]
    dsimp only [V1, V2]
    rw [submatrix_rotated_diag, submatrix_rotated_diag]
    ring
  exact congrArg Complex.re hC

/-- Concrete, assumption-free 24-element single-qubit Clifford instantiation of Eq. (6) (`c003`). -/
theorem clifford1_partial_timeReversal_born_expect {n D : ℕ}
    (e : Fin D ≃ (Fin n → Fin 2) × (Fin n → Fin 2))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    let U₁ : Fin n → Clifford1 → Operator 2 := fun _ => clifford1Op
    let U₂ : Fin n → Clifford1 → Operator 2 := fun _ => clifford1Op
    let V1 := fun u => (timeReversalArm1 U₁ U₂ u).submatrix e e
    let V2 := fun u => (timeReversalArm2 U₁ U₂ u).submatrix e e
    have hV1 : ∀ u, V1 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (timeReversalArm1 U₁ U₂ u) ?_
      unfold timeReversalArm1
      have hA : productOperator (fun i => U₁ i (u.1 i) * pauliY) *
          (productOperator (fun i => U₁ i (u.1 i) * pauliY))ᴴ = 1 :=
        (productOperator_unitary _ (fun i =>
          Submonoid.mul_mem _ (unitary_mem_unitaryGroup (clifford1Op (u.1 i)) (clifford1Op_unitary (u.1 i)))
            pauliY_mem_unitaryGroup)).1
      have hB : productOperator (fun j => U₂ j (u.2 j)) *
          (productOperator (fun j => U₂ j (u.2 j)))ᴴ = 1 :=
        (productOperator_unitary _ (fun j =>
          unitary_mem_unitaryGroup (clifford1Op (u.2 j)) (clifford1Op_unitary (u.2 j)))).1
      have hH (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]
    have hV2 : ∀ u, V2 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (timeReversalArm2 U₁ U₂ u) ?_
      unfold timeReversalArm2
      have hA : productOperator (fun i => conjugateSetting (U₁ i (u.1 i))) *
          (productOperator (fun i => conjugateSetting (U₁ i (u.1 i))))ᴴ = 1 :=
        (productOperator_unitary _ (fun i =>
          conjugate_setting_unitary _ (unitary_mem_unitaryGroup (clifford1Op (u.1 i))
            (clifford1Op_unitary (u.1 i))))).1
      have hB : productOperator (fun j => U₂ j (u.2 j)) *
          (productOperator (fun j => U₂ j (u.2 j)))ᴴ = 1 :=
        (productOperator_unitary _ (fun j =>
          unitary_mem_unitaryGroup (clifford1Op (u.2 j)) (clifford1Op_unitary (u.2 j)))).1
      have hH (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]
    (sharedSettingPair
      (prodFinDist (independentSampleLaw (fun _ : Fin n => clifford1Dist))
        (independentSampleLaw (fun _ : Fin n => clifford1Dist)))
      (rotatedBornLaw V1 hV1 ρ hρ) (rotatedBornLaw V2 hV2 ρ hρ)).expect
      (fun t => bipartiteHammingWeight (e t.2.1) (e t.2.2)) =
      (invariantZT (ρ.submatrix e.symm e.symm)).re :=
  partial_timeReversal_born_expect e (fun _ => clifford1Dist) (fun _ => clifford1Dist)
    (fun _ => clifford1Op) (fun _ => clifford1Op)
    (fun _ => clifford1_isUnitary2Design) (fun _ => clifford1_isUnitary2Design) ρ hρ

/-- Marginalizing time-reversal Experiment 2 (`U_i*` on `I₁`, `U_j` on `I₂`) to `I₁` yields
independent local 2-design settings `U_i*` whose Hamming correlation recovers `Tr(ρ_{I₁}²)` (`c002`). -/
theorem timeReversal_arm2_marginal_I1_purity {S : Type} [Fintype S] {n : ℕ}
    (μ₁ : Fin n → FinDist S) (U₁ U₂ : Fin n → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h2 : ∀ j s, U₂ j s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ)
    (u₂ : Fin n → S) :
    let ρI1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      Matrix.of fun a b => ∑ c : Fin n → Fin 2, ρ (a, c) (b, c)
    (∑ u₁ : Fin n → S, (∏ i : Fin n, ((μ₁ i).prob (u₁ i) : ℂ)) *
      ∑ s₁ : Fin n → Fin 2, ∑ s₁' : Fin n → Fin 2,
        ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s₁ s₁' : ℤ))) *
          (∑ s₂ : Fin n → Fin 2,
            (timeReversalArm2 U₁ U₂ (u₁, u₂) * ρ * (timeReversalArm2 U₁ U₂ (u₁, u₂))ᴴ)
              (s₁, s₂) (s₁, s₂)) *
          (∑ s₂' : Fin n → Fin 2,
            (timeReversalArm2 U₁ U₂ (u₁, u₂) * ρ * (timeReversalArm2 U₁ U₂ (u₁, u₂))ᴴ)
              (s₁', s₂') (s₁', s₂'))) =
      (ρI1 * ρI1).trace := by
  intro ρI1
  have hV₂ : (productOperator (fun j => U₂ j (u₂ j)))ᴴ *
      productOperator (fun j => U₂ j (u₂ j)) = 1 :=
    (productOperator_unitary _ (fun j => h2 j (u₂ j))).2
  have hmarg (u₁ : Fin n → S) (s₁ : Fin n → Fin 2) :
      (∑ s₂ : Fin n → Fin 2,
        (timeReversalArm2 U₁ U₂ (u₁, u₂) * ρ * (timeReversalArm2 U₁ U₂ (u₁, u₂))ᴴ)
          (s₁, s₂) (s₁, s₂)) =
      (productOperator (fun i => conjugateSetting (U₁ i (u₁ i))) * ρI1 *
        (productOperator (fun i => conjugateSetting (U₁ i (u₁ i))))ᴴ) s₁ s₁ :=
    marginal_left_born_eq _ _ hV₂ ρ s₁
  simp_rw [hmarg]
  exact local_qubit_purity_trace μ₁ (fun i s => conjugateSetting (U₁ i s))
    (fun i => unitary2Design_conjugateSetting (μ₁ i) (U₁ i) (h1 i)) ρI1

/-- Marginalizing time-reversal Experiment 1 (`U_i σ_y` on `I₁`, `U_j` on `I₂`) to `I₁` also yields
independent local 2-design settings whose Hamming correlation recovers `Tr(ρ_{I₁}²)` (`c002`). -/
theorem timeReversal_arm1_marginal_I1_purity {S : Type} [Fintype S] {n : ℕ}
    (μ₁ : Fin n → FinDist S) (U₁ U₂ : Fin n → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h2 : ∀ j s, U₂ j s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ)
    (u₂ : Fin n → S) :
    let ρI1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      Matrix.of fun a b => ∑ c : Fin n → Fin 2, ρ (a, c) (b, c)
    (∑ u₁ : Fin n → S, (∏ i : Fin n, ((μ₁ i).prob (u₁ i) : ℂ)) *
      ∑ s₁ : Fin n → Fin 2, ∑ s₁' : Fin n → Fin 2,
        ((2 : ℂ) ^ n * (-(2 : ℂ)) ^ (-(mismatchCount s₁ s₁' : ℤ))) *
          (∑ s₂ : Fin n → Fin 2,
            (timeReversalArm1 U₁ U₂ (u₁, u₂) * ρ * (timeReversalArm1 U₁ U₂ (u₁, u₂))ᴴ)
              (s₁, s₂) (s₁, s₂)) *
          (∑ s₂' : Fin n → Fin 2,
            (timeReversalArm1 U₁ U₂ (u₁, u₂) * ρ * (timeReversalArm1 U₁ U₂ (u₁, u₂))ᴴ)
              (s₁', s₂') (s₁', s₂'))) =
      (ρI1 * ρI1).trace := by
  intro ρI1
  have hV₂ : (productOperator (fun j => U₂ j (u₂ j)))ᴴ *
      productOperator (fun j => U₂ j (u₂ j)) = 1 :=
    (productOperator_unitary _ (fun j => h2 j (u₂ j))).2
  have hmarg (u₁ : Fin n → S) (s₁ : Fin n → Fin 2) :
      (∑ s₂ : Fin n → Fin 2,
        (timeReversalArm1 U₁ U₂ (u₁, u₂) * ρ * (timeReversalArm1 U₁ U₂ (u₁, u₂))ᴴ)
          (s₁, s₂) (s₁, s₂)) =
      (productOperator (fun i => U₁ i (u₁ i) * pauliY) * ρI1 *
        (productOperator (fun i => U₁ i (u₁ i) * pauliY))ᴴ) s₁ s₁ :=
    marginal_left_born_eq _ _ hV₂ ρ s₁
  simp_rw [hmarg]
  exact local_qubit_purity_trace μ₁ (fun i s => U₁ i s * pauliY)
    (fun i => unitary2Design_rightMul (μ₁ i) (U₁ i) (h1 i) pauliY pauliY_mem_unitaryGroup) ρI1

/-! ## Section 4: Three-Interval `D₂` Invariant (`c004`, App. B.1 pp. 6–7 Eqs. (B1)–(B3)) -/

/-- Three-interval basis space `I = I₁ ∪ I₂ ∪ I₃` with arbitrary interval sizes `(n₁, n₂, n₃)`. -/
abbrev ThreeInterval (n₁ n₂ n₃ : ℕ) : Type :=
  (Fin n₁ → Fin 2) × ((Fin n₂ → Fin 2) × (Fin n₃ → Fin 2))

/-- `n`-qubit Pauli-`X` tensor operator `⊗_{i ∈ I₁} σ_i^x` (App. B.1). -/
def uX (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  productOperator (fun _ : Fin n => pauliX)

theorem uX_herm (n : ℕ) : (uX n)ᴴ = uX n := by
  unfold uX; rw [productOperator_conjTranspose]; simp only [pauliX_herm]

theorem uX_sq (n : ℕ) : uX n * uX n = 1 := by
  unfold uX; rw [productOperator_mul]; simp only [pauliX_sq, productOperator_one]

/-- `n`-qubit Pauli-`Z` tensor operator `⊗_{j ∈ I₂} σ_j^z` (App. B.1–B.2). -/
def uZ (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  productOperator (fun _ : Fin n => pauliZ)

/-- Signed computational-basis Pauli-`Z` string readout `σ_{I₂}^z(s_{I₂}) = ∏_{j ∈ I₂} ⟨s_j|σ_z|s_j⟩`
(Appendix B, p. 7). -/
def pauliZStringSign {n : ℕ} (s : Fin n → Fin 2) : ℝ :=
  ∏ j : Fin n, pauliZSign (s j)

/-- `uZ n` is diagonal in the computational basis with diagonal entries `pauliZStringSign s`. -/
theorem uZ_eq_diagonal (n : ℕ) :
    uZ n = Matrix.diagonal (fun s : Fin n → Fin 2 => (pauliZStringSign s : ℂ)) := by
  ext x y
  simp only [uZ, productOperator, Matrix.of_apply, Matrix.diagonal_apply, pauliZStringSign,
    Complex.ofReal_prod]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    generalize x j = a
    fin_cases a <;> simp [pauliZ, pauliZSign]
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    generalize hx : x j = a
    generalize hy : y j = b
    rw [hx, hy] at hj
    fin_cases a <;> fin_cases b <;> simp_all [pauliZ]

/-- Two-copy operator `𝕊_{I₁} ⊠ ((Z_{I₂} ⊗ Z_{I₂}) ⊠ 𝕊_{I₃})` on `ThreeInterval n₁ n₂ n₃`
appearing in Eqs. (B1) and (B4). -/
def swapZSwapOp (n₁ n₂ n₃ : ℕ) :
    Matrix (ThreeInterval n₁ n₂ n₃ × ThreeInterval n₁ n₂ n₃)
           (ThreeInterval n₁ n₂ n₃ × ThreeInterval n₁ n₂ n₃) ℂ :=
  blockTwoCopy
    (swapOp (Fin n₁ → Fin 2))
    (blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (swapOp (Fin n₃ → Fin 2)))

/-- `I₁`-conjugated state `ρ̆_I = (⊗_{i ∈ I₁} σ_i^x) ρ_I (⊗_{i ∈ I₁} σ_i^x)` of Eq. (B1). -/
def rhoBreve {n₁ n₂ n₃ : ℕ}
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) :
    Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ :=
  (uX n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
    (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ))) * ρ *
  (uX n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
    (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ)))ᴴ

/-- Three-interval `D₂` invariant `Z_{D₂} = Tr[𝕊_{I₁} ℤ_{I₂} 𝕊_{I₃} (ρ̆_I ⊗ ρ_I)]` of
Appendix B.1 Eq. (B1) (p. 6). -/
def invariantZD2 {n₁ n₂ n₃ : ℕ}
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) : ℂ :=
  (swapZSwapOp n₁ n₂ n₃ * (rhoBreve ρ ⊗ₖ ρ)).trace

/-- Experiment-1 unitary `U_{D₂}^(1) = (⊗_{i ∈ I₁} U_i σ_x) ⊗ 1_{I₂} ⊗ (⊗_{k ∈ I₃} U_k)` (p. 6). -/
def d2Arm1 {S : Type} {n₁ n₃ : ℕ} (n₂ : ℕ)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (u : (Fin n₁ → S) × (Fin n₃ → S)) :
    Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ :=
  productOperator (fun i => U₁ i (u.1 i) * pauliX) ⊗ₖ
    ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u.2 k)))

/-- Experiment-2 unitary `U_{D₂}^(2) = (⊗_{i ∈ I₁} U_i) ⊗ 1_{I₂} ⊗ (⊗_{k ∈ I₃} U_k)` (p. 6). -/
def d2Arm2 {S : Type} {n₁ n₃ : ℕ} (n₂ : ℕ)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (u : (Fin n₁ → S) × (Fin n₃ → S)) :
    Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ :=
  productOperator (fun i => U₁ i (u.1 i)) ⊗ₖ
    ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u.2 k)))

/-- Three-interval estimator weight `2^{n₁ + n₃} (-2)^{-D(s_{I₁∪I₃}, s'_{I₁∪I₃})} σ^z(s_{I₂}) σ^z(s'_{I₂})`
of Appendix B Eqs. (B2) and (B5). -/
def threeIntervalWeight {n₁ n₂ n₃ : ℕ}
    (s s' : ThreeInterval n₁ n₂ n₃) : ℝ :=
  (2 : ℝ) ^ (n₁ + n₃) *
    (-(2 : ℝ)) ^ (-(mismatchCount s.1 s'.1 + mismatchCount s.2.2 s'.2.2 : ℤ)) *
    pauliZStringSign s.2.1 * pauliZStringSign s'.2.1

/-- Diagonal entries of the shared three-interval operator for Appendix B.1–B.2 (`O_{D₂}` and
`O_KB`). -/
private theorem threeInterval_diag_eq {n₁ n₂ n₃ : ℕ} (s s' : ThreeInterval n₁ n₂ n₃) :
    blockTwoCopy
      (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2))
      (blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2)))
      (s, s') (s, s') = (threeIntervalWeight s s' : ℂ) := by
  rcases s with ⟨x₁, x₂, x₃⟩; rcases s' with ⟨y₁, y₂, y₃⟩
  simp only [blockTwoCopy, Matrix.of_apply,
    productTwoCopy_diagLocalKernelOp_entry (d := 2) (by norm_num), uZ_eq_diagonal,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, and_self, ↓reduceIte,
    Fintype.card_fin, Nat.cast_ofNat, threeIntervalWeight]
  push_cast
  rw [pow_add, neg_add, zpow_add₀ (by norm_num : (-(2 : ℂ)) ≠ 0)]
  ring

/-- Off-diagonal vanishing of the shared three-interval operator for Appendix B.1–B.2. -/
private theorem threeInterval_diag_ne {n₁ n₂ n₃ : ℕ}
    (p q : ThreeInterval n₁ n₂ n₃ × ThreeInterval n₁ n₂ n₃) (hpq : p ≠ q) :
    blockTwoCopy
      (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2))
      (blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2)))
      p q = 0 := by
  rcases p with ⟨⟨x₁, x₂, x₃⟩, ⟨y₁, y₂, y₃⟩⟩; rcases q with ⟨⟨x₁', x₂', x₃'⟩, ⟨y₁', y₂', y₃'⟩⟩
  simp only [blockTwoCopy, Matrix.of_apply,
    productTwoCopy_diagLocalKernelOp_entry (d := 2) (by norm_num), uZ_eq_diagonal,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  by_cases h1 : x₁ = x₁' ∧ y₁ = y₁'
  · by_cases h2 : x₂ = x₂' ∧ y₂ = y₂'
    · have h3 : ¬(x₃ = x₃' ∧ y₃ = y₃') := fun h3 =>
        hpq (Prod.ext (Prod.ext h1.1 (Prod.ext h2.1 h3.1)) (Prod.ext h1.2 (Prod.ext h2.2 h3.2)))
      rw [ite_eq_right h3, mul_zero, mul_zero]
    · by_cases hx2 : x₂ = x₂'
      · have hy2 : y₂ ≠ y₂' := fun hy2 => h2 ⟨hx2, hy2⟩
        simp [hy2]
      · simp [hx2]
  · rw [ite_eq_right h1, zero_mul]

/-- Appendix B.1 Eqs. (B2)–(B3) (`c004`, general interval sizes `(n₁, n₂, n₃)`):
matching independent local unitary 2-designs on `I₁` and `I₃` with `σ_x` inserted on `I₁` in arm 1
and identity signed `σ_z` readout on `I₂` unbiasedly estimates `Z_{D₂}`. -/
theorem d2_invariant_unbiased {S : Type} [Fintype S] {n₁ n₂ n₃ : ℕ}
    (μ₁ : Fin n₁ → FinDist S) (μ₃ : Fin n₃ → FinDist S)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h3 : ∀ k, IsUnitary2Design (μ₃ k) (U₃ k))
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) :
    (∑ u : (Fin n₁ → S) × (Fin n₃ → S),
      ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) *
      ∑ s : ThreeInterval n₁ n₂ n₃, ∑ s' : ThreeInterval n₁ n₂ n₃,
        (threeIntervalWeight s s' : ℂ) *
          (d2Arm1 n₂ U₁ U₃ u * ρ * (d2Arm1 n₂ U₁ U₃ u)ᴴ) s s *
          (d2Arm2 n₂ U₁ U₃ u * ρ * (d2Arm2 n₂ U₁ U₃ u)ᴴ) s' s') =
      invariantZD2 ρ := by
  have harm1 (u : (Fin n₁ → S) × (Fin n₃ → S)) :
      d2Arm1 n₂ U₁ U₃ u * ρ * (d2Arm1 n₂ U₁ U₃ u)ᴴ =
        d2Arm2 n₂ U₁ U₃ u * rhoBreve ρ * (d2Arm2 n₂ U₁ U₃ u)ᴴ := by
    have hfac : d2Arm1 n₂ U₁ U₃ u =
        d2Arm2 n₂ U₁ U₃ u * (uX n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
          (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ))) := by
      unfold d2Arm1 d2Arm2 uX
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, productOperator_mul,
        Matrix.mul_one, Matrix.mul_one]
    rw [hfac, Matrix.conjTranspose_mul]
    simp only [rhoBreve, Matrix.mul_assoc]
  simp_rw [harm1]
  let Omid := blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2))
  have htr :
      (∑ u : (Fin n₁ → S) × (Fin n₃ → S),
        ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) *
        ∑ s : ThreeInterval n₁ n₂ n₃, ∑ s' : ThreeInterval n₁ n₂ n₃,
          (threeIntervalWeight s s' : ℂ) *
            (d2Arm2 n₂ U₁ U₃ u * rhoBreve ρ * (d2Arm2 n₂ U₁ U₃ u)ᴴ) s s *
            (d2Arm2 n₂ U₁ U₃ u * ρ * (d2Arm2 n₂ U₁ U₃ u)ᴴ) s' s') =
      ((∑ u : (Fin n₁ → S) × (Fin n₃ → S),
        ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) •
          (((d2Arm2 n₂ U₁ U₃ u)ᴴ ⊗ₖ (d2Arm2 n₂ U₁ U₃ u)ᴴ) *
            blockTwoCopy (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) Omid *
            (d2Arm2 n₂ U₁ U₃ u ⊗ₖ d2Arm2 n₂ U₁ U₃ u))) * (rhoBreve ρ ⊗ₖ ρ)).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact (trace_conj_diag_twoCopy _ _ (rhoBreve ρ) ρ _ _
      threeInterval_diag_eq threeInterval_diag_ne).symm
  rw [htr]
  have htw := blockTwoCopy_twirl_factorizes
    (fun u₁ : Fin n₁ → S => ∏ i : Fin n₁, ((μ₁ i).prob (u₁ i) : ℂ))
    (fun u₃ : Fin n₃ → S => ∏ k : Fin n₃, ((μ₃ k).prob (u₃ k) : ℂ))
    (fun u₁ => productOperator (fun i => U₁ i (u₁ i)))
    (fun u₁ => productOperator (fun i => U₁ i (u₁ i)))
    (fun u₃ => (1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u₃ k)))
    (fun u₃ => (1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u₃ k)))
    (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) Omid
  have htw1 :
      (∑ u₁ : Fin n₁ → S, (∏ i : Fin n₁, ((μ₁ i).prob (u₁ i) : ℂ)) •
        (((productOperator (fun i => U₁ i (u₁ i)))ᴴ ⊗ₖ
          (productOperator (fun i => U₁ i (u₁ i)))ᴴ) *
          productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2) *
          (productOperator (fun i => U₁ i (u₁ i)) ⊗ₖ
            productOperator (fun i => U₁ i (u₁ i))))) =
      swapOp (Fin n₁ → Fin 2) := by
    have hml :
        (∑ u₁ : Fin n₁ → S, (∏ i : Fin n₁, ((μ₁ i).prob (u₁ i) : ℂ)) •
          (((productOperator (fun i => U₁ i (u₁ i)))ᴴ ⊗ₖ
            (productOperator (fun i => U₁ i (u₁ i)))ᴴ) *
            productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2) *
            (productOperator (fun i => U₁ i (u₁ i)) ⊗ₖ
              productOperator (fun i => U₁ i (u₁ i))))) =
        localTwirl2 μ₁ U₁ (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) := by
      unfold localTwirl2
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [productOperator_conjTranspose]
    rw [hml]
    exact localDiagKernelOp_twirl_eq_swap (by norm_num) μ₁ U₁ h1
  have htw23 :
      (∑ u₃ : Fin n₃ → S, (∏ k : Fin n₃, ((μ₃ k).prob (u₃ k) : ℂ)) •
        ((((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ) * Omid *
          (((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k))) ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))))) =
      blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (swapOp (Fin n₃ → Fin 2)) := by
    have hconj (u₃ : Fin n₃ → S) :
        ((((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ) * Omid *
          (((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k))) ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k))))) =
        blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂)
          (((productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
            (productOperator (fun k => U₃ k (u₃ k)))ᴴ) *
            productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2) *
            (productOperator (fun k => U₃ k (u₃ k)) ⊗ₖ
              productOperator (fun k => U₃ k (u₃ k)))) := by
      dsimp only [Omid]
      rw [blockTwoCopy_conj]
      congr 1
      rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hconj, ← blockTwoCopy_smul_right]
    rw [← blockTwoCopy_sum_right]
    congr 1
    have hml :
        (∑ u₃ : Fin n₃ → S, (∏ k : Fin n₃, ((μ₃ k).prob (u₃ k) : ℂ)) •
          (((productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
            (productOperator (fun k => U₃ k (u₃ k)))ᴴ) *
            productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2) *
            (productOperator (fun k => U₃ k (u₃ k)) ⊗ₖ
              productOperator (fun k => U₃ k (u₃ k))))) =
        localTwirl2 μ₃ U₃ (productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2)) := by
      unfold localTwirl2
      refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [productOperator_conjTranspose]
    rw [hml]
    exact localDiagKernelOp_twirl_eq_swap (by norm_num) μ₃ U₃ h3
  have hcomb :
      (∑ u : (Fin n₁ → S) × (Fin n₃ → S),
        ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) •
          (((d2Arm2 n₂ U₁ U₃ u)ᴴ ⊗ₖ (d2Arm2 n₂ U₁ U₃ u)ᴴ) *
            blockTwoCopy (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) Omid *
            (d2Arm2 n₂ U₁ U₃ u ⊗ₖ d2Arm2 n₂ U₁ U₃ u))) =
      swapZSwapOp n₁ n₂ n₃ := by
    unfold d2Arm2 swapZSwapOp
    rw [← htw1, ← htw23]
    exact htw
  rw [hcomb]
  rfl

/-- Printed `n₁ = n₃ = n` (`2^{2n}`) specialization of Appendix B.1 Eqs. (B2)–(B3) (`c004`). -/
theorem d2_invariant_unbiased_equal {S : Type} [Fintype S] {n n₂ : ℕ}
    (μ₁ μ₃ : Fin n → FinDist S) (U₁ U₃ : Fin n → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h3 : ∀ k, IsUnitary2Design (μ₃ k) (U₃ k))
    (ρ : Matrix (ThreeInterval n n₂ n) (ThreeInterval n n₂ n) ℂ) :
    (∑ u : (Fin n → S) × (Fin n → S),
      ((∏ i : Fin n, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n, ((μ₃ k).prob (u.2 k) : ℂ))) *
      ∑ s : ThreeInterval n n₂ n, ∑ s' : ThreeInterval n n₂ n,
        ((2 : ℂ) ^ (2 * n) *
          (-(2 : ℂ)) ^ (-(mismatchCount s.1 s'.1 + mismatchCount s.2.2 s'.2.2 : ℤ)) *
          (pauliZStringSign s.2.1 : ℂ) * (pauliZStringSign s'.2.1 : ℂ)) *
          (d2Arm1 n₂ U₁ U₃ u * ρ * (d2Arm1 n₂ U₁ U₃ u)ᴴ) s s *
          (d2Arm2 n₂ U₁ U₃ u * ρ * (d2Arm2 n₂ U₁ U₃ u)ᴴ) s' s') =
      invariantZD2 ρ := by
  have h := d2_invariant_unbiased μ₁ μ₃ U₁ U₃ h1 h3 ρ
  simpa only [threeIntervalWeight, two_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_ofNat] using h

/-- Operational `sharedSettingPair` Born-law form of Appendix B.1 Eqs. (B2)–(B3) (`c004`). -/
theorem d2_invariant_born_expect {S : Type} [Fintype S] [DecidableEq S] {n₁ n₂ n₃ D : ℕ}
    (e : Fin D ≃ ThreeInterval n₁ n₂ n₃)
    (μ₁ : Fin n₁ → FinDist S) (μ₃ : Fin n₃ → FinDist S)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h3 : ∀ k, IsUnitary2Design (μ₃ k) (U₃ k))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    let V1 := fun u => (d2Arm1 n₂ U₁ U₃ u).submatrix e e
    let V2 := fun u => (d2Arm2 n₂ U₁ U₃ u).submatrix e e
    have hV1 : ∀ u, V1 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (d2Arm1 n₂ U₁ U₃ u) ?_
      unfold d2Arm1
      have hA := (productOperator_unitary _ (fun i =>
        Submonoid.mul_mem _ (unitary_mem_unitaryGroup (U₁ i (u.1 i)) ((h1 i).1 (u.1 i)))
          pauliX_mem_unitaryGroup)).1
      have hC := (productOperator_unitary _ (fun k =>
        unitary_mem_unitaryGroup (U₃ k (u.2 k)) ((h3 k).1 (u.2 k)))).1
      have hH {X Y : Type} (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, hH, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hA, Matrix.one_mul, hC, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    have hV2 : ∀ u, V2 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (d2Arm2 n₂ U₁ U₃ u) ?_
      unfold d2Arm2
      have hA := (productOperator_unitary _ (fun i =>
        unitary_mem_unitaryGroup (U₁ i (u.1 i)) ((h1 i).1 (u.1 i)))).1
      have hC := (productOperator_unitary _ (fun k =>
        unitary_mem_unitaryGroup (U₃ k (u.2 k)) ((h3 k).1 (u.2 k)))).1
      have hH {X Y : Type} (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, hH, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hA, Matrix.one_mul, hC, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    (sharedSettingPair (prodFinDist (independentSampleLaw μ₁) (independentSampleLaw μ₃))
      (rotatedBornLaw V1 hV1 ρ hρ) (rotatedBornLaw V2 hV2 ρ hρ)).expect
      (fun t => threeIntervalWeight (e t.2.1) (e t.2.2)) =
      (invariantZD2 (ρ.submatrix e.symm e.symm)).re := by
  intro V1 V2 hV1 hV2
  have hC :
      (((sharedSettingPair (prodFinDist (independentSampleLaw μ₁) (independentSampleLaw μ₃))
        (rotatedBornLaw V1 hV1 ρ hρ) (rotatedBornLaw V2 hV2 ρ hρ)).expect
        (fun t => threeIntervalWeight (e t.2.1) (e t.2.2)) : ℝ) : ℂ) =
      invariantZD2 (ρ.submatrix e.symm e.symm) := by
    rw [← d2_invariant_unbiased μ₁ μ₃ U₁ U₃ h1 h3 (ρ.submatrix e.symm e.symm)]
    unfold FinDist.expect
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [shared_setting_pair_prob, prodFinDist, independentSampleLaw, Complex.ofReal_mul,
      Complex.ofReal_prod]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun c => ?_
    rw [rotatedBornLaw_prob_eq_diag, rotatedBornLaw_prob_eq_diag]
    dsimp only [V1, V2]
    rw [submatrix_rotated_diag, submatrix_rotated_diag]
    ring
  exact congrArg Complex.re hC

/-! ## Section 5: Three-Interval Klein-Bottle Invariant (`c005`, App. B.2 p. 7 Eqs. (B4)–(B6)) -/

/-- `I₁`-conjugated state `ρ̄_I = (u_T ⊗ 1_{I₂} ⊗ 1_{I₃}) ρ_I (u_T† ⊗ 1_{I₂} ⊗ 1_{I₃})` of Eq. (B5). -/
def rhoBar {n₁ n₂ n₃ : ℕ}
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) :
    Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ :=
  (uT n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
    (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ))) * ρ *
  (uT n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
    (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ)))ᴴ

/-- Three-interval Klein-bottle invariant `Z_KB = Tr[𝕊_{I₁} ℤ_{I₂} 𝕊_{I₃} ((u_T ρ^{T₁} u_T†) ⊗ ρ)]`
of Appendix B.2 Eq. (B4) (p. 7). -/
def invariantZKB {n₁ n₂ n₃ : ℕ}
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) : ℂ :=
  (swapZSwapOp n₁ n₂ n₃ *
    (((uT n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
        (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ))) *
      partialTransposeI1 ρ *
      (uT n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
        (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ)))ᴴ) ⊗ₖ ρ)).trace

/-- Experiment-1 unitary `U_KB^(1) = (⊗_{i ∈ I₁} U_i σ_y) ⊗ 1_{I₂} ⊗ (⊗_{k ∈ I₃} U_k)` (p. 7). -/
def kbArm1 {S : Type} {n₁ n₃ : ℕ} (n₂ : ℕ)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (u : (Fin n₁ → S) × (Fin n₃ → S)) :
    Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ :=
  productOperator (fun i => U₁ i (u.1 i) * pauliY) ⊗ₖ
    ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u.2 k)))

/-- Experiment-2 unitary `U_KB^(2) = (⊗_{i ∈ I₁} U_i*) ⊗ 1_{I₂} ⊗ (⊗_{k ∈ I₃} U_k)` (p. 7). -/
def kbArm2 {S : Type} {n₁ n₃ : ℕ} (n₂ : ℕ)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (u : (Fin n₁ → S) × (Fin n₃ → S)) :
    Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ :=
  productOperator (fun i => conjugateSetting (U₁ i (u.1 i))) ⊗ₖ
    ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u.2 k)))

/-- Appendix B.2 Eqs. (B5)–(B6) (`c005`, general interval sizes `(n₁, n₂, n₃)`):
applying `U_i σ_y` vs. `U_i*` on `I₁`, identity signed `σ_z` readout on `I₂`, and matched `U_k` on
`I₃` unbiasedly estimates the Klein-bottle invariant `Z_KB`. -/
theorem kleinBottle_invariant_unbiased {S : Type} [Fintype S] {n₁ n₂ n₃ : ℕ}
    (μ₁ : Fin n₁ → FinDist S) (μ₃ : Fin n₃ → FinDist S)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h3 : ∀ k, IsUnitary2Design (μ₃ k) (U₃ k))
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) :
    (∑ u : (Fin n₁ → S) × (Fin n₃ → S),
      ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) *
      ∑ s : ThreeInterval n₁ n₂ n₃, ∑ s' : ThreeInterval n₁ n₂ n₃,
        (threeIntervalWeight s s' : ℂ) *
          (kbArm1 n₂ U₁ U₃ u * ρ * (kbArm1 n₂ U₁ U₃ u)ᴴ) s s *
          (kbArm2 n₂ U₁ U₃ u * ρ * (kbArm2 n₂ U₁ U₃ u)ᴴ) s' s') =
      invariantZKB ρ := by
  have harm1 (u : (Fin n₁ → S) × (Fin n₃ → S)) :
      kbArm1 n₂ U₁ U₃ u * ρ * (kbArm1 n₂ U₁ U₃ u)ᴴ =
        d2Arm2 n₂ U₁ U₃ u * rhoBar ρ * (d2Arm2 n₂ U₁ U₃ u)ᴴ := by
    have hfac : kbArm1 n₂ U₁ U₃ u =
        d2Arm2 n₂ U₁ U₃ u * (uT n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
          (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ))) := by
      unfold kbArm1 d2Arm2 uT
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, productOperator_mul,
        Matrix.mul_one, Matrix.mul_one]
    rw [hfac, Matrix.conjTranspose_mul]
    simp only [rhoBar, Matrix.mul_assoc]
  simp_rw [harm1]
  let Omid := blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2))
  have htr :
      (∑ u : (Fin n₁ → S) × (Fin n₃ → S),
        ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) *
        ∑ s : ThreeInterval n₁ n₂ n₃, ∑ s' : ThreeInterval n₁ n₂ n₃,
          (threeIntervalWeight s s' : ℂ) *
            (d2Arm2 n₂ U₁ U₃ u * rhoBar ρ * (d2Arm2 n₂ U₁ U₃ u)ᴴ) s s *
            (kbArm2 n₂ U₁ U₃ u * ρ * (kbArm2 n₂ U₁ U₃ u)ᴴ) s' s') =
      ((∑ u : (Fin n₁ → S) × (Fin n₃ → S),
        ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) •
          (((d2Arm2 n₂ U₁ U₃ u)ᴴ ⊗ₖ (kbArm2 n₂ U₁ U₃ u)ᴴ) *
            blockTwoCopy (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) Omid *
            (d2Arm2 n₂ U₁ U₃ u ⊗ₖ kbArm2 n₂ U₁ U₃ u))) * (rhoBar ρ ⊗ₖ ρ)).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact (trace_conj_diag_twoCopy _ _ (rhoBar ρ) ρ _ _
      threeInterval_diag_eq threeInterval_diag_ne).symm
  rw [htr]
  have htw := blockTwoCopy_twirl_factorizes
    (fun u₁ : Fin n₁ → S => ∏ i : Fin n₁, ((μ₁ i).prob (u₁ i) : ℂ))
    (fun u₃ : Fin n₃ → S => ∏ k : Fin n₃, ((μ₃ k).prob (u₃ k) : ℂ))
    (fun u₁ => productOperator (fun i => U₁ i (u₁ i)))
    (fun u₁ => productOperator (fun i => conjugateSetting (U₁ i (u₁ i))))
    (fun u₃ => (1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u₃ k)))
    (fun u₃ => (1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
      productOperator (fun k => U₃ k (u₃ k)))
    (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) Omid
  have htw1 :
      (∑ u₁ : Fin n₁ → S, (∏ i : Fin n₁, ((μ₁ i).prob (u₁ i) : ℂ)) •
        (((productOperator (fun i => U₁ i (u₁ i)))ᴴ ⊗ₖ
          (productOperator (fun i => conjugateSetting (U₁ i (u₁ i))))ᴴ) *
          productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2) *
          (productOperator (fun i => U₁ i (u₁ i)) ⊗ₖ
            productOperator (fun i => conjugateSetting (U₁ i (u₁ i)))))) =
      Matrix.of fun (x y : (Fin n₁ → Fin 2) × (Fin n₁ → Fin 2)) =>
        if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0 := by
    have hml :
        (∑ u₁ : Fin n₁ → S, (∏ i : Fin n₁, ((μ₁ i).prob (u₁ i) : ℂ)) •
          (((productOperator (fun i => U₁ i (u₁ i)))ᴴ ⊗ₖ
            (productOperator (fun i => conjugateSetting (U₁ i (u₁ i))))ᴴ) *
            productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2) *
            (productOperator (fun i => U₁ i (u₁ i)) ⊗ₖ
              productOperator (fun i => conjugateSetting (U₁ i (u₁ i)))))) =
        mixedLocalTwirl2 μ₁ U₁ (fun i s => conjugateSetting (U₁ i s))
          (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) := by
      unfold mixedLocalTwirl2
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [productOperator_conjTranspose, productOperator_conjTranspose]
    rw [hml, mixedLocalTwirl2_tensor_factorizes]
    have hsite (i : Fin n₁) :
        siteTwoCopyTwirl (μ₁ i) (U₁ i) (fun s => conjugateSetting (U₁ i s)) (diagLocalKernelOp 2) =
          equalSymbolOp 2 :=
      isotropicTwirl_diagLocalKernelOp_eq_equalSymbolOp (by norm_num) (μ₁ i) (U₁ i) (h1 i)
    simp_rw [hsite]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    exact productTwoCopy_equalSymbolOp_entry x₁ x₂ y₁ y₂
  have htw23 :
      (∑ u₃ : Fin n₃ → S, (∏ k : Fin n₃, ((μ₃ k).prob (u₃ k) : ℂ)) •
        ((((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ) * Omid *
          (((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k))) ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))))) =
      blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (swapOp (Fin n₃ → Fin 2)) := by
    have hconj (u₃ : Fin n₃ → S) :
        ((((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k)))ᴴ) * Omid *
          (((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k))) ⊗ₖ
          ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
            productOperator (fun k => U₃ k (u₃ k))))) =
        blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂)
          (((productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
            (productOperator (fun k => U₃ k (u₃ k)))ᴴ) *
            productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2) *
            (productOperator (fun k => U₃ k (u₃ k)) ⊗ₖ
              productOperator (fun k => U₃ k (u₃ k)))) := by
      dsimp only [Omid]
      rw [blockTwoCopy_conj]
      congr 1
      rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hconj, ← blockTwoCopy_smul_right]
    rw [← blockTwoCopy_sum_right]
    congr 1
    have hml :
        (∑ u₃ : Fin n₃ → S, (∏ k : Fin n₃, ((μ₃ k).prob (u₃ k) : ℂ)) •
          (((productOperator (fun k => U₃ k (u₃ k)))ᴴ ⊗ₖ
            (productOperator (fun k => U₃ k (u₃ k)))ᴴ) *
            productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2) *
            (productOperator (fun k => U₃ k (u₃ k)) ⊗ₖ
              productOperator (fun k => U₃ k (u₃ k))))) =
        localTwirl2 μ₃ U₃ (productTwoCopy (fun _ : Fin n₃ => diagLocalKernelOp 2)) := by
      unfold localTwirl2
      refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [productOperator_conjTranspose]
    rw [hml]
    exact localDiagKernelOp_twirl_eq_swap (by norm_num) μ₃ U₃ h3
  have hcomb :
      (∑ u : (Fin n₁ → S) × (Fin n₃ → S),
        ((∏ i : Fin n₁, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n₃, ((μ₃ k).prob (u.2 k) : ℂ))) •
          (((d2Arm2 n₂ U₁ U₃ u)ᴴ ⊗ₖ (kbArm2 n₂ U₁ U₃ u)ᴴ) *
            blockTwoCopy (productTwoCopy (fun _ : Fin n₁ => diagLocalKernelOp 2)) Omid *
            (d2Arm2 n₂ U₁ U₃ u ⊗ₖ kbArm2 n₂ U₁ U₃ u))) =
      blockTwoCopy
        (Matrix.of fun (x y : (Fin n₁ → Fin 2) × (Fin n₁ → Fin 2)) =>
          if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0)
        (blockTwoCopy (uZ n₂ ⊗ₖ uZ n₂) (swapOp (Fin n₃ → Fin 2))) := by
    unfold d2Arm2 kbArm2
    rw [← htw1, ← htw23]
    exact htw
  rw [hcomb, trace_equalProj_block_eq_swap_partialTranspose]
  have hpt : partialTransposeI1 (rhoBar ρ) =
      (uT n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
        (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ))) *
      partialTransposeI1 ρ *
      (uT n₁ ⊗ₖ ((1 : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ) ⊗ₖ
        (1 : Matrix (Fin n₃ → Fin 2) (Fin n₃ → Fin 2) ℂ)))ᴴ := by
    unfold rhoBar
    rw [Matrix.one_kronecker_one]
    exact partialTransposeI1_conj_uT (H₂ := (Fin n₂ → Fin 2) × (Fin n₃ → Fin 2)) ρ
  rw [hpt]
  rfl

/-- Printed `n₁ = n₃ = n` (`2^{2n}`) specialization of Appendix B.2 Eqs. (B5)–(B6) (`c005`). -/
theorem kleinBottle_invariant_unbiased_equal {S : Type} [Fintype S] {n n₂ : ℕ}
    (μ₁ μ₃ : Fin n → FinDist S) (U₁ U₃ : Fin n → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h3 : ∀ k, IsUnitary2Design (μ₃ k) (U₃ k))
    (ρ : Matrix (ThreeInterval n n₂ n) (ThreeInterval n n₂ n) ℂ) :
    (∑ u : (Fin n → S) × (Fin n → S),
      ((∏ i : Fin n, ((μ₁ i).prob (u.1 i) : ℂ)) * (∏ k : Fin n, ((μ₃ k).prob (u.2 k) : ℂ))) *
      ∑ s : ThreeInterval n n₂ n, ∑ s' : ThreeInterval n n₂ n,
        ((2 : ℂ) ^ (2 * n) *
          (-(2 : ℂ)) ^ (-(mismatchCount s.1 s'.1 + mismatchCount s.2.2 s'.2.2 : ℤ)) *
          (pauliZStringSign s.2.1 : ℂ) * (pauliZStringSign s'.2.1 : ℂ)) *
          (kbArm1 n₂ U₁ U₃ u * ρ * (kbArm1 n₂ U₁ U₃ u)ᴴ) s s *
          (kbArm2 n₂ U₁ U₃ u * ρ * (kbArm2 n₂ U₁ U₃ u)ᴴ) s' s') =
      invariantZKB ρ := by
  have h := kleinBottle_invariant_unbiased μ₁ μ₃ U₁ U₃ h1 h3 ρ
  simpa only [threeIntervalWeight, two_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_ofNat] using h

/-- Operational `sharedSettingPair` Born-law form of Appendix B.2 Eqs. (B5)–(B6) (`c005`). -/
theorem kleinBottle_invariant_born_expect {S : Type} [Fintype S] [DecidableEq S] {n₁ n₂ n₃ D : ℕ}
    (e : Fin D ≃ ThreeInterval n₁ n₂ n₃)
    (μ₁ : Fin n₁ → FinDist S) (μ₃ : Fin n₃ → FinDist S)
    (U₁ : Fin n₁ → S → Operator 2) (U₃ : Fin n₃ → S → Operator 2)
    (h1 : ∀ i, IsUnitary2Design (μ₁ i) (U₁ i))
    (h3 : ∀ k, IsUnitary2Design (μ₃ k) (U₃ k))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    let V1 := fun u => (kbArm1 n₂ U₁ U₃ u).submatrix e e
    let V2 := fun u => (kbArm2 n₂ U₁ U₃ u).submatrix e e
    have hV1 : ∀ u, V1 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (kbArm1 n₂ U₁ U₃ u) ?_
      unfold kbArm1
      have hA := (productOperator_unitary _ (fun i =>
        Submonoid.mul_mem _ (unitary_mem_unitaryGroup (U₁ i (u.1 i)) ((h1 i).1 (u.1 i)))
          pauliY_mem_unitaryGroup)).1
      have hC := (productOperator_unitary _ (fun k =>
        unitary_mem_unitaryGroup (U₃ k (u.2 k)) ((h3 k).1 (u.2 k)))).1
      have hH {X Y : Type} (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, hH, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hA, Matrix.one_mul, hC, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    have hV2 : ∀ u, V2 u ∈ Matrix.unitaryGroup (Fin D) ℂ := fun u => by
      refine submatrix_unitary e (kbArm2 n₂ U₁ U₃ u) ?_
      unfold kbArm2
      have hA := (productOperator_unitary _ (fun i =>
        conjugate_setting_unitary _ (unitary_mem_unitaryGroup (U₁ i (u.1 i)) ((h1 i).1 (u.1 i))))).1
      have hC := (productOperator_unitary _ (fun k =>
        unitary_mem_unitaryGroup (U₃ k (u.2 k)) ((h3 k).1 (u.2 k)))).1
      have hH {X Y : Type} (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
        ext ⟨a, b⟩ ⟨c, f⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hH, hH, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hA, Matrix.one_mul, hC, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    (sharedSettingPair (prodFinDist (independentSampleLaw μ₁) (independentSampleLaw μ₃))
      (rotatedBornLaw V1 hV1 ρ hρ) (rotatedBornLaw V2 hV2 ρ hρ)).expect
      (fun t => threeIntervalWeight (e t.2.1) (e t.2.2)) =
      (invariantZKB (ρ.submatrix e.symm e.symm)).re := by
  intro V1 V2 hV1 hV2
  have hC :
      (((sharedSettingPair (prodFinDist (independentSampleLaw μ₁) (independentSampleLaw μ₃))
        (rotatedBornLaw V1 hV1 ρ hρ) (rotatedBornLaw V2 hV2 ρ hρ)).expect
        (fun t => threeIntervalWeight (e t.2.1) (e t.2.2)) : ℝ) : ℂ) =
      invariantZKB (ρ.submatrix e.symm e.symm) := by
    rw [← kleinBottle_invariant_unbiased μ₁ μ₃ U₁ U₃ h1 h3 (ρ.submatrix e.symm e.symm)]
    unfold FinDist.expect
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [shared_setting_pair_prob, prodFinDist, independentSampleLaw, Complex.ofReal_mul,
      Complex.ofReal_prod]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun c => ?_
    rw [rotatedBornLaw_prob_eq_diag, rotatedBornLaw_prob_eq_diag]
    dsimp only [V1, V2]
    rw [submatrix_rotated_diag, submatrix_rotated_diag]
    ring
  exact congrArg Complex.re hC

/-- Concrete, assumption-free 24-element single-qubit Clifford instantiation of the `D₂` protocol
(Appendix B.1 Eqs. (B2)–(B3), `c004`). -/
theorem clifford1_d2_invariant_unbiased {n₁ n₂ n₃ : ℕ}
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) :
    (∑ u : (Fin n₁ → Clifford1) × (Fin n₃ → Clifford1),
      ((∏ i : Fin n₁, (clifford1Dist.prob (u.1 i) : ℂ)) *
        (∏ k : Fin n₃, (clifford1Dist.prob (u.2 k) : ℂ))) *
      ∑ s : ThreeInterval n₁ n₂ n₃, ∑ s' : ThreeInterval n₁ n₂ n₃,
        (threeIntervalWeight s s' : ℂ) *
          (d2Arm1 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u * ρ *
            (d2Arm1 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u)ᴴ) s s *
          (d2Arm2 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u * ρ *
            (d2Arm2 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u)ᴴ) s' s') =
      invariantZD2 ρ :=
  d2_invariant_unbiased (fun _ => clifford1Dist) (fun _ => clifford1Dist)
    (fun _ => clifford1Op) (fun _ => clifford1Op)
    (fun _ => clifford1_isUnitary2Design) (fun _ => clifford1_isUnitary2Design) ρ

/-- Concrete, assumption-free 24-element single-qubit Clifford instantiation of the Klein-bottle
protocol (Appendix B.2 Eqs. (B5)–(B6), `c005`). -/
theorem clifford1_kleinBottle_invariant_unbiased {n₁ n₂ n₃ : ℕ}
    (ρ : Matrix (ThreeInterval n₁ n₂ n₃) (ThreeInterval n₁ n₂ n₃) ℂ) :
    (∑ u : (Fin n₁ → Clifford1) × (Fin n₃ → Clifford1),
      ((∏ i : Fin n₁, (clifford1Dist.prob (u.1 i) : ℂ)) *
        (∏ k : Fin n₃, (clifford1Dist.prob (u.2 k) : ℂ))) *
      ∑ s : ThreeInterval n₁ n₂ n₃, ∑ s' : ThreeInterval n₁ n₂ n₃,
        (threeIntervalWeight s s' : ℂ) *
          (kbArm1 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u * ρ *
            (kbArm1 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u)ᴴ) s s *
          (kbArm2 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u * ρ *
            (kbArm2 n₂ (fun _ => clifford1Op) (fun _ => clifford1Op) u)ᴴ) s' s') =
      invariantZKB ρ :=
  kleinBottle_invariant_unbiased (fun _ => clifford1Dist) (fun _ => clifford1Dist)
    (fun _ => clifford1Op) (fun _ => clifford1Op)
    (fun _ => clifford1_isUnitary2Design) (fun _ => clifford1_isUnitary2Design) ρ

end QatlibClassicalShadows.Papers.ElbenTopo19.TopologicalInvariants
