/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BrickShad23.VarianceAndCopies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Appendix C: Unitary 3-designs, Lemmas 7–8, and Proposition 9 for periodic brickwork

Formalizes [BrickShad23], Appendix C (pp. 21–24, Eqs. (60)–(73)):
1. **Lemma 8 (Eq. (66))**: Explicit 3-copy symmetric subspace projector
   `sym3Proj J = (1/6) ∑_{π ∈ S₃} P_π` on arbitrary finite dimension `d = |J|` and its exact
   third-copy partial trace `partialTrace3 (sym3Proj J) = ((d + 2) / 6) • (1 + swapOp J)`,
   specializing to `partialTrace3 (sym3Proj Brick) = 1 + swapOp Brick` for two qubits (`d = 4`).
2. **Pauli expansion of the flip operator (Eqs. (64) & (73))**:
   `swapOp (QubitWord n) = 2⁻ⁿ ∑_{w ∈ F₂^{2n}} W(w) ⊗ W(w)`, highlighting the qubit
   characteristic-2 self-adjointness `W(w)† = W(w)`.
3. **Unitary 3-designs & Lemma 7 (Eqs. (60)–(61))**: Defines `IsQubit3Design` and `IsBrick3Design`,
   proves that the explicit 24-element 1-qubit Clifford group (`localCliffordDist 1`) is a genuine
   unitary 3-design (`localClifford1_isQubit3Design`), and proves Lemma 7 Eqs. (60)–(61) for
   arbitrary `n ≥ 1` (`lemma7_pauli_twirl3`) and for 2-qubit bricks (`brick3Design_lemma7`).
4. **Proposition 9 (Eqs. (67)–(72))**: Using ONLY `IsBrick3Design` on each brickwork layer (no
   separate ensemble-invariance assumption), proves Eqs. (70)–(72) via Lemma 7 and Lemma 8:
   exact 3-copy contraction `Θ(W(u), W(v), W(v)) = δ_{u,0} · 2ⁿ · (v | S | v)` (including the
   explicit `P_sym³` → `Tr₃(P_sym³) = 1 + F` reduction of Eq. (72)), raw second moment
   `E[f_{W(v)}²] = (v | S | v)⁻¹`, centered variance
   `Var[f_{W(v)}] = (v | S | v)⁻¹ - (Re Tr(W(v) ρ))² ≤ (v | S | v)⁻¹`, and the resulting
   3-design shared-record median-of-means fresh-copy guarantee.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder Kronecker
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
open QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
open QatlibClassicalShadows.Papers.BrickShad23.VarianceAndCopies

namespace QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance

/-! ## Section 1: 3-copy operators, Sym³ projector, Lemma 8 (Eq. (66)) & Eq. (64) -/

/-- Three-copy Kronecker product `A ⊗ B ⊗ C` on `J × J × J`. -/
def kron3 {J : Type} (A B C : Matrix J J ℂ) : Matrix (J × J × J) (J × J × J) ℂ :=
  Matrix.of fun r c => A r.1 c.1 * B r.2.1 c.2.1 * C r.2.2 c.2.2

/-- Product `M ⊗ C` of a two-copy operator `M` on `J × J` and a one-copy operator `C` on `J`. -/
def kron21 {J : Type} (M : Matrix (J × J) (J × J) ℂ) (C : Matrix J J ℂ) :
    Matrix (J × J × J) (J × J × J) ℂ :=
  Matrix.of fun r c => M (r.1, r.2.1) (c.1, c.2.1) * C r.2.2 c.2.2

/-- Completely symmetric 3-copy projector `P_sym³ = (1/6) (1 + P₁₂ + P₁₃ + P₂₃ + P₁₂₃ + P₁₃₂)`
(Appendix C, Lemma 8). -/
def sym3Proj (J : Type) [DecidableEq J] : Matrix (J × J × J) (J × J × J) ℂ :=
  Matrix.of fun r c =>
    (1 / 6 : ℂ) *
      ((if (r.1, r.2.1, r.2.2) = c then (1 : ℂ) else 0) +
       (if (r.2.1, r.1, r.2.2) = c then (1 : ℂ) else 0) +
       (if (r.2.2, r.2.1, r.1) = c then (1 : ℂ) else 0) +
       (if (r.1, r.2.2, r.2.1) = c then (1 : ℂ) else 0) +
       (if (r.2.1, r.2.2, r.1) = c then (1 : ℂ) else 0) +
       (if (r.2.2, r.1, r.2.1) = c then (1 : ℂ) else 0))

/-- Partial trace over the third tensor copy `Tr₃ : L(J⊗³) → L(J⊗²)`. -/
def partialTrace3 {J : Type} [Fintype J] (M : Matrix (J × J × J) (J × J × J) ℂ) :
    Matrix (J × J) (J × J) ℂ :=
  Matrix.of fun r c => ∑ x : J, M (r.1, r.2, x) (c.1, c.2, x)

/-- Appendix C Lemma 8 Eq. (66): for any finite dimension `d = |J|`,
`Tr₃(P_sym³) = ((d + 2) / 6) · (1 + F)`. -/
theorem partialTrace3_sym3Proj (J : Type) [Fintype J] [DecidableEq J] :
    partialTrace3 (sym3Proj J) =
      (((Fintype.card J : ℂ) + 2) / 6) • ((1 : Matrix (J × J) (J × J) ℂ) + swapOp J) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTrace3, sym3Proj, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, swapOp, Prod.swap_prod_mk, smul_eq_mul, Prod.mk.injEq]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ _x : J, if a = a' ∧ b = b' ∧ True then (1 : ℂ) else 0) =
      (Fintype.card J : ℂ) * (if a = a' ∧ b = b' then (1 : ℂ) else 0) := by
    by_cases h : a = a' ∧ b = b' <;> simp [h]
  have h2 : (∑ _x : J, if b = a' ∧ a = b' ∧ True then (1 : ℂ) else 0) =
      (Fintype.card J : ℂ) * (if b = a' ∧ a = b' then (1 : ℂ) else 0) := by
    by_cases h : b = a' ∧ a = b' <;> simp [h]
  have h3 : (∑ x : J, if x = a' ∧ b = b' ∧ a = x then (1 : ℂ) else 0) =
      if a = a' ∧ b = b' then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = a' ∧ b = b' <;> simp [h]
    · intro x _ hx; have hne : a ≠ x := hx.symm; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h4 : (∑ x : J, if a = a' ∧ x = b' ∧ b = x then (1 : ℂ) else 0) =
      if a = a' ∧ b = b' then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases h : a = a' ∧ b = b' <;> simp [h]
    · intro x _ hx; have hne : b ≠ x := hx.symm; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h5 : (∑ x : J, if b = a' ∧ x = b' ∧ a = x then (1 : ℂ) else 0) =
      if b = a' ∧ a = b' then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : b = a' ∧ a = b' <;> simp [h]
    · intro x _ hx; have hne : a ≠ x := hx.symm; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h6 : (∑ x : J, if x = a' ∧ a = b' ∧ b = x then (1 : ℂ) else 0) =
      if b = a' ∧ a = b' then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases h : b = a' ∧ a = b' <;> simp [h]
    · intro x _ hx; have hne : b ≠ x := hx.symm; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Two-qubit specialization of Lemma 8 (`d = 4`): `Tr₃(P_sym³) = 1 + F`. -/
theorem partialTrace3_sym3Proj_brick :
    partialTrace3 (sym3Proj Brick) = (1 : Matrix (Brick × Brick) (Brick × Brick) ℂ) + swapOp Brick := by
  rw [partialTrace3_sym3Proj Brick]
  have hcard : Fintype.card Brick = 4 := by decide
  rw [hcard]
  norm_num

/-- Appendix C Eq. (64) & Eq. (73) (qubit characteristic-2 Pauli flip expansion):
`F = 2⁻ⁿ ∑_{w ∈ F₂^{2n}} W(w) ⊗ W(w)` because `W(w)† = W(w)` in characteristic 2. -/
theorem swapOp_eq_pauli_sum (n : ℕ) :
    swapOp (QubitWord n) =
      ((1 / (2 : ℂ) ^ n)) • ∑ w : PauliWord n, pauliOp w ⊗ₖ pauliOp w := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, pauliOp, smul_eq_mul]
  have hprod : (∑ w : PauliWord n,
      (∏ i : Fin n, pauli1 (w i) (a i) (c i)) * (∏ i : Fin n, pauli1 (w i) (b i) (d i))) =
      ∏ i : Fin n, ∑ p : Pauli1, pauli1 p (a i) (c i) * pauli1 p (b i) (d i) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun (i : Fin n) (p : Pauli1) =>
      pauli1 p (a i) (c i) * pauli1 p (b i) (d i)).symm
  rw [hprod]
  have h1 (x y z t : Fin 2) :
      (∑ p : Pauli1, pauli1 p x z * pauli1 p y t) =
        2 * (if y = z ∧ x = t then (1 : ℂ) else 0) := by
    have hcomp := pauli1_completeness y t z x
    have heq : (∑ p : Pauli1, pauli1 p x z * pauli1 p y t) =
        ∑ p : Pauli1, star (pauli1 p z x) * pauli1 p y t := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hh := congrFun (congrFun (pauli1_hermitian p) x) z
      simp only [Matrix.conjTranspose_apply] at hh
      rw [hh]
    rw [heq, hcomp]
    by_cases h1' : y = z <;> by_cases h2' : x = t <;> simp [h1', h2', eq_comm]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← mul_assoc, one_div, inv_mul_cancel₀ h2ne, one_mul]
  by_cases h : b = c ∧ a = d
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, ¬ (b i = c i ∧ a i = d i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-! ## Section 2: Unitary 3-designs, 24-element Clifford 3-design & Lemma 7 (Eqs. (60)–(61)) -/

/-- Exact third-moment operator `M_μ^{(3)}(A) = ∑_g μ(g) (U_g⊗³) A (U_g†⊗³)` (Eq. (41), `k = 3`). -/
def twirl3 {J G : Type} [Fintype J] [Fintype G] (μ : FinDist G) (U : G → Matrix J J ℂ)
    (A : Matrix (J × J × J) (J × J × J) ℂ) : Matrix (J × J × J) (J × J × J) ℂ :=
  ∑ g : G, (μ.prob g : ℂ) • (kron3 (U g) (U g) (U g) * A * kron3 (U g)ᴴ (U g)ᴴ (U g)ᴴ)

private theorem kron3_mul {J : Type} [Fintype J] (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix J J ℂ) :
    kron3 A₁ B₁ C₁ * kron3 A₂ B₂ C₂ = kron3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
  simp only [Matrix.mul_apply, kron3, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hinner (x1 : J) :
      (∑ p : J × J, (A₁ r1 x1 * B₁ r2 p.1 * C₁ r3 p.2) *
          (A₂ x1 c1 * B₂ p.1 c2 * C₂ p.2 c3)) =
        (A₁ r1 x1 * A₂ x1 c1) * (∑ x2 : J, B₁ r2 x2 * B₂ x2 c2) *
          (∑ x3 : J, C₁ r3 x3 * C₂ x3 c3) := by
    rw [Fintype.sum_prod_type]
    have h2 (x2 : J) :
        (∑ x3 : J, (A₁ r1 x1 * B₁ r2 x2 * C₁ r3 x3) * (A₂ x1 c1 * B₂ x2 c2 * C₂ x3 c3)) =
          (A₁ r1 x1 * A₂ x1 c1) * (B₁ r2 x2 * B₂ x2 c2) * (∑ x3 : J, C₁ r3 x3 * C₂ x3 c3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x3 _ => by ring
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hinner, ← Finset.sum_mul]

private theorem kron3_smul_left {J : Type} (s : ℂ) (A B C : Matrix J J ℂ) :
    kron3 (s • A) B C = s • kron3 A B C := by
  ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
  simp [kron3, mul_assoc]

private theorem kron3_smul_mid {J : Type} (s : ℂ) (A B C : Matrix J J ℂ) :
    kron3 A (s • B) C = s • kron3 A B C := by
  ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
  simp [kron3]; ring

private theorem kron3_smul_right {J : Type} (s : ℂ) (A B C : Matrix J J ℂ) :
    kron3 A B (s • C) = s • kron3 A B C := by
  ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
  simp [kron3]; ring

/-- Computational-basis projector `|x⟩⟨x|` on `J`. -/
def basisProj {J : Type} [DecidableEq J] (x : J) : Matrix J J ℂ :=
  Matrix.of fun a b => if a = x ∧ b = x then 1 else 0

/-- An `n`-qubit finite unitary 3-design (Appendix A Lemma 6 & Appendix C):
1. Unitary 2-design (`IsUnitary2Design μ U`),
2. Right-Pauli invariance of the third moment operator `M_μ^{(3)}`,
3. Symmetric-subspace 3-copy projector moment Eq. (42) (`k = 3`) for both `U` and `U†`. -/
structure IsQubit3Design {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ) : Prop where
  is2Design : IsUnitary2Design μ U
  rightPauli3 : ∀ (a : PauliWord n) (A : Matrix (QubitWord n × QubitWord n × QubitWord n)
      (QubitWord n × QubitWord n × QubitWord n) ℂ),
    twirl3 μ (fun g => U g * pauliOp a) A = twirl3 μ U A
  proj3 : ∀ x : QubitWord n,
    twirl3 μ U (kron3 (basisProj x) (basisProj x) (basisProj x)) =
      (6 / ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2))) • sym3Proj (QubitWord n)
  adjProj3 : ∀ x : QubitWord n,
    twirl3 μ (fun g => (U g)ᴴ) (kron3 (basisProj x) (basisProj x) (basisProj x)) =
      (6 / ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2))) • sym3Proj (QubitWord n)

/-- Appendix C Lemma 7 (Eqs. (60)–(61)): for EVERY `n ≥ 1`, ANY `n`-qubit unitary 3-design
`(μ, U)`, and ALL Pauli words `v, u ∈ F₂^{2n}`:
- if `u ≠ 0`, `M_μ^{(3)}(W(v)⊗² ⊗ W(u)) = 0`;
- if `u = 0` and `v = 0`, `M_μ^{(3)}(I⊗³) = I⊗³` (Eq. (61));
- if `u = 0` and `v ≠ 0`, `M_μ^{(3)}(W(v)⊗² ⊗ I) = (d² - 1)⁻¹ ((d F - I) ⊗ I)` (Eq. (60)). -/
theorem lemma7_pauli_twirl3 {n : ℕ} {G : Type} [Fintype G] (hn : 1 ≤ n)
    (μ : FinDist G) (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (h3 : IsQubit3Design μ U) (v u : PauliWord n) :
    twirl3 μ U (kron3 (pauliOp v) (pauliOp v) (pauliOp u)) =
      if u = pauliId n then
        if v = pauliId n then 1
        else (1 / (((2 : ℂ) ^ n) ^ 2 - 1)) •
          kron21 ((2 : ℂ) ^ n • swapOp (QubitWord n) - 1) 1
      else 0 := by
  by_cases hu : u = pauliId n
  · subst hu
    simp only [↓reduceIte, pauliOp_id]
    have hsplit : twirl3 μ U (kron3 (pauliOp v) (pauliOp v) 1) =
        kron21 (twirl2 μ U (pauliOp v ⊗ₖ pauliOp v)) 1 := by
      ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
      unfold twirl3 twirl2 kron21
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hUg : U g * 1 * (U g)ᴴ = 1 := by
        rw [Matrix.mul_one]
        exact mul_eq_one_comm.mp (h3.is2Design.1 g)
      have hL : (kron3 (U g) (U g) (U g) * kron3 (pauliOp v) (pauliOp v) 1 *
            kron3 (U g)ᴴ (U g)ᴴ (U g)ᴴ) (r1, r2, r3) (c1, c2, c3) =
          (U g * pauliOp v * (U g)ᴴ) r1 c1 * (U g * pauliOp v * (U g)ᴴ) r2 c2 *
            (1 : Matrix (QubitWord n) (QubitWord n) ℂ) r3 c3 := by
        rw [kron3_mul, kron3_mul, hUg]
        rfl
      have hR : ((U g ⊗ₖ U g) * (pauliOp v ⊗ₖ pauliOp v) * (U g ⊗ₖ U g)ᴴ) (r1, r2) (c1, c2) =
          (U g * pauliOp v * (U g)ᴴ) r1 c1 * (U g * pauliOp v * (U g)ᴴ) r2 c2 := by
        have hdag : (U g ⊗ₖ U g)ᴴ = (U g)ᴴ ⊗ₖ (U g)ᴴ := by
          ext ⟨a, b⟩ ⟨x, y⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        rw [hdag, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        rfl
      rw [hL, hR]
      ring
    rw [hsplit, unitary2Design_eq43 hn μ U h3.is2Design v v]
    simp only [↓reduceIte]
    split_ifs with hv
    · ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
      simp only [kron21, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : r1 = c1 <;> by_cases h2 : r2 = c2 <;> by_cases h3' : r3 = c3 <;>
        simp [h1, h2, h3']
    · ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
      simp [kron21, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · rw [ite_eq_right hu]
    obtain ⟨a, ha⟩ := pauliOp_exists_anticomm hu
    have ha_id : pauliSympSign a (pauliId n) = 1 := by
      unfold pauliSympSign
      refine Finset.prod_eq_one fun i _ => ?_
      simp [pauliId, pauliId1, symp1, pSign]
    rw [ha_id, mul_one] at ha
    have hstep := h3.rightPauli3 a (kron3 (pauliOp v) (pauliOp v) (pauliOp u))
    have hconj : twirl3 μ (fun g => U g * pauliOp a)
        (kron3 (pauliOp v) (pauliOp v) (pauliOp u)) =
        -twirl3 μ U (kron3 (pauliOp v) (pauliOp v) (pauliOp u)) := by
      unfold twirl3
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← smul_neg]
      congr 1
      have hsq : pauliSympSign a v * pauliSympSign a v = 1 := by
        unfold pauliSympSign
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        cases symp1 (a i) (v i) <;> simp [pSign]
      have hmid : kron3 (pauliOp a) (pauliOp a) (pauliOp a) *
            kron3 (pauliOp v) (pauliOp v) (pauliOp u) *
            kron3 (pauliOp a)ᴴ (pauliOp a)ᴴ (pauliOp a)ᴴ =
          -(kron3 (pauliOp v) (pauliOp v) (pauliOp u)) := by
        rw [kron3_mul, kron3_mul, pauliOp_conj a v, pauliOp_conj a u, ha,
          kron3_smul_left, kron3_smul_mid, kron3_smul_right, smul_smul, smul_smul]
        rw [hsq, one_mul, neg_one_smul]
      have hsplit1 : kron3 (U g * pauliOp a) (U g * pauliOp a) (U g * pauliOp a) =
          kron3 (U g) (U g) (U g) * kron3 (pauliOp a) (pauliOp a) (pauliOp a) :=
        (kron3_mul _ _ _ _ _ _).symm
      have hsplit2 : kron3 (U g * pauliOp a)ᴴ (U g * pauliOp a)ᴴ (U g * pauliOp a)ᴴ =
          kron3 (pauliOp a)ᴴ (pauliOp a)ᴴ (pauliOp a)ᴴ * kron3 (U g)ᴴ (U g)ᴴ (U g)ᴴ := by
        simp only [Matrix.conjTranspose_mul]
        exact (kron3_mul _ _ _ _ _ _).symm
      rw [hsplit1, hsplit2]
      calc
        kron3 (U g) (U g) (U g) * kron3 (pauliOp a) (pauliOp a) (pauliOp a) *
            kron3 (pauliOp v) (pauliOp v) (pauliOp u) *
            (kron3 (pauliOp a)ᴴ (pauliOp a)ᴴ (pauliOp a)ᴴ * kron3 (U g)ᴴ (U g)ᴴ (U g)ᴴ)
            = kron3 (U g) (U g) (U g) *
                (kron3 (pauliOp a) (pauliOp a) (pauliOp a) *
                  kron3 (pauliOp v) (pauliOp v) (pauliOp u) *
                  kron3 (pauliOp a)ᴴ (pauliOp a)ᴴ (pauliOp a)ᴴ) *
                kron3 (U g)ᴴ (U g)ᴴ (U g)ᴴ := by simp only [Matrix.mul_assoc]
        _ = kron3 (U g) (U g) (U g) * (-(kron3 (pauliOp v) (pauliOp v) (pauliOp u))) *
              kron3 (U g)ᴴ (U g)ᴴ (U g)ᴴ := by rw [hmid]
        _ = -(kron3 (U g) (U g) (U g) * kron3 (pauliOp v) (pauliOp v) (pauliOp u) *
              kron3 (U g)ᴴ (U g)ᴴ (U g)ᴴ) := by simp
    have hself : twirl3 μ U (kron3 (pauliOp v) (pauliOp v) (pauliOp u)) =
        -twirl3 μ U (kron3 (pauliOp v) (pauliOp v) (pauliOp u)) := hstep.symm.trans hconj
    ext r c
    have hc := congrFun (congrFun hself r) c
    simp only [Matrix.neg_apply, Matrix.zero_apply] at hc ⊢
    linear_combination (1 / 2 : ℂ) * hc

/-! ### Concrete 24-element 1-qubit Clifford 3-design (`localCliffordDist 1`) -/

private theorem inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, h2]
  norm_num

private theorem sym3Proj_fin2_pauli :
    (1 / 4 : ℂ) • sym3Proj (Fin 2) =
      (1 / 24 : ℂ) • ((3 : ℂ) • kron3 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
        ((kron3 (pauli1 (false, true)) (pauli1 (false, true)) 1 +
          kron3 (pauli1 (false, true)) 1 (pauli1 (false, true)) +
          kron3 1 (pauli1 (false, true)) (pauli1 (false, true))) +
         (kron3 (pauli1 (true, false)) (pauli1 (true, false)) 1 +
          kron3 (pauli1 (true, false)) 1 (pauli1 (true, false)) +
          kron3 1 (pauli1 (true, false)) (pauli1 (true, false))) +
         (kron3 (pauli1 (true, true)) (pauli1 (true, true)) 1 +
          kron3 (pauli1 (true, true)) 1 (pauli1 (true, true)) +
          kron3 1 (pauli1 (true, true)) (pauli1 (true, true))))) := by
  have hswap (a b c d : Fin 2) :
      (1 : Matrix (Fin 2) (Fin 2) ℂ) a c * (1 : Matrix (Fin 2) (Fin 2) ℂ) b d +
      pauli1 (false, true) a c * pauli1 (false, true) b d +
      pauli1 (true, false) a c * pauli1 (true, false) b d +
      pauli1 (true, true) a c * pauli1 (true, true) b d =
      2 * (if a = d ∧ b = c then (1 : ℂ) else 0) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [pauli1] <;> norm_num
  have hpigeon : ∀ a1 a2 a3 b1 b2 b3 : Fin 2,
      ((if (a1, a2, a3) = (b1, b2, b3) then (1 : ℤ) else 0) +
       (if (a2, a1, a3) = (b1, b2, b3) then 1 else 0) +
       (if (a3, a2, a1) = (b1, b2, b3) then 1 else 0) +
       (if (a1, a3, a2) = (b1, b2, b3) then 1 else 0) +
       (if (a2, a3, a1) = (b1, b2, b3) then 1 else 0) +
       (if (a3, a1, a2) = (b1, b2, b3) then 1 else 0)) =
      2 * ((if a1 = b2 ∧ a2 = b1 ∧ a3 = b3 then (1 : ℤ) else 0) +
           (if a1 = b3 ∧ a3 = b1 ∧ a2 = b2 then 1 else 0) +
           (if a2 = b3 ∧ a3 = b2 ∧ a1 = b1 then 1 else 0)) := by
    decide
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, sym3Proj, kron3, Matrix.of_apply, smul_eq_mul]
  have hp : ((if (a1, a2, a3) = (b1, b2, b3) then (1 : ℂ) else 0) +
       (if (a2, a1, a3) = (b1, b2, b3) then 1 else 0) +
       (if (a3, a2, a1) = (b1, b2, b3) then 1 else 0) +
       (if (a1, a3, a2) = (b1, b2, b3) then 1 else 0) +
       (if (a2, a3, a1) = (b1, b2, b3) then 1 else 0) +
       (if (a3, a1, a2) = (b1, b2, b3) then 1 else 0)) =
      2 * ((if a1 = b2 ∧ a2 = b1 ∧ a3 = b3 then (1 : ℂ) else 0) +
           (if a1 = b3 ∧ a3 = b1 ∧ a2 = b2 then 1 else 0) +
           (if a2 = b3 ∧ a3 = b2 ∧ a1 = b1 then 1 else 0)) := by
    exact_mod_cast hpigeon a1 a2 a3 b1 b2 b3
  have hd1 : (if a1 = b2 ∧ a2 = b1 ∧ a3 = b3 then (1 : ℂ) else 0) =
      (if a1 = b2 ∧ a2 = b1 then (1 : ℂ) else 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a3 b3 := by
    by_cases h1 : a1 = b2 ∧ a2 = b1 <;> by_cases h2 : a3 = b3 <;> simp [Matrix.one_apply, h1, h2]
  have hd2 : (if a1 = b3 ∧ a3 = b1 ∧ a2 = b2 then (1 : ℂ) else 0) =
      (if a1 = b3 ∧ a3 = b1 then (1 : ℂ) else 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a2 b2 := by
    by_cases h1 : a1 = b3 ∧ a3 = b1 <;> by_cases h2 : a2 = b2 <;> simp [Matrix.one_apply, h1, h2]
  have hd3 : (if a2 = b3 ∧ a3 = b2 ∧ a1 = b1 then (1 : ℂ) else 0) =
      (if a2 = b3 ∧ a3 = b2 then (1 : ℂ) else 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a1 b1 := by
    by_cases h1 : a2 = b3 ∧ a3 = b2 <;> by_cases h2 : a1 = b1 <;> simp [Matrix.one_apply, h1, h2]
  rw [hp, hd1, hd2, hd3]
  have hm12 := congrArg (· * (1 : Matrix (Fin 2) (Fin 2) ℂ) a3 b3) (hswap a1 a2 b1 b2)
  have hm13 := congrArg (· * (1 : Matrix (Fin 2) (Fin 2) ℂ) a2 b2) (hswap a1 a3 b1 b3)
  have hm23 := congrArg (· * (1 : Matrix (Fin 2) (Fin 2) ℂ) a1 b1) (hswap a2 a3 b2 b3)
  linear_combination -(1 / 24 : ℂ) * hm12 - (1 / 24 : ℂ) * hm13 - (1 / 24 : ℂ) * hm23

private theorem pauli1_twirl3_pauli_proj (w : Pauli1) (hw : w ≠ pauliId1) (s : ℂ) (hs : s ^ 2 = 1) :
    let P := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + s • pauli1 w)
    ∑ p : Pauli1, kron3 (pauli1 p * P * (pauli1 p)ᴴ)
        (pauli1 p * P * (pauli1 p)ᴴ)
        (pauli1 p * P * (pauli1 p)ᴴ) =
      (1 / 2 : ℂ) • (kron3 1 1 1 +
        kron3 (pauli1 w) (pauli1 w) 1 +
        kron3 (pauli1 w) 1 (pauli1 w) +
        kron3 1 (pauli1 w) (pauli1 w)) := by
  dsimp only
  have hconj (p : Pauli1) :
      pauli1 p * ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + s • pauli1 w)) * (pauli1 p)ᴴ =
        (1 / 2 : ℂ) • (1 + (s * pSign (symp1 p w)) • pauli1 w) := by
    have hpu : pauli1 p * (pauli1 p)ᴴ = 1 := by
      rw [pauli1_hermitian, pauli1_sq]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hpu,
      Matrix.mul_smul, Matrix.smul_mul, pauli1_conj p w, smul_smul]
  simp_rw [hconj]
  have hsum1 : (∑ p : Pauli1, pSign (symp1 p w)) = 0 := by
    rcases w with ⟨wz, wx⟩
    cases wz <;> cases wx
    · exact absurd rfl hw
    · simp [Fintype.sum_prod_type, symp1, pSign]
    · simp [Fintype.sum_prod_type, symp1, pSign]
    · simp [Fintype.sum_prod_type, symp1, pSign]
  have hsum2 : (∑ p : Pauli1, pSign (symp1 p w) ^ 2) = 4 := by
    rcases w with ⟨wz, wx⟩
    cases wz <;> cases wx <;> simp [symp1, pSign]
  have hsum3 : (∑ p : Pauli1, pSign (symp1 p w) ^ 3) = 0 := by
    rcases w with ⟨wz, wx⟩
    cases wz <;> cases wx
    · exact absurd rfl hw
    · simp [Fintype.sum_prod_type, symp1, pSign]; norm_num
    · simp [Fintype.sum_prod_type, symp1, pSign]; norm_num
    · simp [Fintype.sum_prod_type, symp1, pSign]; norm_num
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp only [Matrix.sum_apply, kron3, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  set I1 := (1 : Matrix (Fin 2) (Fin 2) ℂ) a1 b1
  set I2 := (1 : Matrix (Fin 2) (Fin 2) ℂ) a2 b2
  set I3 := (1 : Matrix (Fin 2) (Fin 2) ℂ) a3 b3
  set W1 := pauli1 w a1 b1
  set W2 := pauli1 w a2 b2
  set W3 := pauli1 w a3 b3
  have hexp (p : Pauli1) :
      (1 / 2 : ℂ) * (I1 + s * pSign (symp1 p w) * W1) *
        ((1 / 2 : ℂ) * (I2 + s * pSign (symp1 p w) * W2)) *
        ((1 / 2 : ℂ) * (I3 + s * pSign (symp1 p w) * W3)) =
      (1 / 8 : ℂ) * (I1 * I2 * I3) +
        (1 / 8 : ℂ) * s * (W1 * I2 * I3 + I1 * W2 * I3 + I1 * I2 * W3) * pSign (symp1 p w) +
        (1 / 8 : ℂ) * s ^ 2 * (W1 * W2 * I3 + W1 * I2 * W3 + I1 * W2 * W3) *
          pSign (symp1 p w) ^ 2 +
        (1 / 8 : ℂ) * s ^ 3 * (W1 * W2 * W3) * pSign (symp1 p w) ^ 3 := by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hsum2, hsum3, hs]
  have hcard : (Finset.univ : Finset Pauli1).card = 4 := by decide
  simp only [Finset.sum_const, hcard, nsmul_eq_mul]
  ring

private theorem basisProj_fin2_eq (x : Fin 2) :
    basisProj x = (1 / 2 : ℂ) •
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (if x = 0 then (1 : ℂ) else -1) • pauli1 (true, false)) := by
  fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [basisProj, pauli1] <;> norm_num

private theorem cliffordRep_conj_Z :
    cliffordRep 0 * pauli1 (true, false) * (cliffordRep 0)ᴴ = pauli1 (true, false) ∧
    cliffordRep 1 * pauli1 (true, false) * (cliffordRep 1)ᴴ = pauli1 (true, true) ∧
    cliffordRep 2 * pauli1 (true, false) * (cliffordRep 2)ᴴ = pauli1 (false, true) ∧
    cliffordRep 3 * pauli1 (true, false) * (cliffordRep 3)ᴴ = pauli1 (false, true) ∧
    cliffordRep 4 * pauli1 (true, false) * (cliffordRep 4)ᴴ = -pauli1 (true, true) ∧
    cliffordRep 5 * pauli1 (true, false) * (cliffordRep 5)ᴴ = pauli1 (true, false) := by
  have h1 : hadamard1 * pauli1 (true, false) * hadamard1ᴴ = pauli1 (false, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination 2 * inv_sqrt2_sq
    · linear_combination 2 * inv_sqrt2_sq
  have h2 : hadamard1 * pauli1 (false, true) * hadamard1ᴴ = pauli1 (true, false) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination 2 * inv_sqrt2_sq
    · linear_combination -2 * inv_sqrt2_sq
  have h3 : hadamard1 * pauli1 (true, true) * hadamard1ᴴ = -pauli1 (true, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination (2 * Complex.I) * inv_sqrt2_sq
    · linear_combination (-2 * Complex.I) * inv_sqrt2_sq
  have s1 : phaseS1 * pauli1 (false, true) * phaseS1ᴴ = pauli1 (true, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseS1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have s2 : phaseS1 * pauli1 (true, true) * phaseS1ᴴ = -pauli1 (false, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseS1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have cZ : cycleC1 * pauli1 (true, false) * cycleC1ᴴ = pauli1 (true, true) := by
    unfold cycleC1
    rw [Matrix.conjTranspose_mul]
    calc
      phaseS1 * hadamard1 * pauli1 (true, false) * (hadamard1ᴴ * phaseS1ᴴ)
          = phaseS1 * (hadamard1 * pauli1 (true, false) * hadamard1ᴴ) * phaseS1ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = phaseS1 * pauli1 (false, true) * phaseS1ᴴ := by rw [h1]
      _ = pauli1 (true, true) := s1
  have cY : cycleC1 * pauli1 (true, true) * cycleC1ᴴ = pauli1 (false, true) := by
    unfold cycleC1
    rw [Matrix.conjTranspose_mul]
    calc
      phaseS1 * hadamard1 * pauli1 (true, true) * (hadamard1ᴴ * phaseS1ᴴ)
          = phaseS1 * (hadamard1 * pauli1 (true, true) * hadamard1ᴴ) * phaseS1ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = -(phaseS1 * pauli1 (true, true) * phaseS1ᴴ) := by rw [h3]; simp
      _ = pauli1 (false, true) := by rw [s2, neg_neg]
  have c2Z : (cycleC1 * cycleC1) * pauli1 (true, false) * (cycleC1 * cycleC1)ᴴ =
      pauli1 (false, true) := by
    rw [Matrix.conjTranspose_mul]
    calc
      cycleC1 * cycleC1 * pauli1 (true, false) * (cycleC1ᴴ * cycleC1ᴴ)
          = cycleC1 * (cycleC1 * pauli1 (true, false) * cycleC1ᴴ) * cycleC1ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = cycleC1 * pauli1 (true, true) * cycleC1ᴴ := by rw [cZ]
      _ = pauli1 (false, true) := cY
  refine ⟨by simp [cliffordRep], cZ, c2Z, h1, ?_, ?_⟩
  · simp only [cliffordRep, Matrix.conjTranspose_mul]
    calc
      hadamard1 * cycleC1 * pauli1 (true, false) * (cycleC1ᴴ * hadamard1ᴴ)
          = hadamard1 * (cycleC1 * pauli1 (true, false) * cycleC1ᴴ) * hadamard1ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = hadamard1 * pauli1 (true, true) * hadamard1ᴴ := by rw [cZ]
      _ = -pauli1 (true, true) := h3
  · simp only [cliffordRep]
    rw [Matrix.conjTranspose_mul]
    calc
      hadamard1 * (cycleC1 * cycleC1) * pauli1 (true, false) *
          ((cycleC1 * cycleC1)ᴴ * hadamard1ᴴ)
          = hadamard1 * ((cycleC1 * cycleC1) * pauli1 (true, false) *
              (cycleC1 * cycleC1)ᴴ) * hadamard1ᴴ := by simp only [Matrix.mul_assoc]
      _ = hadamard1 * pauli1 (false, true) * hadamard1ᴴ := by rw [c2Z]
      _ = pauli1 (true, false) := h2

private theorem cliffordRep_adj_conj_Z :
    (cliffordRep 0)ᴴ * pauli1 (true, false) * cliffordRep 0 = pauli1 (true, false) ∧
    (cliffordRep 1)ᴴ * pauli1 (true, false) * cliffordRep 1 = pauli1 (false, true) ∧
    (cliffordRep 2)ᴴ * pauli1 (true, false) * cliffordRep 2 = pauli1 (true, true) ∧
    (cliffordRep 3)ᴴ * pauli1 (true, false) * cliffordRep 3 = pauli1 (false, true) ∧
    (cliffordRep 4)ᴴ * pauli1 (true, false) * cliffordRep 4 = pauli1 (true, true) ∧
    (cliffordRep 5)ᴴ * pauli1 (true, false) * cliffordRep 5 = pauli1 (true, false) := by
  have hH : hadamard1ᴴ = hadamard1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard1, Matrix.conjTranspose_apply]
  have h1 : hadamard1 * pauli1 (true, false) * hadamard1 = pauli1 (false, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard1, pauli1, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination 2 * inv_sqrt2_sq
    · linear_combination 2 * inv_sqrt2_sq
  have h2 : hadamard1 * pauli1 (false, true) * hadamard1 = pauli1 (true, false) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard1, pauli1, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination 2 * inv_sqrt2_sq
    · linear_combination -2 * inv_sqrt2_sq
  have h3 : hadamard1 * pauli1 (true, true) * hadamard1 = -pauli1 (true, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard1, pauli1, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (2 * Complex.I) * inv_sqrt2_sq
    · linear_combination (-2 * Complex.I) * inv_sqrt2_sq
  have sZ : phaseS1ᴴ * pauli1 (true, false) * phaseS1 = pauli1 (true, false) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseS1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have sX : phaseS1ᴴ * pauli1 (false, true) * phaseS1 = -pauli1 (true, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseS1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have sY : phaseS1ᴴ * pauli1 (true, true) * phaseS1 = pauli1 (false, true) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseS1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have cZ : cycleC1ᴴ * pauli1 (true, false) * cycleC1 = pauli1 (false, true) := by
    unfold cycleC1
    rw [Matrix.conjTranspose_mul, hH]
    calc
      hadamard1 * phaseS1ᴴ * pauli1 (true, false) * (phaseS1 * hadamard1)
          = hadamard1 * (phaseS1ᴴ * pauli1 (true, false) * phaseS1) * hadamard1 := by
        simp only [Matrix.mul_assoc]
      _ = hadamard1 * pauli1 (true, false) * hadamard1 := by rw [sZ]
      _ = pauli1 (false, true) := h1
  have cX : cycleC1ᴴ * pauli1 (false, true) * cycleC1 = pauli1 (true, true) := by
    unfold cycleC1
    rw [Matrix.conjTranspose_mul, hH]
    calc
      hadamard1 * phaseS1ᴴ * pauli1 (false, true) * (phaseS1 * hadamard1)
          = hadamard1 * (phaseS1ᴴ * pauli1 (false, true) * phaseS1) * hadamard1 := by
        simp only [Matrix.mul_assoc]
      _ = -(hadamard1 * pauli1 (true, true) * hadamard1) := by rw [sX]; simp
      _ = pauli1 (true, true) := by rw [h3, neg_neg]
  have cY : cycleC1ᴴ * pauli1 (true, true) * cycleC1 = pauli1 (true, false) := by
    unfold cycleC1
    rw [Matrix.conjTranspose_mul, hH]
    calc
      hadamard1 * phaseS1ᴴ * pauli1 (true, true) * (phaseS1 * hadamard1)
          = hadamard1 * (phaseS1ᴴ * pauli1 (true, true) * phaseS1) * hadamard1 := by
        simp only [Matrix.mul_assoc]
      _ = hadamard1 * pauli1 (false, true) * hadamard1 := by rw [sY]
      _ = pauli1 (true, false) := h2
  refine ⟨by simp [cliffordRep], cZ, ?_, by simp [cliffordRep, hH, h1], ?_, ?_⟩
  · simp only [cliffordRep, Matrix.conjTranspose_mul]
    calc
      cycleC1ᴴ * cycleC1ᴴ * pauli1 (true, false) * (cycleC1 * cycleC1)
          = cycleC1ᴴ * (cycleC1ᴴ * pauli1 (true, false) * cycleC1) * cycleC1 := by
        simp only [Matrix.mul_assoc]
      _ = cycleC1ᴴ * pauli1 (false, true) * cycleC1 := by rw [cZ]
      _ = pauli1 (true, true) := cX
  · simp only [cliffordRep, Matrix.conjTranspose_mul, hH]
    calc
      cycleC1ᴴ * hadamard1 * pauli1 (true, false) * (hadamard1 * cycleC1)
          = cycleC1ᴴ * (hadamard1 * pauli1 (true, false) * hadamard1) * cycleC1 := by
        simp only [Matrix.mul_assoc]
      _ = cycleC1ᴴ * pauli1 (false, true) * cycleC1 := by rw [h1]
      _ = pauli1 (true, true) := cX
  · simp only [cliffordRep, Matrix.conjTranspose_mul, hH]
    calc
      cycleC1ᴴ * cycleC1ᴴ * hadamard1 * pauli1 (true, false) * (hadamard1 * (cycleC1 * cycleC1))
          = cycleC1ᴴ * (cycleC1ᴴ * (hadamard1 * pauli1 (true, false) * hadamard1) * cycleC1) *
              cycleC1 := by simp only [Matrix.mul_assoc]
      _ = cycleC1ᴴ * (cycleC1ᴴ * pauli1 (false, true) * cycleC1) * cycleC1 := by rw [h1]
      _ = cycleC1ᴴ * pauli1 (true, true) * cycleC1 := by rw [cX]
      _ = pauli1 (true, false) := cY

private theorem cliffordRep_unitary_pair (r : Fin 6) :
    cliffordRep r * (cliffordRep r)ᴴ = 1 ∧ (cliffordRep r)ᴴ * cliffordRep r = 1 := by
  have hu := clifford1Op_unitary (r, pauliId1)
  have hid : pauli1 pauliId1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliId1, pauli1]
  simp only [clifford1Op, hid, Matrix.mul_one] at hu
  exact ⟨mul_eq_one_comm.mp hu, hu⟩

private theorem clifford1_twirl3_basisProj (x : Fin 2) :
    twirl3 clifford1Dist clifford1Op (kron3 (basisProj x) (basisProj x) (basisProj x)) =
      (1 / 4 : ℂ) • sym3Proj (Fin 2) := by
  unfold twirl3
  simp only [clifford1Dist, ← Finset.smul_sum]
  rw [Fintype.sum_prod_type]
  have hs : (if x = 0 then (1 : ℂ) else -1) ^ 2 = 1 := by fin_cases x <;> norm_num
  have hinner (r : Fin 6) :
      (∑ p : Pauli1, kron3 (clifford1Op (r, p)) (clifford1Op (r, p)) (clifford1Op (r, p)) *
          kron3 (basisProj x) (basisProj x) (basisProj x) *
          kron3 (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ) =
        (1 / 2 : ℂ) • (kron3 1 1 1 +
          kron3 (cliffordRep r * pauli1 (true, false) * (cliffordRep r)ᴴ)
                (cliffordRep r * pauli1 (true, false) * (cliffordRep r)ᴴ) 1 +
          kron3 (cliffordRep r * pauli1 (true, false) * (cliffordRep r)ᴴ) 1
                (cliffordRep r * pauli1 (true, false) * (cliffordRep r)ᴴ) +
          kron3 1 (cliffordRep r * pauli1 (true, false) * (cliffordRep r)ᴴ)
                (cliffordRep r * pauli1 (true, false) * (cliffordRep r)ᴴ)) := by
    have hterm (p : Pauli1) :
        kron3 (clifford1Op (r, p)) (clifford1Op (r, p)) (clifford1Op (r, p)) *
          kron3 (basisProj x) (basisProj x) (basisProj x) *
          kron3 (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ =
        kron3 (cliffordRep r) (cliffordRep r) (cliffordRep r) *
          kron3 (pauli1 p * basisProj x * (pauli1 p)ᴴ)
                (pauli1 p * basisProj x * (pauli1 p)ᴴ)
                (pauli1 p * basisProj x * (pauli1 p)ᴴ) *
          kron3 (cliffordRep r)ᴴ (cliffordRep r)ᴴ (cliffordRep r)ᴴ := by
      rw [kron3_mul, kron3_mul, kron3_mul, kron3_mul]
      unfold clifford1Op
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, basisProj_fin2_eq x,
      pauli1_twirl3_pauli_proj (true, false) (by decide) _ hs, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hru : cliffordRep r * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (cliffordRep r)ᴴ = 1 := by
      rw [Matrix.mul_one]; exact (cliffordRep_unitary_pair r).1
    simp only [Matrix.mul_add, Matrix.add_mul, kron3_mul, hru]
  simp_rw [hinner]
  rw [Fin.sum_univ_six, cliffordRep_conj_Z.1, cliffordRep_conj_Z.2.1,
    cliffordRep_conj_Z.2.2.1, cliffordRep_conj_Z.2.2.2.1, cliffordRep_conj_Z.2.2.2.2.1,
    cliffordRep_conj_Z.2.2.2.2.2]
  have hneg (W : Matrix (Fin 2) (Fin 2) ℂ) :
      kron3 (-W) (-W) 1 = kron3 W W 1 ∧
      kron3 (-W) 1 (-W) = kron3 W 1 W ∧
      kron3 1 (-W) (-W) = kron3 1 W W := by
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩ <;> simp [kron3]
  rw [(hneg _).1, (hneg _).2.1, (hneg _).2.2, sym3Proj_fin2_pauli]
  ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

private theorem clifford1_adj_twirl3_basisProj (x : Fin 2) :
    twirl3 clifford1Dist (fun g => (clifford1Op g)ᴴ)
        (kron3 (basisProj x) (basisProj x) (basisProj x)) =
      (1 / 4 : ℂ) • sym3Proj (Fin 2) := by
  unfold twirl3
  simp only [clifford1Dist, ← Finset.smul_sum]
  rw [Fintype.sum_prod_type]
  have hs : (if x = 0 then (1 : ℂ) else -1) ^ 2 = 1 := by fin_cases x <;> norm_num
  have hinner (r : Fin 6) (w : Pauli1) (hw : w ≠ pauliId1)
      (hconj : (cliffordRep r)ᴴ * pauli1 (true, false) * cliffordRep r = pauli1 w) :
      (∑ p : Pauli1, kron3 (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ *
          kron3 (basisProj x) (basisProj x) (basisProj x) *
          kron3 ((clifford1Op (r, p))ᴴ)ᴴ ((clifford1Op (r, p))ᴴ)ᴴ ((clifford1Op (r, p))ᴴ)ᴴ) =
        (1 / 2 : ℂ) • (kron3 1 1 1 +
          kron3 (pauli1 w) (pauli1 w) 1 +
          kron3 (pauli1 w) 1 (pauli1 w) +
          kron3 1 (pauli1 w) (pauli1 w)) := by
    have hR : (cliffordRep r)ᴴ * basisProj x * cliffordRep r =
        (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (if x = 0 then (1 : ℂ) else -1) • pauli1 w) := by
      rw [basisProj_fin2_eq x, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, (cliffordRep_unitary_pair r).2, Matrix.mul_smul, Matrix.smul_mul, hconj]
    have hterm (p : Pauli1) :
        kron3 (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ (clifford1Op (r, p))ᴴ *
          kron3 (basisProj x) (basisProj x) (basisProj x) *
          kron3 ((clifford1Op (r, p))ᴴ)ᴴ ((clifford1Op (r, p))ᴴ)ᴴ ((clifford1Op (r, p))ᴴ)ᴴ =
        kron3 (pauli1 p * ((cliffordRep r)ᴴ * basisProj x * cliffordRep r) * (pauli1 p)ᴴ)
              (pauli1 p * ((cliffordRep r)ᴴ * basisProj x * cliffordRep r) * (pauli1 p)ᴴ)
              (pauli1 p * ((cliffordRep r)ᴴ * basisProj x * cliffordRep r) * (pauli1 p)ᴴ) := by
      rw [kron3_mul, kron3_mul]
      unfold clifford1Op
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, pauli1_hermitian,
        Matrix.mul_assoc]
    simp_rw [hterm, hR]
    exact pauli1_twirl3_pauli_proj w hw _ hs
  rw [Fin.sum_univ_six,
    hinner 0 (true, false) (by decide) cliffordRep_adj_conj_Z.1,
    hinner 1 (false, true) (by decide) cliffordRep_adj_conj_Z.2.1,
    hinner 2 (true, true) (by decide) cliffordRep_adj_conj_Z.2.2.1,
    hinner 3 (false, true) (by decide) cliffordRep_adj_conj_Z.2.2.2.1,
    hinner 4 (true, true) (by decide) cliffordRep_adj_conj_Z.2.2.2.2.1,
    hinner 5 (true, false) (by decide) cliffordRep_adj_conj_Z.2.2.2.2.2,
    sym3Proj_fin2_pauli]
  ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

/-- Concrete instantiation of `IsQubit3Design`: our explicit 24-element single-qubit Clifford
ensemble `localCliffordDist 1` is a genuine 1-qubit unitary 3-design. -/
theorem localClifford1_isQubit3Design :
    IsQubit3Design (localCliffordDist 1) localCliffordOp := by
  let eq1 : QubitWord 1 ≃ Fin 2 :=
    { toFun := fun x => x 0
      invFun := fun b _ => b
      left_inv := fun x => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  let eqG : (Fin 1 → Clifford1) ≃ Clifford1 :=
    { toFun := fun g => g 0
      invFun := fun c _ => c
      left_inv := fun g => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  have hop (g : Fin 1 → Clifford1) (x y : QubitWord 1) :
      localCliffordOp g x y = clifford1Op (eqG g) (eq1 x) (eq1 y) := by
    simp [localCliffordOp, eqG, eq1]
  have hprob (g : Fin 1 → Clifford1) :
      (localCliffordDist 1).prob g = clifford1Dist.prob (eqG g) := by
    simp [localCliffordDist, clifford1Dist]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨localCliffordOp_unitary, ?_⟩
    intro A
    let A1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun r c => A (eq1.symm r.1, eq1.symm r.2) (eq1.symm c.1, eq1.symm c.2)
    have h2 := clifford1_isUnitary2Design.2 A1
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    have hcomp := congrFun (congrFun h2 (eq1 r1, eq1 r2)) (eq1 c1, eq1 c2)
    have hL : twirl2 (localCliffordDist 1) localCliffordOp A (r1, r2) (c1, c2) =
        twirl2 clifford1Dist clifford1Op A1 (eq1 r1, eq1 r2) (eq1 c1, eq1 c2) := by
      unfold twirl2
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Fintype.sum_equiv eqG _ _ fun g => ?_
      rw [hprob g]
      congr 1
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, hop]
      refine Fintype.sum_equiv (Equiv.prodCongr eq1 eq1) _ _ fun p => ?_
      simp only [Equiv.prodCongr_apply]
      congr 1
      refine Fintype.sum_equiv (Equiv.prodCongr eq1 eq1) _ _ fun q => ?_
      simp [A1]
    have hR : haarTwirl2 A (r1, r2) (c1, c2) =
        haarTwirl2 A1 (eq1 r1, eq1 r2) (eq1 c1, eq1 c2) := by
      have hcard : Fintype.card (QubitWord 1) = Fintype.card (Fin 2) := Fintype.card_congr eq1
      have htr : A.trace = A1.trace := by
        simp only [Matrix.trace, Matrix.diag]
        exact Fintype.sum_equiv (Equiv.prodCongr eq1 eq1) _ _ fun ⟨a, b⟩ => by simp [A1]
      have hsw : swapTrace A = swapTrace A1 := by
        unfold swapTrace
        exact Fintype.sum_equiv (Equiv.prodCongr eq1 eq1) _ _ fun ⟨a, b⟩ => by simp [A1]
      unfold haarTwirl2
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, swapOp, Matrix.of_apply,
        Prod.swap_prod_mk, Prod.mk.injEq, smul_eq_mul, hcard, htr, hsw]
      have hi1 : (r1 = c1 ∧ r2 = c2) ↔ (eq1 r1 = eq1 c1 ∧ eq1 r2 = eq1 c2) := by
        simp [eq1.apply_eq_iff_eq]
      have hi2 : (r2 = c1 ∧ r1 = c2) ↔ (eq1 r2 = eq1 c1 ∧ eq1 r1 = eq1 c2) := by
        simp [eq1.apply_eq_iff_eq]
      simp only [hi1, hi2]
    rw [hL, hR, hcomp]
  · intro a A
    obtain ⟨σ, φ, hpi, hφ, hU⟩ := localClifford_pauliEnsembleInvariant 1 a
    unfold twirl3
    refine (Fintype.sum_equiv σ _ _ fun g => ?_)
    rw [hpi g, hU g]
    congr 1
    have hsm1 : kron3 (φ g • (localCliffordOp g * pauliOp a))
          (φ g • (localCliffordOp g * pauliOp a))
          (φ g • (localCliffordOp g * pauliOp a)) =
        (φ g * φ g * φ g) • kron3 (localCliffordOp g * pauliOp a)
          (localCliffordOp g * pauliOp a) (localCliffordOp g * pauliOp a) := by
      rw [kron3_smul_left, kron3_smul_mid, kron3_smul_right, smul_smul, smul_smul]
    have hsm2 : kron3 (φ g • (localCliffordOp g * pauliOp a))ᴴ
          (φ g • (localCliffordOp g * pauliOp a))ᴴ
          (φ g • (localCliffordOp g * pauliOp a))ᴴ =
        (star (φ g) * star (φ g) * star (φ g)) • kron3 (localCliffordOp g * pauliOp a)ᴴ
          (localCliffordOp g * pauliOp a)ᴴ (localCliffordOp g * pauliOp a)ᴴ := by
      simp only [Matrix.conjTranspose_smul]
      rw [kron3_smul_left, kron3_smul_mid, kron3_smul_right, smul_smul, smul_smul]
    rw [hsm1, hsm2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h1 : star (φ g) * star (φ g) * star (φ g) * (φ g * φ g * φ g) = 1 := by
      calc
        star (φ g) * star (φ g) * star (φ g) * (φ g * φ g * φ g)
            = (star (φ g) * φ g) * (star (φ g) * φ g) * (star (φ g) * φ g) := by ring
        _ = 1 := by rw [hφ g]; ring
    rw [h1, one_smul]
  · intro x
    have hnorm : (6 / ((2 : ℂ) ^ 1 * ((2 : ℂ) ^ 1 + 1) * ((2 : ℂ) ^ 1 + 2))) = (1 / 4 : ℂ) := by
      norm_num
    rw [hnorm]
    have hbase := clifford1_twirl3_basisProj (eq1 x)
    ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
    have hcomp := congrFun (congrFun hbase (eq1 r1, eq1 r2, eq1 r3)) (eq1 c1, eq1 c2, eq1 c3)
    have hL : twirl3 (localCliffordDist 1) localCliffordOp
          (kron3 (basisProj x) (basisProj x) (basisProj x)) (r1, r2, r3) (c1, c2, c3) =
        twirl3 clifford1Dist clifford1Op
          (kron3 (basisProj (eq1 x)) (basisProj (eq1 x)) (basisProj (eq1 x)))
          (eq1 r1, eq1 r2, eq1 r3) (eq1 c1, eq1 c2, eq1 c3) := by
      unfold twirl3
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Fintype.sum_equiv eqG _ _ fun g => ?_
      rw [hprob g]
      congr 1
      rw [kron3_mul, kron3_mul, kron3_mul, kron3_mul]
      simp only [kron3, Matrix.of_apply, Matrix.mul_apply, basisProj, Matrix.conjTranspose_apply,
        hop]
      have hfactor (r c : QubitWord 1) :
          (∑ z : QubitWord 1, (∑ w : QubitWord 1,
            clifford1Op (eqG g) (eq1 r) (eq1 w) *
              (if w = x ∧ z = x then (1 : ℂ) else 0)) *
            star (clifford1Op (eqG g) (eq1 c) (eq1 z))) =
          (∑ z : Fin 2, (∑ w : Fin 2,
            clifford1Op (eqG g) (eq1 r) w *
              (if w = eq1 x ∧ z = eq1 x then (1 : ℂ) else 0)) *
            star (clifford1Op (eqG g) (eq1 c) z)) := by
        refine Fintype.sum_equiv eq1 _ _ fun z => ?_
        congr 1
        refine Fintype.sum_equiv eq1 _ _ fun w => ?_
        simp [eq1.apply_eq_iff_eq]
      rw [hfactor r1 c1, hfactor r2 c2, hfactor r3 c3]
    have hR : ((1 / 4 : ℂ) • sym3Proj (QubitWord 1)) (r1, r2, r3) (c1, c2, c3) =
        ((1 / 4 : ℂ) • sym3Proj (Fin 2)) (eq1 r1, eq1 r2, eq1 r3) (eq1 c1, eq1 c2, eq1 c3) := by
      simp only [Matrix.smul_apply, sym3Proj, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul,
        eq1.apply_eq_iff_eq]
    rw [hL, hR, hcomp]
  · intro x
    have hnorm : (6 / ((2 : ℂ) ^ 1 * ((2 : ℂ) ^ 1 + 1) * ((2 : ℂ) ^ 1 + 2))) = (1 / 4 : ℂ) := by
      norm_num
    rw [hnorm]
    have hbase := clifford1_adj_twirl3_basisProj (eq1 x)
    ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
    have hcomp := congrFun (congrFun hbase (eq1 r1, eq1 r2, eq1 r3)) (eq1 c1, eq1 c2, eq1 c3)
    have hL : twirl3 (localCliffordDist 1) (fun g => (localCliffordOp g)ᴴ)
          (kron3 (basisProj x) (basisProj x) (basisProj x)) (r1, r2, r3) (c1, c2, c3) =
        twirl3 clifford1Dist (fun g => (clifford1Op g)ᴴ)
          (kron3 (basisProj (eq1 x)) (basisProj (eq1 x)) (basisProj (eq1 x)))
          (eq1 r1, eq1 r2, eq1 r3) (eq1 c1, eq1 c2, eq1 c3) := by
      unfold twirl3
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Fintype.sum_equiv eqG _ _ fun g => ?_
      rw [hprob g]
      congr 1
      rw [kron3_mul, kron3_mul, kron3_mul, kron3_mul]
      simp only [kron3, Matrix.of_apply, Matrix.mul_apply, basisProj, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_conjTranspose, hop]
      have hfactor (r c : QubitWord 1) :
          (∑ z : QubitWord 1, (∑ w : QubitWord 1,
            star (clifford1Op (eqG g) (eq1 w) (eq1 r)) *
              (if w = x ∧ z = x then (1 : ℂ) else 0)) *
            clifford1Op (eqG g) (eq1 z) (eq1 c)) =
          (∑ z : Fin 2, (∑ w : Fin 2,
            star (clifford1Op (eqG g) w (eq1 r)) *
              (if w = eq1 x ∧ z = eq1 x then (1 : ℂ) else 0)) *
            clifford1Op (eqG g) z (eq1 c)) := by
        refine Fintype.sum_equiv eq1 _ _ fun z => ?_
        congr 1
        refine Fintype.sum_equiv eq1 _ _ fun w => ?_
        simp [eq1.apply_eq_iff_eq]
      rw [hfactor r1 c1, hfactor r2 c2, hfactor r3 c3]
    have hR : ((1 / 4 : ℂ) • sym3Proj (QubitWord 1)) (r1, r2, r3) (c1, c2, c3) =
        ((1 / 4 : ℂ) • sym3Proj (Fin 2)) (eq1 r1, eq1 r2, eq1 r3) (eq1 c1, eq1 c2, eq1 c3) := by
      simp only [Matrix.smul_apply, sym3Proj, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul,
        eq1.apply_eq_iff_eq]
    rw [hL, hR, hcomp]

/-! ## Section 3: Two-qubit 3-design bricks & Appendix C Proposition 9 (Eqs. (67)–(72)) -/

/-- Two-qubit (`Brick = Fin 2 × Fin 2`, `d = 4`) finite unitary 3-design. -/
structure IsBrick3Design {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op) : Prop where
  is2Design : IsUnitary2Design μ U
  rightPauli3 : ∀ (p q : Pauli1) (A : Matrix (Brick × Brick × Brick) (Brick × Brick × Brick) ℂ),
    twirl3 μ (fun g => U g * pauliBrick p q) A = twirl3 μ U A
  proj3 : ∀ ab : Brick,
    twirl3 μ U (kron3 (basisProj ab) (basisProj ab) (basisProj ab)) =
      (1 / 20 : ℂ) • sym3Proj Brick
  adjProj3 : ∀ ab : Brick,
    twirl3 μ (fun g => (U g)ᴴ) (kron3 (basisProj ab) (basisProj ab) (basisProj ab)) =
      (1 / 20 : ℂ) • sym3Proj Brick

/-- Appendix C Lemma 7 specialized to a two-qubit brick (`d = 4`):
`M_ν^{(3)}(W(v₁,v₂)⊗² ⊗ W(u₁,u₂)) = δ_{(u₁,u₂), (I,I)} · Q_{(v₁,v₂)} ⊗ 1₄`. -/
theorem brick3Design_lemma7 {H : Type} [Fintype H] (ν : FinDist H) (V : H → Op)
    (h3 : IsBrick3Design ν V) (v1 v2 u1 u2 : Pauli1) :
    twirl3 ν V (kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2)) =
      if u1 = pauliId1 ∧ u2 = pauliId1 then
        if v1 = pauliId1 ∧ v2 = pauliId1 then 1
        else (1 / 15 : ℂ) • kron21 ((4 : ℂ) • swapOp Brick - 1) 1
      else 0 := by
  by_cases hu : u1 = pauliId1 ∧ u2 = pauliId1
  · rcases hu with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hid : pauliBrick pauliId1 pauliId1 = 1 := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp [pauliBrick, pauliId1, pauli1]
    rw [hid]
    have hsplit : twirl3 ν V (kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) 1) =
        kron21 (twirl2 ν V (pauliBrick v1 v2 ⊗ₖ pauliBrick v1 v2)) 1 := by
      ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
      unfold twirl3 twirl2 kron21
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hVh : V h * 1 * (V h)ᴴ = 1 := by
        rw [Matrix.mul_one]
        exact mul_eq_one_comm.mp (h3.is2Design.1 h)
      have hL : (kron3 (V h) (V h) (V h) * kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) 1 *
            kron3 (V h)ᴴ (V h)ᴴ (V h)ᴴ) (r1, r2, r3) (c1, c2, c3) =
          (V h * pauliBrick v1 v2 * (V h)ᴴ) r1 c1 *
            (V h * pauliBrick v1 v2 * (V h)ᴴ) r2 c2 * (1 : Op) r3 c3 := by
        rw [kron3_mul, kron3_mul, hVh]; rfl
      have hR : ((V h ⊗ₖ V h) * (pauliBrick v1 v2 ⊗ₖ pauliBrick v1 v2) * (V h ⊗ₖ V h)ᴴ)
            (r1, r2) (c1, c2) =
          (V h * pauliBrick v1 v2 * (V h)ᴴ) r1 c1 * (V h * pauliBrick v1 v2 * (V h)ᴴ) r2 c2 := by
        have hdag : (V h ⊗ₖ V h)ᴴ = (V h)ᴴ ⊗ₖ (V h)ᴴ := by
          ext ⟨a, b⟩ ⟨x, y⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        rw [hdag, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; rfl
      rw [hL, hR]; ring
    rw [hsplit, unitary2Design_brick_pauli ν V h3.is2Design v1 v2 v1 v2]
    simp only [and_self, ↓reduceIte]
    split_ifs with hv
    · ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
      simp only [kron21, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : r1 = c1 <;> by_cases h2 : r2 = c2 <;> by_cases h3' : r3 = c3 <;>
        simp [h1, h2, h3']
    · ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
      simp [kron21, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · rw [ite_eq_right hu]
    have hex : ∃ a1 a2 : Pauli1,
        pSign (symp1 a1 u1) * pSign (symp1 a2 u2) = -1 := by
      by_cases h1 : u1 = pauliId1
      · have h2 : u2 ≠ pauliId1 := fun h2 => hu ⟨h1, h2⟩
        obtain ⟨a2, ha2⟩ := pauli1_exists_anticomm h2
        refine ⟨pauliId1, a2, ?_⟩
        simp only [pauliId1, symp1, Bool.false_and, Bool.and_false, Bool.xor_false, pSign,
          Bool.false_eq_true, ↓reduceIte, one_mul] at ha2 ⊢
        simpa using ha2
      · obtain ⟨a1, ha1⟩ := pauli1_exists_anticomm h1
        refine ⟨a1, pauliId1, ?_⟩
        simp only [pauliId1, symp1, Bool.false_and, Bool.and_false, Bool.xor_false, pSign,
          Bool.false_eq_true, ↓reduceIte, mul_one] at ha1 ⊢
        simpa using ha1
    rcases hex with ⟨a1, a2, ha⟩
    have hconj_b (p1 p2 : Pauli1) :
        pauliBrick a1 a2 * pauliBrick p1 p2 * (pauliBrick a1 a2)ᴴ =
          (pSign (symp1 a1 p1) * pSign (symp1 a2 p2)) • pauliBrick p1 p2 := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      have hc1 := congrFun (congrFun (pauli1_conj a1 p1) r1) c1
      have hc2 := congrFun (congrFun (pauli1_conj a2 p2) r2) c2
      simp only [Matrix.smul_apply, smul_eq_mul] at hc1 hc2
      have hmul : (pauliBrick a1 a2 * pauliBrick p1 p2 * (pauliBrick a1 a2)ᴴ) (r1, r2) (c1, c2) =
          (pauli1 a1 * pauli1 p1 * (pauli1 a1)ᴴ) r1 c1 *
          (pauli1 a2 * pauli1 p2 * (pauli1 a2)ᴴ) r2 c2 := by
        simp only [Matrix.mul_apply, pauliBrick, Matrix.of_apply, Matrix.conjTranspose_apply,
          star_mul', Fintype.sum_prod_type, Fin.sum_univ_two]
        ring
      rw [hmul, hc1, hc2]
      simp only [Matrix.smul_apply, smul_eq_mul, pauliBrick, Matrix.of_apply]
      ring
    have hstep := h3.rightPauli3 a1 a2
      (kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2))
    have hconj : twirl3 ν (fun h => V h * pauliBrick a1 a2)
        (kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2)) =
        -twirl3 ν V (kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2)) := by
      unfold twirl3
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← smul_neg]
      congr 1
      have hsq : (pSign (symp1 a1 v1) * pSign (symp1 a2 v2)) *
          (pSign (symp1 a1 v1) * pSign (symp1 a2 v2)) = 1 := by
        cases symp1 a1 v1 <;> cases symp1 a2 v2 <;> simp [pSign]
      have hmid : kron3 (pauliBrick a1 a2) (pauliBrick a1 a2) (pauliBrick a1 a2) *
            kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2) *
            kron3 (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ =
          -(kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2)) := by
        rw [kron3_mul, kron3_mul, hconj_b v1 v2, hconj_b u1 u2, ha,
          kron3_smul_left, kron3_smul_mid, kron3_smul_right, smul_smul, smul_smul]
        rw [hsq, one_mul, neg_one_smul]
      have hsp1 : kron3 (V h * pauliBrick a1 a2) (V h * pauliBrick a1 a2) (V h * pauliBrick a1 a2) =
          kron3 (V h) (V h) (V h) *
            kron3 (pauliBrick a1 a2) (pauliBrick a1 a2) (pauliBrick a1 a2) :=
        (kron3_mul _ _ _ _ _ _).symm
      have hsp2 : kron3 (V h * pauliBrick a1 a2)ᴴ (V h * pauliBrick a1 a2)ᴴ
            (V h * pauliBrick a1 a2)ᴴ =
          kron3 (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ *
            kron3 (V h)ᴴ (V h)ᴴ (V h)ᴴ := by
        simp only [Matrix.conjTranspose_mul]
        exact (kron3_mul _ _ _ _ _ _).symm
      rw [hsp1, hsp2]
      calc
        kron3 (V h) (V h) (V h) * kron3 (pauliBrick a1 a2) (pauliBrick a1 a2) (pauliBrick a1 a2) *
            kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2) *
            (kron3 (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ *
              kron3 (V h)ᴴ (V h)ᴴ (V h)ᴴ)
            = kron3 (V h) (V h) (V h) *
                (kron3 (pauliBrick a1 a2) (pauliBrick a1 a2) (pauliBrick a1 a2) *
                  kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2) *
                  kron3 (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ (pauliBrick a1 a2)ᴴ) *
                kron3 (V h)ᴴ (V h)ᴴ (V h)ᴴ := by simp only [Matrix.mul_assoc]
        _ = kron3 (V h) (V h) (V h) *
              (-(kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2))) *
              kron3 (V h)ᴴ (V h)ᴴ (V h)ᴴ := by rw [hmid]
        _ = -(kron3 (V h) (V h) (V h) *
              kron3 (pauliBrick v1 v2) (pauliBrick v1 v2) (pauliBrick u1 u2) *
              kron3 (V h)ᴴ (V h)ᴴ (V h)ᴴ) := by simp
    have hself := hstep.symm.trans hconj
    ext r c
    have hc := congrFun (congrFun hself r) c
    simp only [Matrix.neg_apply, Matrix.zero_apply] at hc ⊢
    linear_combination (1 / 2 : ℂ) * hc

private theorem thirdMoment_two_layers {n : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (A : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (ν : FinDist H) (B : H → Matrix (QubitWord n) (QubitWord n) ℂ)
    (u v : PauliWord n) :
    thirdMoment (μ.independentPair ν) (fun gh => A gh.1 * B gh.2)
        (pauliOp u) (pauliOp v) (pauliOp v) =
      ((∑ x : QubitWord n,
          twirl3 μ (fun g => (A g)ᴴ) (kron3 (basisProj x) (basisProj x) (basisProj x))) *
        twirl3 ν B (kron3 (pauliOp v) (pauliOp v) (pauliOp u))).trace := by
  have heff (g : G) (x : QubitWord n) :
      effect (A g) x = (A g)ᴴ * basisProj x * A g := by
    ext r c
    simp only [effect, basisProj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hw; simp [hw]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz
      simp [hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have htr3 (P Q R : Matrix (QubitWord n) (QubitWord n) ℂ) (E : Matrix (QubitWord n) (QubitWord n) ℂ) :
      (R * E).trace * ((P * E).trace * (Q * E).trace) =
        (kron3 E E E * kron3 P Q R).trace := by
    have hcomm (M : Matrix (QubitWord n) (QubitWord n) ℂ) : (M * E).trace = (E * M).trace :=
      Matrix.trace_mul_comm M E
    have hreord : (R * E).trace * ((P * E).trace * (Q * E).trace) =
        (E * R).trace * ((E * Q).trace * (E * P).trace) := by
      rw [hcomm R, hcomm P, hcomm Q]; ring
    rw [hreord, kron3_mul]
    simp only [Matrix.trace, Matrix.diag, kron3, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
      Finset.sum_congr rfl fun a3 _ => by ring
  unfold thirdMoment twirl3
  simp only [FinDist.independentPair, Fintype.sum_prod_type, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
  rw [Complex.ofReal_mul]
  rw [kron3_mul, kron3_mul, kron3_mul, kron3_mul, Matrix.conjTranspose_conjTranspose, ← heff g x,
    ← htr3 (B h * pauliOp v * (B h)ᴴ) (B h * pauliOp v * (B h)ᴴ) (B h * pauliOp u * (B h)ᴴ)
      (effect (A g) x)]
  have hcyc (W : Matrix (QubitWord n) (QubitWord n) ℂ) :
      (B h * W * (B h)ᴴ * effect (A g) x).trace = (W * effect (A g * B h) x).trace := by
    rw [effect_right_mul]
    calc
      (B h * W * (B h)ᴴ * effect (A g) x).trace
          = (B h * (W * (B h)ᴴ * effect (A g) x)).trace := by simp only [Matrix.mul_assoc]
      _ = (W * (B h)ᴴ * effect (A g) x * B h).trace := Matrix.trace_mul_comm _ _
      _ = (W * ((B h)ᴴ * effect (A g) x * B h)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc (pauliOp u), hcyc (pauliOp v)]
  ring

/-- Equivalence decomposing a `2(k + 1)`-qubit basis word into `(k + 1)` two-qubit brick words
along an arbitrary pairing equivalence `e`. -/
def wordToBricks3 {k : ℕ} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))) :
    QubitWord (2 * (k + 1)) ≃ (Fin (k + 1) → Brick) where
  toFun x i := (x (e (i, 0)), x (e (i, 1)))
  invFun f q := if (e.symm q).2 = 0 then (f (e.symm q).1).1 else (f (e.symm q).1).2
  left_inv x := by
    funext q
    rcases h : e.symm q with ⟨i, b⟩
    have hq : q = e (i, b) := by
      have := congrArg e h
      simpa using this
    fin_cases b <;> simp [hq]
  right_inv f := by funext i; simp

private def threeCopyBrickMat {k : ℕ} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (F : Fin (k + 1) → Matrix (Brick × Brick × Brick) (Brick × Brick × Brick) ℂ) :
    Matrix (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)))
           (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun r c =>
    ∏ i : Fin (k + 1),
      F i (wordToBricks3 e r.1 i, wordToBricks3 e r.2.1 i, wordToBricks3 e r.2.2 i)
          (wordToBricks3 e c.1 i, wordToBricks3 e c.2.1 i, wordToBricks3 e c.2.2 i)

private theorem matchedLayer_twirl3 {k : ℕ} {H : Type} [Fintype H]
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))) (ν : FinDist H) (V : H → Op)
    (F : Fin (k + 1) → Matrix (Brick × Brick × Brick) (Brick × Brick × Brick) ℂ) :
    twirl3 (prodDist (k + 1) ν) (matchedLayer e V) (threeCopyBrickMat e F) =
      threeCopyBrickMat e (fun i => twirl3 ν V (F i)) := by
  let wb := wordToBricks3 e
  let e3 : (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ≃
      (Fin (k + 1) → Brick × Brick × Brick) :=
    { toFun := fun t i => (wb t.1 i, wb t.2.1 i, wb t.2.2 i)
      invFun := fun f => (wb.symm (fun i => (f i).1), wb.symm (fun i => (f i).2.1),
        wb.symm (fun i => (f i).2.2))
      left_inv := fun ⟨a, b, c⟩ => by simp
      right_inv := fun f => by funext i; simp }
  have hsingle (h : Fin (k + 1) → H)
      (r c : QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) :
      (kron3 (matchedLayer e V h) (matchedLayer e V h) (matchedLayer e V h) *
        threeCopyBrickMat e F *
        kron3 (matchedLayer e V h)ᴴ (matchedLayer e V h)ᴴ (matchedLayer e V h)ᴴ) r c =
      ∏ i : Fin (k + 1),
        (kron3 (V (h i)) (V (h i)) (V (h i)) * F i * kron3 (V (h i))ᴴ (V (h i))ᴴ (V (h i))ᴴ)
          (wb r.1 i, wb r.2.1 i, wb r.2.2 i) (wb c.1 i, wb c.2.1 i, wb c.2.2 i) := by
    have hmulL (r' z : QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) :
        (kron3 (matchedLayer e V h) (matchedLayer e V h) (matchedLayer e V h) *
          threeCopyBrickMat e F) r' z =
        ∏ i : Fin (k + 1),
          (kron3 (V (h i)) (V (h i)) (V (h i)) * F i)
            (wb r'.1 i, wb r'.2.1 i, wb r'.2.2 i) (wb z.1 i, wb z.2.1 i, wb z.2.2 i) := by
      simp only [Matrix.mul_apply, kron3, threeCopyBrickMat, matchedLayer, Matrix.of_apply]
      refine (Fintype.sum_equiv e3 _ (fun f : Fin (k + 1) → Brick × Brick × Brick =>
          ∏ i : Fin (k + 1),
            (V (h i) (wb r'.1 i) (f i).1 * V (h i) (wb r'.2.1 i) (f i).2.1 *
              V (h i) (wb r'.2.2 i) (f i).2.2) *
            F i (f i) (wb z.1 i, wb z.2.1 i, wb z.2.2 i))
        fun ⟨a, b, d⟩ => by
          dsimp only [e3, wb]
          simp only [← Finset.prod_mul_distrib]
          rfl).trans ?_
      symm
      exact Fintype.prod_sum fun (i : Fin (k + 1)) (p : Brick × Brick × Brick) =>
        (V (h i) (wb r'.1 i) p.1 * V (h i) (wb r'.2.1 i) p.2.1 * V (h i) (wb r'.2.2 i) p.2.2) *
          F i p (wb z.1 i, wb z.2.1 i, wb z.2.2 i)
    rw [Matrix.mul_apply]
    simp_rw [hmulL]
    simp only [kron3, matchedLayer, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
    refine (Fintype.sum_equiv e3 _ (fun f : Fin (k + 1) → Brick × Brick × Brick =>
        ∏ i : Fin (k + 1),
          (kron3 (V (h i)) (V (h i)) (V (h i)) * F i) (wb r.1 i, wb r.2.1 i, wb r.2.2 i) (f i) *
          (star (V (h i) (wb c.1 i) (f i).1) * star (V (h i) (wb c.2.1 i) (f i).2.1) *
            star (V (h i) (wb c.2.2 i) (f i).2.2)))
      fun ⟨a, b, d⟩ => by
        dsimp only [e3, wb]
        simp only [← Finset.prod_mul_distrib]
        rfl).trans ?_
    symm
    exact Fintype.prod_sum fun (i : Fin (k + 1)) (p : Brick × Brick × Brick) =>
      (kron3 (V (h i)) (V (h i)) (V (h i)) * F i) (wb r.1 i, wb r.2.1 i, wb r.2.2 i) p *
        (star (V (h i) (wb c.1 i) p.1) * star (V (h i) (wb c.2.1 i) p.2.1) *
          star (V (h i) (wb c.2.2 i) p.2.2))
  ext r c
  unfold twirl3
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, prodDist, Complex.ofReal_prod]
  simp_rw [hsingle]
  simp only [threeCopyBrickMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [← Finset.prod_mul_distrib]
  symm
  exact Fintype.prod_sum fun (i : Fin (k + 1)) (hi : H) =>
    (ν.prob hi : ℂ) *
      (kron3 (V hi) (V hi) (V hi) * F i * kron3 (V hi)ᴴ (V hi)ᴴ (V hi)ᴴ)
        (wb r.1 i, wb r.2.1 i, wb r.2.2 i) (wb c.1 i, wb c.2.1 i, wb c.2.2 i)

private theorem pauliOp_kron3_eq_matched {k : ℕ}
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))) (u v : PauliWord (2 * (k + 1))) :
    kron3 (pauliOp v) (pauliOp v) (pauliOp u) =
      threeCopyBrickMat e (fun i =>
        kron3 (pauliBrick (v (e (i, 0))) (v (e (i, 1))))
              (pauliBrick (v (e (i, 0))) (v (e (i, 1))))
              (pauliBrick (u (e (i, 0))) (u (e (i, 1))))) := by
  ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
  simp only [kron3, threeCopyBrickMat, pauliOp, pauliBrick, Matrix.of_apply, wordToBricks3,
    Equiv.coe_fn_mk]
  have hword (w : PauliWord (2 * (k + 1))) (r c : QubitWord (2 * (k + 1))) :
      (∏ q : Fin (2 * (k + 1)), pauli1 (w q) (r q) (c q)) =
      ∏ i : Fin (k + 1),
        pauli1 (w (e (i, 0))) (r (e (i, 0))) (c (e (i, 0))) *
        pauli1 (w (e (i, 1))) (r (e (i, 1))) (c (e (i, 1))) := by
    refine (Fintype.prod_equiv e.symm _ (fun p : Fin (k + 1) × Fin 2 =>
      pauli1 (w (e p)) (r (e p)) (c (e p))) fun q => by simp).trans ?_
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_two _
  rw [hword v r1 c1, hword v r2 c2, hword u r3 c3, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]

/-- Appendix C Eq. (70): under `IsBrick3Design ν V` on the shifted layer of a periodic brickwork
circuit, every non-identity Pauli component `W(u)` (`u ≠ I`) of the input state `ρ` is annihilated
by the 3-design twirl (`Θ(W(u), W(v), W(v)) = 0`). -/
theorem periodicBrick_prop9_thirdMoment_zero {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (ν : FinDist H) (V : H → Op) (h3V : IsBrick3Design ν V)
    {u : PauliWord (2 * (k + 1))} (hu : u ≠ pauliId (2 * (k + 1)))
    (v : PauliWord (2 * (k + 1))) :
    thirdMoment (periodicBrickDist k μ ν) (periodicBrickOp U V)
        (pauliOp u) (pauliOp v) (pauliOp v) = 0 := by
  unfold periodicBrickDist periodicBrickOp
  rw [thirdMoment_two_layers (prodDist (k + 1) μ) (unshiftedLayer U)
    (prodDist (k + 1) ν) (periodicShiftedLayer V) u v]
  unfold periodicShiftedLayer
  rw [pauliOp_kron3_eq_matched (periodicShiftedIdx k) u v,
    matchedLayer_twirl3 (periodicShiftedIdx k) ν V]
  obtain ⟨q, hq⟩ : ∃ q : Fin (2 * (k + 1)), u q ≠ pauliId1 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  let p := (periodicShiftedIdx k).symm q
  have hp : periodicShiftedIdx k p = q := (periodicShiftedIdx k).apply_symm_apply q
  have hzero_i :
      twirl3 ν V
        (kron3 (pauliBrick (v (periodicShiftedIdx k (p.1, 0))) (v (periodicShiftedIdx k (p.1, 1))))
               (pauliBrick (v (periodicShiftedIdx k (p.1, 0))) (v (periodicShiftedIdx k (p.1, 1))))
               (pauliBrick (u (periodicShiftedIdx k (p.1, 0))) (u (periodicShiftedIdx k (p.1, 1))))) = 0 := by
    rw [brick3Design_lemma7 ν V h3V]
    have hne : ¬ (u (periodicShiftedIdx k (p.1, 0)) = pauliId1 ∧
                  u (periodicShiftedIdx k (p.1, 1)) = pauliId1) := by
      intro h
      rcases p with ⟨i, b⟩
      fin_cases b
      · exact hq (by rw [← hp]; exact h.1)
      · exact hq (by rw [← hp]; exact h.2)
    simp [hne]
  have hmat0 : threeCopyBrickMat (periodicShiftedIdx k) (fun i =>
      twirl3 ν V
        (kron3 (pauliBrick (v (periodicShiftedIdx k (i, 0))) (v (periodicShiftedIdx k (i, 1))))
               (pauliBrick (v (periodicShiftedIdx k (i, 0))) (v (periodicShiftedIdx k (i, 1))))
               (pauliBrick (u (periodicShiftedIdx k (i, 0))) (u (periodicShiftedIdx k (i, 1)))))) = 0 := by
    ext r c
    simp only [threeCopyBrickMat, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
    rw [hzero_i]
    rfl
  rw [hmat0, Matrix.mul_zero, Matrix.trace_zero]

/-- Appendix C Eqs. (71)–(72) explicit `P_sym³` partial-trace contraction via Lemma 8:
summing the Layer-1 3-design projector twirl over all `2^n` computational outcomes produces
`⊗_i ((1/5) • sym3Proj Brick)`, whose third-copy partial trace reduces by Lemma 8
(`partialTrace3_sym3Proj_brick`) to `⊗_i ((1/5) • (1 + swapOp Brick)) = 4^{k+1} · ⊗_i ((1/20)(1 + F))`. -/
theorem periodicBrick_prop9_sym3_partialTrace {k : ℕ} {G : Type} [Fintype G]
    (μ : FinDist G) (U : G → Op) (h3U : IsBrick3Design μ U) :
    partialTrace3 (∑ x : QubitWord (2 * (k + 1)),
        twirl3 (prodDist (k + 1) μ) (fun g => (unshiftedLayer U g)ᴴ)
          (kron3 (basisProj x) (basisProj x) (basisProj x))) =
      Matrix.of fun r c => ∏ i : Fin (k + 1),
        ((1 / 5 : ℂ) • ((1 : Matrix (Brick × Brick) (Brick × Brick) ℂ) + swapOp Brick))
          (wordToBricks3 (unshiftedIdx k) r.1 i, wordToBricks3 (unshiftedIdx k) r.2 i)
          (wordToBricks3 (unshiftedIdx k) c.1 i, wordToBricks3 (unshiftedIdx k) c.2 i) := by
  let wb := wordToBricks3 (unshiftedIdx k)
  have hlayer1 (x : QubitWord (2 * (k + 1))) :
      twirl3 (prodDist (k + 1) μ) (fun g => (unshiftedLayer U g)ᴴ)
          (kron3 (basisProj x) (basisProj x) (basisProj x)) =
        threeCopyBrickMat (unshiftedIdx k) (fun _ => (1 / 20 : ℂ) • sym3Proj Brick) := by
    have hadj : (fun g => (unshiftedLayer U g)ᴴ) = matchedLayer (unshiftedIdx k) (fun g => (U g)ᴴ) := by
      funext g; ext a b
      simp [unshiftedLayer, matchedLayer, Matrix.conjTranspose_apply]
    have hproj : kron3 (basisProj x) (basisProj x) (basisProj x) =
        threeCopyBrickMat (unshiftedIdx k) (fun i =>
          kron3 (basisProj (wb x i)) (basisProj (wb x i)) (basisProj (wb x i))) := by
      ext ⟨r1, r2, r3⟩ ⟨c1, c2, c3⟩
      simp only [kron3, threeCopyBrickMat, basisProj, Matrix.of_apply]
      have h1 (r c : QubitWord (2 * (k + 1))) :
          (if r = x ∧ c = x then (1 : ℂ) else 0) =
            ∏ i : Fin (k + 1), if wb r i = wb x i ∧ wb c i = wb x i then (1 : ℂ) else 0 := by
        by_cases h : r = x ∧ c = x
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [ite_eq_right h]
          have hex : ∃ i, ¬ (wb r i = wb x i ∧ wb c i = wb x i) := by
            by_contra hall; push Not at hall
            exact h ⟨wb.injective (funext fun i => (hall i).1),
                     wb.injective (funext fun i => (hall i).2)⟩
          rcases hex with ⟨i, hi⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
      rw [h1 r1 c1, h1 r2 c2, h1 r3 c3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hadj, hproj, matchedLayer_twirl3 (unshiftedIdx k) μ (fun g => (U g)ᴴ)]
    congr 1
    funext i
    exact h3U.adjProj3 (wb x i)
  simp_rw [hlayer1]
  have hcard : (Finset.univ : Finset (QubitWord (2 * (k + 1)))).card = 4 ^ (k + 1) := by
    rw [Finset.card_univ]
    have hc : Fintype.card (QubitWord (2 * (k + 1))) = Fintype.card (Fin (k + 1) → Brick) :=
      Fintype.card_congr wb
    rw [hc, Fintype.card_fun, Fintype.card_fin]
    have hb : Fintype.card Brick = 4 := by decide
    rw [hb]
  rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ]
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [partialTrace3, threeCopyBrickMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have hsum : (∑ x : QubitWord (2 * (k + 1)),
      ∏ i : Fin (k + 1), ((1 / 20 : ℂ) * sym3Proj Brick
        (wb r1 i, wb r2 i, wb x i) (wb c1 i, wb c2 i, wb x i))) =
      ∏ i : Fin (k + 1), ∑ b : Brick,
        (1 / 20 : ℂ) * sym3Proj Brick (wb r1 i, wb r2 i, b) (wb c1 i, wb c2 i, b) := by
    refine (Fintype.sum_equiv wb _ (fun f : Fin (k + 1) → Brick =>
        ∏ i : Fin (k + 1), (1 / 20 : ℂ) * sym3Proj Brick
          (wb r1 i, wb r2 i, f i) (wb c1 i, wb c2 i, f i)) fun _ => rfl).trans ?_
    exact (Fintype.prod_sum fun (i : Fin (k + 1)) (b : Brick) =>
      (1 / 20 : ℂ) * sym3Proj Brick (wb r1 i, wb r2 i, b) (wb c1 i, wb c2 i, b)).symm
  rw [hsum]
  have hpow : (4 : ℂ) ^ (k + 1) = ∏ _i : Fin (k + 1), (4 : ℂ) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have hlem8 := congrFun (congrFun partialTrace3_sym3Proj_brick (wb r1 i, wb r2 i))
    (wb c1 i, wb c2 i)
  simp only [partialTrace3, Matrix.of_apply] at hlem8
  rw [hlem8]
  ring

/-- Appendix C Proposition 9 (Eqs. (67)–(72)): using ONLY unitary 3-designs on each layer of a
periodic two-layer brickwork circuit (`IsBrick3Design μ U` and `IsBrick3Design ν V`), for EVERY
`k : ℕ`, EVERY density matrix `ρ`, and EVERY Pauli word `v : PauliWord (2 * (k + 1))`:
1. Raw second moment `E[f_{W(v)}²] = ((chainMatrix (periodicSupportBits v)).trace)⁻¹` (strictly
   independent of `ρ`),
2. Exact centered variance `Var[f_{W(v)}] = λ⁻¹ - (Re Tr(W(v) ρ))²`,
3. State-independent variance upper bound `Var[f_{W(v)}] ≤ λ⁻¹ = (v | S | v)⁻¹`. -/
theorem periodicBrick_prop9_variance {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h3U : IsBrick3Design μ U)
    (ν : FinDist H) (V : H → Op) (h3V : IsBrick3Design ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (v : PauliWord (2 * (k + 1))) :
    let lam := (chainMatrix (periodicSupportBits v)).trace
    let law := snapshotLaw (periodicBrickDist k μ ν) (periodicBrickOp U V)
      (periodicBrickOp_unitary U V h3U.is2Design.1 h3V.is2Design.1) ρ hρ ht
    law.expect (fun gx => (pauliScore (periodicBrickOp U V) v lam gx) ^ 2) = lam⁻¹ ∧
      law.variance (pauliScore (periodicBrickOp U V) v lam) =
        lam⁻¹ - ((pauliOp v * ρ).trace).re ^ 2 ∧
      law.variance (pauliScore (periodicBrickOp U V) v lam) ≤ lam⁻¹ := by
  dsimp only
  have hne : periodicSupportBits v ≠ [] := by simp [periodicSupportBits]
  have hlam : (chainMatrix (periodicSupportBits v)).trace ≠ 0 := (periodic_chain_pos _ hne).ne'
  have hdiag : ∀ u, frameEntry (periodicBrickDist k μ ν) (periodicBrickOp U V) u v =
      if u = v then ((chainMatrix (periodicSupportBits v)).trace : ℂ) else 0 :=
    fun u => periodicBrick_frameEntry μ U h3U.is2Design ν V h3V.is2Design u v
  have hzero : ∀ u, u ≠ pauliId (2 * (k + 1)) →
      thirdMoment (periodicBrickDist k μ ν) (periodicBrickOp U V) (pauliOp u) (pauliOp v)
        (pauliOp v) = 0 :=
    fun u hu => periodicBrick_prop9_thirdMoment_zero μ U ν V h3V hu v
  exact ⟨expect_pauliScore_sq_eq_inv _ _ _ ρ hρ ht v _ hlam hdiag hzero,
    pauliVariance_eq _ _ _ ρ hρ ht v _ hlam hdiag hzero,
    pauliVariance_le _ _ _ ρ hρ ht v _ hlam hdiag hzero⟩

/-- Multi-observable simultaneous median-of-means fresh-copy guarantee for 3-design periodic
brickwork circuits (Proposition 9 + Theorem 1 + §4): one shared stream of
`sharedSnapshotBudget |Z| vMax ε δ` independent fresh copies simultaneously estimates all
`W(v_z)` to accuracy `ε` with total failure probability `≤ δ`, using ONLY `IsBrick3Design`. -/
theorem periodicBrick_prop9_median_confidence {k : ℕ} {G H Z : Type}
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (μ : FinDist G) (U : G → Op) (h3U : IsBrick3Design μ U)
    (ν : FinDist H) (V : H → Op) (h3V : IsBrick3Design ν V)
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
            (periodicBrickOp_unitary U V h3U.is2Design.1 h3V.is2Design.1) ρ hρ ht)
          r m).prob record) ≤ δ :=
  sharedSnapshot_median_confidence (periodicBrickDist k μ ν) (periodicBrickOp U V)
    (periodicBrickOp_unitary U V h3U.is2Design.1 h3V.is2Design.1) ρ hρ ht vs
    (fun z => (chainMatrix (periodicSupportBits (vs z))).trace)
    (fun z => (periodic_chain_pos _ (by simp [periodicSupportBits])).ne')
    (fun z u => periodicBrick_frameEntry μ U h3U.is2Design ν V h3V.is2Design u (vs z))
    (fun z u hu => periodicBrick_prop9_thirdMoment_zero μ U ν V h3V hu (vs z))
    vMax ε δ hε hδ hvMax

end QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
