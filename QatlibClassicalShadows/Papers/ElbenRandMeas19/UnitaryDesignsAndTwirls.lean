/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.GlobalOverlap
public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.MeasuredHammingTarget
public import QatlibClassicalShadows.Papers.ElbenRandMeas19.MainResults.RetainedSubsystem
public import QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unitary 1/2-designs, twirling channels, projective moments, and randomized purity/overlap

Formalizes [ElbenRandMeas19] (`1812.02624v2`), §II Eqs. (1)–(5), §III.A–D Eqs. (14)–(24),
and §IV.A & §IV.C Eqs. (25)–(30), (33)–(34):
1. **Second Rényi entropy & swap purity identity (§II Eqs. (1)–(3))**:
   `renyi2 ρ = -Real.logb 2 (ρ * ρ).trace.re`, exact swap contraction `Tr(ρ²) = Tr(F (ρ ⊗ ρ))`,
   pure/maximally-mixed values, and the bipartite entanglement witness `S₂(ρ_A) > S₂(ρ_{AB}) ↔ Tr(ρ_A²) < Tr(ρ_{AB}²)`.
2. **Unitary 1-fold and 2-fold twirling channels (§III.A–C Eqs. (14)–(21))**:
   Connects the backward-conjugation 2-fold twirl `Φ^(2)(O) = ∑_g μ(g) (U_g† ⊗ U_g†) O (U_g ⊗ U_g)`
   to `BrickShad23.PauliFrame.IsUnitary2Design`, proves `IsUnitary2Design → IsUnitary1Design`
   (`k = 2 → k' = 1`), idempotency (`Φ^(2) ∘ Φ^(2) = Φ^(2)`), self-adjointness (Eq. (25)),
   and fixed-point preservation of `1` and `swapOp`.
3. **Design-to-projective-moment bridge & explicit Clifford witness**:
   Proves that ANY finite unitary 2-design `(μ, U)` on `Fin d` (`2 ≤ d`) satisfies upstream
   `Qatlib.Concepts.MonteCarloMean.FinDistBounds.HasProjectiveMoment` for every computational-basis
   projector (`unitary2Design_hasProjectiveMoment`), and instantiates this concretely with the
   24-element single-qubit Clifford group (`clifford1_hasProjectiveMoment`).
4. **Local twirl factorization & diagonal swap kernel (§III.D & §IV.A Eqs. (22)–(30))**:
   Solves the Eq. (29) trace conditions `Tr(o) = d`, `Tr(F o) = d²` for the diagonal kernel
   operator `o = ∑_{b,c} ((d+1) δ_{b,c} - 1) |b⟩⟨b| ⊗ |c⟩⟨c|`, proves `Φ^(2)(o) = F` (Eq. (28))
   and tensor factorization of independent local twirls (Eqs. (23)–(24), (27), (30)), and drives
   upstream `Qatlib.Papers.ElbenRandMeas19.MainResults` (`global_born_purity`, `global_born_overlap`,
   `measured_hamming_overlap`, `marginalized_hamming_overlap`) directly from `IsUnitary2Design`
   (including the assumption-free `N`-qubit local Clifford purity theorem).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ElbenRandMeas19.MainResults
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame

namespace QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls

/-! ## Section 1: Second Rényi Entropy and Swap Purity Identity (§II Eqs. (1)–(3)) -/

/-- Second Rényi entropy `S₂(ρ) = -log₂ Tr(ρ²)` (§II Eq. (1)). -/
def renyi2 {D : ℕ} (ρ : Operator D) : ℝ :=
  -Real.logb 2 (ρ * ρ).trace.re

private theorem swapOp_eq_permMatrix (J : Type) [DecidableEq J] :
    swapOp J = permMatrix (Prod.swap : J × J → J × J) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swapOp, permMatrix, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : b = c ∧ a = d
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(a = d ∧ b = c) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    rw [ite_eq_right h, ite_eq_right h']

/-- §II Eq. (3): purity equals the two-copy swap expectation `Tr(ρ²) = Tr(F (ρ ⊗ ρ))`. -/
theorem swap_purity_eq {D : ℕ} (ρ : Operator D) :
    (ρ * ρ).trace = (swapOp (Fin D) * (ρ ⊗ₖ ρ)).trace := by
  have h1 : (swapOp (Fin D) * (ρ ⊗ₖ ρ)).trace = ((ρ ⊗ₖ ρ) * swapOp (Fin D)).trace :=
    Matrix.trace_mul_comm _ _
  rw [h1, swapOp_eq_permMatrix (Fin D), trace_kron_swap]

/-- §II Eq. (1): pure states (`Tr(ρ²) = 1`) have zero second Rényi entropy. -/
theorem renyi2_pure_eq_zero {D : ℕ} (ρ : Operator D) (hpure : (ρ * ρ).trace.re = 1) :
    renyi2 ρ = 0 := by
  simp [renyi2, hpure]

/-- §II Eq. (1): the maximally mixed state `I / D` has second Rényi entropy `log₂ D`. -/
theorem renyi2_maximally_mixed {D : ℕ} (hD : 0 < D) :
    renyi2 (((1 / (D : ℂ)) • (1 : Operator D))) = Real.logb 2 (D : ℝ) := by
  unfold renyi2
  have htr : (((1 / (D : ℂ)) • (1 : Operator D)) * ((1 / (D : ℂ)) • (1 : Operator D))).trace =
      (1 / (D : ℂ)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    field_simp [hD0]
  rw [htr]
  have hre : (1 / (D : ℂ)).re = ((D : ℝ))⁻¹ := by
    rw [one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, Real.logb_inv, neg_neg]

/-- §II Eq. (2): for positive purities, the bipartite entanglement criterion
`S₂(ρ_A) > S₂(ρ_{AB})` is equivalent to `Tr(ρ_A²) < Tr(ρ_{AB}²)`. -/
theorem renyi2_gt_iff_purity_lt {D₁ D₂ : ℕ} (ρ₁ : Operator D₁) (ρ₂ : Operator D₂)
    (h1 : 0 < (ρ₁ * ρ₁).trace.re) (h2 : 0 < (ρ₂ * ρ₂).trace.re) :
    renyi2 ρ₂ < renyi2 ρ₁ ↔ (ρ₁ * ρ₁).trace.re < (ρ₂ * ρ₂).trace.re := by
  unfold renyi2
  rw [neg_lt_neg_iff]
  exact Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) h1 h2

/-! ## Section 2: Unitary 1-Fold and 2-Fold Twirling Channels (§III.A–C Eqs. (14)–(21)) -/

/-- First-order backward unitary twirling channel `Φ^(1)(O) = ∑_g μ(g) U_g† O U_g` (Eq. (15), (21)). -/
def twirl1 {J G : Type} [Fintype J] [Fintype G] (μ : FinDist G) (U : G → Matrix J J ℂ)
    (O : Matrix J J ℂ) : Matrix J J ℂ :=
  ∑ g : G, (μ.prob g : ℂ) • ((U g)ᴴ * O * U g)

/-- Second-order backward unitary twirling channel
`Φ^(2)(O) = ∑_g μ(g) (U_g† ⊗ U_g†) O (U_g ⊗ U_g)` (Eq. (15), (21)). -/
def backTwirl2 {J G : Type} [Fintype J] [Fintype G] (μ : FinDist G) (U : G → Matrix J J ℂ)
    (O : Matrix (J × J) (J × J) ℂ) : Matrix (J × J) (J × J) ℂ :=
  ∑ g : G, (μ.prob g : ℂ) • (((U g)ᴴ ⊗ₖ (U g)ᴴ) * O * (U g ⊗ₖ U g))

/-- A finite unitary ensemble `(μ, U)` is a unitary 1-design if its first-order twirl reproduces
Eq. (18): `Φ^(1)(O) = (Tr(O) / d) • 1`. -/
def IsUnitary1Design {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (μ : FinDist G) (U : G → Matrix J J ℂ) : Prop :=
  (∀ g, (U g)ᴴ * U g = 1) ∧
    ∀ O : Matrix J J ℂ, twirl1 μ U O = (O.trace / (Fintype.card J : ℂ)) • (1 : Matrix J J ℂ)

private theorem kron_conjTranspose_local {J : Type} (A B : Matrix J J ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

theorem backTwirl2_eq_twirl2_conjTranspose {J G : Type} [Fintype J] [Fintype G]
    (μ : FinDist G) (U : G → Matrix J J ℂ) (O : Matrix (J × J) (J × J) ℂ) :
    backTwirl2 μ U O = twirl2 μ (fun g => (U g)ᴴ) O := by
  unfold backTwirl2 twirl2
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [kron_conjTranspose_local, Matrix.conjTranspose_conjTranspose]

/-- §III.A Eq. (19) & §III.C Eq. (21): any finite unitary 2-design satisfies the backward twirl
identity `Φ^(2)(O) = haarTwirl2 O`. -/
theorem unitary2Design_backTwirl2 {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (μ : FinDist G) (U : G → Matrix J J ℂ) (h2 : IsUnitary2Design μ U)
    (O : Matrix (J × J) (J × J) ℂ) :
    backTwirl2 μ U O = haarTwirl2 O := by
  rw [backTwirl2_eq_twirl2_conjTranspose]
  exact (unitary2Design_conjTranspose μ U h2).2 O

private theorem swapTrace_eq_trace_mul_swapOp {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix (J × J) (J × J) ℂ) :
    swapTrace A = (swapOp J * A).trace := by
  unfold swapTrace
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply]
  have hdiag (x : J × J) :
      (∑ y : J × J, (if x.swap = y then (1 : ℂ) else 0) * A y x) = A x.swap x := by
    rw [Finset.sum_eq_single x.swap]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hdiag]
  exact Fintype.sum_equiv (Equiv.prodComm J J) _ _ fun ⟨a, b⟩ => rfl

private theorem swapOp_sq {J : Type} [Fintype J] [DecidableEq J] :
    swapOp J * swapOp J = 1 := by
  ext x y
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x.swap]
  · simp [Prod.swap_swap]
  · intro z _ hz; simp [hz.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem swapOp_trace {J : Type} [Fintype J] [DecidableEq J] :
    (swapOp J).trace = (Fintype.card J : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hrow (a : J) : (∑ b : J, if (b, a) = (a, b) then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (Prod.mk.inj h).1)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [Prod.swap_prod_mk, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private theorem swapTrace_one {J : Type} [Fintype J] [DecidableEq J] :
    swapTrace (1 : Matrix (J × J) (J × J) ℂ) = (Fintype.card J : ℂ) := by
  rw [swapTrace_eq_trace_mul_swapOp, Matrix.mul_one, swapOp_trace]

private theorem swapTrace_swapOp {J : Type} [Fintype J] [DecidableEq J] :
    swapTrace (swapOp J) = (Fintype.card J : ℂ) ^ 2 := by
  rw [swapTrace_eq_trace_mul_swapOp, swapOp_sq, Matrix.trace_one, Fintype.card_prod]
  push_cast
  ring

private theorem trace_one_prod {J : Type} [Fintype J] [DecidableEq J] :
    (1 : Matrix (J × J) (J × J) ℂ).trace = (Fintype.card J : ℂ) ^ 2 := by
  rw [Matrix.trace_one, Fintype.card_prod]
  push_cast
  ring

private theorem card_complex_ne_zero {J : Type} [Fintype J] (hd : 2 ≤ Fintype.card J) :
    (Fintype.card J : ℂ) ≠ 0 ∧ (Fintype.card J : ℂ) - 1 ≠ 0 ∧
      (Fintype.card J : ℂ) + 1 ≠ 0 ∧ (Fintype.card J : ℂ) ^ 2 - 1 ≠ 0 := by
  have h2 : (2 : ℝ) ≤ (Fintype.card J : ℝ) := by exact_mod_cast hd
  have h0 : (Fintype.card J : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm1 : (Fintype.card J : ℂ) - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hp1 : (Fintype.card J : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsq : (Fintype.card J : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (Fintype.card J : ℂ) ^ 2 - 1 = ((Fintype.card J : ℂ) - 1) * ((Fintype.card J : ℂ) + 1) by ring]
    exact mul_ne_zero hm1 hp1
  exact ⟨h0, hm1, hp1, hsq⟩

/-- §III.A: `haarTwirl2` fixes both permutation operators `1 = W_(1,2)` and `swapOp = W_(2,1)`. -/
theorem haarTwirl2_one_and_swap {J : Type} [Fintype J] [DecidableEq J]
    (hd : 2 ≤ Fintype.card J) :
    haarTwirl2 (1 : Matrix (J × J) (J × J) ℂ) = 1 ∧
      haarTwirl2 (swapOp J) = swapOp J := by
  rcases card_complex_ne_zero hd with ⟨h0, _, _, hsq⟩
  set d : ℂ := (Fintype.card J : ℂ)
  refine ⟨?_, ?_⟩
  · unfold haarTwirl2
    rw [trace_one_prod, swapTrace_one]
    have c1 : (d * d ^ 2 - d) / (d * (d ^ 2 - 1)) = 1 := by field_simp [h0, hsq]
    have c2 : (d * d - d ^ 2) / (d * (d ^ 2 - 1)) = 0 := by simp [sq]
    change ((d * d ^ 2 - d) / (d * (d ^ 2 - 1))) • (1 : Matrix (J × J) (J × J) ℂ) +
      ((d * d - d ^ 2) / (d * (d ^ 2 - 1))) • swapOp J = 1
    rw [c1, c2, one_smul, zero_smul, add_zero]
  · unfold haarTwirl2
    rw [swapOp_trace, swapTrace_swapOp]
    have c1 : (d * d - d ^ 2) / (d * (d ^ 2 - 1)) = 0 := by simp [sq]
    have c2 : (d * d ^ 2 - d) / (d * (d ^ 2 - 1)) = 1 := by field_simp [h0, hsq]
    change ((d * d - d ^ 2) / (d * (d ^ 2 - 1))) • (1 : Matrix (J × J) (J × J) ℂ) +
      ((d * d ^ 2 - d) / (d * (d ^ 2 - 1))) • swapOp J = swapOp J
    rw [c1, c2, zero_smul, one_smul, zero_add]

/-- §III.A (projector property after Eq. (15)): `backTwirl2` is idempotent for any 2-design. -/
theorem backTwirl2_idempotent {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (hd : 2 ≤ Fintype.card J) (μ : FinDist G) (U : G → Matrix J J ℂ) (h2 : IsUnitary2Design μ U)
    (O : Matrix (J × J) (J × J) ℂ) :
    backTwirl2 μ U (backTwirl2 μ U O) = backTwirl2 μ U O := by
  rw [unitary2Design_backTwirl2 μ U h2, unitary2Design_backTwirl2 μ U h2]
  have hlin (c₁ c₂ : ℂ) (A B : Matrix (J × J) (J × J) ℂ) :
      haarTwirl2 (c₁ • A + c₂ • B) = c₁ • haarTwirl2 A + c₂ • haarTwirl2 B := by
    have hst : swapTrace (c₁ • A + c₂ • B) = c₁ * swapTrace A + c₂ * swapTrace B := by
      simp only [swapTrace, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold haarTwirl2
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hst]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  conv_lhs => arg 1; unfold haarTwirl2
  rw [hlin, (haarTwirl2_one_and_swap hd).1, (haarTwirl2_one_and_swap hd).2]
  rfl

/-- §IV.A Eq. (25) self-duality of `backTwirl2`: `Tr(A · Φ^(2)(B)) = Tr(Φ^(2)(A) · B)` for any
unitary 2-design. -/
theorem backTwirl2_selfAdjoint {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (μ : FinDist G) (U : G → Matrix J J ℂ) (h2 : IsUnitary2Design μ U)
    (A B : Matrix (J × J) (J × J) ℂ) :
    (A * backTwirl2 μ U B).trace = (backTwirl2 μ U A * B).trace := by
  rw [unitary2Design_backTwirl2 μ U h2 A, unitary2Design_backTwirl2 μ U h2 B]
  unfold haarTwirl2
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.trace_mul_comm A (swapOp J), ← swapTrace_eq_trace_mul_swapOp A,
    ← swapTrace_eq_trace_mul_swapOp B]
  ring

/-- §III.C (`k`-design implies `k'`-design for `k' < k`): any finite unitary 2-design on dimension
`d ≥ 2` is automatically a unitary 1-design satisfying Eq. (18). -/
theorem unitary2Design_is_1Design {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (hd : 2 ≤ Fintype.card J) (μ : FinDist G) (U : G → Matrix J J ℂ)
    (h2 : IsUnitary2Design μ U) :
    IsUnitary1Design μ U := by
  refine ⟨h2.1, fun O => ?_⟩
  have htw := unitary2Design_backTwirl2 μ U h2 (O ⊗ₖ (1 : Matrix J J ℂ))
  have htr : (O ⊗ₖ (1 : Matrix J J ℂ)).trace = O.trace * (Fintype.card J : ℂ) := by
    rw [Matrix.trace_kronecker, Matrix.trace_one]
  have hsw : swapTrace (O ⊗ₖ (1 : Matrix J J ℂ)) = O.trace := by
    rw [swapTrace_eq_trace_mul_swapOp, Matrix.trace_mul_comm, swapOp_eq_permMatrix J,
      trace_kron_swap, Matrix.mul_one]
  -- Evaluate partial trace over the second register of both sides of htw.
  have hLHS (a b : J) :
      (∑ c : J, backTwirl2 μ U (O ⊗ₖ (1 : Matrix J J ℂ)) (a, c) (b, c)) =
        (Fintype.card J : ℂ) * twirl1 μ U O a b := by
    unfold backTwirl2 twirl1
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hkron : ((U g)ᴴ ⊗ₖ (U g)ᴴ) * (O ⊗ₖ (1 : Matrix J J ℂ)) * (U g ⊗ₖ U g) =
        ((U g)ᴴ * O * U g) ⊗ₖ (1 : Matrix J J ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, h2.1 g]
    rw [hkron]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hRHS (a b : J) :
      (∑ c : J, haarTwirl2 (O ⊗ₖ (1 : Matrix J J ℂ)) (a, c) (b, c)) =
        O.trace * (1 : Matrix J J ℂ) a b := by
    unfold haarTwirl2
    rw [htr, hsw]
    rcases card_complex_ne_zero hd with ⟨h0, _, _, hsq⟩
    set d : ℂ := (Fintype.card J : ℂ)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : (∑ c : J, (1 : Matrix (J × J) (J × J) ℂ) (a, c) (b, c)) =
        d * (1 : Matrix J J ℂ) a b := by
      by_cases hab : a = b
      · subst hab; simp [d]
      · simp [hab]
    have h2' : (∑ c : J, swapOp J (a, c) (b, c)) = (1 : Matrix J J ℂ) a b := by
      simp only [swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hab]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [ite_eq_right (fun ⟨h1, h2⟩ => hab (h2.trans h1))]
    rw [h1, h2']
    change ((d * (O.trace * d) - O.trace) / (d * (d ^ 2 - 1))) * (d * (1 : Matrix J J ℂ) a b) +
      ((d * O.trace - O.trace * d) / (d * (d ^ 2 - 1))) * (1 : Matrix J J ℂ) a b =
      O.trace * (1 : Matrix J J ℂ) a b
    field_simp [h0, hsq]
    ring
  rcases card_complex_ne_zero hd with ⟨h0, _, _, _⟩
  ext a b
  have heq : (Fintype.card J : ℂ) * twirl1 μ U O a b = O.trace * (1 : Matrix J J ℂ) a b := by
    rw [← hLHS a b, htw, hRHS a b]
  simp only [Matrix.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ h0
  rw [heq]
  field_simp [h0]

/-! ## Section 3: Design-to-Projective-Moment Bridge & Explicit 24-Clifford Witness -/

private theorem projector_singleton_trace {D : ℕ} (b : Fin D) :
    (Projector ({b} : Finset (Fin D))).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Projector, Matrix.diagonal_apply_eq, Finset.mem_singleton]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem projector_singleton_sq {D : ℕ} (b : Fin D) :
    Projector ({b} : Finset (Fin D)) * Projector ({b} : Finset (Fin D)) = Projector ({b} : Finset (Fin D)) := by
  ext i j
  simp only [Projector, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Finset.mem_singleton]
  by_cases h : i = j
  · subst h
    by_cases hb : i = b <;> simp [hb]
  · simp [h]

/-- Bridge theorem (§III.C & §IV.A): ANY finite unitary 2-design `(μ, U)` on `Fin D` (`2 ≤ D`)
satisfies upstream `Qatlib.Concepts.MonteCarloMean.FinDistBounds.HasProjectiveMoment` for EVERY
computational-basis projector `b : Fin D`. -/
theorem unitary2Design_hasProjectiveMoment {S : Type} [Fintype S] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h2 : IsUnitary2Design μ U) (b : Fin D) :
    HasProjectiveMoment μ (fun s => ensembleProjector U (s, b)) := by
  have h2' := unitary2Design_conjTranspose μ U h2
  have hcard : 2 ≤ Fintype.card (Fin D) := by simpa using hD
  have hP := unitary2Design_eq42 hcard μ (fun s => (U s)ᴴ) h2' (Projector ({b} : Finset (Fin D)))
    (projector_singleton_trace b) (by rw [projector_singleton_sq, projector_singleton_trace])
  unfold HasProjectiveMoment
  have hLHS : (∑ s : S, (μ.prob s : ℂ) • (ensembleProjector U (s, b) ⊗ₖ ensembleProjector U (s, b))) =
      twirl2 μ (fun s => (U s)ᴴ) (Projector ({b} : Finset (Fin D)) ⊗ₖ Projector ({b} : Finset (Fin D))) := by
    unfold twirl2 ensembleProjector
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [kron_conjTranspose_local, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [hLHS, hP, Fintype.card_fin, swapOp_eq_permMatrix (Fin D), one_div]

/-- Concrete, assumption-free finite 2-design witness: the 24-element single-qubit Clifford group
(`BrickShad23.PauliFrame.clifford1Dist`, `clifford1Op`) satisfies `HasProjectiveMoment` for both
computational-basis outcomes on `Fin 2`. -/
theorem clifford1_hasProjectiveMoment (b : Fin 2) :
    HasProjectiveMoment clifford1Dist (fun g => ensembleProjector clifford1Op (g, b)) :=
  unitary2Design_hasProjectiveMoment (by norm_num) clifford1Dist clifford1Op
    clifford1_isUnitary2Design b

theorem unitary_mem_unitaryGroup {D : ℕ} (U : Operator D) (hU : Uᴴ * U = 1) :
    U ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hU)

/-! ## Section 4: Local Twirl Factorization, Diagonal Swap Kernel, and 2-Design Protocols -/

/-- Single-qudit diagonal kernel operator `o = ∑_{b,c} ((d+1) δ_{b,c} - 1) |b⟩⟨b| ⊗ |c⟩⟨c|`
of §IV.A Eqs. (28)–(30). -/
def diagLocalKernelOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ b : Fin d, ∑ c : Fin d, symbolScore b c •
    (Projector ({b} : Finset (Fin d)) ⊗ₖ Projector ({c} : Finset (Fin d)))

/-- §IV.A Eq. (29): the diagonal single-qudit kernel `o` satisfies both Weingarten trace equations
`Tr(W_(1,2) o) = d` and `Tr(W_(2,1) o) = d²`. -/
theorem diagLocalKernelOp_traces (d : ℕ) :
    (diagLocalKernelOp d).trace = (d : ℂ) ∧ swapTrace (diagLocalKernelOp d) = (d : ℂ) ^ 2 := by
  unfold diagLocalKernelOp
  refine ⟨?_, ?_⟩
  · simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker,
      projector_singleton_trace, mul_one]
    have hrow (b : Fin d) : (∑ c : Fin d, symbolScore b c) = 1 := by
      have hsplit (c : Fin d) : symbolScore b c = (if c = b then (d : ℂ) + 1 else 0) - 1 := by
        by_cases h : c = b
        · subst h; simp [symbolScore]
        · simp [symbolScore, h, Ne.symm h]
      simp_rw [hsplit]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    simp [hrow]
  · simp only [swapTrace, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply]
    rw [Finset.sum_comm]
    have hinner (b : Fin d) :
        (∑ x : Fin d × Fin d, ∑ c : Fin d,
          symbolScore b c * (Projector ({b} : Finset (Fin d)) x.1 x.2 *
            Projector ({c} : Finset (Fin d)) x.2 x.1)) = (d : ℂ) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single b]
          · simp [symbolScore, Projector]
          · intro c _ hc; simp [Projector, hc.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Projector, hy.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c _ => ?_
        by_cases hxy : x = y
        · subst hxy; simp [Projector, hx]
        · simp [Projector, hxy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp [hinner, sq]

/-- §IV.A Eq. (28): twirling the single-qudit diagonal kernel `o` under ANY unitary 2-design
yields the exact swap operator `Φ^(2)(o) = W_(2,1) = swapOp (Fin d)`. -/
theorem diagLocalKernelOp_twirl_eq_swap {S : Type} [Fintype S] {d : ℕ} (hd : 2 ≤ d)
    (μ : FinDist S) (U : S → Operator d) (h2 : IsUnitary2Design μ U) :
    backTwirl2 μ U (diagLocalKernelOp d) = swapOp (Fin d) := by
  rw [unitary2Design_backTwirl2 μ U h2]
  unfold haarTwirl2
  rw [(diagLocalKernelOp_traces d).1, (diagLocalKernelOp_traces d).2, Fintype.card_fin]
  rcases card_complex_ne_zero (J := Fin d) (by simpa using hd) with ⟨h0, _, _, hsq⟩
  simp only [Fintype.card_fin] at h0 hsq
  have c1 : ((d : ℂ) * (d : ℂ) - (d : ℂ) ^ 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) = 0 := by simp [sq]
  have c2 : ((d : ℂ) * (d : ℂ) ^ 2 - (d : ℂ)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) = 1 := by
    field_simp [h0, hsq]
  change (((d : ℂ) * (d : ℂ) - (d : ℂ) ^ 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))) •
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
    (((d : ℂ) * (d : ℂ) ^ 2 - (d : ℂ)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))) • swapOp (Fin d) =
    swapOp (Fin d)
  rw [c1, c2, zero_smul, one_smul, zero_add]

/-- §III.D Eq. (22) & (24): independent local 2-fold twirling channel on `I` qudits of local
dimension `d` factorizes on tensor products of two-copy site operators. -/
def localTwirl2 {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {d : ℕ}
    (μ : I → FinDist S) (U : I → S → Operator d)
    (O : Matrix ((I → Fin d) × (I → Fin d)) ((I → Fin d) × (I → Fin d)) ℂ) :
    Matrix ((I → Fin d) × (I → Fin d)) ((I → Fin d) × (I → Fin d)) ℂ :=
  ∑ u : I → S, (∏ i : I, ((μ i).prob (u i) : ℂ)) •
    (((productOperator (fun i => (U i (u i))ᴴ)) ⊗ₖ (productOperator (fun i => (U i (u i))ᴴ))) * O *
      ((productOperator (fun i => U i (u i))) ⊗ₖ (productOperator (fun i => U i (u i)))))

/-- Tensor product of `I` local two-copy operators `O_i` on `(I → Fin d) × (I → Fin d)`. -/
def productTwoCopy {I : Type} [Fintype I] {d : ℕ}
    (O : I → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix ((I → Fin d) × (I → Fin d)) ((I → Fin d) × (I → Fin d)) ℂ :=
  Matrix.of fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ => ∏ i : I, O i (x₁ i, x₂ i) (y₁ i, y₂ i)

/-- §III.D Eq. (24): the local 2-fold twirling channel factorizes site-by-site on any product of
two-copy operators `productTwoCopy O`. -/
theorem localTwirl2_tensor_factorizes {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {d : ℕ}
    (μ : I → FinDist S) (U : I → S → Operator d)
    (O : I → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    localTwirl2 μ U (productTwoCopy O) = productTwoCopy (fun i => backTwirl2 (μ i) (U i) (O i)) := by
  classical
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  unfold localTwirl2 productTwoCopy backTwirl2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hsingle (u : I → S) :
      (((productOperator (fun i => (U i (u i))ᴴ)) ⊗ₖ (productOperator (fun i => (U i (u i))ᴴ))) *
        (Matrix.of fun (a b : (I → Fin d) × (I → Fin d)) => ∏ i : I, O i (a.1 i, a.2 i) (b.1 i, b.2 i)) *
        ((productOperator (fun i => U i (u i))) ⊗ₖ (productOperator (fun i => U i (u i)))))
        (x₁, x₂) (y₁, y₂) =
      ∏ i : I, ((((U i (u i))ᴴ ⊗ₖ (U i (u i))ᴴ) * O i * (U i (u i) ⊗ₖ U i (u i)))
        (x₁ i, x₂ i) (y₁ i, y₂ i)) := by
    have hfactor (i : I) :
        ((((U i (u i))ᴴ ⊗ₖ (U i (u i))ᴴ) * O i * (U i (u i) ⊗ₖ U i (u i)))
          (x₁ i, x₂ i) (y₁ i, y₂ i)) =
        ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
          ((U i (u i))ᴴ (x₁ i) p.1.1 * (U i (u i))ᴴ (x₂ i) p.1.2) *
            O i p.1 p.2 * (U i (u i) p.2.1 (y₁ i) * U i (u i) p.2.2 (y₂ i)) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, productOperator, Matrix.of_apply]
    have hlhs :
        (∑ z : (I → Fin d) × (I → Fin d),
          (∑ w : (I → Fin d) × (I → Fin d),
            ((∏ i, (U i (u i))ᴴ (x₁ i) (w.1 i)) * (∏ i, (U i (u i))ᴴ (x₂ i) (w.2 i))) *
              (∏ i, O i (w.1 i, w.2 i) (z.1 i, z.2 i))) *
            ((∏ i, U i (u i) (z.1 i) (y₁ i)) * (∏ i, U i (u i) (z.2 i) (y₂ i)))) =
        ∑ p : I → (Fin d × Fin d) × (Fin d × Fin d),
          ∏ i : I, ((U i (u i))ᴴ (x₁ i) (p i).1.1 * (U i (u i))ᴴ (x₂ i) (p i).1.2) *
            O i (p i).1 (p i).2 * (U i (u i) (p i).2.1 (y₁ i) * U i (u i) (p i).2.2 (y₂ i)) := by
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      let e : (((I → Fin d) × (I → Fin d)) × ((I → Fin d) × (I → Fin d))) ≃
          (I → (Fin d × Fin d) × (Fin d × Fin d)) :=
        { toFun := fun ⟨z, w⟩ i => ((w.1 i, w.2 i), (z.1 i, z.2 i))
          invFun := fun p => ((fun i => (p i).2.1, fun i => (p i).2.2),
            (fun i => (p i).1.1, fun i => (p i).1.2))
          left_inv := by rintro ⟨⟨z1, z2⟩, ⟨w1, w2⟩⟩; rfl
          right_inv := by intro p; funext i; rfl }
      refine Fintype.sum_equiv e _ _ fun ⟨z, w⟩ => ?_
      simp only [e, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
    exact hlhs
  simp_rw [hsingle, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (s : S) =>
    ((μ i).prob s : ℂ) *
      ((((U i s)ᴴ ⊗ₖ (U i s)ᴴ) * O i * (U i s ⊗ₖ U i s)) (x₁ i, x₂ i) (y₁ i, y₂ i)))).symm

/-- §IV.A Eqs. (27) & (30): twirling the tensor product of local diagonal kernels `o^⊗N` under
independent local unitary 2-designs produces the exact global swap operator `swapOp (I → Fin d)`. -/
theorem localDiagKernelOp_twirl_eq_swap {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {d : ℕ} (hd : 2 ≤ d) (μ : I → FinDist S) (U : I → S → Operator d)
    (h2 : ∀ i, IsUnitary2Design (μ i) (U i)) :
    localTwirl2 μ U (productTwoCopy (fun _ : I => diagLocalKernelOp d)) =
      swapOp (I → Fin d) := by
  rw [localTwirl2_tensor_factorizes]
  simp_rw [diagLocalKernelOp_twirl_eq_swap hd _ _ (h2 _)]
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [productTwoCopy, swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : x₂ = y₁ ∧ x₁ = y₂
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : I, ¬(x₂ i = y₁ i ∧ x₁ i = y₂ i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- §IV.C Eq. (33) driven directly by `IsUnitary2Design` (invoking upstream `global_born_overlap`). -/
theorem global_2design_overlap {S : Type} [Fintype S] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h2 : IsUnitary2Design μ U)
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (sharedSettingPair μ
      (rotatedBornLaw U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s)) ρ hρ)
      (rotatedBornLaw U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s)) σ hσ)).expect
      (fun z => if z.2.1 = z.2.2 then (D : ℝ) else -1) = (ρ * σ).trace.re :=
  global_born_overlap (by omega) μ U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s))
    (unitary2Design_hasProjectiveMoment hD μ U h2) ρ σ hρ hσ

/-- §II.A Eq. (4) driven directly by `IsUnitary2Design` (invoking upstream `global_born_purity`). -/
theorem global_2design_purity {S : Type} [Fintype S] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h2 : IsUnitary2Design μ U)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (sharedSettingPair μ
      (rotatedBornLaw U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s)) ρ hρ)
      (rotatedBornLaw U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s)) ρ hρ)).expect
      (fun z => if z.2.1 = z.2.2 then (D : ℝ) else -1) = (ρ ^ 2).trace.re :=
  global_born_purity (by omega) μ U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s))
    (unitary2Design_hasProjectiveMoment hD μ U h2) ρ hρ

/-- §IV.C Eq. (34) driven directly by independent local `IsUnitary2Design`s (invoking upstream
`LocalKernel.measured_hamming_overlap`). -/
theorem local_2design_measured_overlap {S : Type} [Fintype S] [DecidableEq S] {n d D : ℕ}
    (e : Fin D ≃ (Fin n → Fin d)) (hd : 2 ≤ d)
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator d)
    (h2 : ∀ i, IsUnitary2Design (μ i) (U i))
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (sharedSettingPair (independentSampleLaw μ)
      (rotatedBornLaw (localUnitary e U)
        (local_unitary_valid e U (fun i s => unitary_mem_unitaryGroup (U i s) ((h2 i).1 s))) ρ hρ)
      (rotatedBornLaw (localUnitary e U)
        (local_unitary_valid e U (fun i s => unitary_mem_unitaryGroup (U i s) ((h2 i).1 s))) σ hσ)).expect
      (fun t => (d : ℝ) ^ n * (-(d : ℝ)) ^ (-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) =
      (ρ * σ).trace.re :=
  measured_hamming_overlap e (by omega) μ U
    (fun i s => unitary_mem_unitaryGroup (U i s) ((h2 i).1 s))
    (fun i => unitary2Design_hasProjectiveMoment hd (μ i) (U i) (h2 i))
    ρ σ hρ hσ

/-- §II.A Eq. (5) driven directly by independent local `IsUnitary2Design`s. -/
theorem local_2design_measured_purity {S : Type} [Fintype S] [DecidableEq S] {n d D : ℕ}
    (e : Fin D ≃ (Fin n → Fin d)) (hd : 2 ≤ d)
    (μ : Fin n → FinDist S) (U : Fin n → S → Operator d)
    (h2 : ∀ i, IsUnitary2Design (μ i) (U i))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (sharedSettingPair (independentSampleLaw μ)
      (rotatedBornLaw (localUnitary e U)
        (local_unitary_valid e U (fun i s => unitary_mem_unitaryGroup (U i s) ((h2 i).1 s))) ρ hρ)
      (rotatedBornLaw (localUnitary e U)
        (local_unitary_valid e U (fun i s => unitary_mem_unitaryGroup (U i s) ((h2 i).1 s))) ρ hρ)).expect
      (fun t => (d : ℝ) ^ n * (-(d : ℝ)) ^ (-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) =
      (ρ ^ 2).trace.re := by
  simpa only [pow_two] using local_2design_measured_overlap e hd μ U h2 ρ ρ hρ hρ

/-- §II.A Eq. (5) & §IV.C Eq. (34) subsystem marginalization driven directly by local 2-designs
(invoking upstream `LocalKernel.marginalized_hamming_overlap`). -/
theorem local_2design_marginalized_overlap {I S Y : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype Y] {d e : ℕ} (hd : 2 ≤ d) (μ : I → FinDist S) (U : I → S → Operator d)
    (h2 : ∀ i, IsUnitary2Design (μ i) (U i))
    (F G : (I → S) → FinitePOVM Y e)
    (A B : Matrix ((I → Fin d) × Fin e) ((I → Fin d) × Fin e) ℂ) :
    (∑ z : I → S × Fin d × Fin d,
      ((∏ i, ((μ i).prob (z i).1 : ℂ)) * ((d : ℂ) ^ (Fintype.card I) /
        (-(d : ℂ)) ^ (mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
      (∑ t, (A * (productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.1)) ⊗ₖ
        (F (fun i => (z i).1)).effect t)).trace) *
      (∑ t, (B * (productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.2)) ⊗ₖ
        (G (fun i => (z i).1)).effect t)).trace)) = (A.traceRight * B.traceRight).trace :=
  marginalized_hamming_overlap (by omega) μ U
    (fun i s => unitary_mem_unitaryGroup (U i s) ((h2 i).1 s))
    (fun i => unitary2Design_hasProjectiveMoment hd (μ i) (U i) (h2 i))
    F G A B

/-- Concrete assumption-free `n`-qubit local Clifford purity protocol: independent single-qubit
24-element Clifford rotations on `n` qubits recover `Tr(ρ²)` via the exact Hamming kernel Eq. (5). -/
theorem clifford1_local_qubit_purity {n D : ℕ} (e : Fin D ≃ (Fin n → Fin 2))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    (sharedSettingPair (independentSampleLaw (fun _ : Fin n => clifford1Dist))
      (rotatedBornLaw (localUnitary e (fun _ => clifford1Op))
        (local_unitary_valid e (fun _ => clifford1Op)
          (fun _ g => unitary_mem_unitaryGroup (clifford1Op g) (clifford1Op_unitary g))) ρ hρ)
      (rotatedBornLaw (localUnitary e (fun _ => clifford1Op))
        (local_unitary_valid e (fun _ => clifford1Op)
          (fun _ g => unitary_mem_unitaryGroup (clifford1Op g) (clifford1Op_unitary g))) ρ hρ)).expect
      (fun t => (2 : ℝ) ^ n * (-(2 : ℝ)) ^ (-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) =
      (ρ ^ 2).trace.re :=
  local_2design_measured_purity e (by norm_num) (fun _ => clifford1Dist) (fun _ => clifford1Op)
    (fun _ => clifford1_isUnitary2Design) ρ hρ

end QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
