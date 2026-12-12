/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.MinCliffMUB24.OffDiagonalAndBiased
public import QatlibClassicalShadows.Papers.MinCliffMUB24.MaskSchedule
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Biased-MCM for stabilizer targets, Lemma 2, Proposition 4, and Appendix D.5 Algorithm 2

Formalizes [MinCliffMUB24], §VI Lemma 2 & Proposition 4 Eqs. (22)–(24), Appendix D.3–D.4
Eqs. (D8)–(D21), Appendix D.5 Algorithm 2 Eqs. (D22)–(D27), and the classical / sample complexity
ledger across §IV Eq. (11) and Appendix D.5:
1. **Clifford stabilizer linearity & intersection subspace**: For any `CliffordSetting n`,
   `m ↦ (xLab m, zLab m)` is `ZMod 2`-linear; for any stabilizer target `V` and Clifford setting
   `S`, the shared-stabilizer kernel `stabIntersection V S` has co-dimension `relTableauRank V S`
   matching the `F₂`-rank `rank_{F₂}(C_U)` of the relative tableau `U_S V†`.
2. **Lemma 2 (Eq. (24), Eqs. (D8)–(D16))**:
   - Part 2 (`stabilizer_overlap_dichotomy`): for each setting `S`, the overlap
     `α_{S, b} = Tr(O_V Φ_{S, b})` is uniform on an affine coset of size `2^{r_S}` (taking value
     `2^{-r_S}` on `2^{r_S}` outcomes and `0` on the remaining `2^n - 2^{r_S}` outcomes), so
     `max_b α_{S, b} = 2^{-r_S}`.
   - Part 1 (`stabilizer_max_overlap_sum_eq_two`): over the complete finite-field MUB ensemble
     `fieldCliffordSetting b k`, `∑_U max_b α_{U, b} = ∑_U 2^{-r_U} = 2`.
3. **Proposition 4 (Eqs. (22)–(23), Eqs. (D17)–(D21))**:
   - `totalBasisBound = 1 - 2^{-n}` (`stabilizer_total_basisBound`).
   - For EVERY density state `ρ`, `Var_biased(Ô_V) ≤ (1 - 2^{-n})² ≤ 1` (`prop4_stabilizer_variance_le`),
     yielding `n`-independent sample complexity `O(1 / ε²)` (`stabilizer_chebyshev_copies`,
     `stabilizer_median_confidence`).
   - When `ρ = O_V`, every positive-probability snapshot outputs `Ô_V = 1`, so
     `Var_biased(Ô_V) = 0` (`prop4_stabilizer_self_variance_zero`).
4. **Appendix D.5 Algorithm 2 (Eqs. (D22)–(D27)) & operational complexity ledger**:
   - `findSetting` finds the unique MUB setting for every non-identity Pauli and solves the
     invertible `n × n` `F₂` linear system Eq. (D22) in polynomial basis (`findSetting_linear_eq`,
     `linearSystemMatrix_bijective`).
   - Pauli-list biased sampler `pauliListDist` (Eqs. (D23)–(D25)): unbiased with
     `Var ≤ (∑ |α_l|)²`, matching `D(O₀)²` for distinct Pauli terms, plus Chebyshev copy bound.
   - Stabilizer efficient sampling pushforward (Eqs. (D26)–(D27)): drawing a uniform non-identity
     stabilizer of `V` and invoking `findSetting` induces the exact optimal distribution
     `p_U = (2^{-r_U} - 2^{-n}) / (1 - 2^{-n})`.
   - Explicit binary operation counts: `O(n²)` per non-Z mask (Eq. (11)), `O(n³)` per Algorithm 2
     solve and stabilizer sample (Eq. (D27)), and `O(n³ L)` for `L`-term Pauli-list preprocessing.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Classical
open Module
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
open QatlibClassicalShadows.Papers.MinCliffMUB24.MaskSchedule
open QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
open QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel
open QatlibClassicalShadows.Papers.MinCliffMUB24.OffDiagonalAndBiased

namespace QatlibClassicalShadows.Papers.MinCliffMUB24.StabilizerAndAlgorithm

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Pauli Multiplication, Clifford Linearity, and `ZMod 2` Character Helpers -/

private theorem zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private theorem two_pow_ne_zero (n : ℕ) : (2 : ℂ) ^ n ≠ 0 :=
  pow_ne_zero n (by norm_num)

private theorem word_add_self {n : ℕ} (x : Word n) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

private theorem star_sGate_mul_self (c : ZMod 2) : star (sGate c) * sGate c = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [sGate]

private theorem sGate_ne_zero (c : ZMod 2) : sGate c ≠ 0 := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [sGate]

private theorem sign_ne_zero (c : ZMod 2) : sign c ≠ 0 := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [sign]

private theorem signPhase_eq_one_or_neg_one {z : ℂ} (hz : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have h0 : (z - 1) * (z + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp h0 with h | h
  · left; linear_combination h
  · right; linear_combination h

private theorem dot_add_left {n : ℕ} (x y z : Word n) :
    dot (x + y) z = dot x z + dot y z := by
  unfold dot
  simp [add_mul, Finset.sum_add_distrib]

private theorem dot_add_right {n : ℕ} (x y z : Word n) :
    dot x (y + z) = dot x y + dot x z := by
  unfold dot
  simp [mul_add, Finset.sum_add_distrib]

private theorem dot_smul_left {n : ℕ} (c : ZMod 2) (x y : Word n) :
    dot (c • x) y = c * dot x y := by
  rcases zmod2_cases c with rfl | rfl <;> simp [dot]

private theorem dot_smul_right {n : ℕ} (c : ZMod 2) (x y : Word n) :
    dot x (c • y) = c * dot x y := by
  rcases zmod2_cases c with rfl | rfl <;> simp [dot]

private theorem zPauli_mul {n : ℕ} (m₁ m₂ : Word n) :
    zPauli m₁ * zPauli m₂ = zPauli (m₁ + m₂) := by
  ext a b
  simp only [zPauli, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    rw [walsh_comm m₁ a, walsh_comm m₂ a, ← walsh_add, walsh_comm]
  · simp [h]

/-- Product of two Hermitian Pauli operators equals a nonzero scalar times the sum-labeled Pauli. -/
theorem pauliOp_mul {n : ℕ} (x₁ z₁ x₂ z₂ : Word n) :
    let ω : ℂ :=
      (∏ i : Fin n, sGate (x₁ i * z₁ i)) *
      (∏ i : Fin n, sGate (x₂ i * z₂ i)) *
      walsh z₂ x₁ *
      star (∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i))
    ω ≠ 0 ∧ pauliOp x₁ z₁ * pauliOp x₂ z₂ = ω • pauliOp (x₁ + x₂) (z₁ + z₂) := by
  dsimp only
  have hc1 : (∏ i : Fin n, sGate (x₁ i * z₁ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sGate_ne_zero _
  have hc2 : (∏ i : Fin n, sGate (x₂ i * z₂ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sGate_ne_zero _
  have hc12 : star (∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i)) ≠ 0 :=
    star_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => sGate_ne_zero _)
  have hw : walsh z₂ x₁ ≠ 0 := sign_ne_zero _
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) hw) hc12, ?_⟩
  ext a c
  simp only [Matrix.mul_apply, Matrix.smul_apply, pauliOp, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (a + x₁)]
  · rw [ite_eq_left rfl]
    have hiff : c = a + x₁ + x₂ ↔ c = a + (x₁ + x₂) := by rw [add_assoc]
    by_cases hc : c = a + (x₁ + x₂)
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, walsh_add]
      have hpair : walsh z₁ a * walsh z₂ a = walsh (z₁ + z₂) a := by
        rw [walsh_comm z₁ a, walsh_comm z₂ a, ← walsh_add, walsh_comm]
      have hunit : star (∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i)) *
          (∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i)) = 1 := by
        rw [star_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => star_sGate_mul_self _
      calc
        (∏ i : Fin n, sGate (x₁ i * z₁ i)) * walsh z₁ a *
            ((∏ i : Fin n, sGate (x₂ i * z₂ i)) * (walsh z₂ a * walsh z₂ x₁))
            = (∏ i : Fin n, sGate (x₁ i * z₁ i)) * (∏ i : Fin n, sGate (x₂ i * z₂ i)) *
                walsh z₂ x₁ * 1 * (walsh z₁ a * walsh z₂ a) := by ring
        _ = (∏ i : Fin n, sGate (x₁ i * z₁ i)) * (∏ i : Fin n, sGate (x₂ i * z₂ i)) *
              walsh z₂ x₁ *
              (star (∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i)) *
                (∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i))) *
              walsh (z₁ + z₂) a := by rw [hunit, hpair]
        _ = (∏ i : Fin n, sGate (x₁ i * z₁ i)) * (∏ i : Fin n, sGate (x₂ i * z₂ i)) *
              walsh z₂ x₁ * star (∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i)) *
              ((∏ i : Fin n, sGate ((x₁ + x₂) i * (z₁ + z₂) i)) * walsh (z₁ + z₂) a) := by ring
    · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, mul_zero, mul_zero]
  · intro b _ hb; rw [ite_eq_right hb, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The symplectic label map `m ↦ (S.xLab m, S.zLab m)` of ANY `CliffordSetting n` is automatically
additive over `ZMod 2`. -/
theorem cliffordSetting_label_add {n : ℕ} (S : CliffordSetting n) (m₁ m₂ : Word n) :
    S.xLab (m₁ + m₂) = S.xLab m₁ + S.xLab m₂ ∧ S.zLab (m₁ + m₂) = S.zLab m₁ + S.zLab m₂ := by
  have hmul : (S.unitaryᴴ * zPauli m₁ * S.unitary) * (S.unitaryᴴ * zPauli m₂ * S.unitary) =
      S.unitaryᴴ * zPauli (m₁ + m₂) * S.unitary := by
    calc
      (S.unitaryᴴ * zPauli m₁ * S.unitary) * (S.unitaryᴴ * zPauli m₂ * S.unitary)
          = S.unitaryᴴ * zPauli m₁ * (S.unitary * S.unitaryᴴ) * zPauli m₂ * S.unitary := by
        simp only [Matrix.mul_assoc]
      _ = S.unitaryᴴ * (zPauli m₁ * zPauli m₂) * S.unitary := by
        rw [mul_eq_one_comm.mp S.isUnitary, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = S.unitaryᴴ * zPauli (m₁ + m₂) * S.unitary := by rw [zPauli_mul]
  rw [S.heisenberg m₁, S.heisenberg m₂, S.heisenberg (m₁ + m₂), Matrix.smul_mul, Matrix.mul_smul,
    smul_smul] at hmul
  have hpm := pauliOp_mul (S.xLab m₁) (S.zLab m₁) (S.xLab m₂) (S.zLab m₂)
  rw [hpm.2, smul_smul] at hmul
  have htr := congrArg (fun M => (pauliOp (S.xLab (m₁ + m₂)) (S.zLab (m₁ + m₂)) * M).trace) hmul
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliOp_trace_mul,
    and_self, ↓reduceIte] at htr
  by_contra hne
  rw [ite_eq_right hne, mul_zero] at htr
  have hs : S.signPhase (m₁ + m₂) ≠ 0 := by
    intro hz; have := S.signPhase_sq (m₁ + m₂); rw [hz] at this; norm_num at this
  exact absurd htr.symm (mul_ne_zero hs (two_pow_ne_zero n))

/-- The X-tableau linear map `m ↦ S.xLab m` of any `CliffordSetting n`. -/
def xLabLinear {n : ℕ} (S : CliffordSetting n) : Word n →ₗ[ZMod 2] Word n where
  toFun := S.xLab
  map_add' m₁ m₂ := (cliffordSetting_label_add S m₁ m₂).1
  map_smul' c m := by
    rcases zmod2_cases c with rfl | rfl
    · simp [(cliffordSetting_zero_label S).1]
    · simp

/-- The Z-tableau linear map `m ↦ S.zLab m` of any `CliffordSetting n`. -/
def zLabLinear {n : ℕ} (S : CliffordSetting n) : Word n →ₗ[ZMod 2] Word n where
  toFun := S.zLab
  map_add' m₁ m₂ := (cliffordSetting_label_add S m₁ m₂).2
  map_smul' c m := by
    rcases zmod2_cases c with rfl | rfl
    · simp [(cliffordSetting_zero_label S).2]
    · simp

private theorem exists_dot_repr_on_submodule {n : ℕ} (H : Submodule (ZMod 2) (Word n))
    (φ : H →ₗ[ZMod 2] ZMod 2) :
    ∃ b₀ : Word n, ∀ m : H, φ m = dot m.1 b₀ := by
  obtain ⟨Q, hHQ⟩ := Submodule.exists_isCompl H
  let φ_ext : Word n →ₗ[ZMod 2] ZMod 2 := φ.comp (Submodule.projectionOnto H Q hHQ)
  refine ⟨fun i => φ_ext (Pi.single i 1), fun m => ?_⟩
  have hm_eq : m.1 = ∑ i : Fin n, m.1 i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hproj : φ_ext m.1 = φ m := by
    dsimp [φ_ext]
    rw [Submodule.projectionOnto_apply_left hHQ m]
  rw [← hproj]
  conv_lhs => rw [hm_eq]
  rw [map_sum]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- The orthogonal complement `H⊥ = {c | ∀ m ∈ H, dot m c = 0}` of a `ZMod 2`-subspace `H ≤ Word n`. -/
def wordPerp {n : ℕ} (H : Submodule (ZMod 2) (Word n)) : Submodule (ZMod 2) (Word n) where
  carrier := {c : Word n | ∀ m ∈ H, dot m c = 0}
  zero_mem' m _ := by simp [dot]
  add_mem' ha hb m hm := by rw [dot_add_right, ha m hm, hb m hm, add_zero]
  smul_mem' r c hc m hm := by rw [dot_smul_right, hc m hm, mul_zero]

theorem wordPerp_finrank {n : ℕ} (H : Submodule (ZMod 2) (Word n)) :
    Module.finrank (ZMod 2) (wordPerp H) = n - Module.finrank (ZMod 2) H := by
  let evalH : Word n →ₗ[ZMod 2] (H →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun c =>
        { toFun := fun m => dot m.1 c
          map_add' := fun m₁ m₂ => dot_add_left m₁.1 m₂.1 c
          map_smul' := fun r m => by simpa [smul_eq_mul] using dot_smul_left r m.1 c }
      map_add' := fun c₁ c₂ => by
        ext m; exact dot_add_right m.1 c₁ c₂
      map_smul' := fun r c => by
        ext m; simpa [smul_eq_mul] using dot_smul_right r m.1 c }
  have hker : LinearMap.ker evalH = wordPerp H := by
    ext c
    simp only [LinearMap.mem_ker, wordPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h m hm
      have := LinearMap.congr_fun h ⟨m, hm⟩
      simpa [evalH] using this
    · intro h
      ext ⟨m, hm⟩
      exact h m hm
  have hsurj : Function.Surjective evalH := by
    intro φ
    obtain ⟨b₀, hb₀⟩ := exists_dot_repr_on_submodule H φ
    refine ⟨b₀, ?_⟩
    ext m
    exact (hb₀ m).symm
  have hrange : LinearMap.range evalH = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker evalH
  rw [hrange, hker, finrank_top, Module.finrank_fin_fun] at hrn
  have hdual : Module.finrank (ZMod 2) (H →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) H :=
    Subspace.dual_finrank_eq
  rw [hdual] at hrn
  omega

private theorem sum_walsh_submodule {n : ℕ} (H : Submodule (ZMod 2) (Word n)) (c : Word n) :
    (∑ m : H, walsh m.1 c) = if c ∈ wordPerp H then (Fintype.card H : ℂ) else 0 := by
  by_cases hc : c ∈ wordPerp H
  · rw [ite_eq_left hc]
    have h1 (m : H) : walsh m.1 c = 1 := by
      unfold walsh
      rw [hc m.1 m.2, AddChar.map_zero_eq_one]
    simp [h1]
  · rw [ite_eq_right hc]
    have hex : ∃ m₀ : H, dot m₀.1 c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (fun m hm => hall ⟨m, hm⟩)
    rcases hex with ⟨m₀, hm₀⟩
    have hm₀1 : dot m₀.1 c = 1 := by
      rcases zmod2_cases (dot m₀.1 c) with h | h
      · exact absurd h hm₀
      · exact h
    have hshift : (∑ m : H, walsh m.1 c) = -(∑ m : H, walsh m.1 c) := by
      have hbij : (∑ m : H, walsh m.1 c) = ∑ m : H, walsh (m + m₀).1 c :=
        (Fintype.sum_equiv (Equiv.addRight m₀) (fun m => walsh (m + m₀).1 c)
          (fun m => walsh m.1 c) (fun _ => rfl)).symm
      conv_lhs => rw [hbij]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      change walsh (m.1 + m₀.1) c = -walsh m.1 c
      rw [walsh_comm (m.1 + m₀.1) c, walsh_add, walsh_comm c m.1, walsh_comm c m₀.1]
      have hw : walsh m₀.1 c = -1 := by
        unfold walsh; rw [hm₀1]; norm_num [sign]
      rw [hw]; ring
    linear_combination hshift / 2

/-! ## Section 2: Lemma 2 — Stabilizer Overlap Dichotomy and `∑_U max_b α_{U,b} = 2` -/

/-- Pure stabilizer state projector `O_V = V† |0⟩⟨0| V` associated with a Clifford setting `V`. -/
def stabState {n : ℕ} (V : CliffordSetting n) : Matrix (Word n) (Word n) ℂ :=
  V.unitaryᴴ * Matrix.single (0 : Word n) (0 : Word n) 1 * V.unitary

theorem stabState_hermitian {n : ℕ} (V : CliffordSetting n) : (stabState V)ᴴ = stabState V := by
  unfold stabState
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  have hs : (Matrix.single (0 : Word n) (0 : Word n) (1 : ℂ))ᴴ = Matrix.single 0 0 1 := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
    by_cases h : (0 : Word n) = a ∧ (0 : Word n) = b
    · rcases h with ⟨ha, hb⟩; subst ha hb; simp
    · have h' : ¬((0 : Word n) = b ∧ (0 : Word n) = a) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
      rw [ite_eq_right h', ite_eq_right h, star_zero]
  rw [hs]

theorem stabState_trace {n : ℕ} (V : CliffordSetting n) : (stabState V).trace = 1 := by
  unfold stabState
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp V.isUnitary, Matrix.one_mul,
    Matrix.trace_single_eq_same]

/-- Intersection subspace `H_{V, S} = {m : Word n | ∃ k, (S.xLab m, S.zLab m) = (V.xLab k, V.zLab k)}`,
equivalently `{m | V U_S† Z_m U_S V† ▷ Z^⊗n}` (Appendix D.3 Eq. (D9)). -/
def stabIntersection {n : ℕ} (V S : CliffordSetting n) : Submodule (ZMod 2) (Word n) where
  carrier := {m : Word n | ∃ k : Word n, S.xLab m = V.xLab k ∧ S.zLab m = V.zLab k}
  zero_mem' := ⟨0, (cliffordSetting_zero_label S).1.trans (cliffordSetting_zero_label V).1.symm,
    (cliffordSetting_zero_label S).2.trans (cliffordSetting_zero_label V).2.symm⟩
  add_mem' := by
    rintro m₁ m₂ ⟨k₁, hx₁, hz₁⟩ ⟨k₂, hx₂, hz₂⟩
    refine ⟨k₁ + k₂, ?_, ?_⟩
    · rw [(cliffordSetting_label_add S m₁ m₂).1, (cliffordSetting_label_add V k₁ k₂).1, hx₁, hx₂]
    · rw [(cliffordSetting_label_add S m₁ m₂).2, (cliffordSetting_label_add V k₁ k₂).2, hz₁, hz₂]
  smul_mem' := by
    rintro c m ⟨k, hx, hz⟩
    rcases zmod2_cases c with rfl | rfl
    · exact ⟨0, by simp [(cliffordSetting_zero_label S).1, (cliffordSetting_zero_label V).1],
        by simp [(cliffordSetting_zero_label S).2, (cliffordSetting_zero_label V).2]⟩
    · exact ⟨k, by simpa using hx, by simpa using hz⟩

/-- Relative tableau rank `r_{V, S} = n - dim_{F₂}(H_{V, S})` (Appendix D.3 & D.5 Eq. (D27)). -/
def relTableauRank {n : ℕ} (V S : CliffordSetting n) : ℕ :=
  n - Module.finrank (ZMod 2) (stabIntersection V S)

theorem finrank_stabIntersection_le {n : ℕ} (V S : CliffordSetting n) :
    Module.finrank (ZMod 2) (stabIntersection V S) ≤ n := by
  have h := Submodule.finrank_le (stabIntersection V S)
  rwa [Module.finrank_fin_fun] at h

theorem relTableauRank_le {n : ℕ} (V S : CliffordSetting n) :
    relTableauRank V S ≤ n := Nat.sub_le _ _

/-- Equivalence between `relTableauRank V S` and the `F₂`-rank `rank_{F₂}(C)` of the X-tableau of
any composite Clifford `UV` realizing `U_S V†` (Appendix D.3 & D.5 Eq. (D27)). -/
theorem relTableauRank_eq_relative_xTableau_rank {n : ℕ} (V S UV : CliffordSetting n)
    (hUV : UV.unitary = S.unitary * V.unitaryᴴ) :
    LinearMap.ker (xLabLinear UV) = stabIntersection V S ∧
      Module.finrank (ZMod 2) (LinearMap.range (xLabLinear UV)) = relTableauRank V S := by
  have hker : LinearMap.ker (xLabLinear UV) = stabIntersection V S := by
    ext m
    simp only [LinearMap.mem_ker, xLabLinear, LinearMap.coe_mk, AddHom.coe_mk,
      stabIntersection, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    have hconj : V.unitary * (S.unitaryᴴ * zPauli m * S.unitary) * V.unitaryᴴ =
        UV.signPhase m • pauliOp (UV.xLab m) (UV.zLab m) := by
      rw [← UV.heisenberg m, hUV, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    constructor
    · intro hx0
      refine ⟨UV.zLab m, ?_⟩
      have hstep : S.unitaryᴴ * zPauli m * S.unitary =
          UV.signPhase m • (V.unitaryᴴ * zPauli (UV.zLab m) * V.unitary) := by
        rw [hx0, pauliOp_zero_left] at hconj
        calc
          S.unitaryᴴ * zPauli m * S.unitary
              = (V.unitaryᴴ * V.unitary) * (S.unitaryᴴ * zPauli m * S.unitary) *
                  (V.unitaryᴴ * V.unitary) := by
                rw [V.isUnitary, Matrix.one_mul, Matrix.mul_one]
          _ = V.unitaryᴴ * (V.unitary * (S.unitaryᴴ * zPauli m * S.unitary) * V.unitaryᴴ) *
                V.unitary := by simp only [Matrix.mul_assoc]
          _ = V.unitaryᴴ * (UV.signPhase m • zPauli (UV.zLab m)) * V.unitary := by rw [hconj]
          _ = UV.signPhase m • (V.unitaryᴴ * zPauli (UV.zLab m) * V.unitary) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [S.heisenberg m, V.heisenberg (UV.zLab m), smul_smul] at hstep
      have htr := congrArg (fun M => (pauliOp (S.xLab m) (S.zLab m) * M).trace) hstep
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliOp_trace_mul,
        and_self, ↓reduceIte] at htr
      by_contra hne
      rw [ite_eq_right hne, mul_zero] at htr
      have hs : S.signPhase m ≠ 0 := by
        intro hz; have := S.signPhase_sq m; rw [hz] at this; norm_num at this
      exact absurd htr (mul_ne_zero hs (two_pow_ne_zero n))
    · rintro ⟨k, hx, hz⟩
      have hstep : V.unitary * (S.unitaryᴴ * zPauli m * S.unitary) * V.unitaryᴴ =
          (S.signPhase m * V.signPhase k) • zPauli k := by
        have hSV : S.unitaryᴴ * zPauli m * S.unitary =
            (S.signPhase m * V.signPhase k) • (V.unitaryᴴ * zPauli k * V.unitary) := by
          rw [S.heisenberg m, V.heisenberg k, hx, hz, smul_smul]
          congr 1
          calc
            S.signPhase m = S.signPhase m * 1 := (mul_one _).symm
            _ = S.signPhase m * (V.signPhase k ^ 2) := by rw [V.signPhase_sq k]
            _ = S.signPhase m * V.signPhase k * V.signPhase k := by ring
        rw [hSV, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc
          V.unitary * (V.unitaryᴴ * zPauli k * V.unitary) * V.unitaryᴴ
              = (V.unitary * V.unitaryᴴ) * zPauli k * (V.unitary * V.unitaryᴴ) := by
            simp only [Matrix.mul_assoc]
          _ = zPauli k := by
            rw [mul_eq_one_comm.mp V.isUnitary, Matrix.one_mul, Matrix.mul_one]
      rw [hstep, ← pauliOp_zero_left k] at hconj
      have htr := congrArg (fun M => (pauliOp 0 k * M).trace) hconj
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliOp_trace_mul,
        and_self, ↓reduceIte] at htr
      by_contra hxne
      have hne : ¬((0 : Word n) = UV.xLab m ∧ k = UV.zLab m) := fun ⟨h, _⟩ => hxne h.symm
      rw [ite_eq_right hne, mul_zero] at htr
      have hs : S.signPhase m * V.signPhase k ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · intro h0; have := S.signPhase_sq m; rw [h0] at this; norm_num at this
        · intro h0; have := V.signPhase_sq k; rw [h0] at this; norm_num at this
      exact absurd htr (mul_ne_zero hs (two_pow_ne_zero n))
  refine ⟨hker, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (xLabLinear UV)
  rw [hker, Module.finrank_fin_fun] at hrn
  unfold relTableauRank
  omega

/-- Overlap `α_{S, b} = Tr(O_V Φ_{S, b}) = ⟨0| V U_S† |b⟩⟨b| U_S V† |0⟩` (Appendix D.3 Eq. (D8)). -/
def stabOverlap {n : ℕ} (V S : CliffordSetting n) (b : Word n) : ℝ :=
  (stabState V * (S.unitaryᴴ * Matrix.single b b 1 * S.unitary)).trace.re

/-- Lemma 2 Part 2 (Appendix D.3 Eqs. (D8)–(D16)): for ANY stabilizer state `O_V` and ANY
Clifford setting `S`, there exists a binary shift `b₀ : Word n` such that `stabOverlap V S b`
takes the uniform value `2^{-r_S}` on the affine coset `{b | b + b₀ ∈ wordPerp (stabIntersection V S)}`
of cardinality `2^{r_S}`, and `0` on the remaining `2^n - 2^{r_S}` outcomes. -/
theorem stabilizer_overlap_dichotomy {n : ℕ} (V S : CliffordSetting n) :
    let H := stabIntersection V S
    let r := relTableauRank V S
    ∃ b₀ : Word n,
      (∀ b : Word n,
        stabOverlap V S b =
          if b + b₀ ∈ wordPerp H then (1 / (2 : ℝ) ^ r) else 0) ∧
      (Finset.univ.filter (fun b : Word n => b + b₀ ∈ wordPerp H)).card = 2 ^ r ∧
      (Finset.univ.filter (fun b : Word n => b + b₀ ∉ wordPerp H)).card = 2 ^ n - 2 ^ r := by
  dsimp only
  let H := stabIntersection V S
  let r := relTableauRank V S
  have hfin_le : Module.finrank (ZMod 2) H ≤ n := finrank_stabIntersection_le V S
  have hcardH : Fintype.card H = 2 ^ Module.finrank (ZMod 2) H := by
    simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := H))
  have hcardPerp : Fintype.card (wordPerp H) = 2 ^ r := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := wordPerp H)
    rw [ZMod.card, wordPerp_finrank H] at hc
    exact hc
  let kOf : H → Word n := fun m => Classical.choose m.2
  have hkOf_spec (m : H) : S.xLab m.1 = V.xLab (kOf m) ∧ S.zLab m.1 = V.zLab (kOf m) :=
    Classical.choose_spec m.2
  have hkOf_uniq (m : H) (k : Word n) (h : S.xLab m.1 = V.xLab k ∧ S.zLab m.1 = V.zLab k) :
      k = kOf m :=
    cliffordSetting_label_injective V (Prod.ext (h.1.symm.trans (hkOf_spec m).1)
      (h.2.symm.trans (hkOf_spec m).2))
  have hkOf_add (m₁ m₂ : H) : kOf (m₁ + m₂) = kOf m₁ + kOf m₂ := by
    symm
    apply hkOf_uniq (m₁ + m₂)
    exact ⟨by change S.xLab (m₁.1 + m₂.1) = _
              rw [(cliffordSetting_label_add S m₁.1 m₂.1).1,
        (cliffordSetting_label_add V (kOf m₁) (kOf m₂)).1, (hkOf_spec m₁).1, (hkOf_spec m₂).1],
      by change S.zLab (m₁.1 + m₂.1) = _
         rw [(cliffordSetting_label_add S m₁.1 m₂.1).2,
        (cliffordSetting_label_add V (kOf m₁) (kOf m₂)).2, (hkOf_spec m₁).2, (hkOf_spec m₂).2]⟩
  let χ : H → ℂ := fun m => S.signPhase m.1 * V.signPhase (kOf m)
  have hχ_sq (m : H) : χ m ^ 2 = 1 := by
    dsimp only [χ]
    rw [mul_pow, S.signPhase_sq, V.signPhase_sq, mul_one]
  have hχ_rel (m : H) :
      S.unitaryᴴ * zPauli m.1 * S.unitary = χ m • (V.unitaryᴴ * zPauli (kOf m) * V.unitary) := by
    rw [S.heisenberg m.1, V.heisenberg (kOf m), (hkOf_spec m).1, (hkOf_spec m).2, smul_smul]
    congr 1
    dsimp only [χ]
    calc
      S.signPhase m.1 = S.signPhase m.1 * 1 := (mul_one _).symm
      _ = S.signPhase m.1 * V.signPhase (kOf m) ^ 2 := by rw [V.signPhase_sq]
      _ = S.signPhase m.1 * V.signPhase (kOf m) * V.signPhase (kOf m) := by ring
  have hχ_mul (m₁ m₂ : H) : χ (m₁ + m₂) = χ m₁ * χ m₂ := by
    have hL : S.unitaryᴴ * zPauli (m₁.1 + m₂.1) * S.unitary =
        χ (m₁ + m₂) • (V.unitaryᴴ * zPauli (kOf m₁ + kOf m₂) * V.unitary) := by
      simpa [hkOf_add m₁ m₂] using hχ_rel (m₁ + m₂)
    have hR : (S.unitaryᴴ * zPauli m₁.1 * S.unitary) * (S.unitaryᴴ * zPauli m₂.1 * S.unitary) =
        (χ m₁ * χ m₂) • (V.unitaryᴴ * zPauli (kOf m₁ + kOf m₂) * V.unitary) := by
      rw [hχ_rel m₁, hχ_rel m₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      calc
        (V.unitaryᴴ * zPauli (kOf m₁) * V.unitary) * (V.unitaryᴴ * zPauli (kOf m₂) * V.unitary)
            = V.unitaryᴴ * zPauli (kOf m₁) * (V.unitary * V.unitaryᴴ) *
                zPauli (kOf m₂) * V.unitary := by simp only [Matrix.mul_assoc]
        _ = V.unitaryᴴ * (zPauli (kOf m₁) * zPauli (kOf m₂)) * V.unitary := by
          rw [mul_eq_one_comm.mp V.isUnitary, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V.unitaryᴴ * zPauli (kOf m₁ + kOf m₂) * V.unitary := by rw [zPauli_mul]
    have hsame : (S.unitaryᴴ * zPauli m₁.1 * S.unitary) * (S.unitaryᴴ * zPauli m₂.1 * S.unitary) =
        S.unitaryᴴ * zPauli (m₁.1 + m₂.1) * S.unitary := by
      calc
        (S.unitaryᴴ * zPauli m₁.1 * S.unitary) * (S.unitaryᴴ * zPauli m₂.1 * S.unitary)
            = S.unitaryᴴ * zPauli m₁.1 * (S.unitary * S.unitaryᴴ) *
                zPauli m₂.1 * S.unitary := by simp only [Matrix.mul_assoc]
        _ = S.unitaryᴴ * (zPauli m₁.1 * zPauli m₂.1) * S.unitary := by
          rw [mul_eq_one_comm.mp S.isUnitary, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S.unitaryᴴ * zPauli (m₁.1 + m₂.1) * S.unitary := by rw [zPauli_mul]
    rw [hL] at hsame
    rw [hsame] at hR
    have htr := congrArg (fun M =>
      ((V.unitaryᴴ * zPauli (kOf m₁ + kOf m₂) * V.unitary) * M).trace) hR
    have hsq1 : ((V.unitaryᴴ * zPauli (kOf m₁ + kOf m₂) * V.unitary) *
        (V.unitaryᴴ * zPauli (kOf m₁ + kOf m₂) * V.unitary)).trace = (2 : ℂ) ^ n := by
      rw [V.heisenberg, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, pauliOp_sq, Matrix.trace_one, Fintype.card_pi]
      simp only [Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ, Nat.cast_pow,
        Nat.cast_ofNat]
      calc
        V.signPhase (kOf m₁ + kOf m₂) * (V.signPhase (kOf m₁ + kOf m₂) * (2 : ℂ) ^ n)
            = V.signPhase (kOf m₁ + kOf m₂) ^ 2 * (2 : ℂ) ^ n := by ring
        _ = (2 : ℂ) ^ n := by rw [V.signPhase_sq, one_mul]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hsq1] at htr
    exact mul_right_cancel₀ (two_pow_ne_zero n) htr
  let φ_fun : H → ZMod 2 := fun m => if χ m = 1 then 0 else 1
  have hχ_eq_sign (m : H) : χ m = sign (φ_fun m) := by
    dsimp only [φ_fun]
    rcases signPhase_eq_one_or_neg_one (hχ_sq m) with h | h
    · rw [ite_eq_left h, h]; norm_num [sign]
    · have hne : χ m ≠ 1 := by rw [h]; norm_num
      rw [ite_eq_right hne, h]; norm_num [sign]
  have hφ_add (m₁ m₂ : H) : φ_fun (m₁ + m₂) = φ_fun m₁ + φ_fun m₂ := by
    have hs := hχ_mul m₁ m₂
    rw [hχ_eq_sign, hχ_eq_sign, hχ_eq_sign, ← sign.map_add_eq_mul] at hs
    rcases zmod2_cases (φ_fun (m₁ + m₂)) with h1 | h1 <;>
      rcases zmod2_cases (φ_fun m₁ + φ_fun m₂) with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at hs; norm_num [sign] at hs
    · rw [h1, h2] at hs; norm_num [sign] at hs
    · rw [h1, h2]
  have hφ_zero : φ_fun 0 = 0 := by
    have h := hφ_add 0 0
    rw [add_zero] at h
    rcases zmod2_cases (φ_fun 0) with h0 | h0
    · exact h0
    · rw [h0] at h
      have hne : (1 : ZMod 2) ≠ 1 + 1 := by decide
      exact absurd h hne
  let φ : H →ₗ[ZMod 2] ZMod 2 :=
    { toFun := φ_fun
      map_add' := hφ_add
      map_smul' := fun c m => by
        rcases zmod2_cases c with rfl | rfl
        · simp [hφ_zero]
        · simp }
  obtain ⟨b₀, hb₀⟩ := exists_dot_repr_on_submodule H φ
  have hχ_walsh (m : H) : χ m = walsh m.1 b₀ := by
    rw [hχ_eq_sign m]
    change sign (φ m) = walsh m.1 b₀
    rw [hb₀ m]
    rfl
  have htrace_eq (b : Word n) :
      (stabState V * (S.unitaryᴴ * Matrix.single b b 1 * S.unitary)).trace =
        (1 / (2 : ℂ) ^ n) * ∑ m : H, walsh m.1 (b + b₀) := by
    have hw0 (x : Word n) : walsh (0 : Word n) x = 1 := by
      simp [walsh, dot, AddChar.map_zero_eq_one]
    unfold stabState
    rw [cliffordProj_eq_stabilizer_sum V.unitary 0, cliffordProj_eq_stabilizer_sum S.unitary b]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hw0, one_mul]
    simp_rw [V.heisenberg, S.heisenberg, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, pauliOp_trace_mul]
    have hinner (m : Word n) :
        (∑ k : Word n,
          V.signPhase k * (S.signPhase m *
            if V.xLab k = S.xLab m ∧ V.zLab k = S.zLab m then (2 : ℂ) ^ n else 0)) =
        if m ∈ H then (2 : ℂ) ^ n * walsh m b₀ else 0 := by
      by_cases hm : m ∈ H
      · rw [ite_eq_left hm]
        let mH : H := ⟨m, hm⟩
        rw [Finset.sum_eq_single (kOf mH)]
        · rw [ite_eq_left ⟨(hkOf_spec mH).1.symm, (hkOf_spec mH).2.symm⟩]
          have hχw : S.signPhase m * V.signPhase (kOf mH) = walsh m b₀ := hχ_walsh mH
          calc
            V.signPhase (kOf mH) * (S.signPhase m * (2 : ℂ) ^ n)
                = (2 : ℂ) ^ n * (S.signPhase m * V.signPhase (kOf mH)) := by ring
            _ = (2 : ℂ) ^ n * walsh m b₀ := by rw [hχw]
        · intro k _ hk
          have hne : ¬(V.xLab k = S.xLab m ∧ V.zLab k = S.zLab m) := by
            rintro ⟨hx, hz⟩
            exact hk (hkOf_uniq mH k ⟨hx.symm, hz.symm⟩)
          rw [ite_eq_right hne, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : ¬(V.xLab k = S.xLab m ∧ V.zLab k = S.zLab m) := by
          rintro ⟨hx, hz⟩
          exact hm ⟨k, hx.symm, hz.symm⟩
        rw [ite_eq_right hne, mul_zero, mul_zero]
    simp_rw [hinner]
    have hterm (m : Word n) :
        walsh b m * ((1 / (2 : ℂ) ^ n) * (if m ∈ H then (2 : ℂ) ^ n * walsh m b₀ else 0)) =
        if m ∈ H then walsh m (b + b₀) else 0 := by
      by_cases hm : m ∈ H
      · rw [ite_eq_left hm, ite_eq_left hm]
        have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
        calc
          walsh b m * ((1 / (2 : ℂ) ^ n) * ((2 : ℂ) ^ n * walsh m b₀))
              = (1 / (2 : ℂ) ^ n * (2 : ℂ) ^ n) * (walsh m b * walsh m b₀) := by
                rw [walsh_comm b m]; ring
          _ = walsh m (b + b₀) := by rw [one_div_mul_cancel h2, one_mul, ← walsh_add]
      · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, mul_zero]
    simp_rw [hterm]
    congr 1
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (m : H) _ => m.1)
      (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  refine ⟨b₀, ?_, ?_, ?_⟩
  · intro b
    unfold stabOverlap
    rw [htrace_eq b, sum_walsh_submodule H (b + b₀)]
    by_cases hmem : b + b₀ ∈ wordPerp H
    · rw [ite_eq_left hmem, ite_eq_left hmem, hcardH]
      have hpow : (2 : ℝ) ^ Module.finrank (ZMod 2) H * (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
        rw [← pow_add, show Module.finrank (ZMod 2) H + r = n by
          have := finrank_stabIntersection_le V S
          unfold H r relTableauRank
          omega]
      have hratio : (1 / (2 : ℂ) ^ n) * ((2 ^ Module.finrank (ZMod 2) H : ℕ) : ℂ) =
          ((1 / (2 : ℝ) ^ r : ℝ) : ℂ) := by
        push_cast
        have h2n : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
        have h2r : (2 : ℂ) ^ r ≠ 0 := two_pow_ne_zero r
        have hpowC : (2 : ℂ) ^ Module.finrank (ZMod 2) H * (2 : ℂ) ^ r = (2 : ℂ) ^ n := by
          exact_mod_cast hpow
        field_simp [h2n, h2r]
        exact hpowC
      rw [hratio, Complex.ofReal_re]
    · rw [ite_eq_right hmem, ite_eq_right hmem, mul_zero, Complex.zero_re]
  · have hbij : (Finset.univ.filter (fun b : Word n => b + b₀ ∈ wordPerp H)).card =
        Fintype.card (wordPerp H) := by
      rw [← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (c : wordPerp H) _ => c.1 + b₀)
        (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [add_assoc, word_add_self, c.2]⟩)
        (fun c₁ _ c₂ _ h => by
          ext i
          have hi := congrFun h i
          have h1 := congrArg (· + b₀ i) hi
          simpa [add_assoc, CharTwo.add_self_eq_zero] using h1)
        (fun b hb => ⟨⟨b + b₀, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, by
          simp [add_assoc, word_add_self]⟩)
    exact hbij.trans hcardPerp
  · have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Word n))) (p := fun b : Word n => b + b₀ ∈ wordPerp H)
    have hcardW : (Finset.univ : Finset (Word n)).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_pi]; simp
    have hpos_card : (Finset.univ.filter (fun b : Word n => b + b₀ ∈ wordPerp H)).card = 2 ^ r := by
      rw [← hcardPerp, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (c : wordPerp H) _ => c.1 + b₀)
        (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [add_assoc, word_add_self, c.2]⟩)
        (fun c₁ _ c₂ _ h => by
          ext i
          have hi := congrFun h i
          have h1 := congrArg (· + b₀ i) hi
          simpa [add_assoc, CharTwo.add_self_eq_zero] using h1)
        (fun b hb => ⟨⟨b + b₀, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, by
          simp [add_assoc, word_add_self]⟩)
    rw [hcardW, hpos_card] at hcompl
    change (Finset.univ.filter (fun b : Word n => b + b₀ ∉ wordPerp H)).card = 2 ^ n - 2 ^ r
    omega

theorem stabOverlap_nonneg {n : ℕ} (V S : CliffordSetting n) (b : Word n) :
    0 ≤ stabOverlap V S b := by
  obtain ⟨b₀, hval, _, _⟩ := stabilizer_overlap_dichotomy V S
  rw [hval b]
  split_ifs <;> positivity

theorem stabOverlap_max_eq {n : ℕ} (V S : CliffordSetting n) :
    (Finset.univ.sup' Finset.univ_nonempty (stabOverlap V S)) =
      1 / (2 : ℝ) ^ relTableauRank V S := by
  obtain ⟨b₀, hval, _, _⟩ := stabilizer_overlap_dichotomy V S
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun b _ => ?_
    rw [hval b]
    split_ifs
    · exact le_rfl
    · positivity
  · have h0 : b₀ + b₀ ∈ wordPerp (stabIntersection V S) := by
      rw [word_add_self]; exact (wordPerp _).zero_mem
    have hle := Finset.le_sup' (stabOverlap V S) (Finset.mem_univ b₀)
    rw [hval b₀, ite_eq_left h0] at hle
    exact hle

/-- Exact cardinality link between the rank formula `2^{-r_S}` and shared non-identity Paulis
(Appendix D.3 Eq. (D11)): `2^{-r_S} = 2^{-n} + |visiblePaulis V ∩ visiblePaulis S| / 2^n`. -/
theorem inv_two_pow_relTableauRank_eq {n : ℕ} (V S : CliffordSetting n) :
    (1 / (2 : ℝ) ^ relTableauRank V S) =
      (1 + ((visiblePaulis V ∩ visiblePaulis S).card : ℝ)) / (2 : ℝ) ^ n := by
  let H := stabIntersection V S
  have hfin_le : Module.finrank (ZMod 2) H ≤ n := finrank_stabIntersection_le V S
  have hcardH : Fintype.card H = 2 ^ Module.finrank (ZMod 2) H := by
    simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := H))
  have hcard_inter :
      (visiblePaulis V ∩ visiblePaulis S).card + 1 = Fintype.card H := by
    have hH_pos : 1 ≤ Fintype.card H := by
      rw [hcardH]; exact Nat.one_le_pow _ _ (by norm_num)
    have hbij : (visiblePaulis V ∩ visiblePaulis S).card =
        (Finset.univ.erase (0 : H)).card := by
      symm
      refine Finset.card_bij (fun (m : H) _ => pauliLabelEquiv n (S.xLab m.1, S.zLab m.1))
        (fun m hm => ?_) (fun m₁ _ m₂ _ h => ?_) (fun P hP => ?_)
      · have hm0 : m.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hm).1 (Subtype.ext h0)
        rcases m.2 with ⟨k, hx, hz⟩
        have hk0 : k ≠ 0 := by
          intro h0
          apply hm0
          have hx0 : S.xLab m.1 = S.xLab 0 := by
            rw [hx, h0, (cliffordSetting_zero_label V).1, (cliffordSetting_zero_label S).1]
          have hz0 : S.zLab m.1 = S.zLab 0 := by
            rw [hz, h0, (cliffordSetting_zero_label V).2, (cliffordSetting_zero_label S).2]
          exact cliffordSetting_label_injective S (Prod.ext hx0 hz0)
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩, by rw [hx, hz]⟩
        · exact Finset.mem_image.mpr ⟨m.1, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m.1⟩, rfl⟩
      · exact Subtype.ext (cliffordSetting_label_injective S ((pauliLabelEquiv n).injective h))
      · rcases Finset.mem_inter.mp hP with ⟨hPV, hPS⟩
        rcases Finset.mem_image.mp hPV with ⟨k, _, hk⟩
        rcases Finset.mem_image.mp hPS with ⟨m, hm, hmP⟩
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        have hlab : (S.xLab m, S.zLab m) = (V.xLab k, V.zLab k) :=
          (pauliLabelEquiv n).injective (hmP.trans hk.symm)
        have hmH : m ∈ H := ⟨k, (Prod.mk.inj hlab).1, (Prod.mk.inj hlab).2⟩
        refine ⟨⟨m, hmH⟩, Finset.mem_erase.mpr ⟨fun hc => hm0 (congrArg Subtype.val hc),
          Finset.mem_univ _⟩, hmP⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hpow : (2 : ℝ) ^ Module.finrank (ZMod 2) H * (2 : ℝ) ^ relTableauRank V S = (2 : ℝ) ^ n := by
    have hsum_deg : Module.finrank (ZMod 2) H + relTableauRank V S = n := by
      have := finrank_stabIntersection_le V S
      unfold H relTableauRank
      omega
    rw [← pow_add, hsum_deg]
  have hnum : (1 + ((visiblePaulis V ∩ visiblePaulis S).card : ℝ)) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) H := by
    have hnat : 1 + (visiblePaulis V ∩ visiblePaulis S).card = 2 ^ Module.finrank (ZMod 2) H := by
      omega
    exact_mod_cast hnat
  rw [hnum]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2r : (2 : ℝ) ^ relTableauRank V S ≠ 0 := by positivity
  field_simp [h2n, h2r]
  rw [mul_comm]
  exact hpow.symm

/-- Lemma 2 Part 1 (Eq. (24) & Appendix D.3 Eq. (D12) / D.4 Eq. (D19)):
over the complete finite-field MUB ensemble `fieldCliffordSetting b k`, for EVERY Clifford
stabilizer target `V`,
`∑_{s : Option K} max_b α_{s, b} = ∑_{s : Option K} 2^{-r_s} = 2`. -/
theorem stabilizer_max_overlap_sum_eq_two {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n) :
    (∑ s : Option K, (Finset.univ.sup' Finset.univ_nonempty
        (stabOverlap V (fieldCliffordSetting b k s)))) = 2 ∧
    (∑ s : Option K, (1 / (2 : ℝ) ^ relTableauRank V (fieldCliffordSetting b k s))) = 2 := by
  have hsum_r :
      (∑ s : Option K, (1 / (2 : ℝ) ^ relTableauRank V (fieldCliffordSetting b k s))) = 2 := by
    simp_rw [inv_two_pow_relTableauRank_eq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      fieldClifford_card b, nsmul_eq_mul, mul_one]
    have hpart : (∑ s : Option K, (visiblePaulis V ∩ visiblePaulis (fieldCliffordSetting b k s)).card) =
        (visiblePaulis V).card := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option K)))
          (fun s => visiblePaulis V ∩ visiblePaulis (fieldCliffordSetting b k s)) := by
        intro s₁ _ s₂ _ hne
        refine Finset.disjoint_left.mpr fun P h1 h2 => hne ?_
        have hPne : P ≠ identityWord n := by
          rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨m, hm, rfl⟩
          intro hid
          have hpair : (V.xLab m, V.zLab m) = (0, 0) :=
            (pauliLabelEquiv n).injective (hid.trans (pauliLabelEquiv_zero n).symm)
          have hm0 : m = 0 := cliffordSetting_label_injective V
            (Prod.ext ((Prod.mk.inj hpair).1.trans (cliffordSetting_zero_label V).1.symm)
              ((Prod.mk.inj hpair).2.trans (cliffordSetting_zero_label V).2.symm))
          exact (Finset.mem_erase.mp hm).1 hm0
        obtain ⟨s₀, _, hs₀⟩ := fieldClifford_unique_setting b k P hPne
        exact (hs₀ s₁ (Finset.mem_inter.mp h1).2).trans (hs₀ s₂ (Finset.mem_inter.mp h2).2).symm
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext P
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, hV, _⟩; exact hV
      · intro hV
        have hPne : P ≠ identityWord n := by
          rcases Finset.mem_image.mp hV with ⟨m, hm, rfl⟩
          intro hid
          have hpair : (V.xLab m, V.zLab m) = (0, 0) :=
            (pauliLabelEquiv n).injective (hid.trans (pauliLabelEquiv_zero n).symm)
          have hm0 : m = 0 := cliffordSetting_label_injective V
            (Prod.ext ((Prod.mk.inj hpair).1.trans (cliffordSetting_zero_label V).1.symm)
              ((Prod.mk.inj hpair).2.trans (cliffordSetting_zero_label V).2.symm))
          exact (Finset.mem_erase.mp hm).1 hm0
        obtain ⟨s₀, hs₀, _⟩ := fieldClifford_unique_setting b k P hPne
        exact ⟨s₀, hV, hs₀⟩
    have hVcard : (visiblePaulis V).card = 2 ^ n - 1 := by
      unfold visiblePaulis
      rw [Finset.card_image_of_injective _ (fun m₁ m₂ h =>
        cliffordSetting_label_injective V ((pauliLabelEquiv n).injective h)),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
      simp
    have hcast : (∑ s : Option K,
        ((visiblePaulis V ∩ visiblePaulis (fieldCliffordSetting b k s)).card : ℝ)) =
        ((2 ^ n - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, hpart, hVcard]
    rw [hcast]
    have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub h1le]
    push_cast
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
    ring
  refine ⟨?_, hsum_r⟩
  simp_rw [stabOverlap_max_eq]
  exact hsum_r

/-! ## Section 3: Proposition 4 — Biased-MCM Variance `≤ 1` and Zero Self-Variance -/

/-- Reindexed stabilizer observable `O_V` on `Fin (2^n)`. -/
def stabOp {n : ℕ} (V : CliffordSetting n) : Operator (2 ^ n) :=
  (stabState V).submatrix (words n) (words n)

theorem stabOp_hermitian {n : ℕ} (V : CliffordSetting n) : (stabOp V)ᴴ = stabOp V := by
  ext r c
  simp only [Matrix.conjTranspose_apply, stabOp, Matrix.submatrix_apply]
  exact congrFun (congrFun (stabState_hermitian V) (words n r)) (words n c)

theorem stabOp_trace {n : ℕ} (V : CliffordSetting n) : (stabOp V).trace = 1 := by
  unfold stabOp
  have htr : ((stabState V).submatrix (words n) (words n)).trace = (stabState V).trace :=
    Fintype.sum_equiv (words n) _ _ fun _ => rfl
  rw [htr, stabState_trace]

private theorem fieldFrame_atom_eq {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (j : Fin (2 ^ n + 1)) (out : Fin (2 ^ n)) :
    (fieldFrame b k).atom j out =
      ((fieldCliffordSetting b k (settings b j)).unitaryᴴ *
        Matrix.single (words n out) (words n out) (1 : ℂ) *
        (fieldCliffordSetting b k (settings b j)).unitary).submatrix (words n) (words n) := by
  unfold fieldFrame physical fieldCliffordSetting
  cases hs : settings b j with
  | none =>
    ext r c
    simp only [hs, Matrix.submatrix_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | some v =>
    ext r c
    simp only [hs, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single (words n out)]
    · rw [Finset.sum_eq_single (words n out)]
      · simp only [and_self, ↓reduceIte, mul_one]
        exact (circuit_effect (mask b k v) (words n out) (words n r) (words n c)).symm
      · intro w _ hw; simp [hw.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro w _ hw; simp [hw.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Exact link between `overlap (fieldFrame b k) (stabOp V)` and `stabOverlap`. -/
theorem fieldFrame_overlap_stabOp {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n)
    (j : Fin (2 ^ n + 1)) (out : Fin (2 ^ n)) :
    overlap (fieldFrame b k) (stabOp V) (j, out) =
      stabOverlap V (fieldCliffordSetting b k (settings b j)) (words n out) := by
  unfold overlap stabOp stabOverlap
  rw [fieldFrame_atom_eq b k j out, Matrix.submatrix_mul_equiv (stabState V) _ (words n) (words n) (words n)]
  have htr : ((stabState V *
      ((fieldCliffordSetting b k (settings b j)).unitaryᴴ *
        Matrix.single (words n out) (words n out) 1 *
        (fieldCliffordSetting b k (settings b j)).unitary)).submatrix (words n) (words n)).trace =
      (stabState V *
        ((fieldCliffordSetting b k (settings b j)).unitaryᴴ *
          Matrix.single (words n out) (words n out) 1 *
          (fieldCliffordSetting b k (settings b j)).unitary)).trace :=
    Fintype.sum_equiv (words n) _ _ fun _ => rfl
  rw [htr]

theorem stabOp_born_nonneg {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n)
    (x : Outcome (2 ^ n)) :
    0 ≤ overlap (fieldFrame b k) (stabOp V) x := by
  rcases x with ⟨j, out⟩
  rw [fieldFrame_overlap_stabOp]
  exact stabOverlap_nonneg V _ _

/-- Exact per-basis bound `B_U = max_b |α_{U, b} - 2^{-n}| = 2^{-r_U} - 2^{-n}` for a stabilizer
target `V` (Appendix D.4 Eq. (D17)). -/
theorem stabilizer_basisBound {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n) (j : Fin (2 ^ n + 1)) :
    basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j =
      1 / (2 : ℝ) ^ relTableauRank V (fieldCliffordSetting b k (settings b j)) -
        1 / (2 : ℝ) ^ n := by
  let S := fieldCliffordSetting b k (settings b j)
  let r := relTableauRank V S
  have hr_le : r ≤ n := relTableauRank_le V S
  obtain ⟨b₀, hval, _, _⟩ := stabilizer_overlap_dichotomy V S
  have hcent (out : Fin (2 ^ n)) :
      overlap (fieldFrame b k) (centeredOp (2 ^ n) (stabOp V)) (j, out) =
        stabOverlap V S (words n out) - 1 / (2 : ℝ) ^ n := by
    have htr := centeredOp_overlap (fieldFrame b k) (stabOp V) (stabOp_hermitian V) (j, out)
    rw [stabOp_trace V, Complex.one_re, fieldFrame_overlap_stabOp] at htr
    simpa [Nat.cast_pow, Nat.cast_ofNat] using htr
  have hle_pow : (1 / (2 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ r := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hr_le
  unfold basisBound
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun out _ => ?_
    rw [hcent out, hval (words n out)]
    by_cases hmem : words n out + b₀ ∈ wordPerp (stabIntersection V S)
    · rw [ite_eq_left hmem, abs_of_nonneg (sub_nonneg.mpr hle_pow)]
    · rw [ite_eq_right hmem, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      by_cases heq : r = n
      · exfalso
        have hH0 : Module.finrank (ZMod 2) (stabIntersection V S) = 0 := by
          unfold r relTableauRank at heq
          have := finrank_stabIntersection_le V S
          omega
        have hperp_top : wordPerp (stabIntersection V S) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [wordPerp_finrank, hH0, Nat.sub_zero, Module.finrank_fin_fun]
        exact hmem (hperp_top ▸ Submodule.mem_top)
      · have hlt : r + 1 ≤ n := by omega
        have h2le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt
        have hdouble : 2 * (1 / (2 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ r := by
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            2 * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
            _ ≤ (2 : ℝ) ^ n := h2le
            _ = 1 * (2 : ℝ) ^ n := by ring
        linarith
  · have h0 : b₀ + b₀ ∈ wordPerp (stabIntersection V S) := by
      rw [word_add_self]; exact (wordPerp _).zero_mem
    let out₀ : Fin (2 ^ n) := (words n).symm b₀
    have hle := Finset.le_sup'
      (fun out : Fin (2 ^ n) => |overlap (fieldFrame b k) (centeredOp (2 ^ n) (stabOp V)) (j, out)|)
      (Finset.mem_univ out₀)
    rw [hcent out₀, show words n out₀ = b₀ from (words n).apply_symm_apply b₀, hval b₀,
      ite_eq_left h0, abs_of_nonneg (sub_nonneg.mpr hle_pow)] at hle
    exact hle

/-- Appendix D.4 Eq. (D17): for every Clifford stabilizer target `V`, the total optimal bound
equals `∑_U B_U = 1 - 2^{-n}`. -/
theorem stabilizer_total_basisBound {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n) :
    totalBasisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) =
      1 - 1 / (2 : ℝ) ^ n := by
  unfold totalBasisBound
  simp_rw [stabilizer_basisBound b k V]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ j : Fin (2 ^ n + 1),
      1 / (2 : ℝ) ^ relTableauRank V (fieldCliffordSetting b k (settings b j))) = 2 := by
    have heq := Fintype.sum_equiv (settings b)
      (fun j : Fin (2 ^ n + 1) =>
        1 / (2 : ℝ) ^ relTableauRank V (fieldCliffordSetting b k (settings b j)))
      (fun s : Option K => 1 / (2 : ℝ) ^ relTableauRank V (fieldCliffordSetting b k s))
      (fun _ => rfl)
    rw [heq]
    exact (stabilizer_max_overlap_sum_eq_two b k V).2
  rw [hsum]
  push_cast
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  ring

theorem stabilizer_total_basisBound_pos {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (hn : 1 ≤ n) (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n) :
    0 < totalBasisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) := by
  rw [stabilizer_total_basisBound]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have hlt : 1 / (2 : ℝ) ^ n < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- Proposition 4 Part 1 (Eq. (22) & Appendix D.4 Eq. (D18)): for ANY `n ≥ 1`, ANY stabilizer
target `O_V`, and ANY input density state `state`, the optimal biased-MCM estimator is unbiased
and has variance at most `(1 - 2^{-n})² ≤ 1` (completely independent of qubit number `n`). -/
theorem prop4_stabilizer_variance_le {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (hn : 1 ≤ n) (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n)
    (state : Operator (2 ^ n)) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x) :
    let p := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V))
      (stabilizer_total_basisBound_pos hn b k V)
    (biasedLaw (fieldFrame b k) state htrace hborn p).expect
        (biasedScore (fieldFrame b k) (stabOp V) p) = (stabOp V * state).trace.re ∧
    (biasedLaw (fieldFrame b k) state htrace hborn p).variance
        (biasedScore (fieldFrame b k) (stabOp V) p) ≤ (1 - 1 / (2 : ℝ) ^ n) ^ 2 ∧
    (biasedLaw (fieldFrame b k) state htrace hborn p).variance
        (biasedScore (fieldFrame b k) (stabOp V) p) ≤ 1 := by
  dsimp only
  have hpos := stabilizer_total_basisBound_pos hn b k V
  set p := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos
  have hmean := biased_score_mean (fieldFrame b k) (by positivity) (field_hermitian b k)
    (stabOp V) state (stabOp_hermitian V) hstate htrace hborn p
    (optBasisDist_supports _ _ _ hpos)
  have hvar := biased_opt_variance_le (fieldFrame b k) (by positivity) (stabOp V) state htrace
    hborn hpos
  rw [stabilizer_total_basisBound b k V] at hvar
  have hle1 : (1 - 1 / (2 : ℝ) ^ n) ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ n := by
      have := hpos; rw [stabilizer_total_basisBound] at this; linarith
    have hle : 1 - 1 / (2 : ℝ) ^ n ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
      linarith
    nlinarith
  exact ⟨hmean, hvar, hvar.trans hle1⟩

/-- Proposition 4 Part 2 (Eq. (23) & Appendix D.4 Eqs. (D20)–(D21)): when the input state equals
the target stabilizer state `ρ = O_V`, EVERY positive-probability biased-MCM snapshot outputs `1`
deterministically, so the estimator has mean `1` and variance IDENTICALLY ZERO (`Var = 0`). -/
theorem prop4_stabilizer_self_variance_zero {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (hn : 1 ≤ n) (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n) :
    let p := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V))
      (stabilizer_total_basisBound_pos hn b k V)
    let law := biasedLaw (fieldFrame b k) (stabOp V) (stabOp_trace V) (stabOp_born_nonneg b k V) p
    law.expect (biasedScore (fieldFrame b k) (stabOp V) p) = 1 ∧
      law.variance (biasedScore (fieldFrame b k) (stabOp V) p) = 0 := by
  dsimp only
  have hpos := stabilizer_total_basisBound_pos hn b k V
  set p := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos
  set law := biasedLaw (fieldFrame b k) (stabOp V) (stabOp_trace V) (stabOp_born_nonneg b k V) p
  have hval_on_supp (x : Outcome (2 ^ n)) (hx : law.prob x ≠ 0) :
      biasedScore (fieldFrame b k) (stabOp V) p x = 1 := by
    rcases x with ⟨j, out⟩
    have hpne : p.prob j ≠ 0 := fun h0 => hx (by simp [law, biasedLaw, h0])
    have hovne : overlap (fieldFrame b k) (stabOp V) (j, out) ≠ 0 :=
      fun h0 => hx (by simp [law, biasedLaw, h0])
    let S := fieldCliffordSetting b k (settings b j)
    let r := relTableauRank V S
    obtain ⟨b₀, hdic, _, _⟩ := stabilizer_overlap_dichotomy V S
    have hov_eq : overlap (fieldFrame b k) (stabOp V) (j, out) = 1 / (2 : ℝ) ^ r := by
      rw [fieldFrame_overlap_stabOp, hdic (words n out)] at hovne ⊢
      by_cases hm : words n out + b₀ ∈ wordPerp (stabIntersection V S)
      · exact ite_eq_left hm
      · exact absurd (ite_eq_right hm) hovne
    have hcent : overlap (fieldFrame b k) (centeredOp (2 ^ n) (stabOp V)) (j, out) =
        1 / (2 : ℝ) ^ r - 1 / (2 : ℝ) ^ n := by
      have h1 := centeredOp_overlap (fieldFrame b k) (stabOp V) (stabOp_hermitian V) (j, out)
      rw [stabOp_trace V, Complex.one_re, hov_eq] at h1
      simpa [Nat.cast_pow, Nat.cast_ofNat] using h1
    have hB : basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j =
        1 / (2 : ℝ) ^ r - 1 / (2 : ℝ) ^ n := stabilizer_basisBound b k V j
    have hBne : 1 / (2 : ℝ) ^ r - 1 / (2 : ℝ) ^ n ≠ 0 := by
      intro h0
      apply hpne
      have hB0 : basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j = 0 :=
        hB.trans h0
      simp only [p, optBasisDist, hB0, zero_div]
    have htot := stabilizer_total_basisBound b k V
    unfold biasedScore
    rw [ite_eq_right hpne, hcent, stabOp_trace V, Complex.one_re]
    simp only [p, optBasisDist, hB, htot, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hBne]
    ring
  have hmean : law.expect (biasedScore (fieldFrame b k) (stabOp V) p) = 1 := by
    unfold FinDist.expect
    have hterm (x : Outcome (2 ^ n)) :
        law.prob x * biasedScore (fieldFrame b k) (stabOp V) p x = law.prob x := by
      by_cases hx : law.prob x = 0
      · simp [hx]
      · rw [hval_on_supp x hx, mul_one]
    simp_rw [hterm]
    exact law.sum_one
  refine ⟨hmean, ?_⟩
  unfold FinDist.variance
  rw [hmean]
  refine Finset.sum_eq_zero fun x _ => ?_
  dsimp only
  by_cases hx : law.prob x = 0
  · simp [hx]
  · rw [hval_on_supp x hx, sub_self, sq, mul_zero, mul_zero]

/-- Dimension-independent Chebyshev fresh-copy bound for Proposition 4: `max 1 ⌈1 / (ε² δ)⌉₊`
copies suffice for ANY `n ≥ 1` and ANY input state `state`. -/
theorem stabilizer_chebyshev_copies {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (hn : 1 ≤ n) (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n)
    (state : Operator (2 ^ n)) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let p := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V))
      (stabilizer_total_basisBound_pos hn b k V)
    let law := biasedLaw (fieldFrame b k) state htrace hborn p
    let N := chebyshevShots 1 ε δ
    law.probEvent (L := N)
      (fun ω => ε < |FinDist.avg (biasedScore (fieldFrame b k) (stabOp V) p) ω -
        (stabOp V * state).trace.re|) ≤ δ := by
  dsimp only
  have hpos := stabilizer_total_basisBound_pos hn b k V
  have h1 := (prop4_stabilizer_variance_le hn b k V state hstate htrace hborn).2.2
  have hvsum :
      (∑ j : Fin (2 ^ n + 1),
        if (optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos).prob j = 0
        then 0
        else (basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j) ^ 2 /
          (optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos).prob j) ≤ 1 := by
    have hsum_eq :
        (∑ j : Fin (2 ^ n + 1),
          if (optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos).prob j = 0
          then 0
          else (basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j) ^ 2 /
            (optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos).prob j) =
        (totalBasisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V))) ^ 2 := by
      have hterm (j : Fin (2 ^ n + 1)) :
          (if (optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos).prob j = 0
           then 0
           else (basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j) ^ 2 /
             (optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos).prob j) =
          basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j *
            totalBasisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) := by
        by_cases hB : basisBound (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) j = 0
        · simp [optBasisDist, hB]
        · have hp := optBasisDist_supports _ _ _ hpos j hB
          rw [ite_eq_right hp]
          simp only [optBasisDist]
          have htot := hpos.ne'
          field_simp [hB, htot]
      simp_rw [hterm, ← Finset.sum_mul]
      unfold totalBasisBound; ring
    rw [hsum_eq, stabilizer_total_basisBound]
    have hnonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ n := by
      have := hpos; rw [stabilizer_total_basisBound] at this; linarith
    have hle : 1 - 1 / (2 : ℝ) ^ n ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
      linarith
    nlinarith
  exact biased_chebyshev_copies (fieldFrame b k) (by positivity) (field_hermitian b k)
    (stabOp V) state (stabOp_hermitian V) hstate htrace hborn _
    (optBasisDist_supports _ _ _ hpos) 1 ε δ hε hδ hvsum

/-- Dimension-independent median-of-means confidence bound for Proposition 4: `O((1/ε²) log(1/δ))`
copies suffice for ANY `n ≥ 1` and ANY input state `state`. -/
theorem stabilizer_median_confidence {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (hn : 1 ≤ n) (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n)
    (state : Operator (2 ^ n)) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let p := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V))
      (stabilizer_total_basisBound_pos hn b k V)
    let law := biasedLaw (fieldFrame b k) state htrace hborn p
    let m := medianBlockSize 1 ε
    let r := medianHalfWidth 1 δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ _ : PUnit, ε < |sharedShotMedian (biasedScore (fieldFrame b k) (stabOp V) p) r m record -
          (stabOp V * state).trace.re|),
      (sharedShotLaw law r m).prob record) ≤ δ := by
  have hprop := prop4_stabilizer_variance_le hn b k V state hstate htrace hborn
  have hconf := shared_shot_median_confidence (Z := PUnit)
    (biasedLaw (fieldFrame b k) state htrace hborn _)
    (fun _ => biasedScore (fieldFrame b k) (stabOp V) _)
    (fun _ => (stabOp V * state).trace.re)
    hε hδ (fun _ => hprop.1) (fun _ => hprop.2.2)
  rw [Fintype.card_punit] at hconf
  refine le_trans (le_of_eq ?_) hconf
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext record
  simp

/-! ## Section 4: Appendix D.5 Algorithm 2, Pauli-List & Stabilizer Samplers, and Cost Ledger -/

/-- Appendix D.5 Algorithm 2: given a non-identity Pauli label `(x, z)`, returns the UNIQUE
setting `s : Option K` in `fieldCliffordSetting b k` stabilizing `pauliOp x z`
(`none` if `x = 0`, otherwise the unique finite-field label `some v` with `row (mask b k v) x = z`). -/
def findSetting {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (x z : Word n) : Option K :=
  if hx : x = 0 then none
  else some (Classical.choose (unique_setting b k x z hx))

/-- Correctness & uniqueness of Algorithm 2 (`findSetting`): for every non-identity Pauli `(x, z)`,
`pauliLabelEquiv n (x, z) ∈ visiblePaulis (fieldCliffordSetting b k s) ↔ s = findSetting b k x z`. -/
theorem findSetting_eq_iff {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (x z : Word n) (hne : (x, z) ≠ (0, 0))
    (s : Option K) :
    pauliLabelEquiv n (x, z) ∈ visiblePaulis (fieldCliffordSetting b k s) ↔
      s = findSetting b k x z := by
  have hPne : pauliLabelEquiv n (x, z) ≠ identityWord n := by
    intro h
    exact hne ((pauliLabelEquiv n).injective (h.trans (pauliLabelEquiv_zero n).symm))
  have hmem : pauliLabelEquiv n (x, z) ∈ visiblePaulis (fieldCliffordSetting b k (findSetting b k x z)) := by
    unfold findSetting
    by_cases hx : x = 0
    · rw [dite_eq_left hx]
      have hz : z ≠ 0 := fun h0 => hne (Prod.ext hx h0)
      unfold visiblePaulis fieldCliffordSetting
      refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩, ?_⟩
      simp [hx]
    · rw [dite_eq_right hx]
      have hspec := Classical.choose_spec (unique_setting b k x z hx)
      unfold visiblePaulis fieldCliffordSetting
      refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, ?_⟩
      change pauliLabelEquiv n (x, row (mask b k (Classical.choose (unique_setting b k x z hx))) x) =
        pauliLabelEquiv n (x, z)
      rw [show row (mask b k (Classical.choose (unique_setting b k x z hx))) x = z from hspec.1]
  obtain ⟨s₀, _, hs₀_uniq⟩ := fieldClifford_unique_setting b k (pauliLabelEquiv n (x, z)) hPne
  have hs0 : findSetting b k x z = s₀ := hs₀_uniq _ hmem
  constructor
  · intro hs
    exact (hs₀_uniq s hs).trans hs0.symm
  · rintro rfl
    exact hmem

/-- Appendix D.5 Eq. (D22) linear-system matrix `M_x(i, l) = ∑_j β^{(l)}_{i+j} x_j` over `F₂`
in a polynomial basis `b i = a^i`. -/
def linearSystemMatrix {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : Basis (Fin n) (ZMod 2) K) (a : K) (k : Fin n) (x : Word n) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i l => ∑ j : Fin n, b.coord k (b l * a ^ ((i : ℕ) + (j : ℕ))) * x j

/-- For any nonzero `x : Word n`, the `n × n` binary linear system Eq. (D22) is nonsingular
(bijective on `Word n`), and `findSetting b k x z` returns its unique solution `v`. -/
theorem findSetting_linear_eq {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (a : K) (hb : ∀ i : Fin n, b i = a ^ (i : ℕ)) (k : Fin n)
    (x z : Word n) (hx : x ≠ 0) :
    let v := Classical.choose (unique_setting b k x z hx)
    findSetting b k x z = some v ∧
    Function.Bijective (linearSystemMatrix b a k x).mulVec ∧
    (linearSystemMatrix b a k x).mulVec (b.equivFun v) = z := by
  dsimp only
  have hact (w : K) : (linearSystemMatrix b a k x).mulVec (b.equivFun w) =
      fun i => ∑ j : Fin n, x j * mask b k w j i := by
    funext i
    unfold Matrix.mulVec dotProduct linearSystemMatrix
    have hswap : (∑ l : Fin n, (∑ j : Fin n, b.coord k (b l * a ^ ((i : ℕ) + (j : ℕ))) * x j) *
          b.equivFun w l) =
        ∑ j : Fin n, x j * (∑ l : Fin n, b.equivFun w l * b.coord k (b l * a ^ ((i : ℕ) + (j : ℕ)))) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [mask_symmetric b k j i w, power_mask_entry b a hb k i j w]
    calc
      (∑ l : Fin n, b.equivFun w l * b.coord k (b l * a ^ ((i : ℕ) + (j : ℕ))))
          = b.coord k ((∑ l : Fin n, b.repr w l • b l) * a ^ ((i : ℕ) + (j : ℕ))) := by
            rw [Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [smul_mul_assoc, map_smul, smul_eq_mul]; rfl
      _ = b.coord k (w * a ^ ((i : ℕ) + (j : ℕ))) := by rw [b.sum_repr]
  have hbij : Function.Bijective (linearSystemMatrix b a k x).mulVec := by
    have hinj : Function.Injective (linearSystemMatrix b a k x).mulVec := by
      intro u₁ u₂ h
      let w₁ := b.equivFun.symm u₁
      let w₂ := b.equivFun.symm u₂
      have hu1 : b.equivFun w₁ = u₁ := b.equivFun.apply_symm_apply u₁
      have hu2 : b.equivFun w₂ = u₂ := b.equivFun.apply_symm_apply u₂
      rw [← hu1, ← hu2, hact w₁, hact w₂] at h
      have hw : w₁ = w₂ := label_injective b k x hx h
      rw [← hu1, ← hu2, hw]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  have hspec := Classical.choose_spec (unique_setting b k x z hx)
  refine ⟨by unfold findSetting; exact dite_eq_right hx, hbij, ?_⟩
  rw [hact]
  exact hspec.1

/-- Linear combination of `L` non-identity Hermitian Pauli operators `O = ∑_{l : Fin L} α_l P_l`
(Appendix D.5 Eqs. (D23)–(D25)). -/
def pauliCombo {n L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word n) :
    Matrix (Word n) (Word n) ℂ :=
  ∑ l : Fin L, (α l : ℂ) • pauliOp (xP l) (zP l)

theorem pauliCombo_hermitian {n L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word n) :
    (pauliCombo α xP zP)ᴴ = pauliCombo α xP zP := by
  unfold pauliCombo
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_smul, pauliOp_hermitian, Complex.star_def, Complex.conj_ofReal]

theorem pauliCombo_trace_zero {n L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word n)
    (hP : ∀ l, (xP l, zP l) ≠ (0, 0)) :
    (pauliCombo α xP zP).trace = 0 := by
  unfold pauliCombo
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.trace_smul, pauliOp_trace, ite_eq_right (fun ⟨h1, h2⟩ => hP l (Prod.ext h1 h2)),
    smul_zero]

/-- Reindexed Pauli-list observable on `Fin (2^n)`. -/
def pauliComboOp {n L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word n) : Operator (2 ^ n) :=
  (pauliCombo α xP zP).submatrix (words n) (words n)

theorem pauliComboOp_hermitian {n L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word n) :
    (pauliComboOp α xP zP)ᴴ = pauliComboOp α xP zP := by
  ext r c
  simp only [Matrix.conjTranspose_apply, pauliComboOp, Matrix.submatrix_apply]
  exact congrFun (congrFun (pauliCombo_hermitian α xP zP) (words n r)) (words n c)

theorem pauliComboOp_trace_zero {n L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word n)
    (hP : ∀ l, (xP l, zP l) ≠ (0, 0)) :
    (pauliComboOp α xP zP).trace = 0 := by
  unfold pauliComboOp
  have htr : ((pauliCombo α xP zP).submatrix (words n) (words n)).trace =
      (pauliCombo α xP zP).trace := Fintype.sum_equiv (words n) _ _ fun _ => rfl
  rw [htr, pauliCombo_trace_zero α xP zP hP]

/-- Total Pauli `ℓ₁` mass `∑_l |α_l|`. -/
def pauliL1Norm {L : ℕ} (α : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, |α l|

/-- Grouped per-setting `ℓ₁` bucket weight `W_s = ∑_{P_l ▶ s} |α_l|` (Appendix D.5 Eq. (D23)–(D24)). -/
def pauliBucketWeight {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (s : Option K) : ℝ :=
  ∑ l : Fin L, if findSetting b k (xP l) (zP l) = s then |α l| else 0

theorem pauliBucketWeight_nonneg {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (s : Option K) :
    0 ≤ pauliBucketWeight b k α xP zP s :=
  Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

theorem sum_pauliBucketWeight {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) :
    (∑ j : Fin (2 ^ n + 1), pauliBucketWeight b k α xP zP (settings b j)) = pauliL1Norm α := by
  have heq := Fintype.sum_equiv (settings b)
    (fun j : Fin (2 ^ n + 1) => pauliBucketWeight b k α xP zP (settings b j))
    (fun s : Option K => pauliBucketWeight b k α xP zP s) (fun _ => rfl)
  rw [heq]
  unfold pauliBucketWeight pauliL1Norm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (findSetting b k (xP l) (zP l))]
  · simp
  · intro s _ hs; simp [hs.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Appendix D.5 Eq. (D23): for every setting `j`, `B_j ≤ ∑_{P_l ▶ settings b j} |α_l|`. -/
theorem pauliCombo_basisBound_le {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (hP : ∀ l, (xP l, zP l) ≠ (0, 0))
    (j : Fin (2 ^ n + 1)) :
    basisBound (fieldFrame b k) (by positivity)
        (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j ≤
      pauliBucketWeight b k α xP zP (settings b j) := by
  have hcent : centeredOp (2 ^ n) (pauliComboOp α xP zP) = pauliComboOp α xP zP := by
    unfold centeredOp
    rw [pauliComboOp_trace_zero α xP zP hP, zero_div, zero_smul, sub_zero]
  rw [hcent]
  unfold basisBound
  refine Finset.sup'_le _ _ fun out _ => ?_
  let s := settings b j
  let S := fieldCliffordSetting b k s
  have hov : overlap (fieldFrame b k) (pauliComboOp α xP zP) (j, out) =
      (∑ l : Fin L, (α l : ℂ) *
        (pauliOp (xP l) (zP l) * (S.unitaryᴴ * Matrix.single (words n out) (words n out) 1 *
          S.unitary)).trace).re := by
    unfold overlap pauliComboOp
    rw [fieldFrame_atom_eq b k j out,
      Matrix.submatrix_mul_equiv (pauliCombo α xP zP) _ (words n) (words n) (words n)]
    have htr : ((pauliCombo α xP zP * (S.unitaryᴴ * Matrix.single (words n out) (words n out) 1 *
        S.unitary)).submatrix (words n) (words n)).trace =
        (pauliCombo α xP zP * (S.unitaryᴴ * Matrix.single (words n out) (words n out) 1 *
          S.unitary)).trace := Fintype.sum_equiv (words n) _ _ fun _ => rfl
    rw [htr]
    unfold pauliCombo
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [hov, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold pauliBucketWeight
  refine Finset.sum_le_sum fun l _ => ?_
  have hsingle :
      (pauliOp (xP l) (zP l) * (S.unitaryᴴ * Matrix.single (words n out) (words n out) 1 *
        S.unitary)).trace =
      (1 / (2 : ℂ) ^ n) * ∑ m : Word n,
        walsh (words n out) m * S.signPhase m *
          (if xP l = S.xLab m ∧ zP l = S.zLab m then (2 : ℂ) ^ n else 0) := by
    rw [cliffordProj_eq_stabilizer_sum S.unitary (words n out)]
    simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [S.heisenberg m, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliOp_trace_mul]
    ring
  by_cases hmatch : findSetting b k (xP l) (zP l) = s
  · rw [ite_eq_left hmatch]
    have hmem : pauliLabelEquiv n (xP l, zP l) ∈ visiblePaulis S :=
      (findSetting_eq_iff b k (xP l) (zP l) (hP l) s).mpr hmatch.symm
    rcases Finset.mem_image.mp hmem with ⟨m₀, _, hm₀⟩
    have hlab : (S.xLab m₀, S.zLab m₀) = (xP l, zP l) := (pauliLabelEquiv n).injective hm₀
    rw [hsingle, Finset.sum_eq_single m₀]
    · rw [ite_eq_left ⟨(Prod.mk.inj hlab).1.symm, (Prod.mk.inj hlab).2.symm⟩]
      have h2 : (2 : ℂ) ^ n ≠ 0 := two_pow_ne_zero n
      have hsimp : (1 / (2 : ℂ) ^ n) * (walsh (words n out) m₀ * S.signPhase m₀ * (2 : ℂ) ^ n) =
          walsh (words n out) m₀ * S.signPhase m₀ := by field_simp [h2]
      rw [hsimp]
      have habs_le : |((α l : ℂ) * (walsh (words n out) m₀ * S.signPhase m₀)).re| ≤
          ‖(α l : ℂ) * (walsh (words n out) m₀ * S.signPhase m₀)‖ := Complex.abs_re_le_norm _
      refine habs_le.trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hw1 : ‖walsh (words n out) m₀‖ = 1 := by
        unfold walsh
        rcases zmod2_cases (dot (words n out) m₀) with h | h <;> simp [sign, h]
      have hs1 : ‖S.signPhase m₀‖ = 1 := by
        rcases signPhase_eq_one_or_neg_one (S.signPhase_sq m₀) with h | h <;> simp [h]
      rw [hw1, hs1, mul_one, mul_one]
    · intro m _ hm
      have hne : ¬(xP l = S.xLab m ∧ zP l = S.zLab m) := by
        rintro ⟨hx, hz⟩
        exact hm (cliffordSetting_label_injective S
          (Prod.ext (hx.symm.trans (Prod.mk.inj hlab).1.symm)
            (hz.symm.trans (Prod.mk.inj hlab).2.symm)))
      rw [ite_eq_right hne, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hmatch]
    have hnot : pauliLabelEquiv n (xP l, zP l) ∉ visiblePaulis S := by
      intro hmem
      exact hmatch ((findSetting_eq_iff b k (xP l) (zP l) (hP l) s).mp hmem).symm
    have hzero : (pauliOp (xP l) (zP l) *
        (S.unitaryᴴ * Matrix.single (words n out) (words n out) 1 * S.unitary)).trace = 0 := by
      rw [hsingle]
      suffices h0 : (∑ m : Word n, walsh (words n out) m * S.signPhase m *
          (if xP l = S.xLab m ∧ zP l = S.zLab m then (2 : ℂ) ^ n else 0)) = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : ¬(xP l = S.xLab m ∧ zP l = S.zLab m) := by
        rintro ⟨hx, hz⟩
        by_cases hm0 : m = 0
        · subst hm0
          exact hP l (Prod.ext (hx.trans (cliffordSetting_zero_label S).1)
            (hz.trans (cliffordSetting_zero_label S).2))
        · exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩,
            by rw [← hx, ← hz]⟩)
      rw [ite_eq_right hne, mul_zero]
    rw [hzero, mul_zero, Complex.zero_re, abs_zero]

/-- Appendix D.5 Eq. (D24): efficiently computable Pauli-list sampling distribution
`p_U = (∑_{P_l ▶ U} |α_l|) / (∑_l |α_l|)`. -/
def pauliListDist {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (hpos : 0 < pauliL1Norm α) :
    FinDist (Fin (2 ^ n + 1)) where
  prob j := pauliBucketWeight b k α xP zP (settings b j) / pauliL1Norm α
  nonneg j := div_nonneg (pauliBucketWeight_nonneg b k α xP zP _) hpos.le
  sum_one := by
    rw [← Finset.sum_div, sum_pauliBucketWeight]
    exact div_self hpos.ne'

theorem pauliListDist_supports {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (hP : ∀ l, (xP l, zP l) ≠ (0, 0))
    (hpos : 0 < pauliL1Norm α) (j : Fin (2 ^ n + 1))
    (hB : basisBound (fieldFrame b k) (by positivity)
        (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j ≠ 0) :
    (pauliListDist b k α xP zP hpos).prob j ≠ 0 := by
  have hBpos : 0 < basisBound (fieldFrame b k) (by positivity)
      (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j :=
    lt_of_le_of_ne (basisBound_nonneg _ _ _ _) (Ne.symm hB)
  have hWpos : 0 < pauliBucketWeight b k α xP zP (settings b j) :=
    lt_of_lt_of_le hBpos (pauliCombo_basisBound_le b k α xP zP hP j)
  exact div_ne_zero hWpos.ne' hpos.ne'

/-- Appendix D.5 Eq. (D25): the efficiently computable `pauliListDist` biased-MCM estimator is
unbiased and has variance bounded by `(∑_l |α_l|)²` for every density state `state`. -/
theorem pauliList_biased_variance_le {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (hP : ∀ l, (xP l, zP l) ≠ (0, 0))
    (hpos : 0 < pauliL1Norm α)
    (state : Operator (2 ^ n)) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x) :
    let p := pauliListDist b k α xP zP hpos
    (biasedLaw (fieldFrame b k) state htrace hborn p).expect
        (biasedScore (fieldFrame b k) (pauliComboOp α xP zP) p) =
      (pauliComboOp α xP zP * state).trace.re ∧
    (biasedLaw (fieldFrame b k) state htrace hborn p).variance
        (biasedScore (fieldFrame b k) (pauliComboOp α xP zP) p) ≤ (pauliL1Norm α) ^ 2 := by
  dsimp only
  set p := pauliListDist b k α xP zP hpos
  have hmean := biased_score_mean (fieldFrame b k) (by positivity) (field_hermitian b k)
    (pauliComboOp α xP zP) state (pauliComboOp_hermitian α xP zP) hstate htrace hborn p
    (pauliListDist_supports b k α xP zP hP hpos)
  refine ⟨hmean, ?_⟩
  refine (biased_variance_le_sum (fieldFrame b k) (by positivity) (pauliComboOp α xP zP) state
    htrace hborn p).trans ?_
  calc
    (∑ j : Fin (2 ^ n + 1),
        if p.prob j = 0 then 0
        else (basisBound (fieldFrame b k) (by positivity)
            (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j) ^ 2 / p.prob j)
        ≤ ∑ j : Fin (2 ^ n + 1),
            pauliBucketWeight b k α xP zP (settings b j) * pauliL1Norm α := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hp : p.prob j = 0
      · rw [ite_eq_left hp]
        exact mul_nonneg (pauliBucketWeight_nonneg b k α xP zP _) hpos.le
      · rw [ite_eq_right hp]
        have hW : pauliBucketWeight b k α xP zP (settings b j) ≠ 0 := by
          intro h0; exact hp (by simp [p, pauliListDist, h0])
        have hWpos : 0 < pauliBucketWeight b k α xP zP (settings b j) :=
          lt_of_le_of_ne (pauliBucketWeight_nonneg b k α xP zP _) (Ne.symm hW)
        have hBle := pauliCombo_basisBound_le b k α xP zP hP j
        have hBsq : (basisBound (fieldFrame b k) (by positivity)
            (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j) ^ 2 ≤
            (pauliBucketWeight b k α xP zP (settings b j)) ^ 2 :=
          pow_le_pow_left₀ (basisBound_nonneg _ _ _ _) hBle 2
        have hppos : 0 < p.prob j := lt_of_le_of_ne (p.nonneg j) (Ne.symm hp)
        refine (div_le_div_of_nonneg_right hBsq hppos.le).trans (le_of_eq ?_)
        simp only [p, pauliListDist]
        have hLne : pauliL1Norm α ≠ 0 := hpos.ne'
        field_simp [hW, hLne]
    _ = (∑ j : Fin (2 ^ n + 1), pauliBucketWeight b k α xP zP (settings b j)) * pauliL1Norm α := by
      rw [← Finset.sum_mul]
    _ = (pauliL1Norm α) ^ 2 := by rw [sum_pauliBucketWeight, pow_two]

/-- For pairwise distinct Pauli terms `(xP l, zP l)`, the stabilizer norm `D(pauliCombo)` equals
`pauliL1Norm α = ∑ |α_l|`, matching the `= D(O)²` identity in Appendix D.5 Eq. (D25). -/
theorem stabNorm_pauliCombo_eq_l1 {n L : ℕ} (α : Fin L → ℝ) (xP zP : Fin L → Word n)
    (hinj : Function.Injective (fun l : Fin L => (xP l, zP l))) :
    stabNorm (pauliCombo α xP zP) = pauliL1Norm α := by
  unfold stabNorm pauliL1Norm
  have hinner (x z : Word n) :
      |(pauliOp x z * pauliCombo α xP zP).trace.re| =
        (2 : ℝ) ^ n * (∑ l : Fin L, if (x, z) = (xP l, zP l) then |α l| else 0) := by
    unfold pauliCombo
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliOp_trace_mul]
    rw [Complex.re_sum]
    have hterm (l : Fin L) :
        ((α l : ℂ) * if x = xP l ∧ z = zP l then (2 : ℂ) ^ n else 0).re =
          if (x, z) = (xP l, zP l) then (2 : ℝ) ^ n * α l else 0 := by
      by_cases h : (x, z) = (xP l, zP l)
      · rw [ite_eq_left h, ite_eq_left (Prod.mk.inj h)]
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re, mul_comm]
      · have h' : ¬(x = xP l ∧ z = zP l) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        rw [ite_eq_right h, ite_eq_right h', mul_zero, Complex.zero_re]
    simp_rw [hterm]
    by_cases hex : ∃ l₀ : Fin L, (x, z) = (xP l₀, zP l₀)
    · rcases hex with ⟨l₀, hl₀⟩
      rw [Finset.sum_eq_single l₀, Finset.sum_eq_single l₀]
      · rw [ite_eq_left hl₀, ite_eq_left hl₀, abs_mul, abs_of_nonneg (by positivity)]
      · intro l _ hl
        have hne : (x, z) ≠ (xP l, zP l) := fun hc => hl (hinj (hc.symm.trans hl₀))
        rw [ite_eq_right hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro l _ hl
        have hne : (x, z) ≠ (xP l, zP l) := fun hc => hl (hinj (hc.symm.trans hl₀))
        rw [ite_eq_right hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · push Not at hex
      have h0a : (∑ l : Fin L, if (x, z) = (xP l, zP l) then (2 : ℝ) ^ n * α l else 0) = 0 :=
        Finset.sum_eq_zero fun l _ => ite_eq_right (hex l)
      have h0b : (∑ l : Fin L, if (x, z) = (xP l, zP l) then |α l| else 0) = 0 :=
        Finset.sum_eq_zero fun l _ => ite_eq_right (hex l)
      rw [h0a, h0b, abs_zero, mul_zero]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc, one_div_mul_cancel (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ x : Word n, ∑ z : Word n, ∑ l : Fin L,
      if (x, z) = (xP l, zP l) then |α l| else 0) =
      ∑ l : Fin L, |α l| := by
    have h1 (x : Word n) :
        (∑ z : Word n, ∑ l : Fin L, if (x, z) = (xP l, zP l) then |α l| else 0) =
        ∑ l : Fin L, ∑ z : Word n, if (x, z) = (xP l, zP l) then |α l| else 0 := Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (xP l)]
    · rw [Finset.sum_eq_single (zP l)]
      · simp
      · intro z _ hz
        rw [ite_eq_right (fun hc => hz (Prod.mk.inj hc).2)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [ite_eq_right (fun hc => hx (Prod.mk.inj hc).1)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_comm]
  exact hswap

theorem pauliList_biased_variance_le_stabNorm {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (hP : ∀ l, (xP l, zP l) ≠ (0, 0))
    (hinj : Function.Injective (fun l : Fin L => (xP l, zP l)))
    (hpos : 0 < pauliL1Norm α)
    (state : Operator (2 ^ n)) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x) :
    let p := pauliListDist b k α xP zP hpos
    (biasedLaw (fieldFrame b k) state htrace hborn p).variance
        (biasedScore (fieldFrame b k) (pauliComboOp α xP zP) p) ≤
      (stabNorm (pauliCombo α xP zP)) ^ 2 := by
  rw [stabNorm_pauliCombo_eq_l1 α xP zP hinj]
  exact (pauliList_biased_variance_le b k α xP zP hP hpos state hstate htrace hborn).2

/-- Fresh-copy Chebyshev guarantee for the Appendix D.5 Pauli-list biased-MCM estimator:
`max 1 ⌈(∑ |α_l|)² / (ε² δ)⌉₊` copies suffice. -/
theorem pauliList_chebyshev_copies {n L : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (b : Basis (Fin n) (ZMod 2) K) (k : Fin n)
    (α : Fin L → ℝ) (xP zP : Fin L → Word n) (hP : ∀ l, (xP l, zP l) ≠ (0, 0))
    (hpos : 0 < pauliL1Norm α)
    (state : Operator (2 ^ n)) (hstate : stateᴴ = state) (htrace : state.trace = 1)
    (hborn : ∀ x, 0 ≤ overlap (fieldFrame b k) state x)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let p := pauliListDist b k α xP zP hpos
    let law := biasedLaw (fieldFrame b k) state htrace hborn p
    let N := chebyshevShots ((pauliL1Norm α) ^ 2) ε δ
    law.probEvent (L := N)
      (fun ω => ε < |FinDist.avg (biasedScore (fieldFrame b k) (pauliComboOp α xP zP) p) ω -
        (pauliComboOp α xP zP * state).trace.re|) ≤ δ := by
  dsimp only
  set p := pauliListDist b k α xP zP hpos
  have hvsum :
      (∑ j : Fin (2 ^ n + 1),
        if p.prob j = 0 then 0
        else (basisBound (fieldFrame b k) (by positivity)
            (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j) ^ 2 / p.prob j) ≤
      (pauliL1Norm α) ^ 2 := by
    calc
      (∑ j : Fin (2 ^ n + 1),
          if p.prob j = 0 then 0
          else (basisBound (fieldFrame b k) (by positivity)
              (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j) ^ 2 / p.prob j)
          ≤ ∑ j : Fin (2 ^ n + 1),
              pauliBucketWeight b k α xP zP (settings b j) * pauliL1Norm α := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hp : p.prob j = 0
        · rw [ite_eq_left hp]
          exact mul_nonneg (pauliBucketWeight_nonneg b k α xP zP _) hpos.le
        · rw [ite_eq_right hp]
          have hW : pauliBucketWeight b k α xP zP (settings b j) ≠ 0 := by
            intro h0; exact hp (by simp [p, pauliListDist, h0])
          have hBsq : (basisBound (fieldFrame b k) (by positivity)
              (centeredOp (2 ^ n) (pauliComboOp α xP zP)) j) ^ 2 ≤
              (pauliBucketWeight b k α xP zP (settings b j)) ^ 2 :=
            pow_le_pow_left₀ (basisBound_nonneg _ _ _ _)
              (pauliCombo_basisBound_le b k α xP zP hP j) 2
          have hppos : 0 < p.prob j := lt_of_le_of_ne (p.nonneg j) (Ne.symm hp)
          refine (div_le_div_of_nonneg_right hBsq hppos.le).trans (le_of_eq ?_)
          simp only [p, pauliListDist]
          have hLne : pauliL1Norm α ≠ 0 := hpos.ne'
          field_simp [hW, hLne]
      _ = (pauliL1Norm α) ^ 2 := by rw [← Finset.sum_mul, sum_pauliBucketWeight, pow_two]
  exact biased_chebyshev_copies (fieldFrame b k) (by positivity) (field_hermitian b k)
    (pauliComboOp α xP zP) state (pauliComboOp_hermitian α xP zP) hstate htrace hborn p
    (pauliListDist_supports b k α xP zP hP hpos) ((pauliL1Norm α) ^ 2) ε δ hε hδ hvsum

/-- Uniform distribution over the `2^n - 1` non-identity stabilizer indices `{m : Word n // m ≠ 0}`
(Appendix D.5 Eq. (D26)). -/
def uniformNonIdWord {n : ℕ} (hn : 1 ≤ n) : FinDist {m : Word n // m ≠ 0} where
  prob _ := 1 / ((2 : ℝ) ^ n - 1)
  nonneg _ := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast this
    have : 0 < (2 : ℝ) ^ n - 1 := by linarith
    positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card {m : Word n // m ≠ 0} = 2 ^ n - 1 := by
      rw [Fintype.card_subtype_compl, show Fintype.card {m : Word n // m = 0} = 1 from
        Fintype.card_unique, Fintype.card_pi]
      simp
    rw [hcard]
    have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub h1le]
    push_cast
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast this
    exact mul_one_div_cancel (by linarith)

/-- Appendix D.5 stabilizer sampling map: given a non-identity stabilizer index `m ≠ 0` of `V`,
apply Algorithm 2 (`findSetting`) to `(V.xLab m, V.zLab m)` to obtain the MUB setting. -/
def stabilizerSampleSetting {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n)
    (m : {m : Word n // m ≠ 0}) : Option K :=
  findSetting b k (V.xLab m.1) (V.zLab m.1)

/-- Appendix D.5 Eqs. (D26)–(D27): sampling a uniformly random non-identity stabilizer of `V` and
applying Algorithm 2 (`findSetting`) induces the EXACT optimal distribution `optBasisDist` of
Proposition 4, with closed-form evaluation `p_U = (2^{-r_U} - 2^{-n}) / (1 - 2^{-n})`. -/
theorem stabilizer_sampling_pushforward_eq_opt {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Fintype K] (hn : 1 ≤ n) (b : Basis (Fin n) (ZMod 2) K) (k : Fin n) (V : CliffordSetting n)
    (j : Fin (2 ^ n + 1)) :
    let pOpt := optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V))
      (stabilizer_total_basisBound_pos hn b k V)
    let S := fieldCliffordSetting b k (settings b j)
    (∑ m ∈ Finset.univ.filter (fun m : {m : Word n // m ≠ 0} =>
        stabilizerSampleSetting b k V m = settings b j),
      (uniformNonIdWord hn).prob m) = pOpt.prob j ∧
    pOpt.prob j = (1 / (2 : ℝ) ^ relTableauRank V S - 1 / (2 : ℝ) ^ n) /
      (1 - 1 / (2 : ℝ) ^ n) := by
  dsimp only
  have hpos := stabilizer_total_basisBound_pos hn b k V
  set S := fieldCliffordSetting b k (settings b j)
  have hp_formula :
      (optBasisDist (fieldFrame b k) (by positivity) (centeredOp (2 ^ n) (stabOp V)) hpos).prob j =
      (1 / (2 : ℝ) ^ relTableauRank V S - 1 / (2 : ℝ) ^ n) / (1 - 1 / (2 : ℝ) ^ n) := by
    simp only [optBasisDist, stabilizer_basisBound b k V j, stabilizer_total_basisBound b k V, S]
  refine ⟨?_, hp_formula⟩
  simp only [uniformNonIdWord]
  rw [hp_formula, Finset.sum_const, nsmul_eq_mul]
  have hcount :
      (Finset.univ.filter (fun m : {m : Word n // m ≠ 0} =>
        stabilizerSampleSetting b k V m = settings b j)).card =
      (visiblePaulis V ∩ visiblePaulis S).card := by
    refine Finset.card_bij (fun m _ => pauliLabelEquiv n (V.xLab m.1, V.zLab m.1))
      (fun m hm => ?_) (fun m₁ _ m₂ _ h => ?_) (fun P hP => ?_)
    · have hne_lab : (V.xLab m.1, V.zLab m.1) ≠ (0, 0) := by
        intro h0
        apply m.2
        exact cliffordSetting_label_injective V (Prod.ext
          ((Prod.mk.inj h0).1.trans (cliffordSetting_zero_label V).1.symm)
          ((Prod.mk.inj h0).2.trans (cliffordSetting_zero_label V).2.symm))
      have heq : findSetting b k (V.xLab m.1) (V.zLab m.1) = settings b j :=
        (Finset.mem_filter.mp hm).2
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨m.1, Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩, rfl⟩
      · exact (findSetting_eq_iff b k (V.xLab m.1) (V.zLab m.1) hne_lab (settings b j)).mpr heq.symm
    · exact Subtype.ext (cliffordSetting_label_injective V ((pauliLabelEquiv n).injective h))
    · rcases Finset.mem_inter.mp hP with ⟨hPV, hPS⟩
      rcases Finset.mem_image.mp hPV with ⟨m, hm, hmP⟩
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hne_lab : (V.xLab m, V.zLab m) ≠ (0, 0) := by
        intro h0
        apply hm0
        exact cliffordSetting_label_injective V (Prod.ext
          ((Prod.mk.inj h0).1.trans (cliffordSetting_zero_label V).1.symm)
          ((Prod.mk.inj h0).2.trans (cliffordSetting_zero_label V).2.symm))
      have heq : settings b j = findSetting b k (V.xLab m) (V.zLab m) :=
        (findSetting_eq_iff b k (V.xLab m) (V.zLab m) hne_lab (settings b j)).mp (hmP.symm ▸ hPS)
      exact ⟨⟨m, hm0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩, hmP⟩
  rw [hcount, inv_two_pow_relTableauRank_eq V S]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2m1 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  have hden : 1 - 1 / (2 : ℝ) ^ n ≠ 0 := by
    have : 1 / (2 : ℝ) ^ n < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  field_simp [h2n, h2m1, hden]
  ring

/-! ## Section 5: Classical Binary Operation Cost Ledger (§IV Eq. (11) & Appendix D.5) -/

/-- Binary operation budget for solving an `n × n` `F₂` linear system (or computing `rank_{F₂}`)
via Gaussian elimination: `n³ + n²` bit operations (`O(n³)`). -/
def gaussElimBitOps (n : ℕ) : ℕ :=
  n * n * n + n * n

/-- Binary operation budget for Appendix D.5 Pauli-list preprocessing of `L` Pauli terms:
`L` calls to Algorithm 2 (`gaussElimBitOps n`) plus `L` bucket updates (`O(n³ L)`). -/
def pauliListPreprocOps (n L : ℕ) : ℕ :=
  L * gaussElimBitOps n + L

/-- Binary operation budget per Appendix D.5 stabilizer sample:
`n²` bit operations to form a random non-identity combination of `n` stabilizer generators,
plus one Algorithm 2 solve (`gaussElimBitOps n`) and one `rank_{F₂}(C)` evaluation
(`gaussElimBitOps n`), totaling `O(n³)` bit operations. -/
def stabilizerSampleOps (n : ℕ) : ℕ :=
  n * n + gaussElimBitOps n + gaussElimBitOps n

/-- Binary product count for §IV Eq. (11) non-Z Hankel mask synthesis: `(2n - 1) * n` (`O(n²)`). -/
def nonZMaskOps (n : ℕ) : ℕ :=
  (2 * n - 1) * n

theorem nonZMaskOps_eq_table_cost (n : ℕ) :
    nonZMaskOps n = Fintype.card (Fin (2 * n - 1) × Fin n) :=
  (table_cost n).symm

theorem nonZMaskOps_le (n : ℕ) : nonZMaskOps n ≤ 2 * n ^ 2 := by
  unfold nonZMaskOps
  have h : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
  calc
    (2 * n - 1) * n ≤ (2 * n) * n := Nat.mul_le_mul_right n h
    _ = 2 * n ^ 2 := by ring

theorem gaussElimBitOps_le {n : ℕ} (hn : 1 ≤ n) : gaussElimBitOps n ≤ 2 * n ^ 3 := by
  unfold gaussElimBitOps
  have h2 : n * n ≤ n * n * n := by
    calc
      n * n = n * n * 1 := (Nat.mul_one _).symm
      _ ≤ n * n * n := Nat.mul_le_mul_left _ hn
  have hpow : n * n * n = n ^ 3 := by ring
  omega

theorem pauliListPreprocOps_le {n L : ℕ} (hn : 1 ≤ n) :
    pauliListPreprocOps n L ≤ 3 * L * n ^ 3 := by
  unfold pauliListPreprocOps
  have hg : gaussElimBitOps n ≤ 2 * n ^ 3 := gaussElimBitOps_le hn
  have h1 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
  calc
    L * gaussElimBitOps n + L ≤ L * (2 * n ^ 3) + L * n ^ 3 :=
      Nat.add_le_add (Nat.mul_le_mul_left L hg) (by simpa using Nat.mul_le_mul_left L h1)
    _ = 3 * L * n ^ 3 := by ring

theorem stabilizerSampleOps_le {n : ℕ} (hn : 1 ≤ n) :
    stabilizerSampleOps n ≤ 5 * n ^ 3 := by
  unfold stabilizerSampleOps
  have hg : gaussElimBitOps n ≤ 2 * n ^ 3 := gaussElimBitOps_le hn
  have h2 : n * n ≤ n ^ 3 := by
    calc
      n * n = n * n * 1 := (Nat.mul_one _).symm
      _ ≤ n * n * n := Nat.mul_le_mul_left _ hn
      _ = n ^ 3 := by ring
  omega

end QatlibClassicalShadows.Papers.MinCliffMUB24.StabilizerAndAlgorithm
