/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
public import QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Single-ancilla low-rank shadows, controlled evolution, and measurement budget

Formalizes Section II.A–II.B (Eqs. (6)–(11)), Section IV.C.1 (Eqs. (50)–(52)) and the measurement
budget of [ModmdShadow25] (`2409.13691v3`, Shen, Buzali, Hu, Klymko, Camps, Yelin, Van Beeumen,
"Efficient Measurement-Driven Eigenenergy Estimation with Classical Shadows"):

1. **Single-ancilla control state and the low-rank observable `Γ_O` (Eqs. (6)–(8))**: the state
   `|Φ(t)⟩ = (|0, ϕperp⟩ + |1, ϕ₀(t)⟩)/√2`, the observable
   `Γ_O = (Id_a ⊗ O) |1, ϕ₀⟩⟨0, ϕperp| + h.c.`, its Hermiticity, tracelessness, rank bound
   `rank(Γ_O) ≤ 2` and squared shadow norm `Tr[Γ_O²] = 2 ‖O ϕ₀‖² ‖ϕperp‖²`, together with the readout
   `⟨Φ|Γ_O|Φ⟩ = ‖ϕperp‖² Re⟨ϕ₀|O|ϕ₀(t)⟩` and its imaginary-part counterpart
   `Γ_O = i (Id_a ⊗ O) |1, ϕ₀⟩⟨0, ϕperp| + h.c.`.
2. **Pauli pools (Eqs. (51)–(52))**: `Tr[Γ_P²] = 2` for a Pauli string `P`, the Cauchy–Schwarz
   bound `Tr[Γ_O²] ≤ 2 ‖κ⃗‖₁² ‖ϕ₀‖² ‖ϕperp‖²` for `O = Σ_ν κ_ν P_ν`, and the induced 3-design shadow
   variance bounds `V[γ] ≤ 3 Tr[Γ_O²]` and `V[γ_i] ≤ 6 ‖κ⃗_i‖₁² ‖ϕ₀‖² ‖ϕperp‖²`.
3. **Measurement budget**: one shared stream of `medianShotBudget |Z| (6 B) ε δ` 3-design shadows
   estimates every `Γ_{O_z}` simultaneously within `ε`, and for Pauli pools the copy count is
   bounded by `612 · (max_z ‖κ⃗_z‖₁² / ε²) · log₄(2|Z|/δ)`, i.e. `Q = O(log(I) max_i ‖κ⃗_i‖₁² ε⁻²)`.
4. **Symmetry-simplified evolution circuit (Eqs. (6), (11))**: the controlled evolution
   `diag(Id, e^{-iHt})` maps the prepared state to `|Φ(t)⟩`, and for a chiral symmetry `P̃`
   (`P̃² = 1`, `{P̃, H} = 0`) conjugation flips the sign of the evolution time, which gives
   Eq. (11) as printed,
   `diag(Id, e^{-iHt}) = e^{-iHt/2} · diag(P̃, Id) · e^{-iHt/2} · diag(P̃, Id)`,
   where each `e^{-iHt/2}` is the *uncontrolled* evolution `e^{-iHt/2} ⊗ Id_a`. The leading
   uncontrolled factor is necessary: without it the identity holds only in the trivial case
   `e^{-iHt/2} = Id` (`chiral_without_leading_factor_iff`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder ComplexConjugate InnerProductSpace Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
open QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
open QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls

namespace QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows

/-- Ancilla-`|0⟩` embedding `|0⟩ ⊗ |ϕ⟩` on `Bool × ι` (`false` is the ancilla `|0⟩` branch). -/
def embed0 {ι : Type*} (ϕ : ι → ℂ) : Bool × ι → ℂ := fun x => if x.1 then 0 else ϕ x.2

/-- Ancilla-`|1⟩` embedding `|1⟩ ⊗ |ϕ⟩` on `Bool × ι`. -/
def embed1 {ι : Type*} (ϕ : ι → ℂ) : Bool × ι → ℂ := fun x => if x.1 then ϕ x.2 else 0

@[simp] private theorem embed0_apply_true {ι : Type*} (ϕ : ι → ℂ) (j : ι) :
    embed0 ϕ (true, j) = 0 := by
  simp [embed0]

@[simp] private theorem embed0_apply_false {ι : Type*} (ϕ : ι → ℂ) (j : ι) :
    embed0 ϕ (false, j) = ϕ j := by
  simp [embed0]

@[simp] private theorem embed1_apply_true {ι : Type*} (ϕ : ι → ℂ) (j : ι) :
    embed1 ϕ (true, j) = ϕ j := by
  simp [embed1]

@[simp] private theorem embed1_apply_false {ι : Type*} (ϕ : ι → ℂ) (j : ι) :
    embed1 ϕ (false, j) = 0 := by
  simp [embed1]

variable {ι : Type*} [Fintype ι]

/-! ## Section 0: the finite-dimensional `ℓ²` inner product -/

/-- The `ℓ²` inner product `⟨u|v⟩ = ∑ x, conj (u x) * v x` of two complex state vectors. -/
def ip (u v : ι → ℂ) : ℂ := ∑ x, conj (u x) * v x

/-- The squared `ℓ²` norm `‖u‖₂² = ∑ x, normSq (u x)`. -/
def nq (u : ι → ℂ) : ℝ := ∑ x, Complex.normSq (u x)

theorem nq_nonneg (u : ι → ℂ) : 0 ≤ nq u :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem ip_self (u : ι → ℂ) : ip u u = (nq u : ℂ) := by
  simp only [ip, nq]
  push_cast
  exact Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_conj_mul_self).symm

private theorem nq_eq_re_ip (u : ι → ℂ) : nq u = (ip u u).re := by
  rw [ip_self, Complex.ofReal_re]

theorem ip_add_right (u v w : ι → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_add_left (u v w : ι → ℂ) : ip (u + v) w = ip u w + ip v w := by
  simp only [ip, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem ip_smul_right (u : ι → ℂ) (c : ℂ) (v : ι → ℂ) : ip u (c • v) = c * ip u v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem ip_smul_left (c : ℂ) (u v : ι → ℂ) : ip (c • u) v = conj c * ip u v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem ip_sum_right {ν : Type*} (s : Finset ν) (f : ν → ι → ℂ) (u : ι → ℂ) :
    ip u (∑ a ∈ s, f a) = ∑ a ∈ s, ip u (f a) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ip_sum_left {ν : Type*} (s : Finset ν) (f : ν → ι → ℂ) (u : ι → ℂ) :
    ip (∑ a ∈ s, f a) u = ∑ a ∈ s, ip (f a) u := by
  simp only [ip, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem ip_conj (u v : ι → ℂ) : conj (ip u v) = ip v u := by
  simp only [ip, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem ip_mulVec (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    ip u (A *ᵥ v) = ip (Aᴴ *ᵥ u) v := by
  calc ip u (A *ᵥ v)
      = ∑ x, ∑ y, conj (u x) * (A x y * v y) := by
          simp only [ip, Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ = ∑ y, ∑ x, conj (u x) * (A x y * v y) := Finset.sum_comm
    _ = ∑ y, ∑ x, (A x y * conj (u x)) * v y := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ip (Aᴴ *ᵥ u) v := by
          simp only [ip, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
            Complex.star_def, Complex.conj_conj, Finset.sum_mul]

private theorem nq_mulVec_of_unitary [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1)
    (u : ι → ℂ) : nq (A *ᵥ u) = nq u := by
  simp only [nq_eq_re_ip, ip_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

private theorem nq_smul (c : ℂ) (u : ι → ℂ) : nq (c • u) = Complex.normSq c * nq u := by
  simp only [nq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

private theorem nq_add (u v : ι → ℂ) : nq (u + v) = nq u + nq v + 2 * (ip u v).re := by
  have h : ∀ x, Complex.normSq (u x + v x) =
      Complex.normSq (u x) + Complex.normSq (v x) + 2 * (conj (u x) * v x).re := by
    intro x
    rw [Complex.normSq_add]
    have hx : u x * conj (v x) = conj (conj (u x) * v x) := by simp [map_mul]
    rw [hx, Complex.conj_re]
  calc nq (u + v)
      = ∑ x, (Complex.normSq (u x) + Complex.normSq (v x) + 2 * (conj (u x) * v x).re) := by
          simp only [nq, Pi.add_apply]
          exact Finset.sum_congr rfl fun x _ => h x
    _ = (∑ x, Complex.normSq (u x)) + (∑ x, Complex.normSq (v x)) +
          2 * (∑ x, (conj (u x) * v x).re) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = nq u + nq v + 2 * (ip u v).re := by simp only [nq, ip, Complex.re_sum]

/-- Cauchy–Schwarz for the finite-dimensional `ℓ²` inner product. -/
theorem normSq_ip_le (u v : ι → ℂ) : Complex.normSq (ip u v) ≤ nq u * nq v := by
  have h1 : ‖ip u v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
    calc ‖ip u v‖ = ‖∑ x, conj (u x) * v x‖ := rfl
      _ ≤ ∑ x, ‖conj (u x) * v x‖ := norm_sum_le Finset.univ _
      _ = ∑ x, ‖u x‖ * ‖v x‖ := by simp only [norm_mul, Complex.norm_conj]
  have h2 : (∑ x, ‖u x‖ * ‖v x‖) ^ 2 ≤ (∑ x, ‖u x‖ ^ 2) * (∑ x, ‖v x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  have h3 : ‖ip u v‖ ^ 2 ≤ (∑ x, ‖u x‖ * ‖v x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [← Complex.sq_norm]
  calc ‖ip u v‖ ^ 2 ≤ (∑ x, ‖u x‖ * ‖v x‖) ^ 2 := h3
    _ ≤ (∑ x, ‖u x‖ ^ 2) * (∑ x, ‖v x‖ ^ 2) := h2
    _ = nq u * nq v := by simp only [nq, Complex.sq_norm]

private theorem re_sum_le_sum_norm {ν : Type*} (s : Finset ν) (f : ν → ℂ) :
    (∑ a ∈ s, f a).re ≤ ∑ a ∈ s, ‖f a‖ := by
  rw [Complex.re_sum]
  exact Finset.sum_le_sum fun a _ => Complex.re_le_norm (f a)

/-- For a linear combination `∑ a, κ a • u a` of vectors of equal squared norm `n`, the squared
`ℓ²` norm is bounded by `(∑ a, ‖κ a‖)² · n`. -/
private theorem nq_sum_smul_le {ν : Type*} [Fintype ν] (κ : ν → ℂ) (u : ν → ι → ℂ) (n : ℝ)
    (hn : 0 ≤ n) (hu : ∀ a, nq (u a) = n) :
    nq (∑ a, κ a • u a) ≤ (∑ a, ‖κ a‖) ^ 2 * n := by
  have hw : nq (∑ a, κ a • u a) =
      (∑ a, conj (κ a) * ip (u a) (∑ b, κ b • u b)).re := by
    rw [nq_eq_re_ip, ip_sum_left]
    congr 1
    exact Finset.sum_congr rfl fun a _ => ip_smul_left (κ a) (u a) (∑ b, κ b • u b)
  have h1 : nq (∑ a, κ a • u a) ≤
      ∑ a, ‖κ a‖ * Real.sqrt (n * nq (∑ b, κ b • u b)) := by
    calc nq (∑ a, κ a • u a)
        = (∑ a, conj (κ a) * ip (u a) (∑ b, κ b • u b)).re := hw
      _ ≤ ∑ a, ‖conj (κ a) * ip (u a) (∑ b, κ b • u b)‖ := re_sum_le_sum_norm _ _
      _ = ∑ a, ‖κ a‖ * ‖ip (u a) (∑ b, κ b • u b)‖ := by
            simp only [norm_mul, Complex.norm_conj]
      _ ≤ ∑ a, ‖κ a‖ * Real.sqrt (n * nq (∑ b, κ b • u b)) := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hcs := normSq_ip_le (u a) (∑ b, κ b • u b)
            rw [hu a, Complex.normSq_eq_norm_sq] at hcs
            rw [← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt hcs
  by_cases hN : nq (∑ a, κ a • u a) = 0
  · rw [hN]; positivity
  · have hNpos : 0 < nq (∑ a, κ a • u a) :=
      lt_of_le_of_ne (nq_nonneg _) (Ne.symm hN)
    have h2 : nq (∑ a, κ a • u a) ≤
        ((∑ a, ‖κ a‖) * Real.sqrt n) * Real.sqrt (nq (∑ a, κ a • u a)) := by
      refine h1.trans ?_
      rw [← Finset.sum_mul, Real.sqrt_mul hn, mul_assoc]
    have hsq : Real.sqrt (nq (∑ a, κ a • u a)) * Real.sqrt (nq (∑ a, κ a • u a)) ≤
        ((∑ a, ‖κ a‖) * Real.sqrt n) * Real.sqrt (nq (∑ a, κ a • u a)) := by
      rwa [Real.mul_self_sqrt (le_of_lt hNpos)]
    have h3 : Real.sqrt (nq (∑ a, κ a • u a)) ≤ (∑ a, ‖κ a‖) * Real.sqrt n :=
      le_of_mul_le_mul_right hsq (Real.sqrt_pos.mpr hNpos)
    calc nq (∑ a, κ a • u a)
        = Real.sqrt (nq (∑ a, κ a • u a)) ^ 2 := (Real.sq_sqrt (le_of_lt hNpos)).symm
      _ ≤ ((∑ a, ‖κ a‖) * Real.sqrt n) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      _ = (∑ a, ‖κ a‖) ^ 2 * n := by rw [mul_pow, Real.sq_sqrt hn]

/-! ## Section 1: single-ancilla embeddings and rank-one operators -/

private theorem sum_ancilla {α : Type*} [AddCommMonoid α] (f : Bool × ι → α) :
    (∑ x : Bool × ι, f x) = (∑ j, f (true, j)) + (∑ j, f (false, j)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

private theorem ip_embed0_embed0 (ϕ ψ : ι → ℂ) : ip (embed0 ϕ) (embed0 ψ) = ip ϕ ψ := by
  simp only [ip, sum_ancilla, embed0_apply_true, embed0_apply_false, map_zero, zero_mul,
    Finset.sum_const_zero, zero_add]

private theorem ip_embed1_embed1 (ϕ ψ : ι → ℂ) : ip (embed1 ϕ) (embed1 ψ) = ip ϕ ψ := by
  simp only [ip, sum_ancilla, embed1_apply_true, embed1_apply_false, map_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

private theorem ip_embed0_embed1 (ϕ ψ : ι → ℂ) : ip (embed0 ϕ) (embed1 ψ) = 0 := by
  simp only [ip, sum_ancilla, embed0_apply_true, embed0_apply_false, embed1_apply_true,
    embed1_apply_false, map_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

private theorem ip_embed1_embed0 (ϕ ψ : ι → ℂ) : ip (embed1 ϕ) (embed0 ψ) = 0 := by
  simp only [ip, sum_ancilla, embed0_apply_true, embed0_apply_false, embed1_apply_true,
    embed1_apply_false, map_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

private theorem nq_embed0 (ϕ : ι → ℂ) : nq (embed0 ϕ) = nq ϕ := by
  simp only [nq, sum_ancilla, embed0_apply_true, embed0_apply_false, Complex.normSq_zero,
    Finset.sum_const_zero, zero_add]

private theorem nq_embed1 (ϕ : ι → ℂ) : nq (embed1 ϕ) = nq ϕ := by
  simp only [nq, sum_ancilla, embed1_apply_true, embed1_apply_false, Complex.normSq_zero,
    Finset.sum_const_zero, add_zero]

/-- The rank-one operator `|u⟩⟨v|` on the ancilla-extended space. -/
def rankOne (u v : Bool × ι → ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun x y => u x * conj (v y)

private theorem rankOne_mulVec (u v w : Bool × ι → ℂ) : rankOne u v *ᵥ w = ip v w • u := by
  ext x
  simp only [Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, ip,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => by ring

omit [Fintype ι] in
private theorem rankOne_conjTranspose (u v : Bool × ι → ℂ) : (rankOne u v)ᴴ = rankOne v u := by
  ext x y
  simp only [Matrix.conjTranspose_apply, rankOne, Matrix.of_apply, Complex.star_def, map_mul,
    Complex.conj_conj]
  ring

private theorem rankOne_mul (u v u' v' : Bool × ι → ℂ) :
    rankOne u v * rankOne u' v' = ip v u' • rankOne u v' := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, rankOne, Matrix.of_apply, smul_eq_mul, ip,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => by ring

private theorem rankOne_trace (u v : Bool × ι → ℂ) : (rankOne u v).trace = ip v u := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOne, Matrix.of_apply, ip]
  refine Finset.sum_congr rfl fun x _ => by ring

private def colVec (u : Bool × ι → ℂ) : Matrix (Bool × ι) (Fin 1) ℂ := Matrix.of fun x _ => u x

private def rowVec (u : Bool × ι → ℂ) : Matrix (Fin 1) (Bool × ι) ℂ :=
  Matrix.of fun _ y => conj (u y)

omit [Fintype ι] in
private theorem rankOne_eq_colVec_mul_rowVec (u v : Bool × ι → ℂ) :
    rankOne u v = colVec u * rowVec v := by
  ext x y
  simp [rankOne, colVec, rowVec, Matrix.mul_apply]

omit [Fintype ι] in
private theorem rowVec_conjTranspose (u : Bool × ι → ℂ) : (rowVec u)ᴴ = colVec u := by
  ext x y
  simp [colVec, rowVec, Matrix.conjTranspose_apply]

private theorem rankOne_posSemidef (u : Bool × ι → ℂ) : (rankOne u u).PosSemidef := by
  rw [rankOne_eq_colVec_mul_rowVec, ← rowVec_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self (rowVec u)

/-! ## Section 2: the low-rank observable `Γ_O` and its expectation value (Eqs. (6)–(8)) -/

/-- The low-rank observable of Eq. (7),
`Γ_O = (Id_a ⊗ O) |1, ϕ₀⟩⟨0, ϕperp| + h.c.`, as a rank-two operator on the ancilla-extended space. -/
def gammaO (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  rankOne (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) + rankOne (embed0 ϕperp) (embed1 (O *ᵥ ϕ))

/-- `Γ_O` is Hermitian (Eq. (7)). -/
theorem gammaO_isHermitian (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    (gammaO O ϕ ϕperp).IsHermitian := by
  show (gammaO O ϕ ϕperp)ᴴ = gammaO O ϕ ϕperp
  simp only [gammaO, Matrix.conjTranspose_add, rankOne_conjTranspose, add_comm]

/-- `Γ_O` is traceless, so it is a valid traceless observable for the shadow variance bound. -/
theorem gammaO_trace (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) : (gammaO O ϕ ϕperp).trace = 0 := by
  simp only [gammaO, Matrix.trace_add, rankOne_trace, ip_embed1_embed0, ip_embed0_embed1, add_zero]

private theorem gammaO_mul_self (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    gammaO O ϕ ϕperp * gammaO O ϕ ϕperp =
      (nq ϕperp : ℂ) • rankOne (embed1 (O *ᵥ ϕ)) (embed1 (O *ᵥ ϕ)) +
        (nq (O *ᵥ ϕ) : ℂ) • rankOne (embed0 ϕperp) (embed0 ϕperp) := by
  set a := embed1 (O *ᵥ ϕ)
  set b := embed0 ϕperp
  have hab : ip a b = 0 := ip_embed1_embed0 _ _
  have hba : ip b a = 0 := ip_embed0_embed1 _ _
  have haa : ip a a = (nq (O *ᵥ ϕ) : ℂ) := by rw [ip_self, nq_embed1]
  have hbb : ip b b = (nq ϕperp : ℂ) := by rw [ip_self, nq_embed0]
  calc gammaO O ϕ ϕperp * gammaO O ϕ ϕperp
      = (rankOne a b + rankOne b a) * (rankOne a b + rankOne b a) := rfl
    _ = rankOne a b * rankOne a b + rankOne a b * rankOne b a +
          rankOne b a * rankOne a b + rankOne b a * rankOne b a := by
          simp only [mul_add, add_mul]
          abel
    _ = ip b a • rankOne a b + ip b b • rankOne a a + ip a a • rankOne b b +
          ip a b • rankOne b a := by
          simp only [rankOne_mul]
    _ = (nq ϕperp : ℂ) • rankOne a a + (nq (O *ᵥ ϕ) : ℂ) • rankOne b b := by
          rw [hab, hba, haa, hbb, zero_smul, zero_smul, zero_add, add_zero]

/-- The squared shadow norm of `Γ_O` (the unfolding of Eq. (51)):
`Tr[Γ_O²] = 2 ‖O ϕ₀‖² ‖ϕperp‖²`. -/
theorem gammaO_trace_mul_self (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    (gammaO O ϕ ϕperp * gammaO O ϕ ϕperp).trace = ((2 * nq (O *ᵥ ϕ) * nq ϕperp : ℝ) : ℂ) := by
  simp only [gammaO_mul_self, Matrix.trace_add, Matrix.trace_smul, rankOne_trace, ip_self,
    nq_embed1, nq_embed0, smul_eq_mul]
  push_cast
  ring

private def colMat2 (a b : Bool × ι → ℂ) : Matrix (Bool × ι) (Fin 2) ℂ :=
  Matrix.of fun x i => if i = 0 then a x else b x

private def rowMat2 (a b : Bool × ι → ℂ) : Matrix (Fin 2) (Bool × ι) ℂ :=
  Matrix.of fun i y => if i = 0 then conj (b y) else conj (a y)

private theorem gammaO_eq_mul (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    gammaO O ϕ ϕperp =
      colMat2 (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) * rowMat2 (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) := by
  ext x y
  simp [Matrix.mul_apply, colMat2, rowMat2, gammaO, rankOne, Fin.sum_univ_two]

/-- `Γ_O` has rank at most two, independently of the rank of `O` (Section IV.C.1). -/
theorem gammaO_rank_le_two (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    (gammaO O ϕ ϕperp).rank ≤ 2 := by
  rw [gammaO_eq_mul]
  calc (colMat2 _ _ * rowMat2 _ _).rank
      ≤ (colMat2 _ _).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
    _ = 2 := by simp

/-- The ancilla amplitude `1/√2` of the control state of Eq. (6). -/
def ctrlAmp : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

private theorem ctrlAmp_sq : ctrlAmp * ctrlAmp = 1 / 2 := by
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  unfold ctrlAmp
  rw [← Complex.ofReal_mul, h]
  norm_num

private theorem conj_ctrlAmp : conj ctrlAmp = ctrlAmp := Complex.conj_ofReal _

private theorem normSq_ctrlAmp : Complex.normSq ctrlAmp = 1 / 2 := by
  unfold ctrlAmp
  rw [Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

/-- The single-ancilla control state of Eq. (6),
`|Φ(t)⟩ = (|0, ϕperp⟩ + |1, ϕ₀(t)⟩)/√2`. -/
def ctrlState (ϕₜ ϕperp : ι → ℂ) : Bool × ι → ℂ :=
  ctrlAmp • (embed0 ϕperp + embed1 ϕₜ)

/-- The control state of Eq. (6) has squared norm `(‖ϕperp‖² + ‖ϕ₀(t)‖²)/2`; in particular it is
normalized when `ϕperp` and `ϕ₀(t)` are. -/
theorem nq_ctrlState (ϕₜ ϕperp : ι → ℂ) :
    nq (ctrlState ϕₜ ϕperp) = (1 / 2) * (nq ϕperp + nq ϕₜ) := by
  simp only [ctrlState, nq_smul, normSq_ctrlAmp, nq_add, ip_embed0_embed1, Complex.zero_re,
    mul_zero, add_zero, nq_embed0, nq_embed1]

private theorem ip_ctrlState_two_rankOne (c₁ c₂ : ℂ) (a b a' : Bool × ι → ℂ) (nb : ℂ)
    (hab : ip a b = 0) (hba : ip b a = 0) (hba' : ip b a' = 0) (ha'b : ip a' b = 0)
    (hbb : ip b b = nb) :
    ip (ctrlAmp • (b + a')) ((c₁ • rankOne a b + c₂ • rankOne b a) *ᵥ (ctrlAmp • (b + a'))) =
      (ctrlAmp * ctrlAmp) * (c₁ * nb * ip a' a + c₂ * ip a a' * nb) := by
  have h1 : (c₁ • rankOne a b + c₂ • rankOne b a) *ᵥ (b + a') =
      c₁ • (nb • a) + c₂ • (ip a a' • b) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, rankOne_mulVec, ip_add_right, hbb, hab,
      hba', zero_add, add_zero]
  rw [Matrix.mulVec_smul, h1]
  simp only [ip_smul_right, ip_smul_left, conj_ctrlAmp, ip_add_right, ip_add_left]
  rw [hba, ha'b, hbb]
  ring

/-- Eq. (8): the expectation value of `Γ_O` in the control state is the real part of the
cross-amplitude, `⟨Φ|Γ_O|Φ⟩ = ‖ϕperp‖² Re⟨ϕ₀|O|ϕ₀(t)⟩`. -/
theorem expect_gammaO (O : Matrix ι ι ℂ) (hO : Oᴴ = O) (ϕ ϕperp ϕₜ : ι → ℂ) :
    ip (ctrlState ϕₜ ϕperp) (gammaO O ϕ ϕperp *ᵥ ctrlState ϕₜ ϕperp) =
      ((nq ϕperp * (ip ϕ (O *ᵥ ϕₜ)).re : ℝ) : ℂ) := by
  have hbb : ip (embed0 ϕperp) (embed0 ϕperp) = (nq ϕperp : ℂ) := by rw [ip_embed0_embed0, ip_self]
  have hsym : ip ϕₜ (O *ᵥ ϕ) = conj (ip ϕ (O *ᵥ ϕₜ)) := by
    calc ip ϕₜ (O *ᵥ ϕ) = conj (ip (O *ᵥ ϕ) ϕₜ) := (ip_conj _ _).symm
      _ = conj (ip (Oᴴ *ᵥ ϕ) ϕₜ) := by rw [hO]
      _ = conj (ip ϕ (O *ᵥ ϕₜ)) := by rw [ip_mulVec O ϕ ϕₜ]
  have ha'a : ip (embed1 ϕₜ) (embed1 (O *ᵥ ϕ)) = conj (ip ϕ (O *ᵥ ϕₜ)) := by
    rw [ip_embed1_embed1, hsym]
  have haa' : ip (embed1 (O *ᵥ ϕ)) (embed1 ϕₜ) = ip ϕ (O *ᵥ ϕₜ) := by
    calc ip (embed1 (O *ᵥ ϕ)) (embed1 ϕₜ) = ip (O *ᵥ ϕ) ϕₜ := ip_embed1_embed1 _ _
      _ = conj (ip ϕₜ (O *ᵥ ϕ)) := (ip_conj _ _).symm
      _ = conj (conj (ip ϕ (O *ᵥ ϕₜ))) := by rw [hsym]
      _ = ip ϕ (O *ᵥ ϕₜ) := Complex.conj_conj _
  have h := ip_ctrlState_two_rankOne 1 1 (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) (embed1 ϕₜ) (nq ϕperp)
    (ip_embed1_embed0 _ _) (ip_embed0_embed1 _ _) (ip_embed0_embed1 _ _) (ip_embed1_embed0 _ _) hbb
  have hstep : ip (ctrlState ϕₜ ϕperp) (gammaO O ϕ ϕperp *ᵥ ctrlState ϕₜ ϕperp) =
      (ctrlAmp * ctrlAmp) * ((nq ϕperp : ℂ) * (ip ϕ (O *ᵥ ϕₜ) + conj (ip ϕ (O *ᵥ ϕₜ)))) := by
    calc ip (ctrlState ϕₜ ϕperp) (gammaO O ϕ ϕperp *ᵥ ctrlState ϕₜ ϕperp)
        = ip (ctrlAmp • (embed0 ϕperp + embed1 ϕₜ))
            ((1 • rankOne (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) +
              1 • rankOne (embed0 ϕperp) (embed1 (O *ᵥ ϕ))) *ᵥ
              (ctrlAmp • (embed0 ϕperp + embed1 ϕₜ))) := by simp only [ctrlState, gammaO, one_smul]
      _ = (ctrlAmp * ctrlAmp) * (1 * (nq ϕperp : ℂ) * ip (embed1 ϕₜ) (embed1 (O *ᵥ ϕ)) +
            1 * ip (embed1 (O *ᵥ ϕ)) (embed1 ϕₜ) * (nq ϕperp : ℂ)) := h
      _ = (ctrlAmp * ctrlAmp) * ((nq ϕperp : ℂ) *
            (ip ϕ (O *ᵥ ϕₜ) + conj (ip ϕ (O *ᵥ ϕₜ)))) := by
            simp only [ha'a, haa']
            ring
  rw [hstep, ctrlAmp_sq, Complex.add_conj]
  push_cast
  ring

/-- The imaginary-part readout of Section II.A: with
`Γ_O = i (Id_a ⊗ O) |1, ϕ₀⟩⟨0, ϕperp| + h.c.` the expectation value is
`‖ϕperp‖² Im⟨ϕ₀|O|ϕ₀(t)⟩`. -/
def gammaOIm (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Complex.I • rankOne (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) +
    (Complex.I • rankOne (embed1 (O *ᵥ ϕ)) (embed0 ϕperp))ᴴ

private theorem gammaOIm_eq (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    gammaOIm O ϕ ϕperp = Complex.I • rankOne (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) +
      (-Complex.I) • rankOne (embed0 ϕperp) (embed1 (O *ᵥ ϕ)) := by
  ext x y
  simp only [gammaOIm, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, rankOne,
    Matrix.of_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_I]
  ring

/-- The imaginary-part readout of Section II.A:
`⟨Φ|Γ_O^{im}|Φ⟩ = ‖ϕperp‖² Im⟨ϕ₀|O|ϕ₀(t)⟩`. -/
theorem expect_gammaOIm (O : Matrix ι ι ℂ) (hO : Oᴴ = O) (ϕ ϕperp ϕₜ : ι → ℂ) :
    ip (ctrlState ϕₜ ϕperp) (gammaOIm O ϕ ϕperp *ᵥ ctrlState ϕₜ ϕperp) =
      ((nq ϕperp * (ip ϕ (O *ᵥ ϕₜ)).im : ℝ) : ℂ) := by
  have hbb : ip (embed0 ϕperp) (embed0 ϕperp) = (nq ϕperp : ℂ) := by rw [ip_embed0_embed0, ip_self]
  have hsym : ip ϕₜ (O *ᵥ ϕ) = conj (ip ϕ (O *ᵥ ϕₜ)) := by
    calc ip ϕₜ (O *ᵥ ϕ) = conj (ip (O *ᵥ ϕ) ϕₜ) := (ip_conj _ _).symm
      _ = conj (ip (Oᴴ *ᵥ ϕ) ϕₜ) := by rw [hO]
      _ = conj (ip ϕ (O *ᵥ ϕₜ)) := by rw [ip_mulVec O ϕ ϕₜ]
  have ha'a : ip (embed1 ϕₜ) (embed1 (O *ᵥ ϕ)) = conj (ip ϕ (O *ᵥ ϕₜ)) := by
    rw [ip_embed1_embed1, hsym]
  have haa' : ip (embed1 (O *ᵥ ϕ)) (embed1 ϕₜ) = ip ϕ (O *ᵥ ϕₜ) := by
    calc ip (embed1 (O *ᵥ ϕ)) (embed1 ϕₜ) = ip (O *ᵥ ϕ) ϕₜ := ip_embed1_embed1 _ _
      _ = conj (ip ϕₜ (O *ᵥ ϕ)) := (ip_conj _ _).symm
      _ = conj (conj (ip ϕ (O *ᵥ ϕₜ))) := by rw [hsym]
      _ = ip ϕ (O *ᵥ ϕₜ) := Complex.conj_conj _
  have h := ip_ctrlState_two_rankOne Complex.I (-Complex.I) (embed1 (O *ᵥ ϕ)) (embed0 ϕperp)
    (embed1 ϕₜ) (nq ϕperp) (ip_embed1_embed0 _ _) (ip_embed0_embed1 _ _) (ip_embed0_embed1 _ _)
    (ip_embed1_embed0 _ _) hbb
  have hsub : Complex.I * (conj (ip ϕ (O *ᵥ ϕₜ)) - ip ϕ (O *ᵥ ϕₜ)) =
      ((2 * (ip ϕ (O *ᵥ ϕₜ)).im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re]
      ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
  have hstep : ip (ctrlState ϕₜ ϕperp) (gammaOIm O ϕ ϕperp *ᵥ ctrlState ϕₜ ϕperp) =
      (ctrlAmp * ctrlAmp) * ((nq ϕperp : ℂ) *
        (Complex.I * (conj (ip ϕ (O *ᵥ ϕₜ)) - ip ϕ (O *ᵥ ϕₜ)))) := by
    calc ip (ctrlState ϕₜ ϕperp) (gammaOIm O ϕ ϕperp *ᵥ ctrlState ϕₜ ϕperp)
        = ip (ctrlAmp • (embed0 ϕperp + embed1 ϕₜ))
            ((Complex.I • rankOne (embed1 (O *ᵥ ϕ)) (embed0 ϕperp) +
              (-Complex.I) • rankOne (embed0 ϕperp) (embed1 (O *ᵥ ϕ))) *ᵥ
              (ctrlAmp • (embed0 ϕperp + embed1 ϕₜ))) := by simp only [ctrlState, gammaOIm_eq]
      _ = (ctrlAmp * ctrlAmp) * (Complex.I * (nq ϕperp : ℂ) * ip (embed1 ϕₜ) (embed1 (O *ᵥ ϕ)) +
            (-Complex.I) * ip (embed1 (O *ᵥ ϕ)) (embed1 ϕₜ) * (nq ϕperp : ℂ)) := h
      _ = (ctrlAmp * ctrlAmp) * ((nq ϕperp : ℂ) *
            (Complex.I * (conj (ip ϕ (O *ᵥ ϕₜ)) - ip ϕ (O *ᵥ ϕₜ)))) := by
            simp only [ha'a, haa']
            ring
  rw [hstep, ctrlAmp_sq, hsub]
  push_cast
  ring

/-! ## Section 3: Pauli pools (Eqs. (51)–(52)) -/

private theorem nq_pauliOp_mulVec {n : ℕ} (v : PauliWord n) (ϕ : QubitWord n → ℂ) :
    nq (pauliOp v *ᵥ ϕ) = nq ϕ :=
  nq_mulVec_of_unitary (pauliOp v) (pauliOp_unitary v) ϕ

private theorem nq_pauliSum_mulVec_le {n : ℕ} (κ : PauliWord n → ℂ) (ϕ : QubitWord n → ℂ) :
    nq ((∑ v, κ v • pauliOp v) *ᵥ ϕ) ≤ (∑ v, ‖κ v‖) ^ 2 * nq ϕ := by
  have h : (∑ v, κ v • pauliOp v) *ᵥ ϕ = ∑ v, κ v • (pauliOp v *ᵥ ϕ) := by
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
  rw [h]
  exact nq_sum_smul_le κ (fun v => pauliOp v *ᵥ ϕ) (nq ϕ) (nq_nonneg ϕ)
    (fun v => nq_pauliOp_mulVec v ϕ)

/-- For a Pauli string `P` and normalized `ϕ₀`, `ϕperp`, the squared shadow norm is exactly
`Tr[Γ_P²] = 2` (the bound `Tr[Γ_P²] ≤ 2‖P‖₂² ≤ 2` after Eq. (51)). -/
theorem gammaO_pauli_trace_mul_self {n : ℕ} (v : PauliWord n) (ϕ ϕperp : QubitWord n → ℂ)
    (hϕ : nq ϕ = 1) (hϕperp : nq ϕperp = 1) :
    (gammaO (pauliOp v) ϕ ϕperp * gammaO (pauliOp v) ϕ ϕperp).trace = 2 := by
  rw [gammaO_trace_mul_self, nq_pauliOp_mulVec, hϕ, hϕperp]
  push_cast
  norm_num

/-! ## Section 4: reindexing to `Fin d`, shadow variance and sample complexity -/

private theorem trace_reindex {d : ℕ} (e : Bool × ι ≃ Fin d)
    (M : Matrix (Bool × ι) (Bool × ι) ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  rw [Matrix.reindex_apply, Matrix.trace_submatrix]

private theorem reindex_mul [DecidableEq ι] {d : ℕ} (e : Bool × ι ≃ Fin d)
    (A B : Matrix (Bool × ι) (Bool × ι) ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul A B

/-- The low-rank observable `Γ_O` reindexed to the `Fin d` index type used by the shadow library. -/
def gammaHerm {d : ℕ} (e : Bool × ι ≃ Fin d) (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    HermitianMat (Fin d) ℂ :=
  ⟨Matrix.reindex e e (gammaO O ϕ ϕperp), (gammaO_isHermitian O ϕ ϕperp).reindex e⟩

/-- `Γ_O` is traceless as a `HermitianMat`. -/
theorem gammaHerm_trace {d : ℕ} (e : Bool × ι ≃ Fin d) (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    (gammaHerm e O ϕ ϕperp).trace = 0 := by
  rw [HermitianMat.trace_eq_zero_iff]
  change (Matrix.reindex e e (gammaO O ϕ ϕperp)).trace = 0
  rw [trace_reindex, gammaO_trace]

/-- The squared Frobenius (shadow) norm of the reindexed observable is `Tr[Γ_O²]`. -/
theorem gammaHerm_norm_sq {d : ℕ} (e : Bool × ι ≃ Fin d) (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    ‖gammaHerm e O ϕ ϕperp‖ ^ 2 = 2 * nq (O *ᵥ ϕ) * nq ϕperp := by
  rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace]
  change RCLike.re ((Matrix.reindex e e (gammaO O ϕ ϕperp) *
    Matrix.reindex e e (gammaO O ϕ ϕperp)).trace) = 2 * nq (O *ᵥ ϕ) * nq ϕperp
  rw [← reindex_mul, trace_reindex, gammaO_trace_mul_self]
  simp

/-- Eq. (52) for the squared shadow norm: for `O = Σ_ν κ_ν P_ν`,
`Tr[Γ_O²] ≤ 2 ‖κ⃗‖₁² ‖ϕ₀‖² ‖ϕperp‖²`. -/
theorem gammaHerm_pauliSum_norm_sq_le {n : ℕ} {d : ℕ} (e : Bool × QubitWord n ≃ Fin d)
    (κ : PauliWord n → ℂ) (ϕ ϕperp : QubitWord n → ℂ) :
    ‖gammaHerm e (∑ v, κ v • pauliOp v) ϕ ϕperp‖ ^ 2 ≤
      2 * (∑ v, ‖κ v‖) ^ 2 * nq ϕ * nq ϕperp := by
  rw [gammaHerm_norm_sq]
  have h := nq_pauliSum_mulVec_le κ ϕ
  have h' : nq ((∑ v, κ v • pauliOp v) *ᵥ ϕ) * nq ϕperp ≤
      ((∑ v, ‖κ v‖) ^ 2 * nq ϕ) * nq ϕperp :=
    mul_le_mul_of_nonneg_right h (nq_nonneg ϕperp)
  calc 2 * nq ((∑ v, κ v • pauliOp v) *ᵥ ϕ) * nq ϕperp
      = 2 * (nq ((∑ v, κ v • pauliOp v) *ᵥ ϕ) * nq ϕperp) := by ring
    _ ≤ 2 * (((∑ v, ‖κ v‖) ^ 2 * nq ϕ) * nq ϕperp) :=
          mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = 2 * (∑ v, ‖κ v‖) ^ 2 * nq ϕ * nq ϕperp := by ring

/-- The control state of Eq. (6) as a density operator on the `Fin d` index type. -/
def ctrlDensity {d : ℕ} (e : Bool × ι ≃ Fin d) (ϕₜ ϕperp : ι → ℂ) : Operator d :=
  Matrix.reindex e e (rankOne (ctrlState ϕₜ ϕperp) (ctrlState ϕₜ ϕperp))

/-- The control state `|Φ(t)⟩⟨Φ(t)|` of Eq. (6) is a density operator. -/
theorem ctrlDensity_isDensityOperator {d : ℕ} (e : Bool × ι ≃ Fin d) (ϕₜ ϕperp : ι → ℂ)
    (h : nq ϕperp + nq ϕₜ = 2) :
    IsDensityOperator (ctrlDensity e ϕₜ ϕperp) := by
  refine ⟨?_, ?_⟩
  · have hps := rankOne_posSemidef (ctrlState ϕₜ ϕperp)
    rw [ctrlDensity, Matrix.reindex_apply]
    exact (Matrix.posSemidef_submatrix_equiv e.symm).mpr hps
  · rw [ctrlDensity, trace_reindex, rankOne_trace, ip_self, nq_ctrlState]
    have h' : (1 / 2 : ℝ) * (nq ϕperp + nq ϕₜ) = 1 := by linarith
    exact_mod_cast h'

/-- Eq. (51): for any weighted 3-design measurement, the classical-shadow variance of `Γ_O` is
at most `3 Tr[Γ_O²] = 6 ‖O ϕ₀‖² ‖ϕperp‖²`. -/
theorem gammaO_shadow_variance {J : Type} [Fintype J] {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (e : Bool × ι ≃ Fin d) (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    obsVariance E D_can (densityHerm ρ hρ) (gammaHerm e O ϕ ϕperp) ≤
      3 * (2 * nq (O *ᵥ ϕ) * nq ϕperp) := by
  dsimp only
  have h := (weighted3Design_worst_case_variance_bound hd R h3 hρ (gammaHerm e O ϕ ϕperp)
    (gammaHerm_trace e O ϕ ϕperp)).2
  rw [gammaHerm_norm_sq] at h
  exact h

/-- Eq. (52): for `O_i = Σ_ν κ_{i,ν} P_ν`, the shadow variance satisfies
`V[γ_i] ≤ 6 ‖κ⃗_i‖₁² ‖ϕ₀‖² ‖ϕperp‖²`. -/
theorem gammaO_pauliSum_shadow_variance {J : Type} [Fintype J] {n : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (e : Bool × QubitWord n ≃ Fin d) (κ : PauliWord n → ℂ) (ϕ ϕperp : QubitWord n → ℂ) :
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    obsVariance E D_can (densityHerm ρ hρ) (gammaHerm e (∑ v, κ v • pauliOp v) ϕ ϕperp) ≤
      6 * (∑ v, ‖κ v‖) ^ 2 * nq ϕ * nq ϕperp := by
  dsimp only
  have hv := gammaO_shadow_variance hd R h3 hρ e (∑ v, κ v • pauliOp v) ϕ ϕperp
  dsimp only at hv
  have h := nq_pauliSum_mulVec_le κ ϕ
  have h' : nq ((∑ v, κ v • pauliOp v) *ᵥ ϕ) * nq ϕperp ≤
      ((∑ v, ‖κ v‖) ^ 2 * nq ϕ) * nq ϕperp :=
    mul_le_mul_of_nonneg_right h (nq_nonneg ϕperp)
  calc obsVariance E _ (densityHerm ρ hρ) (gammaHerm e (∑ v, κ v • pauliOp v) ϕ ϕperp)
      ≤ 3 * (2 * nq ((∑ v, κ v • pauliOp v) *ᵥ ϕ) * nq ϕperp) := hv
    _ = 6 * (nq ((∑ v, κ v • pauliOp v) *ᵥ ϕ) * nq ϕperp) := by ring
    _ ≤ 6 * (((∑ v, ‖κ v‖) ^ 2 * nq ϕ) * nq ϕperp) :=
          mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = 6 * (∑ v, ‖κ v‖) ^ 2 * nq ϕ * nq ϕperp := by ring

/-- One shared stream of `medianShotBudget |Z| (6 B) ε δ` 3-design shadows estimates every
low-rank observable `Γ_{O_z}` simultaneously within `ε` with total failure probability `≤ δ`. -/
theorem lowRankShadow_shared_median {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {d : ℕ} (hd : 1 ≤ d) (e : Bool × ι ≃ Fin d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (O : Z → Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) (hϕperp : nq ϕperp = 1)
    {B ε δ : ℝ} (hB : ∀ z, nq (O z *ᵥ ϕ) ≤ B) (hε : 0 < ε) (hδ : 0 < δ) :
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let m := medianBlockSize (6 * B) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian (fun i => ⟪gammaHerm e (O z) ϕ ϕperp, D_can i⟫_ℝ) r m record -
          ⟪gammaHerm e (O z) ϕ ϕperp, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw E ρ hρ) r m).prob record) ≤ δ := by
  dsimp only
  have hD : IsDualFrame (effectVector E) (weightedDual (fun i => (effectVector E i).trace / (d : ℝ))
      (effectVector E) (fun i => div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d)))
      (tightRankOne_canonical_closed_form hd R
        ((tightRankOne_iff_weighted2Design hd R).mpr (weighted3Design_isWeighted2Design R h3))).1) :=
    fun x => weighted_dual_reconstruct _ _ _ _ x
  refine povm_shared_median_of_means_guarantee E _ hD hρ (fun z => gammaHerm e (O z) ϕ ϕperp) hε hδ
    (fun z => ?_)
  have hv := (weighted3Design_worst_case_variance_bound hd R h3 hρ (gammaHerm e (O z) ϕ ϕperp)
    (gammaHerm_trace e (O z) ϕ ϕperp)).2
  rw [gammaHerm_norm_sq, hϕperp] at hv
  linarith [hB z]

/-- The Pauli-pool specialization of `lowRankShadow_shared_median`: one shared stream of
`medianShotBudget |Z| (6 max_z ‖κ⃗_z‖₁²) ε δ` shadows estimates all `I = |Z|` observables. -/
theorem pauliLowRankShadow_shared_median {J Z : Type} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {n : ℕ} {d : ℕ} (hd : 1 ≤ d)
    (e : Bool × QubitWord n ≃ Fin d)
    {E : FinitePOVM J d} (R : RankOneDecomp E) (h3 : IsWeighted3Design R)
    {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (κ : Z → PauliWord n → ℂ) (ϕ ϕperp : QubitWord n → ℂ) (hϕ : nq ϕ = 1) (hϕperp : nq ϕperp = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let B := Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)
    let h2d : IsWeighted2Design R := weighted3Design_isWeighted2Design R h3
    let htight : IsTightCanonFrame E := (tightRankOne_iff_weighted2Design hd R).mpr h2d
    let hic := (tightRankOne_canonical_closed_form hd R htight).1
    let p_can : J → ℝ := fun i => (effectVector E i).trace / (d : ℝ)
    let hp : ∀ i, 0 < p_can i := fun i =>
      div_pos (R.effect_trace_pos i) (by exact_mod_cast (by omega : 0 < d))
    let D_can := weightedDual p_can (effectVector E) hp hic
    let m := medianBlockSize (6 * B) ε
    let r := medianHalfWidth (Fintype.card Z) δ
    (∑ record ∈ Finset.univ.filter (fun record =>
        ∃ z, ε < |sharedShotMedian
          (fun i => ⟪gammaHerm e (∑ v, κ z v • pauliOp v) ϕ ϕperp, D_can i⟫_ℝ) r m record -
          ⟪gammaHerm e (∑ v, κ z v • pauliOp v) ϕ ϕperp, densityHerm ρ hρ⟫_ℝ|),
      (sharedShotLaw (povmRecordLaw E ρ hρ) r m).prob record) ≤ δ := by
  intro B h2d htight hic p_can hp D_can m r
  refine lowRankShadow_shared_median (B := B) hd e R h3 hρ
    (fun z => ∑ v, κ z v • pauliOp v) ϕ ϕperp hϕperp (fun z => ?_) hε hδ
  have h1 := nq_pauliSum_mulVec_le (κ z) ϕ
  have h2 : (∑ v, ‖κ z v‖) ^ 2 * nq ϕ ≤ (∑ v, ‖κ z v‖) ^ 2 := by rw [hϕ, mul_one]
  have h3 : (∑ v, ‖κ z v‖) ^ 2 ≤ B :=
    Finset.le_sup' (fun z => (∑ v, ‖κ z v‖) ^ 2) (Finset.mem_univ z)
  linarith

/-! ## Section 5: copy budget -/

private theorem block_count_le {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    2 * (medianHalfWidth k δ : ℝ) + 1 ≤ 6 * Real.logb 4 (2 * (k : ℝ) / δ) := by
  have hm : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ (k : ℝ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hl : 0 ≤ Real.logb 4 ((k : ℝ) / δ) := Real.logb_nonneg (by norm_num) hr
  have htwo : Real.logb 4 2 = 1 / 2 := by
    have hp := Real.logb_pow 4 2 2
    norm_num [Real.logb_self_eq_one (show (1 : ℝ) < 4 by norm_num)] at hp
    linarith
  rw [mul_div_assoc, Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (k : ℝ) / δ ≠ 0),
    htwo, medianHalfWidth]
  linarith only [Nat.ceil_lt_add_one hl, hl]

private theorem medianShotBudget_le {k : ℕ} (hk : 0 < k) {v ε δ : ℝ} (hv : 0 ≤ v)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    (medianShotBudget k v ε δ : ℝ) ≤
      6 * Real.logb 4 (2 * (k : ℝ) / δ) * (1 + 16 * v / ε ^ 2) := by
  have ha : 0 ≤ 16 * v / ε ^ 2 := by positivity
  have hsize : (medianBlockSize v ε : ℝ) ≤ 1 + 16 * v / ε ^ 2 := by
    rw [medianBlockSize, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith only [Nat.ceil_lt_add_one ha])
  have hn := block_count_le hk hδ hd
  have hlog : 0 ≤ 6 * Real.logb 4 (2 * (k : ℝ) / δ) := le_trans (by positivity) hn
  have h := mul_le_mul hn hsize (Nat.cast_nonneg _) hlog
  simp only [medianShotBudget, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  linarith only [h]

private theorem medianShotBudget_rate {k : ℕ} (hk : 0 < k) {v ε δ : ℝ} (hε : 0 < ε)
    (hv : ε ^ 2 ≤ v) (hδ : 0 < δ) (hd : δ ≤ 1) :
    (medianShotBudget k v ε δ : ℝ) ≤
      102 * (v / ε ^ 2) * Real.logb 4 (2 * (k : ℝ) / δ) := by
  have hl := block_count_le hk hδ hd
  have hn : 0 ≤ Real.logb 4 (2 * (k : ℝ) / δ) := by
    linarith only [hl, Nat.cast_nonneg (α := ℝ) (medianHalfWidth k δ)]
  have hv' : 1 ≤ v / ε ^ 2 := (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr (by simpa)
  refine (medianShotBudget_le hk ((sq_nonneg ε).trans hv) hδ hd).trans ?_
  rw [mul_div_assoc 16 v]
  nlinarith only [mul_le_mul_of_nonneg_right hv' hn]

/-- The measurement budget of Section IV.C.1: for a Pauli pool,
`Q ≤ 612 · (max_z ‖κ⃗_z‖₁² / ε²) · log₄(2|Z|/δ)`, i.e. `Q = O(log(I) max_i ‖κ⃗_i‖₁² ε⁻²)`. -/
theorem pauliLowRankShadow_budget_rate {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (κ : Z → PauliWord n → ℂ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hv : ε ^ 2 ≤ 6 * Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)) :
    let B := Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)
    (medianShotBudget (Fintype.card Z) (6 * B) ε δ : ℝ) ≤
      612 * (B / ε ^ 2) * Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ) := by
  intro B
  have hk : 0 < Fintype.card Z := Fintype.card_pos
  refine (medianShotBudget_rate hk hε hv hδ hd).trans ?_
  have hEq : 102 * (6 * B / ε ^ 2) * Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ) =
      612 * (B / ε ^ 2) * Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ) := by ring
  exact le_of_eq hEq

/-! ## Section 6: the controlled evolution circuit (Eqs. (6), (11)) -/

/-- The block-diagonal operator `diag(A₀, A₁)` on the ancilla-extended space: `A₀` acts on the
ancilla-`|0⟩` branch and `A₁` on the ancilla-`|1⟩` branch. -/
def blockDiag (A₀ A₁ : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then (if x.1 then A₁ x.2 y.2 else A₀ x.2 y.2) else 0

private theorem blockDiag_mul (A₀ A₁ B₀ B₁ : Matrix ι ι ℂ) :
    blockDiag A₀ A₁ * blockDiag B₀ B₁ = blockDiag (A₀ * B₀) (A₁ * B₁) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [Matrix.mul_apply, blockDiag, sum_ancilla]

omit [Fintype ι] in
private theorem blockDiag_eq {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
    (h : blockDiag A₀ A₁ = blockDiag B₀ B₁) : A₀ = B₀ ∧ A₁ = B₁ := by
  refine ⟨?_, ?_⟩
  · ext i j
    have h' := congrFun (congrFun h (false, i)) (false, j)
    simpa [blockDiag] using h'
  · ext i j
    have h' := congrFun (congrFun h (true, i)) (true, j)
    simpa [blockDiag] using h'

private theorem blockDiag_mulVec_false (A₀ A₁ : Matrix ι ι ℂ) (v : Bool × ι → ℂ) (i : ι) :
    (blockDiag A₀ A₁ *ᵥ v) (false, i) = (A₀ *ᵥ fun j => v (false, j)) i := by
  simp [blockDiag, Matrix.mulVec, dotProduct, sum_ancilla]

private theorem blockDiag_mulVec_true (A₀ A₁ : Matrix ι ι ℂ) (v : Bool × ι → ℂ) (i : ι) :
    (blockDiag A₀ A₁ *ᵥ v) (true, i) = (A₁ *ᵥ fun j => v (true, j)) i := by
  simp [blockDiag, Matrix.mulVec, dotProduct, sum_ancilla]

/-- The state-preparation circuit of Eq. (6): the controlled evolution `diag(Id, U)` maps
`(|0, ϕperp⟩ + |1, ϕ₀⟩)/√2` to `(|0, ϕperp⟩ + |1, U ϕ₀⟩)/√2`, i.e. to `|Φ(t)⟩` for `U = e^{-iHt}`. -/
theorem blockDiag_evolution_ctrlState [DecidableEq ι] (U : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) :
    blockDiag 1 U *ᵥ ctrlState ϕ ϕperp = ctrlState (U *ᵥ ϕ) ϕperp := by
  ext ⟨b, i⟩
  cases b
  · rw [blockDiag_mulVec_false]
    have h1 : (fun j => ctrlState ϕ ϕperp (false, j)) = ctrlAmp • ϕperp := by
      ext j
      simp [ctrlState, embed0_apply_false, embed1_apply_false, Pi.smul_apply, smul_eq_mul]
    rw [h1, Matrix.one_mulVec]
    simp [ctrlState, embed0_apply_false, embed1_apply_false, Pi.smul_apply, smul_eq_mul]
  · rw [blockDiag_mulVec_true]
    have h1 : (fun j => ctrlState ϕ ϕperp (true, j)) = ctrlAmp • ϕ := by
      ext j
      simp [ctrlState, embed0_apply_true, embed1_apply_true, Pi.smul_apply, smul_eq_mul]
    rw [h1, Matrix.mulVec_smul]
    simp [ctrlState, embed0_apply_true, embed1_apply_true, Pi.smul_apply, smul_eq_mul]

/-- Eq. (11), chiral-symmetry part: if `P̃² = 1` and `{P̃, H} = 0`, then conjugating the half-step
evolution `V = e^{-iHt/2}` by `P̃` flips the sign of the evolution time, `P̃ V P̃ = V⁻¹`. -/
theorem chiral_flip [DecidableEq ι] (P H : Matrix ι ι ℂ) (hP : P * P = 1) (hanti : P * H * P = -H) (t : ℝ) :
    let A := Complex.I * ((t / 2 : ℝ) : ℂ)
    let V := NormedSpace.exp (-(A • H))
    P * V * P = V⁻¹ := by
  intro A V
  have hunit : IsUnit P := IsUnit.of_mul_eq_one P hP
  have hPinv : P⁻¹ = P := Matrix.inv_eq_right_inv hP
  have hexp := Matrix.exp_conj P (-(A • H)) hunit
  rw [hPinv] at hexp
  have hconj : P * (-(A • H)) * P = A • H := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hanti, smul_neg, neg_neg]
  calc P * V * P
      = NormedSpace.exp (P * (-(A • H)) * P) := hexp.symm
    _ = NormedSpace.exp (A • H) := by rw [hconj]
    _ = V⁻¹ := by rw [← Matrix.exp_neg, neg_neg]

/-- Eq. (11): the controlled evolution `diag(Id, e^{-iHt})` is built from the
*uncontrolled* half-step evolution `V = e^{-iHt/2}` and the chiral Pauli `P̃` as
`diag(Id, V²) = (V ⊗ Id_a) · diag(P̃, Id) · (V ⊗ Id_a) · diag(P̃, Id)`. -/
theorem chiral_controlled_evolution [DecidableEq ι] (P H : Matrix ι ι ℂ) (hP : P * P = 1) (hanti : P * H * P = -H)
    (t : ℝ) :
    let A := Complex.I * ((t / 2 : ℝ) : ℂ)
    let V := NormedSpace.exp (-(A • H))
    blockDiag 1 (V * V) = blockDiag V V * blockDiag P 1 * blockDiag V V * blockDiag P 1 := by
  intro A V
  have hflip : P * V * P = V⁻¹ := chiral_flip P H hP hanti t
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (-(A • H))))
  calc blockDiag 1 (V * V)
      = blockDiag (V * V⁻¹) (V * V) := by rw [hVV]
    _ = blockDiag (V * (P * V * P)) (V * V) := by rw [← hflip]
    _ = blockDiag (V * P * V * P) (V * V) := by simp only [Matrix.mul_assoc]
    _ = blockDiag V V * blockDiag P 1 * blockDiag V V * blockDiag P 1 := by
          simp only [blockDiag_mul, Matrix.mul_one]

/-- The leading uncontrolled factor of Eq. (11) is necessary: the identity
`diag(Id, e^{-iHt}) = diag(P̃, Id) · e^{-iHt/2} · diag(P̃, Id)`, obtained from the printed
Eq. (11) by dropping the first `e^{-iHt/2} ⊗ Id_a`, holds only in the trivial case
`e^{-iHt/2} = Id` (its right-hand side equals `diag(e^{+iHt/2}, e^{-iHt/2})`). -/
theorem chiral_without_leading_factor_iff [DecidableEq ι] (P H : Matrix ι ι ℂ) (hP : P * P = 1) (hanti : P * H * P = -H)
    (t : ℝ) :
    let A := Complex.I * ((t / 2 : ℝ) : ℂ)
    let V := NormedSpace.exp (-(A • H))
    blockDiag 1 (V * V) = blockDiag P 1 * blockDiag V V * blockDiag P 1 ↔ V = 1 := by
  intro A V
  have hflip : P * V * P = V⁻¹ := chiral_flip P H hP hanti t
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (-(A • H))))
  constructor
  · intro h
    have h' : blockDiag 1 (V * V) = blockDiag (P * V * P) V := by
      simpa only [blockDiag_mul, Matrix.mul_one, Matrix.one_mul] using h
    obtain ⟨h1, -⟩ := blockDiag_eq h'
    have h2 : V⁻¹ = 1 := hflip.symm.trans h1.symm
    calc V = V * 1 := (Matrix.mul_one V).symm
      _ = V * V⁻¹ := by rw [h2]
      _ = 1 := hVV
  · intro hV
    rw [hV]
    simp only [blockDiag_mul, Matrix.mul_one, hP]

end QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows
