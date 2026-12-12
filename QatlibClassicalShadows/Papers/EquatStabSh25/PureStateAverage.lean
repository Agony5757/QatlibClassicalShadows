module

public import QatlibClassicalShadows.Papers.EquatStabSh25.SampleMeanError
public import QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentBounds
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pure-state 2-design average variances and Theorem 2(ii)–(iii) asymptotics

[EquatStabSh25], Appendix E.3 Lemmas 4–5 (Eqs. (E35)–(E58)) and Theorem 2(ii)–(iii),
compute the exact input- and target-state averaged variances of ESPOVM, RESPOVM,
and randomized-Clifford shadows over pure-state 2-designs, construct explicit
single-qubit complex and real 2-design realizations, and prove the large-system
limits `1 / 2` (RESPOVM), `1` (ESPOVM and randomized Clifford), and the resulting
Theorem 2(ii)–(iii) average-variance copy constants `136` and `68`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder
open Filter Finset Matrix Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.SampleMeanError
open QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentBounds

namespace QatlibClassicalShadows.Papers.EquatStabSh25.PureStateAverage

section PureStateDesigns

/-- A finite complex pure-state 2-design satisfying Lemma 5 Eqs. (E37)–(E38):
`E[|ϕ⟩⟨ϕ|] = I / d` and `E[(|ϕ⟩⟨ϕ|)⊗²] = (I + SWAP) / (d(d + 1))`. -/
structure ComplexPureDesign (J S : Type) [Fintype J] [Fintype S] where
  law : FinDist S
  vec : S → J → ℂ
  unit : ∀ s, ∑ x : J, ‖vec s x‖ ^ 2 = 1
  first_moment : ∀ a b : J,
    ∑ s : S, (law.prob s : ℂ) * (vec s a * starRingEnd ℂ (vec s b)) =
      if a = b then (Fintype.card J : ℂ)⁻¹ else 0
  second_moment : ∀ a b c e : J,
    ∑ s : S, (law.prob s : ℂ) *
        ((vec s a * starRingEnd ℂ (vec s b)) * (vec s c * starRingEnd ℂ (vec s e))) =
      ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ *
        ((if a = b ∧ c = e then (1 : ℂ) else 0) + (if a = e ∧ c = b then 1 else 0))

/-- A finite real pure-state 2-design on the real unit sphere `S^{d-1}`, matching
the first and second projector moments (exact hypersphere moments of Eqs. (E42)–(E50)). -/
structure RealPureDesign (J S : Type) [Fintype J] [Fintype S] where
  law : FinDist S
  vec : S → J → ℝ
  unit : ∀ s, ∑ x : J, vec s x ^ 2 = 1
  first_moment : ∀ a b : J,
    ∑ s : S, law.prob s * (vec s a * vec s b) =
      if a = b then (Fintype.card J : ℝ)⁻¹ else 0
  second_moment : ∀ a b c e : J,
    ∑ s : S, law.prob s * (vec s a * vec s b * vec s c * vec s e) =
      ((Fintype.card J : ℝ) * (Fintype.card J + 2))⁻¹ *
        ((if a = b ∧ c = e then (1 : ℝ) else 0) +
          (if a = c ∧ b = e then 1 else 0) +
          (if a = e ∧ b = c then 1 else 0))

variable {J S : Type} [Fintype J] [Fintype S]

/-- Rank-1 complex density matrix `|ϕ_s⟩⟨ϕ_s|` of the `s`-th state in a complex 2-design. -/
def ComplexPureDesign.state (D : ComplexPureDesign J S) (s : S) : Matrix J J ℂ :=
  Matrix.vecMulVec (D.vec s) (star (D.vec s))

theorem ComplexPureDesign.state_apply (D : ComplexPureDesign J S) (s : S) (x y : J) :
    D.state s x y = D.vec s x * starRingEnd ℂ (D.vec s y) := rfl

theorem ComplexPureDesign.state_psd (D : ComplexPureDesign J S) (s : S) :
    (D.state s).PosSemidef := by
  simpa [ComplexPureDesign.state] using Matrix.posSemidef_vecMulVec_self_star (D.vec s)

theorem ComplexPureDesign.state_hermitian (D : ComplexPureDesign J S) (s : S) :
    (D.state s).IsHermitian :=
  (D.state_psd s).isHermitian

theorem ComplexPureDesign.state_trace (D : ComplexPureDesign J S) (s : S) :
    (D.state s).trace = 1 := by
  have h1 : (D.state s).trace = ∑ x : J, ((‖D.vec s x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, ComplexPureDesign.state_apply, Complex.mul_conj',
      ← Complex.ofReal_pow]
  rw [h1, ← Complex.ofReal_sum, D.unit s, Complex.ofReal_one]

theorem ComplexPureDesign.state_sq_trace (D : ComplexPureDesign J S) (s : S) :
    (D.state s * D.state s).trace = 1 := by
  have hmul : D.state s * D.state s = D.state s := by
    ext x y
    simp only [Matrix.mul_apply, ComplexPureDesign.state_apply]
    have hinner :
        (∑ k : J, D.vec s x * starRingEnd ℂ (D.vec s k) * (D.vec s k * starRingEnd ℂ (D.vec s y))) =
          (D.vec s x * starRingEnd ℂ (D.vec s y)) * ∑ k : J, ((‖D.vec s k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : starRingEnd ℂ (D.vec s k) * D.vec s k = ((‖D.vec s k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      calc
        D.vec s x * starRingEnd ℂ (D.vec s k) * (D.vec s k * starRingEnd ℂ (D.vec s y))
          = (D.vec s x * starRingEnd ℂ (D.vec s y)) * (starRingEnd ℂ (D.vec s k) * D.vec s k) := by
              ring
        _ = _ := by rw [hc]
    rw [hinner, ← Complex.ofReal_sum, D.unit s, Complex.ofReal_one, mul_one]
  rw [hmul, D.state_trace s]

/-- Rank-1 real symmetric density matrix `|c_s⟩⟨c_s|` of the `s`-th state in a real 2-design. -/
def RealPureDesign.state (D : RealPureDesign J S) (s : S) : Matrix J J ℝ :=
  Matrix.vecMulVec (D.vec s) (D.vec s)

theorem RealPureDesign.state_apply (D : RealPureDesign J S) (s : S) (x y : J) :
    D.state s x y = D.vec s x * D.vec s y := rfl

theorem RealPureDesign.state_symm (D : RealPureDesign J S) (s : S) (i j : J) :
    D.state s j i = D.state s i j := by
  simp only [RealPureDesign.state_apply, mul_comm]

theorem RealPureDesign.state_trace (D : RealPureDesign J S) (s : S) :
    (D.state s).trace = 1 := by
  simpa only [Matrix.trace, Matrix.diag_apply, RealPureDesign.state_apply, ← sq] using D.unit s

theorem RealPureDesign.state_sq_trace (D : RealPureDesign J S) (s : S) :
    (D.state s * D.state s).trace = 1 := by
  have hmul : D.state s * D.state s = D.state s := by
    ext x y
    simp only [Matrix.mul_apply, RealPureDesign.state_apply]
    have hinner : (∑ k : J, D.vec s x * D.vec s k * (D.vec s k * D.vec s y)) =
        (D.vec s x * D.vec s y) * ∑ k : J, D.vec s k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hinner, D.unit s, mul_one]
  rw [hmul, D.state_trace s]

/-- The 6 single-qubit Pauli eigenstates `{|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩}` form a
concrete finite complex pure-state 2-design on `Unit → Bool` (`d = 2`). -/
def pauliSixStateDesign : ComplexPureDesign (Unit → Bool) (Fin 6) where
  law :=
    { prob := fun _ => (6 : ℝ)⁻¹
      nonneg := fun _ => by norm_num
      sum_one := by simp }
  vec := fun s x =>
    let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    match s with
    | ⟨0, _⟩ => if x () = false then 1 else 0
    | ⟨1, _⟩ => if x () = true then 1 else 0
    | ⟨2, _⟩ => r
    | ⟨3, _⟩ => if x () = false then r else -r
    | ⟨4, _⟩ => if x () = false then r else Complex.I * r
    | ⟨5, _⟩ => if x () = false then r else -Complex.I * r
  unit := fun s => by
    have hcard : (univ : Finset (Unit → Bool)) = {fun _ => false, fun _ => true} := by
      ext f
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases hf : f ()
      · left; funext u; cases u; exact hf
      · right; funext u; cases u; exact hf
    have hne : (fun _ : Unit => false) ≠ (fun _ : Unit => true) := fun h => by
      have := congrFun h (); simp at this
    rw [hcard, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    fin_cases s <;> simp <;> norm_num
  first_moment := fun a b => by
    have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hcard : Fintype.card (Unit → Bool) = 2 := by simp
    rw [hcard, Fin.sum_univ_six]
    have heq : (a = b) ↔ (a () = b ()) :=
      ⟨fun h => by rw [h], fun h => by funext u; cases u; exact h⟩
    cases hfa : a () <;> cases hfb : b () <;>
      simp [heq, hfa, hfb, Complex.conj_ofReal, Complex.conj_I, map_inv₀, map_mul, map_neg] <;>
      (ring_nf; simp only [Complex.I_sq, hr2]; norm_num)
  second_moment := fun a b c e => by
    have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hr4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 = (4 : ℂ)⁻¹ := by
      calc
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by ring
        _ = (2 : ℂ)⁻¹ ^ 2 := by rw [hr2]
        _ = (4 : ℂ)⁻¹ := by norm_num
    have hcard : Fintype.card (Unit → Bool) = 2 := by simp
    rw [hcard, Fin.sum_univ_six]
    have heq (x y : Unit → Bool) : (x = y) ↔ (x () = y ()) :=
      ⟨fun h => by rw [h], fun h => by funext u; cases u; exact h⟩
    cases hfa : a () <;> cases hfb : b () <;> cases hfc : c () <;> cases hfe : e () <;>
      simp [heq, hfa, hfb, hfc, hfe, Complex.conj_ofReal, Complex.conj_I, map_inv₀, map_mul,
        map_neg] <;>
      (ring_nf; simp only [Complex.I_sq, hr4]; norm_num)

/-- The 4 equiangular real unit vectors at angles `0, π/4, π/2, 3π/4` form a concrete
finite real pure-state 2-design on `Unit → Bool` (`d = 2`). -/
def octagonRealDesign : RealPureDesign (Unit → Bool) (Fin 4) where
  law :=
    { prob := fun _ => (4 : ℝ)⁻¹
      nonneg := fun _ => by norm_num
      sum_one := by simp }
  vec := fun s x =>
    let r : ℝ := (Real.sqrt 2)⁻¹
    match s with
    | ⟨0, _⟩ => if x () = false then 1 else 0
    | ⟨1, _⟩ => r
    | ⟨2, _⟩ => if x () = true then 1 else 0
    | ⟨3, _⟩ => if x () = false then -r else r
  unit := fun s => by
    have hcard : (univ : Finset (Unit → Bool)) = {fun _ => false, fun _ => true} := by
      ext f
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases hf : f ()
      · left; funext u; cases u; exact hf
      · right; funext u; cases u; exact hf
    have hne : (fun _ : Unit => false) ≠ (fun _ : Unit => true) := fun h => by
      have := congrFun h (); simp at this
    rw [hcard, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    have hr : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    fin_cases s <;> simp [hr] <;> norm_num
  first_moment := fun a b => by
    have hr2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    have hcard : Fintype.card (Unit → Bool) = 2 := by simp
    rw [hcard, Fin.sum_univ_four]
    have heq (x y : Unit → Bool) : (x = y) ↔ (x () = y ()) :=
      ⟨fun h => by rw [h], fun h => by funext u; cases u; exact h⟩
    cases hfa : a () <;> cases hfb : b () <;>
      simp [heq, hfa, hfb] <;>
      (ring_nf; simp only [hr2]; norm_num)
  second_moment := fun a b c e => by
    have hr4 : (Real.sqrt 2)⁻¹ ^ 4 = (4 : ℝ)⁻¹ := by
      calc
        (Real.sqrt 2)⁻¹ ^ 4 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 := by ring
        _ = (2 : ℝ)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
        _ = (4 : ℝ)⁻¹ := by norm_num
    have hcard : Fintype.card (Unit → Bool) = 2 := by simp
    rw [hcard, Fin.sum_univ_four]
    have heq (x y : Unit → Bool) : (x = y) ↔ (x () = y ()) :=
      ⟨fun h => by rw [h], fun h => by funext u; cases u; exact h⟩
    cases hfa : a () <;> cases hfb : b () <;> cases hfc : c () <;> cases hfe : e () <;>
      simp [heq, hfa, hfb, hfc, hfe] <;>
      (ring_nf; simp only [hr4]; norm_num)

end PureStateDesigns

section DesignMoments

variable {J S : Type} [Fintype J] [Fintype S]

private theorem complex_design_avg_matrix (D : ComplexPureDesign J S) :
    ∑ s : S, (D.law.prob s : ℂ) • D.state s = (Fintype.card J : ℂ)⁻¹ • (1 : Matrix J J ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ComplexPureDesign.state_apply,
    D.first_moment a b, Matrix.one_apply]
  by_cases h : a = b <;> simp [h]

private theorem complex_design_trace_expect (D : ComplexPureDesign J S) (A : Matrix J J ℂ) :
    ∑ s : S, (D.law.prob s : ℂ) * (D.state s * A).trace = (Fintype.card J : ℂ)⁻¹ * A.trace := by
  have h1 : (∑ s : S, (D.law.prob s : ℂ) * (D.state s * A).trace) =
      ((∑ s : S, (D.law.prob s : ℂ) • D.state s) * A).trace := by
    simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  rw [h1, complex_design_avg_matrix, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]

private theorem complex_design_trace_sq_expect (D : ComplexPureDesign J S) (A : Matrix J J ℂ) :
    ∑ s : S, (D.law.prob s : ℂ) * (D.state s * A).trace ^ 2 =
      ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ * (A.trace ^ 2 + (A * A).trace) := by
  have hexpand (s : S) :
      (D.state s * A).trace ^ 2 =
        ∑ a : J, ∑ b : J, ∑ c : J, ∑ e : J,
          (D.state s a b * D.state s c e) * (A b a * A e c) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a : J, ∑ s : S, ∑ b : J, ∑ c : J, ∑ e : J,
          (D.law.prob s : ℂ) * ((D.state s a b * D.state s c e) * (A b a * A e c))) =
        ∑ a : J, ∑ b : J, ∑ c : J, ∑ e : J,
          (∑ s : S, (D.law.prob s : ℂ) * (D.state s a b * D.state s c e)) * (A b a * A e c) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hswap]
  have hmom (a b c e : J) :
      (∑ s : S, (D.law.prob s : ℂ) * (D.state s a b * D.state s c e)) =
        ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ *
          ((if a = b ∧ c = e then (1 : ℂ) else 0) + (if a = e ∧ c = b then 1 else 0)) :=
    D.second_moment a b c e
  simp_rw [hmom]
  have hfactor :
      (∑ a : J, ∑ b : J, ∑ c : J, ∑ e : J,
          ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ *
            ((if a = b ∧ c = e then (1 : ℂ) else 0) + (if a = e ∧ c = b then 1 else 0)) *
            (A b a * A e c)) =
        ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ *
          ((∑ a : J, ∑ b : J, ∑ c : J, ∑ e : J,
              (if a = b ∧ c = e then (1 : ℂ) else 0) * (A b a * A e c)) +
            (∑ a : J, ∑ b : J, ∑ c : J, ∑ e : J,
              (if a = e ∧ c = b then (1 : ℂ) else 0) * (A b a * A e c))) := by
    conv_rhs => rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hfactor]
  congr 1
  congr 1
  · simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [mul_comm]
      · intro e _ he; simp [Ne.symm he]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
      simp [Ne.symm hb]
    · simp
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro e _ he; simp [Ne.symm he]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun e _ => ?_
      simp [hc]
    · simp

private theorem complex_design_offdiag_sq_expect (D : ComplexPureDesign J S) (σ : Matrix J J ℂ) :
    ∑ s : S, (D.law.prob s : ℂ) *
        ((D.state s * σ).trace - ∑ x : J, D.state s x x * σ x x) ^ 2 =
      ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ *
        ((σ * σ).trace - ∑ x : J, σ x x ^ 2) := by
  let A : Matrix J J ℂ := Matrix.of fun i j => if i = j then 0 else σ i j
  have htr_eq (s : S) :
      (D.state s * σ).trace - ∑ x : J, D.state s x x * σ x x = (D.state s * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A, Matrix.of_apply]
    have hsplit (a : J) :
        (∑ b : J, D.state s a b * σ b a) - D.state s a a * σ a a =
          ∑ b : J, D.state s a b * (if b = a then 0 else σ b a) := by
      have hterm (b : J) :
          D.state s a b * σ b a =
            (if b = a then D.state s a b * σ b a else 0) +
              D.state s a b * (if b = a then 0 else σ b a) := by
        by_cases h : b = a <;> simp [h]
      have hsum : (∑ b : J, D.state s a b * σ b a) =
          D.state s a a * σ a a + ∑ b : J, D.state s a b * (if b = a then 0 else σ b a) := by
        calc
          (∑ b : J, D.state s a b * σ b a)
            = ∑ b : J, ((if b = a then D.state s a b * σ b a else 0) +
                D.state s a b * (if b = a then 0 else σ b a)) :=
              Finset.sum_congr rfl fun b _ => hterm b
          _ = (∑ b : J, if b = a then D.state s a b * σ b a else 0) +
                ∑ b : J, D.state s a b * (if b = a then 0 else σ b a) := Finset.sum_add_distrib
          _ = D.state s a a * σ a a +
                ∑ b : J, D.state s a b * (if b = a then 0 else σ b a) := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [hb]
              · simp
      rw [hsum]; ring
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => hsplit a
  have hAtr : A.trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, A]
  have hAsq : (A * A).trace = (σ * σ).trace - ∑ x : J, σ x x ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm (y : J) :
        σ x y * σ y x =
          (if y = x then σ x y * σ y x else 0) +
            (if x = y then 0 else σ x y) * (if y = x then 0 else σ y x) := by
      by_cases h : y = x
      · subst h; simp
      · simp [h, Ne.symm h]
    have hsum : (∑ y : J, σ x y * σ y x) =
        σ x x ^ 2 + ∑ y : J, (if x = y then 0 else σ x y) * (if y = x then 0 else σ y x) := by
      calc
        (∑ y : J, σ x y * σ y x)
          = ∑ y : J, ((if y = x then σ x y * σ y x else 0) +
              (if x = y then 0 else σ x y) * (if y = x then 0 else σ y x)) :=
            Finset.sum_congr rfl fun y _ => hterm y
        _ = (∑ y : J, if y = x then σ x y * σ y x else 0) +
              ∑ y : J, (if x = y then 0 else σ x y) * (if y = x then 0 else σ y x) :=
            Finset.sum_add_distrib
        _ = σ x x ^ 2 +
              ∑ y : J, (if x = y then 0 else σ x y) * (if y = x then 0 else σ y x) := by
            rw [Finset.sum_eq_single x]
            · simp [sq]
            · intro y _ hy; simp [hy]
            · simp
    rw [hsum]; ring
  simp_rw [htr_eq]
  rw [complex_design_trace_sq_expect D A, hAtr, hAsq]
  ring

private theorem complex_design_diag_mean_sq_expect (D : ComplexPureDesign J S) (σ : Matrix J J ℂ) :
    ∑ s : S, (D.law.prob s : ℂ) * (∑ x : J, D.state s x x * σ x x) ^ 2 =
      ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ * (σ.trace ^ 2 + ∑ x : J, σ x x ^ 2) := by
  let B : Matrix J J ℂ := Matrix.of fun i j => if i = j then σ i i else 0
  have htr_eq (s : S) : (∑ x : J, D.state s x x * σ x x) = (D.state s * B).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have hBtr : B.trace = σ.trace := by
    simp [Matrix.trace, Matrix.diag_apply, B]
  have hBsq : (B * B).trace = ∑ x : J, σ x x ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp [sq]
    · intro y _ hy; simp [hy]
    · simp
  simp_rw [htr_eq]
  rw [complex_design_trace_sq_expect D B, hBtr, hBsq]

theorem complex_design_diag_purity_expect [Nonempty J] (D : ComplexPureDesign J S) :
    D.law.expect (fun s => ∑ x : J, (D.state s x x).re ^ 2) =
      2 / ((Fintype.card J : ℝ) + 1) := by
  have hd : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  have hdC : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  have hdiag_re (s : S) (x : J) : ((D.state s x x).re : ℂ) = D.state s x x := by
    have : D.state s x x = ((‖D.vec s x‖ ^ 2 : ℝ) : ℂ) := by
      rw [ComplexPureDesign.state_apply, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [this, Complex.ofReal_re]
  have hC : ((D.law.expect (fun s => ∑ x : J, (D.state s x x).re ^ 2) : ℝ) : ℂ) =
      (2 : ℂ) / ((Fintype.card J : ℂ) + 1) := by
    simp only [FinDist.expect, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, hdiag_re,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (x : J) :
        (∑ s : S, (D.law.prob s : ℂ) * D.state s x x ^ 2) =
          ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ * 2 := by
      have h := D.second_moment x x x x
      simp only [true_and, ite_true] at h
      calc
        (∑ s : S, (D.law.prob s : ℂ) * D.state s x x ^ 2)
          = ∑ s : S, (D.law.prob s : ℂ) *
              ((D.vec s x * starRingEnd ℂ (D.vec s x)) *
                (D.vec s x * starRingEnd ℂ (D.vec s x))) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [ComplexPureDesign.state_apply, sq]
        _ = ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ * (1 + 1) := h
        _ = ((Fintype.card J : ℂ) * (Fintype.card J + 1))⁻¹ * 2 := by ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hdC]
  have hre := congrArg Complex.re hC
  have hrhs : ((2 : ℂ) / ((Fintype.card J : ℂ) + 1)).re = 2 / ((Fintype.card J : ℝ) + 1) := by
    have : ((2 / ((Fintype.card J : ℝ) + 1) : ℝ) : ℂ) = (2 : ℂ) / ((Fintype.card J : ℂ) + 1) := by
      push_cast; rfl
    rw [← this, Complex.ofReal_re]
  rw [Complex.ofReal_re, hrhs] at hre
  exact hre

theorem real_design_diag_purity_expect [Nonempty J] (D : RealPureDesign J S) :
    D.law.expect (fun s => ∑ x : J, D.state s x x ^ 2) =
      3 / ((Fintype.card J : ℝ) + 2) := by
  have hd : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  simp only [FinDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (x : J) :
      (∑ s : S, D.law.prob s * D.state s x x ^ 2) =
        ((Fintype.card J : ℝ) * (Fintype.card J + 2))⁻¹ * 3 := by
    have h := D.second_moment x x x x
    simp only [true_and, ite_true] at h
    calc
      (∑ s : S, D.law.prob s * D.state s x x ^ 2)
        = ∑ s : S, D.law.prob s * (D.vec s x * D.vec s x * D.vec s x * D.vec s x) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [RealPureDesign.state_apply]; ring
      _ = ((Fintype.card J : ℝ) * (Fintype.card J + 2))⁻¹ * (1 + 1 + 1) := h
      _ = ((Fintype.card J : ℝ) * (Fintype.card J + 2))⁻¹ * 3 := by ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hd]

end DesignMoments

section FixedTargetAverages

variable {I Sρ : Type} [Fintype I] [LinearOrder I] [Fintype Sρ]

/-- Sum of squared diagonal entries `∑_x (Re(σ_{xx}))²` of a complex target matrix. -/
def diagSq {J : Type} [Fintype J] (σ : Matrix J J ℂ) : ℝ :=
  ∑ x : J, (σ x x).re ^ 2

/-- Sum of squared diagonal entries `∑_x σ_{xx}²` of a real target matrix. -/
def realDiagSq {J : Type} [Fintype J] (σ : Matrix J J ℝ) : ℝ :=
  ∑ x : J, σ x x ^ 2

private theorem hermitian_diag_eq_re' {J : Type} (σ : Matrix J J ℂ) (hσ : σ.IsHermitian) (x : J) :
    σ x x = ((σ x x).re : ℂ) := by
  have him : (σ x x).im = 0 := by
    have h := congrFun (congrFun hσ x) x
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  exact Complex.ext rfl (by simp [him])

private theorem hermitian_mul_trace_eq_re {J : Type} [Fintype J]
    (ρ σ : Matrix J J ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (ρ * σ).trace = ((ρ * σ).trace.re : ℂ) := by
  have him : (ρ * σ).trace.im = 0 := by
    have hconj : (starRingEnd ℂ) (ρ * σ).trace = (ρ * σ).trace := by
      calc
        (starRingEnd ℂ) (ρ * σ).trace = ((ρ * σ)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
        _ = (σᴴ * ρᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = (σ * ρ).trace := by rw [show σᴴ = σ from hσ, show ρᴴ = ρ from hρ]
        _ = (ρ * σ).trace := Matrix.trace_mul_comm σ ρ
    have hi := congrArg Complex.im hconj
    simp at hi
    linarith
  exact Complex.ext rfl (by simp [him])

/-- Appendix E.3, Eq. (E54): averaging the computational-basis variance over a complex
pure-state 2-design input yields `(d · ∑_x σ_{xx}² - 1) / (d(d + 1))`. -/
theorem comp_variance_avg_over_input (Dρ : ComplexPureDesign (I → Bool) Sρ)
    (σ : Matrix (I → Bool) (I → Bool) ℂ) (hσ : σ.IsHermitian) (hσtr : σ.trace = 1) :
    let d := (Fintype.card (I → Bool) : ℝ)
    Dρ.law.expect (fun s =>
      (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
        (real_part_trace _ (Dρ.state_trace s))).variance (fun x => (σ x x).re)) =
      (d * diagSq σ - 1) / (d * (d + 1)) := by
  have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd1 : (Fintype.card (I → Bool) : ℝ) + 1 ≠ 0 := by positivity
  have hvar_eq (s : Sρ) :
      (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
        (real_part_trace _ (Dρ.state_trace s))).variance (fun x => (σ x x).re) =
        (∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re ^ 2) -
          (∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re) ^ 2 := by
    rw [FinDist.variance_eq_expect_sq_sub]
    rfl
  simp_rw [hvar_eq]
  rw [FinDist.expect]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hterm1 :
      (∑ s : Sρ, Dρ.law.prob s * ∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re ^ 2) =
        diagSq σ / (Fintype.card (I → Bool) : ℝ) := by
    have hC :
        (((∑ s : Sρ, Dρ.law.prob s * ∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re ^ 2) : ℝ) : ℂ) =
          ((diagSq σ / (Fintype.card (I → Bool) : ℝ) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_natCast, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner (x : I → Bool) :
          (∑ s : Sρ, (Dρ.law.prob s : ℂ) * (((Dρ.state s x x).re : ℂ) * ((σ x x).re : ℂ) ^ 2)) =
            (Fintype.card (I → Bool) : ℂ)⁻¹ * ((σ x x).re : ℂ) ^ 2 := by
        have hre (s : Sρ) : ((Dρ.state s x x).re : ℂ) = Dρ.state s x x :=
          (hermitian_diag_eq_re' (Dρ.state s) (Dρ.state_hermitian s) x).symm
        simp_rw [hre, ← mul_assoc]
        rw [← Finset.sum_mul]
        have hfm := Dρ.first_moment x x
        simp only [ite_true] at hfm
        rw [show (∑ s : Sρ, (Dρ.law.prob s : ℂ) * Dρ.state s x x) = (Fintype.card (I → Bool) : ℂ)⁻¹
          from hfm]
      simp_rw [hinner, ← Finset.mul_sum, diagSq, Complex.ofReal_sum, Complex.ofReal_pow,
        div_eq_inv_mul]
    exact Complex.ofReal_injective hC
  have hterm2 :
      (∑ s : Sρ, Dρ.law.prob s * (∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re) ^ 2) =
        (1 + diagSq σ) / ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) := by
    have hC :
        (((∑ s : Sρ, Dρ.law.prob s * (∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re) ^ 2) : ℝ) : ℂ) =
          (((1 + diagSq σ) /
            ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) : ℝ) : ℂ) := by
      have h1 :
          (((∑ s : Sρ, Dρ.law.prob s * (∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re) ^ 2) : ℝ) : ℂ) =
            ∑ s : Sρ, (Dρ.law.prob s : ℂ) * (∑ x : I → Bool, Dρ.state s x x * σ x x) ^ 2 := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hermitian_diag_eq_re' (Dρ.state s) (Dρ.state_hermitian s) x,
          ← hermitian_diag_eq_re' σ hσ x]
      rw [h1, complex_design_diag_mean_sq_expect Dρ σ, hσtr, one_pow]
      have hdsq : (∑ x : I → Bool, σ x x ^ 2) = (diagSq σ : ℂ) := by
        rw [diagSq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_pow, ← hermitian_diag_eq_re' σ hσ x]
      rw [hdsq]
      push_cast
      ring
    exact Complex.ofReal_injective hC
  rw [hterm1, hterm2]
  field_simp [hd, hd1]
  ring

/-- Appendix E.3, Eqs. (E52)–(E55): exact input-averaged ESPOVM paired variance over a
complex pure-state 2-design for any fixed pure target state `σ` (`tr(σ) = tr(σ²) = 1`). -/
theorem esPovm_avg_over_input (Dρ : ComplexPureDesign (I → Bool) Sρ)
    (σ : Matrix (I → Bool) (I → Bool) ℂ) (hσ : σ.IsHermitian)
    (hσtr : σ.trace = 1) (hσsq : (σ * σ).trace = 1) :
    let d := (Fintype.card (I → Bool) : ℝ)
    Dρ.law.expect (fun s =>
      (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance (complexScore σ)) =
      1 - (d - 1) / d * diagSq σ - 2 / (d * (d + 1)) := by
  have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd1 : (Fintype.card (I → Bool) : ℝ) + 1 ≠ 0 := by positivity
  have hsplit (s : Sρ) :
      (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance (complexScore σ) =
        (complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
            (fun t => phaseScore σ t ^ 2) -
          ((complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
            (phaseScore σ)) ^ 2 +
        (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).variance (fun x => (σ x x).re) := by
    rw [complexPair, complexScore, paired_score_variance, FinDist.variance_eq_expect_sq_sub]
  have hmean_eq (s : Sρ) :
      (complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect (phaseScore σ) =
        1 + ((Dρ.state s * σ).trace.re - ∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re) := by
    have hm := complex_score_mean (Dρ.state s) σ (Dρ.state_psd s) (Dρ.state_trace s) hσ
    rw [complexPair, complexScore, paired_score_mean] at hm
    have htr_re : σ.trace.re = 1 := by rw [hσtr]; simp
    have hd_exp : (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
        (real_part_trace _ (Dρ.state_trace s))).expect (fun x => (σ x x).re) =
        ∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re := rfl
    rw [htr_re, hd_exp] at hm
    linarith
  have hsq_avg :
      Dρ.law.expect (fun s =>
        (complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
          (fun t => phaseScore σ t ^ 2)) = 2 - diagSq σ := by
    have hC :
        ((Dρ.law.expect (fun s =>
            (complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
              (fun t => phaseScore σ t ^ 2)) : ℝ) : ℂ) = ((2 - diagSq σ : ℝ) : ℂ) := by
      rw [FinDist.expect]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hsub (s : Sρ) :
          ((complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
              (fun t => phaseScore σ t ^ 2) : ℂ) =
            (((4 : ℂ) • opC1 (I → Bool) - opC2 (I → Bool) + opC4 (I → Bool)) *
              tensor3 (Dρ.state s) σ σ).trace :=
        complex_eq_second_moment_trace (Dρ.state s) σ (Dρ.state_psd s) (Dρ.state_trace s) hσ
      simp_rw [hsub]
      have hlin :
          (∑ s : Sρ, (Dρ.law.prob s : ℂ) *
              (((4 : ℂ) • opC1 (I → Bool) - opC2 (I → Bool) + opC4 (I → Bool)) *
                tensor3 (Dρ.state s) σ σ).trace) =
            (((4 : ℂ) • opC1 (I → Bool) - opC2 (I → Bool) + opC4 (I → Bool)) *
              tensor3 (∑ s : Sρ, (Dρ.law.prob s : ℂ) • Dρ.state s) σ σ).trace := by
        have hten :
            tensor3 (∑ s : Sρ, (Dρ.law.prob s : ℂ) • Dρ.state s) σ σ =
              ∑ s : Sρ, (Dρ.law.prob s : ℂ) • tensor3 (Dρ.state s) σ σ := by
          ext x y
          simp only [tensor3, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hten, Matrix.mul_sum, trace_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
      rw [hlin, complex_design_avg_matrix, complex_third_moment_maxmixed, hσtr, hσsq]
      have hdsq : (∑ x : I → Bool, σ x x ^ 2) = (diagSq σ : ℂ) := by
        rw [diagSq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_pow, ← hermitian_diag_eq_re' σ hσ x]
      rw [hdsq]
      push_cast; ring
    exact Complex.ofReal_injective hC
  have hmean_sq_avg :
      Dρ.law.expect (fun s =>
        ((complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
          (phaseScore σ)) ^ 2) =
        1 + (1 - diagSq σ) / ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) := by
    have hC :
        ((Dρ.law.expect (fun s =>
          ((complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
            (phaseScore σ)) ^ 2) : ℝ) : ℂ) =
        ((1 + (1 - diagSq σ) /
          ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) : ℝ) : ℂ) := by
      simp_rw [hmean_eq]
      have hcast :
          ((Dρ.law.expect (fun s =>
            (1 + ((Dρ.state s * σ).trace.re - ∑ x : I → Bool, (Dρ.state s x x).re * (σ x x).re)) ^ 2) : ℝ) : ℂ) =
          ∑ s : Sρ, (Dρ.law.prob s : ℂ) *
            (1 + ((Dρ.state s * σ).trace - ∑ x : I → Bool, Dρ.state s x x * σ x x)) ^ 2 := by
        simp only [FinDist.expect, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 2
        rw [← hermitian_mul_trace_eq_re (Dρ.state s) σ (Dρ.state_hermitian s) hσ]
        congr 2
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hermitian_diag_eq_re' (Dρ.state s) (Dρ.state_hermitian s) x,
          ← hermitian_diag_eq_re' σ hσ x]
      rw [hcast]
      have hexp :
          (∑ s : Sρ, (Dρ.law.prob s : ℂ) *
              (1 + ((Dρ.state s * σ).trace - ∑ x : I → Bool, Dρ.state s x x * σ x x)) ^ 2) =
            (∑ s : Sρ, (Dρ.law.prob s : ℂ)) +
              2 * ((∑ s : Sρ, (Dρ.law.prob s : ℂ) * (Dρ.state s * σ).trace) -
                (∑ s : Sρ, (Dρ.law.prob s : ℂ) * ∑ x : I → Bool, Dρ.state s x x * σ x x)) +
              (∑ s : Sρ, (Dρ.law.prob s : ℂ) *
                ((Dρ.state s * σ).trace - ∑ x : I → Bool, Dρ.state s x x * σ x x) ^ 2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hexp]
      have hprob1 : (∑ s : Sρ, (Dρ.law.prob s : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, Dρ.law.sum_one, Complex.ofReal_one]
      have hlin_diag :
          (∑ s : Sρ, (Dρ.law.prob s : ℂ) * ∑ x : I → Bool, Dρ.state s x x * σ x x) =
            (Fintype.card (I → Bool) : ℂ)⁻¹ * σ.trace := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        have hfm := Dρ.first_moment x x
        simp only [ite_true] at hfm
        rw [show (∑ s : Sρ, (Dρ.law.prob s : ℂ) * Dρ.state s x x) = (Fintype.card (I → Bool) : ℂ)⁻¹
          from hfm]
      rw [hprob1, complex_design_trace_expect Dρ σ, hlin_diag, sub_self, mul_zero, add_zero,
        complex_design_offdiag_sq_expect Dρ σ, hσsq]
      have hdsq : (∑ x : I → Bool, σ x x ^ 2) = (diagSq σ : ℂ) := by
        rw [diagSq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_pow, ← hermitian_diag_eq_re' σ hσ x]
      rw [hdsq]
      push_cast; ring
    exact Complex.ofReal_injective hC
  have hcomp := comp_variance_avg_over_input Dρ σ hσ hσtr
  have hcombine :
      Dρ.law.expect (fun s =>
        (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance (complexScore σ)) =
      Dρ.law.expect (fun s =>
        (complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
          (fun t => phaseScore σ t ^ 2)) -
      Dρ.law.expect (fun s =>
        ((complexLabelLaw (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).expect
          (phaseScore σ)) ^ 2) +
      Dρ.law.expect (fun s =>
        (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).variance (fun x => (σ x x).re)) := by
    simp_rw [hsplit]
    simp only [FinDist.expect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcombine, hsq_avg, hmean_sq_avg, hcomp]
  field_simp [hd, hd1]
  ring

/-- Appendix E.3, Eqs. (E36)–(E43) & (E51): exact input-averaged RESPOVM paired variance
over a complex pure-state 2-design for any fixed real symmetric pure target state `σ`. -/
theorem resPovm_avg_over_input (Dρ : ComplexPureDesign (I → Bool) Sρ)
    (σ : Matrix (I → Bool) (I → Bool) ℝ) (hσ : ∀ i j, σ j i = σ i j)
    (hσtr : σ.trace = 1) (hσsq : (σ * σ).trace = 1) :
    let d := (Fintype.card (I → Bool) : ℝ)
    Dρ.law.expect (fun s =>
      ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).independentPair
        (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s)))).variance (matrixScore σ)) =
      1 / 2 - (d - 2) / (2 * d) * realDiagSq σ - 2 / (d * (d + 1)) := by
  have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd1 : (Fintype.card (I → Bool) : ℝ) + 1 ≠ 0 := by positivity
  let σC : Matrix (I → Bool) (I → Bool) ℂ := complexify σ
  have hσC_herm : σC.IsHermitian := by
    ext i j; simp [σC, complexify, Matrix.conjTranspose_apply, hσ i j]
  have hσC_tr : σC.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, σC, complexify, ← Complex.ofReal_sum]
    rw [show (∑ x : I → Bool, σ x x) = 1 from hσtr, Complex.ofReal_one]
  have hσC_sq : (σC * σC).trace = 1 := by
    have hmul : σC * σC = complexify (σ * σ) := by
      ext i j; simp [σC, complexify, Matrix.mul_apply]
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag_apply, complexify, ← Complex.ofReal_sum]
    rw [show (∑ x : I → Bool, (σ * σ) x x) = 1 from hσsq, Complex.ofReal_one]
  have hσC_T : σCᵀ = σC := by
    ext i j; simp [σC, complexify, hσ i j]
  have hdiag_eq : diagSq σC = realDiagSq σ := by
    simp [diagSq, realDiagSq, σC, complexify]
  have hre_trace (s : Sρ) :
      (RealStateReduction.realPart (Dρ.state s) * σ).trace = (Dρ.state s * σC).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, RealStateReduction.realPart, σC,
      complexify, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hsplit (s : Sρ) :
      ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).independentPair
        (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s)))).variance (matrixScore σ) =
        (equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).expect
              (fun seed => (QuadraticMatrix.quad σ (phaseBits seed) / 2) ^ 2) -
          ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s))).expect
              (fun seed => QuadraticMatrix.quad σ (phaseBits seed) / 2)) ^ 2 +
        (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).variance (fun x => σ x x) := by
    rw [matrixScore, paired_score_variance, FinDist.variance_eq_expect_sq_sub]
  have hmean_eq (s : Sρ) :
      (equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).expect
          (fun seed => QuadraticMatrix.quad σ (phaseBits seed) / 2) =
        1 / 2 + ((Dρ.state s * σC).trace.re - ∑ x : I → Bool, (Dρ.state s x x).re * (σC x x).re) := by
    have hm := matrix_score_mean (realPart (Dρ.state s)) σ
      (real_part_psd _ (Dρ.state_psd s)) (real_part_trace _ (Dρ.state_trace s)) hσ
    rw [matrixScore, paired_score_mean, hσtr, hre_trace s] at hm
    have hd_exp : (diagLaw (RealStateReduction.realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
        (real_part_trace _ (Dρ.state_trace s))).expect (fun x => σ x x) =
        ∑ x : I → Bool, (Dρ.state s x x).re * (σC x x).re := by
      simp [FinDist.expect, diagLaw, RealStateReduction.realPart, σC, complexify]
    rw [hd_exp] at hm
    linarith
  have hsq_avg :
      Dρ.law.expect (fun s =>
        (equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).expect
          (fun seed => (QuadraticMatrix.quad σ (phaseBits seed) / 2) ^ 2)) =
        (3 - 2 * realDiagSq σ) / 4 := by
    have hC :
        ((Dρ.law.expect (fun s =>
          (equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).expect
            (fun seed => (QuadraticMatrix.quad σ (phaseBits seed) / 2) ^ 2)) : ℝ) : ℂ) =
        (((3 - 2 * realDiagSq σ) / 4 : ℝ) : ℂ) := by
      rw [FinDist.expect]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hsub (s : Sρ) :
          ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s))).expect
              (fun seed => (QuadraticMatrix.quad σ (phaseBits seed) / 2) ^ 2) : ℂ) =
            (1 / 4 : ℂ) *
              (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) - (2 : ℂ) • opC3 (I → Bool) +
                opC4 (I → Bool) + opC5 (I → Bool)) *
                tensor3 (Dρ.state s) σC σC).trace :=
        real_eq_second_moment_trace (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s) σ
      simp_rw [hsub]
      have hlin :
          (∑ s : Sρ, (Dρ.law.prob s : ℂ) *
              ((1 / 4 : ℂ) *
                (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) -
                    (2 : ℂ) • opC3 (I → Bool) + opC4 (I → Bool) + opC5 (I → Bool)) *
                  tensor3 (Dρ.state s) σC σC).trace)) =
            (1 / 4 : ℂ) *
              (((16 : ℂ) • opC1 (I → Bool) - (2 : ℂ) • opC2 (I → Bool) -
                  (2 : ℂ) • opC3 (I → Bool) + opC4 (I → Bool) + opC5 (I → Bool)) *
                tensor3 (∑ s : Sρ, (Dρ.law.prob s : ℂ) • Dρ.state s) σC σC).trace := by
        have hten :
            tensor3 (∑ s : Sρ, (Dρ.law.prob s : ℂ) • Dρ.state s) σC σC =
              ∑ s : Sρ, (Dρ.law.prob s : ℂ) • tensor3 (Dρ.state s) σC σC := by
          ext x y
          simp only [tensor3, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hten, Matrix.mul_sum, trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul]; ring
      rw [hlin, complex_design_avg_matrix, real_third_moment_maxmixed, hσC_T, hσC_tr, hσC_sq]
      have hdsq : (∑ x : I → Bool, σC x x ^ 2) = (realDiagSq σ : ℂ) := by
        simp [realDiagSq, σC, complexify]
      rw [hdsq]
      push_cast; ring
    exact Complex.ofReal_injective hC
  have hmean_sq_avg :
      Dρ.law.expect (fun s =>
        ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).expect
          (fun seed => QuadraticMatrix.quad σ (phaseBits seed) / 2)) ^ 2) =
        1 / 4 + (1 - realDiagSq σ) /
          ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) := by
    have hC :
        ((Dρ.law.expect (fun s =>
          ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).expect
            (fun seed => QuadraticMatrix.quad σ (phaseBits seed) / 2)) ^ 2) : ℝ) : ℂ) =
        ((1 / 4 + (1 - realDiagSq σ) /
          ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) : ℝ) : ℂ) := by
      simp_rw [hmean_eq]
      have hcast :
          ((Dρ.law.expect (fun s =>
            (1 / 2 + ((Dρ.state s * σC).trace.re -
              ∑ x : I → Bool, (Dρ.state s x x).re * (σC x x).re)) ^ 2) : ℝ) : ℂ) =
          ∑ s : Sρ, (Dρ.law.prob s : ℂ) *
            ((1 / 2 : ℂ) + ((Dρ.state s * σC).trace -
              ∑ x : I → Bool, Dρ.state s x x * σC x x)) ^ 2 := by
        simp only [FinDist.expect, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 2
        rw [← hermitian_mul_trace_eq_re (Dρ.state s) σC (Dρ.state_hermitian s) hσC_herm]
        congr 2
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hermitian_diag_eq_re' (Dρ.state s) (Dρ.state_hermitian s) x,
          ← hermitian_diag_eq_re' σC hσC_herm x]
      rw [hcast]
      have hexp :
          (∑ s : Sρ, (Dρ.law.prob s : ℂ) *
              ((1 / 2 : ℂ) + ((Dρ.state s * σC).trace -
                ∑ x : I → Bool, Dρ.state s x x * σC x x)) ^ 2) =
            (1 / 4 : ℂ) * (∑ s : Sρ, (Dρ.law.prob s : ℂ)) +
              ((∑ s : Sρ, (Dρ.law.prob s : ℂ) * (Dρ.state s * σC).trace) -
                (∑ s : Sρ, (Dρ.law.prob s : ℂ) * ∑ x : I → Bool, Dρ.state s x x * σC x x)) +
              (∑ s : Sρ, (Dρ.law.prob s : ℂ) *
                ((Dρ.state s * σC).trace - ∑ x : I → Bool, Dρ.state s x x * σC x x) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hexp]
      have hprob1 : (∑ s : Sρ, (Dρ.law.prob s : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, Dρ.law.sum_one, Complex.ofReal_one]
      have hlin_diag :
          (∑ s : Sρ, (Dρ.law.prob s : ℂ) * ∑ x : I → Bool, Dρ.state s x x * σC x x) =
            (Fintype.card (I → Bool) : ℂ)⁻¹ * σC.trace := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        have hfm := Dρ.first_moment x x
        simp only [ite_true] at hfm
        rw [show (∑ s : Sρ, (Dρ.law.prob s : ℂ) * Dρ.state s x x) = (Fintype.card (I → Bool) : ℂ)⁻¹
          from hfm]
      rw [hprob1, mul_one, complex_design_trace_expect Dρ σC, hlin_diag, sub_self, add_zero,
        complex_design_offdiag_sq_expect Dρ σC, hσC_sq]
      have hdsq : (∑ x : I → Bool, σC x x ^ 2) = (realDiagSq σ : ℂ) := by
        simp [realDiagSq, σC, complexify]
      rw [hdsq]
      push_cast; ring
    exact Complex.ofReal_injective hC
  have hcomp :
      Dρ.law.expect (fun s =>
        (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).variance (fun x => σ x x)) =
      ((Fintype.card (I → Bool) : ℝ) * realDiagSq σ - 1) /
        ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) := by
    have h := comp_variance_avg_over_input Dρ σC hσC_herm hσC_tr
    rw [hdiag_eq] at h
    simpa [σC, complexify] using h
  have hcombine :
      Dρ.law.expect (fun s =>
        ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).independentPair
          (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s)))).variance (matrixScore σ)) =
      Dρ.law.expect (fun s =>
        (equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).expect
          (fun seed => (QuadraticMatrix.quad σ (phaseBits seed) / 2) ^ 2)) -
      Dρ.law.expect (fun s =>
        ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).expect
          (fun seed => QuadraticMatrix.quad σ (phaseBits seed) / 2)) ^ 2) +
      Dρ.law.expect (fun s =>
        (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
          (real_part_trace _ (Dρ.state_trace s))).variance (fun x => σ x x)) := by
    simp_rw [hsplit]
    simp only [FinDist.expect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcombine, hsq_avg, hmean_sq_avg, hcomp]
  field_simp [hd, hd1]
  ring

/-- Appendix E.3, Eq. (E56): single-state variance formula for randomized-Clifford classical
shadows (Ref. [9] Eq. (S43)) on input state `ρ` and target state `σ`. -/
def cliffordVariance {J : Type} [Fintype J] [DecidableEq J] (ρ σ : Matrix J J ℂ) : ℝ :=
  let d : ℝ := Fintype.card J
  let σ₀ : Matrix J J ℂ := σ - ((d⁻¹ : ℝ) : ℂ) • (1 : Matrix J J ℂ)
  (d + 1) / (d + 2) * (ρ.trace.re * (σ₀ * σ₀).trace.re + 2 * (ρ * (σ₀ * σ₀)).trace.re) -
    (ρ * σ₀).trace.re ^ 2

/-- Appendix E.3, Eq. (E57): averaging the randomized-Clifford variance over a complex
pure-state 2-design input yields `(d - 1)(d + 2) / (d(d + 1))`, independently of the
pure target state `σ`. -/
theorem clifford_avg_over_input {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (Dρ : ComplexPureDesign J Sρ) (σ : Matrix J J ℂ)
    (hσ : σ.IsHermitian) (hσtr : σ.trace = 1) (hσsq : (σ * σ).trace = 1) :
    let d := (Fintype.card J : ℝ)
    Dρ.law.expect (fun s => cliffordVariance (Dρ.state s) σ) =
      (d - 1) * (d + 2) / (d * (d + 1)) := by
  have hd : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  have hd1 : (Fintype.card J : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (Fintype.card J : ℝ) + 2 ≠ 0 := by positivity
  have hdC : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J)
  let σ₀ : Matrix J J ℂ := σ - (((Fintype.card J : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix J J ℂ)
  have hσ₀_herm : σ₀.IsHermitian := by
    apply hσ.sub
    exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hσ₀_sq_herm : (σ₀ * σ₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, show σ₀ᴴ = σ₀ from hσ₀_herm]
  have hσ₀_tr : σ₀.trace = 0 := by
    simp only [σ₀, trace_sub, trace_smul, trace_one, smul_eq_mul, hσtr, Complex.ofReal_inv,
      Complex.ofReal_natCast, inv_mul_cancel₀ hdC, sub_self]
  have hσ₀_sq_tr : (σ₀ * σ₀).trace = (((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) : ℝ) := by
    have hmul : σ₀ * σ₀ = σ * σ - (2 * ((Fintype.card J : ℝ)⁻¹ : ℂ)) • σ +
        (((Fintype.card J : ℝ)⁻¹ : ℂ) ^ 2) • (1 : Matrix J J ℂ) := by
      simp only [σ₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    rw [hmul, trace_add, trace_sub, trace_smul, trace_smul, hσsq, hσtr, trace_one, smul_eq_mul,
      smul_eq_mul]
    push_cast
    field_simp [hdC]
    ring
  have hσ₀_sq_re : (σ₀ * σ₀).trace.re = ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) := by
    rw [hσ₀_sq_tr, Complex.ofReal_re]
  have hlin :
      Dρ.law.expect (fun s => (Dρ.state s * (σ₀ * σ₀)).trace.re) =
        ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) ^ 2 := by
    have hC :
        ((Dρ.law.expect (fun s => (Dρ.state s * (σ₀ * σ₀)).trace.re) : ℝ) : ℂ) =
          ((((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp only [FinDist.expect, Complex.ofReal_sum, Complex.ofReal_mul]
      have hre (s : Sρ) :
          (((Dρ.state s * (σ₀ * σ₀)).trace.re : ℝ) : ℂ) = (Dρ.state s * (σ₀ * σ₀)).trace :=
        (hermitian_mul_trace_eq_re (Dρ.state s) (σ₀ * σ₀) (Dρ.state_hermitian s) hσ₀_sq_herm).symm
      simp_rw [hre]
      rw [complex_design_trace_expect Dρ (σ₀ * σ₀), hσ₀_sq_tr]
      push_cast; field_simp [hdC]
    exact Complex.ofReal_injective hC
  have hquad :
      Dρ.law.expect (fun s => (Dρ.state s * σ₀).trace.re ^ 2) =
        ((Fintype.card J : ℝ) - 1) / ((Fintype.card J : ℝ) ^ 2 * ((Fintype.card J : ℝ) + 1)) := by
    have hC :
        ((Dρ.law.expect (fun s => (Dρ.state s * σ₀).trace.re ^ 2) : ℝ) : ℂ) =
          ((((Fintype.card J : ℝ) - 1) /
            ((Fintype.card J : ℝ) ^ 2 * ((Fintype.card J : ℝ) + 1)) : ℝ) : ℂ) := by
      simp only [FinDist.expect, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      have hre (s : Sρ) : (((Dρ.state s * σ₀).trace.re : ℝ) : ℂ) = (Dρ.state s * σ₀).trace :=
        (hermitian_mul_trace_eq_re (Dρ.state s) σ₀ (Dρ.state_hermitian s) hσ₀_herm).symm
      simp_rw [hre]
      rw [complex_design_trace_sq_expect Dρ σ₀, hσ₀_tr, hσ₀_sq_tr]
      push_cast; field_simp [hdC]; ring
    exact Complex.ofReal_injective hC
  have hexpand :
      Dρ.law.expect (fun s => cliffordVariance (Dρ.state s) σ) =
        ((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) *
          ((σ₀ * σ₀).trace.re + 2 * Dρ.law.expect (fun s => (Dρ.state s * (σ₀ * σ₀)).trace.re)) -
          Dρ.law.expect (fun s => (Dρ.state s * σ₀).trace.re ^ 2) := by
    have hterm (s : Sρ) :
        cliffordVariance (Dρ.state s) σ =
          ((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) * (σ₀ * σ₀).trace.re +
            ((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) *
              (2 * (Dρ.state s * (σ₀ * σ₀)).trace.re) -
            (Dρ.state s * σ₀).trace.re ^ 2 := by
      have htr : (Dρ.state s).trace.re = 1 := by rw [Dρ.state_trace s]; simp
      change ((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) *
          ((Dρ.state s).trace.re * (σ₀ * σ₀).trace.re + 2 * (Dρ.state s * (σ₀ * σ₀)).trace.re) -
          (Dρ.state s * σ₀).trace.re ^ 2 = _
      rw [htr, one_mul]; ring
    simp_rw [FinDist.expect, hterm, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hconst :
        (∑ s : Sρ, Dρ.law.prob s *
            (((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) * (σ₀ * σ₀).trace.re)) =
          ((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) * (σ₀ * σ₀).trace.re := by
      rw [← Finset.sum_mul, Dρ.law.sum_one, one_mul]
    have h2 :
        (∑ s : Sρ, Dρ.law.prob s *
            (((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) *
              (2 * (Dρ.state s * (σ₀ * σ₀)).trace.re))) =
          ((Fintype.card J : ℝ) + 1) / ((Fintype.card J : ℝ) + 2) *
            (2 * ∑ s : Sρ, Dρ.law.prob s * (Dρ.state s * (σ₀ * σ₀)).trace.re) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hconst, h2]
  rw [hexpand, hσ₀_sq_re, hlin, hquad]
  field_simp [hd, hd1, hd2]
  ring

end FixedTargetAverages

section JointAverages

/-- Exact closed-form joint pure-state average variance of RESPOVM at Hilbert dimension `d`. -/
def resPovmAvgVar (d : ℝ) : ℝ :=
  1 / 2 - 3 * (d - 2) / (2 * d * (d + 2)) - 2 / (d * (d + 1))

/-- Exact closed-form joint average variance of ESPOVM (complex inputs, real targets) at dimension `d`. -/
def esPovmRealAvgVar (d : ℝ) : ℝ :=
  1 - 3 * (d - 1) / (d * (d + 2)) - 2 / (d * (d + 1))

/-- Exact closed-form joint average variance of ESPOVM (complex inputs and targets) at dimension `d`. -/
def esPovmComplexAvgVar (d : ℝ) : ℝ :=
  (d - 1) / (d + 1)

/-- Exact closed-form joint pure-state average variance of randomized-Clifford shadows at dimension `d`. -/
def cliffordAvgVar (d : ℝ) : ℝ :=
  (d - 1) * (d + 2) / (d * (d + 1))

variable {I Sρ Sσ : Type} [Fintype I] [LinearOrder I] [Fintype Sρ] [Fintype Sσ]

/-- Appendix E.3, Lemma 4(i) (RESPOVM, finite-dimensional exact identity):
averaging the paired RESPOVM variance over a complex 2-design input `ρ` and a real
2-design target `σ` equals `resPovmAvgVar d`. -/
theorem resPovm_joint_average_variance
    (Dρ : ComplexPureDesign (I → Bool) Sρ) (Dσ : RealPureDesign (I → Bool) Sσ) :
    Dσ.law.expect (fun t =>
      Dρ.law.expect (fun s =>
        ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).independentPair
          (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s)))).variance (matrixScore (Dσ.state t)))) =
      resPovmAvgVar (Fintype.card (I → Bool) : ℝ) := by
  have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd1 : (Fintype.card (I → Bool) : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (Fintype.card (I → Bool) : ℝ) + 2 ≠ 0 := by positivity
  have hinner (t : Sσ) :=
    resPovm_avg_over_input Dρ (Dσ.state t) (Dσ.state_symm t) (Dσ.state_trace t) (Dσ.state_sq_trace t)
  simp_rw [hinner]
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hdiag :
      (∑ t : Sσ, Dσ.law.prob t * (((Fintype.card (I → Bool) : ℝ) - 2) /
          (2 * (Fintype.card (I → Bool) : ℝ)) * realDiagSq (Dσ.state t))) =
        ((Fintype.card (I → Bool) : ℝ) - 2) / (2 * (Fintype.card (I → Bool) : ℝ)) *
          (3 / ((Fintype.card (I → Bool) : ℝ) + 2)) := by
    have hre := real_design_diag_purity_expect Dσ
    rw [FinDist.expect] at hre
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by simp only [realDiagSq]; ring
  rw [hdiag, Dσ.law.sum_one, one_mul, one_mul, resPovmAvgVar]
  field_simp [hd, hd1, hd2]

/-- Appendix E.3, Lemma 4(i) (ESPOVM on real targets, finite-dimensional exact identity):
averaging the paired ESPOVM variance over a complex 2-design input `ρ` and a real
2-design target `σ` equals `esPovmRealAvgVar d`. -/
theorem esPovm_real_joint_average_variance
    (Dρ : ComplexPureDesign (I → Bool) Sρ) (Dσ : RealPureDesign (I → Bool) Sσ) :
    Dσ.law.expect (fun t =>
      Dρ.law.expect (fun s =>
        (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance
          (complexScore (complexify (Dσ.state t))))) =
      esPovmRealAvgVar (Fintype.card (I → Bool) : ℝ) := by
  have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd1 : (Fintype.card (I → Bool) : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (Fintype.card (I → Bool) : ℝ) + 2 ≠ 0 := by positivity
  have hinner (t : Sσ) :
      Dρ.law.expect (fun s =>
        (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance
          (complexScore (complexify (Dσ.state t)))) =
        1 - ((Fintype.card (I → Bool) : ℝ) - 1) / (Fintype.card (I → Bool) : ℝ) *
            realDiagSq (Dσ.state t) -
          2 / ((Fintype.card (I → Bool) : ℝ) * ((Fintype.card (I → Bool) : ℝ) + 1)) := by
    have hH : (complexify (Dσ.state t)).IsHermitian := by
      ext i j; simp [complexify, Matrix.conjTranspose_apply, Dσ.state_symm t i j]
    have htr : (complexify (Dσ.state t)).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, complexify, ← Complex.ofReal_sum]
      rw [show (∑ x : I → Bool, Dσ.state t x x) = 1 from Dσ.state_trace t, Complex.ofReal_one]
    have hsq : (complexify (Dσ.state t) * complexify (Dσ.state t)).trace = 1 := by
      have hmul : complexify (Dσ.state t) * complexify (Dσ.state t) =
          complexify (Dσ.state t * Dσ.state t) := by
        ext i j; simp [complexify, Matrix.mul_apply]
      rw [hmul]
      simp only [Matrix.trace, Matrix.diag_apply, complexify, ← Complex.ofReal_sum]
      rw [show (∑ x : I → Bool, (Dσ.state t * Dσ.state t) x x) = 1 from Dσ.state_sq_trace t,
        Complex.ofReal_one]
    have h := esPovm_avg_over_input Dρ (complexify (Dσ.state t)) hH htr hsq
    simpa [diagSq, realDiagSq, complexify] using h
  simp_rw [hinner]
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hdiag :
      (∑ t : Sσ, Dσ.law.prob t * (((Fintype.card (I → Bool) : ℝ) - 1) /
          (Fintype.card (I → Bool) : ℝ) * realDiagSq (Dσ.state t))) =
        ((Fintype.card (I → Bool) : ℝ) - 1) / (Fintype.card (I → Bool) : ℝ) *
          (3 / ((Fintype.card (I → Bool) : ℝ) + 2)) := by
    have hre := real_design_diag_purity_expect Dσ
    rw [FinDist.expect] at hre
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by simp only [realDiagSq]; ring
  rw [hdiag, Dσ.law.sum_one, one_mul, one_mul, esPovmRealAvgVar]
  field_simp [hd, hd1, hd2]

/-- Appendix E.3, Lemma 4(ii) (ESPOVM on complex targets, finite-dimensional exact identity):
averaging the paired ESPOVM variance over complex 2-design inputs `ρ` and targets `σ`
equals `esPovmComplexAvgVar d = (d - 1) / (d + 1)`. -/
theorem esPovm_complex_joint_average_variance
    (Dρ : ComplexPureDesign (I → Bool) Sρ) (Dσ : ComplexPureDesign (I → Bool) Sσ) :
    Dσ.law.expect (fun t =>
      Dρ.law.expect (fun s =>
        (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance
          (complexScore (Dσ.state t)))) =
      esPovmComplexAvgVar (Fintype.card (I → Bool) : ℝ) := by
  have hd : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd1 : (Fintype.card (I → Bool) : ℝ) + 1 ≠ 0 := by positivity
  have hinner (t : Sσ) :=
    esPovm_avg_over_input Dρ (Dσ.state t) (Dσ.state_hermitian t) (Dσ.state_trace t)
      (Dσ.state_sq_trace t)
  simp_rw [hinner]
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hdiag :
      (∑ t : Sσ, Dσ.law.prob t * (((Fintype.card (I → Bool) : ℝ) - 1) /
          (Fintype.card (I → Bool) : ℝ) * diagSq (Dσ.state t))) =
        ((Fintype.card (I → Bool) : ℝ) - 1) / (Fintype.card (I → Bool) : ℝ) *
          (2 / ((Fintype.card (I → Bool) : ℝ) + 1)) := by
    have hre := complex_design_diag_purity_expect Dσ
    rw [FinDist.expect] at hre
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by simp only [diagSq]; ring
  rw [hdiag, Dσ.law.sum_one, one_mul, one_mul, esPovmComplexAvgVar]
  field_simp [hd, hd1]
  ring

/-- Appendix E.3, Eq. (E57): joint average variance of randomized-Clifford shadows over
complex 2-design inputs and targets equals `cliffordAvgVar d = (d - 1)(d + 2) / (d(d + 1))`. -/
theorem clifford_joint_average_variance
    (Dρ : ComplexPureDesign (I → Bool) Sρ) (Dσ : ComplexPureDesign (I → Bool) Sσ) :
    Dσ.law.expect (fun t =>
      Dρ.law.expect (fun s => cliffordVariance (Dρ.state s) (Dσ.state t))) =
      cliffordAvgVar (Fintype.card (I → Bool) : ℝ) := by
  have hinner (t : Sσ) :=
    clifford_avg_over_input Dρ (Dσ.state t) (Dσ.state_hermitian t) (Dσ.state_trace t)
      (Dσ.state_sq_trace t)
  simp_rw [hinner]
  rw [FinDist.expect, ← Finset.sum_mul, Dσ.law.sum_one, one_mul, cliffordAvgVar]

/-- Appendix E.3, averaged MSE of RESPOVM over `k` paired trials (`N = 2k` state copies):
`E_{ρ,σ}[MSE_k] = 2 * resPovmAvgVar d / (2k)`. -/
theorem resPovm_joint_average_mse
    (Dρ : ComplexPureDesign (I → Bool) Sρ) (Dσ : RealPureDesign (I → Bool) Sσ)
    {k : ℕ} (hk : 0 < k) :
    Dσ.law.expect (fun t =>
      Dρ.law.expect (fun s =>
        pairedSampleMSE
          ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s))).independentPair
            (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s))))
          (matrixScore (Dσ.state t))
          ((Dρ.state s * complexify (Dσ.state t)).trace.re) k)) =
      2 * resPovmAvgVar (Fintype.card (I → Bool) : ℝ) / (2 * (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmse (t : Sσ) (s : Sρ) :
      pairedSampleMSE
        ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).independentPair
          (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))))
        (matrixScore (Dσ.state t))
        ((Dρ.state s * complexify (Dσ.state t)).trace.re) k =
      ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).independentPair
          (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s)))).variance (matrixScore (Dσ.state t)) /
        (k : ℝ) := by
    have hmean :
        ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s))).independentPair
          (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
            (real_part_trace _ (Dρ.state_trace s)))).expect (matrixScore (Dσ.state t)) =
          (Dρ.state s * complexify (Dσ.state t)).trace.re := by
      rw [matrix_score_mean _ _ _ _ (Dσ.state_symm t)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, RealStateReduction.realPart,
        complexify, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    exact sample_mean_mse_eq_variance _ _ hk hmean
  simp_rw [hmse]
  have hpull :
      Dσ.law.expect (fun t =>
        Dρ.law.expect (fun s =>
          ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s))).independentPair
            (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s)))).variance (matrixScore (Dσ.state t)) /
            (k : ℝ))) =
      Dσ.law.expect (fun t =>
        Dρ.law.expect (fun s =>
          ((equatLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s))).independentPair
            (diagLaw (realPart (Dρ.state s)) (real_part_psd _ (Dρ.state_psd s))
              (real_part_trace _ (Dρ.state_trace s)))).variance (matrixScore (Dσ.state t)))) /
        (k : ℝ) := by
    simp only [FinDist.expect, ← mul_div_assoc, ← Finset.sum_div]
  rw [hpull, resPovm_joint_average_variance]
  field_simp [hk_ne]

/-- Appendix E.3, averaged MSE of ESPOVM over `k` paired trials (`N = 2k` state copies):
`E_{ρ,σ}[MSE_k] = 2 * esPovmComplexAvgVar d / (2k)`. -/
theorem esPovm_complex_joint_average_mse
    (Dρ : ComplexPureDesign (I → Bool) Sρ) (Dσ : ComplexPureDesign (I → Bool) Sσ)
    {k : ℕ} (hk : 0 < k) :
    Dσ.law.expect (fun t =>
      Dρ.law.expect (fun s =>
        pairedSampleMSE
          (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s))
          (complexScore (Dσ.state t))
          ((Dρ.state s * Dσ.state t).trace.re) k)) =
      2 * esPovmComplexAvgVar (Fintype.card (I → Bool) : ℝ) / (2 * (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmse (t : Sσ) (s : Sρ) :
      pairedSampleMSE
        (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s))
        (complexScore (Dσ.state t))
        ((Dρ.state s * Dσ.state t).trace.re) k =
      (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance
          (complexScore (Dσ.state t)) / (k : ℝ) :=
    (complex_sample_mean_mse (Dρ.state s) (Dσ.state t) (Dρ.state_psd s) (Dρ.state_trace s)
      (Dσ.state_hermitian t) hk).2.2
  simp_rw [hmse]
  have hpull :
      Dσ.law.expect (fun t =>
        Dρ.law.expect (fun s =>
          (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance
            (complexScore (Dσ.state t)) / (k : ℝ))) =
      Dσ.law.expect (fun t =>
        Dρ.law.expect (fun s =>
          (complexPair (Dρ.state s) (Dρ.state_psd s) (Dρ.state_trace s)).variance
            (complexScore (Dσ.state t)))) / (k : ℝ) := by
    simp only [FinDist.expect, ← mul_div_assoc, ← Finset.sum_div]
  rw [hpull, esPovm_complex_joint_average_variance]
  field_simp [hk_ne]

end JointAverages

section AsymptoticLimits

private theorem tendsto_inv_two_pow :
    Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Appendix E.3, Lemma 4(i) (RESPOVM, Eq. (E51)): as the qubit count `n → ∞` (`d = 2ⁿ`),
the joint pure-state average variance of RESPOVM converges to `1 / 2`. -/
theorem lemma4_resPovm_tendsto :
    Tendsto (fun n : ℕ => resPovmAvgVar ((2 : ℝ) ^ n)) atTop (nhds (1 / 2)) := by
  let t : ℕ → ℝ := fun n => ((2 : ℝ)⁻¹) ^ n
  have hrew : (fun n : ℕ => resPovmAvgVar ((2 : ℝ) ^ n)) =
      fun n => 1 / 2 - 3 * (1 - 2 * t n) * t n / (2 * (1 + 2 * t n)) -
        2 * t n ^ 2 / (1 + t n) := by
    funext n
    have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hd1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
    have hd2 : (2 : ℝ) ^ n + 2 ≠ 0 := by positivity
    have ht1 : 1 + t n ≠ 0 := by positivity
    have ht2 : 1 + 2 * t n ≠ 0 := by positivity
    have hdt : t n = ((2 : ℝ) ^ n)⁻¹ := by simp [t, inv_pow]
    rw [resPovmAvgVar, hdt]
    field_simp [hd, hd1, hd2, ht1, ht2]
  rw [hrew]
  have ht : Tendsto t atTop (nhds 0) := tendsto_inv_two_pow
  have hnum1 : Tendsto (fun n => 3 * (1 - 2 * t n) * t n) atTop (nhds 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 2)).const_mul 3).mul ht
    convert h using 1; norm_num
  have hden1 : Tendsto (fun n => 2 * (1 + 2 * t n)) atTop (nhds 2) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (ht.const_mul 2)).const_mul 2
    convert h using 1; norm_num
  have hterm1 : Tendsto (fun n => 3 * (1 - 2 * t n) * t n / (2 * (1 + 2 * t n))) atTop (nhds 0) := by
    convert hnum1.div hden1 (by norm_num) using 1; norm_num
  have hnum2 : Tendsto (fun n => 2 * t n ^ 2) atTop (nhds 0) := by
    convert (ht.pow 2).const_mul 2 using 1; norm_num
  have hden2 : Tendsto (fun n => 1 + t n) atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add ht using 1; norm_num
  have hterm2 : Tendsto (fun n => 2 * t n ^ 2 / (1 + t n)) atTop (nhds 0) := by
    convert hnum2.div hden2 (by norm_num) using 1; norm_num
  convert ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hterm1).sub hterm2 using 1
  norm_num

/-- Appendix E.3, Lemma 4(i) (ESPOVM on real targets): as `n → ∞`, the joint pure-state
average variance of ESPOVM converges to `1`. -/
theorem lemma4_esPovm_real_tendsto :
    Tendsto (fun n : ℕ => esPovmRealAvgVar ((2 : ℝ) ^ n)) atTop (nhds 1) := by
  let t : ℕ → ℝ := fun n => ((2 : ℝ)⁻¹) ^ n
  have hrew : (fun n : ℕ => esPovmRealAvgVar ((2 : ℝ) ^ n)) =
      fun n => 1 - 3 * (1 - t n) * t n / (1 + 2 * t n) - 2 * t n ^ 2 / (1 + t n) := by
    funext n
    have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hd1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
    have hd2 : (2 : ℝ) ^ n + 2 ≠ 0 := by positivity
    have ht1 : 1 + t n ≠ 0 := by positivity
    have ht2 : 1 + 2 * t n ≠ 0 := by positivity
    have hdt : t n = ((2 : ℝ) ^ n)⁻¹ := by simp [t, inv_pow]
    rw [esPovmRealAvgVar, hdt]
    field_simp [hd, hd1, hd2, ht1, ht2]
  rw [hrew]
  have ht : Tendsto t atTop (nhds 0) := tendsto_inv_two_pow
  have hnum1 : Tendsto (fun n => 3 * (1 - t n) * t n) atTop (nhds 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul 3).mul ht
    convert h using 1; norm_num
  have hden1 : Tendsto (fun n => 1 + 2 * t n) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (ht.const_mul 2)
    convert h using 1; norm_num
  have hterm1 : Tendsto (fun n => 3 * (1 - t n) * t n / (1 + 2 * t n)) atTop (nhds 0) := by
    convert hnum1.div hden1 (by norm_num) using 1; norm_num
  have hnum2 : Tendsto (fun n => 2 * t n ^ 2) atTop (nhds 0) := by
    convert (ht.pow 2).const_mul 2 using 1; norm_num
  have hden2 : Tendsto (fun n => 1 + t n) atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add ht using 1; norm_num
  have hterm2 : Tendsto (fun n => 2 * t n ^ 2 / (1 + t n)) atTop (nhds 0) := by
    convert hnum2.div hden2 (by norm_num) using 1; norm_num
  convert ((tendsto_const_nhds (x := (1 : ℝ))).sub hterm1).sub hterm2 using 1
  norm_num

/-- Appendix E.3, Lemma 4(ii) (ESPOVM on complex targets): as `n → ∞`, the joint pure-state
average variance `(2ⁿ - 1) / (2ⁿ + 1)` converges to `1`. -/
theorem lemma4_esPovm_complex_tendsto :
    Tendsto (fun n : ℕ => esPovmComplexAvgVar ((2 : ℝ) ^ n)) atTop (nhds 1) := by
  let t : ℕ → ℝ := fun n => ((2 : ℝ)⁻¹) ^ n
  have hrew : (fun n : ℕ => esPovmComplexAvgVar ((2 : ℝ) ^ n)) =
      fun n => (1 - t n) / (1 + t n) := by
    funext n
    have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hd1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
    have ht1 : 1 + t n ≠ 0 := by positivity
    have hdt : t n = ((2 : ℝ) ^ n)⁻¹ := by simp [t, inv_pow]
    rw [esPovmComplexAvgVar, hdt]
    field_simp [hd, hd1, ht1]
  rw [hrew]
  have ht : Tendsto t atTop (nhds 0) := tendsto_inv_two_pow
  have hnum : Tendsto (fun n => 1 - t n) atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub ht using 1; norm_num
  have hden : Tendsto (fun n => 1 + t n) atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add ht using 1; norm_num
  convert hnum.div hden (by norm_num) using 1
  norm_num

/-- Appendix E.3, Eq. (E57) (randomized-Clifford baseline): as `n → ∞`, the joint
pure-state average variance converges to `1`. -/
theorem lemma4_clifford_tendsto :
    Tendsto (fun n : ℕ => cliffordAvgVar ((2 : ℝ) ^ n)) atTop (nhds 1) := by
  let t : ℕ → ℝ := fun n => ((2 : ℝ)⁻¹) ^ n
  have hrew : (fun n : ℕ => cliffordAvgVar ((2 : ℝ) ^ n)) =
      fun n => (1 - t n) * (1 + 2 * t n) / (1 + t n) := by
    funext n
    have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hd1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
    have ht1 : 1 + t n ≠ 0 := by positivity
    have hdt : t n = ((2 : ℝ) ^ n)⁻¹ := by simp [t, inv_pow]
    rw [cliffordAvgVar, hdt]
    field_simp [hd, hd1, ht1]
  rw [hrew]
  have ht : Tendsto t atTop (nhds 0) := tendsto_inv_two_pow
  have hnum : Tendsto (fun n => (1 - t n) * (1 + 2 * t n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n => 1 - t n) atTop (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub ht using 1; norm_num
    have h2 : Tendsto (fun n => 1 + 2 * t n) atTop (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).add (ht.const_mul 2) using 1; norm_num
    convert h1.mul h2 using 1; norm_num
  have hden : Tendsto (fun n => 1 + t n) atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add ht using 1; norm_num
  convert hnum.div hden (by norm_num) using 1
  norm_num

/-- Appendix E.3, Lemma 4 comparative statement: asymptotically as `n → ∞`, the RESPOVM
average variance is exactly half that of both ESPOVM and randomized-Clifford shadows. -/
theorem lemma4_resPovm_half_ratio :
    Tendsto (fun n : ℕ => resPovmAvgVar ((2 : ℝ) ^ n) / esPovmRealAvgVar ((2 : ℝ) ^ n))
      atTop (nhds (1 / 2)) ∧
    Tendsto (fun n : ℕ => resPovmAvgVar ((2 : ℝ) ^ n) / cliffordAvgVar ((2 : ℝ) ^ n))
      atTop (nhds (1 / 2)) :=
  ⟨by convert lemma4_resPovm_tendsto.div lemma4_esPovm_real_tendsto (by norm_num) using 1; norm_num,
   by convert lemma4_resPovm_tendsto.div lemma4_clifford_tendsto (by norm_num) using 1; norm_num⟩

/-- Strict finite-size inequalities for every qubit count `n ≥ 1` (`d = 2ⁿ ≥ 2`):
`resPovmAvgVar d < 1/2`, `esPovmComplexAvgVar d < 1`, and `resPovmAvgVar d < cliffordAvgVar d`. -/
theorem lemma4_finite_ordering {n : ℕ} (hn : 1 ≤ n) :
    resPovmAvgVar ((2 : ℝ) ^ n) < 1 / 2 ∧
    esPovmComplexAvgVar ((2 : ℝ) ^ n) < 1 ∧
    resPovmAvgVar ((2 : ℝ) ^ n) < cliffordAvgVar ((2 : ℝ) ^ n) := by
  have hd2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    simpa using this
  have hd_pos : 0 < (2 : ℝ) ^ n := by linarith
  have hd1_pos : 0 < (2 : ℝ) ^ n + 1 := by linarith
  have hd2_pos : 0 < (2 : ℝ) ^ n + 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [resPovmAvgVar]
    have h1 : 0 ≤ 3 * ((2 : ℝ) ^ n - 2) / (2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 2)) := by
      apply div_nonneg <;> nlinarith
    have h2 : 0 < 2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
      apply div_pos <;> nlinarith
    linarith
  · rw [esPovmComplexAvgVar, div_lt_one hd1_pos]
    linarith
  · have hcliff : (2 : ℝ) / 3 ≤ cliffordAvgVar ((2 : ℝ) ^ n) := by
      rw [cliffordAvgVar, le_div_iff₀ (mul_pos hd_pos hd1_pos)]
      nlinarith
    have hres : resPovmAvgVar ((2 : ℝ) ^ n) < 1 / 2 := by
      rw [resPovmAvgVar]
      have h1 : 0 ≤ 3 * ((2 : ℝ) ^ n - 2) / (2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 2)) := by
        apply div_nonneg <;> nlinarith
      have h2 : 0 < 2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
        apply div_pos <;> nlinarith
      linarith
    linarith

/-- Theorem 2(ii)–(iii) and Appendix E.3 MSE asymptotic constants:
with two state copies per paired trial and the median-of-means prefactor `68`,
the ESPOVM copy prefactor converges to `136` (Thm. 2(ii)), the RESPOVM copy prefactor
converges to `68` (Thm. 2(iii)), and the scaled average MSE constants `2 * Var_avg`
converge to `2` (ESPOVM) and `1` (RESPOVM, Fig. 2(a–c)). -/
theorem theorem2_ii_iii_asymptotics :
    Tendsto (fun n : ℕ => 2 * 68 * esPovmComplexAvgVar ((2 : ℝ) ^ n)) atTop (nhds 136) ∧
    Tendsto (fun n : ℕ => 2 * 68 * esPovmRealAvgVar ((2 : ℝ) ^ n)) atTop (nhds 136) ∧
    Tendsto (fun n : ℕ => 2 * 68 * resPovmAvgVar ((2 : ℝ) ^ n)) atTop (nhds 68) ∧
    Tendsto (fun n : ℕ => 2 * esPovmComplexAvgVar ((2 : ℝ) ^ n)) atTop (nhds 2) ∧
    Tendsto (fun n : ℕ => 2 * resPovmAvgVar ((2 : ℝ) ^ n)) atTop (nhds 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert lemma4_esPovm_complex_tendsto.const_mul (2 * 68 : ℝ) using 1; norm_num
  · convert lemma4_esPovm_real_tendsto.const_mul (2 * 68 : ℝ) using 1; norm_num
  · convert lemma4_resPovm_tendsto.const_mul (2 * 68 : ℝ) using 1; norm_num
  · convert lemma4_esPovm_complex_tendsto.const_mul (2 : ℝ) using 1; norm_num
  · convert lemma4_resPovm_tendsto.const_mul (2 : ℝ) using 1; norm_num

end AsymptoticLimits

end QatlibClassicalShadows.Papers.EquatStabSh25.PureStateAverage
