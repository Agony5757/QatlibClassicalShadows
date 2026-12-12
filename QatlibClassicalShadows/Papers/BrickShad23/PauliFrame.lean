module

public import QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pauli basis, right-Pauli-invariant frames, unitary 2-designs, and local Clifford shadows

Formalizes §§2.1–2.2 (Eqs. (1)–(7)) and Appendix A / A.1 (Lemma 6 Eqs. (41)–(48)) of
[BrickShad23]:
1. The `n`-qubit Pauli basis `W(v)` (`v : Fin n → Bool × Bool`), its Hilbert–Schmidt
   orthonormality, completeness, and symplectic conjugation characters.
2. The shadow measurement frame superoperator `S(ρ)` (Eq. (5)), right-Pauli invariance
   implying Pauli-basis diagonalization `(u | S | v) = 0` (`u ≠ v`), nonnegativity of
   diagonal eigenvalues, and unbiasedness of the canonical dual / inverse-frame Pauli
   estimator `f_{W(v)}(i, U) = (v | S | v)⁻¹ (W(v) | E_{i,U})` (Eqs. (6)–(7)).
3. The general finite unitary 2-design moment formula (Eqs. (41)–(44)), its implication of
   Lemma 6 Eqs. (42)–(43) and `LocalTwirl.SwapRange` on two qubits.
4. An explicit 24-element single-qubit Clifford group proved to be an exact unitary 2-design,
   yielding the Appendix A.1 local-Clifford frame `(u | S_LC | v) = δ_{u,v} · 3^{-|supp_LC(v)|}`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder
open Finset Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl

namespace QatlibClassicalShadows.Papers.BrickShad23.PauliFrame

/-! ## Section 1: Single-qubit and n-qubit Pauli operators (Eqs. (1)–(4)) -/

/-- Single-qubit Pauli label `(z, x) ∈ F₂²`: `(0,0)↦I`, `(0,1)↦X`, `(1,0)↦Z`, `(1,1)↦Y`. -/
abbrev Pauli1 := Bool × Bool

/-- `n`-qubit Pauli label `v ∈ (F₂²)ⁿ`. -/
abbrev PauliWord (n : ℕ) := Fin n → Pauli1

/-- `n`-qubit computational basis bitstring `x ∈ (Fin 2)ⁿ`. -/
abbrev QubitWord (n : ℕ) := Fin n → Fin 2

/-- Zero (identity) single-qubit Pauli label. -/
def pauliId1 : Pauli1 := (false, false)

/-- Zero (identity) `n`-qubit Pauli word. -/
def pauliId (n : ℕ) : PauliWord n := fun _ => pauliId1

/-- Single-qubit Pauli matrix `W(z, x)` (Eq. (2)). -/
def pauli1 : Pauli1 → Matrix (Fin 2) (Fin 2) ℂ
  | (false, false) => !![1, 0; 0, 1]
  | (false, true)  => !![0, 1; 1, 0]
  | (true, false)  => !![1, 0; 0, -1]
  | (true, true)   => !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit binary symplectic inner product `[a, v] = a_z v_x ⊕ a_x v_z`. -/
def symp1 (a v : Pauli1) : Bool := xor (a.1 && v.2) (a.2 && v.1)

/-- Sign `(-1)^b : ℂ`. -/
def pSign (b : Bool) : ℂ := if b then -1 else 1

theorem pauli1_hermitian (v : Pauli1) : (pauli1 v)ᴴ = pauli1 v := by
  rcases v with ⟨z, x⟩
  cases z <;> cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.conjTranspose_apply]

theorem pauli1_sq (v : Pauli1) : pauli1 v * pauli1 v = 1 := by
  rcases v with ⟨z, x⟩
  cases z <;> cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli1_unitary (v : Pauli1) : (pauli1 v)ᴴ * pauli1 v = 1 := by
  rw [pauli1_hermitian, pauli1_sq]

theorem pauli1_trace (v : Pauli1) :
    (pauli1 v).trace = if v = pauliId1 then (2 : ℂ) else 0 := by
  rcases v with ⟨z, x⟩
  cases z <;> cases x <;>
    norm_num [pauli1, pauliId1, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem pauli1_hilbertSchmidt (u v : Pauli1) :
    ((pauli1 u)ᴴ * pauli1 v).trace = if u = v then (2 : ℂ) else 0 := by
  rcases u with ⟨z1, x1⟩; rcases v with ⟨z2, x2⟩
  cases z1 <;> cases x1 <;> cases z2 <;> cases x2 <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;> norm_num

theorem pauli1_conj (a v : Pauli1) :
    pauli1 a * pauli1 v * (pauli1 a)ᴴ = pSign (symp1 a v) • pauli1 v := by
  rcases a with ⟨za, xa⟩; rcases v with ⟨zv, xv⟩
  cases za <;> cases xa <;> cases zv <;> cases xv <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, symp1, pSign, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]

theorem pauli1_completeness (a b x y : Fin 2) :
    ∑ v : Pauli1, star (pauli1 v x y) * pauli1 v a b =
      if a = x ∧ b = y then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [Fintype.sum_prod_type, pauli1] <;> norm_num

theorem pauli1_exists_anticomm {u v : Pauli1} (h : u ≠ v) :
    ∃ a : Pauli1, pSign (symp1 a u) * pSign (symp1 a v) = -1 := by
  refine ⟨if u.2 ≠ v.2 then (true, false) else (false, true), ?_⟩
  rcases u with ⟨zu, xu⟩; rcases v with ⟨zv, xv⟩
  cases zu <;> cases xu <;> cases zv <;> cases xv <;>
    simp_all [symp1, pSign]

/-- `n`-qubit Pauli operator `W(v) = W(v₁) ⊗ ⋯ ⊗ W(vₙ)` (Eq. (3)). -/
def pauliOp {n : ℕ} (v : PauliWord n) : Matrix (QubitWord n) (QubitWord n) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, pauli1 (v i) (x i) (y i)

/-- Support of `v` in the local-Clifford sense: `supp_LC(v) = {i | v_i ≠ (0,0)}`. -/
def pauliSupport {n : ℕ} (v : PauliWord n) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ pauliId1

/-- Pauli Hamming weight `|supp_LC(v)|`. -/
def pauliWeight {n : ℕ} (v : PauliWord n) : ℕ :=
  (pauliSupport v).card

theorem pauliOp_hermitian {n : ℕ} (v : PauliWord n) : (pauliOp v)ᴴ = pauliOp v := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliOp, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1_hermitian (v i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

private theorem tensor_mul_apply {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : QubitWord n) :
    (Matrix.of (fun r c : QubitWord n => ∏ i, A i (r i) (c i)) *
      Matrix.of (fun r c : QubitWord n => ∏ i, B i (r i) (c i))) x y =
      ∏ i : Fin n, (A i * B i) (x i) (y i) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
      (f := fun (i : Fin n) (k : Fin 2) => A i (x i) k * B i k (y i)))

private theorem tensor_trace {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of (fun r c : QubitWord n => ∏ i, A i (r i) (c i))).trace =
      ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
      (f := fun (i : Fin n) (k : Fin 2) => A i k k))

theorem pauliOp_sq {n : ℕ} (v : PauliWord n) : pauliOp v * pauliOp v = 1 := by
  ext x y
  rw [pauliOp, tensor_mul_apply]
  simp only [pauli1_sq, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem pauliOp_unitary {n : ℕ} (v : PauliWord n) : (pauliOp v)ᴴ * pauliOp v = 1 := by
  rw [pauliOp_hermitian, pauliOp_sq]

theorem pauliOp_trace {n : ℕ} (v : PauliWord n) :
    (pauliOp v).trace = if v = pauliId n then (2 : ℂ) ^ n else 0 := by
  rw [pauliOp, tensor_trace]
  simp only [pauli1_trace]
  by_cases h : v = pauliId n
  · subst h
    simp [pauliId]
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, v i ≠ pauliId1 := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Hilbert–Schmidt orthogonality of the `n`-qubit Pauli basis (Eqs. (1) & (4)). -/
theorem pauliOp_hilbertSchmidt {n : ℕ} (u v : PauliWord n) :
    ((pauliOp u)ᴴ * pauliOp v).trace = if u = v then (2 : ℂ) ^ n else 0 := by
  rw [pauliOp_hermitian]
  have hmul : pauliOp u * pauliOp v =
      Matrix.of (fun x y : QubitWord n => ∏ i, (pauli1 (u i) * pauli1 (v i)) (x i) (y i)) := by
    ext x y
    exact tensor_mul_apply (fun i => pauli1 (u i)) (fun i => pauli1 (v i)) x y
  rw [hmul, tensor_trace]
  have htr : ∀ i : Fin n, (pauli1 (u i) * pauli1 (v i)).trace =
      if u i = v i then (2 : ℂ) else 0 := fun i => by
    have h := pauli1_hilbertSchmidt (u i) (v i)
    rwa [pauli1_hermitian] at h
  simp only [htr]
  by_cases h : u = v
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Completeness of the `n`-qubit Pauli basis: every `2ⁿ × 2ⁿ` matrix expands in `{W(v)}`. -/
theorem pauliOp_expansion {n : ℕ} (A : Matrix (QubitWord n) (QubitWord n) ℂ) :
    A = ∑ v : PauliWord n, (((pauliOp v)ᴴ * A).trace / (2 : ℂ) ^ n) • pauliOp v := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, pauliOp, Matrix.of_apply, div_eq_mul_inv]
  have hswap :
      (∑ v : PauliWord n,
        (∑ x : QubitWord n, ∑ y : QubitWord n,
          star (∏ i, pauli1 (v i) (y i) (x i)) * A y x) *
          ((2 : ℂ) ^ n)⁻¹ * (∏ i, pauli1 (v i) (a i) (b i))) =
      ((2 : ℂ) ^ n)⁻¹ *
        ∑ x : QubitWord n, ∑ y : QubitWord n, A y x *
          (∑ v : PauliWord n,
            star (∏ i, pauli1 (v i) (y i) (x i)) *
              (∏ i, pauli1 (v i) (a i) (b i))) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    trans ∑ x : QubitWord n, ∑ v : PauliWord n, ∑ y : QubitWord n,
        ((2 : ℂ) ^ n)⁻¹ * (A y x * (star (∏ i, pauli1 (v i) (y i) (x i)) *
          (∏ i, pauli1 (v i) (a i) (b i))))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
  rw [hswap]
  have hinner (x y : QubitWord n) :
      (∑ v : PauliWord n,
        star (∏ i, pauli1 (v i) (y i) (x i)) * (∏ i, pauli1 (v i) (a i) (b i))) =
      if y = a ∧ x = b then (2 : ℂ) ^ n else 0 := by
    simp only [star_prod, ← Finset.prod_mul_distrib]
    have hprod :
        (∑ v : PauliWord n, ∏ i : Fin n,
          star (pauli1 (v i) (y i) (x i)) * pauli1 (v i) (a i) (b i)) =
        ∏ i : Fin n, ∑ w : Pauli1,
          star (pauli1 w (y i) (x i)) * pauli1 w (a i) (b i) := by
      symm
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset Pauli1))
          (f := fun (i : Fin n) (w : Pauli1) =>
            star (pauli1 w (y i) (x i)) * pauli1 w (a i) (b i)))
    rw [hprod]
    simp_rw [pauli1_completeness]
    by_cases h : y = a ∧ x = b
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right h]
      have hex : ∃ i : Fin n, ¬ (a i = y i ∧ b i = x i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1.symm, funext fun i => (hall i).2.symm⟩
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hinner]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · have h2 : ((2 : ℂ) ^ n) ≠ 0 := by positivity
      simp only [and_self, ↓reduceIte]
      field_simp [h2]
    · intro y _ hy
      simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `n`-qubit Pauli conjugation character: `W(a) W(v) W(a)† = (-1)^{[a,v]} W(v)`. -/
def pauliSympSign {n : ℕ} (a v : PauliWord n) : ℂ :=
  ∏ i : Fin n, pSign (symp1 (a i) (v i))

theorem pauliOp_conj {n : ℕ} (a v : PauliWord n) :
    pauliOp a * pauliOp v * (pauliOp a)ᴴ = pauliSympSign a v • pauliOp v := by
  rw [pauliOp_hermitian]
  ext x y
  have h1 : pauliOp a * pauliOp v =
      Matrix.of (fun r c : QubitWord n => ∏ i, (pauli1 (a i) * pauli1 (v i)) (r i) (c i)) := by
    ext r c
    exact tensor_mul_apply (fun i => pauli1 (a i)) (fun i => pauli1 (v i)) r c
  rw [h1, pauliOp, tensor_mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliSympSign, pauliOp, Matrix.of_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hc := congrFun (congrFun (pauli1_conj (a i) (v i)) (x i)) (y i)
  rw [pauli1_hermitian] at hc
  simpa [Matrix.smul_apply, smul_eq_mul] using hc

theorem pauliOp_exists_anticomm {n : ℕ} {u v : PauliWord n} (h : u ≠ v) :
    ∃ a : PauliWord n, pauliSympSign a u * pauliSympSign a v = -1 := by
  have hex : ∃ i : Fin n, u i ≠ v i := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  rcases hex with ⟨i0, hi0⟩
  obtain ⟨a0, ha0⟩ := pauli1_exists_anticomm hi0
  refine ⟨fun i => if i = i0 then a0 else pauliId1, ?_⟩
  unfold pauliSympSign
  rw [← Finset.prod_mul_distrib, Finset.prod_eq_single i0]
  · simpa using ha0
  · intro i _ hi
    simp [hi, pauliId1, symp1, pSign]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ## Section 2: Measurement frame operator, right-Pauli invariance, and unbiased snapshots -/

/-- Rank-one POVM effect `E_{x, U} = U† |x⟩⟨x| U` for unitary `U` and computational outcome `x`. -/
def effect {n : ℕ} (U : Matrix (QubitWord n) (QubitWord n) ℂ) (x : QubitWord n) :
    Matrix (QubitWord n) (QubitWord n) ℂ :=
  Matrix.of fun a b => star (U x a) * U x b

theorem effect_hermitian {n : ℕ} (U : Matrix (QubitWord n) (QubitWord n) ℂ) (x : QubitWord n) :
    (effect U x)ᴴ = effect U x := by
  ext a b
  simp [effect, Matrix.conjTranspose_apply, mul_comm]

theorem effect_right_mul {n : ℕ} (U V : Matrix (QubitWord n) (QubitWord n) ℂ) (x : QubitWord n) :
    effect (U * V) x = Vᴴ * effect U x * V := by
  ext a b
  simp only [effect, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

theorem effect_sum_one {n : ℕ} (U : Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : Uᴴ * U = 1) :
    ∑ x : QubitWord n, effect U x = 1 := by
  ext a b
  have h := congrFun (congrFun hU a) b
  simpa [Matrix.sum_apply, effect, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem effect_born_nonneg {n : ℕ} (U ρ : Matrix (QubitWord n) (QubitWord n) ℂ)
    (hρ : ρ.PosSemidef) (x : QubitWord n) :
    0 ≤ ((effect U x * ρ).trace).re := by
  have hquad : (effect U x * ρ).trace =
      star (fun b => star (U x b)) ⬝ᵥ (ρ *ᵥ fun b => star (U x b)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, effect, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hquad]
  exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1

theorem effect_born_sum {n : ℕ} (U ρ : Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : Uᴴ * U = 1) :
    ∑ x : QubitWord n, (effect U x * ρ).trace = ρ.trace := by
  rw [← Matrix.trace_sum, ← Finset.sum_mul, effect_sum_one U hU, Matrix.one_mul]

/-- Measurement frame superoperator `S(ρ) = ∑_x E_{U∼μ}[Tr(E_{x,U} ρ) E_{x,U}]` (Eq. (5)). -/
def frameOp {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) : Matrix (QubitWord n) (QubitWord n) ℂ :=
  ∑ g : G, (μ.prob g : ℂ) • ∑ x : QubitWord n, ((effect (U g) x * ρ).trace) • effect (U g) x

/-- Pauli-basis matrix element `(u | S | v) = (1 / 2ⁿ) Tr(W(u)† S(W(v)))` (Eq. (17)). -/
def frameEntry {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ) (u v : PauliWord n) : ℂ :=
  ((pauliOp u)ᴴ * frameOp μ U (pauliOp v)).trace / (2 : ℂ) ^ n

/-- Explicit Hilbert–Schmidt expansion of `(u | S | v)`. -/
theorem frameEntry_eq_sum {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ) (u v : PauliWord n) :
    frameEntry μ U u v =
      (∑ g : G, (μ.prob g : ℂ) * ∑ x : QubitWord n,
        (effect (U g) x * pauliOp v).trace * ((pauliOp u)ᴴ * effect (U g) x).trace) /
        (2 : ℂ) ^ n := by
  unfold frameEntry frameOp
  congr 1
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- Diagonal frame entries `(v | S | v)` are nonnegative real numbers. -/
theorem frameEntry_diag_real_nonneg {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ) (v : PauliWord n) :
    (frameEntry μ U v v).im = 0 ∧ 0 ≤ (frameEntry μ U v v).re := by
  rw [frameEntry_eq_sum]
  have hterm (g : G) (x : QubitWord n) :
      (effect (U g) x * pauliOp v).trace * ((pauliOp v)ᴴ * effect (U g) x).trace =
        ((Complex.normSq ((effect (U g) x * pauliOp v).trace) : ℝ) : ℂ) := by
    have hconj : ((pauliOp v)ᴴ * effect (U g) x).trace =
        star ((effect (U g) x * pauliOp v).trace) := by
      have hH : (effect (U g) x * pauliOp v)ᴴ = (pauliOp v)ᴴ * effect (U g) x := by
        rw [Matrix.conjTranspose_mul, effect_hermitian]
      rw [← hH, Matrix.trace_conjTranspose]
    rw [hconj, Complex.star_def, Complex.mul_conj]
  simp_rw [hterm]
  have hcast :
      (∑ g : G, (μ.prob g : ℂ) * ∑ x : QubitWord n,
        ((Complex.normSq ((effect (U g) x * pauliOp v).trace) : ℝ) : ℂ)) / (2 : ℂ) ^ n =
      (((∑ g : G, μ.prob g * ∑ x : QubitWord n,
          Complex.normSq ((effect (U g) x * pauliOp v).trace)) / (2 : ℝ) ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  refine div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun g _ =>
    mul_nonneg (μ.nonneg g) (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)

/-- Right-Pauli invariance of a random unitary ensemble: right-multiplying every unitary by
any `n`-qubit Pauli operator leaves the measurement frame superoperator invariant (§2.2). -/
def RightPauliInvariant {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ) : Prop :=
  ∀ (a : PauliWord n) (ρ : Matrix (QubitWord n) (QubitWord n) ℂ),
    frameOp μ (fun g => U g * pauliOp a) ρ = frameOp μ U ρ

/-- Right-Pauli invariance implies Pauli-group covariance `W(a) S(W(a) ρ W(a)†) W(a)† = S(ρ)`. -/
theorem frameOp_pauli_covariant {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hinv : RightPauliInvariant μ U) (a : PauliWord n)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) :
    pauliOp a * frameOp μ U (pauliOp a * ρ * (pauliOp a)ᴴ) * (pauliOp a)ᴴ = frameOp μ U ρ := by
  have hframe := hinv a ρ
  rw [← hframe]
  unfold frameOp
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [effect_right_mul, pauliOp_hermitian]
  have htr : (pauliOp a * effect (U g) x * pauliOp a * ρ).trace =
      (effect (U g) x * (pauliOp a * ρ * pauliOp a)).trace := by
    calc
      (pauliOp a * effect (U g) x * pauliOp a * ρ).trace
          = (pauliOp a * (effect (U g) x * (pauliOp a * ρ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (effect (U g) x * (pauliOp a * ρ) * pauliOp a).trace := Matrix.trace_mul_comm _ _
      _ = (effect (U g) x * (pauliOp a * ρ * pauliOp a)).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr]

/-- §2.2 Pauli-basis diagonalization: for any right-Pauli-invariant ensemble, all off-diagonal
frame entries vanish (`(u | S | v) = 0` for `u ≠ v`). -/
theorem frameEntry_off_diag_zero {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hinv : RightPauliInvariant μ U) {u v : PauliWord n} (huv : u ≠ v) :
    frameEntry μ U u v = 0 := by
  obtain ⟨a, ha⟩ := pauliOp_exists_anticomm huv
  have hcov := frameOp_pauli_covariant μ U hinv a (pauliOp v)
  have heq : frameEntry μ U u v = (pauliSympSign a u * pauliSympSign a v) * frameEntry μ U u v := by
    unfold frameEntry
    nth_rw 1 [← hcov]
    rw [pauliOp_conj a v]
    have hsmul : frameOp μ U (pauliSympSign a v • pauliOp v) =
        pauliSympSign a v • frameOp μ U (pauliOp v) := by
      unfold frameOp
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => ?_
      rw [smul_comm]
    rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hcyc : ((pauliOp u)ᴴ * (pauliOp a * frameOp μ U (pauliOp v) * (pauliOp a)ᴴ)).trace =
        ((pauliOp a * pauliOp u * (pauliOp a)ᴴ)ᴴ * frameOp μ U (pauliOp v)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pauliOp_hermitian, pauliOp_hermitian]
      calc
        (pauliOp u * (pauliOp a * frameOp μ U (pauliOp v) * pauliOp a)).trace
            = ((pauliOp u * pauliOp a * frameOp μ U (pauliOp v)) * pauliOp a).trace := by
              simp only [Matrix.mul_assoc]
        _ = (pauliOp a * (pauliOp u * pauliOp a * frameOp μ U (pauliOp v))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (pauliOp a * (pauliOp u * pauliOp a) * frameOp μ U (pauliOp v)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, pauliOp_conj a u, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    have hstar : star (pauliSympSign a u) = pauliSympSign a u := by
      unfold pauliSympSign
      rw [star_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases symp1 (a i) (u i) <;> simp [pSign]
    rw [hstar]
    ring
  rw [ha] at heq
  linear_combination (1 / 2 : ℂ) * heq

/-- Every Pauli operator `W(v)` is an eigenvector of a right-Pauli-invariant frame operator `S`
with eigenvalue `(v | S | v)`. -/
theorem frameOp_pauli_eigen {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hinv : RightPauliInvariant μ U) (v : PauliWord n) :
    frameOp μ U (pauliOp v) = frameEntry μ U v v • pauliOp v := by
  rw [pauliOp_expansion (frameOp μ U (pauliOp v))]
  rw [Finset.sum_eq_single v]
  · rfl
  · intro u _ huv
    change frameEntry μ U u v • pauliOp u = 0
    rw [frameEntry_off_diag_zero μ U hinv huv, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Joint snapshot distribution `(g, x) ↦ μ(g) · Tr(E_{x, U g} ρ)` on a density matrix `ρ`. -/
def snapshotLaw {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    FinDist (G × QubitWord n) where
  prob gx := μ.prob gx.1 * ((effect (U gx.1) gx.2 * ρ).trace).re
  nonneg gx := mul_nonneg (μ.nonneg gx.1) (effect_born_nonneg (U gx.1) ρ hρ gx.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner (g : G) : ∑ x : QubitWord n, ((effect (U g) x * ρ).trace).re = 1 := by
      have h := congrArg Complex.re (effect_born_sum (U g) ρ (hU g))
      rw [ht, Complex.one_re, Complex.re_sum] at h
      exact h
    simp_rw [← Finset.mul_sum, hinner, mul_one, μ.sum_one]

/-- Eq. (7) single-snapshot Pauli estimator `f_{W(v)}(g, x) = λ⁻¹ · Re Tr(W(v) E_{x, U g})`. -/
def pauliScore {n : ℕ} {G : Type} (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (v : PauliWord n) (lam : ℝ) (gx : G × QubitWord n) : ℝ :=
  lam⁻¹ * ((pauliOp v * effect (U gx.1) gx.2).trace).re

/-- Eq. (6)–(7) unbiasedness: for a right-Pauli-invariant ensemble with nonzero diagonal frame
eigenvalue `λ = (v | S | v) ≠ 0`, the inverse-frame Pauli estimator has exact expectation
`Re Tr(W(v) ρ)` on every density matrix `ρ`. -/
theorem pauliScore_unbiased {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (hinv : RightPauliInvariant μ U)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) (hlam : (frameEntry μ U v v).re ≠ 0) :
    (snapshotLaw μ U hU ρ hρ ht).expect (pauliScore U v (frameEntry μ U v v).re) =
      ((pauliOp v * ρ).trace).re := by
  have hreal : ∀ (g : G) (x : QubitWord n),
      ((effect (U g) x * ρ).trace).im = 0 ∧
      ((pauliOp v * effect (U g) x).trace).im = 0 := by
    intro g x
    constructor
    · have hconj : star ((effect (U g) x * ρ).trace) = (effect (U g) x * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.isHermitian,
          effect_hermitian, Matrix.trace_mul_comm]
      exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
    · have hconj : star ((pauliOp v * effect (U g) x).trace) =
          (pauliOp v * effect (U g) x).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, effect_hermitian,
          pauliOp_hermitian, Matrix.trace_mul_comm]
      exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  have hS : (frameOp μ U (pauliOp v) * ρ).trace =
      ∑ g : G, (μ.prob g : ℂ) * ∑ x : QubitWord n,
        (effect (U g) x * pauliOp v).trace * (effect (U g) x * ρ).trace := by
    unfold frameOp
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hS_eig : (frameOp μ U (pauliOp v) * ρ).trace =
      frameEntry μ U v v * (pauliOp v * ρ).trace := by
    rw [frameOp_pauli_eigen μ U hinv v, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have him_lam := (frameEntry_diag_real_nonneg μ U v).1
  have hre_eq : (frameEntry μ U v v).re * ((pauliOp v * ρ).trace).re =
      ∑ g : G, μ.prob g * ∑ x : QubitWord n,
        ((effect (U g) x * ρ).trace).re * ((pauliOp v * effect (U g) x).trace).re := by
    have h1 := congrArg Complex.re (hS_eig.symm.trans hS)
    rw [Complex.mul_re, him_lam, zero_mul, sub_zero] at h1
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.trace_mul_comm (effect (U g) x) (pauliOp v), Complex.mul_re,
      (hreal g x).1, (hreal g x).2]
    ring
  unfold FinDist.expect snapshotLaw pauliScore
  rw [Fintype.sum_prod_type]
  calc
    (∑ g : G, ∑ x : QubitWord n,
        μ.prob g * ((effect (U g) x * ρ).trace).re *
          ((frameEntry μ U v v).re⁻¹ * ((pauliOp v * effect (U g) x).trace).re))
        = (frameEntry μ U v v).re⁻¹ *
            (∑ g : G, μ.prob g * ∑ x : QubitWord n,
              ((effect (U g) x * ρ).trace).re * ((pauliOp v * effect (U g) x).trace).re) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (frameEntry μ U v v).re⁻¹ * ((frameEntry μ U v v).re * ((pauliOp v * ρ).trace).re) := by
          rw [← hre_eq]
    _ = ((pauliOp v * ρ).trace).re := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam, one_mul]

/-- Eq. (6) full operator reconstruction: if every Pauli eigenvalue is nonzero, applying the
inverse frame `S⁻¹(E_{x,U})` reproduces `ρ` in expectation (canonical dual frame identity). -/
theorem canonicalDual_reconstructs {n : ℕ} {G : Type} [Fintype G] (μ : FinDist G)
    (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hinv : RightPauliInvariant μ U)
    (hpos : ∀ v : PauliWord n, frameEntry μ U v v ≠ 0)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) :
    let dualInv (A : Matrix (QubitWord n) (QubitWord n) ℂ) :=
      ∑ v : PauliWord n,
        ((((pauliOp v)ᴴ * A).trace / (2 : ℂ) ^ n) / frameEntry μ U v v) • pauliOp v
    dualInv (frameOp μ U ρ) = ρ := by
  intro dualInv
  have hcoeff (v : PauliWord n) :
      ((pauliOp v)ᴴ * frameOp μ U ρ).trace =
        frameEntry μ U v v * ((pauliOp v)ᴴ * ρ).trace := by
    have hsym : ((pauliOp v)ᴴ * frameOp μ U ρ).trace =
        (frameOp μ U (pauliOp v) * ρ).trace := by
      unfold frameOp
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun g _ => congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [pauliOp_hermitian, Matrix.trace_mul_comm (effect (U g) x) (pauliOp v), mul_comm]
    rw [hsym, frameOp_pauli_eigen μ U hinv v, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      pauliOp_hermitian]
  dsimp only [dualInv]
  simp_rw [hcoeff]
  conv_rhs => rw [pauliOp_expansion ρ]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv := hpos v
  congr 1
  field_simp [hv]

/-! ## Section 3: Unitary 2-designs (Appendix A Lemma 6 Eqs. (41)–(44)) -/

/-- General two-copy copy-exchange operator `F` on `J × J`. -/
def swapOp (J : Type) [DecidableEq J] : Matrix (J × J) (J × J) ℂ :=
  Matrix.of fun x y => if x.swap = y then 1 else 0

/-- Trace against the copy-exchange operator `Tr(F A)`. -/
def swapTrace {J : Type} [Fintype J] (A : Matrix (J × J) (J × J) ℂ) : ℂ :=
  ∑ x : J × J, A x x.swap

/-- Exact second-moment operator `M_μ^{(2)}(A) = ∑_g μ(g) (U_g ⊗ U_g) A (U_g† ⊗ U_g†)` (Eq. (41)). -/
def twirl2 {J G : Type} [Fintype J] [Fintype G] (μ : FinDist G) (U : G → Matrix J J ℂ)
    (A : Matrix (J × J) (J × J) ℂ) : Matrix (J × J) (J × J) ℂ :=
  ∑ g : G, (μ.prob g : ℂ) • ((U g ⊗ₖ U g) * A * (U g ⊗ₖ U g)ᴴ)

/-- Exact Haar second-moment projection on `ℂ^d ⊗ ℂ^d` (Schur–Weyl commutant projection, Lemma 6). -/
def haarTwirl2 {J : Type} [Fintype J] [DecidableEq J] (A : Matrix (J × J) (J × J) ℂ) :
    Matrix (J × J) (J × J) ℂ :=
  let d : ℂ := (Fintype.card J : ℂ)
  ((d * A.trace - swapTrace A) / (d * (d ^ 2 - 1))) • (1 : Matrix (J × J) (J × J) ℂ) +
    ((d * swapTrace A - A.trace) / (d * (d ^ 2 - 1))) • swapOp J

/-- A finite unitary ensemble `(μ, U)` is a unitary 2-design if its second-moment operator
matches the Haar commutant projection on all two-copy operators (Eq. (44)). -/
def IsUnitary2Design {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (μ : FinDist G) (U : G → Matrix J J ℂ) : Prop :=
  (∀ g, (U g)ᴴ * U g = 1) ∧ ∀ A : Matrix (J × J) (J × J) ℂ, twirl2 μ U A = haarTwirl2 A

private theorem kron_conjTranspose {J : Type} (A B : Matrix J J ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private theorem swapTrace_kron {J : Type} [Fintype J] (A B : Matrix J J ℂ) :
    swapTrace (A ⊗ₖ B) = (A * B).trace := by
  unfold swapTrace
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Prod.swap_prod_mk, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]

/-- Lemma 6 Eq. (42) for `k = 2`: any unitary 2-design maps `P ⊗ P` (with `Tr P = 1, Tr P² = 1`)
to `(1 / (d (d + 1))) (1 + F)`. -/
theorem unitary2Design_eq42 {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (hd : 2 ≤ Fintype.card J) (μ : FinDist G) (U : G → Matrix J J ℂ)
    (h2 : IsUnitary2Design μ U) (P : Matrix J J ℂ) (ht : P.trace = 1) (hp : (P * P).trace = 1) :
    twirl2 μ U (P ⊗ₖ P) =
      (1 / ((Fintype.card J : ℂ) * ((Fintype.card J : ℂ) + 1))) • (1 + swapOp J) := by
  rw [h2.2 (P ⊗ₖ P)]
  unfold haarTwirl2
  dsimp only
  have htr : (P ⊗ₖ P).trace = 1 := by rw [Matrix.trace_kronecker, ht, mul_one]
  have hsw : swapTrace (P ⊗ₖ P) = 1 := by rw [swapTrace_kron, hp]
  rw [htr, hsw]
  set d : ℂ := (Fintype.card J : ℂ)
  have hd_re : (2 : ℝ) ≤ (Fintype.card J : ℝ) := by exact_mod_cast hd
  have hd0 : d ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [d] at hr
    linarith
  have hd1 : d - 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [d] at hr
    linarith
  have hdp1 : d + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [d] at hr
    linarith
  have hcoeff : (d * 1 - 1) / (d * (d ^ 2 - 1)) = 1 / (d * (d + 1)) := by
    have hfac : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
    rw [hfac]
    field_simp [hd0, hd1, hdp1]
  rw [hcoeff, smul_add]

/-- Lemma 6 Eq. (43): for any `n`-qubit unitary 2-design (`n ≥ 1`), twirling `W(u) ⊗ W(v)` gives
`I ⊗ I` when `u = v = 0`, `0` when `u ≠ v`, and `(d F - I) / (d² - 1)` when `u = v ≠ 0`. -/
theorem unitary2Design_eq43 {n : ℕ} {G : Type} [Fintype G] (hn : 1 ≤ n)
    (μ : FinDist G) (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (h2 : IsUnitary2Design μ U) (u v : PauliWord n) :
    twirl2 μ U (pauliOp u ⊗ₖ pauliOp v) =
      if u = v then
        if u = pauliId n then 1
        else (1 / (((2 : ℂ) ^ n) ^ 2 - 1)) • ((2 : ℂ) ^ n • swapOp (QubitWord n) - 1)
      else 0 := by
  rw [h2.2 (pauliOp u ⊗ₖ pauliOp v)]
  unfold haarTwirl2
  dsimp only
  have hcard : (Fintype.card (QubitWord n) : ℂ) = (2 : ℂ) ^ n := by
    simp [QubitWord]
  rw [hcard]
  have htr : (pauliOp u ⊗ₖ pauliOp v).trace =
      (if u = pauliId n then (2 : ℂ) ^ n else 0) * (if v = pauliId n then (2 : ℂ) ^ n else 0) := by
    rw [Matrix.trace_kronecker, pauliOp_trace, pauliOp_trace]
  have hsw : swapTrace (pauliOp u ⊗ₖ pauliOp v) = if u = v then (2 : ℂ) ^ n else 0 := by
    rw [swapTrace_kron]
    have h := pauliOp_hilbertSchmidt u v
    rwa [pauliOp_hermitian] at h
  rw [htr, hsw]
  set d : ℂ := (2 : ℂ) ^ n
  have hd_real : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hd0 : d ≠ 0 := by positivity
  have hd2 : d ^ 2 - 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hre : (d ^ 2 - 1).re = ((2 : ℝ) ^ n) ^ 2 - 1 := by
      have hcast : d ^ 2 - 1 = ((((2 : ℝ) ^ n) ^ 2 - 1 : ℝ) : ℂ) := by push_cast [d]; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre, Complex.zero_re] at hr
    nlinarith
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hu : u = pauliId n
    · simp only [hu, ↓reduceIte]
      have hc1 : (d * (d * d) - d) / (d * (d ^ 2 - 1)) = 1 := by
        field_simp [hd0, hd2]
      have hc2 : (d * d - d * d) / (d * (d ^ 2 - 1)) = 0 := by simp
      rw [hc1, hc2, one_smul, zero_smul, add_zero]
    · simp only [hu, ↓reduceIte, mul_zero, zero_sub, sub_zero]
      have hc1 : (-d) / (d * (d ^ 2 - 1)) = -(1 / (d ^ 2 - 1)) := by
        field_simp [hd0, hd2]
      have hc2 : (d * d) / (d * (d ^ 2 - 1)) = d / (d ^ 2 - 1) := by
        field_simp [hd0, hd2]
      rw [hc1, hc2]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  · simp only [huv, ↓reduceIte]
    have hzero : (if u = pauliId n then d else 0) * (if v = pauliId n then d else 0) = 0 := by
      by_cases hu : u = pauliId n
      · have hv : v ≠ pauliId n := fun h => huv (hu.trans h.symm)
        simp [hu, hv]
      · simp [hu]
    rw [hzero]
    simp

/-- Bridge to `LocalTwirl.SwapRange`: any two-qubit unitary 2-design automatically satisfies
`LocalTwirl.SwapRange` and therefore plugs directly into `LocalTwirl` and `IndependentFrame`. -/
theorem unitary2Design_swapRange {G : Type} [Fintype G]
    (μ : FinDist G) (U : G → Op) (h2 : IsUnitary2Design μ U) :
    SwapRange μ U := by
  intro A
  have htw := h2.2 (A ⊗ₖ A)
  have hmoment : moment μ U A = twirl2 μ U (A ⊗ₖ A) := by
    unfold moment twirl2
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    rw [kron_conjTranspose, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rw [hmoment, htw]
  unfold haarTwirl2
  have hflip : swapOp Brick = LocalTwirl.flip := by
    ext x y
    rfl
  rw [hflip]
  exact ⟨_, _, rfl⟩

/-! ## Section 4: Explicit 24-element single-qubit Clifford 2-design & Local Clifford frame -/

/-- Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]`. -/
def hadamard1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- Phase gate `S = diag(1, i)`. -/
def phaseS1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- Axis-cycle Clifford gate `C = S H` satisfying `X ↦ Z ↦ Y ↦ X`. -/
def cycleC1 : Matrix (Fin 2) (Fin 2) ℂ := phaseS1 * hadamard1

/-- Six coset representatives of `Cl₁ / Pauli₁ ≅ S₃`: `{I, C, C², H, HC, HC²}`. -/
def cliffordRep : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => cycleC1
  | 2 => cycleC1 * cycleC1
  | 3 => hadamard1
  | 4 => hadamard1 * cycleC1
  | 5 => hadamard1 * (cycleC1 * cycleC1)

/-- The 24-element single-qubit Clifford group indexed by `Fin 6 × Pauli1`. -/
abbrev Clifford1 := Fin 6 × Pauli1

/-- Matrix realization of the 24 single-qubit Clifford gates `r · W(p)`. -/
def clifford1Op (g : Clifford1) : Matrix (Fin 2) (Fin 2) ℂ :=
  cliffordRep g.1 * pauli1 g.2

/-- Uniform probability distribution over the 24 single-qubit Clifford gates. -/
def clifford1Dist : FinDist Clifford1 where
  prob _ := (1 / 24 : ℝ)
  nonneg _ := by norm_num
  sum_one := by
    have hcard : Fintype.card Clifford1 = 24 := by decide
    simp [hcard]

private theorem inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, h2]
  norm_num

private theorem hadamard1_hermitian : hadamard1ᴴ = hadamard1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard1, Matrix.conjTranspose_apply]

private theorem hadamard1_unitary : hadamard1ᴴ * hadamard1 = 1 := by
  rw [hadamard1_hermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard1, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 2 * inv_sqrt2_sq
  · linear_combination 2 * inv_sqrt2_sq

private theorem hadamard1_mul_conj : hadamard1 * hadamard1ᴴ = 1 := by
  rw [hadamard1_hermitian]
  simpa [hadamard1_hermitian] using hadamard1_unitary

private theorem phaseS1_unitary : phaseS1ᴴ * phaseS1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseS1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem phaseS1_mul_conj : phaseS1 * phaseS1ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseS1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem mul_unitary {J : Type} [Fintype J] [DecidableEq J] {A B : Matrix J J ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

private theorem mul_unitary_right {J : Type} [Fintype J] [DecidableEq J] {A B : Matrix J J ℂ}
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A * B) * (A * B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

private theorem cliffordRep_unitary (r : Fin 6) : (cliffordRep r)ᴴ * cliffordRep r = 1 := by
  have hC : cycleC1ᴴ * cycleC1 = 1 := mul_unitary phaseS1_unitary hadamard1_unitary
  fin_cases r
  · simp [cliffordRep]
  · exact hC
  · exact mul_unitary hC hC
  · exact hadamard1_unitary
  · exact mul_unitary hadamard1_unitary hC
  · exact mul_unitary hadamard1_unitary (mul_unitary hC hC)

private theorem cliffordRep_mul_conj (r : Fin 6) : cliffordRep r * (cliffordRep r)ᴴ = 1 := by
  have hC : cycleC1 * cycleC1ᴴ = 1 := mul_unitary_right phaseS1_mul_conj hadamard1_mul_conj
  fin_cases r
  · simp [cliffordRep]
  · exact hC
  · exact mul_unitary_right hC hC
  · exact hadamard1_mul_conj
  · exact mul_unitary_right hadamard1_mul_conj hC
  · exact mul_unitary_right hadamard1_mul_conj (mul_unitary_right hC hC)

theorem clifford1Op_unitary (g : Clifford1) : (clifford1Op g)ᴴ * clifford1Op g = 1 :=
  mul_unitary (cliffordRep_unitary g.1) (pauli1_unitary g.2)

private theorem hadamard1_conj_pauli :
    hadamard1 * pauli1 (false, true) * hadamard1ᴴ = pauli1 (true, false) ∧
    hadamard1 * pauli1 (true, false) * hadamard1ᴴ = pauli1 (false, true) ∧
    hadamard1 * pauli1 (true, true) * hadamard1ᴴ = (-1 : ℂ) • pauli1 (true, true) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact inv_sqrt2_sq
  rw [hadamard1_hermitian]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hadamard1, pauli1, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first
    | linear_combination 2 * hsq
    | linear_combination -2 * hsq
    | linear_combination 2 * Complex.I * hsq
    | linear_combination -2 * Complex.I * hsq

private theorem phaseS1_conj_pauli :
    phaseS1 * pauli1 (false, true) * phaseS1ᴴ = pauli1 (true, true) ∧
    phaseS1 * pauli1 (true, false) * phaseS1ᴴ = pauli1 (true, false) ∧
    phaseS1 * pauli1 (true, true) * phaseS1ᴴ = (-1 : ℂ) • pauli1 (false, true) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [phaseS1, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem cycleC1_conj_pauli :
    cycleC1 * pauli1 (false, true) * cycleC1ᴴ = pauli1 (true, false) ∧
    cycleC1 * pauli1 (true, false) * cycleC1ᴴ = pauli1 (true, true) ∧
    cycleC1 * pauli1 (true, true) * cycleC1ᴴ = pauli1 (false, true) := by
  have hH := hadamard1_conj_pauli
  have hS := phaseS1_conj_pauli
  refine ⟨?_, ?_, ?_⟩
  · calc
      cycleC1 * pauli1 (false, true) * cycleC1ᴴ
          = phaseS1 * (hadamard1 * pauli1 (false, true) * hadamard1ᴴ) * phaseS1ᴴ := by
            simp only [cycleC1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = phaseS1 * pauli1 (true, false) * phaseS1ᴴ := by rw [hH.1]
      _ = pauli1 (true, false) := hS.2.1
  · calc
      cycleC1 * pauli1 (true, false) * cycleC1ᴴ
          = phaseS1 * (hadamard1 * pauli1 (true, false) * hadamard1ᴴ) * phaseS1ᴴ := by
            simp only [cycleC1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = phaseS1 * pauli1 (false, true) * phaseS1ᴴ := by rw [hH.2.1]
      _ = pauli1 (true, true) := hS.1
  · calc
      cycleC1 * pauli1 (true, true) * cycleC1ᴴ
          = phaseS1 * (hadamard1 * pauli1 (true, true) * hadamard1ᴴ) * phaseS1ᴴ := by
            simp only [cycleC1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (-1 : ℂ) • (phaseS1 * pauli1 (true, true) * phaseS1ᴴ) := by
            rw [hH.2.2, Matrix.mul_smul, Matrix.smul_mul]
      _ = pauli1 (false, true) := by rw [hS.2.2, smul_smul]; norm_num

private theorem pauli1_swap_expansion :
    pauli1 (false, true) ⊗ₖ pauli1 (false, true) +
      pauli1 (true, false) ⊗ₖ pauli1 (true, false) +
      pauli1 (true, true) ⊗ₖ pauli1 (true, true) =
      (2 : ℂ) • swapOp (Fin 2) - 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauli1, swapOp, Matrix.kroneckerMap_apply] <;> norm_num

private theorem cliffordRep_pauli_sq_avg (v : Pauli1) (hv : v ≠ pauliId1) :
    ∑ r : Fin 6,
        ((cliffordRep r * pauli1 v * (cliffordRep r)ᴴ) ⊗ₖ
          (cliffordRep r * pauli1 v * (cliffordRep r)ᴴ)) =
      (2 : ℂ) • ((2 : ℂ) • swapOp (Fin 2) - 1) := by
  have hC := cycleC1_conj_pauli
  have hH := hadamard1_conj_pauli
  have hC2_X : (cycleC1 * cycleC1) * pauli1 (false, true) * (cycleC1 * cycleC1)ᴴ =
      pauli1 (true, true) := by
    calc _ = cycleC1 * (cycleC1 * pauli1 (false, true) * cycleC1ᴴ) * cycleC1ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauli1 (true, true) := by rw [hC.1, hC.2.1]
  have hC2_Z : (cycleC1 * cycleC1) * pauli1 (true, false) * (cycleC1 * cycleC1)ᴴ =
      pauli1 (false, true) := by
    calc _ = cycleC1 * (cycleC1 * pauli1 (true, false) * cycleC1ᴴ) * cycleC1ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauli1 (false, true) := by rw [hC.2.1, hC.2.2]
  have hC2_Y : (cycleC1 * cycleC1) * pauli1 (true, true) * (cycleC1 * cycleC1)ᴴ =
      pauli1 (true, false) := by
    calc _ = cycleC1 * (cycleC1 * pauli1 (true, true) * cycleC1ᴴ) * cycleC1ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauli1 (true, false) := by rw [hC.2.2, hC.1]
  have hHC (w : Pauli1) :
      (hadamard1 * cycleC1) * pauli1 w * (hadamard1 * cycleC1)ᴴ =
        hadamard1 * (cycleC1 * pauli1 w * cycleC1ᴴ) * hadamard1ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hHC2 (w : Pauli1) :
      (hadamard1 * (cycleC1 * cycleC1)) * pauli1 w * (hadamard1 * (cycleC1 * cycleC1))ᴴ =
        hadamard1 * ((cycleC1 * cycleC1) * pauli1 w * (cycleC1 * cycleC1)ᴴ) * hadamard1ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hneg_kron (M : Matrix (Fin 2) (Fin 2) ℂ) :
      ((-1 : ℂ) • M) ⊗ₖ ((-1 : ℂ) • M) = M ⊗ₖ M := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply]
  rcases v with ⟨zv, xv⟩
  cases zv <;> cases xv
  · exact absurd rfl hv
  · rw [Fin.sum_univ_six]
    simp only [cliffordRep, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      hC.1, hC2_X, hH.1, hHC, hHC2, hH.2.1, hH.2.2, hneg_kron]
    rw [← pauli1_swap_expansion]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [Fin.sum_univ_six]
    simp only [cliffordRep, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      hC.2.1, hC2_Z, hH.2.1, hHC, hHC2, hH.1, hH.2.2, hneg_kron]
    rw [← pauli1_swap_expansion]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [Fin.sum_univ_six]
    simp only [cliffordRep, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      hC.2.2, hC2_Y, hH.2.2, hHC, hHC2, hH.1, hH.2.1, hneg_kron]
    rw [← pauli1_swap_expansion]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The explicit 24-element single-qubit Clifford group matches the Haar second moment on every
pair of single-qubit Pauli operators (Eq. (43)). -/
theorem clifford1_twirl_pauli (u v : Pauli1) :
    twirl2 clifford1Dist clifford1Op (pauli1 u ⊗ₖ pauli1 v) =
      haarTwirl2 (pauli1 u ⊗ₖ pauli1 v) := by
  have htw : twirl2 clifford1Dist clifford1Op (pauli1 u ⊗ₖ pauli1 v) =
      (1 / 24 : ℂ) • ∑ r : Fin 6,
        (∑ p : Pauli1, pSign (symp1 p u) * pSign (symp1 p v)) •
          ((cliffordRep r * pauli1 u * (cliffordRep r)ᴴ) ⊗ₖ
            (cliffordRep r * pauli1 v * (cliffordRep r)ᴴ)) := by
    unfold twirl2 clifford1Dist clifford1Op
    rw [Fintype.sum_prod_type]
    have hcoeff : (((1 / 24 : ℝ) : ℂ)) = (1 / 24 : ℂ) := by norm_num
    simp_rw [hcoeff]
    have hpull : ∀ r : Fin 6,
        (∑ p : Pauli1, (1 / 24 : ℂ) •
          (((cliffordRep r * pauli1 p) ⊗ₖ (cliffordRep r * pauli1 p)) * (pauli1 u ⊗ₖ pauli1 v) *
            ((cliffordRep r * pauli1 p) ⊗ₖ (cliffordRep r * pauli1 p))ᴴ)) =
        (1 / 24 : ℂ) • ∑ p : Pauli1,
          (((cliffordRep r * pauli1 p) ⊗ₖ (cliffordRep r * pauli1 p)) * (pauli1 u ⊗ₖ pauli1 v) *
            ((cliffordRep r * pauli1 p) ⊗ₖ (cliffordRep r * pauli1 p))ᴴ) :=
      fun _ => (Finset.smul_sum).symm
    simp_rw [hpull]
    rw [← Finset.smul_sum]
    refine congrArg ((1 / 24 : ℂ) • ·) (Finset.sum_congr rfl fun r _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kron_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hconj (w : Pauli1) :
        cliffordRep r * pauli1 p * pauli1 w * (cliffordRep r * pauli1 p)ᴴ =
          pSign (symp1 p w) • (cliffordRep r * pauli1 w * (cliffordRep r)ᴴ) := by
      calc
        cliffordRep r * pauli1 p * pauli1 w * (cliffordRep r * pauli1 p)ᴴ
            = cliffordRep r * (pauli1 p * pauli1 w * (pauli1 p)ᴴ) * (cliffordRep r)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = pSign (symp1 p w) • (cliffordRep r * pauli1 w * (cliffordRep r)ᴴ) := by
              rw [pauli1_conj, Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj u, hconj v]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  have hp_sum : ∑ p : Pauli1, pSign (symp1 p u) * pSign (symp1 p v) =
      if u = v then (4 : ℂ) else 0 := by
    rcases u with ⟨zu, xu⟩; rcases v with ⟨zv, xv⟩
    cases zu <;> cases xu <;> cases zv <;> cases xv <;>
      simp [Fintype.sum_prod_type, symp1, pSign] <;> norm_num
  have hhaar : haarTwirl2 (pauli1 u ⊗ₖ pauli1 v) =
      if u = v then
        if u = pauliId1 then 1
        else (1 / 3 : ℂ) • ((2 : ℂ) • swapOp (Fin 2) - 1)
      else 0 := by
    unfold haarTwirl2
    dsimp only
    have htr : (pauli1 u ⊗ₖ pauli1 v).trace =
        (if u = pauliId1 then (2 : ℂ) else 0) * (if v = pauliId1 then (2 : ℂ) else 0) := by
      rw [Matrix.trace_kronecker, pauli1_trace, pauli1_trace]
    have hsw : swapTrace (pauli1 u ⊗ₖ pauli1 v) = if u = v then (2 : ℂ) else 0 := by
      rw [swapTrace_kron]
      have h := pauli1_hilbertSchmidt u v
      rwa [pauli1_hermitian] at h
    simp only [Fintype.card_fin, Nat.cast_ofNat, htr, hsw]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      by_cases hu : u = pauliId1
      · simp only [hu, ↓reduceIte]
        norm_num
      · simp only [hu, ↓reduceIte]
        ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    · simp only [huv, ↓reduceIte]
      have hz : (if u = pauliId1 then (2 : ℂ) else 0) * (if v = pauliId1 then (2 : ℂ) else 0) = 0 := by
        by_cases hu : u = pauliId1
        · have hv : v ≠ pauliId1 := fun h => huv (hu.trans h.symm)
          simp [hu, hv]
        · simp [hu]
      rw [hz]
      simp
  rw [htw, hp_sum, hhaar]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, ← Finset.smul_sum, smul_smul]
    by_cases hu : u = pauliId1
    · subst hu
      simp only [↓reduceIte]
      have hid : pauli1 pauliId1 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, pauliId1]
      have hterm (r : Fin 6) :
          (cliffordRep r * pauli1 pauliId1 * (cliffordRep r)ᴴ) = 1 := by
        rw [hid, Matrix.mul_one]
        exact cliffordRep_mul_conj r
      simp_rw [hterm]
      have hk1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases ha : a = c <;> by_cases hb : b = d <;> simp [ha, hb]
      simp only [hk1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num
    · simp only [hu, ↓reduceIte]
      rw [cliffordRep_pauli_sq_avg u hu, smul_smul]
      congr 1
      norm_num
  · simp [huv]

private theorem two_copy_pauli_expansion (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    A = ∑ uv : Pauli1 × Pauli1,
      (((pauli1 uv.1 ⊗ₖ pauli1 uv.2)ᴴ * A).trace / 4) • (pauli1 uv.1 ⊗ₖ pauli1 uv.2) := by
  let e : (Fin 2 → Fin 2) ≃ (Fin 2 × Fin 2) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let A' : Matrix (QubitWord 2) (QubitWord 2) ℂ := fun x y => A (e x) (e y)
  have hexp := pauliOp_expansion A'
  ext ⟨a, b⟩ ⟨c, d⟩
  have hval := congrFun (congrFun hexp ![a, b]) ![c, d]
  have hLHS : A' ![a, b] ![c, d] = A (a, b) (c, d) := rfl
  rw [hLHS] at hval
  rw [hval]
  let ep : PauliWord 2 ≃ (Pauli1 × Pauli1) :=
    { toFun := fun w => (w 0, w 1)
      invFun := fun uv => ![uv.1, uv.2]
      left_inv := fun w => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Fintype.sum_equiv ep _ _ fun w => ?_
  have hpow : ((2 : ℂ) ^ 2) = 4 := by norm_num
  rw [hpow]
  have hpk : ∀ x y : QubitWord 2,
      pauliOp w x y = (pauli1 (ep w).1 ⊗ₖ pauli1 (ep w).2) (e x) (e y) := fun x y => by
    simp [pauliOp, Fin.prod_univ_two, Matrix.kroneckerMap_apply, e, ep]
  have htr : ((pauliOp w)ᴴ * A').trace =
      ((pauli1 (ep w).1 ⊗ₖ pauli1 (ep w).2)ᴴ * A).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hpk]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    refine Fintype.sum_equiv e _ _ fun y => ?_
    rfl
  rw [htr, hpk ![a, b] ![c, d]]
  rfl

/-- Exact 1-qubit unitary 2-design theorem: the explicit 24-element single-qubit Clifford group
satisfies `IsUnitary2Design` on every two-copy operator `A ∈ ℂ^{4×4}` (Lemma 6 Eq. (44)). -/
theorem clifford1_isUnitary2Design : IsUnitary2Design clifford1Dist clifford1Op := by
  refine ⟨clifford1Op_unitary, fun A => ?_⟩
  have htw_lin : ∀ (α : Type) [Fintype α] (c : α → ℂ) (B : α → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      twirl2 clifford1Dist clifford1Op (∑ k, c k • B k) =
        ∑ k, c k • twirl2 clifford1Dist clifford1Op (B k) := by
    intro α _ c B
    unfold twirl2
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => by rw [smul_comm]
  have hhaar_lin : ∀ (α : Type) [Fintype α] (c : α → ℂ) (B : α → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      haarTwirl2 (∑ k, c k • B k) = ∑ k, c k • haarTwirl2 (B k) := by
    intro α _ c B
    unfold haarTwirl2
    dsimp only
    have htr : (∑ k, c k • B k).trace = ∑ k, c k * (B k).trace := by
      simp [Matrix.trace_sum, Matrix.trace_smul]
    have hsw : swapTrace (∑ k, c k • B k) = ∑ k, c k * swapTrace (B k) := by
      unfold swapTrace
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [htr, hsw]
    ext ⟨a, b⟩ ⟨r, s⟩
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ((↑(Fintype.card (Fin 2)) : ℂ) * (∑ k, c k * (B k).trace) -
        ∑ k, c k * swapTrace (B k)) /
        (↑(Fintype.card (Fin 2)) * (↑(Fintype.card (Fin 2)) ^ 2 - 1)) *
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a, b) (r, s) =
      ∑ k, c k * (((↑(Fintype.card (Fin 2)) : ℂ) * (B k).trace - swapTrace (B k)) /
        (↑(Fintype.card (Fin 2)) * (↑(Fintype.card (Fin 2)) ^ 2 - 1)) *
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a, b) (r, s)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : ((↑(Fintype.card (Fin 2)) : ℂ) * (∑ k, c k * swapTrace (B k)) -
        ∑ k, c k * (B k).trace) /
        (↑(Fintype.card (Fin 2)) * (↑(Fintype.card (Fin 2)) ^ 2 - 1)) *
        swapOp (Fin 2) (a, b) (r, s) =
      ∑ k, c k * (((↑(Fintype.card (Fin 2)) : ℂ) * swapTrace (B k) - (B k).trace) /
        (↑(Fintype.card (Fin 2)) * (↑(Fintype.card (Fin 2)) ^ 2 - 1)) *
        swapOp (Fin 2) (a, b) (r, s)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  conv_lhs => rw [two_copy_pauli_expansion A]
  conv_rhs => rw [two_copy_pauli_expansion A]
  rw [htw_lin, hhaar_lin]
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [clifford1_twirl_pauli uv.1 uv.2]

/-! ## Section 5: Local Clifford frame operator (Appendix A.1 Eqs. (45)–(48)) -/

/-- `n`-qubit local Clifford product distribution on `Fin n → Clifford1`. -/
def localCliffordDist (n : ℕ) : FinDist (Fin n → Clifford1) where
  prob _ := ((1 / 24 : ℝ) ^ n)
  nonneg _ := by positivity
  sum_one := by
    have hcard : Fintype.card (Fin n → Clifford1) = 24 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have h24 : Fintype.card Clifford1 = 24 := by decide
      rw [h24]
    simp [hcard]

/-- Tensor product of `n` single-qubit Clifford unitaries `U(g) = ⊗_i clifford1Op (g i)`. -/
def localCliffordOp {n : ℕ} (g : Fin n → Clifford1) :
    Matrix (QubitWord n) (QubitWord n) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, clifford1Op (g i) (x i) (y i)

theorem localCliffordOp_unitary {n : ℕ} (g : Fin n → Clifford1) :
    (localCliffordOp g)ᴴ * localCliffordOp g = 1 := by
  ext x y
  have hdag : (localCliffordOp g)ᴴ =
      Matrix.of fun r c : QubitWord n => ∏ i, (clifford1Op (g i))ᴴ (r i) (c i) := by
    ext r c
    simp [Matrix.conjTranspose_apply, localCliffordOp, star_prod]
  rw [hdag, localCliffordOp, tensor_mul_apply]
  simp only [clifford1Op_unitary, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private def pairWordEquiv (n : ℕ) : (QubitWord n × QubitWord n) ≃ (Fin n → Fin 2 × Fin 2) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Appendix A.1 Eqs. (45)–(48): the `n`-qubit local Clifford frame is diagonal in the Pauli
basis with exact eigenvalue `3^{-|supp_LC(v)|}` (and off-diagonal entries zero). -/
theorem localClifford_frameEntry {n : ℕ} (u v : PauliWord n) :
    frameEntry (localCliffordDist n) localCliffordOp u v =
      if u = v then (1 / 3 : ℂ) ^ pauliWeight v else 0 := by
  rw [frameEntry_eq_sum]
  have hfactor (g : Fin n → Clifford1) (x : QubitWord n) :
      (effect (localCliffordOp g) x * pauliOp v).trace *
        ((pauliOp u)ᴴ * effect (localCliffordOp g) x).trace =
      ∏ i : Fin n,
        (∑ a : Fin 2, ∑ b : Fin 2,
          star (clifford1Op (g i) (x i) a) * clifford1Op (g i) (x i) b *
            pauli1 (v i) b a) *
        (∑ a : Fin 2, ∑ b : Fin 2,
          star (pauli1 (u i) b a) *
            star (clifford1Op (g i) (x i) b) * clifford1Op (g i) (x i) a) := by
    have h1 : (effect (localCliffordOp g) x * pauliOp v).trace =
        ∏ i : Fin n, ∑ a : Fin 2, ∑ b : Fin 2,
          star (clifford1Op (g i) (x i) a) * clifford1Op (g i) (x i) b *
            pauli1 (v i) b a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, effect, localCliffordOp, pauliOp,
        Matrix.of_apply, star_prod]
      have hpair : (∑ a : QubitWord n, ∑ b : QubitWord n,
          (∏ i, star (clifford1Op (g i) (x i) (a i))) *
            (∏ i, clifford1Op (g i) (x i) (b i)) * (∏ i, pauli1 (v i) (b i) (a i))) =
        ∑ ab : Fin n → Fin 2 × Fin 2, ∏ i : Fin n,
          star (clifford1Op (g i) (x i) (ab i).1) *
            clifford1Op (g i) (x i) (ab i).2 * pauli1 (v i) (ab i).2 (ab i).1 := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (pairWordEquiv n) _ _ fun p => ?_
        simp only [← Finset.prod_mul_distrib, pairWordEquiv]
        rfl
      rw [hpair]
      have hprod := Finset.prod_univ_sum
        (t := fun _ : Fin n => (Finset.univ : Finset (Fin 2 × Fin 2)))
        (f := fun (i : Fin n) (ab : Fin 2 × Fin 2) =>
          star (clifford1Op (g i) (x i) ab.1) *
            clifford1Op (g i) (x i) ab.2 * pauli1 (v i) ab.2 ab.1)
      simpa only [Fintype.piFinset_univ, Fintype.sum_prod_type] using hprod.symm
    have h2 : ((pauliOp u)ᴴ * effect (localCliffordOp g) x).trace =
        ∏ i : Fin n, ∑ a : Fin 2, ∑ b : Fin 2,
          star (pauli1 (u i) b a) *
            star (clifford1Op (g i) (x i) b) * clifford1Op (g i) (x i) a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        effect, localCliffordOp, pauliOp, Matrix.of_apply, star_prod]
      have hpair : (∑ a : QubitWord n, ∑ b : QubitWord n,
          (∏ i, star (pauli1 (u i) (b i) (a i))) *
            ((∏ i, star (clifford1Op (g i) (x i) (b i))) *
              (∏ i, clifford1Op (g i) (x i) (a i)))) =
        ∑ ab : Fin n → Fin 2 × Fin 2, ∏ i : Fin n,
          star (pauli1 (u i) (ab i).2 (ab i).1) *
            star (clifford1Op (g i) (x i) (ab i).2) *
            clifford1Op (g i) (x i) (ab i).1 := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (pairWordEquiv n) _ _ fun p => ?_
        simp only [← Finset.prod_mul_distrib, mul_assoc, pairWordEquiv]
        rfl
      rw [hpair]
      have hprod := Finset.prod_univ_sum
        (t := fun _ : Fin n => (Finset.univ : Finset (Fin 2 × Fin 2)))
        (f := fun (i : Fin n) (ab : Fin 2 × Fin 2) =>
          star (pauli1 (u i) ab.2 ab.1) *
            star (clifford1Op (g i) (x i) ab.2) * clifford1Op (g i) (x i) ab.1)
      simpa only [Fintype.piFinset_univ, Fintype.sum_prod_type] using hprod.symm
    rw [h1, h2, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  have hsingle (u1 v1 : Pauli1) :
      (∑ g1 : Clifford1, (1 / 24 : ℂ) * ∑ x1 : Fin 2,
        (∑ a : Fin 2, ∑ b : Fin 2,
          star (clifford1Op g1 x1 a) * clifford1Op g1 x1 b * pauli1 v1 b a) *
        (∑ a : Fin 2, ∑ b : Fin 2,
          star (pauli1 u1 b a) *
            star (clifford1Op g1 x1 b) * clifford1Op g1 x1 a)) / 2 =
      if u1 = v1 then (if u1 = pauliId1 then (1 : ℂ) else (1 / 3 : ℂ)) else 0 := by
    have heq_tw :
        (∑ g1 : Clifford1, (1 / 24 : ℂ) * ∑ x1 : Fin 2,
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (clifford1Op g1 x1 a) * clifford1Op g1 x1 b * pauli1 v1 b a) *
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (pauli1 u1 b a) *
              star (clifford1Op g1 x1 b) * clifford1Op g1 x1 a)) =
        ∑ x1 : Fin 2, twirl2 clifford1Dist clifford1Op (pauli1 v1 ⊗ₖ pauli1 u1) (x1, x1) (x1, x1) := by
      have hdist :
          (∑ g1 : Clifford1, (1 / 24 : ℂ) * ∑ x1 : Fin 2,
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (clifford1Op g1 x1 a) * clifford1Op g1 x1 b * pauli1 v1 b a) *
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (pauli1 u1 b a) *
                star (clifford1Op g1 x1 b) * clifford1Op g1 x1 a)) =
          ∑ g1 : Clifford1, ∑ x1 : Fin 2, (1 / 24 : ℂ) *
            ((∑ a : Fin 2, ∑ b : Fin 2,
              star (clifford1Op g1 x1 a) * clifford1Op g1 x1 b * pauli1 v1 b a) *
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (pauli1 u1 b a) *
                star (clifford1Op g1 x1 b) * clifford1Op g1 x1 a)) :=
        Finset.sum_congr rfl fun g1 _ => Finset.mul_sum _ _ _
      rw [hdist, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      unfold twirl2 clifford1Dist
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      refine Finset.sum_congr rfl fun g1 _ => congrArg ((1 / 24 : ℂ) * ·) ?_
      have hconj_u : ∀ a b : Fin 2, star (pauli1 u1 b a) = pauli1 u1 a b := fun a b => by
        have h := congrFun (congrFun (pauli1_hermitian u1) a) b
        simpa [Matrix.conjTranspose_apply] using h
      simp_rw [hconj_u]
      rw [kron_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [heq_tw]
    have htw := clifford1_twirl_pauli v1 u1
    rw [htw]
    unfold haarTwirl2
    have htr : (pauli1 v1 ⊗ₖ pauli1 u1).trace =
        (if v1 = pauliId1 then (2 : ℂ) else 0) * (if u1 = pauliId1 then (2 : ℂ) else 0) := by
      rw [Matrix.trace_kronecker, pauli1_trace, pauli1_trace]
    have hsw : swapTrace (pauli1 v1 ⊗ₖ pauli1 u1) = if v1 = u1 then (2 : ℂ) else 0 := by
      rw [swapTrace_kron]
      have h := pauli1_hilbertSchmidt v1 u1
      rwa [pauli1_hermitian] at h
    simp only [Fintype.card_fin, Nat.cast_ofNat, htr, hsw, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, swapOp, Matrix.of_apply, Prod.swap_prod_mk, ↓reduceIte,
      Fin.sum_univ_two]
    by_cases huv : u1 = v1
    · subst huv
      simp only [↓reduceIte]
      by_cases hu : u1 = pauliId1
      · simp only [hu, ↓reduceIte]; norm_num
      · simp only [hu, ↓reduceIte]; norm_num
    · have hvu : v1 ≠ u1 := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      have hz : (if v1 = pauliId1 then (2 : ℂ) else 0) * (if u1 = pauliId1 then (2 : ℂ) else 0) = 0 := by
        by_cases hv : v1 = pauliId1
        · have hu : u1 ≠ pauliId1 := fun h => hvu (hv.trans h.symm)
          simp [hv, hu]
        · simp [hv]
      rw [hz]; norm_num
  have htot :
      (∑ g : Fin n → Clifford1,
        (((localCliffordDist n).prob g : ℝ) : ℂ) *
          ∑ x : QubitWord n, ∏ i : Fin n,
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (clifford1Op (g i) (x i) a) * clifford1Op (g i) (x i) b *
                pauli1 (v i) b a) *
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (pauli1 (u i) b a) *
                star (clifford1Op (g i) (x i) b) * clifford1Op (g i) (x i) a)) /
        (2 : ℂ) ^ n =
      ∏ i : Fin n,
        (∑ g1 : Clifford1, (1 / 24 : ℂ) * ∑ x1 : Fin 2,
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (clifford1Op g1 x1 a) * clifford1Op g1 x1 b * pauli1 (v i) b a) *
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (pauli1 (u i) b a) *
              star (clifford1Op g1 x1 b) * clifford1Op g1 x1 a)) / 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hprob (g : Fin n → Clifford1) :
        (((localCliffordDist n).prob g : ℝ) : ℂ) = ∏ _i : Fin n, (1 / 24 : ℂ) := by
      simp [localCliffordDist]
    simp_rw [hprob]
    have hsum_x (g : Fin n → Clifford1) :
        (∑ x : QubitWord n, ∏ i : Fin n,
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (clifford1Op (g i) (x i) a) * clifford1Op (g i) (x i) b *
              pauli1 (v i) b a) *
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (pauli1 (u i) b a) *
              star (clifford1Op (g i) (x i) b) * clifford1Op (g i) (x i) a)) =
        ∏ i : Fin n, ∑ x1 : Fin 2,
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (clifford1Op (g i) x1 a) * clifford1Op (g i) x1 b *
              pauli1 (v i) b a) *
          (∑ a : Fin 2, ∑ b : Fin 2,
            star (pauli1 (u i) b a) *
              star (clifford1Op (g i) x1 b) * clifford1Op (g i) x1 a) := by
      symm
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
          (f := fun (i : Fin n) (x1 : Fin 2) =>
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (clifford1Op (g i) x1 a) * clifford1Op (g i) x1 b *
                pauli1 (v i) b a) *
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (pauli1 (u i) b a) *
                star (clifford1Op (g i) x1 b) * clifford1Op (g i) x1 a)))
    simp_rw [hsum_x, ← Finset.prod_mul_distrib]
    symm
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset Clifford1))
        (f := fun (i : Fin n) (g1 : Clifford1) =>
          (1 / 24 : ℂ) * ∑ x1 : Fin 2,
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (clifford1Op g1 x1 a) * clifford1Op g1 x1 b * pauli1 (v i) b a) *
            (∑ a : Fin 2, ∑ b : Fin 2,
              star (pauli1 (u i) b a) *
                star (clifford1Op g1 x1 b) * clifford1Op g1 x1 a)))
  rw [htot]
  simp_rw [hsingle]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hprod : (∏ i : Fin n, if u i = pauliId1 then (1 : ℂ) else (1 / 3 : ℂ)) =
        ∏ _i ∈ pauliSupport u, (1 / 3 : ℂ) := by
      unfold pauliSupport
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : u i = pauliId1 <;> simp [hi]
    rw [hprod, Finset.prod_const, pauliWeight]
  · rw [ite_eq_right huv]
    have hex : ∃ i, u i ≠ v i := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Local Clifford frame eigenoperator identity: `S_LC(W(v)) = 3^{-|supp_LC(v)|} W(v)`. -/
theorem localClifford_frame_eigen {n : ℕ} (v : PauliWord n) :
    frameOp (localCliffordDist n) localCliffordOp (pauliOp v) =
      ((1 / 3 : ℂ) ^ pauliWeight v) • pauliOp v := by
  rw [pauliOp_expansion (frameOp (localCliffordDist n) localCliffordOp (pauliOp v))]
  rw [Finset.sum_eq_single v]
  · change frameEntry (localCliffordDist n) localCliffordOp v v • pauliOp v = _
    rw [localClifford_frameEntry]
    simp only [↓reduceIte]
  · intro u _ huv
    change frameEntry (localCliffordDist n) localCliffordOp u v • pauliOp u = 0
    rw [localClifford_frameEntry, ite_eq_right huv, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
