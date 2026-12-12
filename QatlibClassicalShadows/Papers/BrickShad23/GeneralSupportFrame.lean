module

public import QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
public import QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # General-support periodic and open brickwork frames (Theorem 1 & Lemma 3)

Formalizes the complete general-support frame diagonalization of one round of a two-local
brickwork circuit on `n = 2(k + 1)` qubits with arbitrary independent 2-qubit unitary 2-design
gates ([BrickShad23], §§2.2–3, Theorem 1 Eqs. (8)–(11), Lemma 3 Eqs. (14)–(27)):
1. Proves that the adjoint of any finite unitary 2-design is also a unitary 2-design, and
   specializes Lemma 6 Eqs. (42)–(43) to two-qubit `Brick = Fin 2 × Fin 2` Pauli and projector
   twirls.
2. Constructs the physical `2(k + 1)`-qubit product distributions and unitary layers for both
   periodic and open boundary conditions (in both the paper's Eq. (17)/(20) shifted-first
   orientation and the literal Fig. 1 forward unshifted-first orientation).
3. Proves exact Pauli-basis diagonalization (`frameEntry ... u v = 0` for `u ≠ v`) and exact
   closed-form diagonal eigenvalues via `OpenTransfer.chainMatrix` and `OpenTransfer.openChainVal`
   for EVERY `k : ℕ` and EVERY `v : PauliWord (2 * (k + 1))`:
   - Periodic Theorem 1 Eqs. (9)–(11) holds identically for all `v` (full support `periodicFactor k`,
     non-full support `openRunProduct`).
   - Open Theorem 1 Eqs. (9) & (11) holds identically when both boundary qubits are idle
     (`v 0 = I` and `v (2k+1) = I`), and we prove the exact corrected active-endpoint formula for
     arbitrary `v`.
   - Machine-checks the exact `n = 4` boundary and orientation counterexamples to literal printed
     Theorem 1 Eq. (9): `X⊗I⊗I⊗I` gives `1/5` (shifted-first) and `11/75` (forward Fig. 1) vs.
     printed `1`; `X⊗X⊗I⊗I` gives `9/125` (open shifted-first) vs. printed `13/125`, and
     `13/125` (periodic forward Fig. 1) vs. printed `33/625`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder
open Finset Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer
open QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame

namespace QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame

/-! ## Section 1: Adjoint of a 2-design and two-qubit brick moments -/

private theorem kron_conjTranspose' {J : Type} (A B : Matrix J J ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private theorem swapOp_hermitian (J : Type) [DecidableEq J] : (swapOp J)ᴴ = swapOp J := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.conjTranspose_apply, swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : d = a ∧ c = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (b = c ∧ a = d) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

private theorem swapTrace_conjTranspose {J : Type} [Fintype J]
    (A : Matrix (J × J) (J × J) ℂ) :
    swapTrace Aᴴ = star (swapTrace A) := by
  unfold swapTrace
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.prodComm J J) _ _ fun x => ?_
  simp [Matrix.conjTranspose_apply]

private theorem trace_mul_swapOp {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix (J × J) (J × J) ℂ) :
    (A * swapOp J).trace = swapTrace A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply, swapTrace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x.swap]
  · simp
  · intro y _ hy
    have hne : y.swap ≠ x := fun h => hy (by rw [← h, Prod.swap_swap])
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem haarTwirl2_self_adjoint {J : Type} [Fintype J] [DecidableEq J]
    (X Y : Matrix (J × J) (J × J) ℂ) :
    (Xᴴ * haarTwirl2 Y).trace = ((haarTwirl2 X)ᴴ * Y).trace := by
  unfold haarTwirl2
  dsimp only
  set d : ℂ := (Fintype.card J : ℂ)
  have hd_star : star d = d := by simp [d]
  have hden_star : star (d * (d ^ 2 - 1)) = d * (d ^ 2 - 1) := by
    simp [hd_star]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_one, swapOp_hermitian, smul_eq_mul]
  rw [trace_mul_swapOp Xᴴ]
  have hYsw : (swapOp J * Y).trace = swapTrace Y := by
    rw [Matrix.trace_mul_comm, trace_mul_swapOp]
  rw [hYsw, swapTrace_conjTranspose, Matrix.trace_conjTranspose]
  simp only [star_div₀, star_sub, star_mul', hd_star, hden_star]
  ring

/-- The adjoint ensemble `(μ, U†)` of any finite unitary 2-design `(μ, U)` is also a unitary
2-design. -/
theorem unitary2Design_conjTranspose {J G : Type} [Fintype J] [DecidableEq J] [Fintype G]
    (μ : FinDist G) (U : G → Matrix J J ℂ) (h2 : IsUnitary2Design μ U) :
    IsUnitary2Design μ (fun g => (U g)ᴴ) := by
  refine ⟨fun g => ?_, fun Y => ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (h2.1 g)
  · ext r c
    let X : Matrix (J × J) (J × J) ℂ := Matrix.of fun a b => if a = r ∧ b = c then 1 else 0
    have hpick (M : Matrix (J × J) (J × J) ℂ) : (Xᴴ * M).trace = M r c := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, X,
        Matrix.of_apply]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← hpick (twirl2 μ (fun g => (U g)ᴴ) Y), ← hpick (haarTwirl2 Y)]
    have hadj : (Xᴴ * twirl2 μ (fun g => (U g)ᴴ) Y).trace = ((twirl2 μ U X)ᴴ * Y).trace := by
      unfold twirl2
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hprob : star ((μ.prob g : ℂ)) = (μ.prob g : ℂ) := by simp
      rw [hprob]
      congr 1
      rw [kron_conjTranspose', Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, kron_conjTranspose']
      calc
        (Xᴴ * ((U g)ᴴ ⊗ₖ (U g)ᴴ * Y * (U g ⊗ₖ U g))).trace
            = (((Xᴴ * ((U g)ᴴ ⊗ₖ (U g)ᴴ)) * Y) * (U g ⊗ₖ U g)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((U g ⊗ₖ U g) * ((Xᴴ * ((U g)ᴴ ⊗ₖ (U g)ᴴ)) * Y)).trace := Matrix.trace_mul_comm _ _
        _ = ((U g ⊗ₖ U g) * (Xᴴ * ((U g)ᴴ ⊗ₖ (U g)ᴴ)) * Y).trace := by
              simp only [Matrix.mul_assoc]
    rw [hadj, h2.2 X, haarTwirl2_self_adjoint]

/-- Two-qubit Pauli operator `W(p) ⊗ W(q)` on `Brick = Fin 2 × Fin 2`. -/
def pauliBrick (p q : Pauli1) : Op :=
  Matrix.of fun x y => pauli1 p x.1 y.1 * pauli1 q x.2 y.2

/-- Computational-basis projector `|ab⟩⟨ab|` on `Brick = Fin 2 × Fin 2`. -/
def projBrick (ab : Brick) : Op :=
  Matrix.of fun x y => if x = ab ∧ y = ab then 1 else 0

theorem pauliBrick_hermitian (p q : Pauli1) : (pauliBrick p q)ᴴ = pauliBrick p q := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  have h1 := congrFun (congrFun (pauli1_hermitian p) a1) b1
  have h2 := congrFun (congrFun (pauli1_hermitian q) a2) b2
  simp only [Matrix.conjTranspose_apply] at h1 h2
  simp [pauliBrick, Matrix.conjTranspose_apply, h1, h2]

theorem pauliBrick_trace (p q : Pauli1) :
    (pauliBrick p q).trace =
      if p = pauliId1 ∧ q = pauliId1 then (4 : ℂ) else 0 := by
  have htr : (pauliBrick p q).trace = (pauli1 p).trace * (pauli1 q).trace := by
    simp only [Matrix.trace, Matrix.diag, pauliBrick, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [htr, pauli1_trace, pauli1_trace]
  by_cases hp : p = pauliId1 <;> by_cases hq : q = pauliId1
  all_goals simp [hp, hq]
  all_goals norm_num

theorem pauliBrick_hilbertSchmidt (p1 q1 p2 q2 : Pauli1) :
    ((pauliBrick p1 q1)ᴴ * pauliBrick p2 q2).trace =
      if p1 = p2 ∧ q1 = q2 then (4 : ℂ) else 0 := by
  rw [pauliBrick_hermitian]
  have htr : (pauliBrick p1 q1 * pauliBrick p2 q2).trace =
      ((pauli1 p1)ᴴ * pauli1 p2).trace * ((pauli1 q1)ᴴ * pauli1 q2).trace := by
    rw [pauli1_hermitian, pauli1_hermitian]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliBrick, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => by ring
  rw [htr, pauli1_hilbertSchmidt, pauli1_hilbertSchmidt]
  by_cases hp : p1 = p2 <;> by_cases hq : q1 = q2
  all_goals simp [hp, hq]
  all_goals norm_num

/-- Lemma 6 Eq. (43) specialized to a two-qubit brick: any 2-qubit unitary 2-design maps
`pauliBrick p1 q1 ⊗ pauliBrick p2 q2` to `0` if `(p1,q1) ≠ (p2,q2)`, `1` if both are `I⊗I`,
and `(1/15)(4 F - 1)` otherwise. -/
theorem unitary2Design_brick_pauli {H : Type} [Fintype H]
    (ν : FinDist H) (V : H → Op) (h2 : IsUnitary2Design ν V) (p1 q1 p2 q2 : Pauli1) :
    twirl2 ν V (pauliBrick p1 q1 ⊗ₖ pauliBrick p2 q2) =
      if p1 = p2 ∧ q1 = q2 then
        if p1 = pauliId1 ∧ q1 = pauliId1 then 1
        else (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1)
      else 0 := by
  rw [h2.2 (pauliBrick p1 q1 ⊗ₖ pauliBrick p2 q2)]
  unfold haarTwirl2
  dsimp only
  have hcard : Fintype.card Brick = 4 := by decide
  have htr : (pauliBrick p1 q1 ⊗ₖ pauliBrick p2 q2).trace =
      (if p1 = pauliId1 ∧ q1 = pauliId1 then (4 : ℂ) else 0) *
        (if p2 = pauliId1 ∧ q2 = pauliId1 then (4 : ℂ) else 0) := by
    rw [Matrix.trace_kronecker, pauliBrick_trace, pauliBrick_trace]
  have hsw : swapTrace (pauliBrick p1 q1 ⊗ₖ pauliBrick p2 q2) =
      if p1 = p2 ∧ q1 = q2 then (4 : ℂ) else 0 := by
    unfold swapTrace
    rw [Fintype.sum_prod_type]
    have hmul : (∑ x : Brick, ∑ y : Brick,
        (pauliBrick p1 q1 ⊗ₖ pauliBrick p2 q2) (x, y) (x, y).swap) =
        ((pauliBrick p1 q1)ᴴ * pauliBrick p2 q2).trace := by
      rw [pauliBrick_hermitian]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    rw [hmul, pauliBrick_hilbertSchmidt]
  rw [hcard, htr, hsw]
  by_cases heq : p1 = p2 ∧ q1 = q2
  · rcases heq with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hid : p1 = pauliId1 ∧ q1 = pauliId1
    · simp only [hid]
      norm_num
    · simp only [hid, ↓reduceIte]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  · simp only [heq, ↓reduceIte]
    have hz : (if p1 = pauliId1 ∧ q1 = pauliId1 then (4 : ℂ) else 0) *
        (if p2 = pauliId1 ∧ q2 = pauliId1 then (4 : ℂ) else 0) = 0 := by
      by_cases h1 : p1 = pauliId1 ∧ q1 = pauliId1
      · have h2' : ¬ (p2 = pauliId1 ∧ q2 = pauliId1) := fun h2' =>
          heq ⟨h1.1.trans h2'.1.symm, h1.2.trans h2'.2.symm⟩
        simp [h1, h2']
      · simp [h1]
    rw [hz]
    simp

/-- Lemma 6 Eq. (42) specialized to a two-qubit brick measurement projector `|ab⟩⟨ab|`:
any 2-qubit unitary 2-design satisfies `E[(U† |ab⟩⟨ab| U)⊗²] = (1/20)(1 + F)`. -/
theorem unitary2Design_brick_proj {G : Type} [Fintype G]
    (μ : FinDist G) (U : G → Op) (h2 : IsUnitary2Design μ U) (ab : Brick) :
    twirl2 μ (fun g => (U g)ᴴ) (projBrick ab ⊗ₖ projBrick ab) =
      (1 / 20 : ℂ) • (1 + swapOp Brick) := by
  have h2d := unitary2Design_conjTranspose μ U h2
  have hcard : 2 ≤ Fintype.card Brick := by decide
  have ht : (projBrick ab).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, projBrick, Matrix.of_apply]
    rw [Finset.sum_eq_single ab]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hp : (projBrick ab * projBrick ab).trace = 1 := by
    have hsq : projBrick ab * projBrick ab = projBrick ab := by
      ext x y
      simp only [Matrix.mul_apply, projBrick, Matrix.of_apply]
      rw [Finset.sum_eq_single ab]
      · by_cases hx : x = ab <;> by_cases hy : y = ab <;> simp [hx, hy]
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsq, ht]
  have h42 := unitary2Design_eq42 hcard μ (fun g => (U g)ᴴ) h2d (projBrick ab) ht hp
  have hcard4 : Fintype.card Brick = 4 := by decide
  rw [hcard4] at h42
  convert h42 using 2
  norm_num

/-! ## Section 2: General two-copy trace formula and brickwork layer constructions -/

/-- Two-copy tensor trace formula for `frameEntry` of any two independent unitary layers `A * B`. -/
theorem frameEntry_two_layers {n : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (ν : FinDist H)
    (A : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (B : H → Matrix (QubitWord n) (QubitWord n) ℂ)
    (u v : PauliWord n) :
    frameEntry (μ.independentPair ν) (fun gh => A gh.1 * B gh.2) u v =
      (∑ x : QubitWord n,
        ((twirl2 μ (fun g => (A g)ᴴ)
            (Matrix.of (fun a b : QubitWord n => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
             Matrix.of (fun a b : QubitWord n => if a = x ∧ b = x then (1 : ℂ) else 0))) *
         (twirl2 ν B (pauliOp v ⊗ₖ pauliOp u))).trace) / (2 : ℂ) ^ n := by
  rw [frameEntry_eq_sum]
  congr 1
  simp only [FinDist.independentPair, Fintype.sum_prod_type, Complex.ofReal_mul]
  have hpoint (g : G) (h : H) (x : QubitWord n) :
      (effect (A g * B h) x * pauliOp v).trace *
        ((pauliOp u)ᴴ * effect (A g * B h) x).trace =
      (((A g)ᴴ ⊗ₖ (A g)ᴴ *
          (Matrix.of (fun a b : QubitWord n => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
           Matrix.of (fun a b : QubitWord n => if a = x ∧ b = x then (1 : ℂ) else 0)) *
          ((A g)ᴴ ⊗ₖ (A g)ᴴ)ᴴ) *
        ((B h ⊗ₖ B h) * (pauliOp v ⊗ₖ pauliOp u) * (B h ⊗ₖ B h)ᴴ)).trace := by
    let Px : Matrix (QubitWord n) (QubitWord n) ℂ :=
      Matrix.of fun a b => if a = x ∧ b = x then 1 else 0
    have heff : effect (A g) x = (A g)ᴴ * Px * A g := by
      ext a b
      simp only [effect, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Px]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hz
        simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h1 : (effect (A g * B h) x * pauliOp v).trace =
        (((A g)ᴴ * Px * A g) * (B h * pauliOp v * (B h)ᴴ)).trace := by
      rw [effect_right_mul, heff]
      calc
        ((B h)ᴴ * ((A g)ᴴ * Px * A g) * B h * pauliOp v).trace
            = ((B h)ᴴ * (((A g)ᴴ * Px * A g) * (B h * pauliOp v))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((((A g)ᴴ * Px * A g) * (B h * pauliOp v)) * (B h)ᴴ).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((A g)ᴴ * Px * A g) * (B h * pauliOp v * (B h)ᴴ)).trace := by
              simp only [Matrix.mul_assoc]
    have h2 : ((pauliOp u)ᴴ * effect (A g * B h) x).trace =
        (((A g)ᴴ * Px * A g) * (B h * pauliOp u * (B h)ᴴ)).trace := by
      rw [pauliOp_hermitian, Matrix.trace_mul_comm, effect_right_mul, heff]
      calc
        ((B h)ᴴ * ((A g)ᴴ * Px * A g) * B h * pauliOp u).trace
            = ((B h)ᴴ * (((A g)ᴴ * Px * A g) * (B h * pauliOp u))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((((A g)ᴴ * Px * A g) * (B h * pauliOp u)) * (B h)ᴴ).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((A g)ᴴ * Px * A g) * (B h * pauliOp u * (B h)ᴴ)).trace := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.trace_kronecker]
    congr 1
    rw [kron_conjTranspose', Matrix.conjTranspose_conjTranspose, kron_conjTranspose',
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp_rw [hpoint]
  unfold twirl2
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  let T : G → H → QubitWord n → ℂ := fun g h x =>
    (((A g)ᴴ ⊗ₖ (A g)ᴴ *
        (Matrix.of (fun a b : QubitWord n => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
         Matrix.of (fun a b : QubitWord n => if a = x ∧ b = x then (1 : ℂ) else 0)) *
        ((A g)ᴴ ⊗ₖ (A g)ᴴ)ᴴ) *
      ((B h ⊗ₖ B h) * (pauliOp v ⊗ₖ pauliOp u) * (B h ⊗ₖ B h)ᴴ)).trace
  change (∑ g : G, ∑ h : H, (μ.prob g : ℂ) * (ν.prob h : ℂ) * ∑ x : QubitWord n, T g h x) =
    ∑ x : QubitWord n, ∑ h : H, (ν.prob h : ℂ) * ∑ g : G, (μ.prob g : ℂ) * T g h x
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ h : H, ∑ x : QubitWord n, ∑ g : G, (μ.prob g : ℂ) * (ν.prob h : ℂ) * T g h x
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr rfl fun g _ => by ring

/-- `m`-fold independent product distribution `μ^⊗m` on `Fin m → G`. -/
def prodDist (m : ℕ) {G : Type} [Fintype G] (μ : FinDist G) : FinDist (Fin m → G) where
  prob g := ∏ i : Fin m, μ.prob (g i)
  nonneg g := Finset.prod_nonneg fun i _ => μ.nonneg (g i)
  sum_one := by
    have h := Finset.prod_univ_sum
      (t := fun _ : Fin m => (Finset.univ : Finset G))
      (f := fun (_ : Fin m) (g : G) => μ.prob g)
    simp only [Fintype.piFinset_univ, μ.sum_one, Finset.prod_const_one] at h
    exact h.symm

/-- Unshifted brick index bijection `(Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))`:
brick `i` covers qubits `(2i, 2i+1)`. -/
def unshiftedIdx (k : ℕ) : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun q := (⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩)
  left_inv := fun ⟨⟨i, hi⟩, ⟨b, hb⟩⟩ => by
    ext <;> dsimp <;> omega
  right_inv := fun ⟨q, hq⟩ => by
    ext; dsimp; omega

/-- Periodic shifted brick index bijection `(Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))`:
brick `i` covers qubits `(2i+1, (2i+2) mod (2(k+1)))`. -/
def periodicShiftedIdx (k : ℕ) : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)) where
  toFun p := ⟨(2 * p.1.val + 1 + p.2.val) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩
  invFun q :=
    let r := (q.val + 2 * (k + 1) - 1) % (2 * (k + 1))
    (⟨r / 2, by
        have hr : r < 2 * (k + 1) := Nat.mod_lt _ (by omega)
        omega⟩,
     ⟨r % 2, by omega⟩)
  left_inv := fun ⟨⟨i, hi⟩, ⟨b, hb⟩⟩ => by
    ext <;> dsimp
    · have hlt : 2 * i + b < 2 * (k + 1) := by omega
      have hmod : ((2 * i + 1 + b) % (2 * (k + 1)) + 2 * (k + 1) - 1) % (2 * (k + 1)) = 2 * i + b := by
        by_cases hwrap : 2 * i + 1 + b < 2 * (k + 1)
        · rw [Nat.mod_eq_of_lt hwrap]
          have : 2 * i + 1 + b + 2 * (k + 1) - 1 = (2 * i + b) + 2 * (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have heq : 2 * i + 1 + b = 2 * (k + 1) := by omega
          rw [heq, Nat.mod_self]
          have : 0 + 2 * (k + 1) - 1 = 2 * i + b := by omega
          rw [this, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      omega
    · have hlt : 2 * i + b < 2 * (k + 1) := by omega
      have hmod : ((2 * i + 1 + b) % (2 * (k + 1)) + 2 * (k + 1) - 1) % (2 * (k + 1)) = 2 * i + b := by
        by_cases hwrap : 2 * i + 1 + b < 2 * (k + 1)
        · rw [Nat.mod_eq_of_lt hwrap]
          have : 2 * i + 1 + b + 2 * (k + 1) - 1 = (2 * i + b) + 2 * (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have heq : 2 * i + 1 + b = 2 * (k + 1) := by omega
          rw [heq, Nat.mod_self]
          have : 0 + 2 * (k + 1) - 1 = 2 * i + b := by omega
          rw [this, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      omega
  right_inv := fun ⟨q, hq⟩ => by
    ext; dsimp
    set r := (q + 2 * (k + 1) - 1) % (2 * (k + 1))
    have hdiv : 2 * (r / 2) + 1 + r % 2 = r + 1 := by omega
    rw [hdiv]
    by_cases hq0 : q = 0
    · subst hq0
      have hr : r = 2 * k + 1 := by
        dsimp [r]
        have : 0 + 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hr]
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, Nat.mod_self]
    · have hr : r = q - 1 := by
        dsimp [r]
        have : q + 2 * (k + 1) - 1 = (q - 1) + 2 * (k + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hr]
      have : q - 1 + 1 = q := by omega
      rw [this, Nat.mod_eq_of_lt hq]

/-- Open shifted brick index bijection `(Unit ⊕ (Fin k × Fin 2) ⊕ Unit) ≃ Fin (2 * (k + 1))`:
qubit `0` is the untreated left endpoint, brick `i : Fin k` covers `(2i+1, 2i+2)`, and qubit
`2k+1` is the untreated right endpoint. -/
def openShiftedIdx (k : ℕ) : (Unit ⊕ (Fin k × Fin 2) ⊕ Unit) ≃ Fin (2 * (k + 1)) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl p) => ⟨2 * p.1.val + 1 + p.2.val, by omega⟩
    | Sum.inr (Sum.inr ()) => ⟨2 * k + 1, by omega⟩
  invFun q :=
    if h0 : q.val = 0 then Sum.inl ()
    else if hlast : q.val = 2 * k + 1 then Sum.inr (Sum.inr ())
    else Sum.inr (Sum.inl (⟨(q.val - 1) / 2, by omega⟩, ⟨(q.val - 1) % 2, by omega⟩))
  left_inv := fun s => by
    rcases s with ⟨⟩ | (⟨⟨i, hi⟩, ⟨b, hb⟩⟩ | ⟨⟩)
    · simp
    · have hne0 : 2 * i + 1 + b ≠ 0 := by omega
      have hnel : 2 * i + 1 + b ≠ 2 * k + 1 := by omega
      simp only [hne0, ↓reduceDIte, hnel]
      congr 2
      ext <;> dsimp <;> omega
    · simp
  right_inv := fun ⟨q, hq⟩ => by
    by_cases h0 : q = 0
    · subst h0; simp
    · by_cases hlast : q = 2 * k + 1
      · subst hlast; simp
      · simp only [h0, ↓reduceDIte, hlast]
        ext; dsimp; omega

/-- Helper: build a brick-product unitary on `QubitWord (2 * (k + 1))` from an index bijection
`e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))`. -/
def matchedLayer {k : ℕ} {G : Type} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (U : G → Op) (g : Fin (k + 1) → G) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun x y => ∏ i : Fin (k + 1), U (g i) (x (e (i, 0)), x (e (i, 1))) (y (e (i, 0)), y (e (i, 1)))

/-- Unshifted brick layer acting on `(2i, 2i+1)` for `i : Fin (k + 1)`. -/
def unshiftedLayer {k : ℕ} {G : Type} (U : G → Op) (g : Fin (k + 1) → G) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  matchedLayer (unshiftedIdx k) U g

/-- Periodic shifted brick layer acting on `(2i+1, (2i+2) mod (2(k+1)))` for `i : Fin (k + 1)`. -/
def periodicShiftedLayer {k : ℕ} {H : Type} (V : H → Op) (h : Fin (k + 1) → H) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  matchedLayer (periodicShiftedIdx k) V h

/-- Open shifted brick layer acting on internal pairs `(2i+1, 2i+2)` for `i : Fin k`, leaving
qubits `0` and `2k+1` strictly untouched (identity). -/
def openShiftedLayer {k : ℕ} {H : Type} (V : H → Op) (h : Fin k → H) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun x y =>
    (if x (0 : Fin (2 * (k + 1))) = y (0 : Fin (2 * (k + 1))) then (1 : ℂ) else 0) *
    (∏ i : Fin k, V (h i)
      (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
       x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
      (y (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
       y (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
    (if x ⟨2 * k + 1, by omega⟩ = y ⟨2 * k + 1, by omega⟩ then (1 : ℂ) else 0)

private def wordToBricks {k : ℕ} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1))) :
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
  right_inv f := by
    funext i
    simp

private def wordToOpenBricks (k : ℕ) :
    QubitWord (2 * (k + 1)) ≃ (Fin 2 × (Fin k → Brick) × Fin 2) where
  toFun x := (x (0 : Fin (2 * (k + 1))),
    fun i => (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
              x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))),
    x ⟨2 * k + 1, by omega⟩)
  invFun t q :=
    match (openShiftedIdx k).symm q with
    | Sum.inl () => t.1
    | Sum.inr (Sum.inl (i, b)) => if b = 0 then (t.2.1 i).1 else (t.2.1 i).2
    | Sum.inr (Sum.inr ()) => t.2.2
  left_inv x := by
    funext q
    rcases h : (openShiftedIdx k).symm q with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
    · have hq : q = (0 : Fin (2 * (k + 1))) := by
        have h1 : q = openShiftedIdx k (Sum.inl ()) := by
          have := congrArg (openShiftedIdx k) h
          simpa using this
        exact h1
      dsimp only
      rw [h, hq]
    · have hq : q = openShiftedIdx k (Sum.inr (Sum.inl (i, b))) := by
        have := congrArg (openShiftedIdx k) h
        simpa using this
      fin_cases b <;> simp [hq]
    · have hq : q = ⟨2 * k + 1, by omega⟩ := by
        have h1 : q = openShiftedIdx k (Sum.inr (Sum.inr ())) := by
          have := congrArg (openShiftedIdx k) h
          simpa using this
        exact h1
      dsimp only
      rw [h, hq]
  right_inv := fun ⟨a, f, b⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h0 : (openShiftedIdx k).symm (0 : Fin (2 * (k + 1))) = Sum.inl () := by
        change (openShiftedIdx k).symm (openShiftedIdx k (Sum.inl ())) = Sum.inl ()
        exact (openShiftedIdx k).symm_apply_apply _
      dsimp only
      rw [h0]
    · funext i
      simp
    · have hl : (openShiftedIdx k).symm ⟨2 * k + 1, by omega⟩ = Sum.inr (Sum.inr ()) := by
        change (openShiftedIdx k).symm (openShiftedIdx k (Sum.inr (Sum.inr ()))) = Sum.inr (Sum.inr ())
        exact (openShiftedIdx k).symm_apply_apply _
      dsimp only
      rw [hl]

private def brickProdMat {k : ℕ} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (A : Fin (k + 1) → Op) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun r c => ∏ i : Fin (k + 1), A i (wordToBricks e r i) (wordToBricks e c i)

private theorem brickProdMat_mul {k : ℕ} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (A B : Fin (k + 1) → Op) (x y : QubitWord (2 * (k + 1))) :
    (brickProdMat e A * brickProdMat e B) x y =
      ∏ i : Fin (k + 1), (A i * B i) (wordToBricks e x i) (wordToBricks e y i) := by
  simp only [Matrix.mul_apply, brickProdMat, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.sum_equiv (wordToBricks e) _ (fun f : Fin (k + 1) → Brick =>
    ∏ i, A i (wordToBricks e x i) (f i) * B i (f i) (wordToBricks e y i)) (fun _ => rfl)]
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin (k + 1) => (Finset.univ : Finset Brick))
      (f := fun (i : Fin (k + 1)) (z : Brick) =>
        A i (wordToBricks e x i) z * B i z (wordToBricks e y i)))

theorem matchedLayer_unitary {k : ℕ} {G : Type}
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (U : G → Op) (hU : ∀ g, (U g)ᴴ * U g = 1) (g : Fin (k + 1) → G) :
    (matchedLayer e U g)ᴴ * matchedLayer e U g = 1 := by
  ext x y
  have hdag : (matchedLayer e U g)ᴴ = brickProdMat e (fun i => (U (g i))ᴴ) := by
    ext r c
    simp [Matrix.conjTranspose_apply, matchedLayer, brickProdMat, wordToBricks, star_prod]
  have hml : matchedLayer e U g = brickProdMat e (fun i => U (g i)) := rfl
  rw [hdag, hml, brickProdMat_mul]
  simp only [hU, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    have hne : wordToBricks e x ≠ wordToBricks e y := fun heq => h ((wordToBricks e).injective heq)
    have hex : ∃ i, wordToBricks e x i ≠ wordToBricks e y i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem unshiftedLayer_unitary {k : ℕ} {G : Type} (U : G → Op) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (g : Fin (k + 1) → G) : (unshiftedLayer U g)ᴴ * unshiftedLayer U g = 1 :=
  matchedLayer_unitary (unshiftedIdx k) U hU g

theorem periodicShiftedLayer_unitary {k : ℕ} {H : Type} (V : H → Op) (hV : ∀ h, (V h)ᴴ * V h = 1)
    (h : Fin (k + 1) → H) : (periodicShiftedLayer V h)ᴴ * periodicShiftedLayer V h = 1 :=
  matchedLayer_unitary (periodicShiftedIdx k) V hV h

theorem openShiftedLayer_unitary {k : ℕ} {H : Type} (V : H → Op) (hV : ∀ h, (V h)ᴴ * V h = 1)
    (h : Fin k → H) : (openShiftedLayer V h)ᴴ * openShiftedLayer V h = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, openShiftedLayer, Matrix.of_apply,
    Matrix.one_apply]
  have hrew : (∑ j : QubitWord (2 * (k + 1)),
      star ((if j (0 : Fin (2 * (k + 1))) = x (0 : Fin (2 * (k + 1))) then (1 : ℂ) else 0) *
        (∏ i : Fin k, V (h i)
          (j (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
           j (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
          (x (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
           x (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
        (if j ⟨2 * k + 1, by omega⟩ = x ⟨2 * k + 1, by omega⟩ then (1 : ℂ) else 0)) *
      ((if j (0 : Fin (2 * (k + 1))) = y (0 : Fin (2 * (k + 1))) then (1 : ℂ) else 0) *
        (∏ i : Fin k, V (h i)
          (j (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
           j (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
          (y (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
           y (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
        (if j ⟨2 * k + 1, by omega⟩ = y ⟨2 * k + 1, by omega⟩ then (1 : ℂ) else 0))) =
      ∑ t : Fin 2 × (Fin k → Brick) × Fin 2,
        star ((if t.1 = (wordToOpenBricks k x).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, V (h i) (t.2.1 i) ((wordToOpenBricks k x).2.1 i)) *
          (if t.2.2 = (wordToOpenBricks k x).2.2 then (1 : ℂ) else 0)) *
        ((if t.1 = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, V (h i) (t.2.1 i) ((wordToOpenBricks k y).2.1 i)) *
          (if t.2.2 = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0)) :=
    Fintype.sum_equiv (wordToOpenBricks k) _ _ fun _ => rfl
  rw [hrew, Fintype.sum_prod_type]
  have hsplit :
      (∑ a : Fin 2, ∑ fb : (Fin k → Brick) × Fin 2,
        star ((if a = (wordToOpenBricks k x).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, V (h i) (fb.1 i) ((wordToOpenBricks k x).2.1 i)) *
          (if fb.2 = (wordToOpenBricks k x).2.2 then (1 : ℂ) else 0)) *
        ((if a = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, V (h i) (fb.1 i) ((wordToOpenBricks k y).2.1 i)) *
          (if fb.2 = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0))) =
      ∑ a : Fin 2, ∑ f : Fin k → Brick, ∑ b : Fin 2,
        star ((if a = (wordToOpenBricks k x).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k x).2.1 i)) *
          (if b = (wordToOpenBricks k x).2.2 then (1 : ℂ) else 0)) *
        ((if a = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k y).2.1 i)) *
          (if b = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0)) :=
    Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hsplit]
  have h0 : (∑ a : Fin 2, ∑ f : Fin k → Brick, ∑ b : Fin 2,
      star ((if a = (wordToOpenBricks k x).1 then (1 : ℂ) else 0) *
        (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k x).2.1 i)) *
        (if b = (wordToOpenBricks k x).2.2 then (1 : ℂ) else 0)) *
      ((if a = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
        (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k y).2.1 i)) *
        (if b = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0))) =
      (if (wordToOpenBricks k x).1 = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
      (∏ i : Fin k, ((V (h i))ᴴ * V (h i)) ((wordToOpenBricks k x).2.1 i) ((wordToOpenBricks k y).2.1 i)) *
      (if (wordToOpenBricks k x).2.2 = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0) := by
    rw [Finset.sum_eq_single (wordToOpenBricks k x).1]
    · simp only [↓reduceIte, one_mul, star_mul']
      have hinner (f : Fin k → Brick) :
          (∑ b : Fin 2,
            (star (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k x).2.1 i)) *
              star (if b = (wordToOpenBricks k x).2.2 then (1 : ℂ) else 0)) *
            ((if (wordToOpenBricks k x).1 = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
              (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k y).2.1 i)) *
              (if b = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0))) =
          (if (wordToOpenBricks k x).1 = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
          (∏ i : Fin k, (V (h i))ᴴ ((wordToOpenBricks k x).2.1 i) (f i) *
            V (h i) (f i) ((wordToOpenBricks k y).2.1 i)) *
          (if (wordToOpenBricks k x).2.2 = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single (wordToOpenBricks k x).2.2]
        · simp only [↓reduceIte, star_one, mul_one, star_prod, Matrix.conjTranspose_apply]
          rw [Finset.prod_mul_distrib]
          ring
        · intro b _ hb; simp [hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsum_inner :
          (∑ f : Fin k → Brick, ∑ b : Fin 2,
            (star (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k x).2.1 i)) *
              star (if b = (wordToOpenBricks k x).2.2 then (1 : ℂ) else 0)) *
            ((if (wordToOpenBricks k x).1 = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
              (∏ i : Fin k, V (h i) (f i) ((wordToOpenBricks k y).2.1 i)) *
              (if b = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0))) =
          ∑ f : Fin k → Brick,
            (if (wordToOpenBricks k x).1 = (wordToOpenBricks k y).1 then (1 : ℂ) else 0) *
            (∏ i : Fin k, (V (h i))ᴴ ((wordToOpenBricks k x).2.1 i) (f i) *
              V (h i) (f i) ((wordToOpenBricks k y).2.1 i)) *
            (if (wordToOpenBricks k x).2.2 = (wordToOpenBricks k y).2.2 then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun f _ => hinner f
      rw [hsum_inner, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      have hprod :
          (∏ i : Fin k, ∑ z : Brick,
            (V (h i))ᴴ ((wordToOpenBricks k x).2.1 i) z *
              V (h i) z ((wordToOpenBricks k y).2.1 i)) =
          ∑ f : Fin k → Brick, ∏ i : Fin k,
            (V (h i))ᴴ ((wordToOpenBricks k x).2.1 i) (f i) *
              V (h i) (f i) ((wordToOpenBricks k y).2.1 i) := by
        simpa only [Fintype.piFinset_univ] using
          (Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset Brick))
            (f := fun (i : Fin k) (z : Brick) =>
              (V (h i))ᴴ ((wordToOpenBricks k x).2.1 i) z *
                V (h i) z ((wordToOpenBricks k y).2.1 i)))
      simpa only [Matrix.mul_apply] using hprod.symm
    · intro a _ ha
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h0]
  simp only [hV, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hne : wordToOpenBricks k x ≠ wordToOpenBricks k y :=
      fun heq => hxy ((wordToOpenBricks k).injective heq)
    by_cases h1 : (wordToOpenBricks k x).1 = (wordToOpenBricks k y).1
    · by_cases h3 : (wordToOpenBricks k x).2.2 = (wordToOpenBricks k y).2.2
      · have h2 : (wordToOpenBricks k x).2.1 ≠ (wordToOpenBricks k y).2.1 := fun h2 =>
          hne (Prod.ext h1 (Prod.ext h2 h3))
        have hex : ∃ i, (wordToOpenBricks k x).2.1 i ≠ (wordToOpenBricks k y).2.1 i := by
          by_contra hall; push Not at hall; exact h2 (funext hall)
        rcases hex with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
        ring
      · simp [h3]
    · simp [h1]

/-! ## Section 3: Exact tensor-product twirl contraction on matched layers -/

/-- Single-qubit two-copy swap/identity operator `S^a`: `a = 0 ↦ I₂⊗I₂`, `a = 1 ↦ F₂`. -/
def siteOp (a : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if a = 0 then 1 else swapOp (Fin 2)

private def twoCopyBrickMat {k : ℕ} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (A : Fin (k + 1) → Matrix (Brick × Brick) (Brick × Brick) ℂ) :
    Matrix (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)))
           (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun xy zw => ∏ i : Fin (k + 1),
    A i (wordToBricks e xy.1 i, wordToBricks e xy.2 i)
        (wordToBricks e zw.1 i, wordToBricks e zw.2 i)

private theorem twoCopyBrickMat_mul {k : ℕ} (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (P Q : Fin (k + 1) → Matrix (Brick × Brick) (Brick × Brick) ℂ)
    (xy zw : QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) :
    (twoCopyBrickMat e P * twoCopyBrickMat e Q) xy zw =
      ∏ i : Fin (k + 1),
        (P i * Q i) (wordToBricks e xy.1 i, wordToBricks e xy.2 i)
                    (wordToBricks e zw.1 i, wordToBricks e zw.2 i) := by
  let e2 : (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ≃
      (Fin (k + 1) → Brick × Brick) :=
    { toFun := fun p i => (wordToBricks e p.1 i, wordToBricks e p.2 i)
      invFun := fun f => ((wordToBricks e).symm (fun i => (f i).1),
                          (wordToBricks e).symm (fun i => (f i).2))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun f => by funext i; simp }
  simp only [Matrix.mul_apply, twoCopyBrickMat, Matrix.of_apply, ← Finset.prod_mul_distrib]
  refine (Fintype.sum_equiv e2 _ (fun f : Fin (k + 1) → Brick × Brick =>
    ∏ i, P i (wordToBricks e xy.1 i, wordToBricks e xy.2 i) (f i) *
         Q i (f i) (wordToBricks e zw.1 i, wordToBricks e zw.2 i)) (fun _ => rfl)).trans ?_
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin (k + 1) => (Finset.univ : Finset (Brick × Brick)))
      (f := fun (i : Fin (k + 1)) (z : Brick × Brick) =>
        P i (wordToBricks e xy.1 i, wordToBricks e xy.2 i) z *
        Q i z (wordToBricks e zw.1 i, wordToBricks e zw.2 i)))

/-- Product of `matchedLayer` two-copy twirls factorizes brick-by-brick over independent gates. -/
private theorem matchedLayer_twirl2 {k : ℕ} {G : Type} [Fintype G]
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (μ : FinDist G) (U : G → Op)
    (A : Fin (k + 1) → Matrix (Brick × Brick) (Brick × Brick) ℂ)
    (r1 r2 c1 c2 : QubitWord (2 * (k + 1))) :
    twirl2 (prodDist (k + 1) μ) (fun g => matchedLayer e U g)
      (twoCopyBrickMat e A) (r1, r2) (c1, c2) =
    ∏ i : Fin (k + 1),
      twirl2 μ U (A i)
        (wordToBricks e r1 i, wordToBricks e r2 i)
        (wordToBricks e c1 i, wordToBricks e c2 i) := by
  unfold twirl2 prodDist
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_prod]
  have hsingle (g : Fin (k + 1) → G) :
      ((matchedLayer e U g ⊗ₖ matchedLayer e U g) * twoCopyBrickMat e A *
        (matchedLayer e U g ⊗ₖ matchedLayer e U g)ᴴ) (r1, r2) (c1, c2) =
      ∏ i : Fin (k + 1),
        ((U (g i) ⊗ₖ U (g i)) * A i * (U (g i) ⊗ₖ U (g i))ᴴ)
          (wordToBricks e r1 i, wordToBricks e r2 i)
          (wordToBricks e c1 i, wordToBricks e c2 i) := by
    have hM1 : (matchedLayer e U g ⊗ₖ matchedLayer e U g) =
        twoCopyBrickMat e (fun i => U (g i) ⊗ₖ U (g i)) := by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩
      simp [matchedLayer, twoCopyBrickMat, Matrix.kroneckerMap_apply, wordToBricks,
        Finset.prod_mul_distrib]
    have hM2 : (matchedLayer e U g ⊗ₖ matchedLayer e U g)ᴴ =
        twoCopyBrickMat e (fun i => (U (g i) ⊗ₖ U (g i))ᴴ) := by
      ext u v
      rw [Matrix.conjTranspose_apply, hM1]
      simp [twoCopyBrickMat, star_prod, Matrix.conjTranspose_apply]
    have hleft : twoCopyBrickMat e (fun i => U (g i) ⊗ₖ U (g i)) * twoCopyBrickMat e A =
        twoCopyBrickMat e (fun i => (U (g i) ⊗ₖ U (g i)) * A i) := by
      ext u v; exact twoCopyBrickMat_mul e _ _ u v
    rw [hM2, hM1, hleft]
    exact twoCopyBrickMat_mul e _ _ (r1, r2) (c1, c2)
  simp_rw [hsingle, ← Finset.prod_mul_distrib]
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin (k + 1) => (Finset.univ : Finset G))
      (f := fun (i : Fin (k + 1)) (g1 : G) =>
        (μ.prob g1 : ℂ) *
          ((U g1 ⊗ₖ U g1) * A i * (U g1 ⊗ₖ U g1)ᴴ)
            (wordToBricks e r1 i, wordToBricks e r2 i)
            (wordToBricks e c1 i, wordToBricks e c2 i)))

/-- Same brick-by-brick twirl factorization for the adjoint layer `(matchedLayer e U g)ᴴ`. -/
private theorem matchedLayer_conj_twirl2 {k : ℕ} {G : Type} [Fintype G]
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (μ : FinDist G) (U : G → Op)
    (A : Fin (k + 1) → Matrix (Brick × Brick) (Brick × Brick) ℂ)
    (r1 r2 c1 c2 : QubitWord (2 * (k + 1))) :
    twirl2 (prodDist (k + 1) μ) (fun g => (matchedLayer e U g)ᴴ)
      (twoCopyBrickMat e A) (r1, r2) (c1, c2) =
    ∏ i : Fin (k + 1),
      twirl2 μ (fun g1 => (U g1)ᴴ) (A i)
        (wordToBricks e r1 i, wordToBricks e r2 i)
        (wordToBricks e c1 i, wordToBricks e c2 i) := by
  have hconj : (fun g => (matchedLayer e U g)ᴴ) =
      (fun g => matchedLayer e (fun g1 => (U g1)ᴴ) g) := by
    funext g; ext x y
    simp [Matrix.conjTranspose_apply, matchedLayer, star_prod]
  rw [hconj]
  exact matchedLayer_twirl2 e μ (fun g1 => (U g1)ᴴ) A r1 r2 c1 c2

private def twoCopyOpenMat (k : ℕ)
    (AL AR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (AM : Fin k → Matrix (Brick × Brick) (Brick × Brick) ℂ) :
    Matrix (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)))
           (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun xy zw =>
    AL ((wordToOpenBricks k xy.1).1, (wordToOpenBricks k xy.2).1)
       ((wordToOpenBricks k zw.1).1, (wordToOpenBricks k zw.2).1) *
    (∏ i : Fin k,
      AM i ((wordToOpenBricks k xy.1).2.1 i, (wordToOpenBricks k xy.2).2.1 i)
           ((wordToOpenBricks k zw.1).2.1 i, (wordToOpenBricks k zw.2).2.1 i)) *
    AR ((wordToOpenBricks k xy.1).2.2, (wordToOpenBricks k xy.2).2.2)
       ((wordToOpenBricks k zw.1).2.2, (wordToOpenBricks k zw.2).2.2)

private theorem twoCopyOpenMat_mul (k : ℕ)
    (PL QL PR QR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (PM QM : Fin k → Matrix (Brick × Brick) (Brick × Brick) ℂ)
    (xy zw : QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) :
    (twoCopyOpenMat k PL PR PM * twoCopyOpenMat k QL QR QM) xy zw =
      (PL * QL) ((wordToOpenBricks k xy.1).1, (wordToOpenBricks k xy.2).1)
                ((wordToOpenBricks k zw.1).1, (wordToOpenBricks k zw.2).1) *
      (∏ i : Fin k,
        (PM i * QM i) ((wordToOpenBricks k xy.1).2.1 i, (wordToOpenBricks k xy.2).2.1 i)
                      ((wordToOpenBricks k zw.1).2.1 i, (wordToOpenBricks k zw.2).2.1 i)) *
      (PR * QR) ((wordToOpenBricks k xy.1).2.2, (wordToOpenBricks k xy.2).2.2)
                ((wordToOpenBricks k zw.1).2.2, (wordToOpenBricks k zw.2).2.2) := by
  let e2 : (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ≃
      ((Fin 2 × Fin 2) × (Fin k → Brick × Brick) × (Fin 2 × Fin 2)) :=
    { toFun := fun p =>
        (((wordToOpenBricks k p.1).1, (wordToOpenBricks k p.2).1),
         (fun i => ((wordToOpenBricks k p.1).2.1 i, (wordToOpenBricks k p.2).2.1 i)),
         ((wordToOpenBricks k p.1).2.2, (wordToOpenBricks k p.2).2.2))
      invFun := fun t =>
        ((wordToOpenBricks k).symm (t.1.1, fun i => (t.2.1 i).1, t.2.2.1),
         (wordToOpenBricks k).symm (t.1.2, fun i => (t.2.1 i).2, t.2.2.2))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨⟨a1, a2⟩, f, ⟨b1, b2⟩⟩ => by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        funext i; simp }
  simp only [Matrix.mul_apply, twoCopyOpenMat, Matrix.of_apply]
  refine (Fintype.sum_equiv e2 _
    (fun t =>
      (PL (e2 xy).1 t.1 * (∏ i, PM i ((e2 xy).2.1 i) (t.2.1 i)) * PR (e2 xy).2.2 t.2.2) *
      (QL t.1 (e2 zw).1 * (∏ i, QM i (t.2.1 i) ((e2 zw).2.1 i)) * QR t.2.2 (e2 zw).2.2))
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ tL : Fin 2 × Fin 2, ∑ tMR : (Fin k → Brick × Brick) × (Fin 2 × Fin 2),
        (PL (e2 xy).1 tL * (∏ i, PM i ((e2 xy).2.1 i) (tMR.1 i)) * PR (e2 xy).2.2 tMR.2) *
        (QL tL (e2 zw).1 * (∏ i, QM i (tMR.1 i) ((e2 zw).2.1 i)) * QR tMR.2 (e2 zw).2.2)) =
      ∑ tL : Fin 2 × Fin 2, ∑ tM : Fin k → Brick × Brick, ∑ tR : Fin 2 × Fin 2,
        (PL (e2 xy).1 tL * (∏ i, PM i ((e2 xy).2.1 i) (tM i)) * PR (e2 xy).2.2 tR) *
        (QL tL (e2 zw).1 * (∏ i, QM i (tM i) ((e2 zw).2.1 i)) * QR tR (e2 zw).2.2) :=
    Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hsplit]
  have hrearr :
      (∑ tL : Fin 2 × Fin 2, ∑ tM : Fin k → Brick × Brick, ∑ tR : Fin 2 × Fin 2,
        (PL (e2 xy).1 tL * (∏ i, PM i ((e2 xy).2.1 i) (tM i)) * PR (e2 xy).2.2 tR) *
        (QL tL (e2 zw).1 * (∏ i, QM i (tM i) ((e2 zw).2.1 i)) * QR tR (e2 zw).2.2)) =
      (∑ tL : Fin 2 × Fin 2, PL (e2 xy).1 tL * QL tL (e2 zw).1) *
      (∑ tM : Fin k → Brick × Brick, ∏ i : Fin k,
        PM i ((e2 xy).2.1 i) (tM i) * QM i (tM i) ((e2 zw).2.1 i)) *
      (∑ tR : Fin 2 × Fin 2, PR (e2 xy).2.2 tR * QR tR (e2 zw).2.2) := by
    have hR : (∑ tL : Fin 2 × Fin 2, PL (e2 xy).1 tL * QL tL (e2 zw).1) *
        (∑ tM : Fin k → Brick × Brick, ∏ i : Fin k,
          PM i ((e2 xy).2.1 i) (tM i) * QM i (tM i) ((e2 zw).2.1 i)) *
        (∑ tR : Fin 2 × Fin 2, PR (e2 xy).2.2 tR * QR tR (e2 zw).2.2) =
        ∑ tL : Fin 2 × Fin 2, ∑ tM : Fin k → Brick × Brick, ∑ tR : Fin 2 × Fin 2,
          (PL (e2 xy).1 tL * QL tL (e2 zw).1) *
          (∏ i : Fin k, PM i ((e2 xy).2.1 i) (tM i) * QM i (tM i) ((e2 zw).2.1 i)) *
          (PR (e2 xy).2.2 tR * QR tR (e2 zw).2.2) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun tL _ => ?_
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hR]
    refine Finset.sum_congr rfl fun tL _ => Finset.sum_congr rfl fun tM _ =>
      Finset.sum_congr rfl fun tR _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hrearr]
  congr 2
  dsimp only [e2, Equiv.coe_fn_mk]
  symm
  simpa only [Fintype.piFinset_univ, Matrix.mul_apply] using
    (Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset (Brick × Brick)))
      (f := fun (i : Fin k) (z : Brick × Brick) =>
        PM i ((wordToOpenBricks k xy.1).2.1 i, (wordToOpenBricks k xy.2).2.1 i) z *
        QM i z ((wordToOpenBricks k zw.1).2.1 i, (wordToOpenBricks k zw.2).2.1 i)))

/-- Brick-by-brick twirl factorization for the open shifted layer `openShiftedLayer V h`. -/
private theorem openShiftedLayer_twirl2 {k : ℕ} {H : Type} [Fintype H]
    (ν : FinDist H) (V : H → Op)
    (AL AR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (AM : Fin k → Matrix (Brick × Brick) (Brick × Brick) ℂ)
    (r1 r2 c1 c2 : QubitWord (2 * (k + 1))) :
    twirl2 (prodDist k ν) (fun h => openShiftedLayer V h)
      (twoCopyOpenMat k AL AR AM) (r1, r2) (c1, c2) =
    AL ((wordToOpenBricks k r1).1, (wordToOpenBricks k r2).1)
       ((wordToOpenBricks k c1).1, (wordToOpenBricks k c2).1) *
    (∏ i : Fin k,
      twirl2 ν V (AM i)
        ((wordToOpenBricks k r1).2.1 i, (wordToOpenBricks k r2).2.1 i)
        ((wordToOpenBricks k c1).2.1 i, (wordToOpenBricks k c2).2.1 i)) *
    AR ((wordToOpenBricks k r1).2.2, (wordToOpenBricks k r2).2.2)
       ((wordToOpenBricks k c1).2.2, (wordToOpenBricks k c2).2.2) := by
  unfold twirl2 prodDist
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_prod]
  have hsingle (h : Fin k → H) :
      ((openShiftedLayer V h ⊗ₖ openShiftedLayer V h) * twoCopyOpenMat k AL AR AM *
        (openShiftedLayer V h ⊗ₖ openShiftedLayer V h)ᴴ) (r1, r2) (c1, c2) =
      AL ((wordToOpenBricks k r1).1, (wordToOpenBricks k r2).1)
         ((wordToOpenBricks k c1).1, (wordToOpenBricks k c2).1) *
      (∏ i : Fin k,
        ((V (h i) ⊗ₖ V (h i)) * AM i * (V (h i) ⊗ₖ V (h i))ᴴ)
          ((wordToOpenBricks k r1).2.1 i, (wordToOpenBricks k r2).2.1 i)
          ((wordToOpenBricks k c1).2.1 i, (wordToOpenBricks k c2).2.1 i)) *
      AR ((wordToOpenBricks k r1).2.2, (wordToOpenBricks k r2).2.2)
         ((wordToOpenBricks k c1).2.2, (wordToOpenBricks k c2).2.2) := by
    have hM1 : (openShiftedLayer V h ⊗ₖ openShiftedLayer V h) =
        twoCopyOpenMat k 1 1 (fun i => V (h i) ⊗ₖ V (h i)) := by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩
      simp only [Matrix.kroneckerMap_apply, openShiftedLayer, twoCopyOpenMat, Matrix.of_apply,
        Matrix.one_apply, wordToOpenBricks, Prod.mk.injEq, Finset.prod_mul_distrib]
      by_cases h01 : u1 (0 : Fin (2 * (k + 1))) = v1 (0 : Fin (2 * (k + 1)))
      · by_cases h02 : u2 (0 : Fin (2 * (k + 1))) = v2 (0 : Fin (2 * (k + 1)))
        · by_cases hl1 : u1 ⟨2 * k + 1, by omega⟩ = v1 ⟨2 * k + 1, by omega⟩
          · by_cases hl2 : u2 ⟨2 * k + 1, by omega⟩ = v2 ⟨2 * k + 1, by omega⟩
            · simp [h01, h02, hl1, hl2]
            · simp [hl2]
          · simp [hl1]
        · simp [h02]
      · simp [h01]
    have hM2 : (openShiftedLayer V h ⊗ₖ openShiftedLayer V h)ᴴ =
        twoCopyOpenMat k 1 1 (fun i => (V (h i) ⊗ₖ V (h i))ᴴ) := by
      ext u v
      rw [Matrix.conjTranspose_apply, hM1]
      simp only [twoCopyOpenMat, Matrix.of_apply, star_mul', star_prod, Matrix.one_apply,
        Matrix.conjTranspose_apply]
      by_cases h1 : ((wordToOpenBricks k u.1).1, (wordToOpenBricks k u.2).1) =
          ((wordToOpenBricks k v.1).1, (wordToOpenBricks k v.2).1)
      · have h1s := h1.symm
        by_cases h2 : ((wordToOpenBricks k u.1).2.2, (wordToOpenBricks k u.2).2.2) =
            ((wordToOpenBricks k v.1).2.2, (wordToOpenBricks k v.2).2.2)
        · have h2s := h2.symm
          rw [ite_eq_left h1s, ite_eq_left h1, ite_eq_left h2s, ite_eq_left h2]
          simp
        · have h2s : ((wordToOpenBricks k v.1).2.2, (wordToOpenBricks k v.2).2.2) ≠
              ((wordToOpenBricks k u.1).2.2, (wordToOpenBricks k u.2).2.2) := Ne.symm h2
          rw [ite_eq_right h2s, ite_eq_right h2]
          simp
      · have h1s : ((wordToOpenBricks k v.1).1, (wordToOpenBricks k v.2).1) ≠
            ((wordToOpenBricks k u.1).1, (wordToOpenBricks k u.2).1) := Ne.symm h1
        rw [ite_eq_right h1s, ite_eq_right h1]
        simp
    have hleft : twoCopyOpenMat k 1 1 (fun i => V (h i) ⊗ₖ V (h i)) * twoCopyOpenMat k AL AR AM =
        twoCopyOpenMat k AL AR (fun i => (V (h i) ⊗ₖ V (h i)) * AM i) := by
      ext u v
      simpa only [twoCopyOpenMat, Matrix.of_apply, Matrix.one_mul] using
        twoCopyOpenMat_mul k 1 AL 1 AR (fun i => V (h i) ⊗ₖ V (h i)) AM u v
    rw [hM2, hM1, hleft]
    simpa only [Matrix.mul_one] using
      twoCopyOpenMat_mul k AL 1 AR 1 (fun i => (V (h i) ⊗ₖ V (h i)) * AM i)
        (fun i => (V (h i) ⊗ₖ V (h i))ᴴ) (r1, r2) (c1, c2)
  simp_rw [hsingle]
  have hpull :
      (∑ h : Fin k → H,
        (∏ i : Fin k, (ν.prob (h i) : ℂ)) *
          (AL ((wordToOpenBricks k r1).1, (wordToOpenBricks k r2).1)
              ((wordToOpenBricks k c1).1, (wordToOpenBricks k c2).1) *
            (∏ i : Fin k,
              ((V (h i) ⊗ₖ V (h i)) * AM i * (V (h i) ⊗ₖ V (h i))ᴴ)
                ((wordToOpenBricks k r1).2.1 i, (wordToOpenBricks k r2).2.1 i)
                ((wordToOpenBricks k c1).2.1 i, (wordToOpenBricks k c2).2.1 i)) *
            AR ((wordToOpenBricks k r1).2.2, (wordToOpenBricks k r2).2.2)
               ((wordToOpenBricks k c1).2.2, (wordToOpenBricks k c2).2.2))) =
      AL ((wordToOpenBricks k r1).1, (wordToOpenBricks k r2).1)
         ((wordToOpenBricks k c1).1, (wordToOpenBricks k c2).1) *
      (∑ h : Fin k → H, ∏ i : Fin k,
        (ν.prob (h i) : ℂ) *
          ((V (h i) ⊗ₖ V (h i)) * AM i * (V (h i) ⊗ₖ V (h i))ᴴ)
            ((wordToOpenBricks k r1).2.1 i, (wordToOpenBricks k r2).2.1 i)
            ((wordToOpenBricks k c1).2.1 i, (wordToOpenBricks k c2).2.1 i)) *
      AR ((wordToOpenBricks k r1).2.2, (wordToOpenBricks k r2).2.2)
         ((wordToOpenBricks k c1).2.2, (wordToOpenBricks k c2).2.2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hpull]
  congr 2
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset H))
      (f := fun (i : Fin k) (h1 : H) =>
        (ν.prob h1 : ℂ) *
          ((V h1 ⊗ₖ V h1) * AM i * (V h1 ⊗ₖ V h1)ᴴ)
            ((wordToOpenBricks k r1).2.1 i, (wordToOpenBricks k r2).2.1 i)
            ((wordToOpenBricks k c1).2.1 i, (wordToOpenBricks k c2).2.1 i)))

/-! ## Section 4: Local site contractions to `stepMatrix` and `endpointVec` -/

private theorem siteOp_siteTrace (a b : Fin 2) :
    (siteOp a * siteOp b).trace = (siteTrace a b : ℂ) := by
  fin_cases a <;> fin_cases b
  all_goals
    simp only [siteOp, swapOp, siteTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

private theorem siteOp_pauli_trace (a : Fin 2) (u v : Pauli1) :
    (siteOp a * (pauli1 v ⊗ₖ pauli1 u)).trace =
      if u = v then (endpointVec (decide (v ≠ pauliId1)) a : ℂ) else 0 := by
  fin_cases a
  · have h0 : siteOp 0 = 1 := rfl
    change (siteOp 0 * (pauli1 v ⊗ₖ pauli1 u)).trace = _
    rw [h0, Matrix.one_mul, Matrix.trace_kronecker, pauli1_trace, pauli1_trace]
    rcases u with ⟨zu, xu⟩; rcases v with ⟨zv, xv⟩
    cases zu <;> cases xu <;> cases zv <;> cases xv
    all_goals simp [pauliId1, endpointVec, bId, bAct]
    all_goals norm_num
  · have h1 : siteOp 1 = swapOp (Fin 2) := by simp [siteOp]
    change (siteOp 1 * (pauli1 v ⊗ₖ pauli1 u)).trace = _
    rw [h1]
    have hsw : (swapOp (Fin 2) * (pauli1 v ⊗ₖ pauli1 u)).trace =
        ((pauli1 v)ᴴ * pauli1 u).trace := by
      rw [Matrix.trace_mul_comm, trace_mul_swapOp, swapTrace, Fintype.sum_prod_type, pauli1_hermitian]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    rw [hsw, pauli1_hilbertSchmidt]
    rcases u with ⟨zu, xu⟩; rcases v with ⟨zv, xv⟩
    cases zu <;> cases xu <;> cases zv <;> cases xv <;>
      simp [pauliId1, endpointVec, bId, bAct]

/-- Two-qubit two-copy operator formed by placing single-qubit two-copy operators `P, Q` on the
left and right qubits of a brick. -/
private def twoSiteBrickMat (P Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Brick × Brick) (Brick × Brick) ℂ :=
  Matrix.of fun xy zw =>
    P (xy.1.1, xy.2.1) (zw.1.1, zw.2.1) * Q (xy.1.2, xy.2.2) (zw.1.2, zw.2.2)

private theorem twoSiteBrickMat_one :
    twoSiteBrickMat 1 1 = (1 : Matrix (Brick × Brick) (Brick × Brick) ℂ) := by
  ext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
  simp only [twoSiteBrickMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a1 = c1 ∧ b1 = d1 <;> by_cases h2 : a2 = c2 ∧ b2 = d2 <;> simp [h1, h2]
  all_goals tauto

private theorem twoSiteBrickMat_swap :
    twoSiteBrickMat (swapOp (Fin 2)) (swapOp (Fin 2)) = swapOp Brick := by
  ext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
  simp only [twoSiteBrickMat, swapOp, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h1 : b1 = c1 ∧ a1 = d1 <;> by_cases h2 : b2 = c2 ∧ a2 = d2 <;> simp [h1, h2]
  all_goals tauto

private theorem twoSiteBrickMat_trace (P1 Q1 P2 Q2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (twoSiteBrickMat P1 Q1 * twoSiteBrickMat P2 Q2).trace =
      (P1 * P2).trace * (Q1 * Q2).trace := by
  let eB : (Brick × Brick) ≃ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
    { toFun := fun xy => ((xy.1.1, xy.2.1), (xy.1.2, xy.2.2))
      invFun := fun pq => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, twoSiteBrickMat, Matrix.of_apply]
  refine (Fintype.sum_equiv eB _ (fun pq => ∑ rs : Brick × Brick,
    (P1 pq.1 (eB rs).1 * Q1 pq.2 (eB rs).2) * (P2 (eB rs).1 pq.1 * Q2 (eB rs).2 pq.2))
    (fun _ => rfl)).trans ?_
  have hinner (pq : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
      (∑ rs : Brick × Brick,
        (P1 pq.1 (eB rs).1 * Q1 pq.2 (eB rs).2) * (P2 (eB rs).1 pq.1 * Q2 (eB rs).2 pq.2)) =
      (∑ r : Fin 2 × Fin 2, P1 pq.1 r * P2 r pq.1) *
        (∑ s : Fin 2 × Fin 2, Q1 pq.2 s * Q2 s pq.2) := by
    refine (Fintype.sum_equiv eB _ (fun rs =>
      (P1 pq.1 rs.1 * Q1 pq.2 rs.2) * (P2 rs.1 pq.1 * Q2 rs.2 pq.2)) (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]

/-- Local 2-qubit brick contraction between first-layer swap choices `(a, b)` and second-layer
twirl operator `Q(active)` yields `stepMatrix active a b`. -/
private theorem brick_step_contraction (active : Bool) (a b : Fin 2) :
    (1 / 20 : ℂ) *
      (twoSiteBrickMat (siteOp a) (siteOp b) *
        (if active then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1)).trace =
      (stepMatrix active a b : ℂ) := by
  have hs0 : siteOp 0 = 1 := rfl
  have hs1 : siteOp 1 = swapOp (Fin 2) := by simp [siteOp]
  cases active
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← twoSiteBrickMat_one, ← hs0, twoSiteBrickMat_trace, siteOp_siteTrace, siteOp_siteTrace]
    fin_cases a <;> fin_cases b <;>
      norm_num [stepMatrix, bId, siteTrace, Matrix.vecMulVec_apply]
  · simp only [↓reduceIte, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul]
    rw [← twoSiteBrickMat_swap, ← twoSiteBrickMat_one, ← hs0, ← hs1,
      twoSiteBrickMat_trace, twoSiteBrickMat_trace,
      siteOp_siteTrace, siteOp_siteTrace, siteOp_siteTrace, siteOp_siteTrace]
    fin_cases a <;> fin_cases b <;>
      norm_num [stepMatrix, transfer_entries, siteTrace]

private theorem twoCopyBrickMat_trace {k : ℕ}
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (P Q : Fin (k + 1) → Matrix (Brick × Brick) (Brick × Brick) ℂ) :
    (twoCopyBrickMat e P * twoCopyBrickMat e Q).trace =
      ∏ i : Fin (k + 1), (P i * Q i).trace := by
  let e2 : (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ≃
      (Fin (k + 1) → Brick × Brick) :=
    { toFun := fun p i => (wordToBricks e p.1 i, wordToBricks e p.2 i)
      invFun := fun f => ((wordToBricks e).symm (fun i => (f i).1),
                          (wordToBricks e).symm (fun i => (f i).2))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun f => by funext i; simp }
  simp only [Matrix.trace, Matrix.diag]
  have hdiag (xy : QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) :
      (twoCopyBrickMat e P * twoCopyBrickMat e Q) xy xy =
        ∏ i : Fin (k + 1), (P i * Q i) (e2 xy i) (e2 xy i) :=
    twoCopyBrickMat_mul e P Q xy xy
  simp_rw [hdiag]
  refine (Fintype.sum_equiv e2 _ (fun f : Fin (k + 1) → Brick × Brick =>
    ∏ i : Fin (k + 1), (P i * Q i) (f i) (f i)) (fun _ => rfl)).trans ?_
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin (k + 1) => (Finset.univ : Finset (Brick × Brick)))
      (f := fun (i : Fin (k + 1)) (z : Brick × Brick) => (P i * Q i) z z))

private theorem twoCopyOpenMat_trace (k : ℕ)
    (PL PR QL QR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (PM QM : Fin k → Matrix (Brick × Brick) (Brick × Brick) ℂ) :
    (twoCopyOpenMat k PL PR PM * twoCopyOpenMat k QL QR QM).trace =
      (PL * QL).trace * (∏ i : Fin k, (PM i * QM i).trace) * (PR * QR).trace := by
  let e2 : (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ≃
      ((Fin 2 × Fin 2) × (Fin k → Brick × Brick) × (Fin 2 × Fin 2)) :=
    { toFun := fun p =>
        (((wordToOpenBricks k p.1).1, (wordToOpenBricks k p.2).1),
         (fun i => ((wordToOpenBricks k p.1).2.1 i, (wordToOpenBricks k p.2).2.1 i)),
         ((wordToOpenBricks k p.1).2.2, (wordToOpenBricks k p.2).2.2))
      invFun := fun t =>
        ((wordToOpenBricks k).symm (t.1.1, fun i => (t.2.1 i).1, t.2.2.1),
         (wordToOpenBricks k).symm (t.1.2, fun i => (t.2.1 i).2, t.2.2.2))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨⟨a1, a2⟩, f, ⟨b1, b2⟩⟩ => by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        funext i; simp }
  simp only [Matrix.trace, Matrix.diag]
  have hdiag (xy : QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) :
      (twoCopyOpenMat k PL PR PM * twoCopyOpenMat k QL QR QM) xy xy =
        (PL * QL) (e2 xy).1 (e2 xy).1 *
        (∏ i : Fin k, (PM i * QM i) ((e2 xy).2.1 i) ((e2 xy).2.1 i)) *
        (PR * QR) (e2 xy).2.2 (e2 xy).2.2 :=
    twoCopyOpenMat_mul k PL QL PR QR PM QM xy xy
  simp_rw [hdiag]
  refine (Fintype.sum_equiv e2 _ (fun t =>
    (PL * QL) t.1 t.1 * (∏ i : Fin k, (PM i * QM i) (t.2.1 i) (t.2.1 i)) *
      (PR * QR) t.2.2 t.2.2) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ tL : Fin 2 × Fin 2, ∑ tMR : (Fin k → Brick × Brick) × (Fin 2 × Fin 2),
        (PL * QL) tL tL * (∏ i : Fin k, (PM i * QM i) (tMR.1 i) (tMR.1 i)) *
          (PR * QR) tMR.2 tMR.2) =
      ∑ tL : Fin 2 × Fin 2, ∑ tM : Fin k → Brick × Brick, ∑ tR : Fin 2 × Fin 2,
        (PL * QL) tL tL * (∏ i : Fin k, (PM i * QM i) (tM i) (tM i)) *
          (PR * QR) tR tR :=
    Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hsplit]
  have hfact :
      (∑ tL : Fin 2 × Fin 2, ∑ tM : Fin k → Brick × Brick, ∑ tR : Fin 2 × Fin 2,
        (PL * QL) tL tL * (∏ i : Fin k, (PM i * QM i) (tM i) (tM i)) *
          (PR * QR) tR tR) =
      (∑ tL : Fin 2 × Fin 2, (PL * QL) tL tL) *
      (∑ tM : Fin k → Brick × Brick, ∏ i : Fin k, (PM i * QM i) (tM i) (tM i)) *
      (∑ tR : Fin 2 × Fin 2, (PR * QR) tR tR) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun tL _ => ?_
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfact]
  congr 2
  symm
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset (Brick × Brick)))
      (f := fun (i : Fin k) (z : Brick × Brick) => (PM i * QM i) z z))

/-! ## Section 4b: 2×2 chain summation identities -/

private theorem sum_open_stepMatrix (k : ℕ) (f : Fin k → Bool) (bL bR : Fin 2 → ℝ) :
    (∑ a : Fin (k + 1) → Fin 2,
      bL (a 0) * (∏ i : Fin k, stepMatrix (f i) (a i.castSucc) (a i.succ)) *
        bR (a (Fin.last k))) =
    bL ⬝ᵥ (chainMatrix (List.ofFn f)).mulVec bR := by
  induction k generalizing bL with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, List.ofFn_zero, chainMatrix,
      Matrix.one_mulVec, dotProduct]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ (fun x => bL x * bR x) fun a => ?_
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0]
    rfl
  | succ k ih =>
    let eCons : (Fin (k + 2) → Fin 2) ≃ (Fin 2 × (Fin (k + 1) → Fin 2)) :=
      { toFun := fun a => (a 0, fun j => a j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun a => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨x, g⟩ => by
          refine Prod.ext (by simp) ?_
          funext j; simp }
    refine (Fintype.sum_equiv eCons _ (fun p =>
      bL p.1 * (stepMatrix (f 0) p.1 (p.2 0) *
        ∏ j : Fin k, stepMatrix (f j.succ) (p.2 j.castSucc) (p.2 j.succ)) *
        bR (p.2 (Fin.last k))) fun a => ?_).trans ?_
    · rw [Fin.prod_univ_succ]
      rfl
    · rw [Fintype.sum_prod_type]
      have hinner (x : Fin 2) :
          (∑ g : Fin (k + 1) → Fin 2,
            bL x * (stepMatrix (f 0) x (g 0) *
              ∏ j : Fin k, stepMatrix (f j.succ) (g j.castSucc) (g j.succ)) *
              bR (g (Fin.last k))) =
          bL x * ((stepMatrix (f 0) * chainMatrix (List.ofFn (fun j : Fin k => f j.succ))).mulVec bR x) := by
        have hpull :
            (∑ g : Fin (k + 1) → Fin 2,
              bL x * (stepMatrix (f 0) x (g 0) *
                ∏ j : Fin k, stepMatrix (f j.succ) (g j.castSucc) (g j.succ)) *
                bR (g (Fin.last k))) =
            bL x * ∑ g : Fin (k + 1) → Fin 2,
              stepMatrix (f 0) x (g 0) *
                (∏ j : Fin k, stepMatrix (f j.succ) (g j.castSucc) (g j.succ)) *
                bR (g (Fin.last k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
        rw [hpull, ih (fun j => f j.succ) (fun y => stepMatrix (f 0) x y)]
        congr 1
        rw [← Matrix.mulVec_mulVec]
        rfl
      simp_rw [hinner]
      rw [List.ofFn_succ, chainMatrix]
      rfl

private theorem sum_periodic_stepMatrix (k : ℕ) (f : Fin (k + 1) → Bool) :
    (∑ a : Fin (k + 1) → Fin 2,
      ∏ i : Fin (k + 1),
        stepMatrix (f i) (a i) (a ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)) =
    (chainMatrix (List.ofFn f)).trace := by
  have hsplit (a : Fin (k + 1) → Fin 2) :
      (∏ i : Fin (k + 1),
        stepMatrix (f i) (a i) (a ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)) =
      ∑ c : Fin 2,
        (if a 0 = c then (1 : ℝ) else 0) *
          (∏ i : Fin k, stepMatrix (f i.castSucc) (a i.castSucc) (a i.succ)) *
          stepMatrix (f (Fin.last k)) (a (Fin.last k)) c := by
    rw [Fin.prod_univ_castSucc]
    have hfirst :
        (∏ i : Fin k,
          stepMatrix (f i.castSucc) (a i.castSucc)
            (a ⟨(i.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)) =
        ∏ i : Fin k, stepMatrix (f i.castSucc) (a i.castSucc) (a i.succ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hidx : (⟨(i.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
          i.succ := by
        ext; dsimp [Fin.castSucc, Fin.succ]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hidx]
    have hlast :
        (⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = 0 := by
      ext; dsimp [Fin.last]
      exact Nat.mod_self (k + 1)
    rw [hfirst, hlast]
    rw [Finset.sum_eq_single (a 0)]
    · simp
    · intro c _ hc
      have hne : a 0 ≠ c := Ne.symm hc
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hterm (c : Fin 2) :
      (∑ a : Fin (k + 1) → Fin 2,
        (if a 0 = c then (1 : ℝ) else 0) *
          (∏ i : Fin k, stepMatrix (f i.castSucc) (a i.castSucc) (a i.succ)) *
          stepMatrix (f (Fin.last k)) (a (Fin.last k)) c) =
      (chainMatrix (List.ofFn (fun i : Fin k => f i.castSucc)) *
        stepMatrix (f (Fin.last k))) c c := by
    rw [sum_open_stepMatrix k (fun i => f i.castSucc)
      (fun x => if x = c then 1 else 0)
      (fun y => stepMatrix (f (Fin.last k)) y c)]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  have hlist : List.ofFn f = List.ofFn (fun i : Fin k => f i.castSucc) ++ [f (Fin.last k)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  rw [hlist, chainMatrix_append]
  simp only [chainMatrix, Matrix.mul_one, Matrix.trace, Matrix.diag]

/-! ## Section 5: General-support periodic & open brickwork frames (Theorem 1 & Lemma 3) -/

/-- `2(k + 1)`-qubit operator placing `siteOp (a ⌊q/2⌋)` on every qubit `q`, arising from the
first-layer unshifted 2-design projector twirl. -/
private def unshiftedSiteMat {k : ℕ} (a : Fin (k + 1) → Fin 2) :
    Matrix (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)))
           (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun xy zw =>
    ∏ q : Fin (2 * (k + 1)),
      siteOp (a ⟨q.val / 2, by omega⟩) (xy.1 q, xy.2 q) (zw.1 q, zw.2 q)

/-- Exact first-layer unshifted reduction: for any 2-qubit 2-design `(μ, U)` on the measurement
layer and any independent second layer `(νL, B)`, `frameEntry` equals the swap-configuration sum
of `(1/20)^(k+1) Tr(unshiftedSiteMat a · twirl2 νL B (W(v) ⊗ W(u)))`. -/
private theorem frameEntry_unshifted_first {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (νL : FinDist H) (B : H → Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (u v : PauliWord (2 * (k + 1))) :
    frameEntry ((prodDist (k + 1) μ).independentPair νL)
        (fun gh => unshiftedLayer U gh.1 * B gh.2) u v =
      ∑ a : Fin (k + 1) → Fin 2,
        (1 / 20 : ℂ) ^ (k + 1) *
          (unshiftedSiteMat a * twirl2 νL B (pauliOp v ⊗ₖ pauliOp u)).trace := by
  rw [frameEntry_two_layers]
  have hproj_mat (x : QubitWord (2 * (k + 1))) :
      (Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
       Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0)) =
      twoCopyBrickMat (unshiftedIdx k)
        (fun j => projBrick (wordToBricks (unshiftedIdx k) x j) ⊗ₖ
                  projBrick (wordToBricks (unshiftedIdx k) x j)) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.kroneckerMap_apply, twoCopyBrickMat, Matrix.of_apply, projBrick]
    by_cases h : (r1 = x ∧ c1 = x) ∧ (r2 = x ∧ c2 = x)
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      simp
    · have hl : (if r1 = x ∧ c1 = x then (1 : ℂ) else 0) *
          (if r2 = x ∧ c2 = x then (1 : ℂ) else 0) = 0 := by
        by_cases h1 : r1 = x ∧ c1 = x
        · have h2 : ¬ (r2 = x ∧ c2 = x) := fun h2 => h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hl]
      symm
      have hex : ∃ j : Fin (k + 1),
          ¬ ((wordToBricks (unshiftedIdx k) r1 j = wordToBricks (unshiftedIdx k) x j ∧
              wordToBricks (unshiftedIdx k) c1 j = wordToBricks (unshiftedIdx k) x j) ∧
             (wordToBricks (unshiftedIdx k) r2 j = wordToBricks (unshiftedIdx k) x j ∧
              wordToBricks (unshiftedIdx k) c2 j = wordToBricks (unshiftedIdx k) x j)) := by
        by_contra hall
        push Not at hall
        exact h ⟨⟨(wordToBricks (unshiftedIdx k)).injective (funext fun j => (hall j).1.1),
                  (wordToBricks (unshiftedIdx k)).injective (funext fun j => (hall j).1.2)⟩,
                 ⟨(wordToBricks (unshiftedIdx k)).injective (funext fun j => (hall j).2.1),
                  (wordToBricks (unshiftedIdx k)).injective (funext fun j => (hall j).2.2)⟩⟩
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases h1 : wordToBricks (unshiftedIdx k) r1 j = wordToBricks (unshiftedIdx k) x j ∧
          wordToBricks (unshiftedIdx k) c1 j = wordToBricks (unshiftedIdx k) x j
      · have h2 : ¬ (wordToBricks (unshiftedIdx k) r2 j = wordToBricks (unshiftedIdx k) x j ∧
            wordToBricks (unshiftedIdx k) c2 j = wordToBricks (unshiftedIdx k) x j) :=
          fun h2 => hj ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  have htw_const (x : QubitWord (2 * (k + 1))) :
      twirl2 (prodDist (k + 1) μ) (fun g => (unshiftedLayer U g)ᴴ)
        (Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
         Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0)) =
      twoCopyBrickMat (unshiftedIdx k) (fun _ => (1 / 20 : ℂ) • (1 + swapOp Brick)) := by
    rw [hproj_mat x]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    change twirl2 (prodDist (k + 1) μ) (fun g => (matchedLayer (unshiftedIdx k) U g)ᴴ) _ _ _ = _
    rw [matchedLayer_conj_twirl2]
    simp only [twoCopyBrickMat, Matrix.of_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [unitary2Design_brick_proj μ U h2U]
  simp_rw [htw_const]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (QubitWord (2 * (k + 1))) = 2 ^ (2 * (k + 1)) := by
    simp [QubitWord]
  rw [hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2ne : ((2 : ℂ) ^ (2 * (k + 1))) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ h2ne]
  have hexpand :
      twoCopyBrickMat (unshiftedIdx k) (fun _ => (1 / 20 : ℂ) • (1 + swapOp Brick)) =
      ∑ a : Fin (k + 1) → Fin 2, ((1 / 20 : ℂ) ^ (k + 1)) • unshiftedSiteMat a := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [twoCopyBrickMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply]
    have hbrick (j : Fin (k + 1)) :
        ((1 / 20 : ℂ) * ((1 : Matrix (Brick × Brick) (Brick × Brick) ℂ)
            (wordToBricks (unshiftedIdx k) r1 j, wordToBricks (unshiftedIdx k) r2 j)
            (wordToBricks (unshiftedIdx k) c1 j, wordToBricks (unshiftedIdx k) c2 j) +
          swapOp Brick
            (wordToBricks (unshiftedIdx k) r1 j, wordToBricks (unshiftedIdx k) r2 j)
            (wordToBricks (unshiftedIdx k) c1 j, wordToBricks (unshiftedIdx k) c2 j))) =
        ∑ s : Fin 2, (1 / 20 : ℂ) *
          (siteOp s (r1 (unshiftedIdx k (j, 0)), r2 (unshiftedIdx k (j, 0)))
                    (c1 (unshiftedIdx k (j, 0)), c2 (unshiftedIdx k (j, 0))) *
           siteOp s (r1 (unshiftedIdx k (j, 1)), r2 (unshiftedIdx k (j, 1)))
                    (c1 (unshiftedIdx k (j, 1)), c2 (unshiftedIdx k (j, 1)))) := by
      rw [Fin.sum_univ_two, ← mul_add]
      congr 1
      have h0 : siteOp 0 = 1 := rfl
      have h1 : siteOp 1 = swapOp (Fin 2) := by simp [siteOp]
      rw [h0, h1]
      have h1m := congrFun (congrFun twoSiteBrickMat_one
        (wordToBricks (unshiftedIdx k) r1 j, wordToBricks (unshiftedIdx k) r2 j))
        (wordToBricks (unshiftedIdx k) c1 j, wordToBricks (unshiftedIdx k) c2 j)
      have hsw := congrFun (congrFun twoSiteBrickMat_swap
        (wordToBricks (unshiftedIdx k) r1 j, wordToBricks (unshiftedIdx k) r2 j))
        (wordToBricks (unshiftedIdx k) c1 j, wordToBricks (unshiftedIdx k) c2 j)
      rw [← h1m, ← hsw]
      rfl
    simp_rw [hbrick]
    have hprod := Finset.prod_univ_sum
      (t := fun _ : Fin (k + 1) => (Finset.univ : Finset (Fin 2)))
      (f := fun (j : Fin (k + 1)) (s : Fin 2) =>
        (1 / 20 : ℂ) *
          (siteOp s (r1 (unshiftedIdx k (j, 0)), r2 (unshiftedIdx k (j, 0)))
                    (c1 (unshiftedIdx k (j, 0)), c2 (unshiftedIdx k (j, 0))) *
           siteOp s (r1 (unshiftedIdx k (j, 1)), r2 (unshiftedIdx k (j, 1)))
                    (c1 (unshiftedIdx k (j, 1)), c2 (unshiftedIdx k (j, 1)))))
    simp only [Fintype.piFinset_univ] at hprod
    rw [hprod]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    unfold unshiftedSiteMat
    simp only [Matrix.of_apply]
    symm
    refine (Fintype.prod_equiv (unshiftedIdx k).symm _ (fun p : Fin (k + 1) × Fin 2 =>
      siteOp (a p.1) (r1 (unshiftedIdx k p), r2 (unshiftedIdx k p))
                     (c1 (unshiftedIdx k p), c2 (unshiftedIdx k p))) fun q => ?_).trans ?_
    · have hq : unshiftedIdx k ((unshiftedIdx k).symm q) = q := (unshiftedIdx k).apply_symm_apply q
      have hfst : ((unshiftedIdx k).symm q).1 = ⟨q.val / 2, by omega⟩ := rfl
      rw [hq, hfst]
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => Fin.prod_univ_two _
  rw [hexpand, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem unshiftedSiteMat_eq_periodic {k : ℕ} (a : Fin (k + 1) → Fin 2) :
    unshiftedSiteMat a =
      twoCopyBrickMat (periodicShiftedIdx k) (fun i =>
        twoSiteBrickMat (siteOp (a i))
          (siteOp (a ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩))) := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [unshiftedSiteMat, twoCopyBrickMat, twoSiteBrickMat, Matrix.of_apply, wordToBricks]
  refine (Fintype.prod_equiv (periodicShiftedIdx k).symm _ (fun p : Fin (k + 1) × Fin 2 =>
    siteOp (a ⟨(periodicShiftedIdx k p).val / 2, by omega⟩)
      (r1 (periodicShiftedIdx k p), r2 (periodicShiftedIdx k p))
      (c1 (periodicShiftedIdx k p), c2 (periodicShiftedIdx k p))) fun q => ?_).trans ?_
  · have hq : periodicShiftedIdx k ((periodicShiftedIdx k).symm q) = q :=
      (periodicShiftedIdx k).apply_symm_apply q
    simp [hq]
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_two]
    have h0 : (⟨(periodicShiftedIdx k (i, 0)).val / 2, by omega⟩ : Fin (k + 1)) = i := by
      ext; dsimp [periodicShiftedIdx]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have h1 : (⟨(periodicShiftedIdx k (i, 1)).val / 2, by omega⟩ : Fin (k + 1)) =
        ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp [periodicShiftedIdx]
      by_cases hilt : i.val < k
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · have hik : i.val = k := by omega
        rw [hik, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.mod_self, Nat.mod_self]
    rw [h0, h1]
    rfl

private theorem unshiftedSiteMat_eq_open {k : ℕ} (a : Fin (k + 1) → Fin 2) :
    unshiftedSiteMat a =
      twoCopyOpenMat k (siteOp (a 0)) (siteOp (a (Fin.last k)))
        (fun i : Fin k => twoSiteBrickMat (siteOp (a i.castSucc)) (siteOp (a i.succ))) := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [unshiftedSiteMat, twoCopyOpenMat, twoSiteBrickMat, Matrix.of_apply, wordToOpenBricks,
    Equiv.coe_fn_mk]
  refine (Fintype.prod_equiv (openShiftedIdx k).symm _ (fun s : Unit ⊕ (Fin k × Fin 2) ⊕ Unit =>
    siteOp (a ⟨(openShiftedIdx k s).val / 2, by omega⟩)
      (r1 (openShiftedIdx k s), r2 (openShiftedIdx k s))
      (c1 (openShiftedIdx k s), c2 (openShiftedIdx k s))) fun q => ?_).trans ?_
  · have hq : openShiftedIdx k ((openShiftedIdx k).symm q) = q :=
      (openShiftedIdx k).apply_symm_apply q
    simp [hq]
  · simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
    have hL : (⟨(openShiftedIdx k (Sum.inl ())).val / 2, by omega⟩ : Fin (k + 1)) = 0 := by
      ext; simp [openShiftedIdx]
    have hR : (⟨(openShiftedIdx k (Sum.inr (Sum.inr ()))).val / 2, by omega⟩ : Fin (k + 1)) =
        Fin.last k := by
      ext; change (2 * k + 1) / 2 = k; omega
    have hM : (∏ i : Fin k, ∏ b : Fin 2,
        siteOp (a ⟨(openShiftedIdx k (Sum.inr (Sum.inl (i, b)))).val / 2, by omega⟩)
          (r1 (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))),
           r2 (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
          (c1 (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))),
           c2 (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))) =
        ∏ i : Fin k,
          siteOp (a i.castSucc)
            (r1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
             r2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
            (c1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))),
             c2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0))))) *
          siteOp (a i.succ)
            (r1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))),
             r2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
            (c1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))),
             c2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
      have h0 : (⟨(openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))).val / 2, by omega⟩ : Fin (k + 1)) =
          i.castSucc := by ext; change (2 * i.val + 1 + 0) / 2 = i.val; omega
      have h1 : (⟨(openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))).val / 2, by omega⟩ : Fin (k + 1)) =
          i.succ := by ext; change (2 * i.val + 1 + 1) / 2 = i.val + 1; omega
      rw [h0, h1]
    rw [hL, hR, hM]
    change _ * (_ * _) = _ * _ * _
    rw [← mul_assoc]
    rfl

/-- Periodic brickwork product distribution `(μ^⊗(k+1)) × (ν^⊗(k+1))` on `2(k + 1)` qubits. -/
def periodicBrickDist (k : ℕ) {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (ν : FinDist H) : FinDist ((Fin (k + 1) → G) × (Fin (k + 1) → H)) :=
  (prodDist (k + 1) μ).independentPair (prodDist (k + 1) ν)

/-- Periodic brickwork unitary `U_unshifted * V_shifted` (the paper's Eq. (17)/(20) orientation). -/
def periodicBrickOp {k : ℕ} {G H : Type} (U : G → Op) (V : H → Op)
    (gh : (Fin (k + 1) → G) × (Fin (k + 1) → H)) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  unshiftedLayer U gh.1 * periodicShiftedLayer V gh.2

theorem periodicBrickOp_unitary {k : ℕ} {G H : Type}
    (U : G → Op) (V : H → Op)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (hV : ∀ h, (V h)ᴴ * V h = 1)
    (gh : (Fin (k + 1) → G) × (Fin (k + 1) → H)) :
    (periodicBrickOp U V gh)ᴴ * periodicBrickOp U V gh = 1 := by
  unfold periodicBrickOp
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (unshiftedLayer U gh.1)ᴴ,
    unshiftedLayer_unitary U hU gh.1, Matrix.one_mul, periodicShiftedLayer_unitary V hV gh.2]

/-- Eq. (8) periodic second-layer brick support indicator `ṽ_i`: `true` iff `v` acts nontrivially
on at least one qubit of the shifted brick `(2i+1, (2i+2) mod (2(k+1)))`. -/
def periodicSupportBit {k : ℕ} (v : PauliWord (2 * (k + 1))) (i : Fin (k + 1)) : Bool :=
  decide (¬ (v (periodicShiftedIdx k (i, 0)) = pauliId1 ∧
             v (periodicShiftedIdx k (i, 1)) = pauliId1))

/-- Eq. (8) list of periodic second-layer brick support indicators `(ṽ_0, ..., ṽ_k)`. -/
def periodicSupportBits {k : ℕ} (v : PauliWord (2 * (k + 1))) : List Bool :=
  List.ofFn (periodicSupportBit v)

private theorem pauliOp_kron_eq_matched {k : ℕ}
    (e : (Fin (k + 1) × Fin 2) ≃ Fin (2 * (k + 1)))
    (u v : PauliWord (2 * (k + 1))) :
    pauliOp v ⊗ₖ pauliOp u =
      twoCopyBrickMat e (fun i =>
        pauliBrick (v (e (i, 0))) (v (e (i, 1))) ⊗ₖ
        pauliBrick (u (e (i, 0))) (u (e (i, 1)))) := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.kroneckerMap_apply, pauliOp, twoCopyBrickMat, pauliBrick, Matrix.of_apply,
    wordToBricks, Equiv.coe_fn_mk]
  have hword (w : PauliWord (2 * (k + 1))) (r c : QubitWord (2 * (k + 1))) :
      (∏ q : Fin (2 * (k + 1)), pauli1 (w q) (r q) (c q)) =
      ∏ i : Fin (k + 1),
        pauli1 (w (e (i, 0))) (r (e (i, 0))) (c (e (i, 0))) *
        pauli1 (w (e (i, 1))) (r (e (i, 1))) (c (e (i, 1))) := by
    refine (Fintype.prod_equiv e.symm _ (fun p : Fin (k + 1) × Fin 2 =>
      pauli1 (w (e p)) (r (e p)) (c (e p))) fun q => by simp).trans ?_
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_two _
  rw [hword v r1 c1, hword u r2 c2, ← Finset.prod_mul_distrib]

/-- Theorem 1 & Lemma 3 (periodic general support): for EVERY `k : ℕ`, EVERY pair of Pauli words
`u, v : PauliWord (2 * (k + 1))`, and ANY independent 2-qubit unitary 2-designs `(μ, U)` and
`(ν, V)`, the periodic brickwork frame is strictly diagonal in the Pauli basis with exact
eigenvalue `(chainMatrix (periodicSupportBits v)).trace`. -/
theorem periodicBrick_frameEntry {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (u v : PauliWord (2 * (k + 1))) :
    frameEntry (periodicBrickDist k μ ν) (periodicBrickOp U V) u v =
      if u = v then ((chainMatrix (periodicSupportBits v)).trace : ℂ) else 0 := by
  unfold periodicBrickDist periodicBrickOp
  rw [frameEntry_unshifted_first μ U h2U (prodDist (k + 1) ν) (periodicShiftedLayer V) u v]
  have htw : twirl2 (prodDist (k + 1) ν) (periodicShiftedLayer V) (pauliOp v ⊗ₖ pauliOp u) =
      twoCopyBrickMat (periodicShiftedIdx k) (fun i =>
        twirl2 ν V (pauliBrick (v (periodicShiftedIdx k (i, 0))) (v (periodicShiftedIdx k (i, 1))) ⊗ₖ
                    pauliBrick (u (periodicShiftedIdx k (i, 0))) (u (periodicShiftedIdx k (i, 1))))) := by
    rw [pauliOp_kron_eq_matched (periodicShiftedIdx k) u v]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    exact matchedLayer_twirl2 (periodicShiftedIdx k) ν V _ r1 r2 c1 c2
  rw [htw]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hdiag_tw :
        (fun i : Fin (k + 1) =>
          twirl2 ν V
            (pauliBrick (u (periodicShiftedIdx k (i, 0))) (u (periodicShiftedIdx k (i, 1))) ⊗ₖ
             pauliBrick (u (periodicShiftedIdx k (i, 0))) (u (periodicShiftedIdx k (i, 1))))) =
        (fun i : Fin (k + 1) =>
          if periodicSupportBit u i then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1) := by
      funext i
      rw [unitary2Design_brick_pauli ν V h2V]
      simp only [and_self, ↓reduceIte, periodicSupportBit]
      by_cases hid : u (periodicShiftedIdx k (i, 0)) = pauliId1 ∧
          u (periodicShiftedIdx k (i, 1)) = pauliId1 <;> simp [hid]
    rw [hdiag_tw]
    have hterm (a : Fin (k + 1) → Fin 2) :
        (1 / 20 : ℂ) ^ (k + 1) *
          (unshiftedSiteMat a *
            twoCopyBrickMat (periodicShiftedIdx k) (fun i =>
              if periodicSupportBit u i then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1)).trace =
        ((∏ i : Fin (k + 1),
          stepMatrix (periodicSupportBit u i) (a i)
            (a ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) : ℝ) : ℂ) := by
      rw [unshiftedSiteMat_eq_periodic a, twoCopyBrickMat_trace]
      have hpow : (1 / 20 : ℂ) ^ (k + 1) = ∏ _i : Fin (k + 1), (1 / 20 : ℂ) := by
        simp
      rw [hpow, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact brick_step_contraction (periodicSupportBit u i) (a i)
        (a ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, sum_periodic_stepMatrix]
    rfl
  · rw [ite_eq_right huv]
    have hex : ∃ q : Fin (2 * (k + 1)), u q ≠ v q := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    rcases hex with ⟨q, hq⟩
    let p := (periodicShiftedIdx k).symm q
    have hp : periodicShiftedIdx k p = q := (periodicShiftedIdx k).apply_symm_apply q
    have hzero_i :
        twirl2 ν V
          (pauliBrick (v (periodicShiftedIdx k (p.1, 0))) (v (periodicShiftedIdx k (p.1, 1))) ⊗ₖ
           pauliBrick (u (periodicShiftedIdx k (p.1, 0))) (u (periodicShiftedIdx k (p.1, 1)))) = 0 := by
      rw [unitary2Design_brick_pauli ν V h2V]
      have hne : ¬ (v (periodicShiftedIdx k (p.1, 0)) = u (periodicShiftedIdx k (p.1, 0)) ∧
                    v (periodicShiftedIdx k (p.1, 1)) = u (periodicShiftedIdx k (p.1, 1))) := by
        intro h
        rcases p with ⟨i, b⟩
        fin_cases b
        · exact hq (by rw [← hp]; exact h.1.symm)
        · exact hq (by rw [← hp]; exact h.2.symm)
      simp [hne]
    have hmat0 :
        twoCopyBrickMat (periodicShiftedIdx k) (fun i =>
          twirl2 ν V
            (pauliBrick (v (periodicShiftedIdx k (i, 0))) (v (periodicShiftedIdx k (i, 1))) ⊗ₖ
             pauliBrick (u (periodicShiftedIdx k (i, 0))) (u (periodicShiftedIdx k (i, 1))))) = 0 := by
      ext r c
      simp only [twoCopyBrickMat, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
      rw [hzero_i]
      rfl
    rw [hmat0]
    simp

/-- Theorem 1 Eq. (10): when every periodic shifted brick is active, the diagonal frame
eigenvalue equals `periodicFactor k = Σ_pb(2k + 2)`. -/
theorem periodicBrick_theorem1_full {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (v : PauliWord (2 * (k + 1))) (hfull : ∀ i : Fin (k + 1), periodicSupportBit v i = true) :
    frameEntry (periodicBrickDist k μ ν) (periodicBrickOp U V) v v = (periodicFactor k : ℂ) := by
  rw [periodicBrick_frameEntry μ U h2U ν V h2V v v]
  simp only [↓reduceIte]
  have hall : ∀ b ∈ periodicSupportBits v, b = true := by
    intro b hb
    rw [periodicSupportBits, List.mem_ofFn] at hb
    rcases hb with ⟨i, rfl⟩
    exact hfull i
  have hne : periodicSupportBits v ≠ [] := by
    simp [periodicSupportBits]
  have hlen : (periodicSupportBits v).length = k + 1 := by
    simp [periodicSupportBits]
  have htr := (periodic_chain_dichotomy (periodicSupportBits v) hne).2.1 hall
  rw [hlen] at htr
  simpa using congrArg (fun r : ℝ => (r : ℂ)) htr

/-- Theorem 1 Eqs. (9) & (11): whenever at least one periodic shifted brick is inactive
(`periodicSupportBits v = l1 ++ false :: l2`), the diagonal frame eigenvalue factors as the
exact open run product `∏_{l ∈ oneRuns (l2 ++ l1)} Σ_ob(2l + 2)`. -/
theorem periodicBrick_theorem1_runs {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (v : PauliWord (2 * (k + 1))) (l1 l2 : List Bool)
    (hsplit : periodicSupportBits v = l1 ++ false :: l2) :
    frameEntry (periodicBrickDist k μ ν) (periodicBrickOp U V) v v =
      (openRunProduct (l2 ++ l1) : ℂ) := by
  rw [periodicBrick_frameEntry μ U h2U ν V h2V v v]
  simp only [↓reduceIte]
  have hne : periodicSupportBits v ≠ [] := by
    simp [periodicSupportBits]
  exact congrArg (fun r : ℝ => (r : ℂ))
    ((periodic_chain_dichotomy (periodicSupportBits v) hne).2.2 l1 l2 hsplit)

/-- General eigenoperator identity from diagonal `frameEntry`. -/
theorem frameOp_pauli_eigen_of_entry {n : ℕ} {G : Type} [Fintype G]
    (μ : FinDist G) (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (v : PauliWord n) (lam : ℝ)
    (hdiag : ∀ u : PauliWord n, frameEntry μ U u v = if u = v then (lam : ℂ) else 0) :
    frameOp μ U (pauliOp v) = (lam : ℂ) • pauliOp v := by
  rw [pauliOp_expansion (frameOp μ U (pauliOp v))]
  rw [Finset.sum_eq_single v]
  · change frameEntry μ U v v • pauliOp v = _
    rw [hdiag v]
    simp only [↓reduceIte]
  · intro u _ huv
    change frameEntry μ U u v • pauliOp u = 0
    rw [hdiag u, ite_eq_right huv, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- General Eqs. (6)–(7) unbiasedness for any Pauli-diagonal frame with nonzero real eigenvalue `lam`. -/
theorem pauliScore_unbiased_of_entry {n : ℕ} {G : Type} [Fintype G]
    (μ : FinDist G) (U : G → Matrix (QubitWord n) (QubitWord n) ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (ρ : Matrix (QubitWord n) (QubitWord n) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (v : PauliWord n) (lam : ℝ) (hlam : lam ≠ 0)
    (hdiag : ∀ u : PauliWord n, frameEntry μ U u v = if u = v then (lam : ℂ) else 0) :
    (snapshotLaw μ U hU ρ hρ ht).expect (pauliScore U v lam) =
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
      (lam : ℂ) * (pauliOp v * ρ).trace := by
    rw [frameOp_pauli_eigen_of_entry μ U v lam hdiag, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hre_eq : lam * ((pauliOp v * ρ).trace).re =
      ∑ g : G, μ.prob g * ∑ x : QubitWord n,
        ((effect (U g) x * ρ).trace).re * ((pauliOp v * effect (U g) x).trace).re := by
    have h1 := congrArg Complex.re (hS_eig.symm.trans hS)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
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
          (lam⁻¹ * ((pauliOp v * effect (U g) x).trace).re))
        = lam⁻¹ *
            (∑ g : G, μ.prob g * ∑ x : QubitWord n,
              ((effect (U g) x * ρ).trace).re * ((pauliOp v * effect (U g) x).trace).re) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = lam⁻¹ * (lam * ((pauliOp v * ρ).trace).re) := by rw [← hre_eq]
    _ = ((pauliOp v * ρ).trace).re := by rw [← mul_assoc, inv_mul_cancel₀ hlam, one_mul]

/-- Periodic brickwork Pauli eigenoperator identity `S_pb(W(v)) = λ_pb(v) W(v)`. -/
theorem periodicBrick_frame_eigen {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (v : PauliWord (2 * (k + 1))) :
    frameOp (periodicBrickDist k μ ν) (periodicBrickOp U V) (pauliOp v) =
      ((chainMatrix (periodicSupportBits v)).trace : ℂ) • pauliOp v :=
  frameOp_pauli_eigen_of_entry _ _ v _ fun u =>
    periodicBrick_frameEntry μ U h2U ν V h2V u v

/-- Periodic brickwork unbiasedness (Eqs. (6)–(7)): for EVERY Pauli observable `W(v)` and EVERY
density matrix `ρ`, the inverse-eigenvalue snapshot estimator has exact mean `Re Tr(W(v) ρ)`. -/
theorem periodicBrick_pauliScore_unbiased {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (v : PauliWord (2 * (k + 1))) :
    (snapshotLaw (periodicBrickDist k μ ν) (periodicBrickOp U V)
        (periodicBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht).expect
      (pauliScore (periodicBrickOp U V) v (chainMatrix (periodicSupportBits v)).trace) =
      ((pauliOp v * ρ).trace).re := by
  have hne : periodicSupportBits v ≠ [] := by simp [periodicSupportBits]
  have hpos : (chainMatrix (periodicSupportBits v)).trace ≠ 0 :=
    (periodic_chain_pos (periodicSupportBits v) hne).ne'
  exact pauliScore_unbiased_of_entry _ _ (periodicBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht v _
    hpos fun u => periodicBrick_frameEntry μ U h2U ν V h2V u v

/-- Open-boundary brickwork product distribution `(μ^⊗(k+1)) × (ν^⊗k)` on `2(k + 1)` qubits. -/
def openBrickDist (k : ℕ) {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (ν : FinDist H) : FinDist ((Fin (k + 1) → G) × (Fin k → H)) :=
  (prodDist (k + 1) μ).independentPair (prodDist k ν)

/-- Open-boundary brickwork unitary `U_unshifted * V_open_shifted` (paper's Eq. (17)/(20)
orientation, with untreated boundary wires `0` and `2k+1` in the shifted layer). -/
def openBrickOp {k : ℕ} {G H : Type} (U : G → Op) (V : H → Op)
    (gh : (Fin (k + 1) → G) × (Fin k → H)) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  unshiftedLayer U gh.1 * openShiftedLayer V gh.2

theorem openBrickOp_unitary {k : ℕ} {G H : Type}
    (U : G → Op) (V : H → Op)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (hV : ∀ h, (V h)ᴴ * V h = 1)
    (gh : (Fin (k + 1) → G) × (Fin k → H)) :
    (openBrickOp U V gh)ᴴ * openBrickOp U V gh = 1 := by
  unfold openBrickOp
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (unshiftedLayer U gh.1)ᴴ,
    unshiftedLayer_unitary U hU gh.1, Matrix.one_mul, openShiftedLayer_unitary V hV gh.2]

/-- Open-boundary interior shifted brick support indicator `ṽ_i` on `(2i+1, 2i+2)` for `i : Fin k`. -/
def openSupportBit {k : ℕ} (v : PauliWord (2 * (k + 1))) (i : Fin k) : Bool :=
  decide (¬ (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))) = pauliId1 ∧
             v (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))) = pauliId1))

/-- Open-boundary list of interior shifted brick support indicators `(ṽ_0, ..., ṽ_{k-1})`. -/
def openSupportBits {k : ℕ} (v : PauliWord (2 * (k + 1))) : List Bool :=
  List.ofFn (openSupportBit v)

private theorem pauliOp_kron_eq_open {k : ℕ} (u v : PauliWord (2 * (k + 1))) :
    pauliOp v ⊗ₖ pauliOp u =
      twoCopyOpenMat k
        (pauli1 (v (0 : Fin (2 * (k + 1)))) ⊗ₖ pauli1 (u (0 : Fin (2 * (k + 1)))))
        (pauli1 (v ⟨2 * k + 1, by omega⟩) ⊗ₖ pauli1 (u ⟨2 * k + 1, by omega⟩))
        (fun i : Fin k =>
          pauliBrick (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                     (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) ⊗ₖ
          pauliBrick (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                     (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.kroneckerMap_apply, pauliOp, twoCopyOpenMat, pauliBrick, Matrix.of_apply,
    wordToOpenBricks, Equiv.coe_fn_mk]
  have hword (w : PauliWord (2 * (k + 1))) (r c : QubitWord (2 * (k + 1))) :
      (∏ q : Fin (2 * (k + 1)), pauli1 (w q) (r q) (c q)) =
      pauli1 (w (0 : Fin (2 * (k + 1)))) (r (0 : Fin (2 * (k + 1)))) (c (0 : Fin (2 * (k + 1)))) *
      (∏ i : Fin k,
        pauli1 (w (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
               (r (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
               (c (openShiftedIdx k (Sum.inr (Sum.inl (i, 0))))) *
        pauli1 (w (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
               (r (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
               (c (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
      pauli1 (w ⟨2 * k + 1, by omega⟩) (r ⟨2 * k + 1, by omega⟩) (c ⟨2 * k + 1, by omega⟩) := by
    refine (Fintype.prod_equiv (openShiftedIdx k).symm _ (fun s =>
      pauli1 (w (openShiftedIdx k s)) (r (openShiftedIdx k s)) (c (openShiftedIdx k s)))
      fun q => by simp).trans ?_
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
    have hM : (∏ i : Fin k, ∏ b : Fin 2,
        pauli1 (w (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
               (r (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))
               (c (openShiftedIdx k (Sum.inr (Sum.inl (i, b)))))) =
        ∏ i : Fin k,
          pauli1 (w (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (r (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (c (openShiftedIdx k (Sum.inr (Sum.inl (i, 0))))) *
          pauli1 (w (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (r (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (c (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) :=
      Finset.prod_congr rfl fun i _ => Fin.prod_univ_two _
    rw [hM]
    change _ * (_ * _) = _ * _ * _
    rw [← mul_assoc]
    rfl
  rw [hword v r1 c1, hword u r2 c2]
  have hcomb :
      (pauli1 (v (0 : Fin (2 * (k + 1)))) (r1 (0 : Fin (2 * (k + 1)))) (c1 (0 : Fin (2 * (k + 1)))) *
        (∏ i : Fin k,
          pauli1 (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (r1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (c1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0))))) *
          pauli1 (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (r1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (c1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
        pauli1 (v ⟨2 * k + 1, by omega⟩) (r1 ⟨2 * k + 1, by omega⟩) (c1 ⟨2 * k + 1, by omega⟩)) *
      (pauli1 (u (0 : Fin (2 * (k + 1)))) (r2 (0 : Fin (2 * (k + 1)))) (c2 (0 : Fin (2 * (k + 1)))) *
        (∏ i : Fin k,
          pauli1 (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (r2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (c2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0))))) *
          pauli1 (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (r2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (c2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
        pauli1 (u ⟨2 * k + 1, by omega⟩) (r2 ⟨2 * k + 1, by omega⟩) (c2 ⟨2 * k + 1, by omega⟩)) =
      (pauli1 (v (0 : Fin (2 * (k + 1)))) (r1 (0 : Fin (2 * (k + 1)))) (c1 (0 : Fin (2 * (k + 1)))) *
       pauli1 (u (0 : Fin (2 * (k + 1)))) (r2 (0 : Fin (2 * (k + 1)))) (c2 (0 : Fin (2 * (k + 1))))) *
      ((∏ i : Fin k,
          pauli1 (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (r1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (c1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0))))) *
          pauli1 (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (r1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (c1 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) *
       (∏ i : Fin k,
          pauli1 (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (r2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                 (c2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 0))))) *
          pauli1 (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (r2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))
                 (c2 (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))))) *
      (pauli1 (v ⟨2 * k + 1, by omega⟩) (r1 ⟨2 * k + 1, by omega⟩) (c1 ⟨2 * k + 1, by omega⟩) *
       pauli1 (u ⟨2 * k + 1, by omega⟩) (r2 ⟨2 * k + 1, by omega⟩) (c2 ⟨2 * k + 1, by omega⟩)) := by
    ring
  rw [hcomb, ← Finset.prod_mul_distrib]

/-- Open-boundary exact general-support frame diagonalization: for EVERY `k : ℕ`, EVERY pair of
Pauli words `u, v : PauliWord (2 * (k + 1))`, and ANY independent 2-qubit unitary 2-designs
`(μ, U)` and `(ν, V)`, the open brickwork frame is strictly diagonal in the Pauli basis with
exact eigenvalue `openChainVal (v 0 ≠ I) (v (2k+1) ≠ I) (openSupportBits v)`. -/
theorem openBrick_frameEntry {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (u v : PauliWord (2 * (k + 1))) :
    frameEntry (openBrickDist k μ ν) (openBrickOp U V) u v =
      if u = v then
        (openChainVal
          (decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1))
          (decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1))
          (openSupportBits v) : ℂ)
      else 0 := by
  unfold openBrickDist openBrickOp
  rw [frameEntry_unshifted_first μ U h2U (prodDist k ν) (openShiftedLayer V) u v]
  have htw : twirl2 (prodDist k ν) (openShiftedLayer V) (pauliOp v ⊗ₖ pauliOp u) =
      twoCopyOpenMat k
        (pauli1 (v (0 : Fin (2 * (k + 1)))) ⊗ₖ pauli1 (u (0 : Fin (2 * (k + 1)))))
        (pauli1 (v ⟨2 * k + 1, by omega⟩) ⊗ₖ pauli1 (u ⟨2 * k + 1, by omega⟩))
        (fun i : Fin k =>
          twirl2 ν V
            (pauliBrick (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                        (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) ⊗ₖ
             pauliBrick (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                        (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))))) := by
    rw [pauliOp_kron_eq_open u v]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    exact openShiftedLayer_twirl2 ν V _ _ _ r1 r2 c1 c2
  rw [htw]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hdiag_tw :
        (fun i : Fin k =>
          twirl2 ν V
            (pauliBrick (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                        (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) ⊗ₖ
             pauliBrick (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                        (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))))) =
        (fun i : Fin k =>
          if openSupportBit u i then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1) := by
      funext i
      rw [unitary2Design_brick_pauli ν V h2V]
      simp only [and_self, ↓reduceIte, openSupportBit]
      by_cases hid : u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))) = pauliId1 ∧
          u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))) = pauliId1 <;> simp [hid]
    rw [hdiag_tw]
    have hterm (a : Fin (k + 1) → Fin 2) :
        (1 / 20 : ℂ) ^ (k + 1) *
          (unshiftedSiteMat a *
            twoCopyOpenMat k
              (pauli1 (u (0 : Fin (2 * (k + 1)))) ⊗ₖ pauli1 (u (0 : Fin (2 * (k + 1)))))
              (pauli1 (u ⟨2 * k + 1, by omega⟩) ⊗ₖ pauli1 (u ⟨2 * k + 1, by omega⟩))
              (fun i : Fin k =>
                if openSupportBit u i then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1)).trace =
        (1 / 20 : ℂ) *
          ((endpointVec (decide (u (0 : Fin (2 * (k + 1))) ≠ pauliId1)) (a 0) *
            (∏ i : Fin k, stepMatrix (openSupportBit u i) (a i.castSucc) (a i.succ)) *
            endpointVec (decide (u ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (a (Fin.last k)) : ℝ) : ℂ) := by
      rw [unshiftedSiteMat_eq_open a, twoCopyOpenMat_trace, siteOp_pauli_trace, siteOp_pauli_trace]
      simp only [↓reduceIte]
      have hpow : (1 / 20 : ℂ) ^ (k + 1) = (1 / 20 : ℂ) * ∏ _i : Fin k, (1 / 20 : ℂ) := by
        rw [pow_succ', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow]
      push_cast
      have hmid :
          (∏ _i : Fin k, (1 / 20 : ℂ)) *
            (∏ i : Fin k,
              (twoSiteBrickMat (siteOp (a i.castSucc)) (siteOp (a i.succ)) *
                if openSupportBit u i then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1).trace) =
          ∏ i : Fin k, (stepMatrix (openSupportBit u i) (a i.castSucc) (a i.succ) : ℂ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ =>
          brick_step_contraction (openSupportBit u i) (a i.castSucc) (a i.succ)
      calc
        (1 / 20 : ℂ) * (∏ _i : Fin k, (1 / 20 : ℂ)) *
            ((endpointVec (decide (u 0 ≠ pauliId1)) (a 0) : ℂ) *
              (∏ i : Fin k,
                (twoSiteBrickMat (siteOp (a i.castSucc)) (siteOp (a i.succ)) *
                  if openSupportBit u i then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1).trace) *
              (endpointVec (decide (u ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (a (Fin.last k)) : ℂ))
            = (1 / 20 : ℂ) *
                ((endpointVec (decide (u 0 ≠ pauliId1)) (a 0) : ℂ) *
                  ((∏ _i : Fin k, (1 / 20 : ℂ)) *
                    (∏ i : Fin k,
                      (twoSiteBrickMat (siteOp (a i.castSucc)) (siteOp (a i.succ)) *
                        if openSupportBit u i then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1).trace)) *
                  (endpointVec (decide (u ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (a (Fin.last k)) : ℂ)) := by ring
        _ = (1 / 20 : ℂ) *
              ((endpointVec (decide (u 0 ≠ pauliId1)) (a 0) : ℂ) *
                (∏ i : Fin k, (stepMatrix (openSupportBit u i) (a i.castSucc) (a i.succ) : ℂ)) *
                (endpointVec (decide (u ⟨2 * k + 1, by omega⟩ ≠ pauliId1)) (a (Fin.last k)) : ℂ)) := by
              rw [hmid]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_open_stepMatrix]
    unfold openChainVal openSupportBits
    push_cast
    rfl
  · rw [ite_eq_right huv]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [unshiftedSiteMat_eq_open a, twoCopyOpenMat_trace, siteOp_pauli_trace, siteOp_pauli_trace]
    have hex : ∃ q : Fin (2 * (k + 1)), u q ≠ v q := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    rcases hex with ⟨q, hq⟩
    rcases hs : (openShiftedIdx k).symm q with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
    · have hq0 : q = (0 : Fin (2 * (k + 1))) := by
        have h1 : q = openShiftedIdx k (Sum.inl ()) := by
          have := congrArg (openShiftedIdx k) hs
          simpa using this
        exact h1
      rw [hq0] at hq
      simp [hq]
    · have hqi : q = openShiftedIdx k (Sum.inr (Sum.inl (i, b))) := by
        have := congrArg (openShiftedIdx k) hs
        simpa using this
      have hzero_i :
          twirl2 ν V
            (pauliBrick (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                        (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) ⊗ₖ
             pauliBrick (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))))
                        (u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))))) = 0 := by
        rw [unitary2Design_brick_pauli ν V h2V]
        have hne : ¬ (v (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))) =
                        u (openShiftedIdx k (Sum.inr (Sum.inl (i, 0)))) ∧
                      v (openShiftedIdx k (Sum.inr (Sum.inl (i, 1)))) =
                        u (openShiftedIdx k (Sum.inr (Sum.inl (i, 1))))) := by
          intro h
          fin_cases b
          · exact hq (by rw [hqi]; exact h.1.symm)
          · exact hq (by rw [hqi]; exact h.2.symm)
        simp [hne]
      have hprod0 : (∏ j : Fin k,
          (twoSiteBrickMat (siteOp (a j.castSucc)) (siteOp (a j.succ)) *
            twirl2 ν V
              (pauliBrick (v (openShiftedIdx k (Sum.inr (Sum.inl (j, 0)))))
                          (v (openShiftedIdx k (Sum.inr (Sum.inl (j, 1))))) ⊗ₖ
               pauliBrick (u (openShiftedIdx k (Sum.inr (Sum.inl (j, 0)))))
                          (u (openShiftedIdx k (Sum.inr (Sum.inl (j, 1))))))).trace) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hzero_i, Matrix.mul_zero, Matrix.trace_zero]
      rw [hprod0]
      ring
    · have hql : q = ⟨2 * k + 1, by omega⟩ := by
        have h1 : q = openShiftedIdx k (Sum.inr (Sum.inr ())) := by
          have := congrArg (openShiftedIdx k) hs
          simpa using this
        exact h1
      rw [hql] at hq
      simp [hq]

/-- Theorem 1 Eqs. (9) & (11) for open boundaries under idle endpoints: whenever both untreated
boundary qubits carry `I` (`v 0 = I` and `v (2k+1) = I`), the open brickwork diagonal eigenvalue
matches the printed run-product formula `openRunProduct (openSupportBits v)`. -/
theorem openBrick_idle_endpoints_theorem1 {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (v : PauliWord (2 * (k + 1)))
    (h0 : v (0 : Fin (2 * (k + 1))) = pauliId1)
    (hl : v ⟨2 * k + 1, by omega⟩ = pauliId1) :
    frameEntry (openBrickDist k μ ν) (openBrickOp U V) v v =
      (openRunProduct (openSupportBits v) : ℂ) := by
  rw [openBrick_frameEntry μ U h2U ν V h2V v v]
  simp only [↓reduceIte, h0, hl, ne_eq, not_true_eq_false, decide_false,
    openChainVal_idle_eq_runProduct]

/-- Open brickwork Pauli eigenoperator identity. -/
theorem openBrick_frame_eigen {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (v : PauliWord (2 * (k + 1))) :
    frameOp (openBrickDist k μ ν) (openBrickOp U V) (pauliOp v) =
      (openChainVal
        (decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1))
        (decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1))
        (openSupportBits v) : ℂ) • pauliOp v :=
  frameOp_pauli_eigen_of_entry _ _ v _ fun u =>
    openBrick_frameEntry μ U h2U ν V h2V u v

/-- Open brickwork unbiasedness (Eqs. (6)–(7)) for EVERY Pauli observable `W(v)` (including
active-endpoint observables using the exact corrected eigenvalue `openChainVal`). -/
theorem openBrick_pauliScore_unbiased {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (v : PauliWord (2 * (k + 1))) :
    (snapshotLaw (openBrickDist k μ ν) (openBrickOp U V)
        (openBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht).expect
      (pauliScore (openBrickOp U V) v
        (openChainVal
          (decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1))
          (decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1))
          (openSupportBits v))) =
      ((pauliOp v * ρ).trace).re := by
  have hpos := (openChainVal_pos
    (decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1))
    (decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1))
    (openSupportBits v)).ne'
  exact pauliScore_unbiased_of_entry _ _ (openBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht v _
    hpos fun u => openBrick_frameEntry μ U h2U ν V h2V u v

/-! ## Section 6: Literal Fig. 1 forward orientation and `n = 4` boundary/orientation errata -/

/-- First-layer (unshifted) brick support indicator on `(2j, 2j+1)` for `j : Fin (k + 1)`. -/
def unshiftedSupportBit {k : ℕ} (v : PauliWord (2 * (k + 1))) (j : Fin (k + 1)) : Bool :=
  decide (¬ (v (unshiftedIdx k (j, 0)) = pauliId1 ∧
             v (unshiftedIdx k (j, 1)) = pauliId1))

/-- First-layer (unshifted) brick support bit list. -/
def unshiftedSupportBits {k : ℕ} (v : PauliWord (2 * (k + 1))) : List Bool :=
  List.ofFn (unshiftedSupportBit v)

/-- Literal Fig. 1 forward periodic distribution `(ν^⊗(k+1)) × (μ^⊗(k+1))` (shifted layer adjacent
to measurement, unshifted layer adjacent to state `ρ`). -/
def forwardPeriodicBrickDist (k : ℕ) {G H : Type} [Fintype G] [Fintype H]
    (ν : FinDist H) (μ : FinDist G) : FinDist ((Fin (k + 1) → H) × (Fin (k + 1) → G)) :=
  (prodDist (k + 1) ν).independentPair (prodDist (k + 1) μ)

/-- Literal Fig. 1 forward periodic brickwork unitary `V_shifted * U_unshifted`. -/
def forwardPeriodicBrickOp {k : ℕ} {G H : Type} (V : H → Op) (U : G → Op)
    (hg : (Fin (k + 1) → H) × (Fin (k + 1) → G)) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  periodicShiftedLayer V hg.1 * unshiftedLayer U hg.2

theorem forwardPeriodicBrickOp_unitary {k : ℕ} {G H : Type}
    (V : H → Op) (U : G → Op)
    (hV : ∀ h, (V h)ᴴ * V h = 1) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (hg : (Fin (k + 1) → H) × (Fin (k + 1) → G)) :
    (forwardPeriodicBrickOp V U hg)ᴴ * forwardPeriodicBrickOp V U hg = 1 := by
  unfold forwardPeriodicBrickOp
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (periodicShiftedLayer V hg.1)ᴴ,
    periodicShiftedLayer_unitary V hV hg.1, Matrix.one_mul, unshiftedLayer_unitary U hU hg.2]

private def shiftedSiteMat {k : ℕ} (a : Fin (k + 1) → Fin 2) :
    Matrix (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1)))
           (QubitWord (2 * (k + 1)) × QubitWord (2 * (k + 1))) ℂ :=
  Matrix.of fun xy zw =>
    ∏ q : Fin (2 * (k + 1)),
      siteOp (a ((periodicShiftedIdx k).symm q).1) (xy.1 q, xy.2 q) (zw.1 q, zw.2 q)

/-- Exact forward periodic brickwork frame diagonalization: under the literal Fig. 1 gate order
`V_shifted * U_unshifted`, the frame is still diagonal in the Pauli basis with the exact same
Theorem 1 chain formula, except the support bits are determined by the FIRST-layer unshifted
bricks `unshiftedSupportBits v` rather than the printed Eq. (8) shifted bricks. -/
theorem forwardPeriodicBrick_frameEntry {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (u v : PauliWord (2 * (k + 1))) :
    frameEntry (forwardPeriodicBrickDist k ν μ) (forwardPeriodicBrickOp V U) u v =
      if u = v then ((chainMatrix (unshiftedSupportBits v)).trace : ℂ) else 0 := by
  unfold forwardPeriodicBrickDist forwardPeriodicBrickOp
  rw [frameEntry_two_layers]
  have hproj_mat (x : QubitWord (2 * (k + 1))) :
      (Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
       Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0)) =
      twoCopyBrickMat (periodicShiftedIdx k)
        (fun i => projBrick (wordToBricks (periodicShiftedIdx k) x i) ⊗ₖ
                  projBrick (wordToBricks (periodicShiftedIdx k) x i)) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.kroneckerMap_apply, twoCopyBrickMat, Matrix.of_apply, projBrick]
    by_cases h : (r1 = x ∧ c1 = x) ∧ (r2 = x ∧ c2 = x)
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simp
    · have hl : (if r1 = x ∧ c1 = x then (1 : ℂ) else 0) *
          (if r2 = x ∧ c2 = x then (1 : ℂ) else 0) = 0 := by
        by_cases h1 : r1 = x ∧ c1 = x
        · have h2 : ¬ (r2 = x ∧ c2 = x) := fun h2 => h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hl]; symm
      have hex : ∃ i : Fin (k + 1),
          ¬ ((wordToBricks (periodicShiftedIdx k) r1 i = wordToBricks (periodicShiftedIdx k) x i ∧
              wordToBricks (periodicShiftedIdx k) c1 i = wordToBricks (periodicShiftedIdx k) x i) ∧
             (wordToBricks (periodicShiftedIdx k) r2 i = wordToBricks (periodicShiftedIdx k) x i ∧
              wordToBricks (periodicShiftedIdx k) c2 i = wordToBricks (periodicShiftedIdx k) x i)) := by
        by_contra hall; push Not at hall
        exact h ⟨⟨(wordToBricks (periodicShiftedIdx k)).injective (funext fun i => (hall i).1.1),
                  (wordToBricks (periodicShiftedIdx k)).injective (funext fun i => (hall i).1.2)⟩,
                 ⟨(wordToBricks (periodicShiftedIdx k)).injective (funext fun i => (hall i).2.1),
                  (wordToBricks (periodicShiftedIdx k)).injective (funext fun i => (hall i).2.2)⟩⟩
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases h1 : wordToBricks (periodicShiftedIdx k) r1 i = wordToBricks (periodicShiftedIdx k) x i ∧
          wordToBricks (periodicShiftedIdx k) c1 i = wordToBricks (periodicShiftedIdx k) x i
      · have h2 : ¬ (wordToBricks (periodicShiftedIdx k) r2 i = wordToBricks (periodicShiftedIdx k) x i ∧
            wordToBricks (periodicShiftedIdx k) c2 i = wordToBricks (periodicShiftedIdx k) x i) :=
          fun h2 => hi ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  have htw_const (x : QubitWord (2 * (k + 1))) :
      twirl2 (prodDist (k + 1) ν) (fun h => (periodicShiftedLayer V h)ᴴ)
        (Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
         Matrix.of (fun a b : QubitWord (2 * (k + 1)) => if a = x ∧ b = x then (1 : ℂ) else 0)) =
      twoCopyBrickMat (periodicShiftedIdx k) (fun _ => (1 / 20 : ℂ) • (1 + swapOp Brick)) := by
    rw [hproj_mat x]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    change twirl2 (prodDist (k + 1) ν) (fun h => (matchedLayer (periodicShiftedIdx k) V h)ᴴ) _ _ _ = _
    rw [matchedLayer_conj_twirl2]
    simp only [twoCopyBrickMat, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [unitary2Design_brick_proj ν V h2V]
  simp_rw [htw_const]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (QubitWord (2 * (k + 1))) = 2 ^ (2 * (k + 1)) := by simp [QubitWord]
  rw [hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2ne : ((2 : ℂ) ^ (2 * (k + 1))) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ h2ne]
  have hexpand :
      twoCopyBrickMat (periodicShiftedIdx k) (fun _ => (1 / 20 : ℂ) • (1 + swapOp Brick)) =
      ∑ a : Fin (k + 1) → Fin 2, ((1 / 20 : ℂ) ^ (k + 1)) • shiftedSiteMat a := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [twoCopyBrickMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply]
    have hbrick (i : Fin (k + 1)) :
        ((1 / 20 : ℂ) * ((1 : Matrix (Brick × Brick) (Brick × Brick) ℂ)
            (wordToBricks (periodicShiftedIdx k) r1 i, wordToBricks (periodicShiftedIdx k) r2 i)
            (wordToBricks (periodicShiftedIdx k) c1 i, wordToBricks (periodicShiftedIdx k) c2 i) +
          swapOp Brick
            (wordToBricks (periodicShiftedIdx k) r1 i, wordToBricks (periodicShiftedIdx k) r2 i)
            (wordToBricks (periodicShiftedIdx k) c1 i, wordToBricks (periodicShiftedIdx k) c2 i))) =
        ∑ s : Fin 2, (1 / 20 : ℂ) *
          (siteOp s (r1 (periodicShiftedIdx k (i, 0)), r2 (periodicShiftedIdx k (i, 0)))
                    (c1 (periodicShiftedIdx k (i, 0)), c2 (periodicShiftedIdx k (i, 0))) *
           siteOp s (r1 (periodicShiftedIdx k (i, 1)), r2 (periodicShiftedIdx k (i, 1)))
                    (c1 (periodicShiftedIdx k (i, 1)), c2 (periodicShiftedIdx k (i, 1)))) := by
      rw [Fin.sum_univ_two, ← mul_add]
      congr 1
      have h0 : siteOp 0 = 1 := rfl
      have h1 : siteOp 1 = swapOp (Fin 2) := by simp [siteOp]
      rw [h0, h1]
      have h1m := congrFun (congrFun twoSiteBrickMat_one
        (wordToBricks (periodicShiftedIdx k) r1 i, wordToBricks (periodicShiftedIdx k) r2 i))
        (wordToBricks (periodicShiftedIdx k) c1 i, wordToBricks (periodicShiftedIdx k) c2 i)
      have hsw := congrFun (congrFun twoSiteBrickMat_swap
        (wordToBricks (periodicShiftedIdx k) r1 i, wordToBricks (periodicShiftedIdx k) r2 i))
        (wordToBricks (periodicShiftedIdx k) c1 i, wordToBricks (periodicShiftedIdx k) c2 i)
      rw [← h1m, ← hsw]
      rfl
    simp_rw [hbrick]
    have hprod := Finset.prod_univ_sum
      (t := fun _ : Fin (k + 1) => (Finset.univ : Finset (Fin 2)))
      (f := fun (i : Fin (k + 1)) (s : Fin 2) =>
        (1 / 20 : ℂ) *
          (siteOp s (r1 (periodicShiftedIdx k (i, 0)), r2 (periodicShiftedIdx k (i, 0)))
                    (c1 (periodicShiftedIdx k (i, 0)), c2 (periodicShiftedIdx k (i, 0))) *
           siteOp s (r1 (periodicShiftedIdx k (i, 1)), r2 (periodicShiftedIdx k (i, 1)))
                    (c1 (periodicShiftedIdx k (i, 1)), c2 (periodicShiftedIdx k (i, 1)))))
    simp only [Fintype.piFinset_univ] at hprod
    rw [hprod]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    unfold shiftedSiteMat
    simp only [Matrix.of_apply]
    symm
    refine (Fintype.prod_equiv (periodicShiftedIdx k).symm _ (fun p : Fin (k + 1) × Fin 2 =>
      siteOp (a p.1) (r1 (periodicShiftedIdx k p), r2 (periodicShiftedIdx k p))
                     (c1 (periodicShiftedIdx k p), c2 (periodicShiftedIdx k p))) fun q => by
      simp).trans ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Fin.prod_univ_two _
  rw [hexpand, Matrix.sum_mul, Matrix.trace_sum]
  have htwB : twirl2 (prodDist (k + 1) μ) (unshiftedLayer U) (pauliOp v ⊗ₖ pauliOp u) =
      twoCopyBrickMat (unshiftedIdx k) (fun j =>
        twirl2 μ U (pauliBrick (v (unshiftedIdx k (j, 0))) (v (unshiftedIdx k (j, 1))) ⊗ₖ
                    pauliBrick (u (unshiftedIdx k (j, 0))) (u (unshiftedIdx k (j, 1))))) := by
    rw [pauliOp_kron_eq_matched (unshiftedIdx k) u v]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    exact matchedLayer_twirl2 (unshiftedIdx k) μ U _ r1 r2 c1 c2
  rw [htwB]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hdiag_tw :
        (fun j : Fin (k + 1) =>
          twirl2 μ U
            (pauliBrick (u (unshiftedIdx k (j, 0))) (u (unshiftedIdx k (j, 1))) ⊗ₖ
             pauliBrick (u (unshiftedIdx k (j, 0))) (u (unshiftedIdx k (j, 1))))) =
        (fun j : Fin (k + 1) =>
          if unshiftedSupportBit u j then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1) := by
      funext j
      rw [unitary2Design_brick_pauli μ U h2U]
      simp only [and_self, ↓reduceIte, unshiftedSupportBit]
      by_cases hid : u (unshiftedIdx k (j, 0)) = pauliId1 ∧
          u (unshiftedIdx k (j, 1)) = pauliId1 <;> simp [hid]
    rw [hdiag_tw]
    have hsite_unsh (a : Fin (k + 1) → Fin 2) :
        shiftedSiteMat a =
          twoCopyBrickMat (unshiftedIdx k) (fun j =>
            twoSiteBrickMat
              (siteOp (a ⟨(j.val + k) % (k + 1), Nat.mod_lt _ (by omega)⟩))
              (siteOp (a j))) := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      simp only [shiftedSiteMat, twoCopyBrickMat, twoSiteBrickMat, Matrix.of_apply, wordToBricks,
        Equiv.coe_fn_mk]
      refine (Fintype.prod_equiv (unshiftedIdx k).symm _ (fun p : Fin (k + 1) × Fin 2 =>
        siteOp (a ((periodicShiftedIdx k).symm (unshiftedIdx k p)).1)
          (r1 (unshiftedIdx k p), r2 (unshiftedIdx k p))
          (c1 (unshiftedIdx k p), c2 (unshiftedIdx k p))) fun q => by simp).trans ?_
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two]
      have h0 : ((periodicShiftedIdx k).symm (unshiftedIdx k (j, 0))).1 =
          ⟨(j.val + k) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp [periodicShiftedIdx, unshiftedIdx]
        by_cases hj0 : j.val = 0
        · rw [hj0]
          have h1 : (2 * 0 + 2 * (k + 1) - 1) % (2 * (k + 1)) = 2 * k + 1 := by
            have : 2 * 0 + 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have h2 : (0 + k) % (k + 1) = k := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]; omega
        · have h1 : (2 * j.val + 2 * (k + 1) - 1) % (2 * (k + 1)) = 2 * j.val - 1 := by
            have : 2 * j.val + 2 * (k + 1) - 1 = (2 * j.val - 1) + 2 * (k + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (j.val + k) % (k + 1) = j.val - 1 := by
            have : j.val + k = (j.val - 1) + (k + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]; omega
      have h1 : ((periodicShiftedIdx k).symm (unshiftedIdx k (j, 1))).1 = j := by
        ext; dsimp [periodicShiftedIdx, unshiftedIdx]
        have hm : (2 * j.val + 1 + 2 * (k + 1) - 1) % (2 * (k + 1)) = 2 * j.val := by
          have : 2 * j.val + 1 + 2 * (k + 1) - 1 = 2 * j.val + 2 * (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]; omega
      rw [h0, h1]
    have hterm (a : Fin (k + 1) → Fin 2) :
        (((1 / 20 : ℂ) ^ (k + 1) • shiftedSiteMat a) *
          twoCopyBrickMat (unshiftedIdx k) (fun j =>
            if unshiftedSupportBit u j then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1)).trace =
        ((∏ j : Fin (k + 1),
          stepMatrix (unshiftedSupportBit u j)
            (a ⟨(j.val + k) % (k + 1), Nat.mod_lt _ (by omega)⟩) (a j) : ℝ) : ℂ) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hsite_unsh a, twoCopyBrickMat_trace]
      have hpow : (1 / 20 : ℂ) ^ (k + 1) = ∏ _j : Fin (k + 1), (1 / 20 : ℂ) := by simp
      rw [hpow, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ =>
        brick_step_contraction (unshiftedSupportBit u j)
          (a ⟨(j.val + k) % (k + 1), Nat.mod_lt _ (by omega)⟩) (a j)
    simp_rw [hterm]
    rw [← Complex.ofReal_sum]
    let rotIdx : Fin (k + 1) ≃ Fin (k + 1) :=
      { toFun := fun j => ⟨(j.val + k) % (k + 1), Nat.mod_lt _ (by omega)⟩
        invFun := fun j => ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
        left_inv := fun ⟨j, hj⟩ => by
          ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j + k + 1 = j + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        right_inv := fun ⟨j, hj⟩ => by
          ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j + 1 + k = j + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
    let eFun : (Fin (k + 1) → Fin 2) ≃ (Fin (k + 1) → Fin 2) :=
      Equiv.arrowCongr rotIdx (Equiv.refl (Fin 2))
    have hreidx :
        (∑ a : Fin (k + 1) → Fin 2, ∏ j : Fin (k + 1),
          stepMatrix (unshiftedSupportBit u j) (a (rotIdx j)) (a j)) =
        ∑ b : Fin (k + 1) → Fin 2, ∏ j : Fin (k + 1),
          stepMatrix (unshiftedSupportBit u j) (b j)
            (b ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := by
      refine Fintype.sum_equiv eFun.symm _ _ fun a => ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : eFun.symm a j = a (rotIdx j) := rfl
      have h2 : eFun.symm a ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ = a j := by
        change a (rotIdx (rotIdx.symm j)) = a j
        rw [rotIdx.apply_symm_apply]
      rw [h1, h2]
    rw [show (∑ a : Fin (k + 1) → Fin 2, ∏ j : Fin (k + 1),
        stepMatrix (unshiftedSupportBit u j)
          (a ⟨(j.val + k) % (k + 1), Nat.mod_lt _ (by omega)⟩) (a j)) =
        ∑ b : Fin (k + 1) → Fin 2, ∏ j : Fin (k + 1),
          stepMatrix (unshiftedSupportBit u j) (b j)
            (b ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) from hreidx,
      sum_periodic_stepMatrix]
    rfl
  · rw [ite_eq_right huv]
    have hex : ∃ q : Fin (2 * (k + 1)), u q ≠ v q := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    rcases hex with ⟨q, hq⟩
    let p := (unshiftedIdx k).symm q
    have hp : unshiftedIdx k p = q := (unshiftedIdx k).apply_symm_apply q
    have hzero_j :
        twirl2 μ U
          (pauliBrick (v (unshiftedIdx k (p.1, 0))) (v (unshiftedIdx k (p.1, 1))) ⊗ₖ
           pauliBrick (u (unshiftedIdx k (p.1, 0))) (u (unshiftedIdx k (p.1, 1)))) = 0 := by
      rw [unitary2Design_brick_pauli μ U h2U]
      have hne : ¬ (v (unshiftedIdx k (p.1, 0)) = u (unshiftedIdx k (p.1, 0)) ∧
                    v (unshiftedIdx k (p.1, 1)) = u (unshiftedIdx k (p.1, 1))) := by
        intro h
        rcases p with ⟨j, b⟩
        fin_cases b
        · exact hq (by rw [← hp]; exact h.1.symm)
        · exact hq (by rw [← hp]; exact h.2.symm)
      simp [hne]
    have hmat0 :
        twoCopyBrickMat (unshiftedIdx k) (fun j =>
          twirl2 μ U
            (pauliBrick (v (unshiftedIdx k (j, 0))) (v (unshiftedIdx k (j, 1))) ⊗ₖ
             pauliBrick (u (unshiftedIdx k (j, 0))) (u (unshiftedIdx k (j, 1))))) = 0 := by
      ext r c
      simp only [twoCopyBrickMat, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
      rw [hzero_j]
      rfl
    rw [hmat0]
    simp

/-- Literal Fig. 1 forward open distribution `(ν^⊗k) × (μ^⊗(k+1))` (open shifted layer adjacent to
measurement, unshifted layer adjacent to state `ρ`). -/
def forwardOpenBrickDist (k : ℕ) {G H : Type} [Fintype G] [Fintype H]
    (ν : FinDist H) (μ : FinDist G) : FinDist ((Fin k → H) × (Fin (k + 1) → G)) :=
  (prodDist k ν).independentPair (prodDist (k + 1) μ)

/-- Literal Fig. 1 forward open brickwork unitary `V_open_shifted * U_unshifted`. -/
def forwardOpenBrickOp {k : ℕ} {G H : Type} (V : H → Op) (U : G → Op)
    (hg : (Fin k → H) × (Fin (k + 1) → G)) :
    Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ :=
  openShiftedLayer V hg.1 * unshiftedLayer U hg.2

theorem forwardOpenBrickOp_unitary {k : ℕ} {G H : Type}
    (V : H → Op) (U : G → Op)
    (hV : ∀ h, (V h)ᴴ * V h = 1) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (hg : (Fin k → H) × (Fin (k + 1) → G)) :
    (forwardOpenBrickOp V U hg)ᴴ * forwardOpenBrickOp V U hg = 1 := by
  unfold forwardOpenBrickOp
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (openShiftedLayer V hg.1)ᴴ,
    openShiftedLayer_unitary V hV hg.1, Matrix.one_mul, unshiftedLayer_unitary U hU hg.2]

/-- Single-qubit Pauli `X` (`z = false, x = true`). -/
def pauliX1 : Pauli1 := (false, true)

/-- Four-qubit Pauli word `X ⊗ I ⊗ I ⊗ I` supported solely on the left untreated boundary qubit. -/
def word4_X0 : PauliWord 4 := fun q => if q.val = 0 then pauliX1 else pauliId1

/-- Four-qubit Pauli word `X ⊗ X ⊗ I ⊗ I` supported on qubits `0` and `1`. -/
def word4_X01 : PauliWord 4 := fun q => if q.val = 0 ∨ q.val = 1 then pauliX1 else pauliId1

/-- Machine-checked `n = 4` open-boundary active-endpoint errata to printed Theorem 1 Eq. (9):
1. On `X ⊗ I ⊗ I ⊗ I`, the true open-boundary frame eigenvalue is `1 / 5`, whereas printed Eq. (9)
   (`openRunProduct (openSupportBits word4_X0)`) evaluates to `1`.
2. On `X ⊗ X ⊗ I ⊗ I`, the true open-boundary frame eigenvalue is `9 / 125`, whereas printed Eq. (9)
   (`openRunProduct (openSupportBits word4_X01)`) evaluates to `Σ_ob(4) = 13 / 125`. -/
theorem openBrick_n4_endpoint_errata {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) :
    frameEntry (openBrickDist 1 μ ν) (openBrickOp U V) word4_X0 word4_X0 = (1 / 5 : ℂ) ∧
      openRunProduct (openSupportBits (k := 1) word4_X0) = 1 ∧
      frameEntry (openBrickDist 1 μ ν) (openBrickOp U V) word4_X01 word4_X01 = (9 / 125 : ℂ) ∧
      openRunProduct (openSupportBits (k := 1) word4_X01) = 13 / 125 := by
  have hbits0 : openSupportBits (k := 1) word4_X0 = [false] := by
    decide
  have hbits01 : openSupportBits (k := 1) word4_X01 = [true] := by
    decide
  have hact0_0 : decide (word4_X0 (0 : Fin 4) ≠ pauliId1) = true := by decide
  have hact0_3 : decide (word4_X0 ⟨3, by omega⟩ ≠ pauliId1) = false := by decide
  have hact01_0 : decide (word4_X01 (0 : Fin 4) ≠ pauliId1) = true := by decide
  have hact01_3 : decide (word4_X01 ⟨3, by omega⟩ ≠ pauliId1) = false := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [openBrick_frameEntry (k := 1) μ U h2U ν V h2V word4_X0 word4_X0]
    simp only [↓reduceIte, hact0_0, hact0_3, hbits0, open_n4_concrete_values.2.2.2.1]
    push_cast; rfl
  · rw [hbits0, ← openChainVal_idle_eq_runProduct]
    exact open_n4_concrete_values.1
  · rw [openBrick_frameEntry (k := 1) μ U h2U ν V h2V word4_X01 word4_X01]
    simp only [↓reduceIte, hact01_0, hact01_3, hbits01, open_n4_concrete_values.2.2.2.2]
    push_cast; rfl
  · rw [hbits01, ← openChainVal_idle_eq_runProduct]
    exact open_n4_concrete_values.2.1

/-- Machine-checked `n = 4` periodic orientation erratum: on `X ⊗ X ⊗ I ⊗ I`, the literal Fig. 1
forward periodic brickwork gives `13 / 125`, whereas the Eq. (17)/(20) orientation (matching the
printed Eq. (8)–(9) formula) gives `33 / 625 ≠ 13 / 125`. -/
theorem forwardPeriodic_n4_orientation_erratum {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) :
    frameEntry (forwardPeriodicBrickDist 1 ν μ) (forwardPeriodicBrickOp V U) word4_X01 word4_X01 =
        (13 / 125 : ℂ) ∧
      frameEntry (periodicBrickDist 1 μ ν) (periodicBrickOp U V) word4_X01 word4_X01 =
        (33 / 625 : ℂ) := by
  have hub : unshiftedSupportBits (k := 1) word4_X01 = [true, false] := by decide
  have hpb : periodicSupportBits (k := 1) word4_X01 = [true, true] := by decide
  constructor
  · rw [forwardPeriodicBrick_frameEntry (k := 1) ν V h2V μ U h2U word4_X01 word4_X01]
    simp only [↓reduceIte, hub]
    have htr : (chainMatrix [true, false]).trace = 13 / 125 := by
      have hc := (periodic_chain_dichotomy [true, false] (by simp)).2.2 [true] [] rfl
      rw [hc, List.nil_append, ← openChainVal_idle_eq_runProduct]
      exact open_n4_concrete_values.2.1
    rw [htr]; push_cast; rfl
  · rw [periodicBrick_frameEntry (k := 1) μ U h2U ν V h2V word4_X01 word4_X01]
    simp only [↓reduceIte, hpb]
    have htr : (chainMatrix [true, true]).trace = 33 / 625 := by
      have hc := chainMatrix_trace_all_true 1
      change (chainMatrix [true, true]).trace = periodicFactor 1 at hc
      rw [hc]
      norm_num [periodicFactor, Qatlib.Papers.BrickShad23.TraceRecurrence.periodicTrace,
        Qatlib.Papers.BrickShad23.TraceRecurrence.periodicAux]
    rw [htr]; push_cast; rfl

/-- Single-qubit computational-basis two-copy diagonal projector sum `∑_{x ∈ {0,1}} |x⟩⟨x|⊗|x⟩⟨x|`. -/
private def diag2Mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun ab cd => if ab.1 = ab.2 ∧ cd.1 = ab.1 ∧ cd.2 = ab.1 then 1 else 0

private theorem diag2Mat_siteOp_trace (a : Fin 2) :
    (diag2Mat * siteOp a).trace = 2 := by
  fin_cases a
  all_goals
    simp only [diag2Mat, siteOp, swapOp, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-- Machine-checked `n = 4` forward Fig. 1 open-boundary counterexample: when the open shifted
layer is adjacent to measurement (`V_open_shifted * U_unshifted`), the diagonal frame entry of
`X ⊗ I ⊗ I ⊗ I` equals `11 / 75` (neither the printed Eq. (9) value `1` nor the reversed-order
value `1 / 5`). -/
theorem forwardOpenBrick_n4_first_wire {G H : Type} [Fintype G] [Fintype H]
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U) :
    frameEntry (forwardOpenBrickDist 1 ν μ) (forwardOpenBrickOp V U) word4_X0 word4_X0 =
      (11 / 75 : ℂ) := by
  unfold forwardOpenBrickDist forwardOpenBrickOp
  rw [frameEntry_two_layers]
  have hconj : (fun h => (openShiftedLayer (k := 1) V h)ᴴ) =
      (fun h => openShiftedLayer (k := 1) (fun h1 => (V h1)ᴴ) h) := by
    funext h; ext x y
    simp only [Matrix.conjTranspose_apply, openShiftedLayer, Matrix.of_apply, star_mul', star_prod]
    by_cases h0 : x (0 : Fin 4) = y (0 : Fin 4)
    · have h0s := h0.symm
      by_cases hl : x ⟨3, by omega⟩ = y ⟨3, by omega⟩
      · have hls := hl.symm
        rw [ite_eq_left h0s, ite_eq_left h0, ite_eq_left hls, ite_eq_left hl]
        simp
      · have hls : y ⟨3, by omega⟩ ≠ x ⟨3, by omega⟩ := Ne.symm hl
        rw [ite_eq_right hls, ite_eq_right hl]
        simp
    · have h0s : y (0 : Fin 4) ≠ x (0 : Fin 4) := Ne.symm h0
      rw [ite_eq_right h0s, ite_eq_right h0]
      simp
  have hproj_open (x : QubitWord 4) :
      (Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
       Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0)) =
      twoCopyOpenMat 1
        (Matrix.of fun ab cd : Fin 2 × Fin 2 =>
          if ab.1 = (wordToOpenBricks 1 x).1 ∧ cd.1 = (wordToOpenBricks 1 x).1 ∧
             ab.2 = (wordToOpenBricks 1 x).1 ∧ cd.2 = (wordToOpenBricks 1 x).1 then 1 else 0)
        (Matrix.of fun ab cd : Fin 2 × Fin 2 =>
          if ab.1 = (wordToOpenBricks 1 x).2.2 ∧ cd.1 = (wordToOpenBricks 1 x).2.2 ∧
             ab.2 = (wordToOpenBricks 1 x).2.2 ∧ cd.2 = (wordToOpenBricks 1 x).2.2 then 1 else 0)
        (fun i : Fin 1 =>
          projBrick ((wordToOpenBricks 1 x).2.1 i) ⊗ₖ projBrick ((wordToOpenBricks 1 x).2.1 i)) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.kroneckerMap_apply, twoCopyOpenMat, projBrick, Matrix.of_apply,
      Fin.prod_univ_one]
    by_cases h : (r1 = x ∧ c1 = x) ∧ (r2 = x ∧ c2 = x)
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simp
    · have hl : (if r1 = x ∧ c1 = x then (1 : ℂ) else 0) *
          (if r2 = x ∧ c2 = x then (1 : ℂ) else 0) = 0 := by
        by_cases h1 : r1 = x ∧ c1 = x
        · have h2 : ¬ (r2 = x ∧ c2 = x) := fun h2 => h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hl]; symm
      by_cases hL : (wordToOpenBricks 1 r1).1 = (wordToOpenBricks 1 x).1 ∧
          (wordToOpenBricks 1 c1).1 = (wordToOpenBricks 1 x).1 ∧
          (wordToOpenBricks 1 r2).1 = (wordToOpenBricks 1 x).1 ∧
          (wordToOpenBricks 1 c2).1 = (wordToOpenBricks 1 x).1
      · by_cases hR : (wordToOpenBricks 1 r1).2.2 = (wordToOpenBricks 1 x).2.2 ∧
            (wordToOpenBricks 1 c1).2.2 = (wordToOpenBricks 1 x).2.2 ∧
            (wordToOpenBricks 1 r2).2.2 = (wordToOpenBricks 1 x).2.2 ∧
            (wordToOpenBricks 1 c2).2.2 = (wordToOpenBricks 1 x).2.2
        · have hM : ¬ (((wordToOpenBricks 1 r1).2.1 0 = (wordToOpenBricks 1 x).2.1 0 ∧
              (wordToOpenBricks 1 c1).2.1 0 = (wordToOpenBricks 1 x).2.1 0) ∧
              ((wordToOpenBricks 1 r2).2.1 0 = (wordToOpenBricks 1 x).2.1 0 ∧
              (wordToOpenBricks 1 c2).2.1 0 = (wordToOpenBricks 1 x).2.1 0)) := by
            intro hM
            have hfun (y : QubitWord 4)
                (h1 : (wordToOpenBricks 1 y).1 = (wordToOpenBricks 1 x).1)
                (h2 : (wordToOpenBricks 1 y).2.1 0 = (wordToOpenBricks 1 x).2.1 0)
                (h3 : (wordToOpenBricks 1 y).2.2 = (wordToOpenBricks 1 x).2.2) : y = x :=
              (wordToOpenBricks 1).injective
                (Prod.ext h1 (Prod.ext (funext fun i => by fin_cases i; exact h2) h3))
            exact h ⟨⟨hfun r1 hL.1 hM.1.1 hR.1, hfun c1 hL.2.1 hM.1.2 hR.2.1⟩,
                     ⟨hfun r2 hL.2.2.1 hM.2.1 hR.2.2.1, hfun c2 hL.2.2.2 hM.2.2 hR.2.2.2⟩⟩
          by_cases hM1 : (wordToOpenBricks 1 r1).2.1 0 = (wordToOpenBricks 1 x).2.1 0 ∧
              (wordToOpenBricks 1 c1).2.1 0 = (wordToOpenBricks 1 x).2.1 0
          · have hM2 : ¬ ((wordToOpenBricks 1 r2).2.1 0 = (wordToOpenBricks 1 x).2.1 0 ∧
                (wordToOpenBricks 1 c2).2.1 0 = (wordToOpenBricks 1 x).2.1 0) :=
              fun hM2 => hM ⟨hM1, hM2⟩
            simp [hM1, hM2]
          · simp [hM1]
        · simp [hR]
      · simp [hL]
  have htwA (x : QubitWord 4) :
      twirl2 (prodDist 1 ν) (fun h => (openShiftedLayer (k := 1) V h)ᴴ)
        (Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
         Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0)) =
      twoCopyOpenMat 1
        (Matrix.of fun ab cd : Fin 2 × Fin 2 =>
          if ab.1 = (wordToOpenBricks 1 x).1 ∧ cd.1 = (wordToOpenBricks 1 x).1 ∧
             ab.2 = (wordToOpenBricks 1 x).1 ∧ cd.2 = (wordToOpenBricks 1 x).1 then 1 else 0)
        (Matrix.of fun ab cd : Fin 2 × Fin 2 =>
          if ab.1 = (wordToOpenBricks 1 x).2.2 ∧ cd.1 = (wordToOpenBricks 1 x).2.2 ∧
             ab.2 = (wordToOpenBricks 1 x).2.2 ∧ cd.2 = (wordToOpenBricks 1 x).2.2 then 1 else 0)
        (fun _ : Fin 1 => (1 / 20 : ℂ) • (1 + swapOp Brick)) := by
    rw [hconj, hproj_open x]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [openShiftedLayer_twirl2]
    simp only [twoCopyOpenMat, Matrix.of_apply]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [unitary2Design_brick_proj ν V h2V]
  have hsumA :
      (∑ x : QubitWord 4,
        twirl2 (prodDist 1 ν) (fun h => (openShiftedLayer (k := 1) V h)ᴴ)
          (Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
           Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0))) =
      ∑ a : Fin 2, (1 / 5 : ℂ) •
        twoCopyBrickMat (unshiftedIdx 1) (fun j =>
          if j = 0 then twoSiteBrickMat diag2Mat (siteOp a)
          else twoSiteBrickMat (siteOp a) diag2Mat) := by
    simp_rw [htwA]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, twoCopyOpenMat, twoCopyBrickMat,
      twoSiteBrickMat, Matrix.of_apply, Fin.prod_univ_one]
    refine (Fintype.sum_equiv (wordToOpenBricks 1) _ (fun t : Fin 2 × (Fin 1 → Brick) × Fin 2 =>
      (if (wordToOpenBricks 1 r1).1 = t.1 ∧ (wordToOpenBricks 1 c1).1 = t.1 ∧
          (wordToOpenBricks 1 r2).1 = t.1 ∧ (wordToOpenBricks 1 c2).1 = t.1 then (1 : ℂ) else 0) *
      (((1 / 20 : ℂ) • (1 + swapOp Brick))
        ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0)
        ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0)) *
      (if (wordToOpenBricks 1 r1).2.2 = t.2.2 ∧ (wordToOpenBricks 1 c1).2.2 = t.2.2 ∧
          (wordToOpenBricks 1 r2).2.2 = t.2.2 ∧ (wordToOpenBricks 1 c2).2.2 = t.2.2 then (1 : ℂ) else 0))
      (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    have hsplit :
        (∑ x0 : Fin 2, ∑ f3 : (Fin 1 → Brick) × Fin 2,
          (if (wordToOpenBricks 1 r1).1 = x0 ∧ (wordToOpenBricks 1 c1).1 = x0 ∧
              (wordToOpenBricks 1 r2).1 = x0 ∧ (wordToOpenBricks 1 c2).1 = x0 then (1 : ℂ) else 0) *
          (((1 / 20 : ℂ) • (1 + swapOp Brick))
            ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0)
            ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0)) *
          (if (wordToOpenBricks 1 r1).2.2 = f3.2 ∧ (wordToOpenBricks 1 c1).2.2 = f3.2 ∧
              (wordToOpenBricks 1 r2).2.2 = f3.2 ∧ (wordToOpenBricks 1 c2).2.2 = f3.2 then (1 : ℂ) else 0)) =
        ∑ x0 : Fin 2, ∑ _f : Fin 1 → Brick, ∑ x3 : Fin 2,
          (if (wordToOpenBricks 1 r1).1 = x0 ∧ (wordToOpenBricks 1 c1).1 = x0 ∧
              (wordToOpenBricks 1 r2).1 = x0 ∧ (wordToOpenBricks 1 c2).1 = x0 then (1 : ℂ) else 0) *
          (((1 / 20 : ℂ) • (1 + swapOp Brick))
            ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0)
            ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0)) *
          (if (wordToOpenBricks 1 r1).2.2 = x3 ∧ (wordToOpenBricks 1 c1).2.2 = x3 ∧
              (wordToOpenBricks 1 r2).2.2 = x3 ∧ (wordToOpenBricks 1 c2).2.2 = x3 then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hsplit]
    have hdiag_sum (a1 a2 b1 b2 : Fin 2) :
        (∑ x : Fin 2, if a1 = x ∧ b1 = x ∧ a2 = x ∧ b2 = x then (1 : ℂ) else 0) =
        diag2Mat (a1, a2) (b1, b2) := by
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp [diag2Mat]
    have hcard_mid : Fintype.card (Fin 1 → Brick) = 4 := by decide
    have hpull :
        (∑ x0 : Fin 2, ∑ _f : Fin 1 → Brick, ∑ x3 : Fin 2,
          (if (wordToOpenBricks 1 r1).1 = x0 ∧ (wordToOpenBricks 1 c1).1 = x0 ∧
              (wordToOpenBricks 1 r2).1 = x0 ∧ (wordToOpenBricks 1 c2).1 = x0 then (1 : ℂ) else 0) *
          (((1 / 20 : ℂ) • (1 + swapOp Brick))
            ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0)
            ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0)) *
          (if (wordToOpenBricks 1 r1).2.2 = x3 ∧ (wordToOpenBricks 1 c1).2.2 = x3 ∧
              (wordToOpenBricks 1 r2).2.2 = x3 ∧ (wordToOpenBricks 1 c2).2.2 = x3 then (1 : ℂ) else 0)) =
        diag2Mat ((wordToOpenBricks 1 r1).1, (wordToOpenBricks 1 r2).1)
                 ((wordToOpenBricks 1 c1).1, (wordToOpenBricks 1 c2).1) *
        ((4 : ℂ) * (((1 / 20 : ℂ) • (1 + swapOp Brick))
          ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0)
          ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0))) *
        diag2Mat ((wordToOpenBricks 1 r1).2.2, (wordToOpenBricks 1 r2).2.2)
                 ((wordToOpenBricks 1 c1).2.2, (wordToOpenBricks 1 c2).2.2) := by
      simp_rw [← Finset.mul_sum, hdiag_sum, Finset.sum_const, Finset.card_univ, hcard_mid,
        nsmul_eq_mul, ← Finset.sum_mul, hdiag_sum]
      ring
    rw [hpull]
    have hmid_exp :
        (4 : ℂ) * (((1 / 20 : ℂ) • (1 + swapOp Brick))
          ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0)
          ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0)) =
        ∑ a : Fin 2, (1 / 5 : ℂ) *
          (siteOp a (r1 ⟨1, by omega⟩, r2 ⟨1, by omega⟩) (c1 ⟨1, by omega⟩, c2 ⟨1, by omega⟩) *
           siteOp a (r1 ⟨2, by omega⟩, r2 ⟨2, by omega⟩) (c1 ⟨2, by omega⟩, c2 ⟨2, by omega⟩)) := by
      rw [Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have h0 : siteOp 0 = 1 := rfl
      have h1 : siteOp 1 = swapOp (Fin 2) := by simp [siteOp]
      rw [h0, h1]
      have h1m := congrFun (congrFun twoSiteBrickMat_one
        ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0))
        ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0)
      have hsw := congrFun (congrFun twoSiteBrickMat_swap
        ((wordToOpenBricks 1 r1).2.1 0, (wordToOpenBricks 1 r2).2.1 0))
        ((wordToOpenBricks 1 c1).2.1 0, (wordToOpenBricks 1 c2).2.1 0)
      rw [← h1m, ← hsw]
      have hm1 : openShiftedIdx 1 (Sum.inr (Sum.inl (0, 0))) = ⟨1, by omega⟩ := rfl
      have hm2 : openShiftedIdx 1 (Sum.inr (Sum.inl (0, 1))) = ⟨2, by omega⟩ := rfl
      dsimp only [twoSiteBrickMat, wordToOpenBricks, Matrix.of_apply, Equiv.coe_fn_mk]
      rw [hm1, hm2]
      ring
    rw [hmid_exp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_two]
    have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h1ne0]
    have hu0 : unshiftedIdx 1 (0, 0) = (0 : Fin 4) := rfl
    have hu1 : unshiftedIdx 1 (0, 1) = ⟨1, by omega⟩ := rfl
    have hu2 : unshiftedIdx 1 (1, 0) = ⟨2, by omega⟩ := rfl
    have hu3 : unshiftedIdx 1 (1, 1) = ⟨3, by omega⟩ := rfl
    dsimp only [twoSiteBrickMat, wordToOpenBricks, wordToBricks, Matrix.of_apply, Equiv.coe_fn_mk]
    rw [hu0, hu1, hu2, hu3]
    ring
  have hsum_tr :
      (∑ x : QubitWord 4,
        (twirl2 (prodDist 1 ν) (fun h => (openShiftedLayer (k := 1) V h)ᴴ)
          (Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
           Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0)) *
         twirl2 (prodDist 2 μ) (unshiftedLayer U) (pauliOp word4_X0 ⊗ₖ pauliOp word4_X0)).trace) =
      ((∑ x : QubitWord 4,
        twirl2 (prodDist 1 ν) (fun h => (openShiftedLayer (k := 1) V h)ᴴ)
          (Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0) ⊗ₖ
           Matrix.of (fun a b : QubitWord 4 => if a = x ∧ b = x then (1 : ℂ) else 0))) *
       twirl2 (prodDist 2 μ) (unshiftedLayer U) (pauliOp word4_X0 ⊗ₖ pauliOp word4_X0)).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
  rw [hsum_tr, hsumA]
  have htwB :
      twirl2 (prodDist 2 μ) (unshiftedLayer (k := 1) U) (pauliOp word4_X0 ⊗ₖ pauliOp word4_X0) =
      twoCopyBrickMat (unshiftedIdx 1) (fun j =>
        if j = 0 then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1) := by
    rw [pauliOp_kron_eq_matched (unshiftedIdx 1) word4_X0 word4_X0]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    change twirl2 (prodDist (1 + 1) μ) (fun g => matchedLayer (unshiftedIdx 1) U g) _ _ _ = _
    rw [matchedLayer_twirl2 (unshiftedIdx 1) μ U]
    simp only [twoCopyBrickMat, Matrix.of_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [unitary2Design_brick_pauli μ U h2U]
    fin_cases j
    · have hne : ¬ (word4_X0 (unshiftedIdx 1 (0, 0)) = pauliId1 ∧
                    word4_X0 (unshiftedIdx 1 (0, 1)) = pauliId1) := by decide
      simp [hne]
    · have hid : word4_X0 (unshiftedIdx 1 (1, 0)) = pauliId1 ∧
                 word4_X0 (unshiftedIdx 1 (1, 1)) = pauliId1 := by decide
      simp [hid]
  rw [htwB, Matrix.sum_mul, Matrix.trace_sum]
  have ha_val (a : Fin 2) :
      (((1 / 5 : ℂ) • twoCopyBrickMat (unshiftedIdx 1) (fun j =>
          if j = 0 then twoSiteBrickMat diag2Mat (siteOp a)
          else twoSiteBrickMat (siteOp a) diag2Mat)) *
       twoCopyBrickMat (unshiftedIdx 1) (fun j =>
          if j = 0 then (1 / 15 : ℂ) • ((4 : ℂ) • swapOp Brick - 1) else 1)).trace =
      (1 / 5 : ℂ) *
        (((1 / 15 : ℂ) * (4 * (2 * (siteTrace a 1 : ℂ)) - 2 * (siteTrace a 0 : ℂ))) *
         ((siteTrace a 0 : ℂ) * 2)) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoCopyBrickMat_trace, Fin.prod_univ_two]
    have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h1ne0]
    congr 1
    have h0 : siteOp 0 = 1 := rfl
    have h1 : siteOp 1 = swapOp (Fin 2) := by simp [siteOp]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ← twoSiteBrickMat_swap, ← twoSiteBrickMat_one, ← h0, ← h1,
      twoSiteBrickMat_trace, twoSiteBrickMat_trace, twoSiteBrickMat_trace,
      diag2Mat_siteOp_trace, diag2Mat_siteOp_trace,
      siteOp_siteTrace, siteOp_siteTrace]
  simp_rw [ha_val]
  rw [Fin.sum_univ_two]
  norm_num [siteTrace]

end QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
