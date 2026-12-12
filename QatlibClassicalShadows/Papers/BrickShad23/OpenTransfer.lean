module

public import QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Open-boundary transfer matrix, Lemma 5 closed form, and general run factorization

Formalizes the 2×2 transfer-matrix decomposition of arbitrary Pauli supports on one round of
a periodic or open brickwork circuit ([BrickShad23], §3 Theorem 1 Eqs. (9)–(11), Lemma 5
Eqs. (33)–(37) & (39), Appendix B.2):
1. Each active second-layer brick contributes the normalized 2×2 matrix
   `stepMatrix true = (1/300) • transfer`, while each inactive second-layer brick contributes
   the rank-one decoupling matrix `stepMatrix false = (1/20) • (bId ⊗ bIdᵀ)` with `bId = (4, 2)`.
2. For open boundaries, an idle endpoint qubit contributes `bId = (4, 2)` whereas a Pauli-active
   endpoint qubit (`wt(v)₁ = 1` or `wt(v)ₙ = 1`) contributes `bAct = (0, 2)`.
3. We prove Lemma 5 (`transfer^(k+1) *ᵥ bId = openAux k` and `bId ⬝ᵥ (transfer^(k+1) *ᵥ bId) =
   openTrace k`), bridge `openFactor k` directly to `Qatlib.Papers.BrickShad23.TraceRecurrence.open_formula`
   (Eq. (11)), prove positivity of all open/periodic chain values, and prove the exact run-product
   factorization of Theorem 1 Eq. (9) for arbitrary periodic and open supports (including the exact
   active-endpoint boundary corrections).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix
open Matrix
open Qatlib.Papers.BrickShad23.TraceRecurrence
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer

namespace QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer

/-- Idle single-qubit boundary vector `b_id = (Tr(I₂⊗I₂), Tr(F₂)) = (4, 2)`. -/
def bId : Fin 2 → ℝ := ![4, 2]

/-- Active single-qubit boundary vector `b_act = (Tr(W⊗W), Tr(F₂(W⊗W))) = (0, 2)` for `W ≠ I`. -/
def bAct : Fin 2 → ℝ := ![0, 2]

/-- Endpoint boundary vector selected by whether an untreated open-boundary qubit carries a
nontrivial Pauli (`true ↦ bAct`, `false ↦ bId`). -/
def endpointVec (active : Bool) : Fin 2 → ℝ :=
  if active then bAct else bId

/-- Normalized 2×2 transfer matrix for one second-layer brick:
`true` (active brick) gives `(1/300) • transfer`, and `false` (inactive brick) gives the
rank-one decoupling matrix `(1/20) • (bId ⊗ bIdᵀ)`. -/
def stepMatrix (active : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if active then (1 / 300 : ℝ) • transfer
  else (1 / 20 : ℝ) • Matrix.vecMulVec bId bId

/-- Ordered product of 2×2 step matrices along a list of second-layer brick support bits. -/
def chainMatrix : List Bool → Matrix (Fin 2) (Fin 2) ℝ
  | [] => 1
  | b :: bs => stepMatrix b * chainMatrix bs

theorem chainMatrix_append (l1 l2 : List Bool) :
    chainMatrix (l1 ++ l2) = chainMatrix l1 * chainMatrix l2 := by
  induction l1 with
  | nil => simp [chainMatrix]
  | cons b bs ih => simp [chainMatrix, ih, Matrix.mul_assoc]

theorem chainMatrix_replicate_true (k : ℕ) :
    chainMatrix (List.replicate k true) = ((1 / 300 : ℝ) • transfer) ^ k := by
  induction k with
  | zero => simp [chainMatrix]
  | succ k ih =>
    rw [List.replicate_succ, chainMatrix, ih, pow_succ']
    rfl

/-- Exact Eq. (11) open-boundary frame factor `Σ_ob(2(k+2)) = openTrace k / (20 · 300^(k+1))`
for a contiguous run of `k + 1` active bricks (`2k + 4` qubits, `k ≥ 0`). -/
def openFactor (k : ℕ) : ℝ :=
  openTrace k / (20 * (300 : ℝ) ^ (k + 1))

/-- Lemma 5 Eqs. (35)–(36): iterating `transfer` on the idle boundary vector `bId = (4, 2)`
produces the exact auxiliary trace pair `(t₁(2k+4), t₂(2k+4)) = openAux k`. -/
theorem transfer_pow_bId (k : ℕ) :
    (transfer ^ (k + 1)).mulVec bId 0 = (openAux k).1 ∧
    (transfer ^ (k + 1)).mulVec bId 1 = (openAux k).2 := by
  induction k with
  | zero =>
    constructor <;>
      norm_num [transfer_entries, bId, openAux, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | succ k ih =>
    have hstep : (transfer ^ (k + 2)).mulVec bId = transfer.mulVec ((transfer ^ (k + 1)).mulVec bId) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep]
    set w := (transfer ^ (k + 1)).mulVec bId
    have hw0 : w 0 = (openAux k).1 := ih.1
    have hw1 : w 1 = (openAux k).2 := ih.2
    constructor
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transfer_entries, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1, openAux]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transfer_entries, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1, openAux]

/-- Lemma 5 Eq. (37): `bIdᵀ · transfer^(k+1) · bId = 4 t₁(2k+4) + 2 t₂(2k+4) = openTrace k`. -/
theorem bId_transfer_pow_bId (k : ℕ) :
    bId ⬝ᵥ (transfer ^ (k + 1)).mulVec bId = openTrace k := by
  rw [dotProduct, Fin.sum_univ_two, (transfer_pow_bId k).1, (transfer_pow_bId k).2]
  simp [bId, openTrace]

/-- Theorem 1 Eq. (11): closed-form radical expression for `openFactor k = Σ_ob(2k+4)`, derived
from `Qatlib.Papers.BrickShad23.TraceRecurrence.open_formula`. -/
theorem openFactor_eq (k : ℕ) :
    openFactor k =
      (5 / (2 * Real.sqrt 41)) *
        ((25 - 3 * Real.sqrt 41) * ((5 + Real.sqrt 41) / 50) ^ (k + 2) -
          (25 + 3 * Real.sqrt 41) * ((5 - Real.sqrt 41) / 50) ^ (k + 2)) := by
  unfold openFactor
  rw [open_formula, openFormula]
  have hsqrt : Real.sqrt 41 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpos_pow : positiveRoot ^ (k + 2) = (6 : ℝ) ^ (k + 2) * (5 + Real.sqrt 41) ^ (k + 2) := by
    rw [positiveRoot, mul_pow]
  have hneg_pow : negativeRoot ^ (k + 2) = (6 : ℝ) ^ (k + 2) * (5 - Real.sqrt 41) ^ (k + 2) := by
    rw [negativeRoot, mul_pow]
  have h300 : (300 : ℝ) ^ (k + 1) = (6 : ℝ) ^ (k + 1) * (50 : ℝ) ^ (k + 1) := by
    rw [show (300 : ℝ) = 6 * 50 by norm_num, mul_pow]
  rw [hpos_pow, hneg_pow, h300, div_pow, div_pow]
  have h6 : (6 : ℝ) ^ (k + 2) = (6 : ℝ) ^ (k + 1) * 6 := pow_succ (6 : ℝ) (k + 1)
  have h50 : (50 : ℝ) ^ (k + 2) = (50 : ℝ) ^ (k + 1) * 50 := pow_succ (50 : ℝ) (k + 1)
  rw [h6, h50]
  have h6ne : (6 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have h50ne : (50 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  field_simp [hsqrt, h6ne, h50ne]
  ring

theorem openAux_pos (k : ℕ) : 0 < (openAux k).1 ∧ 0 < (openAux k).2 := by
  induction k with
  | zero => norm_num [openAux]
  | succ k ih =>
    simp only [openAux]
    constructor <;> linarith

theorem openFactor_pos (k : ℕ) : 0 < openFactor k := by
  unfold openFactor openTrace
  have h1 := (openAux_pos k).1
  have h2 := (openAux_pos k).2
  positivity

/-- Open-boundary 2×2 chain evaluation `(1/20) · b_Lᵀ · chainMatrix(bits) · b_R`. -/
def openChainVal (leftAct rightAct : Bool) (bits : List Bool) : ℝ :=
  (1 / 20 : ℝ) * (endpointVec leftAct ⬝ᵥ (chainMatrix bits).mulVec (endpointVec rightAct))

theorem bId_dot_bId : bId ⬝ᵥ bId = 20 := by
  norm_num [dotProduct, Fin.sum_univ_two, bId]

theorem bAct_dot_bId : bAct ⬝ᵥ bId = 4 := by
  norm_num [dotProduct, Fin.sum_univ_two, bAct, bId]

theorem bId_dot_bAct : bId ⬝ᵥ bAct = 4 := by
  norm_num [dotProduct, Fin.sum_univ_two, bAct, bId]

theorem bAct_dot_bAct : bAct ⬝ᵥ bAct = 4 := by
  norm_num [dotProduct, Fin.sum_univ_two, bAct]

theorem openChainVal_nil_idle : openChainVal false false [] = 1 := by
  simp only [openChainVal, endpointVec, Bool.false_eq_true, ↓reduceIte, chainMatrix, Matrix.one_mulVec]
  rw [bId_dot_bId]
  norm_num

theorem openChainVal_nil_leftAct : openChainVal true false [] = 1 / 5 := by
  simp only [openChainVal, endpointVec, Bool.false_eq_true, ↓reduceIte, chainMatrix, Matrix.one_mulVec]
  rw [bAct_dot_bId]
  norm_num

theorem openChainVal_nil_rightAct : openChainVal false true [] = 1 / 5 := by
  simp only [openChainVal, endpointVec, Bool.false_eq_true, ↓reduceIte, chainMatrix, Matrix.one_mulVec]
  rw [bId_dot_bAct]
  norm_num

theorem openChainVal_nil_bothAct : openChainVal true true [] = 1 / 5 := by
  simp only [openChainVal, endpointVec, ↓reduceIte, chainMatrix, Matrix.one_mulVec]
  rw [bAct_dot_bAct]
  norm_num

/-- Rank-one decoupling lemma: every inactive second-layer brick (`false`) splits an open chain
into the exact product of two independent open subchains with idle interior endpoints. -/
theorem openChainVal_split_false (la ra : Bool) (l1 l2 : List Bool) :
    openChainVal la ra (l1 ++ false :: l2) =
      openChainVal la false l1 * openChainVal false ra l2 := by
  unfold openChainVal
  rw [chainMatrix_append, chainMatrix, stepMatrix]
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hvec : (chainMatrix l1 * (Matrix.vecMulVec bId bId * chainMatrix l2)).mulVec (endpointVec ra) =
      (bId ⬝ᵥ (chainMatrix l2).mulVec (endpointVec ra)) • (chainMatrix l1).mulVec bId := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    set w := (chainMatrix l2).mulVec (endpointVec ra)
    have hrank : (Matrix.vecMulVec bId bId).mulVec w = (bId ⬝ᵥ w) • bId := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrank, Matrix.mulVec_smul]
  rw [hvec, dotProduct_smul, smul_eq_mul]
  simp only [endpointVec, Bool.false_eq_true, ↓reduceIte]
  ring

/-- A contiguous run of `k + 1` active bricks with idle endpoints evaluates to `openFactor k`. -/
theorem openChainVal_replicate_true_idle (k : ℕ) :
    openChainVal false false (List.replicate (k + 1) true) = openFactor k := by
  unfold openChainVal openFactor
  rw [chainMatrix_replicate_true, smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [endpointVec, Bool.false_eq_true, ↓reduceIte, bId_transfer_pow_bId]
  rw [div_pow, one_pow]
  ring

/-- Maximal contiguous runs of `true` in a Boolean list (representing `part_BW` for an open
brick sequence, omitting zero-length gaps). -/
def oneRunsAux (acc : ℕ) : List Bool → List ℕ
  | [] => if acc = 0 then [] else [acc]
  | true :: bs => oneRunsAux (acc + 1) bs
  | false :: bs => if acc = 0 then oneRunsAux 0 bs else acc :: oneRunsAux 0 bs

/-- Lengths of all maximal contiguous `true`-runs in `bits`. -/
def oneRuns (bits : List Bool) : List ℕ :=
  oneRunsAux 0 bits

private theorem oneRunsAux_pos (acc : ℕ) (bs : List Bool) (hacc : ∀ x, acc = x → x = 0 ∨ 0 < x) :
    ∀ l ∈ oneRunsAux acc bs, 0 < l := by
  induction bs generalizing acc with
  | nil =>
    intro l hl
    unfold oneRunsAux at hl
    split_ifs at hl with h0
    · simp at hl
    · simp only [List.mem_singleton] at hl
      omega
  | cons b bs ih =>
    cases b
    · intro l hl
      unfold oneRunsAux at hl
      split_ifs at hl with h0
      · exact ih 0 (fun _ _ => by omega) l hl
      · simp only [List.mem_cons] at hl
        rcases hl with rfl | hmem
        · omega
        · exact ih 0 (fun _ _ => by omega) l hmem
    · exact ih (acc + 1) (fun _ _ => by omega)

theorem oneRuns_pos (bits : List Bool) : ∀ l ∈ oneRuns bits, 0 < l :=
  oneRunsAux_pos 0 bits (fun _ _ => by omega)

/-- Product of `openFactor (l - 1)` over all maximal contiguous `true`-runs of `bits`. -/
def openRunProduct (bits : List Bool) : ℝ :=
  ((oneRuns bits).map fun l => openFactor (l - 1)).prod

private theorem oneRunsAux_append_true (acc k : ℕ) (bs : List Bool) :
    oneRunsAux acc (List.replicate k true ++ bs) = oneRunsAux (acc + k) bs := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, oneRunsAux, ih]
    congr 1
    omega

private theorem oneRuns_replicate_true (k : ℕ) :
    oneRuns (List.replicate k true) = if k = 0 then [] else [k] := by
  unfold oneRuns
  have h := oneRunsAux_append_true 0 k []
  simp only [List.append_nil, zero_add] at h
  rw [h, oneRunsAux]

private theorem oneRuns_split_false (l1 l2 : List Bool) :
    oneRuns (l1 ++ false :: l2) = oneRuns l1 ++ oneRuns l2 := by
  have haux : ∀ (acc : ℕ) (a b : List Bool),
      oneRunsAux acc (a ++ false :: b) = oneRunsAux acc a ++ oneRunsAux 0 b := by
    intro acc a
    induction a generalizing acc with
    | nil =>
      intro b
      simp only [List.nil_append, oneRunsAux]
      split_ifs with h0 <;> simp
    | cons x xs ih =>
      intro b
      cases x
      · simp only [List.cons_append, oneRunsAux]
        split_ifs with h0
        · exact ih 0 b
        · simp [ih 0 b]
      · simp only [List.cons_append, oneRunsAux]
        exact ih (acc + 1) b
  exact haux 0 l1 l2

/-- Theorem 1 Eq. (9) open-chain factorization: for any sequence of second-layer brick support
bits with idle endpoints, `openChainVal false false bits` equals the exact product of
`Σ_ob(2l + 2)` over all maximal contiguous `true`-runs `l ∈ oneRuns bits`. -/
theorem openChainVal_idle_eq_runProduct (bits : List Bool) :
    openChainVal false false bits = openRunProduct bits := by
  induction hlen : bits.length using Nat.strong_induction_on generalizing bits with
  | _ n ih =>
    by_cases hall : ∀ b ∈ bits, b = true
    · have hrep : bits = List.replicate bits.length true :=
        List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      rw [hrep]
      cases hm : bits.length with
      | zero =>
        simp [openChainVal_nil_idle, openRunProduct, oneRuns, oneRunsAux]
      | succ k =>
        rw [openChainVal_replicate_true_idle, openRunProduct, oneRuns_replicate_true]
        simp
    · push Not at hall
      rcases hall with ⟨b, hmem, hne⟩
      have hb : b = false := by cases b <;> simp_all
      subst hb
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
      rw [openChainVal_split_false, openRunProduct, oneRuns_split_false, List.map_append,
        List.prod_append]
      have h1 : l1.length < n := by simp at hlen; omega
      have h2 : l2.length < n := by simp at hlen; omega
      rw [ih l1.length h1 l1 rfl, ih l2.length h2 l2 rfl]
      rfl

/-- Cyclic trace invariance for periodic brickwork chains: rotating the ring preserves the trace. -/
theorem chainMatrix_trace_append_comm (l1 l2 : List Bool) :
    (chainMatrix (l1 ++ l2)).trace = (chainMatrix (l2 ++ l1)).trace := by
  rw [chainMatrix_append, chainMatrix_append, Matrix.trace_mul_comm]

/-- Periodic full-support chain trace equals `periodicFactor k = Σ_pb(2k + 2)` (Eq. (10)). -/
theorem chainMatrix_trace_all_true (k : ℕ) :
    (chainMatrix (List.replicate (k + 1) true)).trace = periodicFactor k := by
  rw [chainMatrix_replicate_true, smul_pow, Matrix.trace_smul, smul_eq_mul,
    ← factor_from_transfer k, one_div, inv_pow, div_eq_mul_inv, mul_comm]

/-- Periodic chain with an inactive brick (`false`) at the seam opens to `openChainVal false false`
and therefore equals the exact Theorem 1 Eq. (9) run product. -/
theorem chainMatrix_trace_false_cons (rest : List Bool) :
    (chainMatrix (false :: rest)).trace = openRunProduct rest := by
  rw [← openChainVal_idle_eq_runProduct]
  rw [chainMatrix]
  unfold openChainVal stepMatrix
  simp only [Bool.false_eq_true, ↓reduceIte, endpointVec, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Theorem 1 Eq. (9) full periodic transfer dichotomy: for any nonempty brick-support list `bits`,
either every brick is active and `(chainMatrix bits).trace = periodicFactor (bits.length - 1)`,
or some brick is inactive (`bits = l1 ++ false :: l2`) and `(chainMatrix bits).trace` equals
the exact open run product `openRunProduct (l2 ++ l1)`. -/
theorem periodic_chain_dichotomy (bits : List Bool) (hne : bits ≠ []) :
    (∀ b ∈ bits, b = true → True) ∧
      ((∀ b ∈ bits, b = true) → (chainMatrix bits).trace = periodicFactor (bits.length - 1)) ∧
      (∀ l1 l2 : List Bool, bits = l1 ++ false :: l2 →
        (chainMatrix bits).trace = openRunProduct (l2 ++ l1)) := by
  refine ⟨fun _ _ _ => trivial, ?_, ?_⟩
  · intro hall
    have hrep : bits = List.replicate bits.length true :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    cases hm : bits.length with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero hm) hne
    | succ k =>
      rw [hrep, hm, chainMatrix_trace_all_true]
      simp
  · intro l1 l2 hsplit
    rw [hsplit, chainMatrix_trace_append_comm]
    change (chainMatrix (false :: (l2 ++ l1))).trace = _
    exact chainMatrix_trace_false_cons (l2 ++ l1)

/-- Positivity of `openChainVal` for arbitrary endpoints and arbitrary support bitstrings
(ensuring invertibility of every brickwork frame eigenvalue). -/
theorem openChainVal_pos (la ra : Bool) (bits : List Bool) :
    0 < openChainVal la ra bits := by
  have hvec_pos : ∀ (v : Fin 2 → ℝ), 0 ≤ v 0 → 0 < v 1 →
      0 ≤ (chainMatrix bits).mulVec v 0 ∧ 0 < (chainMatrix bits).mulVec v 1 := by
    induction bits with
    | nil =>
      intro v h0 h1
      simp [chainMatrix, h0, h1]
    | cons b bs ih =>
      intro v h0 h1
      have hsub := ih v h0 h1
      rw [chainMatrix, ← Matrix.mulVec_mulVec]
      set w := (chainMatrix bs).mulVec v
      have hw0 : 0 ≤ w 0 := hsub.1
      have hw1 : 0 < w 1 := hsub.2
      cases b
      · constructor <;>
          (simp only [stepMatrix, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec, dotProduct,
            Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Fin.sum_univ_two, bId,
            Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
      · constructor <;>
          (simp only [stepMatrix, ↓reduceIte, transfer_entries, Matrix.mulVec, dotProduct,
            Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
  have hra : 0 ≤ endpointVec ra 0 ∧ 0 < endpointVec ra 1 := by
    cases ra <;> norm_num [endpointVec, bId, bAct]
  have hla : 0 ≤ endpointVec la 0 ∧ 0 < endpointVec la 1 := by
    cases la <;> norm_num [endpointVec, bId, bAct]
  have hw := hvec_pos (endpointVec ra) hra.1 hra.2
  unfold openChainVal
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith

/-- Positivity of every nonempty periodic chain trace (all brickwork Pauli eigenvalues are > 0). -/
theorem periodic_chain_pos (bits : List Bool) (hne : bits ≠ []) :
    0 < (chainMatrix bits).trace := by
  by_cases hall : ∀ b ∈ bits, b = true
  · rw [(periodic_chain_dichotomy bits hne).2.1 hall]
    exact (periodic_inverse_bounds (bits.length - 1)).1
  · push Not at hall
    rcases hall with ⟨b, hmem, hne_t⟩
    have hb : b = false := by cases b <;> simp_all
    subst hb
    obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem
    rw [(periodic_chain_dichotomy bits hne).2.2 l1 l2 hsplit, ← openChainVal_idle_eq_runProduct]
    exact openChainVal_pos false false (l2 ++ l1)

/-- Concrete `n = 4` open-boundary evaluations (demonstrating exact active-endpoint values vs.
printed Theorem 1 Eq. (9)):
- `I⊗I⊗I⊗I`: `1`
- `I⊗X⊗I⊗I`: `openFactor 0 = 13 / 125`
- `X⊗I⊗I⊗I` (active left endpoint, idle middle brick): `1 / 5` (printed Eq. (9) gives `1`)
- `X⊗X⊗I⊗I` (active left endpoint, active middle brick): `9 / 125` (printed Eq. (9) gives `13 / 125`) -/
theorem open_n4_concrete_values :
    openChainVal false false [false] = 1 ∧
      openChainVal false false [true] = 13 / 125 ∧
      openFactor 0 = 13 / 125 ∧
      openChainVal true false [false] = 1 / 5 ∧
      openChainVal true false [true] = 9 / 125 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [openChainVal, chainMatrix, stepMatrix, endpointVec, bId, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Fin.sum_univ_two]
  · norm_num [openChainVal, chainMatrix, stepMatrix, transfer_entries, endpointVec, bId,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [openFactor, openTrace, openAux]
  · norm_num [openChainVal, chainMatrix, stepMatrix, endpointVec, bId, bAct, Matrix.mulVec,
      dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  · norm_num [openChainVal, chainMatrix, stepMatrix, transfer_entries, endpointVec, bId, bAct,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
