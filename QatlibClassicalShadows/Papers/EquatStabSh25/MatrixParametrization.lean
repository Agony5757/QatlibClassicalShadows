module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Matrix parametrization of equatorial stabilizer states

[EquatStabSh25], §II Eqs. (3)–(4), labels complex equatorial states by symmetric
matrices `A` with `a_ii ∈ ZMod 4` and `a_ij ∈ {0, 1}` for `i ≠ j`, and real
equatorial states by upper-triangular matrices over `ZMod 2`. This module builds
exact bijections between the library's bit-coefficient labels and these matrix
families and proves the phase identities `i^(xᵀ A x)` and `(-1)^(xᵀ A x)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction

namespace QatlibClassicalShadows.Papers.EquatStabSh25.MatrixParametrization

/-- Upper-triangular binary matrices parametrizing real equatorial states in Eq. (4). -/
abbrev RealEquatMatrix (n : ℕ) :=
  { A : Matrix (Fin n) (Fin n) (ZMod 2) // ∀ i j : Fin n, j < i → A i j = 0 }

/-- Symmetric modulo-four/binary matrices parametrizing complex equatorial states in Eq. (3). -/
abbrev ComplexEquatMatrix (n : ℕ) :=
  { A : Matrix (Fin n) (Fin n) (ZMod 4) //
      (∀ i j : Fin n, A i j = A j i) ∧ ∀ i j : Fin n, i ≠ j → A i j = 0 ∨ A i j = 1 }

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  match h : a.val with
  | 0 =>
    left
    rw [← ZMod.natCast_zmod_val a, h]
    rfl
  | 1 =>
    right
    rw [← ZMod.natCast_zmod_val a, h]
    rfl
  | _ + 2 => omega

/-- Exact bijection between binary phase coefficients and Eq. (4)'s upper-triangular matrices. -/
def realMatrixEquiv (n : ℕ) : (PhaseCoefficients (Fin n) → Bool) ≃ RealEquatMatrix n where
  toFun s :=
    ⟨Matrix.of fun i j =>
        if h : i = j then (if s (.inl i) then 0 else 1)
        else if hlt : i < j then (if s (.inr ⟨(i, j), hlt⟩) then 0 else 1)
        else 0,
      fun i j hji => by
        have hne : i ≠ j := ne_of_gt hji
        have hnot : ¬ i < j := not_lt_of_gt hji
        simp [hne, hnot]⟩
  invFun A := fun c => match c with
    | .inl i => decide (A.val i i = 0)
    | .inr e => decide (A.val e.val.1 e.val.2 = 0)
  left_inv s := by
    funext c
    cases c with
    | inl i =>
      cases hs : s (.inl i) <;> simp [hs]
    | inr e =>
      have hne : e.val.1 ≠ e.val.2 := e.property.ne
      cases hs : s (.inr e) <;> simp [hne, e.property, hs]
  right_inv A := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h1 : i = j
    · subst h1
      simp only [dite_true]
      rcases zmod2_eq_zero_or_one (A.val i i) with h | h <;> simp [h]
    · by_cases h2 : i < j
      · simp only [h1, h2, dite_false, dite_true]
        rcases zmod2_eq_zero_or_one (A.val i j) with h | h <;> simp [h]
      · simp only [h1, h2, dite_false]
        have hji : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
        exact (A.property i j hji).symm

/-- Eq. (4): the upper-triangular binary matrix family has cardinality `2^(n + choose(n, 2))`. -/
theorem real_matrix_cardinality (n : ℕ) :
    Nat.card (RealEquatMatrix n) = 2 ^ (n + n.choose 2) := by
  rw [← Nat.card_congr (realMatrixEquiv n), Nat.card_eq_fintype_card, real_seed_count]

/-- Binary quadratic form `xᵀ A x` over `ZMod 2` appearing in Eq. (4). -/
def realQuadForm {n : ℕ} (A : RealEquatMatrix n) (x : Fin n → Bool) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if x i then (1 : ZMod 2) else 0) * A.val i j * (if x j then 1 else 0)

private theorem neg_one_pow_mod_two (k : ℕ) : (-1 : ℝ) ^ (k % 2) = (-1 : ℝ) ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 2]
  rw [pow_add, pow_mul]
  norm_num

private theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, neg_one_pow_mod_two, pow_add]

private theorem neg_one_pow_zmod2_sum {α : Type} (t : Finset α) (f : α → ZMod 2) :
    (-1 : ℝ) ^ (∑ a ∈ t, f a).val = ∏ a ∈ t, (-1 : ℝ) ^ (f a).val := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod2_add, ih]

/-- Eq. (4): the real equatorial sign equals `(-1)^(xᵀ A x)` for the corresponding matrix `A`. -/
theorem real_phase_eq_matrix {n : ℕ} (s : PhaseCoefficients (Fin n) → Bool) (x : Fin n → Bool) :
    phaseSign (liftPhase s true) x =
      (-1 : ℝ) ^ (realQuadForm (realMatrixEquiv n s) x).val := by
  rw [phase_from_cz_schedule, cz_schedule_product]
  let A := realMatrixEquiv n s
  have hsplit :
      realQuadForm A x =
        (∑ i : Fin n, if x i then A.val i i else 0) +
          ∑ e : Edge n, if x e.val.1 && x e.val.2 then A.val e.val.1 e.val.2 else 0 := by
    have hpair (i j : Fin n) :
        (if x i then (1 : ZMod 2) else 0) * A.val i j * (if x j then 1 else 0) =
          (if i = j then (if x i then A.val i i else 0) else 0) +
            if i < j then (if x i && x j then A.val i j else 0) else 0 := by
      by_cases hij : i = j
      · subst hij
        cases x i <;> simp
      · by_cases hlt : i < j
        · cases x i <;> cases x j <;> simp [hij, hlt]
        · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          simp [hij, hlt, A.property i j hji]
    rw [realQuadForm]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
    congr 1
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun e _ => e.val)
      (fun e _ => Finset.mem_filter.mpr ⟨mem_univ _, e.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have h1val : (1 : ZMod 2).val = 1 := rfl
  change _ = (-1 : ℝ) ^ (realQuadForm A x).val
  rw [hsplit, neg_one_pow_zmod2_add, neg_one_pow_zmod2_sum, neg_one_pow_zmod2_sum]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hs : s (.inl i) <;>
      simp [A, realMatrixEquiv, boolSign, hs, h1val]
  · refine Finset.prod_congr rfl fun e _ => ?_
    have hne : e.val.1 ≠ e.val.2 := e.property.ne
    cases hx1 : x e.val.1 <;> cases hx2 : x e.val.2 <;> cases hs : s (.inr e) <;>
      simp [A, realMatrixEquiv, czSign, hne, e.property, hx1, hx2, hs, h1val]

/-- Eq. (4) normalized vector amplitude written directly in terms of `xᵀ A x`. -/
theorem real_phase_vector_eq_matrix {n : ℕ} (s : PhaseCoefficients (Fin n) → Bool)
    (x : Fin n → Bool) :
    realPhaseVector (liftPhase s true) x =
      (-1 : ℝ) ^ (realQuadForm (realMatrixEquiv n s) x).val /
        Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) := by
  simp only [realPhaseVector, Pi.smul_apply, smul_eq_mul, sign_bits, real_phase_eq_matrix,
    div_eq_inv_mul]

/-- Diagonal residue in `ZMod 4` encoded by a high-bit and low-bit Boolean pair. -/
def diagResidue (zeroHigh low : Bool) : ZMod 4 :=
  (if zeroHigh then 0 else 2) + (if low then 1 else 0)

private theorem diagResidue_roundtrip (a : ZMod 4) :
    diagResidue (decide (a.val < 2)) (decide (a.val % 2 = 1)) = a := by
  have hlt : a.val < 4 := ZMod.val_lt a
  match h : a.val with
  | 0 =>
    rw [← ZMod.natCast_zmod_val a, h]
    decide
  | 1 =>
    rw [← ZMod.natCast_zmod_val a, h]
    decide
  | 2 =>
    rw [← ZMod.natCast_zmod_val a, h]
    decide
  | 3 =>
    rw [← ZMod.natCast_zmod_val a, h]
    decide
  | _ + 4 => omega

/-- Exact bijection between `ComplexSeed (Fin n)` and Eq. (3)'s symmetric matrices. -/
def complexMatrixEquiv (n : ℕ) : ComplexSeed (Fin n) ≃ ComplexEquatMatrix n where
  toFun s :=
    ⟨Matrix.of fun i j =>
        if h : i = j then diagResidue (s.1 (.inl i)) (s.2 i)
        else if hlt : i < j then (if s.1 (.inr ⟨(i, j), hlt⟩) then 0 else 1)
        else if hgt : j < i then (if s.1 (.inr ⟨(j, i), hgt⟩) then 0 else 1)
        else 0,
      ⟨fun i j => by
          by_cases h : i = j
          · subst h
            rfl
          · by_cases hlt : i < j
            · have hne : j ≠ i := Ne.symm h
              have hnot : ¬ j < i := not_lt_of_gt hlt
              simp [h, hlt, hne, hnot]
            · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)
              have hne : j ≠ i := Ne.symm h
              simp [h, hlt, hgt, hne],
        fun i j hne => by
          by_cases hlt : i < j
          · cases hs : s.1 (.inr ⟨(i, j), hlt⟩) <;> simp [hne, hlt, hs]
          · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
            cases hs : s.1 (.inr ⟨(j, i), hgt⟩) <;> simp [hne, hlt, hgt, hs]⟩⟩
  invFun A :=
    (fun c => match c with
        | .inl i => decide ((A.val i i).val < 2)
        | .inr e => decide (A.val e.val.1 e.val.2 = 0),
      fun i => decide ((A.val i i).val % 2 = 1))
  left_inv s := by
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    refine Prod.ext (funext fun c => ?_) (funext fun i => ?_)
    · cases c with
      | inl i =>
        cases h1 : s.1 (.inl i) <;> cases h2 : s.2 i <;>
          simp [diagResidue, h1, h2] <;> decide
      | inr e =>
        have hne : e.val.1 ≠ e.val.2 := e.property.ne
        cases hs : s.1 (.inr e) <;> simp [hne, e.property, hs, h10]
    · cases h1 : s.1 (.inl i) <;> cases h2 : s.2 i <;>
        simp [diagResidue, h1, h2] <;> decide
  right_inv A := by
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h1 : i = j
    · subst h1
      simp only [dite_true]
      exact diagResidue_roundtrip (A.val i i)
    · by_cases h2 : i < j
      · simp only [h1, h2, dite_false, dite_true]
        rcases A.property.2 i j h1 with h | h <;> simp [h, h10]
      · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
        simp only [h1, h2, h3, dite_false, dite_true]
        rw [A.property.1 i j]
        rcases A.property.2 j i (Ne.symm h1) with h | h <;> simp [h, h10]

/-- Eq. (3): the complex symmetric matrix family has cardinality `2^(2n + choose(n, 2))`. -/
theorem complex_matrix_cardinality (n : ℕ) :
    Nat.card (ComplexEquatMatrix n) = 2 ^ (n + n.choose 2 + n) := by
  rw [← Nat.card_congr (complexMatrixEquiv n), Nat.card_eq_fintype_card, complex_seed_count]

/-- Modulo-four quadratic form `xᵀ A x` appearing in Eq. (3). -/
def complexQuadForm {n : ℕ} (A : ComplexEquatMatrix n) (x : Fin n → Bool) : ZMod 4 :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if x i then (1 : ZMod 4) else 0) * A.val i j * (if x j then 1 else 0)

private theorem I_pow_mod_four (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have h4 : Complex.I ^ 4 = 1 := by
    change Complex.I ^ (2 * 2) = 1
    rw [pow_mul, Complex.I_sq]
    norm_num
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

private theorem I_pow_zmod4_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, I_pow_mod_four, pow_add]

private theorem I_pow_zmod4_sum {α : Type} (t : Finset α) (f : α → ZMod 4) :
    Complex.I ^ (∑ a ∈ t, f a).val = ∏ a ∈ t, Complex.I ^ (f a).val := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, I_pow_zmod4_add, ih]

/-- Eq. (3): the unnormalized complex equatorial phase equals `i^(xᵀ A x)`. -/
theorem complex_phase_eq_matrix {n : ℕ} (s : ComplexSeed (Fin n)) (x : Fin n → Bool) :
    complexPhase s x =
      Complex.I ^ (complexQuadForm (complexMatrixEquiv n s) x).val := by
  let A := complexMatrixEquiv n s
  have hsplit :
      complexQuadForm A x =
        (∑ i : Fin n, if x i then A.val i i else 0) +
          ∑ e : Edge n, if x e.val.1 && x e.val.2 then (2 : ZMod 4) * A.val e.val.1 e.val.2 else 0 := by
    have hpair (i j : Fin n) :
        (if x i then (1 : ZMod 4) else 0) * A.val i j * (if x j then 1 else 0) =
          (if i = j then (if x i then A.val i i else 0) else 0) +
            (if i < j then (if x i && x j then A.val i j else 0) else 0) +
            if j < i then (if x j && x i then A.val j i else 0) else 0 := by
      by_cases hij : i = j
      · subst hij
        cases x i <;> simp
      · by_cases hlt : i < j
        · have hnot : ¬ j < i := not_lt_of_gt hlt
          cases x i <;> cases x j <;> simp [hij, hlt, hnot]
        · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          rw [A.property.1 i j]
          cases x i <;> cases x j <;> simp [hij, hlt, hgt]
    have hlt_sum :
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then (if x i && x j then A.val i j else 0) else 0) =
          ∑ e : Edge n, if x e.val.1 && x e.val.2 then A.val e.val.1 e.val.2 else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun e _ => e.val)
        (fun e _ => Finset.mem_filter.mpr ⟨mem_univ _, e.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hgt_sum :
        (∑ i : Fin n, ∑ j : Fin n,
          if j < i then (if x j && x i then A.val j i else 0) else 0) =
          ∑ e : Edge n, if x e.val.1 && x e.val.2 then A.val e.val.1 e.val.2 else 0 := by
      rw [Finset.sum_comm]
      exact hlt_sum
    rw [complexQuadForm]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
    rw [hlt_sum, hgt_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : x e.val.1 && x e.val.2
    · simp [h, two_mul]
    · simp [h]
  change _ = Complex.I ^ (complexQuadForm A x).val
  rw [hsplit, I_pow_zmod4_add, I_pow_zmod4_sum, I_pow_zmod4_sum]
  rw [complexPhase, phase_from_cz_schedule, cz_schedule_product, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_prod, mul_right_comm, ← Finset.prod_mul_distrib]
  have h1val : (1 : ZMod 4).val = 1 := rfl
  have h2val : (2 : ZMod 4).val = 2 := rfl
  have h3val : ((2 : ZMod 4) + 1).val = 3 := rfl
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i <;> cases h1 : s.1 (.inl i) <;> cases h2 : s.2 i <;>
      simp [A, complexMatrixEquiv, diagResidue, boolSign, h1, h2, h1val, h2val, h3val, pow_succ]
  · refine Finset.prod_congr rfl fun e _ => ?_
    have hne : e.val.1 ≠ e.val.2 := e.property.ne
    cases hx1 : x e.val.1 <;> cases hx2 : x e.val.2 <;> cases hs : s.1 (.inr e) <;>
      simp [A, complexMatrixEquiv, czSign, hne, e.property, hx1, hx2, hs, h2val, Complex.I_sq]

/-- Eq. (3) normalized vector amplitude written directly in terms of `i^(xᵀ A x)`. -/
theorem complex_phase_vector_eq_matrix {n : ℕ} (s : ComplexSeed (Fin n)) (x : Fin n → Bool) :
    complexPhaseVector s x =
      Complex.I ^ (complexQuadForm (complexMatrixEquiv n s) x).val /
        (Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℂ) := by
  rw [complexPhaseVector, complex_phase_eq_matrix]

end QatlibClassicalShadows.Papers.EquatStabSh25.MatrixParametrization
