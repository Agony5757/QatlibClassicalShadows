module

public import QatlibClassicalShadows.Papers.EquatStabSh25.LowOrderMoments
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Informational completeness and frame operators for (R)ESPOVM

[EquatStabSh25], Appendix F Lemmas 6–7 and Proposition 4 Eqs. (F1)–(F8),
characterize informational completeness by invertibility of the weighted POVM
frame operator, prove that ESPOVM alone has a null eigenvalue and is not
informationally complete for `n ≥ 1`, prove that ESPOVM together with the
computational basis has a strictly positive-definite invertible frame operator
with explicit inverse, and characterize the transpose-even operator span of
RESPOVM together with the computational basis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators Classical
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.LowOrderMoments
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction

namespace QatlibClassicalShadows.Papers.EquatStabSh25.FrameCompleteness

private theorem conj_mul_self (z : ℂ) : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

section GeneralFrame

variable {J α : Type} [Fintype J] [Fintype α]

/-- Vectorize an operator `M` into its superket `|M⟩⟩` (Appendix F, Lemma 6). -/
def vecOp (M : Matrix J J ℂ) : J × J → ℂ := fun p => M p.1 p.2

/-- Column-vectorization matrix `V` of Eq. (F1) for a finite operator family `E`. -/
def vecMatrix (E : α → Matrix J J ℂ) : Matrix (J × J) α ℂ :=
  Matrix.of fun p a => vecOp (E a) p

/-- Weighted frame operator `F = ∑_a w_a⁻¹ |E_a⟩⟩⟨⟨E_a|` of Eq. (F2). -/
def frameOp (E : α → Matrix J J ℂ) (w : α → ℝ) : Matrix (J × J) (J × J) ℂ :=
  ∑ a : α, ((w a)⁻¹ : ℂ) • vecMulVec (vecOp (E a)) (star (vecOp (E a)))

/-- Quadratic form of the weighted frame operator (Appendix F, Lemma 7). -/
theorem frame_op_quad (E : α → Matrix J J ℂ) (w : α → ℝ) (v : J × J → ℂ) :
    (star v ⬝ᵥ (frameOp E w *ᵥ v)).re =
      ∑ a : α, (w a)⁻¹ * Complex.normSq (star (vecOp (E a)) ⬝ᵥ v) := by
  have hterm (a : α) :
      star v ⬝ᵥ ((((w a)⁻¹ : ℂ) • vecMulVec (vecOp (E a)) (star (vecOp (E a)))) *ᵥ v) =
        ((w a)⁻¹ : ℂ) * (Complex.normSq (star (vecOp (E a)) ⬝ᵥ v) : ℂ) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec, dotProduct_smul,
      op_smul_eq_mul, Matrix.star_dotProduct v (vecOp (E a)), Complex.star_def, conj_mul_self]
  have hsum :
      star v ⬝ᵥ (frameOp E w *ᵥ v) =
        ∑ a : α, ((w a)⁻¹ : ℂ) * (Complex.normSq (star (vecOp (E a)) ⬝ᵥ v) : ℂ) := by
    simp only [frameOp, Matrix.sum_mulVec, dotProduct_sum, hterm]
  rw [hsum]
  change Complex.reAddGroupHom _ = _
  simp only [map_sum, Complex.coe_reAddGroupHom, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Lemma 7 kernel identity: `F v = 0` iff every vectorized effect is orthogonal to `v`. -/
theorem ker_frame_eq_ker_vec_adj (E : α → Matrix J J ℂ) (w : α → ℝ)
    (hw : ∀ a, 0 < w a) (v : J × J → ℂ) :
    frameOp E w *ᵥ v = 0 ↔ ∀ a : α, star (vecOp (E a)) ⬝ᵥ v = 0 := by
  constructor
  · intro hv a
    have hq := frame_op_quad E w v
    rw [hv, dotProduct_zero, Complex.zero_re] at hq
    have hnn (b : α) : 0 ≤ (w b)⁻¹ * Complex.normSq (star (vecOp (E b)) ⬝ᵥ v) :=
      mul_nonneg (inv_nonneg.mpr (hw b).le) (Complex.normSq_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn b).mp hq.symm a (mem_univ a)
    rcases mul_eq_zero.mp hzero with hwinv | hns
    · exact False.elim ((inv_ne_zero (hw a).ne') hwinv)
    · exact Complex.normSq_eq_zero.mp hns
  · intro horth
    simp only [frameOp, Matrix.sum_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [horth a]

/-- Appendix F, Lemmas 6–7: for strictly positive weights, the frame operator is invertible
if and only if the effects span the full operator space `Matrix J J ℂ`. -/
theorem frame_invertible_iff_spans [DecidableEq J] (E : α → Matrix J J ℂ) (w : α → ℝ)
    (hw : ∀ a, 0 < w a) :
    IsUnit (frameOp E w) ↔ Submodule.span ℂ (Set.range E) = ⊤ := by
  constructor
  · intro hunit
    rcases hunit.exists_right_inv with ⟨G, hG⟩
    rw [eq_top_iff]
    intro M _
    let u := G *ᵥ vecOp M
    have hMu : frameOp E w *ᵥ u = vecOp M := by
      simp only [u, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
    have hM : M = ∑ a : α, (((w a)⁻¹ : ℂ) * (star (vecOp (E a)) ⬝ᵥ u)) • E a := by
      ext i j
      have hij := congrFun hMu (i, j)
      simp only [frameOp, Matrix.sum_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, vecOp] at hij
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hij]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hM]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hspan
    have hinj : Function.Injective (Matrix.mulVecLin (frameOp E w)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have horth := (ker_frame_eq_ker_vec_adj E w hw v).mp hv
      have hall : ∀ M : Matrix J J ℂ, star (vecOp M) ⬝ᵥ v = 0 := by
        intro M
        have hmem : M ∈ Submodule.span ℂ (Set.range E) := by rw [hspan]; trivial
        induction hmem using Submodule.span_induction with
        | mem N hN =>
          rcases hN with ⟨a, rfl⟩
          exact horth a
        | zero =>
          change star (0 : J × J → ℂ) ⬝ᵥ v = 0
          simp
        | add N₁ N₂ _ _ ih₁ ih₂ =>
          have hadd : vecOp (N₁ + N₂) = vecOp N₁ + vecOp N₂ := rfl
          rw [hadd, star_add, add_dotProduct, ih₁, ih₂, add_zero]
        | smul c N _ ih =>
          have hsmul : vecOp (c • N) = c • vecOp N := rfl
          rw [hsmul, star_smul, smul_dotProduct, ih, smul_zero]
      have hself := hall (Matrix.of fun i j => v (i, j))
      have hre : ∑ p : J × J, Complex.normSq (v p) = 0 := by
        have := congrArg Complex.re hself
        simpa [dotProduct, vecOp, Pi.star_apply, Complex.star_def, conj_mul_self,
          ← Complex.ofReal_sum] using this
      funext p
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hre p (mem_univ p))
    have hbij : Function.Bijective (Matrix.mulVecLin (frameOp E w)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : (J × J → ℂ) ≃ₗ[ℂ] (J × J → ℂ) := LinearEquiv.ofBijective _ hbij
    let G : Matrix (J × J) (J × J) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
    have hFG : frameOp E w * G = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      simp only [G, Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
        LinearMap.comp_apply, LinearMap.id_apply]
      exact e.apply_symm_apply v
    have hGF : G * frameOp E w = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      simp only [G, Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
        LinearMap.comp_apply, LinearMap.id_apply]
      exact e.symm_apply_apply v
    exact ⟨⟨frameOp E w, G, hFG, hGF⟩, rfl⟩

end GeneralFrame

section EquatorialFrames

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Normalized ESPOVM POVM effect `2ⁿ / |S_n^eq| |ϕ_A^eq⟩⟨ϕ_A^eq|`. -/
def esEffect (s : ComplexSeed I) : Matrix (I → Bool) (I → Bool) ℂ :=
  ((Fintype.card (I → Bool) : ℂ) / (Fintype.card (ComplexSeed I) : ℂ)) •
    vecMulVec (complexPhaseVector s) (star (complexPhaseVector s))

/-- Trace weight `tr(esEffect s) = 2ⁿ / |S_n^eq|`. -/
def esWeight (_ : ComplexSeed I) : ℝ :=
  (Fintype.card (I → Bool) : ℝ) / (Fintype.card (ComplexSeed I) : ℝ)

/-- Computational-basis POVM effect `|x⟩⟨x|`. -/
def compEffect (x : I → Bool) : Matrix (I → Bool) (I → Bool) ℂ :=
  Matrix.of fun i j => if i = x ∧ j = x then 1 else 0

/-- Joint ESPOVM + computational-basis effect family. -/
def jointEffect : ComplexSeed I ⊕ (I → Bool) → Matrix (I → Bool) (I → Bool) ℂ
  | .inl s => esEffect s
  | .inr x => compEffect x

/-- Trace weights of the joint ESPOVM + computational-basis family. -/
def jointWeight : ComplexSeed I ⊕ (I → Bool) → ℝ
  | .inl s => esWeight s
  | .inr _ => 1

/-- Unnormalized Bell pairing `∑ |xx⟩⟨yy|` over `ℂ`. -/
def complexBellPairOp (I : Type) : Matrix (PairWord I) (PairWord I) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- Off-diagonal Bell pairing `∑_{x ≠ y} |xx⟩⟨yy|` in Eq. (F5). -/
def offDiagBellOp (I : Type) : Matrix (PairWord I) (PairWord I) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 ≠ q.1 then 1 else 0

private theorem card_words_pos : (0 : ℝ) < (Fintype.card (I → Bool) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := I → Bool)

private theorem card_words_ne_zero : (Fintype.card (I → Bool) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr card_words_pos.ne'

private theorem esWeight_pos (s : ComplexSeed I) : 0 < esWeight s :=
  div_pos card_words_pos (by exact_mod_cast Fintype.card_pos (α := ComplexSeed I))

private theorem jointWeight_pos (a : ComplexSeed I ⊕ (I → Bool)) : 0 < jointWeight a := by
  cases a with
  | inl s => exact esWeight_pos s
  | inr _ => exact zero_lt_one

/-- Trace of each ESPOVM effect equals `esWeight s`. -/
theorem esEffect_trace (s : ComplexSeed I) : (esEffect s).trace = (esWeight s : ℂ) := by
  have hu : (vecMulVec (complexPhaseVector s) (star (complexPhaseVector s))).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      complex_phase_unit, Complex.ofReal_one]
  simp only [esEffect, esWeight, trace_smul, hu, smul_eq_mul, mul_one, Complex.ofReal_div,
    Complex.ofReal_natCast]

/-- Appendix F, Eqs. (F4)–(F5): the ESPOVM frame operator equals `(I + ∑_{x ≠ y} |xx⟩⟨yy|) / 2ⁿ`. -/
theorem es_frame_op_eq :
    frameOp (esEffect (I := I)) esWeight =
      ((Fintype.card (I → Bool) : ℂ)⁻¹) •
        ((1 : Matrix (PairWord I) (PairWord I) ℂ) + offDiagBellOp I) := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, e⟩
  have h2 := congrArg (fun M : Matrix (PairWord I) (PairWord I) ℂ => M (a, e) (b, c))
    (complex_second_moment (I := I))
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    complexSwapOp, complexDiagPairOp, Matrix.of_apply, sqVector, map_mul] at h2
  have hs_ne : (Fintype.card (ComplexSeed I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ComplexSeed I)
  have hlhs :
      frameOp (esEffect (I := I)) esWeight (a, b) (c, e) =
        (Fintype.card (I → Bool) : ℂ) * ((Fintype.card (ComplexSeed I) : ℂ)⁻¹ *
          ∑ s : ComplexSeed I,
            complexPhaseVector s a * complexPhaseVector s e *
              ((starRingEnd ℂ) (complexPhaseVector s b) *
                (starRingEnd ℂ) (complexPhaseVector s c))) := by
    simp only [frameOp, esEffect, esWeight, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, vecOp, Pi.star_apply, Complex.star_def, smul_eq_mul, map_mul,
      Complex.conj_conj, map_div₀, Complex.conj_natCast, Complex.ofReal_div,
      Complex.ofReal_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp [card_words_ne_zero, hs_ne]
  rw [hlhs, h2, ← mul_assoc]
  have hscale : (Fintype.card (I → Bool) : ℂ) * ((Fintype.card (I → Bool) : ℂ) ^ 2)⁻¹ =
      (Fintype.card (I → Bool) : ℂ)⁻¹ := by
    field_simp [card_words_ne_zero]
  rw [hscale]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, offDiagBellOp,
    Matrix.of_apply, smul_eq_mul]
  congr 1
  by_cases h1 : a = b ∧ e = c
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hae : a = e
    · subst hae; simp
    · simp [hae, Ne.symm hae]
  · by_cases h2 : a = c ∧ e = b
    · rcases h2 with ⟨rfl, rfl⟩
      have hne : a ≠ e := fun heq => h1 ⟨heq, heq.symm⟩
      simp [hne, Ne.symm hne]
    · have hpair1 : (a, e) ≠ (b, c) := fun hp => h1 ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      have hpair2 : (a, b) ≠ (c, e) := fun hp => h2 ⟨congrArg Prod.fst hp, (congrArg Prod.snd hp).symm⟩
      have hnot_diag : ¬ (a = e ∧ b = c ∧ a = b) := fun ⟨x1, x2, x3⟩ =>
        h1 ⟨x3, x1.symm.trans (x3.trans x2)⟩
      have hnot_off : ¬ (a = b ∧ c = e ∧ a ≠ c) := fun ⟨x1, x2, _⟩ => h1 ⟨x1, x2.symm⟩
      simp [hpair1, hpair2, hnot_diag, hnot_off, h2]

/-- The computational-basis frame operator equals `∑ |xx⟩⟨xx|`. -/
theorem comp_frame_op_eq :
    frameOp (compEffect (I := I)) (fun _ => 1) = complexDiagPairOp I := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, e⟩
  simp only [frameOp, compEffect, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, vecOp,
    Pi.star_apply, Complex.star_def, smul_eq_mul, Matrix.of_apply, Complex.ofReal_one, inv_one,
    one_mul, complexDiagPairOp]
  have hterm (x : I → Bool) :
      (if a = x ∧ b = x then (1 : ℂ) else 0) *
          (starRingEnd ℂ) (if c = x ∧ e = x then 1 else 0) =
        if x = a then (if a = b ∧ c = e ∧ a = c then 1 else 0) else 0 := by
    by_cases hxa : x = a
    · subst x
      by_cases h : a = b ∧ c = e ∧ a = c
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · by_cases hab : a = b
        · subst hab
          have hnot : ¬ (c = a ∧ e = a) := fun ⟨hc, he⟩ => h ⟨rfl, hc.trans he.symm, hc.symm⟩
          have hnot2 : ¬ (c = e ∧ a = c) := fun ⟨h1, h2⟩ => h ⟨rfl, h1, h2⟩
          simp [hnot, hnot2]
        · simp [hab, Ne.symm hab]
    · simp [hxa, Ne.symm hxa]
  simp_rw [hterm]
  simp

/-- Appendix F, Eq. (F6): for `n ≥ 1`, `|0ⁿ, 0ⁿ⟩ - |1ⁿ, 1ⁿ⟩` is a nonzero null vector of `F_es`. -/
theorem es_frame_null_eigenvector [Nonempty I] :
    ∃ v : PairWord I → ℂ, v ≠ 0 ∧ frameOp (esEffect (I := I)) esWeight *ᵥ v = 0 := by
  let z0 : I → Bool := fun _ => false
  let z1 : I → Bool := fun _ => true
  have hne : z0 ≠ z1 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro h
    exact Bool.false_ne_true (congrFun h i)
  let v : PairWord I → ℂ := fun p => if p = (z0, z0) then 1 else if p = (z1, z1) then -1 else 0
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have := congrFun hv (z0, z0)
    simp [v] at this
  · rw [es_frame_op_eq, Matrix.smul_mulVec]
    funext p
    rcases p with ⟨a, b⟩
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Matrix.mulVec, dotProduct]
    have hsum :
        (∑ x : PairWord I, offDiagBellOp I (a, b) x * v x) =
          if a = b then (if a ≠ z0 then (1 : ℂ) else 0) + (if a ≠ z1 then -1 else 0) else 0 := by
      have hterm (x : PairWord I) :
          offDiagBellOp I (a, b) x * v x =
            (if x = (z0, z0) then (if a = b ∧ a ≠ z0 then (1 : ℂ) else 0) else 0) +
              (if x = (z1, z1) then (if a = b ∧ a ≠ z1 then -1 else 0) else 0) := by
        simp only [offDiagBellOp, Matrix.of_apply]
        by_cases hx0 : x = (z0, z0)
        · subst hx0
          have h01 : (z0, z0) ≠ (z1, z1) := fun h => hne (congrArg Prod.fst h)
          by_cases hab : a = b
          · subst hab; by_cases ha0 : a = z0 <;> simp [v, h01, ha0]
          · simp [v, h01, hab]
        · by_cases hx1 : x = (z1, z1)
          · subst hx1
            by_cases hab : a = b
            · subst hab; by_cases ha1 : a = z1 <;> simp [v, hx0, ha1]
            · simp [v, hx0, hab]
          · simp [v, hx0, hx1]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      by_cases hab : a = b <;> simp [hab]
    rw [hsum]
    by_cases hab : a = b
    · subst hab
      by_cases ha0 : a = z0
      · subst ha0; simp [v, hne]
      · by_cases ha1 : a = z1
        · subst ha1; simp [v, ha0]
        · simp [v, ha0, ha1]
    · have hne0 : (a, b) ≠ (z0, z0) := fun h => hab ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
      have hne1 : (a, b) ≠ (z1, z1) := fun h => hab ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
      simp [v, hab, hne0, hne1]

/-- Appendix F, Proposition 4 (negative part): ESPOVM alone is not informationally complete
for any nonempty register (`n ≥ 1`). -/
theorem es_not_ic [Nonempty I] :
    ¬ IsUnit (frameOp (esEffect (I := I)) esWeight) ∧
      Submodule.span ℂ (Set.range (esEffect (I := I))) ≠ ⊤ := by
  have hnotunit : ¬ IsUnit (frameOp (esEffect (I := I)) esWeight) := by
    intro hunit
    rcases es_frame_null_eigenvector (I := I) with ⟨v, hvne, hv0⟩
    rcases hunit.exists_left_inv with ⟨G, hG⟩
    have : v = 0 := by
      calc
        v = (G * frameOp (esEffect (I := I)) esWeight) *ᵥ v := by rw [hG, Matrix.one_mulVec]
        _ = G *ᵥ (frameOp (esEffect (I := I)) esWeight *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    exact hvne this
  exact ⟨hnotunit, fun hspan => hnotunit ((frame_invertible_iff_spans _ _ esWeight_pos).mpr hspan)⟩

/-- Appendix F, Eq. (F8): the joint ESPOVM + computational frame operator equals
`2⁻ⁿ I + 2⁻ⁿ ∑|xx⟩⟨yy| + (1 - 2⁻ⁿ) ∑|xx⟩⟨xx|`. -/
theorem joint_frame_op_eq :
    frameOp (jointEffect (I := I)) jointWeight =
      ((Fintype.card (I → Bool) : ℂ)⁻¹) • (1 : Matrix (PairWord I) (PairWord I) ℂ) +
        ((Fintype.card (I → Bool) : ℂ)⁻¹) • complexBellPairOp I +
        (1 - (Fintype.card (I → Bool) : ℂ)⁻¹) • complexDiagPairOp I := by
  have hsplit :
      frameOp (jointEffect (I := I)) jointWeight =
        frameOp (esEffect (I := I)) esWeight + frameOp (compEffect (I := I)) (fun _ => 1) := by
    simp only [frameOp, Fintype.sum_sum_type, jointEffect, jointWeight]
  rw [hsplit, es_frame_op_eq, comp_frame_op_eq]
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, e⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, offDiagBellOp,
    complexBellPairOp, complexDiagPairOp, Matrix.of_apply, smul_eq_mul]
  by_cases h1 : a = b ∧ c = e
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]
  · have hnot_off : ¬ (a = b ∧ c = e ∧ a ≠ c) := fun ⟨x, y, _⟩ => h1 ⟨x, y⟩
    have hnot_diag : ¬ (a = b ∧ c = e ∧ a = c) := fun ⟨x, y, _⟩ => h1 ⟨x, y⟩
    simp [h1, hnot_off, hnot_diag]

/-- Explicit closed-form inverse of the joint ESPOVM + computational frame operator. -/
def jointFrameInv (I : Type) [Fintype I] [LinearOrder I] : Matrix (PairWord I) (PairWord I) ℂ :=
  (Fintype.card (I → Bool) : ℂ) • (1 : Matrix (PairWord I) (PairWord I) ℂ) +
    (1 - (Fintype.card (I → Bool) : ℂ)) • complexDiagPairOp I -
    ((2 * (Fintype.card (I → Bool) : ℂ))⁻¹) • complexBellPairOp I

private theorem diag_mul_diag :
    complexDiagPairOp I * complexDiagPairOp I = complexDiagPairOp I := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, e⟩
  simp only [Matrix.mul_apply]
  have hterm (x : PairWord I) :
      complexDiagPairOp I (a, b) x * complexDiagPairOp I x (c, e) =
        if x = (a, a) then (if a = b ∧ c = e ∧ a = c then (1 : ℂ) else 0) else 0 := by
    simp only [complexDiagPairOp, Matrix.of_apply]
    by_cases hx : x = (a, a)
    · subst hx
      by_cases h : a = b ∧ c = e ∧ a = c
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · by_cases hab : a = b
        · subst hab
          have hnot : ¬ (c = e ∧ a = c) := fun ⟨h1, h2⟩ => h ⟨rfl, h1, h2⟩
          simp [hnot]
        · simp [hab]
    · have hnot : ¬ (x.1 = x.2 ∧ a = x.1) := fun ⟨h1, h2⟩ =>
        hx (Prod.ext h2.symm (h1.symm.trans h2.symm))
      by_cases hab : a = b
      · subst hab; simp [hx, hnot]
      · simp [hx, hab]
  simp_rw [hterm]
  simp [complexDiagPairOp]

private theorem diag_mul_bell :
    complexDiagPairOp I * complexBellPairOp I = complexBellPairOp I := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, e⟩
  simp only [Matrix.mul_apply]
  have hterm (x : PairWord I) :
      complexDiagPairOp I (a, b) x * complexBellPairOp I x (c, e) =
        if x = (a, a) then (if a = b ∧ c = e then (1 : ℂ) else 0) else 0 := by
    simp only [complexDiagPairOp, complexBellPairOp, Matrix.of_apply]
    by_cases hx : x = (a, a)
    · subst hx
      by_cases hab : a = b <;> by_cases hce : c = e <;> simp [hab, hce]
    · have hnot : ¬ (x.1 = x.2 ∧ a = x.1) := fun ⟨h1, h2⟩ =>
        hx (Prod.ext h2.symm (h1.symm.trans h2.symm))
      by_cases hab : a = b
      · subst hab; simp [hx, hnot]
      · simp [hx, hab]
  simp_rw [hterm]
  simp [complexBellPairOp]

private theorem bell_mul_diag :
    complexBellPairOp I * complexDiagPairOp I = complexBellPairOp I := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, e⟩
  simp only [Matrix.mul_apply]
  have hterm (x : PairWord I) :
      complexBellPairOp I (a, b) x * complexDiagPairOp I x (c, e) =
        if x = (c, c) then (if a = b ∧ c = e then (1 : ℂ) else 0) else 0 := by
    simp only [complexDiagPairOp, complexBellPairOp, Matrix.of_apply]
    by_cases hx : x = (c, c)
    · subst hx
      by_cases hab : a = b <;> by_cases hce : c = e <;> simp [hab, hce]
    · have hnot : ¬ (x.1 = x.2 ∧ c = e ∧ x.1 = c) := fun ⟨h1, _, h3⟩ =>
        hx (Prod.ext h3 (h1.symm.trans h3))
      simp [hx, hnot]
  simp_rw [hterm]
  simp [complexBellPairOp]

private theorem bell_mul_bell :
    complexBellPairOp I * complexBellPairOp I =
      (Fintype.card (I → Bool) : ℂ) • complexBellPairOp I := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, e⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  by_cases h : a = b ∧ c = e
  · rcases h with ⟨rfl, rfl⟩
    have hinner (x : I → Bool) :
        (∑ y : I → Bool, complexBellPairOp I (a, a) (x, y) * complexBellPairOp I (x, y) (c, c)) = 1 := by
      simp [complexBellPairOp, Finset.sum_ite_eq]
    simp_rw [hinner]
    simp [complexBellPairOp]
  · have hzero (x y : I → Bool) :
        complexBellPairOp I (a, b) (x, y) * complexBellPairOp I (x, y) (c, e) = 0 := by
      simp only [complexBellPairOp, Matrix.of_apply]
      by_cases hab : a = b
      · have hce : c ≠ e := fun hc => h ⟨hab, hc⟩
        simp [hce]
      · simp [hab]
    simp_rw [hzero]
    simp [complexBellPairOp, h]

/-- Appendix F, Eq. (F8): the joint ESPOVM + computational frame operator is strictly positive definite. -/
theorem joint_frame_pos_def (v : PairWord I → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (frameOp (jointEffect (I := I)) jointWeight *ᵥ v)).re := by
  rw [joint_frame_op_eq]
  have h1 : (star v ⬝ᵥ ((1 : Matrix (PairWord I) (PairWord I) ℂ) *ᵥ v)).re =
      ∑ p : PairWord I, Complex.normSq (v p) := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, conj_mul_self,
      ← Complex.ofReal_sum, Complex.ofReal_re]
  have h2 : (star v ⬝ᵥ (complexBellPairOp I *ᵥ v)).re =
      Complex.normSq (∑ x : I → Bool, v (x, x)) := by
    have hbell : star v ⬝ᵥ (complexBellPairOp I *ᵥ v) =
        (starRingEnd ℂ) (∑ x : I → Bool, v (x, x)) * (∑ y : I → Bool, v (y, y)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single y]
        · simp [complexBellPairOp]
        · intro z _ hzy; simp [complexBellPairOp, Ne.symm hzy]
        · simp
      · intro b _ hba
        simp [complexBellPairOp, Ne.symm hba]
      · simp
    rw [hbell, conj_mul_self, Complex.ofReal_re]
  have h3 : (star v ⬝ᵥ (complexDiagPairOp I *ᵥ v)).re =
      ∑ x : I → Bool, Complex.normSq (v (x, x)) := by
    have hdiag : star v ⬝ᵥ (complexDiagPairOp I *ᵥ v) =
        ∑ x : I → Bool, (Complex.normSq (v (x, x)) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · have hcol :
            (∑ x : PairWord I, complexDiagPairOp I (a, a) x * v x) = v (a, a) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · simp [complexDiagPairOp, Finset.sum_ite_eq]
          · intro x _ hxa; simp [complexDiagPairOp, Ne.symm hxa]
          · simp
        rw [hcol, conj_mul_self]
      · intro b _ hba; simp [complexDiagPairOp, Ne.symm hba]
      · simp
    rw [hdiag, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hdecomp :
      (star v ⬝ᵥ ((((Fintype.card (I → Bool) : ℂ)⁻¹) • (1 : Matrix (PairWord I) (PairWord I) ℂ) +
            ((Fintype.card (I → Bool) : ℂ)⁻¹) • complexBellPairOp I +
            (1 - (Fintype.card (I → Bool) : ℂ)⁻¹) • complexDiagPairOp I) *ᵥ v)).re =
        (Fintype.card (I → Bool) : ℝ)⁻¹ * (∑ p : PairWord I, Complex.normSq (v p)) +
          (Fintype.card (I → Bool) : ℝ)⁻¹ * Complex.normSq (∑ x : I → Bool, v (x, x)) +
          (1 - (Fintype.card (I → Bool) : ℝ)⁻¹) * ∑ x : I → Bool, Complex.normSq (v (x, x)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re]
    have hc1 : ((Fintype.card (I → Bool) : ℂ)⁻¹) = (((Fintype.card (I → Bool) : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp
    have hc2 : (1 - (Fintype.card (I → Bool) : ℂ)⁻¹) =
        (((1 - (Fintype.card (I → Bool) : ℝ)⁻¹ : ℝ) : ℂ)) := by
      simp
    rw [hc2, hc1, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1, h2, h3]
  rw [hdecomp]
  have hvpos : 0 < ∑ p : PairWord I, Complex.normSq (v p) := by
    have ⟨p, hp⟩ : ∃ p, v p ≠ 0 := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨p, mem_univ p, Complex.normSq_pos.mpr hp⟩
  have hd_ge_one : (1 : ℝ) ≤ (Fintype.card (I → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := I → Bool)
  have h1m : 0 ≤ 1 - (Fintype.card (I → Bool) : ℝ)⁻¹ := by
    have : (Fintype.card (I → Bool) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge_one
    linarith
  have ht1 : 0 < (Fintype.card (I → Bool) : ℝ)⁻¹ * ∑ p : PairWord I, Complex.normSq (v p) :=
    mul_pos (inv_pos.mpr card_words_pos) hvpos
  have ht2 : 0 ≤ (Fintype.card (I → Bool) : ℝ)⁻¹ * Complex.normSq (∑ x : I → Bool, v (x, x)) :=
    mul_nonneg (inv_nonneg.mpr card_words_pos.le) (Complex.normSq_nonneg _)
  have ht3 : 0 ≤ (1 - (Fintype.card (I → Bool) : ℝ)⁻¹) *
      ∑ x : I → Bool, Complex.normSq (v (x, x)) :=
    mul_nonneg h1m (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  linarith

private theorem joint_frame_alg_inv {R : Type} [Ring R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R]
    (d : ℂ) (hd : d ≠ 0) (D B : R)
    (hDD : D * D = D) (hDB : D * B = B) (hBD : B * D = B) (hBB : B * B = d • B) :
    (d⁻¹ • (1 : R) + d⁻¹ • B + (1 - d⁻¹) • D) *
        (d • (1 : R) + (1 - d) • D - (2 * d)⁻¹ • B) = 1 ∧
      (d • (1 : R) + (1 - d) • D - (2 * d)⁻¹ • B) *
        (d⁻¹ • (1 : R) + d⁻¹ • B + (1 - d⁻¹) • D) = 1 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hcoef1 : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
  have hcoef1' : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  have hcoefD : d⁻¹ * (1 - d) + (1 - d⁻¹) * d + (1 - d⁻¹) * (1 - d) = 0 := by
    field_simp [hd]; ring
  have hcoefD' : d * (1 - d⁻¹) + (1 - d) * d⁻¹ + (1 - d) * (1 - d⁻¹) = 0 := by
    field_simp [hd]; ring
  have hcoefB : d⁻¹ * d + d⁻¹ * (1 - d) - d⁻¹ * (2 * d)⁻¹ - d⁻¹ * ((2 * d)⁻¹ * d) -
      (1 - d⁻¹) * (2 * d)⁻¹ = 0 := by
    field_simp [hd, h2]; ring
  have hcoefB' : d * d⁻¹ + (1 - d) * d⁻¹ - (2 * d)⁻¹ * d⁻¹ - (2 * d)⁻¹ * (d⁻¹ * d) -
      (2 * d)⁻¹ * (1 - d⁻¹) = 0 := by
    field_simp [hd, h2]; ring
  constructor
  · calc
      (d⁻¹ • (1 : R) + d⁻¹ • B + (1 - d⁻¹) • D) *
          (d • (1 : R) + (1 - d) • D - (2 * d)⁻¹ • B)
        = (d⁻¹ * d) • (1 : R) +
            (d⁻¹ * (1 - d) + (1 - d⁻¹) * d + (1 - d⁻¹) * (1 - d)) • D +
            (d⁻¹ * d + d⁻¹ * (1 - d) - d⁻¹ * (2 * d)⁻¹ - d⁻¹ * ((2 * d)⁻¹ * d) -
              (1 - d⁻¹) * (2 * d)⁻¹) • B := by
          simp only [mul_sub, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            smul_smul, hDD, hDB, hBD, hBB]
          module
      _ = 1 := by rw [hcoefB, hcoefD, hcoef1, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  · calc
      (d • (1 : R) + (1 - d) • D - (2 * d)⁻¹ • B) *
          (d⁻¹ • (1 : R) + d⁻¹ • B + (1 - d⁻¹) • D)
        = (d * d⁻¹) • (1 : R) +
            (d * (1 - d⁻¹) + (1 - d) * d⁻¹ + (1 - d) * (1 - d⁻¹)) • D +
            (d * d⁻¹ + (1 - d) * d⁻¹ - (2 * d)⁻¹ * d⁻¹ - (2 * d)⁻¹ * (d⁻¹ * d) -
              (2 * d)⁻¹ * (1 - d⁻¹)) • B := by
          simp only [sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            smul_smul, hDD, hDB, hBD, hBB]
          module
      _ = 1 := by rw [hcoefB', hcoefD', hcoef1', one_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- Explicit right and left matrix inverse identity for the joint frame operator. -/
theorem joint_frame_mul_inv :
    frameOp (jointEffect (I := I)) jointWeight * jointFrameInv I = 1 ∧
      jointFrameInv I * frameOp (jointEffect (I := I)) jointWeight = 1 := by
  rw [joint_frame_op_eq, jointFrameInv]
  exact joint_frame_alg_inv (R := Matrix (PairWord I) (PairWord I) ℂ)
    (Fintype.card (I → Bool) : ℂ) card_words_ne_zero
    (complexDiagPairOp I) (complexBellPairOp I)
    diag_mul_diag diag_mul_bell bell_mul_diag bell_mul_bell

/-- Appendix F, Proposition 4 (positive part): ESPOVM together with the computational basis
has an invertible frame operator and is informationally complete. -/
theorem joint_frame_is_ic :
    IsUnit (frameOp (jointEffect (I := I)) jointWeight) ∧
      Submodule.span ℂ (Set.range (jointEffect (I := I))) = ⊤ := by
  have hunit : IsUnit (frameOp (jointEffect (I := I)) jointWeight) :=
    ⟨⟨frameOp (jointEffect (I := I)) jointWeight, jointFrameInv I,
      joint_frame_mul_inv.1, joint_frame_mul_inv.2⟩, rfl⟩
  exact ⟨hunit, (frame_invertible_iff_spans _ _ jointWeight_pos).mp hunit⟩

/-- Joint RESPOVM + computational-basis effect family in `Matrix (I → Bool) (I → Bool) ℂ`. -/
def realJointEffect : (PhaseCoefficients I → Bool) ⊕ (I → Bool) →
    Matrix (I → Bool) (I → Bool) ℂ
  | .inl s =>
      ((Fintype.card (I → Bool) : ℂ) / (Fintype.card (PhaseCoefficients I → Bool) : ℂ)) •
        vecMulVec (fun z => (realPhaseVector (liftPhase s true) z : ℂ))
          (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)))
  | .inr x => compEffect x

/-- Appendix F / §III real boundary: the span of RESPOVM and computational-basis effects
is precisely the subspace of transpose-symmetric complex operators `Aᵀ = A`. -/
theorem real_joint_spans_transpose_even (A : Matrix (I → Bool) (I → Bool) ℂ) :
    Aᵀ = A ↔ A ∈ Submodule.span ℂ (Set.range (realJointEffect (I := I))) := by
  constructor
  · intro hsym
    have hinv := real_channel_inverse_symm A hsym
    rw [← hinv]
    have h1 : realEquatChannel A ∈ Submodule.span ℂ (Set.range (realJointEffect (I := I))) := by
      simp only [realEquatChannel]
      refine Submodule.sum_mem _ fun s _ => ?_
      have hterm :
          (((Fintype.card (I → Bool) : ℂ) / (Fintype.card (PhaseCoefficients I → Bool) : ℂ)) *
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (A *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ)))) •
            vecMulVec (fun z => (realPhaseVector (liftPhase s true) z : ℂ))
              (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ))) =
            (star (fun z => (realPhaseVector (liftPhase s true) z : ℂ)) ⬝ᵥ
              (A *ᵥ fun z => (realPhaseVector (liftPhase s true) z : ℂ))) •
              realJointEffect (.inl s) := by
        simp [realJointEffect, smul_smul, mul_comm]
      rw [hterm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl s, rfl⟩)
    have h2 : compBasisChannel A ∈ Submodule.span ℂ (Set.range (realJointEffect (I := I))) := by
      have hdiag : compBasisChannel A = ∑ x : I → Bool, A x x • realJointEffect (.inr x) := by
        ext i j
        simp only [compBasisChannel, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
          realJointEffect, compEffect, Matrix.of_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          simp
        · have hzero (x : I → Bool) : A x x * (if i = x ∧ j = x then (1 : ℂ) else 0) = 0 := by
            have hnot : ¬ (i = x ∧ j = x) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
            simp [hnot]
          simp [hij, hzero]
      rw [hdiag]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr x, rfl⟩)
    have hone : (1 : Matrix (I → Bool) (I → Bool) ℂ) ∈
        Submodule.span ℂ (Set.range (realJointEffect (I := I))) := by
      have hid : (1 : Matrix (I → Bool) (I → Bool) ℂ) = ∑ x : I → Bool, realJointEffect (.inr x) := by
        ext i j
        simp only [Matrix.one_apply, Matrix.sum_apply, realJointEffect, compEffect, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · have hzero (x : I → Bool) : (if i = x ∧ j = x then (1 : ℂ) else 0) = 0 := by
            have hnot : ¬ (i = x ∧ j = x) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
            simp [hnot]
          simp [hij, hzero]
      rw [hid]
      exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨.inr x, rfl⟩
    rw [realInverseChannel]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) h2)
      (Submodule.smul_mem _ _ hone)
  · intro hmem
    induction hmem using Submodule.span_induction with
    | mem M hM =>
      rcases hM with ⟨a, rfl⟩
      cases a with
      | inl s =>
        ext i j
        simp [realJointEffect, vecMulVec_apply, Pi.star_apply,
          Complex.conj_ofReal, mul_comm]
      | inr x =>
        ext i j
        simp [realJointEffect, compEffect, and_comm]
    | zero =>
      simp
    | add M₁ M₂ _ _ ih₁ ih₂ =>
      rw [Matrix.transpose_add, ih₁, ih₂]
    | smul c M _ ih =>
      rw [Matrix.transpose_smul, ih]

end EquatorialFrames

end QatlibClassicalShadows.Papers.EquatStabSh25.FrameCompleteness
