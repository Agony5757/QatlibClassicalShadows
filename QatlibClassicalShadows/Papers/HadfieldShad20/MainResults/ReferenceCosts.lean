/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single- and multi-reference local cost factors

The local formulas in Eqs. (14), (23), and (24) of [HadfieldLoc20] are evaluated
on explicit Pauli matrices and computational-basis transitions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace Qatlib.Papers.HadfieldShad20.MainResults.ReferenceCosts

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments
open Matrix
open scoped BigOperators

/-- The computational-basis index, with `true` denoting the positive `Z` eigenstate. -/
def basisIndex (b : Bool) : Fin 2 := if b then 0 else 1

/-- The transition `|b⟩⟨c|` in the computational basis. -/
def basisTransition (b c : Bool) : Operator 2 :=
  Matrix.single (basisIndex b) (basisIndex c) 1

/-- The real sign `(-1)^b`. -/
def referenceSign (b : Bool) : ℝ := if b then 1 else -1

/-- A computational-basis pure state is the positive/negative `Z` projector. -/
theorem basisTransition_self (b : Bool) : basisTransition b b = PauliProjector 2 b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [basisTransition, basisIndex, PauliProjector, pauliMatrix_two, pauliZ,
      Matrix.single]

/-- Unequal basis transitions have the phase used in Eq. (23). -/
theorem basisTransition_ne (b c : Bool) (h : b ≠ c) :
    basisTransition b c = (1 / 2 : ℂ) •
      (pauliX + (((referenceSign b : ℝ) : ℂ) * Complex.I) • pauliY) := by
  cases b <;> cases c
  all_goals simp_all [referenceSign, basisTransition, basisIndex]
  all_goals ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, Matrix.single, Matrix.add_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul]

/-- The one-site real moment in a computational basis state. -/
noncomputable def referenceLocalMoment (b : Bool) (u v : Option (Fin 3)) : ℝ :=
  if u = v then 1
  else if (u = some 2 ∧ v = none) ∨ (u = none ∧ v = some 2) then referenceSign b else 0

/-- The real local moment is the trace of the two Pauli factors in either order. -/
theorem referenceLocalMoment_trace (b : Bool) (u v : Option (Fin 3)) :
    referenceLocalMoment b u v =
      (Matrix.trace (tensorPauliWordFactor u * tensorPauliWordFactor v * basisTransition b b)).re := by
  rw [basisTransition_self]
  cases u with
  | none =>
    cases v with
    | none =>
      cases b <;>
        norm_num [referenceLocalMoment, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
    | some r =>
      cases b <;> fin_cases r <;>
        norm_num [referenceLocalMoment, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
  | some q =>
    cases v with
    | none =>
      cases b <;> fin_cases q <;>
        norm_num [referenceLocalMoment, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
    | some r =>
      cases b <;> fin_cases q <;> fin_cases r <;>
        norm_num [referenceLocalMoment, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]

/-- Compatible Pauli factors have a real trace in a computational basis state. -/
theorem referenceLocalMoment_im (b : Bool) (u v : Option (Fin 3))
    (h : ∀ q r, u = some q → v = some r → q = r) :
    (Matrix.trace (tensorPauliWordFactor u * tensorPauliWordFactor v * basisTransition b b)).im = 0 := by
  rw [basisTransition_self]
  cases u with
  | none =>
    cases v with
    | none =>
      cases b <;>
        norm_num [tensorPauliWordFactor, PauliProjector, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
    | some r =>
      cases b <;> fin_cases r <;>
        norm_num [tensorPauliWordFactor, PauliProjector, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
  | some q =>
    cases v with
    | none =>
      cases b <;> fin_cases q <;>
        norm_num [tensorPauliWordFactor, PauliProjector, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
    | some r =>
      have hqr := h q r rfl rfl
      subst r
      cases b <;> fin_cases q <;>
        norm_num [tensorPauliWordFactor, PauliProjector, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]

/-- The single-reference local factor in Proposition 1, Eq. (14). -/
noncomputable def singleReferenceLocal (beta : FinDist (Fin 3)) (b : Bool)
    (u v : Option (Fin 3)) : ℝ :=
  match u, v with
  | none, none => 1
  | some q, some r => if q = r then (beta.prob q)⁻¹ else 0
  | some 2, none | none, some 2 => referenceSign b
  | _, _ => 0

/-- The normalized biased local moment is exactly the printed single-reference factor. -/
theorem singleReferenceLocal_normalized (beta : FinDist (Fin 3)) (b : Bool)
    (u v : Option (Fin 3)) :
    pairLocalFactor beta u v *
        (3 : ℝ) ^ (if u.isSome || v.isSome then 1 else 0) *
        (3 : ℝ) ^ (if u.isSome && v.isSome then 1 else 0) *
        referenceLocalMoment b (cancelLocal u v) none =
      singleReferenceLocal beta b u v := by
  cases u with
  | none =>
    cases v with
    | none =>
      cases b <;>
        norm_num [pairLocalFactor, cancelLocal, referenceLocalMoment, singleReferenceLocal, referenceSign]
    | some r =>
      cases b <;> fin_cases r <;>
        norm_num [pairLocalFactor, cancelLocal, referenceLocalMoment, singleReferenceLocal, referenceSign]
  | some q =>
    cases v with
    | none =>
      cases b <;> fin_cases q <;>
        norm_num [pairLocalFactor, cancelLocal, referenceLocalMoment, singleReferenceLocal, referenceSign]
    | some r =>
      cases b <;> fin_cases q <;> fin_cases r <;>
        norm_num [pairLocalFactor, cancelLocal, referenceLocalMoment, singleReferenceLocal, referenceSign]
      all_goals ring

/-- The sitewise condition defining influential pairs in Eq. (15). -/
def LocalInfluential (u v : Option (Fin 3)) : Prop :=
  u = v ∨ (u = some 2 ∧ v = none) ∨ (u = none ∧ v = some 2)

/-- Every nonzero single-reference local factor satisfies the influential-pair condition. -/
theorem singleReferenceLocal_influential (beta : FinDist (Fin 3)) (b : Bool)
    (u v : Option (Fin 3)) (h : singleReferenceLocal beta b u v ≠ 0) :
    LocalInfluential u v := by
  cases u with
  | none =>
    cases v with
    | none => exact Or.inl rfl
    | some r =>
      fin_cases r
      · simp [singleReferenceLocal] at h
      · simp [singleReferenceLocal] at h
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | some q =>
    cases v with
    | none =>
      fin_cases q
      · simp [singleReferenceLocal] at h
      · simp [singleReferenceLocal] at h
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | some r =>
      by_cases hqr : q = r
      · exact Or.inl (congrArg some hqr)
      · simp [singleReferenceLocal, hqr] at h

/-- The off-diagonal local factor `h` in Eq. (23), including its phase. -/
noncomputable def multiReferenceH (b : Bool) (u v : Option (Fin 3)) : ℂ :=
  match u, v with
  | some 0, none | none, some 0 => 1
  | some 1, none | none, some 1 => ((referenceSign b : ℝ) : ℂ) * Complex.I
  | _, _ => 0

/-- On unequal bits, `h` is the weighted transition trace from Eq. (23). -/
theorem multiReferenceH_trace (beta : FinDist (Fin 3)) (b c : Bool) (hbc : b ≠ c)
    (u v : Option (Fin 3)) :
    multiReferenceH b u v = (pairLocalFactor beta u v : ℂ) *
      (3 : ℂ) ^ (if u.isSome && v.isSome then 2
        else if u.isSome || v.isSome then 1 else 0) *
      Matrix.trace (tensorPauliWordFactor u * tensorPauliWordFactor v * basisTransition b c) := by
  rw [basisTransition_ne b c hbc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul,
    trace_pauliX_mul, trace_pauliY_mul, smul_eq_mul]
  cases b <;> cases c
  all_goals simp_all
  all_goals cases u with
  | none =>
    cases v with
    | none =>
      norm_num [multiReferenceH, tensorPauliWordFactor, Matrix.mul_apply, Fin.sum_univ_two]
    | some r =>
      fin_cases r <;>
        norm_num [multiReferenceH, pairLocalFactor, referenceSign, tensorPauliWordFactor,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ,
          Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring
  | some q =>
    cases v with
    | none =>
      fin_cases q <;>
        norm_num [multiReferenceH, pairLocalFactor, referenceSign, tensorPauliWordFactor,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ,
          Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring
    | some r =>
      fin_cases q <;> fin_cases r <;>
        norm_num [multiReferenceH, pairLocalFactor, referenceSign, tensorPauliWordFactor,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ,
          Matrix.mul_apply, Fin.sum_univ_two]

/-- On equal bits, the same `g` as Proposition 1 is the actual transition trace. -/
theorem singleReferenceLocal_trace (beta : FinDist (Fin 3)) (b : Bool)
    (u v : Option (Fin 3)) :
    ((singleReferenceLocal beta b u v : ℝ) : ℂ) =
      (pairLocalFactor beta u v : ℂ) *
        (3 : ℂ) ^ (if u.isSome && v.isSome then 2
          else if u.isSome || v.isSome then 1 else 0) *
        Matrix.trace (tensorPauliWordFactor u * tensorPauliWordFactor v * basisTransition b b) := by
  rw [basisTransition_self]
  cases u with
  | none =>
    cases v with
    | none =>
      cases b <;>
        norm_num [singleReferenceLocal, pairLocalFactor, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
    | some r =>
      cases b <;> fin_cases r <;>
        norm_num [singleReferenceLocal, pairLocalFactor, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
  | some q =>
    cases v with
    | none =>
      cases b <;> fin_cases q <;>
        norm_num [singleReferenceLocal, pairLocalFactor, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]
    | some r =>
      cases b <;> fin_cases q <;> fin_cases r <;>
        norm_num [singleReferenceLocal, pairLocalFactor, referenceSign, tensorPauliWordFactor,
          PauliProjector, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliX, pauliY, pauliZ]

/-- The computational product reference `⊗ᵢ (I + (-1)^bᵢ Z)/2`. -/
noncomputable def computationalReference {n : ℕ} (b : Fin n → Bool) : Operator (2 ^ n) :=
  tensorPauliProduct n (fun i => basisTransition (b i) (b i))

/-- Traces of ordered Pauli products factor into the single-reference local moments. -/
theorem computationalReference_pairTrace {n : ℕ} (b : Fin n → Bool)
    (u v : Fin n → Option (Fin 3)) (h : pauliWordsCompatible u v) :
    (Matrix.trace (tensorPauliWord n u * tensorPauliWord n v * computationalReference b)).re =
      ∏ i, referenceLocalMoment (b i) (u i) (v i) := by
  simp only [tensorPauliWord, computationalReference,
    tensorPauliProduct_mul, tensorPauliProduct_trace]
  have hreal (i : Fin n) :
      Matrix.trace (tensorPauliWordFactor (u i) * tensorPauliWordFactor (v i) *
        basisTransition (b i) (b i)) = ((referenceLocalMoment (b i) (u i) (v i) : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa using (referenceLocalMoment_trace (b i) (u i) (v i)).symm
    · simpa using referenceLocalMoment_im (b i) (u i) (v i) (h i)
  rw [show (∏ i, Matrix.trace (tensorPauliWordFactor (u i) * tensorPauliWordFactor (v i) *
      basisTransition (b i) (b i))) =
      ∏ i, ((referenceLocalMoment (b i) (u i) (v i) : ℝ) : ℂ) from by
    apply Finset.prod_congr rfl
    intro i _
    exact hreal i]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- A global pair is influential when every site is equal or `{I,Z}`. -/
def InfluentialPair {n : ℕ} (u v : Fin n → Option (Fin 3)) : Prop :=
  ∀ i, LocalInfluential (u i) (v i)

/-- The β-dependent single-reference sum over nonidentity influential pairs. -/
noncomputable def singleReferenceCost {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (b : Fin n → Bool) (c : (Fin n → Option (Fin 3)) → ℝ) : ℝ := by
  classical
  exact ∑ u : Fin n → Option (Fin 3), ∑ v : Fin n → Option (Fin 3),
    if (∃ i, (u i).isSome) ∧ (∃ i, (v i).isSome) ∧ InfluentialPair u v then
      c u * c v * ∏ i, singleReferenceLocal (beta i) (b i) (u i) (v i) else 0

/-- A nonzero local product forces the pair to be influential. -/
theorem singleReference_product_influential {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (b : Fin n → Bool) (u v : Fin n → Option (Fin 3))
    (h : (∏ i, singleReferenceLocal (beta i) (b i) (u i) (v i)) ≠ 0) :
    InfluentialPair u v := by
  intro i
  apply singleReferenceLocal_influential (beta i) (b i) (u i) (v i)
  exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)

end Qatlib.Papers.HadfieldShad20.MainResults.ReferenceCosts
