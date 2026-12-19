/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.HadfieldShad20.MainResults.ConditionalGroups
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowVariance.SparsePauliCovariance

/-!
# Locally-biased Pauli measurement moments

The uniform tensor-Pauli instrument supplies conditional Born laws for every axis
string.  Independent finite axis distributions then give the actual locally-biased
record law.  This module proves Eqs. (7)–(11) of [HadfieldLoc20], including the
positive-probability hypothesis on every active axis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace Qatlib.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.HadfieldShad20.MainResults.ConditionalGroups
open scoped BigOperators
open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring

/-- Pair an axis string with a sign string as a tensor-Pauli measurement record. -/
def recordAx {n : ℕ} (a : Fin n → Fin 3) (b : Reg n) : Fin n → Fin 3 × Bool :=
  fun i => (a i, b i)

/-- The axis component of a record is unchanged by pairing. -/
@[simp] theorem recordAx_fst {n : ℕ} (a : Fin n → Fin 3) (b : Reg n) (i : Fin n) :
    (recordAx a b i).1 = a i := rfl

/-- The outcome component of a record is unchanged by pairing. -/
@[simp] theorem recordAx_snd {n : ℕ} (a : Fin n → Fin 3) (b : Reg n) (i : Fin n) :
    (recordAx a b i).2 = b i := rfl

/-- Independent product of the finite axis distributions. -/
noncomputable def axisProductLaw {n : ℕ} (beta : Fin n → FinDist (Fin 3)) :
    FinDist (Fin n → Fin 3) where
  prob a := ∏ i, (beta i).prob (a i)
  nonneg a := Finset.prod_nonneg fun i _ => (beta i).nonneg (a i)
  sum_one := by
    have hswap : (∑ a : Fin n → Fin 3, ∏ i, (beta i).prob (a i)) =
        ∑ a ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 3))),
          ∏ i, (beta i).prob (a i) := Finset.sum_congr rfl fun _ _ => rfl
    rw [hswap, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun i _ => (beta i).sum_one

/-- The independent-axis record probability factors over coordinate laws. -/
@[simp] theorem axisProductLaw_prob {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (a : Fin n → Fin 3) : (axisProductLaw beta).prob a = ∏ i, (beta i).prob (a i) := rfl

/-- Expectation of a product of coordinate scores factorizes over the independent axes. -/
theorem axisProductLaw_expect_prod {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (g : Fin n → Fin 3 → ℝ) :
    (∑ a : Fin n → Fin 3, (axisProductLaw beta).prob a * ∏ i, g i (a i)) =
      ∏ i, (∑ x, (beta i).prob x * g i x) := by
  have hterm (a : Fin n → Fin 3) :
      (axisProductLaw beta).prob a * ∏ i, g i (a i) =
        ∏ i, ((beta i).prob (a i) * g i (a i)) := by
    rw [axisProductLaw_prob, ← Finset.prod_mul_distrib]
  calc
    _ = ∑ a : Fin n → Fin 3, ∏ i, ((beta i).prob (a i) * g i (a i)) :=
      Finset.sum_congr rfl fun a _ => hterm a
    _ = ∑ a ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 3))),
          ∏ i, ((beta i).prob (a i) * g i (a i)) := Finset.sum_congr rfl fun _ _ => rfl
    _ = _ := (Finset.prod_univ_sum
      (t := fun _ : Fin n => (Finset.univ : Finset (Fin 3)))
      (f := fun i x => (beta i).prob x * g i x)).symm

/-- The conditional Born law for signs after fixing the measurement axes. -/
noncomputable def conditionalSignLaw (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (a : Fin n → Fin 3) : FinDist (Reg n) where
  prob b := (3 : ℝ) ^ n * (tensorPauliLaw n ρ hρ).prob (recordAx a b)
  nonneg b := mul_nonneg (by positivity) ((tensorPauliLaw n ρ hρ).nonneg _)
  sum_one := by
    change (∑ b : Reg n, (3 : ℝ) ^ n *
      (tensorPauliLaw n ρ hρ).prob (fun i => (a i, b i))) = 1
    rw [← Finset.mul_sum, tensorPauliLaw_axis_mass]
    exact mul_one_div_cancel (by positivity)

/-- The actual joint law of independent axes and their conditional Born outcomes. -/
noncomputable def biasedRecordLaw {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) :
    FinDist ((Fin n → Fin 3) × Reg n) :=
  jointLaw (axisProductLaw beta) (conditionalSignLaw n ρ hρ)

/-- The reciprocal-bias factor from Eq. (4). -/
noncomputable def biasedLocalFactor (beta : FinDist (Fin 3)) (u : Option (Fin 3)) (a : Fin 3) : ℝ :=
  match u with
  | none => 1
  | some q => if a = q then (beta.prob q)⁻¹ / 3 else 0

/-- The local coefficient in the second-moment kernel. -/
noncomputable def pairLocalFactor (beta : FinDist (Fin 3)) (u v : Option (Fin 3)) : ℝ :=
  match u, v with
  | none, none => 1
  | none, some _ | some _, none => 1 / 3
  | some q, some r => if q = r then (beta.prob q)⁻¹ / 9 else 0

/-- Cancellation of two compatible local Pauli factors. -/
def cancelLocal (u v : Option (Fin 3)) : Option (Fin 3) :=
  match u, v with
  | none, x => x | x, none => x | some _, some _ => none

/-- The number of positions occupied by at least one of two Pauli words. -/
def unionWeight {n : ℕ} (u v : Fin n → Option (Fin 3)) : ℕ :=
  ∑ i, if (u i).isSome || (v i).isSome then 1 else 0

/-- The exponent in the fixed-axis two-word measurement effect. -/
def momentWeight {n : ℕ} (u v : Fin n → Option (Fin 3)) : ℕ :=
  ∑ i, if (u i).isSome && (v i).isSome then 2
    else if (u i).isSome || (v i).isSome then 1 else 0

/-- The fixed-axis moment exponent is the union support plus the overlap. -/
theorem momentWeight_eq {n : ℕ} (u v : Fin n → Option (Fin 3)) :
    momentWeight u v = unionWeight u v + pauliWordOverlap u v := by
  simp only [momentWeight, unionWeight, pauliWordOverlap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> cases v i <;> simp

/-- Product of local reciprocal-bias factors. -/
noncomputable def biasedWeight {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3) : ℝ :=
  ∏ i, biasedLocalFactor (beta i) (w i) (a i)

/-- Product of local second-moment coefficients. -/
noncomputable def pairWeight {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (u v : Fin n → Option (Fin 3)) : ℝ :=
  ∏ i, pairLocalFactor (beta i) (u i) (v i)

/-- A Pauli score with the axis and outcome records exposed separately. -/
noncomputable def biasedPauliValueAt {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3) (b : Reg n) : ℝ :=
  biasedWeight beta w a * tensorPauliValue w (recordAx a b)

/-- A Pauli score on an actual biased axis/outcome record. -/
noncomputable def biasedPauliValue {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (w : Fin n → Option (Fin 3)) (z : (Fin n → Fin 3) × Reg n) : ℝ :=
  biasedPauliValueAt beta w z.1 z.2

/-- The normalized local first moment, with positive probability on the active axis. -/
theorem biasedLocalFactor_mean (beta : FinDist (Fin 3)) (u : Option (Fin 3))
    (h : ∀ q, u = some q → 0 < beta.prob q) :
    (∑ a, beta.prob a * biasedLocalFactor beta u a) =
      ((3 : ℝ) ^ (if u.isSome then 1 else 0))⁻¹ := by
  cases u with
  | none => simp [biasedLocalFactor, beta.sum_one]
  | some q =>
    simp only [biasedLocalFactor, Option.isSome_some, ↓reduceIte, pow_one]
    rw [Finset.sum_eq_single q]
    · simp only [ite_true]
      field_simp [(h q rfl).ne']
    · intro b _ hb
      simp [hb]
    · simp

/-- The local second-moment identity, including disjoint supports on unequal axes. -/
theorem biasedLocalFactor_cross_mean (beta : FinDist (Fin 3)) (u v : Option (Fin 3))
    (hu : ∀ q, u = some q → 0 < beta.prob q)
    (hv : ∀ q, v = some q → 0 < beta.prob q) :
    (∑ a, beta.prob a * (biasedLocalFactor beta u a * biasedLocalFactor beta v a)) =
      pairLocalFactor beta u v := by
  cases u with
  | none =>
    cases v with
    | none => simp [biasedLocalFactor, pairLocalFactor, beta.sum_one]
    | some r =>
      simpa [biasedLocalFactor, pairLocalFactor] using biasedLocalFactor_mean beta (some r) hv
  | some q =>
    cases v with
    | none => simpa [biasedLocalFactor, pairLocalFactor] using biasedLocalFactor_mean beta (some q) hu
    | some r =>
      by_cases hqr : q = r
      · subst r
        simp only [biasedLocalFactor, pairLocalFactor, ↓reduceIte]
        rw [Finset.sum_eq_single q]
        · simp only [ite_true]
          field_simp [(hu q rfl).ne']
          norm_num
        · intro b _ hb
          simp [hb]
        · simp
      · simp only [pairLocalFactor, ite_eq_right hqr]
        apply Finset.sum_eq_zero
        intro a _
        by_cases haq : a = q
        · subst a
          simp [biasedLocalFactor, hqr]
        · by_cases har : a = r
          · subst a
            simp [biasedLocalFactor, Ne.symm hqr]
          · simp [biasedLocalFactor, haq, har]

/-- The product reciprocal-bias factor has mean `3 ^ (-weight)`. -/
theorem biasedWeight_mean {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (w : Fin n → Option (Fin 3)) (h : ∀ i q, w i = some q → 0 < (beta i).prob q) :
    (∑ a : Fin n → Fin 3, (axisProductLaw beta).prob a * biasedWeight beta w a) =
      ((3 : ℝ) ^ tensorPauliWeight w)⁻¹ := by
  unfold biasedWeight
  rw [axisProductLaw_expect_prod]
  simp_rw [biasedLocalFactor_mean (beta _) (_ ) (h _)]
  simp only [← Finset.prod_inv_distrib, ← Finset.prod_pow_eq_pow_sum, tensorPauliWeight]

/-- Eq. (8): the product of two reciprocal-bias factors gives the second-moment kernel. -/
theorem biasedWeight_cross_mean {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (u v : Fin n → Option (Fin 3))
    (hu : ∀ i q, u i = some q → 0 < (beta i).prob q)
    (hv : ∀ i q, v i = some q → 0 < (beta i).prob q) :
    (∑ a : Fin n → Fin 3, (axisProductLaw beta).prob a *
      (biasedWeight beta u a * biasedWeight beta v a)) = pairWeight beta u v := by
  unfold biasedWeight pairWeight
  simp_rw [← Finset.prod_mul_distrib]
  rw [axisProductLaw_expect_prod beta
    (fun i a => biasedLocalFactor (beta i) (u i) a * biasedLocalFactor (beta i) (v i) a)]
  exact Finset.prod_congr rfl fun i _ => biasedLocalFactor_cross_mean (beta i) (u i) (v i) (hu i) (hv i)

/-- The active axes of a Pauli word occur in a fixed measurement setting. -/
def CoveredByAxes {n : ℕ} (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3) : Prop :=
  ∀ i q, w i = some q → a i = q

private theorem fixedAxis_sum_product {M : Type*} [CommSemiring M] (n : ℕ)
    (f : Fin n → Bool → M) :
    (∑ b : Reg n, ∏ i, f i (b i)) = ∏ i, ∑ x, f i x := by
  simpa using (Fintype.prod_sum f).symm

private theorem fixedTensorPauliProduct_sum (n : ℕ) (f : Fin n → Bool → Operator 2) :
    (∑ b : Reg n, tensorPauliProduct n (fun i => f i (b i))) =
      tensorPauliProduct n (fun i => ∑ b, f i b) := by
  unfold tensorPauliProduct relabelGate
  ext x y
  simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    pauliProductDensity]
  exact fixedAxis_sum_product n (fun i b =>
    f i b (boolEquivFin2 ((bitVecEquiv n).symm x i))
      (boolEquivFin2 ((bitVecEquiv n).symm y i)))

private theorem biased_local_cross_effect (u v : Option (Fin 3)) (a : Fin 3)
    (h : ∀ q r, u = some q → v = some r → q = r)
    (hu : ∀ q, u = some q → a = q) (hv : ∀ q, v = some q → a = q) :
    (∑ b : Bool,
      ((tensorPauliLocalValue u (a, b) * tensorPauliLocalValue v (a, b) : ℝ) : ℂ) •
        ((1 / 3 : ℂ) • PauliProjector a b)) =
    ((3 : ℂ) ^ (if u.isSome && v.isSome then 2
      else if u.isSome || v.isSome then 1 else 0) / 3) •
      tensorPauliWordFactor (cancelLocal u v) := by
  cases u with
  | none =>
    cases v with
    | none =>
      fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [cancelLocal, tensorPauliLocalValue, tensorPauliWordFactor,
          PauliProjector, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two,
          pauliX, pauliY, pauliZ] <;> norm_num
    | some q =>
      have ha := hv q rfl
      subst a
      fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [cancelLocal, tensorPauliLocalValue, tensorPauliWordFactor,
          PauliProjector, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two,
          pauliX, pauliY, pauliZ] <;> norm_num
      all_goals ring
  | some q =>
    cases v with
    | none =>
      have ha := hu q rfl
      subst a
      fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [cancelLocal, tensorPauliLocalValue, tensorPauliWordFactor,
          PauliProjector, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two,
          pauliX, pauliY, pauliZ] <;> norm_num
      all_goals ring
    | some r =>
      have hqr := h q r rfl rfl
      subst r
      have ha := hu q rfl
      subst a
      fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [cancelLocal, tensorPauliLocalValue, tensorPauliWordFactor,
          PauliProjector, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two,
          pauliX, pauliY, pauliZ] <;> norm_num

private theorem fixedAxis_cross_effect (n : ℕ) (a : Fin n → Fin 3)
    (u v : Fin n → Option (Fin 3)) (h : pauliWordsCompatible u v)
    (hu : CoveredByAxes u a) (hv : CoveredByAxes v a) :
    (∑ b : Reg n,
      (((tensorPauliValue u (recordAx a b) *
        tensorPauliValue v (recordAx a b) : ℝ) : ℂ) •
        ((tensorPauliKraus n (recordAx a b))ᴴ *
          tensorPauliKraus n (recordAx a b)))) =
      ((3 : ℂ) ^ momentWeight u v / (3 : ℂ) ^ n) •
        tensorPauliWord n (pauliWordCancel u v) := by
  simp_rw [tensorPauliKraus_effect]
  simp only [recordAx]
  have ht : ∀ b : Reg n,
      (((tensorPauliValue u (recordAx a b) *
        tensorPauliValue v (recordAx a b) : ℝ) : ℂ) •
        tensorPauliProduct n (fun i => (1 / 3 : ℂ) • PauliProjector (a i) (b i))) =
      tensorPauliProduct n (fun i =>
        ((tensorPauliLocalValue (u i) (a i, b i) *
          tensorPauliLocalValue (v i) (a i, b i) : ℝ) : ℂ) •
          ((1 / 3 : ℂ) • PauliProjector (a i) (b i))) := by
    intro b
    rw [tensorPauliProduct_smul n
      (fun i => ((tensorPauliLocalValue (u i) (a i, b i) *
        tensorPauliLocalValue (v i) (a i, b i) : ℝ) : ℂ))
      (fun i => (1 / 3 : ℂ) • PauliProjector (a i) (b i))]
    congr 1
    simp only [tensorPauliValue, recordAx, Complex.ofReal_mul, Complex.ofReal_prod,
      Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun b _ => ht b)]
  rw [fixedTensorPauliProduct_sum n (fun i b =>
    ((tensorPauliLocalValue (u i) (a i, b) *
      tensorPauliLocalValue (v i) (a i, b) : ℝ) : ℂ) •
      ((1 / 3 : ℂ) • PauliProjector (a i) b))]
  simp_rw [biased_local_cross_effect _ _ _ (h _) (hu _) (hv _)]
  rw [tensorPauliProduct_smul, Finset.prod_div_distrib]
  simp only [momentWeight, ← Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, tensorPauliWord, pauliWordCancel, cancelLocal]
  rfl

private theorem fixedAxis_cross_effect_zero (n : ℕ) (a : Fin n → Fin 3)
    (u v : Fin n → Option (Fin 3))
    (h : ¬ CoveredByAxes u a ∨ ¬ CoveredByAxes v a) :
    (∑ b : Reg n,
      (((tensorPauliValue u (recordAx a b) *
        tensorPauliValue v (recordAx a b) : ℝ) : ℂ) •
        ((tensorPauliKraus n (recordAx a b))ᴴ *
          tensorPauliKraus n (recordAx a b)))) = 0 := by
  have value_zero (w : Fin n → Option (Fin 3)) (hw : ¬ CoveredByAxes w a) :
      ∀ b : Reg n, tensorPauliValue w (recordAx a b) = 0 := by
    simp only [CoveredByAxes, not_forall] at hw
    obtain ⟨i, q, hi, ha⟩ := hw
    intro b
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [tensorPauliLocalValue, hi, ha]
  rcases h with hu | hv
  · have hz := value_zero u hu
    simp [hz]
  · have hz := value_zero v hv
    simp [hz]

/-- Conditional Born outcomes recover the compatible cross moment when both words are covered. -/
theorem conditionalSignLaw_cross_moment (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (a : Fin n → Fin 3) (u v : Fin n → Option (Fin 3))
    (hu : CoveredByAxes u a) (hv : CoveredByAxes v a) :
    (conditionalSignLaw n ρ hρ a).expect (fun b =>
      tensorPauliValue u (recordAx a b) * tensorPauliValue v (recordAx a b)) =
      (3 : ℝ) ^ unionWeight u v * sparsePauliMoment ρ u v := by
  classical
  by_cases h : pauliWordsCompatible u v
  · have he := fixedAxis_cross_effect n a u v h hu hv
    have ht : (Matrix.trace ((∑ b : Reg n,
        (((tensorPauliValue u (recordAx a b) *
          tensorPauliValue v (recordAx a b) : ℝ) : ℂ) •
          ((tensorPauliKraus n (recordAx a b))ᴴ *
            tensorPauliKraus n (recordAx a b)))) * ρ)).re =
        ∑ b : Reg n, (tensorPauliLaw n ρ hρ).prob (recordAx a b) *
          (tensorPauliValue u (recordAx a b) * tensorPauliValue v (recordAx a b)) := by
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        ← tensorPauliLaw_complex_mass n ρ hρ (recordAx a b)]
      norm_cast
      ring
    unfold FinDist.expect conditionalSignLaw
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← ht, he, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hc : ((3 : ℂ) ^ momentWeight u v / (3 : ℂ) ^ n) =
        (((3 : ℝ) ^ momentWeight u v / (3 : ℝ) ^ n : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [hc]
    simp only [sparsePauliMoment, ite_eq_left h, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [momentWeight_eq, pow_add]
    have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h3]
  · have he : (∑ b : Reg n,
        (((tensorPauliValue u (recordAx a b) *
          tensorPauliValue v (recordAx a b) : ℝ) : ℂ) •
          ((tensorPauliKraus n (recordAx a b))ᴴ *
            tensorPauliKraus n (recordAx a b)))) = 0 := by
      simp only [pauliWordsCompatible, not_forall] at h
      obtain ⟨i, q, r, hqi, hri, hab⟩ := h
      have hz : ∀ b : Reg n, tensorPauliValue u (recordAx a b) *
          tensorPauliValue v (recordAx a b) = 0 := by
        intro b
        rw [tensorPauliValue, tensorPauliValue, ← Finset.prod_mul_distrib]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [recordAx, hqi, hri, hu i q hqi, tensorPauliLocalValue, hab]
      simp [hz]
    have ht : (Matrix.trace ((∑ b : Reg n,
        (((tensorPauliValue u (recordAx a b) *
          tensorPauliValue v (recordAx a b) : ℝ) : ℂ) •
          ((tensorPauliKraus n (recordAx a b))ᴴ *
            tensorPauliKraus n (recordAx a b)))) * ρ)).re =
        ∑ b : Reg n, (tensorPauliLaw n ρ hρ).prob (recordAx a b) *
          (tensorPauliValue u (recordAx a b) * tensorPauliValue v (recordAx a b)) := by
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        ← tensorPauliLaw_complex_mass n ρ hρ (recordAx a b)]
      norm_cast
      ring
    unfold FinDist.expect conditionalSignLaw
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← ht, he]
    simp [sparsePauliMoment, h]

/-- Conditional Born outcomes recover a covered Pauli word's real expectation. -/
theorem conditionalSignLaw_value_mean (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (a : Fin n → Fin 3) (w : Fin n → Option (Fin 3))
    (hw : CoveredByAxes w a) :
    (conditionalSignLaw n ρ hρ a).expect (fun b => tensorPauliValue w (recordAx a b)) =
      (3 : ℝ) ^ tensorPauliWeight w * (Matrix.trace (tensorPauliWord n w * ρ)).re := by
  have h := conditionalSignLaw_cross_moment n ρ hρ a w (fun _ => none) hw (by
    intro i q h
    simp at h)
  have hcancel : pauliWordCancel w (fun _ => none) = w := by
    funext i
    cases hi : w i <;> simp [pauliWordCancel, hi]
  simpa [tensorPauliValue, tensorPauliLocalValue, sparsePauliMoment,
    pauliWordsCompatible, pauliWordOverlap, unionWeight, tensorPauliWeight, hcancel] using h

private theorem biasedWeight_eq_zero_of_not_covered {n : ℕ}
    (beta : Fin n → FinDist (Fin 3)) (w : Fin n → Option (Fin 3)) (a : Fin n → Fin 3)
    (h : ¬ CoveredByAxes w a) : biasedWeight beta w a = 0 := by
  simp only [CoveredByAxes, not_forall] at h
  obtain ⟨i, q, hi, ha⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [biasedLocalFactor, hi, ha]

/-- Full first moment of a Pauli word under the actual locally-biased record law. -/
theorem biasedPauliValue_mean {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) (w : Fin n → Option (Fin 3))
    (h : ∀ i q, w i = some q → 0 < (beta i).prob q) :
    (biasedRecordLaw beta ρ hρ).expect (biasedPauliValue beta w) =
      (Matrix.trace (tensorPauliWord n w * ρ)).re := by
  unfold biasedRecordLaw biasedPauliValue biasedPauliValueAt
  rw [group_expect (p := axisProductLaw beta) (q := conditionalSignLaw n ρ hρ)
    (f := fun a b => biasedWeight beta w a * tensorPauliValue w (recordAx a b))]
  have hinner (a : Fin n → Fin 3) :
      (conditionalSignLaw n ρ hρ a).expect (fun b =>
        biasedWeight beta w a * tensorPauliValue w (recordAx a b)) =
        biasedWeight beta w a * ((3 : ℝ) ^ tensorPauliWeight w *
          (Matrix.trace (tensorPauliWord n w * ρ)).re) := by
    by_cases hw : CoveredByAxes w a
    · calc
        _ = biasedWeight beta w a * (conditionalSignLaw n ρ hρ a).expect
            (fun b => tensorPauliValue w (recordAx a b)) := by
          unfold FinDist.expect
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := by rw [conditionalSignLaw_value_mean n ρ hρ a w hw]
    · have hz := biasedWeight_eq_zero_of_not_covered beta w a hw
      simp [FinDist.expect, hz]
  simp_rw [hinner]
  change (axisProductLaw beta).expect (fun a => biasedWeight beta w a *
    ((3 : ℝ) ^ tensorPauliWeight w * (Matrix.trace (tensorPauliWord n w * ρ)).re)) = _
  unfold FinDist.expect
  change (∑ a : Fin n → Fin 3, (axisProductLaw beta).prob a * (biasedWeight beta w a *
    ((3 : ℝ) ^ tensorPauliWeight w * (Matrix.trace (tensorPauliWord n w * ρ)).re))) = _
  calc
    _ = (∑ a : Fin n → Fin 3, (axisProductLaw beta).prob a * biasedWeight beta w a) *
        ((3 : ℝ) ^ tensorPauliWeight w * (Matrix.trace (tensorPauliWord n w * ρ)).re) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [biasedWeight_mean beta w h]
      field_simp [show (3 : ℝ) ^ tensorPauliWeight w ≠ 0 by positivity]

/-- Full second moment of two Pauli words under the actual locally-biased record law. -/
theorem biasedPauliValue_cross_moment {n : ℕ} (beta : Fin n → FinDist (Fin 3))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) (u v : Fin n → Option (Fin 3))
    (hu : ∀ i q, u i = some q → 0 < (beta i).prob q)
    (hv : ∀ i q, v i = some q → 0 < (beta i).prob q) :
    (biasedRecordLaw beta ρ hρ).expect (fun z => biasedPauliValue beta u z * biasedPauliValue beta v z) =
      pairWeight beta u v * ((3 : ℝ) ^ unionWeight u v * sparsePauliMoment ρ u v) := by
  unfold biasedRecordLaw biasedPauliValue biasedPauliValueAt
  rw [group_expect (p := axisProductLaw beta) (q := conditionalSignLaw n ρ hρ)
    (f := fun a b => (biasedWeight beta u a * tensorPauliValue u (recordAx a b)) *
      (biasedWeight beta v a * tensorPauliValue v (recordAx a b)))]
  have hinner (a : Fin n → Fin 3) :
      (conditionalSignLaw n ρ hρ a).expect (fun b =>
        (biasedWeight beta u a * tensorPauliValue u (recordAx a b)) *
          (biasedWeight beta v a * tensorPauliValue v (recordAx a b))) =
        (biasedWeight beta u a * biasedWeight beta v a) *
          ((3 : ℝ) ^ unionWeight u v * sparsePauliMoment ρ u v) := by
    by_cases hc : CoveredByAxes u a ∧ CoveredByAxes v a
    · calc
        _ = (biasedWeight beta u a * biasedWeight beta v a) *
            (conditionalSignLaw n ρ hρ a).expect (fun b =>
              tensorPauliValue u (recordAx a b) * tensorPauliValue v (recordAx a b)) := by
          unfold FinDist.expect
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := by rw [conditionalSignLaw_cross_moment n ρ hρ a u v hc.1 hc.2]
    · rcases not_and_or.mp hc with hnc | hnc
      · have hz := biasedWeight_eq_zero_of_not_covered beta u a hnc
        simp [FinDist.expect, hz]
      · have hz := biasedWeight_eq_zero_of_not_covered beta v a hnc
        simp [FinDist.expect, hz]
  simp_rw [hinner]
  change (axisProductLaw beta).expect (fun a =>
    (biasedWeight beta u a * biasedWeight beta v a) *
      ((3 : ℝ) ^ unionWeight u v * sparsePauliMoment ρ u v)) = _
  unfold FinDist.expect
  change (∑ a : Fin n → Fin 3, (axisProductLaw beta).prob a *
    ((biasedWeight beta u a * biasedWeight beta v a) *
      ((3 : ℝ) ^ unionWeight u v * sparsePauliMoment ρ u v))) = _
  calc
    _ = (∑ a : Fin n → Fin 3, (axisProductLaw beta).prob a *
        (biasedWeight beta u a * biasedWeight beta v a)) *
          ((3 : ℝ) ^ unionWeight u v * sparsePauliMoment ρ u v) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [biasedWeight_cross_mean beta u v hu hv]

/-- A finite real Pauli observable evaluated on a biased record. -/
noncomputable def biasedEnergyValue {n m : ℕ} (beta : Fin n → FinDist (Fin 3))
    (w : Fin m → Fin n → Option (Fin 3)) (c : Fin m → ℝ)
    (z : (Fin n → Fin 3) × Reg n) : ℝ :=
  ∑ j, c j * biasedPauliValue beta (w j) z

/-- Lemma 1 and Eq. (11) for a finite Pauli observable, including its exact variance. -/
theorem biased_energy_mean_and_variance {n m : ℕ} (beta : Fin n → FinDist (Fin 3))
    (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin m → Fin n → Option (Fin 3)) (c : Fin m → ℝ)
    (h : ∀ j i q, w j i = some q → 0 < (beta i).prob q) :
    (biasedRecordLaw beta ρ hρ).expect (biasedEnergyValue beta w c) =
        (Matrix.trace ((∑ j, (c j : ℂ) • tensorPauliWord n (w j)) * ρ)).re ∧
      (biasedRecordLaw beta ρ hρ).variance (biasedEnergyValue beta w c) =
        (∑ j, ∑ l, c j * c l * pairWeight beta (w j) (w l) *
            ((3 : ℝ) ^ unionWeight (w j) (w l) * sparsePauliMoment ρ (w j) (w l))) -
          (Matrix.trace ((∑ j, (c j : ℂ) • tensorPauliWord n (w j)) * ρ)).re ^ 2 := by
  have hmean : (biasedRecordLaw beta ρ hρ).expect (biasedEnergyValue beta w c) =
      (Matrix.trace ((∑ j, (c j : ℂ) • tensorPauliWord n (w j)) * ρ)).re := by
    unfold biasedEnergyValue FinDist.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hm (j : Fin m) : (∑ z, (biasedRecordLaw beta ρ hρ).prob z *
        (c j * biasedPauliValue beta (w j) z)) = c j *
          (Matrix.trace (tensorPauliWord n (w j) * ρ)).re := by
      calc
        _ = c j * (biasedRecordLaw beta ρ hρ).expect (biasedPauliValue beta (w j)) := by
          unfold FinDist.expect
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = _ := by rw [biasedPauliValue_mean beta ρ hρ (w j) (h j)]
    simp_rw [hm]
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_mul, Matrix.trace_smul]
    simp
  have hsecond : (biasedRecordLaw beta ρ hρ).expect (fun z => biasedEnergyValue beta w c z ^ 2) =
      ∑ j, ∑ l, c j * c l * pairWeight beta (w j) (w l) *
            ((3 : ℝ) ^ unionWeight (w j) (w l) * sparsePauliMoment ρ (w j) (w l)) := by
    unfold biasedEnergyValue FinDist.expect
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = c j * c l * (biasedRecordLaw beta ρ hρ).expect
          (fun z => biasedPauliValue beta (w j) z * biasedPauliValue beta (w l) z) := by
        unfold FinDist.expect
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        rw [biasedPauliValue_cross_moment beta ρ hρ (w j) (w l) (h j) (h l)]
        ring
  exact ⟨hmean, by rw [FinDist.variance_eq_expect_sq_sub, hsecond, hmean]⟩

end Qatlib.Papers.HadfieldShad20.MainResults.LocallyBiasedMoments
