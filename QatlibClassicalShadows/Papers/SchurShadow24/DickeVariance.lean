/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarMoments
public import Mathlib.MeasureTheory.Group.Integral
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator

@[expose] public section

/-!
# Pauli-Y variance in the two-copy Dicke measurement

On the one-row, one-excitation input of [GrierLiuMahajan2024], Appendix D,
the actual two-copy Born density gives the Pauli-Y shadow variance 32/5.
The square of the complex off-diagonal entry in Lemma 63 gives 16/5
in this case. The underlying Haar moments are taken on the qubit unitary
group, and rotating the relative phase exchanges the real and imaginary
parts of the cross-coordinate. The general variance identity and its
asymptotic regime have wider scope.

## References

* [Grier, Liu, and Mahajan, 2024][GrierLiuMahajan2024]
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped ComplexConjugate Matrix
open Qatlib.Papers.Trainability23.HaarAverages (haarUnitaryGroup haarUnitaryGroup_isHaarMeasure
  haarUnitaryGroup_univ)
open Qatlib.Papers.AmpInvReqTang26.Reductions (gkkt_haar_entry_moment)

namespace Qatlib.Papers.SchurShadow24.DickeVariance

noncomputable section

local instance matrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance matrixBorel (m n : Type*) [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

/-- The physical two-dimensional Haar outcome coordinate. -/
abbrev Gate := Matrix.unitaryGroup (Fin 2) ℂ

/-- The normalized Haar law on one-qubit gates. -/
def haar : Measure Gate := haarUnitaryGroup (Fin 2)

/-- The probability weight in coordinate zero of the first column. -/
def weight (u : Gate) : ℝ := Complex.normSq ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0)

/-- The phase-sensitive overlap of the two coordinates of the first column. -/
def cross (u : Gate) : ℂ :=
  conj ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0)

/-- The remaining coordinate probability is the complement of the first. -/
theorem weight_complement (u : Gate) :
    Complex.normSq ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 - weight u := by
  have hmat := Matrix.mem_unitaryGroup_iff'.mp u.property
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) hmat
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.add_re, Complex.mul_re, sub_eq_add_neg] at h00
  simp only [weight, Complex.normSq_apply]
  linarith

/-- The relative-coordinate overlap gives the product of the coordinate weights. -/
theorem cross_weight (u : Gate) :
    Complex.normSq (cross u) = weight u * (1 - weight u) := by
  rw [cross, Complex.normSq_mul, Complex.normSq_conj, ← weight, weight_complement]

/-- A unit-modulus phase on the second coordinate gives an actual matrix-unitary gate. -/
def phaseGate (z : ℂ) (hz : Complex.normSq z = 1) : Gate :=
  ⟨Matrix.diagonal ![1, z], Matrix.mem_unitaryGroup_iff.mpr (by
    have hnorm : z * conj z = 1 := by
      rw [Complex.mul_conj, hz, Complex.ofReal_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, hnorm])⟩

/-- Applying the phase changes the relative overlap by exactly that phase. -/
theorem cross_phase (z : ℂ) (hz : Complex.normSq z = 1) (u : Gate) :
    cross (phaseGate z hz * u) = z * cross u := by
  simp [cross, phaseGate, Matrix.diagonal_mul]
  ring

/-- Applying the phase preserves the first component weight. -/
theorem weight_phase (z : ℂ) (hz : Complex.normSq z = 1) (u : Gate) :
    weight (phaseGate z hz * u) = weight u := by
  simp [weight, phaseGate, Matrix.diagonal_mul]

/-- The coordinate moments come from the actual normalized Haar law. -/
theorem weight_moment (p : ℕ) :
    (∫ u : Gate, weight u ^ p ∂haar) = 1 / (p + 1 : ℝ) := by
  unfold haar weight
  simp_rw [Complex.normSq_eq_norm_sq, ← pow_mul]
  rw [gkkt_haar_entry_moment]
  simp only [Fintype.card_fin, Nat.reduceSub, Nat.factorial_one, Nat.cast_one, mul_one]
  rw [Nat.add_comm 1 p, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hp : (p.factorial : ℝ) ≠ 0 := by positivity
  have hp' : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp


/-- The two-copy vector in the weight-one symmetric subspace. -/
def dicke : (Fin 2 × Fin 2) → ℂ :=
  fun ij => if ij.1 = ij.2 then 0 else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- First-column outcome state of the qubit Haar unitary. -/
def column (u : Gate) (i : Fin 2) : ℂ :=
  (u : Matrix (Fin 2) (Fin 2) ℂ) i 0

/-- Tensor square of the outcome column. -/
def tensorColumn (u : Gate) (ij : Fin 2 × Fin 2) : ℂ := column u ij.1 * column u ij.2

/-- The Born density from the symmetric subspace of two qubits. -/
def born (u : Gate) : ℝ :=
  3 * Complex.normSq (dotProduct (fun ij => conj (dicke ij)) (tensorColumn u))

/-- The one-row output matrix, including the identity subtraction in the estimator. -/
def rowShadow (u : Gate) : Matrix (Fin 2) (Fin 2) ℂ :=
  (4 : ℂ) • Matrix.vecMulVec (column u) (fun i => conj (column u i)) - 1

/-- The physical signed statistic for the standard Pauli-Y observable. -/
def signed (u : Gate) : ℝ :=
  (Matrix.trace (Qatlib.Concepts.ChannelTheory.Stinespring.pauliY * rowShadow u)).re

/-- The squared overlap with the Dicke input gives the reweighted Haar density. -/
theorem born_weight (u : Gate) : born u = 6 * (weight u * (1 - weight u)) := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Complex.normSq (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.normSq_ofReal, ← sq, inv_pow, hsq]
    norm_num
  have hdot : dotProduct (fun ij => conj (dicke ij)) (tensorColumn u) =
      (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (column u 0 * column u 1) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, dicke, tensorColumn]
    ring
  rw [born, hdot, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, hn]
  have hfour : Complex.normSq (2 : ℂ) = 4 := by
    norm_num [Complex.normSq_apply]
  rw [hfour]
  change 3 * (4 * (1 / 2) * (weight u * Complex.normSq (column u 1))) = _
  rw [show Complex.normSq (column u 1) = 1 - weight u from weight_complement u]
  ring

/-- The trace of the actual estimator is eight times the imaginary cross-coordinate. -/
theorem signed_cross (u : Gate) : signed u = 8 * (cross u).im := by
  rw [signed, Qatlib.Concepts.ChannelTheory.Stinespring.trace_pauliY_mul]
  simp [rowShadow, cross, column, Matrix.vecMulVec, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, smul_eq_mul]
  ring

local instance haarIsHaar : haar.IsHaarMeasure := haarUnitaryGroup_isHaarMeasure (Fin 2)

/-- The product of the two coordinate probabilities of the Haar column. -/
def radial (u : Gate) : ℝ := weight u * (1 - weight u)

private theorem entry_continuous (i : Fin 2) : Continuous (fun u : Gate => column u i) :=
  (((continuous_apply (0 : Fin 2) : Continuous (fun v : Fin 2 → ℂ => v 0)).comp
      (continuous_apply i : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i))).comp
      continuous_subtype_val)

private theorem weight_continuous : Continuous weight := by
  change Continuous (fun u => Complex.normSq (column u 0))
  simp_rw [Complex.normSq_eq_norm_sq]
  exact (entry_continuous 0).norm.pow 2

private theorem radial_continuous : Continuous radial :=
  weight_continuous.mul (continuous_const.sub weight_continuous)

private theorem cross_continuous : Continuous cross :=
  (continuous_star.comp (entry_continuous 0)).mul (entry_continuous 1)

private theorem integrable_on_haar {f : Gate → ℝ} (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The squared radial factor is evaluated using the second, third, and fourth Haar moments. -/
theorem radial_moment : (∫ u : Gate, radial u ^ 2 ∂haar) = 1 / 30 := by
  calc
    _ = ∫ u : Gate, weight u ^ 2 - 2 * weight u ^ 3 + weight u ^ 4 ∂haar := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by unfold radial; ring)
    _ = _ := by
      have h2 : Integrable (fun u : Gate => weight u ^ 2) haar :=
        integrable_on_haar (weight_continuous.pow 2)
      have h3 : Integrable (fun u : Gate => 2 * weight u ^ 3) haar :=
        integrable_on_haar (continuous_const.mul (weight_continuous.pow 3))
      have h4 : Integrable (fun u : Gate => weight u ^ 4) haar :=
        integrable_on_haar (weight_continuous.pow 4)
      have hadd :
          (∫ u : Gate, weight u ^ 2 - 2 * weight u ^ 3 + weight u ^ 4 ∂haar) =
            (∫ u : Gate, weight u ^ 2 - 2 * weight u ^ 3 ∂haar) +
              (∫ u : Gate, weight u ^ 4 ∂haar) := by
        simpa only [Pi.sub_apply] using integral_add (h2.sub h3) h4
      rw [hadd, integral_sub h2 h3, integral_const_mul,
        weight_moment, weight_moment, weight_moment]
      norm_num

/-- Phase rotation makes the squared real and imaginary cross coordinates equiprobable. -/
theorem imag_moment :
    (∫ u : Gate, radial u * (cross u).im ^ 2 ∂haar) = 1 / 60 := by
  let fi (u : Gate) : ℝ := radial u * (cross u).im ^ 2
  let fr (u : Gate) : ℝ := radial u * (cross u).re ^ 2
  have hphase : Complex.normSq Complex.I = 1 := by norm_num [Complex.normSq_apply]
  have hfr : Integrable fr haar :=
    integrable_on_haar (radial_continuous.mul ((Complex.continuous_re.comp cross_continuous).pow 2))
  have hfi : Integrable fi haar :=
    integrable_on_haar (radial_continuous.mul ((Complex.continuous_im.comp cross_continuous).pow 2))
  have hs : (∫ u, fr u ∂haar) = ∫ u, fi u ∂haar := by
    rw [← integral_mul_left_eq_self fi (phaseGate Complex.I hphase)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u => by
      simp [fi, fr, radial, weight_phase, cross_phase, Complex.mul_im])
  have htotal : (∫ u, fr u + fi u ∂haar) = 1 / 30 := by
    rw [← radial_moment]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u => by
      have hn := cross_weight u
      rw [Complex.normSq_apply] at hn
      change _ = radial u at hn
      unfold fr fi
      linear_combination (radial u) * hn)
  rw [integral_add hfr hfi, hs] at htotal
  linarith

/-- The signed Born mean vanishes under a half-turn of the second coordinate. -/
theorem born_mean :
    (∫ u : Gate, born u * signed u ∂haar) = 0 := by
  let f (u : Gate) := born u * signed u
  have hphase : Complex.normSq (-1 : ℂ) = 1 := by norm_num [Complex.normSq_apply]
  have hneg : (∫ u, -f u ∂haar) = ∫ u, f u ∂haar := by
    rw [← integral_mul_left_eq_self f (phaseGate (-1) hphase)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u => by
      simp [f, born_weight, signed_cross, weight_phase, cross_phase])
  rw [integral_neg] at hneg
  linarith

/-- Actual Born reweighting yields the exact second moment of the Pauli-Y shadow. -/
theorem born_second :
    (∫ u : Gate, born u * signed u ^ 2 ∂haar) = 32 / 5 := by
  calc
    _ = ∫ u : Gate, 384 * (radial u * (cross u).im ^ 2) ∂haar := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by
        change born u * signed u ^ 2 = _
        rw [born_weight, signed_cross]
        unfold radial
        ring)
    _ = _ := by rw [integral_const_mul, imag_moment]; norm_num

/-- The Born density of the Dicke input has unit mass. -/
theorem born_mass : (∫ u : Gate, born u ∂haar) = 1 := by
  have h1 := integrable_on_haar weight_continuous
  have h2 : Integrable (fun u : Gate => weight u ^ 2) haar :=
    integrable_on_haar (weight_continuous.pow 2)
  have hfirst : (∫ u : Gate, weight u ∂haar) = 1 / 2 := by
    simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using weight_moment 1
  calc
    _ = ∫ u : Gate, 6 * (weight u - weight u ^ 2) ∂haar := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by
        rw [born_weight]
        ring)
    _ = _ := by
      rw [integral_const_mul, integral_sub h1 h2, hfirst, weight_moment]
      norm_num

/-- The literal formula uses the square of the measured Pauli-Y entry. -/
def printed : ℂ := (4 / 5 : ℂ) * (2 + 2 + 2 +
  2 * (Qatlib.Concepts.ChannelTheory.Stinespring.pauliY 0 1) ^ 2)

/-- The literal expression gives sixteen fifths for the actual Pauli-Y matrix. -/
theorem printed_value : printed = 16 / 5 := by
  change (4 / 5 : ℂ) * (2 + 2 + 2 + 2 * (-Complex.I) ^ 2) = 16 / 5
  rw [neg_sq, Complex.I_sq]
  norm_num

/-- The source's two-copy Pauli-Y variance instance, including the printed value. -/
def DickePauliLaw : Prop :=
  (∫ u : Gate, born u ∂haar) = 1 ∧
    (∫ u : Gate, born u * signed u ∂haar) = 0 ∧
    (∫ u : Gate, born u * signed u ^ 2 ∂haar) = 32 / 5 ∧
    printed = 16 / 5

/-- The actual centered variance and the printed expression differ for the same observable. -/
theorem pauli_y_discrepancy : DickePauliLaw :=
  ⟨born_mass, born_mean, born_second, printed_value⟩

end

end Qatlib.Papers.SchurShadow24.DickeVariance
