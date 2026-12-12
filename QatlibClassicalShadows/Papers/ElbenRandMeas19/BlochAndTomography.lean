/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bloch examples, randomized state tomography, and Loschmidt echo

Formalizes [ElbenRandMeas19] (`1812.02624v2`), §II.B Eqs. (6)–(13), §IV.C Loschmidt echo,
and §V Eqs. (35)–(37):
1. **Single-qubit Bloch example (§II.B.1 Eq. (6))**:
   Expands any single-qubit Hermitian operator `ρ` in the Pauli basis `(I, X, Y, Z)`, proves
   `Tr(ρ²) = (1/2)(1 + |v|²)`, connects `Z_U = P_U(0) - P_U(1) = Tr(U ρ U† σ_z)` to any
   single-qubit unitary 2-design (`E[Z_U] = 0`, `E[Z_U²] = |v|²/3`), and recovers Eq. (6)
   `Tr(ρ²) = (1/2)(1 + 3 E[Z_U²]) = 2 E[P_U(0)² + P_U(1)² - P_U(0) P_U(1)]`.
2. **Two-qubit Bloch & correlation matrix example (§II.B.2 Eqs. (7)–(13))**:
   Expands any two-qubit Hermitian operator in `σ_μ ⊗ σ_ν` with reduced Bloch vectors `v, w` and
   correlation matrix `R`, proves `Tr(ρ²) = (1/4)(1 + |v|² + |w|² + ‖R‖_F²)` (Eq. (9)), expresses
   `Z_U^{(1)}, Z_U^{(2)}, Z_U^{(1,2)}` in computational-basis probabilities (Eqs. (11)–(12)),
   proves `E[(Z^{(1)})²] = |v|²/3`, `E[(Z^{(2)})²] = |w|²/3`, `E[(Z^{(1,2)})²] = ‖R‖_F²/9`
   under independent local 2-designs, and recovers Eq. (13).
3. **Randomized quantum state tomography (§V Eqs. (35)–(37))**:
   Proves the partial-trace swap identity `Tr₂(F (1 ⊗ ρ)) = ρ` (Eq. (35)), global density-matrix
   reconstruction `(D + 1) E_U ∑_s P_U(s) U† |s⟩⟨s| U - 1 = ρ` (Eq. (36)), and local product
   Hamming-kernel density-matrix reconstruction Eq. (37).
4. **Loschmidt echo (§IV.C)**:
   Proves that for pure evolved states `|ψ₁⟩ = V₁ |ψ₀⟩` and `|ψ₂⟩ = V₂ |ψ₀⟩`, the Hilbert–Schmidt
   overlap equals `|⟨ψ₀| V₂† V₁ |ψ₀⟩|²` and is estimated directly by the global (Eq. (33)) and
   local (Eq. (34)) randomized overlap protocols without time-reversed evolution.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ElbenRandMeas19.MainResults
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls

namespace QatlibClassicalShadows.Papers.ElbenRandMeas19.BlochAndTomography

/-! ## Section 1: Single-Qubit Bloch Vector and Rotated `Z_U` Moments (§II.B.1 Eq. (6)) -/

/-- Real Pauli-basis Bloch coordinate `r_p = Re Tr(ρ σ_p)` of a single-qubit matrix `ρ`. -/
def blochCoord (ρ : Operator 2) (p : Pauli1) : ℝ :=
  (ρ * pauli1 p).trace.re

/-- Squared Euclidean norm `|v|² = r_X² + r_Y² + r_Z²` of the single-qubit Bloch vector. -/
def blochNormSq (ρ : Operator 2) : ℝ :=
  (blochCoord ρ (false, true)) ^ 2 + (blochCoord ρ (true, true)) ^ 2 +
    (blochCoord ρ (true, false)) ^ 2

private theorem trace_hermitian_pauli_real (ρ : Operator 2) (hρ : ρᴴ = ρ) (p : Pauli1) :
    ((blochCoord ρ p : ℂ)) = (ρ * pauli1 p).trace := by
  have hconj : star (ρ * pauli1 p).trace = (ρ * pauli1 p).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ, pauli1_hermitian,
      Matrix.trace_mul_comm]
  have him : (ρ * pauli1 p).trace.im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  apply Complex.ext
  · simp [blochCoord]
  · simp [him]

/-- Single-qubit Pauli expansion `ρ = (1/2) ∑_p r_p σ_p` for any Hermitian `ρ : Operator 2`. -/
theorem qubit_bloch_expansion (ρ : Operator 2) (hρ : ρᴴ = ρ) :
    ρ = (1 / 2 : ℂ) • ∑ p : Pauli1, (blochCoord ρ p : ℂ) • pauli1 p := by
  have hexp (i j : Fin 2) :
      ρ i j = (1 / 2 : ℂ) * ∑ p : Pauli1, (ρ * pauli1 p).trace * pauli1 p i j := by
    fin_cases i <;> fin_cases j <;>
      (simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]; ring_nf; try (simp [Complex.I_sq]; ring))
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hexp i j]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by rw [trace_hermitian_pauli_real ρ hρ p]

/-- Single-qubit purity in Bloch coordinates: `Tr(ρ²) = (1/2)(1 + |v|²)` (§II.B.1). -/
theorem qubit_purity_eq_bloch (ρ : Operator 2) (hρ : ρᴴ = ρ) (htr : ρ.trace = 1) :
    (ρ * ρ).trace.re = (1 / 2 : ℝ) * (1 + blochNormSq ρ) := by
  have h0 : blochCoord ρ (false, false) = 1 := by
    unfold blochCoord
    have hI : pauli1 (false, false) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]
    rw [hI, Matrix.mul_one, htr, Complex.one_re]
  have htr2 : (ρ * ρ).trace = (1 / 2 : ℂ) * ∑ p : Pauli1, ((blochCoord ρ p : ℂ) ^ 2) := by
    conv_lhs => rw [qubit_bloch_expansion ρ hρ]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
    have hinner (p : Pauli1) :
        (((blochCoord ρ p : ℂ) • pauli1 p) *
          (∑ q : Pauli1, (blochCoord ρ q : ℂ) • pauli1 q)).trace =
        2 * (blochCoord ρ p : ℂ) ^ 2 := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single p]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul]
        have hsq : (pauli1 p * pauli1 p).trace = 2 := by
          rcases p with ⟨a, b⟩; cases a <;> cases b <;>
            simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
        rw [hsq]; ring
      · intro q _ hqp
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul]
        have horth : (pauli1 p * pauli1 q).trace = 0 := by
          rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
          cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
            first
            | exact absurd rfl hqp
            | simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        rw [horth, mul_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  rw [htr2]
  have hsum : (∑ p : Pauli1, ((blochCoord ρ p : ℂ) ^ 2)) =
      (((1 + blochNormSq ρ : ℝ) : ℂ)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, blochNormSq, h0]
    push_cast
    ring
  rw [hsum]
  have hcast : (1 / 2 : ℂ) * ((1 + blochNormSq ρ : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * (1 + blochNormSq ρ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Rotated Pauli-Z expectation `Z_U(ρ) = Re Tr(U ρ U† σ_z) = P_U(0) - P_U(1)` (§II.B.1). -/
def rotZ1 (U ρ : Operator 2) : ℝ :=
  (U * ρ * Uᴴ * pauli1 (true, false)).trace.re

/-- `Z_U(ρ)` equals the difference of computational-basis outcome probabilities `P_U(0) - P_U(1)`. -/
theorem rotZ1_eq_prob_diff (U ρ : Operator 2) :
    rotZ1 U ρ =
      (ρ * (Uᴴ * Projector ({0} : Finset (Fin 2)) * U)).trace.re -
      (ρ * (Uᴴ * Projector ({1} : Finset (Fin 2)) * U)).trace.re := by
  have hz : pauli1 (true, false) =
      Projector ({0} : Finset (Fin 2)) - Projector ({1} : Finset (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Projector]
  unfold rotZ1
  rw [hz, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hcyc (P : Operator 2) : (U * ρ * Uᴴ * P).trace = (ρ * (Uᴴ * P * U)).trace := by
    rw [Matrix.mul_assoc U ρ Uᴴ, Matrix.mul_assoc U (ρ * Uᴴ) P, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [hcyc, hcyc]

private theorem haarTwirl2_pauliZ :
    haarTwirl2 (pauli1 (true, false) ⊗ₖ pauli1 (true, false)) =
      (1 / 3 : ℂ) • ((2 : ℂ) • swapOp (Fin 2) - 1) := by
  unfold haarTwirl2
  have htr : (pauli1 (true, false) ⊗ₖ pauli1 (true, false)).trace = 0 := by
    rw [Matrix.trace_kronecker]
    have : (pauli1 (true, false)).trace = 0 := by
      simp [pauli1, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [this, mul_zero]
  have hsw : swapTrace (pauli1 (true, false) ⊗ₖ pauli1 (true, false)) = 2 := by
    simp [swapTrace, pauli1, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  rw [htr, hsw, Fintype.card_fin]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- §II.B.1 Eq. (6): under ANY single-qubit unitary 2-design `(μ, U)`, the rotated Pauli-Z
expectation `Z_U` has zero mean, second moment `E[Z_U²] = |v|² / 3`, and reproduces the purity
`Tr(ρ²) = (1/2)(1 + 3 E[Z_U²]) = 2 E[P_U(0)² + P_U(1)² - P_U(0) P_U(1)]`. -/
theorem qubit_rotZ_moments {S : Type} [Fintype S] (μ : FinDist S) (U : S → Operator 2)
    (h2 : IsUnitary2Design μ U) (ρ : Operator 2) (hρ : ρᴴ = ρ) (htr : ρ.trace = 1) :
    (∑ s : S, μ.prob s * rotZ1 (U s) ρ) = 0 ∧
    (∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2) = blochNormSq ρ / 3 ∧
    (ρ * ρ).trace.re = (1 / 2 : ℝ) * (1 + 3 * ∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2) ∧
    (ρ * ρ).trace.re = 2 * ∑ s : S, μ.prob s *
      ((ρ * ensembleProjector U (s, 0)).trace.re ^ 2 +
       (ρ * ensembleProjector U (s, 1)).trace.re ^ 2 -
       (ρ * ensembleProjector U (s, 0)).trace.re * (ρ * ensembleProjector U (s, 1)).trace.re) := by
  have h1 := unitary2Design_is_1Design (by norm_num : 2 ≤ Fintype.card (Fin 2)) μ U h2
  have hZreal (s : S) : ((rotZ1 (U s) ρ : ℂ)) = (ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace := by
    have hcyc : (U s * ρ * (U s)ᴴ * pauli1 (true, false)).trace =
        (ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace := by
      rw [Matrix.mul_assoc (U s) ρ (U s)ᴴ, Matrix.mul_assoc (U s), Matrix.trace_mul_comm (U s)]
      simp only [Matrix.mul_assoc]
    have hconj : star (ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace =
        (ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ, pauli1_hermitian,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have him : (ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace.im = 0 := by
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · simp [rotZ1, hcyc]
    · simp [him]
  have hmean : (∑ s : S, μ.prob s * rotZ1 (U s) ρ) = 0 := by
    have hc : (∑ s : S, (μ.prob s : ℂ) * (rotZ1 (U s) ρ : ℂ)) = 0 := by
      simp_rw [hZreal]
      have hpull : (∑ s : S, (μ.prob s : ℂ) * (ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace) =
          (ρ * twirl1 μ U (pauli1 (true, false))).trace := by
        unfold twirl1
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [hpull, h1.2]
      have hztr : (pauli1 (true, false)).trace = 0 := by
        simp [pauli1, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rw [hztr, zero_div, zero_smul, Matrix.mul_zero, Matrix.trace_zero]
    have hre := congrArg Complex.re hc
    simpa [← Complex.ofReal_mul, ← Complex.ofReal_sum] using hre
  have hsec : (∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2) = blochNormSq ρ / 3 := by
    have hc : (∑ s : S, (μ.prob s : ℂ) * (rotZ1 (U s) ρ : ℂ) ^ 2) =
        (1 / 3 : ℂ) * (2 * (ρ * ρ).trace - 1) := by
      simp_rw [hZreal, pow_two]
      have hpull : (∑ s : S, (μ.prob s : ℂ) *
            ((ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace *
             (ρ * ((U s)ᴴ * pauli1 (true, false) * U s)).trace)) =
          ((ρ ⊗ₖ ρ) * backTwirl2 μ U (pauli1 (true, false) ⊗ₖ pauli1 (true, false))).trace := by
        unfold backTwirl2
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
      rw [hpull, unitary2Design_backTwirl2 μ U h2, haarTwirl2_pauliZ]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker,
        htr, mul_one, Matrix.trace_mul_comm (ρ ⊗ₖ ρ) (swapOp (Fin 2)), ← swap_purity_eq]
    have hre := congrArg Complex.re hc
    have hL : (∑ s : S, (μ.prob s : ℂ) * (rotZ1 (U s) ρ : ℂ) ^ 2).re =
        ∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2 := by
      have : (∑ s : S, (μ.prob s : ℂ) * (rotZ1 (U s) ρ : ℂ) ^ 2) =
          ((∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hR : ((1 / 3 : ℂ) * (2 * (ρ * ρ).trace - 1)).re = (2 * (ρ * ρ).trace.re - 1) / 3 := by
      simp [Complex.mul_re]
      ring
    rw [hL, hR, qubit_purity_eq_bloch ρ hρ htr] at hre
    linarith
  have hp1 : (ρ * ρ).trace.re = (1 / 2 : ℝ) * (1 + 3 * ∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2) := by
    rw [hsec, qubit_purity_eq_bloch ρ hρ htr]; ring
  have hp2 : (ρ * ρ).trace.re = 2 * ∑ s : S, μ.prob s *
      ((ρ * ensembleProjector U (s, 0)).trace.re ^ 2 +
       (ρ * ensembleProjector U (s, 1)).trace.re ^ 2 -
       (ρ * ensembleProjector U (s, 0)).trace.re * (ρ * ensembleProjector U (s, 1)).trace.re) := by
    rw [hp1]
    have hsum1 (s : S) :
        (ρ * ensembleProjector U (s, 0)).trace.re + (ρ * ensembleProjector U (s, 1)).trace.re = 1 := by
      have hU := unitary_mem_unitaryGroup (U s) (h2.1 s)
      have hcomp := ensembleProjector_sum_axis U (fun t => unitary_mem_unitaryGroup (U t) (h2.1 t)) s
      have h2s : ensembleProjector U (s, 0) + ensembleProjector U (s, 1) = 1 := by
        simpa [Fin.sum_univ_two] using hcomp
      have htrp : (ρ * (ensembleProjector U (s, 0) + ensembleProjector U (s, 1))).trace = 1 := by
        rw [h2s, Matrix.mul_one, htr]
      rw [Matrix.mul_add, Matrix.trace_add] at htrp
      simpa using congrArg Complex.re htrp
    have hterm (s : S) :
        (1 / 2 : ℝ) * (1 + 3 * (rotZ1 (U s) ρ) ^ 2) =
        2 * ((ρ * ensembleProjector U (s, 0)).trace.re ^ 2 +
             (ρ * ensembleProjector U (s, 1)).trace.re ^ 2 -
             (ρ * ensembleProjector U (s, 0)).trace.re * (ρ * ensembleProjector U (s, 1)).trace.re) := by
      have hz := rotZ1_eq_prob_diff (U s) ρ
      change rotZ1 (U s) ρ = (ρ * ensembleProjector U (s, 0)).trace.re -
        (ρ * ensembleProjector U (s, 1)).trace.re at hz
      have h1s := hsum1 s
      rw [hz]
      nlinarith
    calc
      (1 / 2 : ℝ) * (1 + 3 * ∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2)
          = ∑ s : S, μ.prob s * ((1 / 2 : ℝ) * (1 + 3 * (rotZ1 (U s) ρ) ^ 2)) := by
            have h1 : (1 / 2 : ℝ) * (1 + 3 * ∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2) =
                (1 / 2 : ℝ) * (∑ s : S, μ.prob s) +
                (3 / 2 : ℝ) * ∑ s : S, μ.prob s * (rotZ1 (U s) ρ) ^ 2 := by
              rw [μ.sum_one]; ring
            rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : S, μ.prob s * (2 * ((ρ * ensembleProjector U (s, 0)).trace.re ^ 2 +
             (ρ * ensembleProjector U (s, 1)).trace.re ^ 2 -
             (ρ * ensembleProjector U (s, 0)).trace.re * (ρ * ensembleProjector U (s, 1)).trace.re)) :=
            Finset.sum_congr rfl fun s _ => by rw [hterm s]
      _ = 2 * ∑ s : S, μ.prob s * ((ρ * ensembleProjector U (s, 0)).trace.re ^ 2 +
             (ρ * ensembleProjector U (s, 1)).trace.re ^ 2 -
             (ρ * ensembleProjector U (s, 0)).trace.re * (ρ * ensembleProjector U (s, 1)).trace.re) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
  exact ⟨hmean, hsec, hp1, hp2⟩

/-! ## Section 2: Two-Qubit Bloch Matrix and Local 2-Design Moments (§II.B.2 Eqs. (7)–(13)) -/

/-- Two-qubit Pauli-matrix Bloch coordinate `r_{p,q} = Re Tr(ρ (σ_p ⊗ σ_q))` (§II.B.2 Eqs. (7)–(8)). -/
def twoQubitBloch (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p q : Pauli1) : ℝ :=
  (ρ * (pauli1 p ⊗ₖ pauli1 q)).trace.re

/-- Squared Euclidean norm `|v|² = ∑_{p ≠ I} r_{p,I}²` of reduced qubit-1 Bloch vector. -/
def bloch1NormSq (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ∑ p ∈ Finset.univ.erase ((false, false) : Pauli1), (twoQubitBloch ρ p (false, false)) ^ 2

/-- Squared Euclidean norm `|w|² = ∑_{q ≠ I} r_{I,q}²` of reduced qubit-2 Bloch vector. -/
def bloch2NormSq (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ∑ q ∈ Finset.univ.erase ((false, false) : Pauli1), (twoQubitBloch ρ (false, false) q) ^ 2

/-- Squared Frobenius norm `‖R‖_F² = ∑_{p ≠ I, q ≠ I} r_{p,q}²` of the two-qubit correlation matrix. -/
def corrFrobSq (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ∑ p ∈ Finset.univ.erase ((false, false) : Pauli1),
    ∑ q ∈ Finset.univ.erase ((false, false) : Pauli1), (twoQubitBloch ρ p q) ^ 2

private theorem pauli1_kron_hermitian (p q : Pauli1) : (pauli1 p ⊗ₖ pauli1 q)ᴴ = pauli1 p ⊗ₖ pauli1 q := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have hp := congrFun (congrFun (pauli1_hermitian p) a) c
  have hq := congrFun (congrFun (pauli1_hermitian q) b) d
  simp only [Matrix.conjTranspose_apply] at hp hq
  rw [hp, hq, mul_comm]

private theorem trace_twoQubit_pauli_real (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ : ρᴴ = ρ) (p q : Pauli1) :
    ((twoQubitBloch ρ p q : ℂ)) = (ρ * (pauli1 p ⊗ₖ pauli1 q)).trace := by
  have hconj : star (ρ * (pauli1 p ⊗ₖ pauli1 q)).trace = (ρ * (pauli1 p ⊗ₖ pauli1 q)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ, pauli1_kron_hermitian,
      Matrix.trace_mul_comm]
  have him : (ρ * (pauli1 p ⊗ₖ pauli1 q)).trace.im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  apply Complex.ext
  · simp [twoQubitBloch]
  · simp [him]

private theorem pauli1_trace_mul (p q : Pauli1) :
    (pauli1 p * pauli1 q).trace = if p = q then 2 else 0 := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- §II.B.2 Eq. (7): exact Pauli-string expansion of any two-qubit Hermitian matrix `ρ`. -/
theorem twoQubit_bloch_expansion (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : ρᴴ = ρ) :
    ρ = (1 / 4 : ℂ) • ∑ p : Pauli1, ∑ q : Pauli1,
      (twoQubitBloch ρ p q : ℂ) • (pauli1 p ⊗ₖ pauli1 q) := by
  have hbasis (i₁ i₂ j₁ j₂ : Fin 2) :
      (∑ p : Pauli1, ∑ q : Pauli1,
        (ρ * (pauli1 p ⊗ₖ pauli1 q)).trace * (pauli1 p i₁ j₁ * pauli1 q i₂ j₂)) =
      4 * ρ (i₁, i₂) (j₁, j₂) := by
    have hcomp (a b c d : Fin 2) :
        (∑ p : Pauli1, pauli1 p b a * pauli1 p c d) =
          if a = c ∧ b = d then (2 : ℂ) else 0 := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [pauli1, Fintype.sum_prod_type] <;> norm_num
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    have hstep1 :
        (∑ p : Pauli1, ∑ q : Pauli1,
          (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            ρ x y * (pauli1 p y.1 x.1 * pauli1 q y.2 x.2)) *
            (pauli1 p i₁ j₁ * pauli1 q i₂ j₂)) =
        ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
          ρ x y *
            ((∑ p : Pauli1, pauli1 p y.1 x.1 * pauli1 p i₁ j₁) *
             (∑ q : Pauli1, pauli1 q y.2 x.2 * pauli1 q i₂ j₂)) := by
      have hinner_pq (p q : Pauli1) :
          (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            ρ x y * (pauli1 p y.1 x.1 * pauli1 q y.2 x.2)) *
            (pauli1 p i₁ j₁ * pauli1 q i₂ j₂) =
          ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            ρ x y * ((pauli1 p y.1 x.1 * pauli1 p i₁ j₁) *
              (pauli1 q y.2 x.2 * pauli1 q i₂ j₂)) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hinner_pq]
      have hswap_q (p : Pauli1) :
          (∑ q : Pauli1, ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            ρ x y * ((pauli1 p y.1 x.1 * pauli1 p i₁ j₁) *
              (pauli1 q y.2 x.2 * pauli1 q i₂ j₂))) =
          ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            ρ x y * ((pauli1 p y.1 x.1 * pauli1 p i₁ j₁) *
              (∑ q : Pauli1, pauli1 q y.2 x.2 * pauli1 q i₂ j₂)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hswap_q]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hstep1]
    simp_rw [hcomp]
    rw [Finset.sum_eq_single (i₁, i₂)]
    · rw [Finset.sum_eq_single (j₁, j₂)]
      · simp; ring
      · intro y _ hy
        have hne : y.1 ≠ j₁ ∨ y.2 ≠ j₂ := by
          by_contra h
          push Not at h
          exact hy (Prod.ext h.1 h.2)
        rcases hne with h1 | h2
        · simp [h1]
        · simp [h2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : ¬(x.1 = i₁ ∧ x.2 = i₂) := fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)
      by_cases h1 : x.1 = i₁ <;> by_cases h2 : x.2 = i₂
      · exact absurd ⟨h1, h2⟩ hne
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  have heq : (∑ p : Pauli1, ∑ q : Pauli1,
      (twoQubitBloch ρ p q : ℂ) * (pauli1 p i₁ j₁ * pauli1 q i₂ j₂)) =
      4 * ρ (i₁, i₂) (j₁, j₂) := by
    simp_rw [trace_twoQubit_pauli_real ρ hρ]
    exact hbasis i₁ i₂ j₁ j₂
  rw [heq]
  ring

/-- §II.B.2 Eq. (9): two-qubit purity in Bloch & correlation coordinates:
`Tr(ρ²) = (1/4)(1 + |v|² + |w|² + ‖R‖_F²)`. -/
theorem twoQubit_purity_eq_bloch (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ : ρᴴ = ρ) (htr : ρ.trace = 1) :
    (ρ * ρ).trace.re = (1 / 4 : ℝ) * (1 + bloch1NormSq ρ + bloch2NormSq ρ + corrFrobSq ρ) := by
  have hI : pauli1 (false, false) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]
  have h00 : twoQubitBloch ρ (false, false) (false, false) = 1 := by
    unfold twoQubitBloch
    have h1 : pauli1 (false, false) ⊗ₖ pauli1 (false, false) = 1 := by
      rw [hI, Matrix.one_kronecker_one]
    rw [h1, Matrix.mul_one, htr, Complex.one_re]
  have htr2 : (ρ * ρ).trace =
      (1 / 4 : ℂ) * ∑ p : Pauli1, ∑ q : Pauli1, ((twoQubitBloch ρ p q : ℂ) ^ 2) := by
    conv_lhs => rw [twoQubit_bloch_expansion ρ hρ]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
    have hinner (p : Pauli1) :
        ((∑ q : Pauli1, (twoQubitBloch ρ p q : ℂ) • (pauli1 p ⊗ₖ pauli1 q)) *
          (∑ p' : Pauli1, ∑ q' : Pauli1,
            (twoQubitBloch ρ p' q' : ℂ) • (pauli1 p' ⊗ₖ pauli1 q'))).trace =
        4 * ∑ q : Pauli1, (twoQubitBloch ρ p q : ℂ) ^ 2 := by
      rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single p]
      · rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single q]
        · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
            smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
            pauli1_trace_mul, pauli1_trace_mul]
          simp; ring
        · intro q' _ hq'
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
            smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
            pauli1_trace_mul, pauli1_trace_mul, ite_eq_right (Ne.symm hq')]
          simp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p' _ hp'
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun q' _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
          pauli1_trace_mul, ite_eq_right (Ne.symm hp')]
        simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  rw [htr2]
  have hsplit : (∑ p : Pauli1, ∑ q : Pauli1, (twoQubitBloch ρ p q) ^ 2) =
      1 + bloch1NormSq ρ + bloch2NormSq ρ + corrFrobSq ρ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((false, false) : Pauli1))]
    rw [← Finset.add_sum_erase (Finset.univ : Finset Pauli1)
      (fun q => (twoQubitBloch ρ (false, false) q) ^ 2) (Finset.mem_univ ((false, false) : Pauli1))]
    have hrest (p : Pauli1) :
        (∑ q : Pauli1, (twoQubitBloch ρ p q) ^ 2) =
        (twoQubitBloch ρ p (false, false)) ^ 2 +
          ∑ q ∈ Finset.univ.erase ((false, false) : Pauli1), (twoQubitBloch ρ p q) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ ((false, false) : Pauli1))).symm
    simp_rw [hrest, Finset.sum_add_distrib]
    unfold bloch1NormSq bloch2NormSq corrFrobSq
    rw [h00]
    ring
  have hcast : (1 / 4 : ℂ) * (∑ p : Pauli1, ∑ q : Pauli1, ((twoQubitBloch ρ p q : ℂ) ^ 2)) =
      (((1 / 4 : ℝ) * (∑ p : Pauli1, ∑ q : Pauli1, (twoQubitBloch ρ p q) ^ 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re, hsplit]

/-- Rotated two-qubit local Z expectations `Z_U^{(1)}`, `Z_U^{(2)}`, and `Z_U^{(1,2)}`
(§II.B.2 Eqs. (11)–(12)). -/
def rotZ2_1 (U₁ U₂ : Operator 2) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ * (pauli1 (true, false) ⊗ₖ 1)).trace.re

def rotZ2_2 (U₁ U₂ : Operator 2) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ * (1 ⊗ₖ pauli1 (true, false))).trace.re

def rotZ2_12 (U₁ U₂ : Operator 2) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ * (pauli1 (true, false) ⊗ₖ pauli1 (true, false))).trace.re

/-- Computational-basis joint outcome probability `P_{U₁⊗U₂}(a, b)` on two qubits. -/
def twoQubitProb (U₁ U₂ : Operator 2) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b : Fin 2) : ℝ :=
  (ρ * ((U₁ᴴ * Projector ({a} : Finset (Fin 2)) * U₁) ⊗ₖ
        (U₂ᴴ * Projector ({b} : Finset (Fin 2)) * U₂))).trace.re

/-- §II.B.2 Eqs. (11)–(12): exact expression of `Z_U^{(1)}`, `Z_U^{(2)}`, `Z_U^{(1,2)}` in terms
of computational-basis probabilities `P_U(↑↑), P_U(↑↓), P_U(↓↑), P_U(↓↓)`. -/
theorem twoQubit_rotZ_eq_probs (U₁ U₂ : Operator 2)
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    rotZ2_1 U₁ U₂ ρ =
      twoQubitProb U₁ U₂ ρ 0 0 + twoQubitProb U₁ U₂ ρ 0 1 -
      twoQubitProb U₁ U₂ ρ 1 0 - twoQubitProb U₁ U₂ ρ 1 1 ∧
    rotZ2_2 U₁ U₂ ρ =
      twoQubitProb U₁ U₂ ρ 0 0 - twoQubitProb U₁ U₂ ρ 0 1 +
      twoQubitProb U₁ U₂ ρ 1 0 - twoQubitProb U₁ U₂ ρ 1 1 ∧
    rotZ2_12 U₁ U₂ ρ =
      twoQubitProb U₁ U₂ ρ 0 0 - twoQubitProb U₁ U₂ ρ 0 1 -
      twoQubitProb U₁ U₂ ρ 1 0 + twoQubitProb U₁ U₂ ρ 1 1 := by
  have hZ : pauli1 (true, false) =
      Projector ({0} : Finset (Fin 2)) - Projector ({1} : Finset (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Projector]
  have h1 : (1 : Operator 2) =
      Projector ({0} : Finset (Fin 2)) + Projector ({1} : Finset (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Projector]
  have hcyc (A B : Operator 2) :
      ((U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ * (A ⊗ₖ B)).trace =
      (ρ * ((U₁ᴴ * A * U₁) ⊗ₖ (U₂ᴴ * B * U₂))).trace := by
    have hconj : (U₁ ⊗ₖ U₂)ᴴ = U₁ᴴ ⊗ₖ U₂ᴴ := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [Matrix.mul_assoc (U₁ ⊗ₖ U₂) ρ, Matrix.mul_assoc (U₁ ⊗ₖ U₂), Matrix.trace_mul_comm (U₁ ⊗ₖ U₂),
      hconj, Matrix.mul_assoc ρ, Matrix.mul_assoc ρ, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
  have hconj_sub (U : Operator 2) (P Q : Operator 2) : Uᴴ * (P - Q) * U = Uᴴ * P * U - Uᴴ * Q * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hconj_add (U : Operator 2) (P Q : Operator 2) : Uᴴ * (P + Q) * U = Uᴴ * P * U + Uᴴ * Q * U := by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hsub_kron (A B C : Operator 2) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
  have hkron_sub (A B C : Operator 2) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
  have _ := hU₁; have _ := hU₂
  refine ⟨?_, ?_, ?_⟩
  · unfold rotZ2_1 twoQubitProb
    rw [hcyc, hZ, h1, hconj_sub, hconj_add, hsub_kron, Matrix.kronecker_add,
      Matrix.kronecker_add, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_add, Complex.sub_re, Complex.add_re, Complex.add_re]
    ring
  · unfold rotZ2_2 twoQubitProb
    rw [hcyc, hZ, h1, hconj_sub, hconj_add, Matrix.add_kronecker, hkron_sub,
      hkron_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_sub, Complex.add_re, Complex.sub_re, Complex.sub_re]
    ring
  · unfold rotZ2_12 twoQubitProb
    rw [hcyc, hZ]
    simp_rw [hconj_sub]
    rw [hsub_kron, hkron_sub, hkron_sub,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    ring

private theorem singleQubit_2design_pauli_pair {S : Type} [Fintype S] (μ : FinDist S)
    (U : S → Operator 2) (h2 : IsUnitary2Design μ U) (p q : Pauli1) :
    (∑ s : S, (μ.prob s : ℂ) *
      (pauli1 p * ((U s)ᴴ * pauli1 (true, false) * U s)).trace *
      (pauli1 q * ((U s)ᴴ * pauli1 (true, false) * U s)).trace) =
    if p = q ∧ p ≠ (false, false) then (4 / 3 : ℂ) else 0 := by
  have hpull :
      (∑ s : S, (μ.prob s : ℂ) *
        (pauli1 p * ((U s)ᴴ * pauli1 (true, false) * U s)).trace *
        (pauli1 q * ((U s)ᴴ * pauli1 (true, false) * U s)).trace) =
      ((pauli1 p ⊗ₖ pauli1 q) * backTwirl2 μ U (pauli1 (true, false) ⊗ₖ pauli1 (true, false))).trace := by
    unfold backTwirl2
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    ring
  rw [hpull, unitary2Design_backTwirl2 μ U h2, haarTwirl2_pauliZ]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker]
  have hswap : ((pauli1 p ⊗ₖ pauli1 q) * swapOp (Fin 2)).trace = (pauli1 p * pauli1 q).trace := by
    have hs : swapOp (Fin 2) = permMatrix (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [swapOp, permMatrix]
    rw [hs, trace_kron_swap]
  rw [hswap, pauli1_trace_mul]
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> norm_num

/-- §II.B.2 Eqs. (11)–(13): under independent local single-qubit unitary 2-designs `(μ₁, U₁)` and
`(μ₂, U₂)`:
- `E[(Z^{(1)})²] = |v|² / 3`,
- `E[(Z^{(2)})²] = |w|² / 3`,
- `E[(Z^{(1,2)})²] = ‖R‖_F² / 9`,
- `Tr(ρ²) = (1/4)(1 + 3 E[(Z^{(1)})²] + 3 E[(Z^{(2)})²] + 9 E[(Z^{(1,2)})²])`, and
- this equals `4 E[∑_{s, s'} (-2)^{-D[s, s']} P_U(s) P_U(s')]` (Eq. (13)). -/
theorem twoQubit_local_2design_moments {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (μ₁ : FinDist S₁) (U₁ : S₁ → Operator 2) (h1 : IsUnitary2Design μ₁ U₁)
    (μ₂ : FinDist S₂) (U₂ : S₂ → Operator 2) (h2 : IsUnitary2Design μ₂ U₂)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : ρᴴ = ρ) (htr : ρ.trace = 1) :
    (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_1 (U₁ s₁) (U₂ s₂) ρ) ^ 2) =
      bloch1NormSq ρ / 3 ∧
    (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_2 (U₁ s₁) (U₂ s₂) ρ) ^ 2) =
      bloch2NormSq ρ / 3 ∧
    (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_12 (U₁ s₁) (U₂ s₂) ρ) ^ 2) =
      corrFrobSq ρ / 9 ∧
    (ρ * ρ).trace.re = (1 / 4 : ℝ) * (1 +
      3 * (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_1 (U₁ s₁) (U₂ s₂) ρ) ^ 2) +
      3 * (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_2 (U₁ s₁) (U₂ s₂) ρ) ^ 2) +
      9 * (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_12 (U₁ s₁) (U₂ s₂) ρ) ^ 2)) := by
  have hcyc (s₁ : S₁) (s₂ : S₂) (A B : Operator 2) :
      ((U₁ s₁ ⊗ₖ U₂ s₂) * ρ * (U₁ s₁ ⊗ₖ U₂ s₂)ᴴ * (A ⊗ₖ B)).trace =
      (ρ * (((U₁ s₁)ᴴ * A * U₁ s₁) ⊗ₖ ((U₂ s₂)ᴴ * B * U₂ s₂))).trace := by
    have hconj : (U₁ s₁ ⊗ₖ U₂ s₂)ᴴ = (U₁ s₁)ᴴ ⊗ₖ (U₂ s₂)ᴴ := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [Matrix.mul_assoc (U₁ s₁ ⊗ₖ U₂ s₂) ρ, Matrix.mul_assoc (U₁ s₁ ⊗ₖ U₂ s₂),
      Matrix.trace_mul_comm (U₁ s₁ ⊗ₖ U₂ s₂), hconj, Matrix.mul_assoc ρ, Matrix.mul_assoc ρ,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hexp_eval (s₁ : S₁) (s₂ : S₂) (A B : Operator 2) :
      (ρ * (((U₁ s₁)ᴴ * A * U₁ s₁) ⊗ₖ ((U₂ s₂)ᴴ * B * U₂ s₂))).trace =
      (1 / 4 : ℂ) * ∑ p : Pauli1, ∑ q : Pauli1, (twoQubitBloch ρ p q : ℂ) *
        ((pauli1 p * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace * (pauli1 q * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace) := by
    conv_lhs => rw [twoQubit_bloch_expansion ρ hρ]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker]
  have hreal_tr (s₁ : S₁) (s₂ : S₂) (A B : Operator 2) (hA : Aᴴ = A) (hB : Bᴴ = B) :
      ((((U₁ s₁ ⊗ₖ U₂ s₂) * ρ * (U₁ s₁ ⊗ₖ U₂ s₂)ᴴ * (A ⊗ₖ B)).trace.re : ℝ) : ℂ) =
      ((U₁ s₁ ⊗ₖ U₂ s₂) * ρ * (U₁ s₁ ⊗ₖ U₂ s₂)ᴴ * (A ⊗ₖ B)).trace := by
    rw [hcyc]
    have hconj : star (ρ * (((U₁ s₁)ᴴ * A * U₁ s₁) ⊗ₖ ((U₂ s₂)ᴴ * B * U₂ s₂))).trace =
        (ρ * (((U₁ s₁)ᴴ * A * U₁ s₁) ⊗ₖ ((U₂ s₂)ᴴ * B * U₂ s₂))).trace := by
      have hH : (((U₁ s₁)ᴴ * A * U₁ s₁) ⊗ₖ ((U₂ s₂)ᴴ * B * U₂ s₂))ᴴ =
          (((U₁ s₁)ᴴ * A * U₁ s₁) ⊗ₖ ((U₂ s₂)ᴴ * B * U₂ s₂)) := by
        have h1H : ((U₁ s₁)ᴴ * A * U₁ s₁)ᴴ = (U₁ s₁)ᴴ * A * U₁ s₁ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hA, Matrix.mul_assoc]
        have h2H : ((U₂ s₂)ᴴ * B * U₂ s₂)ᴴ = (U₂ s₂)ᴴ * B * U₂ s₂ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hB, Matrix.mul_assoc]
        ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
        have e1 := congrFun (congrFun h1H a) c
        have e2 := congrFun (congrFun h2H b) d
        simp only [Matrix.conjTranspose_apply] at e1 e2
        rw [e1, e2, mul_comm]
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ, hH, Matrix.trace_mul_comm]
    have him : (ρ * (((U₁ s₁)ᴴ * A * U₁ s₁) ⊗ₖ ((U₂ s₂)ᴴ * B * U₂ s₂))).trace.im = 0 := by
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · simp
    · simp [him]
  have hpair_one {S : Type} [Fintype S] (μ : FinDist S) (U : S → Operator 2)
      (hU : ∀ s, (U s)ᴴ * U s = 1) (p q : Pauli1) :
      (∑ s : S, (μ.prob s : ℂ) * (pauli1 p * ((U s)ᴴ * 1 * U s)).trace *
        (pauli1 q * ((U s)ᴴ * 1 * U s)).trace) =
      if p = (false, false) ∧ q = (false, false) then 4 else 0 := by
    have htr_id (s : S) (r : Pauli1) :
        (pauli1 r * ((U s)ᴴ * 1 * U s)).trace = if r = (false, false) then 2 else 0 := by
      rw [Matrix.mul_one, hU s, Matrix.mul_one]
      rcases r with ⟨a, b⟩; cases a <;> cases b <;>
        simp [pauli1, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      norm_num
    simp_rw [htr_id]
    have hmass : (∑ s : S, (μ.prob s : ℂ)) = 1 := by exact_mod_cast μ.sum_one
    rw [← Finset.sum_mul, ← Finset.sum_mul, hmass, one_mul]
    by_cases hp : p = (false, false) <;> by_cases hq : q = (false, false) <;> simp [hp, hq]
    norm_num
  have hgeneral (A B : Operator 2) (hA : Aᴴ = A) (hB : Bᴴ = B)
      (f1 f2 : Pauli1 → Pauli1 → ℂ)
      (hf1 : ∀ p p', (∑ s₁ : S₁, (μ₁.prob s₁ : ℂ) *
          (pauli1 p * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace *
          (pauli1 p' * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace) = f1 p p')
      (hf2 : ∀ q q', (∑ s₂ : S₂, (μ₂.prob s₂ : ℂ) *
          (pauli1 q * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace *
          (pauli1 q' * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace) = f2 q q') :
      (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
        ((((U₁ s₁ ⊗ₖ U₂ s₂) * ρ * (U₁ s₁ ⊗ₖ U₂ s₂)ᴴ * (A ⊗ₖ B)).trace.re : ℝ) : ℂ) ^ 2) =
      (1 / 16 : ℂ) * ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
        (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) * f1 p p' * f2 q q' := by
    simp_rw [hreal_tr _ _ A B hA hB, hcyc, hexp_eval, pow_two]
    calc
      (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
          ((1 / 4 : ℂ) * (∑ p : Pauli1, ∑ q : Pauli1, (twoQubitBloch ρ p q : ℂ) *
              ((pauli1 p * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace *
               (pauli1 q * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace)) *
           ((1 / 4 : ℂ) * ∑ p' : Pauli1, ∑ q' : Pauli1, (twoQubitBloch ρ p' q' : ℂ) *
              ((pauli1 p' * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace *
               (pauli1 q' * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace))))
          = (1 / 16 : ℂ) * ∑ s₁ : S₁, ∑ s₂ : S₂,
              ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
                (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
                ((μ₁.prob s₁ : ℂ) * (pauli1 p * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace *
                  (pauli1 p' * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace) *
                ((μ₂.prob s₂ : ℂ) * (pauli1 q * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace *
                  (pauli1 q' * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₂ _ => ?_
            have h4 (a b : ℂ) :
                (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) * ((1 / 4 : ℂ) * a * ((1 / 4 : ℂ) * b)) =
                (1 / 16 : ℂ) * ((μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) * (a * b)) := by ring
            rw [h4]
            congr 1
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => by ring
      _ = (1 / 16 : ℂ) * ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
            (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) * f1 p p' * f2 q q' := by
            congr 1
            have hswap_s₂ (s₁ : S₁) :
                (∑ s₂ : S₂, ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
                  (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
                  ((μ₁.prob s₁ : ℂ) * (pauli1 p * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace *
                    (pauli1 p' * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace) *
                  ((μ₂.prob s₂ : ℂ) * (pauli1 q * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace *
                    (pauli1 q' * ((U₂ s₂)ᴴ * B * U₂ s₂)).trace)) =
                ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
                  (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
                  ((μ₁.prob s₁ : ℂ) * (pauli1 p * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace *
                    (pauli1 p' * ((U₁ s₁)ᴴ * A * U₁ s₁)).trace) * f2 q q' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q' _ => ?_
              rw [← Finset.mul_sum, hf2 q q']
            simp_rw [hswap_s₂]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q' _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, hf1 p p']
  have h1_res :
      (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_1 (U₁ s₁) (U₂ s₂) ρ) ^ 2) =
      bloch1NormSq ρ / 3 := by
    have hc := hgeneral (pauli1 (true, false)) 1 (pauli1_hermitian _) Matrix.conjTranspose_one
      (fun p p' => if p = p' ∧ p ≠ (false, false) then (4 / 3 : ℂ) else 0)
      (fun q q' => if q = (false, false) ∧ q' = (false, false) then 4 else 0)
      (singleQubit_2design_pauli_pair μ₁ U₁ h1) (hpair_one μ₂ U₂ h2.1)
    have hsimp :
        ((1 / 16 : ℂ) * ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
          (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
          (if p = p' ∧ p ≠ (false, false) then (4 / 3 : ℂ) else 0) *
          (if q = (false, false) ∧ q' = (false, false) then 4 else 0)) =
        ((bloch1NormSq ρ / 3 : ℝ) : ℂ) := by
      have hinner (p : Pauli1) :
          (∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
            (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
            (if p = p' ∧ p ≠ (false, false) then (4 / 3 : ℂ) else 0) *
            (if q = (false, false) ∧ q' = (false, false) then 4 else 0)) =
          if p ≠ (false, false) then (16 / 3 : ℂ) * (twoQubitBloch ρ p (false, false) : ℂ) ^ 2 else 0 := by
        rw [Finset.sum_eq_single ((false, false) : Pauli1)]
        · rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single ((false, false) : Pauli1)]
            · by_cases hp : p ≠ (false, false) <;> simp [hp]; ring
            · intro q' _ hq'; simp [hq']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro p' _ hp'
            refine Finset.sum_eq_zero fun q' _ => by simp [Ne.symm hp']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro q _ hq
          refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => by simp [hq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter (fun p : Pauli1 => p ≠ (false, false))) =
          Finset.univ.erase ((false, false) : Pauli1) := by ext p; simp
      rw [hfilt, ← Finset.mul_sum]
      unfold bloch1NormSq
      push_cast
      ring
    rw [hsimp] at hc
    have hre := congrArg Complex.re hc
    have hL : (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
        ((rotZ2_1 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2).re =
        ∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_1 (U₁ s₁) (U₂ s₂) ρ) ^ 2 := by
      have : (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
          ((rotZ2_1 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2) =
          ((∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_1 (U₁ s₁) (U₂ s₂) ρ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    change (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
        ((rotZ2_1 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2).re =
        ((bloch1NormSq ρ / 3 : ℝ) : ℂ).re at hre
    rw [hL, Complex.ofReal_re] at hre
    exact hre
  have h2_res :
      (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_2 (U₁ s₁) (U₂ s₂) ρ) ^ 2) =
      bloch2NormSq ρ / 3 := by
    have hc := hgeneral 1 (pauli1 (true, false)) Matrix.conjTranspose_one (pauli1_hermitian _)
      (fun p p' => if p = (false, false) ∧ p' = (false, false) then 4 else 0)
      (fun q q' => if q = q' ∧ q ≠ (false, false) then (4 / 3 : ℂ) else 0)
      (hpair_one μ₁ U₁ h1.1) (singleQubit_2design_pauli_pair μ₂ U₂ h2)
    have hsimp :
        ((1 / 16 : ℂ) * ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
          (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
          (if p = (false, false) ∧ p' = (false, false) then 4 else 0) *
          (if q = q' ∧ q ≠ (false, false) then (4 / 3 : ℂ) else 0)) =
        ((bloch2NormSq ρ / 3 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single ((false, false) : Pauli1)]
      · have hinner (q : Pauli1) :
            (∑ p' : Pauli1, ∑ q' : Pauli1,
              (twoQubitBloch ρ (false, false) q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
              (if (false, false) = (false, false) ∧ p' = (false, false) then 4 else 0) *
              (if q = q' ∧ q ≠ (false, false) then (4 / 3 : ℂ) else 0)) =
            if q ≠ (false, false) then (16 / 3 : ℂ) * (twoQubitBloch ρ (false, false) q : ℂ) ^ 2 else 0 := by
          rw [Finset.sum_eq_single ((false, false) : Pauli1)]
          · rw [Finset.sum_eq_single q]
            · by_cases hq : q ≠ (false, false) <;> simp [hq]; ring
            · intro q' _ hq'; simp [Ne.symm hq']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro p' _ hp'
            refine Finset.sum_eq_zero fun q' _ => by simp [hp']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        refine Eq.trans (congrArg ((1 / 16 : ℂ) * ·)
          (Finset.sum_congr rfl fun q _ => hinner q)) ?_
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun q : Pauli1 => q ≠ (false, false))) =
            Finset.univ.erase ((false, false) : Pauli1) := by ext q; simp
        rw [hfilt, ← Finset.mul_sum]
        unfold bloch2NormSq
        push_cast
        ring
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p' _ =>
          Finset.sum_eq_zero fun q' _ => by simp [hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsimp] at hc
    have hre := congrArg Complex.re hc
    have hL : (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
        ((rotZ2_2 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2).re =
        ∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_2 (U₁ s₁) (U₂ s₂) ρ) ^ 2 := by
      have : (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
          ((rotZ2_2 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2) =
          ((∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_2 (U₁ s₁) (U₂ s₂) ρ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    change (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
        ((rotZ2_2 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2).re =
        ((bloch2NormSq ρ / 3 : ℝ) : ℂ).re at hre
    rw [hL, Complex.ofReal_re] at hre
    exact hre
  have h12_res :
      (∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_12 (U₁ s₁) (U₂ s₂) ρ) ^ 2) =
      corrFrobSq ρ / 9 := by
    have hc := hgeneral (pauli1 (true, false)) (pauli1 (true, false))
      (pauli1_hermitian _) (pauli1_hermitian _)
      (fun p p' => if p = p' ∧ p ≠ (false, false) then (4 / 3 : ℂ) else 0)
      (fun q q' => if q = q' ∧ q ≠ (false, false) then (4 / 3 : ℂ) else 0)
      (singleQubit_2design_pauli_pair μ₁ U₁ h1) (singleQubit_2design_pauli_pair μ₂ U₂ h2)
    have hsimp :
        ((1 / 16 : ℂ) * ∑ p : Pauli1, ∑ q : Pauli1, ∑ p' : Pauli1, ∑ q' : Pauli1,
          (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
          (if p = p' ∧ p ≠ (false, false) then (4 / 3 : ℂ) else 0) *
          (if q = q' ∧ q ≠ (false, false) then (4 / 3 : ℂ) else 0)) =
        ((corrFrobSq ρ / 9 : ℝ) : ℂ) := by
      have hinner (p q : Pauli1) :
          (∑ p' : Pauli1, ∑ q' : Pauli1,
            (twoQubitBloch ρ p q : ℂ) * (twoQubitBloch ρ p' q' : ℂ) *
            (if p = p' ∧ p ≠ (false, false) then (4 / 3 : ℂ) else 0) *
            (if q = q' ∧ q ≠ (false, false) then (4 / 3 : ℂ) else 0)) =
          if p ≠ (false, false) then
            (if q ≠ (false, false) then (16 / 9 : ℂ) * (twoQubitBloch ρ p q : ℂ) ^ 2 else 0)
          else 0 := by
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · by_cases hp : p ≠ (false, false) <;> by_cases hq : q ≠ (false, false) <;>
              simp [hp, hq]; ring
          · intro q' _ hq'; simp [Ne.symm hq']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro p' _ hp'
          refine Finset.sum_eq_zero fun q' _ => by simp [Ne.symm hp']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]
      have hfilt : (Finset.univ.filter (fun p : Pauli1 => p ≠ (false, false))) =
          Finset.univ.erase ((false, false) : Pauli1) := by ext p; simp
      have hq_pull (p : Pauli1) :
          (∑ q : Pauli1, if p ≠ (false, false) then
            (if q ≠ (false, false) then (16 / 9 : ℂ) * (twoQubitBloch ρ p q : ℂ) ^ 2 else 0) else 0) =
          if p ≠ (false, false) then
            (16 / 9 : ℂ) * ∑ q ∈ Finset.univ.erase ((false, false) : Pauli1),
              (twoQubitBloch ρ p q : ℂ) ^ 2
          else 0 := by
        by_cases hp : p ≠ (false, false)
        · rw [ite_eq_left hp]
          simp_rw [ite_eq_left hp]
          rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
        · simp [hp]
      simp_rw [hq_pull]
      rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
      unfold corrFrobSq
      push_cast
      ring
    rw [hsimp] at hc
    have hre := congrArg Complex.re hc
    have hL : (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
        ((rotZ2_12 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2).re =
        ∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_12 (U₁ s₁) (U₂ s₂) ρ) ^ 2 := by
      have : (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
          ((rotZ2_12 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2) =
          ((∑ s₁ : S₁, ∑ s₂ : S₂, μ₁.prob s₁ * μ₂.prob s₂ * (rotZ2_12 (U₁ s₁) (U₂ s₂) ρ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    change (∑ s₁ : S₁, ∑ s₂ : S₂, (μ₁.prob s₁ : ℂ) * (μ₂.prob s₂ : ℂ) *
        ((rotZ2_12 (U₁ s₁) (U₂ s₂) ρ : ℝ) : ℂ) ^ 2).re =
        ((corrFrobSq ρ / 9 : ℝ) : ℂ).re at hre
    rw [hL, Complex.ofReal_re] at hre
    exact hre
  refine ⟨h1_res, h2_res, h12_res, ?_⟩
  rw [h1_res, h2_res, h12_res, twoQubit_purity_eq_bloch ρ hρ htr]
  ring

/-! ## Section 3: Randomized Quantum State Tomography (§V Eqs. (35)–(37)) -/

/-- §V Eq. (35): partial trace over the second register of `F (1 ⊗ ρ)` recovers `ρ` identically. -/
theorem partialTraceRight_swap_one_kron {D : ℕ} (ρ : Operator D) :
    (swapOp (Fin D) * ((1 : Operator D) ⊗ₖ ρ)).traceRight = ρ := by
  ext i j
  simp only [Matrix.traceRight, Matrix.mul_apply, swapOp, Matrix.of_apply, Prod.swap_prod_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hterm (c : Fin D) :
      (∑ x : Fin D × Fin D,
        (if (c, i) = x then (1 : ℂ) else 0) * ((if x.1 = j then 1 else 0) * ρ x.2 c)) =
      if c = j then ρ i c else 0 := by
    rw [Finset.sum_eq_single (c, i)]
    · by_cases h : c = j <;> simp [h]
    · intro x _ hx; simp [hx.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro c _ hc; simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- §V Eq. (36): global randomized quantum state tomography under ANY finite unitary 2-design
`(μ, U)` on `Fin D` (`2 ≤ D`) recovers any unit-trace operator `ρ` from its actual Born
probabilities `P_U(s)` and known projectors `U† |s⟩⟨s| U`. -/
theorem global_tomography_reconstruction {S : Type} [Fintype S] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h2 : IsUnitary2Design μ U)
    (ρ : Operator D) (htr : ρ.trace = 1) :
    ((D : ℂ) + 1) • (∑ s : S, ∑ b : Fin D,
        ((μ.prob s : ℂ) * (ρ * ensembleProjector U (s, b)).trace) •
          ensembleProjector U (s, b)) - 1 = ρ ∧
    (∑ s : S, (μ.prob s : ℂ) • ∑ b : Fin D, ∑ b' : Fin D,
        (symbolScore b b' * (ρ * ensembleProjector U (s, b)).trace) •
          ensembleProjector U (s, b')) = ρ := by
  have hframe := projective_measurement_frame (by omega : 0 < D) μ U
    (unitary2Design_hasProjectiveMoment hD μ U h2) ρ
  have hmap : ensembleMeasurementMap μ U ρ =
      ∑ s : S, ∑ b : Fin D,
        ((μ.prob s : ℂ) * (ρ * ensembleProjector U (s, b)).trace) •
          ensembleProjector U (s, b) := by
    rw [ensembleMeasurementMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.trace_mul_comm ρ]
  rw [hmap, htr, one_smul] at hframe
  have h1 : ((D : ℂ) + 1) • (∑ s : S, ∑ b : Fin D,
      ((μ.prob s : ℂ) * (ρ * ensembleProjector U (s, b)).trace) •
        ensembleProjector U (s, b)) - 1 = ρ := by
    rw [hframe, add_sub_cancel_right]
  refine ⟨h1, ?_⟩
  have hU := fun s => unitary_mem_unitaryGroup (U s) (h2.1 s)
  have hinner (s : S) :
      (∑ b : Fin D, ∑ b' : Fin D,
        (symbolScore b b' * (ρ * ensembleProjector U (s, b)).trace) •
          ensembleProjector U (s, b')) =
      ((D : ℂ) + 1) • (∑ b : Fin D, (ρ * ensembleProjector U (s, b)).trace •
        ensembleProjector U (s, b)) - 1 := by
    have hsplit (b b' : Fin D) :
        (symbolScore b b' * (ρ * ensembleProjector U (s, b)).trace) •
          ensembleProjector U (s, b') =
        (if b' = b then ((D : ℂ) + 1) * (ρ * ensembleProjector U (s, b)).trace else 0) •
          ensembleProjector U (s, b') -
        (ρ * ensembleProjector U (s, b)).trace • ensembleProjector U (s, b') := by
      by_cases h : b' = b
      · subst h
        simp only [symbolScore, ↓reduceIte]
        rw [add_mul, one_mul, add_smul, add_sub_cancel_right]
      · simp only [symbolScore, ite_eq_right h, ite_eq_right (Ne.symm h), neg_mul, one_mul,
          zero_smul, zero_sub, neg_smul]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hdiag (b : Fin D) :
        (∑ b' : Fin D,
          (if b' = b then ((D : ℂ) + 1) * (ρ * ensembleProjector U (s, b)).trace else 0) •
            ensembleProjector U (s, b')) =
        (((D : ℂ) + 1) * (ρ * ensembleProjector U (s, b)).trace) • ensembleProjector U (s, b) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hdiag, ← smul_smul, ← Finset.smul_sum, ensembleProjector_sum_axis U hU s,
      ← Finset.sum_smul, ← Matrix.trace_sum, ← Matrix.mul_sum, ensembleProjector_sum_axis U hU s,
      Matrix.mul_one, htr, one_smul]
  simp_rw [hinner, smul_sub, Finset.sum_sub_distrib]
  have hmass : (∑ s : S, (μ.prob s : ℂ) • (1 : Operator D)) = 1 := by
    rw [← Finset.sum_smul]
    have hm : (∑ s : S, (μ.prob s : ℂ)) = 1 := by exact_mod_cast μ.sum_one
    rw [hm, one_smul]
  rw [hmass]
  have hpull : (∑ s : S, (μ.prob s : ℂ) • (((D : ℂ) + 1) •
      ∑ b : Fin D, (ρ * ensembleProjector U (s, b)).trace • ensembleProjector U (s, b))) =
      ((D : ℂ) + 1) • ∑ s : S, ∑ b : Fin D,
        ((μ.prob s : ℂ) * (ρ * ensembleProjector U (s, b)).trace) •
          ensembleProjector U (s, b) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [smul_smul, smul_smul, smul_smul]; ring_nf
  rw [hpull, h1]

/-- §V Eq. (37): local randomized quantum state tomography under independent local unitary
2-designs `(μ i, U i)` recovers ANY operator `ρ` on `I → Fin d` (`2 ≤ d`) via the Hamming-weighted
product-basis snapshot average. -/
theorem local_tomography_reconstruction {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {d : ℕ} (hd : 2 ≤ d) (μ : I → FinDist S) (U : I → S → Operator d)
    (h2 : ∀ i, IsUnitary2Design (μ i) (U i))
    (ρ : Matrix (I → Fin d) (I → Fin d) ℂ) :
    (∑ z : I → S × Fin d × Fin d,
      (((∏ i, ((μ i).prob (z i).1 : ℂ)) *
        ((d : ℂ) ^ (Fintype.card I) /
          (-(d : ℂ)) ^ (mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
        (ρ * productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.1))).trace) •
        productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.2))) = ρ := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro B
  rw [Matrix.sum_mul, Matrix.trace_sum]
  have hterm (z : I → S × Fin d × Fin d) :
      ((((∏ i, ((μ i).prob (z i).1 : ℂ)) *
        ((d : ℂ) ^ (Fintype.card I) /
          (-(d : ℂ)) ^ (mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
        (ρ * productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.1))).trace) •
        productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.2)) * B).trace =
      ((∏ i, ((μ i).prob (z i).1 : ℂ)) *
        ((d : ℂ) ^ (Fintype.card I) /
          (-(d : ℂ)) ^ (mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
      (ρ * productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.1))).trace *
      (B * productOperator (fun i => ensembleProjector (U i) ((z i).1, (z i).2.2))).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm _ B]
  simp_rw [hterm]
  exact local_hamming_overlap (by omega) μ U
    (fun i s => unitary_mem_unitaryGroup (U i s) ((h2 i).1 s))
    (fun i => unitary2Design_hasProjectiveMoment hd (μ i) (U i) (h2 i))
    ρ B

/-! ## Section 4: Loschmidt Echo via Randomized Overlap (§IV.C) -/

/-- Pure-state density projector `|ψ⟩⟨ψ|` for a state vector `ψ : Fin D → ℂ`. -/
def pureProj {D : ℕ} (ψ : Fin D → ℂ) : Operator D :=
  Matrix.of fun i j => ψ i * star (ψ j)

theorem pureProj_isDensity {D : ℕ} (ψ : Fin D → ℂ)
    (hnorm : (∑ i : Fin D, ‖ψ i‖ ^ 2) = 1) :
    IsDensityOperator (pureProj ψ) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, pureProj, Matrix.of_apply, star_mul', star_star]
      ring
    · have hquad : star v ⬝ᵥ (pureProj ψ).mulVec v =
          star (∑ i : Fin D, star (ψ i) * v i) * (∑ j : Fin D, star (ψ j) * v j) := by
        simp only [dotProduct, Matrix.mulVec, pureProj, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hquad, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
  · simp only [Matrix.trace, Matrix.diag, pureProj, Matrix.of_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hnorm

/-- §IV.C Loschmidt echo: for pure evolved states `|ψ₁⟩ = V₁ |ψ₀⟩` and `|ψ₂⟩ = V₂ |ψ₀⟩`, the
Hilbert–Schmidt overlap `Re Tr(|ψ₁⟩⟨ψ₁| |ψ₂⟩⟨ψ₂|)` equals `|⟨ψ₀| V₂† V₁ |ψ₀⟩|²`, estimated directly
by both global (Eq. (33)) and local (Eq. (34)) randomized overlap protocols without implementing
time-reversed evolution. -/
theorem loschmidt_echo_eq_overlap {D : ℕ} (V₁ V₂ : Operator D) (ψ₀ : Fin D → ℂ) :
    (pureProj (V₁.mulVec ψ₀) * pureProj (V₂.mulVec ψ₀)).trace.re =
      ‖dotProduct (star ψ₀) ((V₂ᴴ * V₁).mulVec ψ₀)‖ ^ 2 := by
  have hinner : dotProduct (star (V₂.mulVec ψ₀)) (V₁.mulVec ψ₀) =
      dotProduct (star ψ₀) ((V₂ᴴ * V₁).mulVec ψ₀) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext k; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have htr : (pureProj (V₁.mulVec ψ₀) * pureProj (V₂.mulVec ψ₀)).trace =
      ((‖dotProduct (star (V₂.mulVec ψ₀)) (V₁.mulVec ψ₀)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, Matrix.of_apply]
    have hfact : (∑ i : Fin D, ∑ j : Fin D,
          (V₁.mulVec ψ₀ i * star (V₁.mulVec ψ₀ j)) * (V₂.mulVec ψ₀ j * star (V₂.mulVec ψ₀ i))) =
        (dotProduct (star (V₂.mulVec ψ₀)) (V₁.mulVec ψ₀)) *
          star (dotProduct (star (V₂.mulVec ψ₀)) (V₁.mulVec ψ₀)) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum,
        Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfact, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [htr, hinner, Complex.ofReal_re]

/-- Global 2-design Loschmidt-echo estimator (§IV.C Eq. (33)): sequential forward evolutions `V₁, V₂`
paired at a shared 2-design setting estimate `|⟨ψ₀| V₂† V₁ |ψ₀⟩|²` unbiasedly without time reversal. -/
theorem global_2design_loschmidt_echo {S : Type} [Fintype S] {D : ℕ} (hD : 2 ≤ D)
    (μ : FinDist S) (U : S → Operator D) (h2 : IsUnitary2Design μ U)
    (V₁ V₂ : Operator D) (ψ₀ : Fin D → ℂ)
    (h1 : (∑ i : Fin D, ‖V₁.mulVec ψ₀ i‖ ^ 2) = 1)
    (h2n : (∑ i : Fin D, ‖V₂.mulVec ψ₀ i‖ ^ 2) = 1) :
    (sharedSettingPair μ
      (rotatedBornLaw U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s))
        (pureProj (V₁.mulVec ψ₀)) (pureProj_isDensity _ h1))
      (rotatedBornLaw U (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s))
        (pureProj (V₂.mulVec ψ₀)) (pureProj_isDensity _ h2n))).expect
      (fun z => if z.2.1 = z.2.2 then (D : ℝ) else -1) =
    ‖dotProduct (star ψ₀) ((V₂ᴴ * V₁).mulVec ψ₀)‖ ^ 2 := by
  rw [global_2design_overlap hD μ U h2 _ _ (pureProj_isDensity _ h1) (pureProj_isDensity _ h2n),
    loschmidt_echo_eq_overlap]

end QatlibClassicalShadows.Papers.ElbenRandMeas19.BlochAndTomography
