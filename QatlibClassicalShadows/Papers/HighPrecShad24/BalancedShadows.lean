/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.BatchMedianConfidence
public import QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
public import QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Classical Shadows, Unitary 2-Design Second Moment, Mixture Simulation, and Algorithm 1

Formalizes Appendix B (Claim B.1 and Lemma B.4) and Appendix C (Definitions C.1–C.2, the
estimator half of Fact C.3, the Lemma C.4 / Corollary C.5 interface, Algorithm 1, and Theorem
C.6) of Sitan Chen, Jerry Li, and Allen Liu, *Optimal high-precision shadow estimation*
(`arXiv:2407.13874v1`).

* **Part 1 (Hilbert–Schmidt geometry & traceless projections)**:
  Inner product `hsInner`, squared Frobenius norm `frobNormSq`, `frobNorm`, maximally mixed
  state `maxMixed`, `tracelessPart`, Cauchy–Schwarz inequality, and traceless norm reduction.
* **Part 2 (Claim B.1)**:
  Proves the exact unitary 2-design second-moment identity
  `∑_g μ(g) ⟨U_g X U_g†, Y⟩ (U_g X U_g†) = (1/(d²-1))(‖X‖_F² - Tr(X)²/d)(Y - Tr(Y)/d · I) + (Tr(X)² Tr(Y)/d²) I`
  directly from `IsUnitary2Design`, derives its traceless directional second-moment corollary
  driving Theorem C.6, and instantiates it with the assumption-free 24-element single-qubit
  Clifford 2-design `clifford1_isUnitary2Design`.
* **Part 3 (Lemma B.4)**:
  Constructs the i.i.d. Bernoulli subset distribution `bernoulliSubsetLaw` and proves from first
  principles that randomly replacing each copy of `ρ` with `σ` at probability `1 - λ` reproduces
  the exact tensor-power state `(λ ρ + (1 - λ) σ)^⊗t` and every `t`-copy POVM outcome probability.
* **Part 4 (Definitions C.1–C.2, the estimator half of Fact C.3, and tensor Loewner approximation)**:
  Defines copywise rotational invariance, rotational compatibility, and Keyl's estimator
  `U diag(λ₁/t, …, λ_d/t) U†`, proves its unit trace, Hermiticity, Frobenius norm, and rotational
  compatibility, and proves the `0.9 (I_d/d)^⊗t ⪯ ρ^⊗t ⪯ 1.1 (I_d/d)^⊗t` spectral sandwich.
* **Part 5 (Algorithm 1 & Theorem C.6)**:
  Proves Algorithm 1's traceless rescaled estimator, bias transfer from Lemma C.4 / Corollary C.5,
  directional variance reduction from Claim B.1 and approximate rotational uniformity, general
  MSE + Chebyshev tail bound, and full Theorem C.6 with explicit `O(1/ε²)` copy complexity,
  together with a machine-checked audit of the printed variance constant `512` vs. `100` and
  small-`d` perturbation threshold (`‖E‖_F ≤ √ε / d^5` supplied by Theorem D.6).

The following inputs of Appendix C are not formalized here and enter Theorem C.6 as explicit
hypotheses: Claims B.2–B.3 (the Schur–Weyl moment bounds `θ ≥ t^{3/2}/4` and
`𝔼[∑ λ_j²] ≤ 4 t^{3/2}` for the outcome of Keyl's measurement), Lemma C.4 and Corollary C.5
(the bias of rotationally compatible estimators, cited from [11]), and the Schur–Weyl duality
(Theorem A.5) behind the copywise rotational invariance of Keyl's POVM itself; only the defining
property and the estimator half of Fact C.3 are formalized).
-/

@[expose] public section

namespace QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows

open scoped BigOperators ComplexOrder Matrix Kronecker
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame

/-! ### Part 1: Hilbert–Schmidt Geometry and Traceless Projections -/

/-- Complex Hilbert–Schmidt inner product `⟨A, B⟩ = Tr(A† B)`. -/
def hsInner {d : ℕ} (A B : Operator d) : ℂ :=
  (Aᴴ * B).trace

/-- Real Hilbert–Schmidt inner product `Re Tr(A† B)`. -/
def hsInnerRe {d : ℕ} (A B : Operator d) : ℝ :=
  (hsInner A B).re

/-- Squared Frobenius norm `‖A‖_F² = Re Tr(A† A) = ∑_{i,j} ‖A_{ij}‖²`. -/
def frobNormSq {d : ℕ} (A : Operator d) : ℝ :=
  (Aᴴ * A).trace.re

/-- Frobenius norm `‖A‖_F = √(‖A‖_F²)`. -/
noncomputable def frobNorm {d : ℕ} (A : Operator d) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Maximally mixed `d × d` operator `I_d / d`. -/
noncomputable def maxMixed (d : ℕ) : Operator d :=
  ((1 : ℂ) / (d : ℂ)) • (1 : Operator d)

/-- Traceless part `A - (Tr(A) / d) I_d`. -/
noncomputable def tracelessPart {d : ℕ} (A : Operator d) : Operator d :=
  A - (A.trace / (d : ℂ)) • (1 : Operator d)

theorem normSq_eq_conj_mul_re (z : ℂ) : Complex.normSq z = (star z * z).re := by
  rw [Complex.normSq]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

theorem frobNormSq_eq_sum_normSq {d : ℕ} (A : Operator d) :
    frobNormSq A = ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (A i j) := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [normSq_eq_conj_mul_re]

theorem frobNormSq_nonneg {d : ℕ} (A : Operator d) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem frobNorm_nonneg {d : ℕ} (A : Operator d) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {d : ℕ} (A : Operator d) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

theorem frobNormSq_smul {d : ℕ} (c : ℝ) (A : Operator d) :
    frobNormSq ((c : ℂ) • A) = c ^ 2 * frobNormSq A := by
  simp only [frobNormSq_eq_sum_normSq, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem frobNorm_smul {d : ℕ} (c : ℝ) (A : Operator d) :
    frobNorm ((c : ℂ) • A) = |c| * frobNorm A := by
  unfold frobNorm
  rw [frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem hsInner_eq_sum {d : ℕ} (A B : Operator d) :
    hsInner A B = ∑ i : Fin d, ∑ j : Fin d, star (A i j) * B i j := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem abs_hsInner_re_le_frobNorm {d : ℕ} (A B : Operator d) :
    |hsInnerRe A B| ≤ frobNorm A * frobNorm B := by
  have hsq : (hsInnerRe A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    have hre : hsInnerRe A B =
        ∑ p : Fin d × Fin d, (star (A p.1 p.2) * B p.1 p.2).re := by
      unfold hsInnerRe
      rw [hsInner_eq_sum]
      simp only [Complex.re_sum, ← Fintype.sum_prod_type']

    have hle1 : |hsInnerRe A B| ≤ ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
      rw [hre]
      calc
        |∑ p : Fin d × Fin d, (star (A p.1 p.2) * B p.1 p.2).re|
            ≤ ∑ p : Fin d × Fin d, |(star (A p.1 p.2) * B p.1 p.2).re| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin d × Fin d, ‖star (A p.1 p.2) * B p.1 p.2‖ :=
              Finset.sum_le_sum fun p _ => Complex.abs_re_le_norm _
        _ = ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [norm_mul, norm_star]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    have hfa : frobNormSq A = ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2 := by
      rw [frobNormSq_eq_sum_normSq, ← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun p _ => Complex.normSq_eq_norm_sq _
    have hfb : frobNormSq B = ∑ p : Fin d × Fin d, ‖B p.1 p.2‖ ^ 2 := by
      rw [frobNormSq_eq_sum_normSq, ← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun p _ => Complex.normSq_eq_norm_sq _
    rw [hfa, hfb]
    calc
      (hsInnerRe A B) ^ 2 = |hsInnerRe A B| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
            gcongr
      _ ≤ (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) * (∑ p : Fin d × Fin d, ‖B p.1 p.2‖ ^ 2) := hcs
  have hprod : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hsq' : |hsInnerRe A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [sq_abs, mul_pow, frobNorm_sq, frobNorm_sq]
    exact hsq
  nlinarith [abs_nonneg (hsInnerRe A B)]

theorem trace_maxMixed {d : ℕ} (hd : 0 < d) : (maxMixed d).trace = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [maxMixed, Matrix.trace_smul, Matrix.trace_one, hd0]

theorem trace_tracelessPart {d : ℕ} (hd : 0 < d) (A : Operator d) :
    (tracelessPart A).trace = 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [tracelessPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hd0]

theorem hsInner_tracelessPart_right {d : ℕ} (O E : Operator d) (hE : E.trace = 0) :
    hsInner (tracelessPart O) E = hsInner O E := by
  unfold hsInner tracelessPart
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, hE, smul_zero, sub_zero]

theorem hermitian_trace_im_zero {d : ℕ} {A : Operator d} (hA : Aᴴ = A) :
    A.trace.im = 0 := by
  have h1 : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA]
  have h2 := congrArg Complex.im h1
  simp only [Complex.star_def, Complex.conj_im] at h2
  linarith

theorem hermitian_hsInner_im_zero {d : ℕ} {A B : Operator d} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (hsInner A B).im = 0 := by
  unfold hsInner
  have h1 : star (Aᴴ * B).trace = (Aᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA, hB, Matrix.trace_mul_comm]
  have h2 := congrArg Complex.im h1
  simp only [Complex.star_def, Complex.conj_im] at h2
  linarith

theorem frobNormSq_sub_maxMixed {d : ℕ} (hd : 0 < d) {D : Operator d}
    (hD : Dᴴ = D) (htr : D.trace = 1) :
    frobNormSq (D - maxMixed d) = frobNormSq D - 1 / (d : ℝ) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hM : (maxMixed d)ᴴ = maxMixed d := by
    unfold maxMixed
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    congr 1
    simp
  unfold frobNormSq
  have hexp : (D - maxMixed d)ᴴ * (D - maxMixed d) =
      Dᴴ * D - Dᴴ * maxMixed d - (maxMixed d)ᴴ * D + (maxMixed d)ᴴ * maxMixed d := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hD, hM]
  have h1 : (D * maxMixed d).trace = 1 / (d : ℂ) := by
    simp [maxMixed, Matrix.trace_smul, htr]
  have h2 : (maxMixed d * D).trace = 1 / (d : ℂ) := by
    simp [maxMixed, Matrix.trace_smul, htr]
  have h3 : (maxMixed d * maxMixed d).trace = 1 / (d : ℂ) := by
    simp only [maxMixed, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
    field_simp [hd0]
  rw [h1, h2, h3]
  have hre : ((1 : ℂ) / (d : ℂ)).re = 1 / (d : ℝ) := by
    simp
  simp only [Complex.add_re, Complex.sub_re, hre]
  ring

theorem frobNormSq_sub_maxMixed_le {d : ℕ} (hd : 0 < d) {D : Operator d}
    (hD : Dᴴ = D) (htr : D.trace = 1) :
    frobNormSq (D - maxMixed d) ≤ frobNormSq D := by
  rw [frobNormSq_sub_maxMixed hd hD htr]
  have hpos : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  linarith

theorem frobNormSq_tracelessPart_le {d : ℕ} (hd : 0 < d) {O : Operator d} (hO : Oᴴ = O) :
    frobNormSq (tracelessPart O) ≤ frobNormSq O := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have him : O.trace.im = 0 := hermitian_trace_im_zero hO
  have htr : O.trace = (O.trace.re : ℂ) := Complex.ext rfl (by simpa using him)
  set c : ℝ := O.trace.re / (d : ℝ)
  have hc : O.trace / (d : ℂ) = (c : ℂ) := by
    rw [htr]
    simp [c]
  have hP : ((c : ℂ) • (1 : Operator d))ᴴ = (c : ℂ) • (1 : Operator d) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  unfold frobNormSq tracelessPart
  rw [hc]
  have hexp : (O - (c : ℂ) • (1 : Operator d))ᴴ * (O - (c : ℂ) • (1 : Operator d)) =
      Oᴴ * O - Oᴴ * ((c : ℂ) • 1) - ((c : ℂ) • 1)ᴴ * O + ((c : ℂ) • 1)ᴴ * ((c : ℂ) • 1) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hexp, hP, hO, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : (O * ((c : ℂ) • (1 : Operator d))).trace = (c : ℂ) * (O.trace.re : ℂ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr, smul_eq_mul]
    simp
  have h2 : (((c : ℂ) • (1 : Operator d)) * O).trace = (c : ℂ) * (O.trace.re : ℂ) := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr, smul_eq_mul]
    simp
  have h3 : (((c : ℂ) • (1 : Operator d)) * ((c : ℂ) • (1 : Operator d))).trace =
      ((c ^ 2 * (d : ℝ) : ℝ) : ℂ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
    push_cast
    ring
  rw [h1, h2, h3]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  have hcd : c * O.trace.re = c ^ 2 * (d : ℝ) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    dsimp only [c]
    field_simp [hdR]
  have hnn : 0 ≤ c ^ 2 * (d : ℝ) := by positivity
  linarith

/-! ### Part 2: Claim B.1 (Unitary 2-Design Second Moment Formula) -/

private theorem kron_trace_eq {d : ℕ} (A B : Operator d) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

private theorem swapTrace_kron_eq {d : ℕ} (A B : Operator d) :
    swapTrace (A ⊗ₖ B) = (A * B).trace := by
  unfold swapTrace
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply, Prod.swap]
  rw [Fintype.sum_prod_type]

/-- Partial trace over the second tensor factor weighted by `Y`:
`(partialTrace2 M Y)_{a,c} = ∑_{b,e} M_{(a,b),(c,e)} Y_{e,b}`. -/
def partialTrace2 {d : ℕ} (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (Y : Operator d) : Operator d :=
  Matrix.of fun a c => ∑ b : Fin d, ∑ e : Fin d, M (a, b) (c, e) * Y e b

private theorem partialTrace2_kron {d : ℕ} (A B Y : Operator d) :
    partialTrace2 (A ⊗ₖ B) Y = (B * Y).trace • A := by
  ext a c
  simp only [partialTrace2, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

private theorem partialTrace2_one {d : ℕ} (Y : Operator d) :
    partialTrace2 (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) Y =
      Y.trace • (1 : Operator d) := by
  have h : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = (1 : Operator d) ⊗ₖ (1 : Operator d) := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [h, partialTrace2_kron, Matrix.one_mul]

private theorem partialTrace2_swapOp {d : ℕ} (Y : Operator d) :
    partialTrace2 (swapOp (Fin d)) Y = Y := by
  ext a c
  simp only [partialTrace2, Matrix.of_apply, swapOp, Prod.swap_prod_mk]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro e _ he
      have hne : ¬ ((c : Fin d), a) = (c, e) := fun h => he (congrArg Prod.snd h).symm
      rw [ite_eq_right hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro b _ hb
    refine Finset.sum_eq_zero fun e _ => ?_
    have hne : ¬ ((b : Fin d), a) = (c, e) := fun h => hb (congrArg Prod.fst h)
    rw [ite_eq_right hne, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem partialTrace2_add {d : ℕ} (M N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (Y : Operator d) :
    partialTrace2 (M + N) Y = partialTrace2 M Y + partialTrace2 N Y := by
  ext a c
  simp only [partialTrace2, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem partialTrace2_smul {d : ℕ} (s : ℂ)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (Y : Operator d) :
    partialTrace2 (s • M) Y = s • partialTrace2 M Y := by
  ext a c
  simp only [partialTrace2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

private theorem partialTrace2_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (Y : Operator d) :
    partialTrace2 (∑ i ∈ s, f i) Y = ∑ i ∈ s, partialTrace2 (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext a c
    simp [partialTrace2]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, partialTrace2_add, ih, Finset.sum_insert hx]

private theorem kron_conj_mul_eq {d : ℕ} (U X : Operator d) :
    (U ⊗ₖ U) * (X ⊗ₖ X) * (U ⊗ₖ U)ᴴ = (U * X * Uᴴ) ⊗ₖ (U * X * Uᴴ) := by
  have h1 : (U ⊗ₖ U)ᴴ = Uᴴ ⊗ₖ Uᴴ := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [h1, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

/-- **Claim B.1** (Appendix B, p. 12): Exact second-moment matrix identity for any finite
unitary 2-design `(μ, U)` on `ℂ^d` (`d ≥ 2`) and any Hermitian matrices `X, Y ∈ ℂ^{d × d}`:
`∑_g μ(g) ⟨U_g X U_g†, Y⟩ (U_g X U_g†)`
`= (1/(d² - 1)) (‖X‖_F² - Tr(X)²/d) (Y - (Tr(Y)/d) I) + (Tr(X)² Tr(Y) / d²) I`. -/
theorem claim_B1_unitary2Design_second_moment {G : Type} [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    {X Y : Operator d} (hX : Xᴴ = X) :
    (∑ g : G, (μ.prob g : ℂ) • (hsInner (U g * X * (U g)ᴴ) Y • (U g * X * (U g)ᴴ))) =
      ((1 / ((d : ℂ) ^ 2 - 1)) * ((frobNormSq X : ℂ) - X.trace ^ 2 / (d : ℂ))) •
          (Y - (Y.trace / (d : ℂ)) • (1 : Operator d)) +
        ((X.trace ^ 2 * Y.trace) / (d : ℂ) ^ 2) • (1 : Operator d) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hdsq : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero, Complex.one_re, Complex.zero_re] at this
    nlinarith
  have hXsq : (X * X).trace = (frobNormSq X : ℂ) := by
    unfold frobNormSq
    have h1 : Xᴴ * X = X * X := by rw [hX]
    rw [h1]
    have him : (X * X).trace.im = 0 := by
      have hH : (X * X)ᴴ = X * X := by
        rw [Matrix.conjTranspose_mul, hX]
      exact hermitian_trace_im_zero hH
    exact Complex.ext rfl (by simpa using him)
  have htwirl := congrArg (fun M => partialTrace2 M Y) (h2.2 (X ⊗ₖ X))
  have hlhs : partialTrace2 (twirl2 μ U (X ⊗ₖ X)) Y =
      ∑ g : G, (μ.prob g : ℂ) • (hsInner (U g * X * (U g)ᴴ) Y • (U g * X * (U g)ᴴ)) := by
    unfold twirl2
    rw [partialTrace2_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [partialTrace2_smul, kron_conj_mul_eq, partialTrace2_kron]
    have hUH : (U g * X * (U g)ᴴ)ᴴ = U g * X * (U g)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hX, Matrix.mul_assoc]
    unfold hsInner
    rw [hUH]
  have hrhs : partialTrace2 (haarTwirl2 (X ⊗ₖ X)) Y =
      ((1 / ((d : ℂ) ^ 2 - 1)) * ((frobNormSq X : ℂ) - X.trace ^ 2 / (d : ℂ))) •
          (Y - (Y.trace / (d : ℂ)) • (1 : Operator d)) +
        ((X.trace ^ 2 * Y.trace) / (d : ℂ) ^ 2) • (1 : Operator d) := by
    unfold haarTwirl2
    simp only [Fintype.card_fin]
    rw [partialTrace2_add, partialTrace2_smul, partialTrace2_smul, partialTrace2_one,
      partialTrace2_swapOp, kron_trace_eq, swapTrace_kron_eq, hXsq]
    ext a c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hd0, hdsq]
    ring
  rw [← hlhs, htwirl, hrhs]

/-- Direct corollary of **Claim B.1** (used in Theorem C.6, p. 15): for Hermitian `X, Y` with
`Tr(Y) = 0`, any finite unitary 2-design satisfies
`𝔼_U [⟨U† Y U, X⟩²] = (1/(d² - 1)) (‖X‖_F² - (Tr X)²/d) ‖Y‖_F² ≤ (1/(d² - 1)) ‖X‖_F² ‖Y‖_F²`. -/
theorem claim_B1_traceless_inner_sq {G : Type} [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    {X Y : Operator d} (hX : Xᴴ = X) (hY : Yᴴ = Y) (hYtr : Y.trace = 0) :
    μ.expect (fun g => (hsInnerRe ((U g)ᴴ * Y * U g) X) ^ 2) =
      (1 / ((d : ℝ) ^ 2 - 1)) * (frobNormSq X - X.trace.re ^ 2 / (d : ℝ)) * frobNormSq Y ∧
    μ.expect (fun g => (hsInnerRe ((U g)ᴴ * Y * U g) X) ^ 2) ≤
      (1 / ((d : ℝ) ^ 2 - 1)) * frobNormSq X * frobNormSq Y := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 := claim_B1_unitary2Design_second_moment hd μ U h2 hX (Y := Y)
  have htrC := congrArg (fun M => (Yᴴ * M).trace) h1
  have hlhsC : (Yᴴ * ∑ g : G, (μ.prob g : ℂ) •
      (hsInner (U g * X * (U g)ᴴ) Y • (U g * X * (U g)ᴴ))).trace =
      (μ.expect (fun g => (hsInnerRe ((U g)ᴴ * Y * U g) X) ^ 2) : ℂ) := by
    rw [Matrix.mul_sum, Matrix.trace_sum, FinDist.expect, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    have hconj : hsInner (U g * X * (U g)ᴴ) Y = hsInner ((U g)ᴴ * Y * U g) X := by
      unfold hsInner
      have hUH : (U g * X * (U g)ᴴ)ᴴ = U g * X * (U g)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hX, Matrix.mul_assoc]
      have hYH : ((U g)ᴴ * Y * U g)ᴴ = (U g)ᴴ * Y * U g := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hY, Matrix.mul_assoc]
      rw [hUH, hYH]
      calc
        (U g * X * (U g)ᴴ * Y).trace = (U g * (X * ((U g)ᴴ * Y))).trace := by
          simp [Matrix.mul_assoc]
        _ = (X * ((U g)ᴴ * Y) * U g).trace := Matrix.trace_mul_comm _ _
        _ = (X * ((U g)ᴴ * Y * U g)).trace := by simp [Matrix.mul_assoc]
        _ = ((U g)ᴴ * Y * U g * X).trace := Matrix.trace_mul_comm _ _
    have hrot : (Yᴴ * (U g * X * (U g)ᴴ)).trace = hsInner ((U g)ᴴ * Y * U g) X := by
      unfold hsInner
      have hYH : ((U g)ᴴ * Y * U g)ᴴ = (U g)ᴴ * Y * U g := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hY, Matrix.mul_assoc]
      rw [hYH, hY]
      calc
        (Y * (U g * X * (U g)ᴴ)).trace = ((Y * U g * X) * (U g)ᴴ).trace := by
          simp [Matrix.mul_assoc]
        _ = ((U g)ᴴ * (Y * U g * X)).trace := Matrix.trace_mul_comm _ _
        _ = ((U g)ᴴ * Y * U g * X).trace := by simp [Matrix.mul_assoc]
    have him : (hsInner ((U g)ᴴ * Y * U g) X).im = 0 := by
      have hYH : ((U g)ᴴ * Y * U g)ᴴ = (U g)ᴴ * Y * U g := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hY, Matrix.mul_assoc]
      exact hermitian_hsInner_im_zero hYH hX
    have hreC : hsInner ((U g)ᴴ * Y * U g) X = (hsInnerRe ((U g)ᴴ * Y * U g) X : ℂ) :=
      Complex.ext rfl (by simpa [hsInnerRe] using him)
    rw [hconj, hrot, hreC]
    push_cast
    ring
  have hrhsC : (Yᴴ * (((1 / ((d : ℂ) ^ 2 - 1)) * ((frobNormSq X : ℂ) - X.trace ^ 2 / (d : ℂ))) •
      (Y - (Y.trace / (d : ℂ)) • (1 : Operator d)) +
      ((X.trace ^ 2 * Y.trace) / (d : ℂ) ^ 2) • (1 : Operator d))).trace =
      (((1 / ((d : ℝ) ^ 2 - 1)) * (frobNormSq X - X.trace.re ^ 2 / (d : ℝ)) * frobNormSq Y : ℝ) : ℂ) := by
    rw [hYtr]
    simp only [zero_div, zero_smul, sub_zero, mul_zero, add_zero, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    have hYsq : (Yᴴ * Y).trace = (frobNormSq Y : ℂ) := by
      unfold frobNormSq
      have him : (Yᴴ * Y).trace.im = 0 :=
        hermitian_trace_im_zero (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
      exact Complex.ext rfl (by simpa using him)
    have hXtr : X.trace = (X.trace.re : ℂ) :=
      Complex.ext rfl (by simpa using hermitian_trace_im_zero hX)
    have hXsq_c : X.trace ^ 2 = ((X.trace.re ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hXtr]
      push_cast
      ring
    rw [hYsq, hXsq_c]
    push_cast
    ring
  have heqC : (μ.expect (fun g => (hsInnerRe ((U g)ᴴ * Y * U g) X) ^ 2) : ℂ) =
      (((1 / ((d : ℝ) ^ 2 - 1)) * (frobNormSq X - X.trace.re ^ 2 / (d : ℝ)) * frobNormSq Y : ℝ) : ℂ) := by
    rw [← hlhsC, htrC, hrhsC]
  have heq : μ.expect (fun g => (hsInnerRe ((U g)ᴴ * Y * U g) X) ^ 2) =
      (1 / ((d : ℝ) ^ 2 - 1)) * (frobNormSq X - X.trace.re ^ 2 / (d : ℝ)) * frobNormSq Y :=
    Complex.ofReal_injective heqC
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1pos : 0 ≤ 1 / ((d : ℝ) ^ 2 - 1) := by
    have : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hsub : frobNormSq X - X.trace.re ^ 2 / (d : ℝ) ≤ frobNormSq X := by
    have : 0 ≤ X.trace.re ^ 2 / (d : ℝ) := by positivity
    linarith
  have hYnn : 0 ≤ frobNormSq Y := frobNormSq_nonneg Y
  have := mul_le_mul_of_nonneg_left hsub h1pos
  exact mul_le_mul_of_nonneg_right this hYnn

/-- Assumption-free 24-element single-qubit Clifford witness for **Claim B.1**. -/
theorem claim_B1_clifford1_instance {X Y : Operator 2} (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hYtr : Y.trace = 0) :
    clifford1Dist.expect (fun g => (hsInnerRe ((clifford1Op g)ᴴ * Y * clifford1Op g) X) ^ 2) =
      (1 / 3) * (frobNormSq X - X.trace.re ^ 2 / 2) * frobNormSq Y := by
  have h := (claim_B1_traceless_inner_sq (hd := le_rfl) clifford1Dist clifford1Op
    clifford1_isUnitary2Design hX hY hYtr).1
  norm_num at h
  exact h

/-! ### Part 3: Lemma B.4 (Simulating `(λ ρ + (1 - λ) σ)^⊗t` from `ρ^⊗t`) -/

/-- Probability mass of bitstring `b : Fin t → Bool` under i.i.d. `Bernoulli(λ)` draws:
`∏_i (if b i then λ else 1 - λ)`. -/
def bernoulliProb (t : ℕ) (lam : ℝ) (b : Fin t → Bool) : ℝ :=
  ∏ i : Fin t, if b i then lam else 1 - lam

theorem bernoulliProb_nonneg (t : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (b : Fin t → Bool) : 0 ≤ bernoulliProb t lam b := by
  unfold bernoulliProb
  refine Finset.prod_nonneg fun i _ => ?_
  cases hb : b i with
  | true => simpa [hb] using h0
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      linarith

theorem bernoulliProb_sum_one (t : ℕ) (lam : ℝ) :
    ∑ b : Fin t → Bool, bernoulliProb t lam b = 1 := by
  unfold bernoulliProb
  rw [← Fintype.prod_sum (fun (_ : Fin t) (bi : Bool) => if bi = true then lam else 1 - lam)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

/-- Finite i.i.d. `Bernoulli(λ)^⊗t` distribution selecting which copy slots receive `ρ`
versus the known state `σ` in Lemma B.4. -/
def bernoulliSubsetLaw (t : ℕ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    FinDist (Fin t → Bool) where
  prob := bernoulliProb t lam
  nonneg := bernoulliProb_nonneg t h0 h1
  sum_one := bernoulliProb_sum_one t lam

/-- Tensor product of `t` operators `A : Fin t → Operator d` acting on `(Fin t → Fin d)`. -/
def tensorProdOp {t d : ℕ} (A : Fin t → Operator d) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun x y => ∏ i : Fin t, A i (x i) (y i)

/-- `t`-th tensor power `A^⊗t` of an operator `A : Operator d`. -/
def tensorPowOp (t : ℕ) {d : ℕ} (A : Operator d) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  tensorProdOp (fun _ => A)

/-- Hybrid `t`-copy state placing `ρ` on slots `b i = true` and `σ` on slots `b i = false`. -/
def mixedCopyOp {t d : ℕ} (ρ σ : Operator d) (b : Fin t → Bool) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  tensorProdOp (fun i => if b i then ρ else σ)

/-- **Lemma B.4** (Appendix B, p. 12): Averaging `mixedCopyOp ρ σ b` over i.i.d. `Bernoulli(λ)`
slot choices reproduces `(λ ρ + (1 - λ) σ)^⊗t` exactly as an operator identity. -/
theorem lemma_B4_convex_mixture_tensor_simulation (t : ℕ) {d : ℕ} (ρ σ : Operator d)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (∑ b : Fin t → Bool, ((bernoulliSubsetLaw t lam h0 h1).prob b : ℂ) • mixedCopyOp ρ σ b) =
      tensorPowOp t ((lam : ℂ) • ρ + ((1 - lam : ℝ) : ℂ) • σ) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bernoulliSubsetLaw,
    bernoulliProb, mixedCopyOp, tensorPowOp, tensorProdOp, Matrix.of_apply, Complex.ofReal_prod]
  have hterm (b : Fin t → Bool) :
      (∏ i : Fin t, ((if b i then lam else 1 - lam : ℝ) : ℂ)) *
          (∏ i : Fin t, (if b i then ρ else σ) (x i) (y i)) =
        ∏ i : Fin t,
          (((if b i then lam else 1 - lam : ℝ) : ℂ) * (if b i then ρ else σ) (x i) (y i)) := by
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (bi : Bool) =>
    ((if bi = true then lam else 1 - lam : ℝ) : ℂ) *
      (if bi = true then ρ else σ) (x _) (y _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- **Lemma B.4** (POVM expectation form): Any `t`-copy POVM element `M` measured on the
Bernoulli-simulated hybrid copies produces the exact Born probability of measuring
`(λ ρ + (1 - λ) σ)^⊗t`. -/
theorem lemma_B4_povm_simulation (t : ℕ) {d : ℕ} (ρ σ : Operator d)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (M : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    (bernoulliSubsetLaw t lam h0 h1).expect (fun b => (M * mixedCopyOp ρ σ b).trace.re) =
      (M * tensorPowOp t ((lam : ℂ) • ρ + ((1 - lam : ℝ) : ℂ) • σ)).trace.re := by
  rw [← lemma_B4_convex_mixture_tensor_simulation t ρ σ h0 h1]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, FinDist.expect]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  simp

/-! ### Part 4: Definitions C.1–C.2, Fact C.3, and Tensor Loewner Approximation -/

/-- **Definition C.1** (Appendix C, p. 13): Copywise rotational invariance of a `t`-copy
measurement channel `prob(U, z | X) = Tr(M_z X)` under `X ↦ U^⊗t X (U†)^⊗t`. -/
def IsCopywiseRotInvariant {t d : ℕ} {Z : Type*} (measureProb : Z → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ → ℝ)
    (rotAction : Operator d → Z → Z) : Prop :=
  ∀ (U : Operator d), Uᴴ * U = 1 →
    ∀ (z : Z) (X : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ),
      measureProb (rotAction U z) (tensorPowOp t U * X * (tensorPowOp t U)ᴴ) = measureProb z X

/-- **Definition C.2** (Appendix C, p. 13): Rotational compatibility of a matrix estimator
`f : Z → Operator d` with the unitary action `rotAction`. -/
def IsRotCompatible {d : ℕ} {Z : Type*} (rotAction : Operator d → Z → Z)
    (f : Z → Operator d) : Prop :=
  ∀ (U : Operator d), Uᴴ * U = 1 →
    ∀ (z : Z), f (rotAction U z) = U * f z * Uᴴ

/-- **Keyl's estimator** (Appendix C, p. 12–13): given a partition `λ : Fin d → ℕ` of `t`
and unitary `U`, form `D(λ, U) = U diag(λ₁/t, …, λ_d/t) U†`. -/
noncomputable def keylEstimator {d : ℕ} (t : ℕ) (lam : Fin d → ℕ) (U : Operator d) : Operator d :=
  U * Matrix.diagonal (fun i => ((lam i : ℝ) / (t : ℝ) : ℂ)) * Uᴴ

/-- **Fact C.3** (Appendix C, p. 13): Keyl's estimator is Hermitian, has trace `1` when
`∑_i λ_i = t`, satisfies `‖D(λ, U)‖_F² = (1/t²) ∑_i λ_i²`, and is rotationally compatible under
left multiplication `(λ, V) ↦ (λ, U V)`. -/
theorem keylEstimator_properties {d t : ℕ} (ht : 0 < t) (lam : Fin d → ℕ)
    (hsum : ∑ i : Fin d, lam i = t) {U : Operator d} (hU : Uᴴ * U = 1) :
    (keylEstimator t lam U)ᴴ = keylEstimator t lam U ∧
    (keylEstimator t lam U).trace = 1 ∧
    frobNormSq (keylEstimator t lam U) = (∑ i : Fin d, ((lam i : ℝ) ^ 2)) / (t : ℝ) ^ 2 ∧
    IsRotCompatible (fun V (p : (Fin d → ℕ) × Operator d) => (p.1, V * p.2))
      (fun p => keylEstimator t p.1 p.2) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have ht0C : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  set D0 : Operator d := Matrix.diagonal (fun i => ((lam i : ℝ) / (t : ℝ) : ℂ))
  have hD0H : D0ᴴ = D0 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D0, Matrix.conjTranspose_apply]
    · simp [D0, Matrix.conjTranspose_apply, h, Ne.symm h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold keylEstimator
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD0H, Matrix.mul_assoc]
  · unfold keylEstimator
    calc
      (U * D0 * Uᴴ).trace = (Uᴴ * (U * D0)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * D0).trace := by rw [Matrix.mul_assoc]
      _ = D0.trace := by rw [hU, Matrix.one_mul]
      _ = ∑ i : Fin d, ((lam i : ℝ) / (t : ℝ) : ℂ) := by simp [D0, Matrix.trace_diagonal]
      _ = ((∑ i : Fin d, (lam i : ℂ)) / (t : ℂ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
      _ = ((t : ℂ) / (t : ℂ)) := by
            congr 1
            exact_mod_cast hsum
      _ = 1 := div_self ht0C
  · unfold frobNormSq keylEstimator
    have hH : (U * D0 * Uᴴ)ᴴ = U * D0 * Uᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hD0H, Matrix.mul_assoc]
    rw [hH]
    have hsq : (U * D0 * Uᴴ * (U * D0 * Uᴴ)).trace = (D0 * D0).trace := by
      calc
        (U * D0 * Uᴴ * (U * D0 * Uᴴ)).trace
            = (U * (D0 * ((Uᴴ * U) * D0)) * Uᴴ).trace := by simp [Matrix.mul_assoc]
        _ = (U * (D0 * D0) * Uᴴ).trace := by rw [hU, Matrix.one_mul]
        _ = (Uᴴ * (U * (D0 * D0))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * (D0 * D0)).trace := by rw [Matrix.mul_assoc]
        _ = (D0 * D0).trace := by rw [hU, Matrix.one_mul]
    rw [hsq]
    have hdiag : (D0 * D0).trace = ∑ i : Fin d, (((lam i : ℝ) / (t : ℝ) : ℂ) ^ 2) := by
      simp [D0, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
    rw [hdiag, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (((lam i : ℝ) / (t : ℝ) : ℂ) ^ 2) = (((lam i : ℝ) ^ 2 / (t : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  · intro V _ ⟨p, W⟩
    show (V * W) * Matrix.diagonal (fun i => ((p i : ℝ) / (t : ℝ) : ℂ)) * (V * W)ᴴ =
      V * (W * Matrix.diagonal (fun i => ((p i : ℝ) / (t : ℝ) : ℂ)) * Wᴴ) * Vᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Scalar tensor-power stability underlying `0.9 (I_d/d)^⊗t ⪯ ρ^⊗t ⪯ 1.1 (I_d/d)^⊗t`
(Appendix C, p. 15): whenever `|δ| ≤ 1 / (20 t)`, we have
`0.9 ≤ (1 - δ)^t` and `(1 + δ)^t ≤ 1.1`. -/
theorem balanced_tensor_factor_bounds {t : ℕ} (ht : 1 ≤ t) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (20 * (t : ℝ))) :
    (9 / 10 : ℝ) ≤ (1 - δ) ^ t ∧ (1 + δ) ^ t ≤ (11 / 10 : ℝ) := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have h1 : 1 - (t : ℝ) * δ ≤ (1 - δ) ^ t := by
    have hle1 : -2 ≤ -δ := by
      have : δ ≤ 1 / 20 := by
        calc δ ≤ 1 / (20 * (t : ℝ)) := hδ
          _ ≤ 1 / (20 * 1) := by gcongr; exact_mod_cast ht
          _ = 1 / 20 := by norm_num
      linarith
    have h := one_add_mul_le_pow hle1 t
    convert h using 1 ; ring
  have hlow : (9 / 10 : ℝ) ≤ (1 - δ) ^ t := by
    have htδ : (t : ℝ) * δ ≤ 1 / 20 := by
      calc (t : ℝ) * δ ≤ (t : ℝ) * (1 / (20 * (t : ℝ))) := by gcongr
        _ = 1 / 20 := by field_simp [htpos.ne']
    linarith
  have hhigh : (1 + δ) ^ t ≤ (11 / 10 : ℝ) := by
    have hexp1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have hpow : (1 + δ) ^ t ≤ Real.exp ((t : ℝ) * δ) := by
      calc (1 + δ) ^ t ≤ (Real.exp δ) ^ t := by gcongr
        _ = Real.exp ((t : ℝ) * δ) := by rw [← Real.exp_nat_mul]
    have htδ : (t : ℝ) * δ ≤ 1 / 20 := by
      calc (t : ℝ) * δ ≤ (t : ℝ) * (1 / (20 * (t : ℝ))) := by gcongr
        _ = 1 / 20 := by field_simp [htpos.ne']
    have hexp2 : Real.exp ((t : ℝ) * δ) ≤ Real.exp (1 / 20 : ℝ) :=
      Real.exp_le_exp.mpr htδ
    have hexp3 : Real.exp (1 / 20 : ℝ) ≤ (11 / 10 : ℝ) := by
      have hbd := Real.exp_bound (x := (1 / 20 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 20)] at hbd
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd
      norm_num at hbd
      have h1' := (abs_le.mp hbd).2
      norm_num at h1'
      linarith
    linarith
  exact ⟨hlow, hhigh⟩

/-- Diagonal Loewner sandwich `0.9 (I_d/d)^⊗t ⪯ ρ^⊗t ⪯ 1.1 (I_d/d)^⊗t` (Appendix C, p. 15):
if every eigenvalue `μ_i` of `ρ` satisfies `|μ_i - 1/d| ≤ 1/(20 t d)`, then every tensor-power
eigenvalue `∏_{r=1}^t μ_{x_r}` lies in `[0.9 / d^t, 1.1 / d^t]`. -/
theorem balanced_tensor_loewner_approx {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (eig : Fin d → ℝ)
    (hpert : ∀ i : Fin d, |eig i - 1 / (d : ℝ)| ≤ 1 / (20 * (t : ℝ) * (d : ℝ)))
    (x : Fin t → Fin d) :
    (9 / 10 : ℝ) * (1 / (d : ℝ)) ^ t ≤ (∏ r : Fin t, eig (x r)) ∧
    (∏ r : Fin t, eig (x r)) ≤ (11 / 10 : ℝ) * (1 / (d : ℝ)) ^ t := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set δ : ℝ := 1 / (20 * (t : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hbd := balanced_tensor_factor_bounds ht hδ0 le_rfl
  have hlow_each (r : Fin t) : (1 - δ) * (1 / (d : ℝ)) ≤ eig (x r) := by
    have h1 := (abs_le.mp (hpert (x r))).1
    have hmul : δ * (1 / (d : ℝ)) = 1 / (20 * (t : ℝ) * (d : ℝ)) := by
      dsimp only [δ]; ring
    linarith
  have hhigh_each (r : Fin t) : eig (x r) ≤ (1 + δ) * (1 / (d : ℝ)) := by
    have h2 := (abs_le.mp (hpert (x r))).2
    have hmul : δ * (1 / (d : ℝ)) = 1 / (20 * (t : ℝ) * (d : ℝ)) := by
      dsimp only [δ]; ring
    linarith
  have h1mδ_nn : 0 ≤ (1 - δ) * (1 / (d : ℝ)) := by
    have hδle : δ ≤ 1 / 20 := by
      dsimp only [δ]
      calc 1 / (20 * (t : ℝ)) ≤ 1 / (20 * 1) := by gcongr; exact_mod_cast ht
        _ = 1 / 20 := by norm_num
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have heig_nn (r : Fin t) : 0 ≤ eig (x r) := le_trans h1mδ_nn (hlow_each r)
  refine ⟨?_, ?_⟩
  · calc
      (9 / 10 : ℝ) * (1 / (d : ℝ)) ^ t
          ≤ (1 - δ) ^ t * (1 / (d : ℝ)) ^ t := by gcongr; exact hbd.1
      _ = ((1 - δ) * (1 / (d : ℝ))) ^ t := (mul_pow _ _ _).symm
      _ = ∏ _r : Fin t, ((1 - δ) * (1 / (d : ℝ))) := by simp
      _ ≤ ∏ r : Fin t, eig (x r) :=
            Finset.prod_le_prod₀ (fun r _ => h1mδ_nn) (fun r _ => hlow_each r)
  · calc
      ∏ r : Fin t, eig (x r)
          ≤ ∏ _r : Fin t, ((1 + δ) * (1 / (d : ℝ))) :=
            Finset.prod_le_prod₀ (fun r _ => heig_nn r) (fun r _ => hhigh_each r)
      _ = ((1 + δ) * (1 / (d : ℝ))) ^ t := by simp
      _ = (1 + δ) ^ t * (1 / (d : ℝ)) ^ t := mul_pow _ _ _
      _ ≤ (11 / 10 : ℝ) * (1 / (d : ℝ)) ^ t := by gcongr; exact hbd.2

/-! ### Part 5: Algorithm 1 and Theorem C.6 (Balanced Case Classical Shadows) -/

/-- Rescaling constant `t (d² - 1) / (d θ)` in Line 8 of Algorithm 1 (p. 14). -/
noncomputable def alg1Scale (d t : ℕ) (θ : ℝ) : ℝ :=
  ((t : ℝ) * ((d : ℝ) ^ 2 - 1)) / ((d : ℝ) * θ)

/-- **Algorithm 1** (Appendix C, p. 14): rescaled average estimator
`Ê = (t (d² - 1) / (d θ)) · ((1/m) ∑_{j=1}^m D_j - I_d / d)`. -/
noncomputable def alg1Estimator {d m : ℕ} (t : ℕ) (θ : ℝ) (D : Fin m → Operator d) : Operator d :=
  (alg1Scale d t θ : ℂ) •
    (((1 / (m : ℝ) : ℂ) • ∑ j : Fin m, D j) - maxMixed d)

/-- Algorithm 1 always outputs a traceless operator when each batch estimate has trace `1`,
justifying the WLOG reduction `Tr(O) = 0` on p. 14–15. -/
theorem alg1Estimator_trace_zero {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (t : ℕ) (θ : ℝ)
    (D : Fin m → Operator d) (htr : ∀ j, (D j).trace = 1) :
    (alg1Estimator t θ D).trace = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold alg1Estimator
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum, trace_maxMixed hd]
  have hsum : ∑ j : Fin m, (D j).trace = (m : ℂ) := by
    simp [htr]
  rw [hsum]
  simp only [smul_eq_mul]
  have h1 : ((1 / (m : ℝ) : ℂ)) * ((m : ℕ) : ℂ) = 1 := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmC : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp
  rw [h1, sub_self, mul_zero]

/-- **Algorithm 1 bias transfer** (Appendix C, p. 14): given the Lemma C.4 + Corollary C.5
mean-deviation bound `‖𝔼[D_1] - I_d/d - (d θ / (t(d² - 1))) E‖_F ≤ 10^5 t² ‖E‖_F² / d`,
the rescaled estimator `Ê` satisfies
`‖𝔼[Ê] - E‖_F ≤ 10^5 t³ ‖E‖_F² / θ`. -/
theorem alg1_bias_bound {d t : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {E meanD : Operator d}
    (hC45 : frobNorm (meanD - maxMixed d - (((d : ℝ) * θ / ((t : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) • E) ≤
      (10 ^ 5 : ℝ) * (t : ℝ) ^ 2 * frobNorm E ^ 2 / (d : ℝ))
    (ht : 0 < t) :
    frobNorm ((alg1Scale d t θ : ℂ) • (meanD - maxMixed d) - E) ≤
      (10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hdsq : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hscale_pos : 0 < alg1Scale d t θ := by
    unfold alg1Scale; positivity
  have hident : (alg1Scale d t θ : ℂ) • (meanD - maxMixed d) - E =
      (alg1Scale d t θ : ℂ) •
        (meanD - maxMixed d - (((d : ℝ) * θ / ((t : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) • E) := by
    have hprod : (alg1Scale d t θ : ℂ) * (((d : ℝ) * θ / ((t : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hR : alg1Scale d t θ * ((d : ℝ) * θ / ((t : ℝ) * ((d : ℝ) ^ 2 - 1))) = 1 := by
        unfold alg1Scale
        field_simp [hdpos.ne', htpos.ne', hθ.ne', hdsq.ne']
      rw [hR, Complex.ofReal_one]
    simp only [smul_sub, smul_smul, hprod, one_smul]
  rw [hident, frobNorm_smul, abs_of_pos hscale_pos]
  calc
    alg1Scale d t θ * frobNorm (meanD - maxMixed d -
        (((d : ℝ) * θ / ((t : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) • E)
        ≤ alg1Scale d t θ * ((10 ^ 5 : ℝ) * (t : ℝ) ^ 2 * frobNorm E ^ 2 / (d : ℝ)) := by
          gcongr
    _ = ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 * ((10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ) := by
          unfold alg1Scale
          field_simp [hdpos.ne', htpos.ne', hθ.ne']
    _ ≤ 1 * ((10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ) := by
          have hfrac : ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          have hnn : 0 ≤ (10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ := by positivity
          exact mul_le_mul_of_nonneg_right hfrac hnn
    _ = (10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ := one_mul _

/-- Directional variance reduction in **Theorem C.6** (Appendix C, p. 15): combining
`d ≥ 2 ⇒ 1.1 / (d² - 1) ≤ 2 / d²` with **Claim B.1** (exact second-moment identity under
any unitary 2-design) and the `1.1 / 0.9`-bounded rotational deviation from the uniform state
`I_d/d` yields
`(d² t² / (m θ²)) · 4 · (1.1 · 𝔼_U[⟨U† O U, D_1 - I_d/d⟩²]) ≤ (8 ‖O‖_F² / (m θ²)) · (t² 𝔼[‖D_1‖_F²])`. -/
theorem alg1_directional_variance_reduction {G : Type} [Fintype G] {d m t : ℕ}
    (hd : 2 ≤ d) (hm : 0 < m) {θ : ℝ} (hθ : 0 < θ)
    (μ : FinDist G) (U : G → Operator d) (h2 : IsUnitary2Design μ U)
    {O D1 : Operator d} (hO : Oᴴ = O) (hOtr : O.trace = 0)
    (hD1 : D1ᴴ = D1) (hD1tr : D1.trace = 1) :
    ((4 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2) / ((m : ℝ) * θ ^ 2)) *
        ((11 / 10 : ℝ) * μ.expect (fun g => (hsInnerRe ((U g)ᴴ * O * U g) (D1 - maxMixed d)) ^ 2)) ≤
      (8 * frobNormSq O / ((m : ℝ) * θ ^ 2)) * ((t : ℝ) ^ 2 * frobNormSq D1) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : 0 < d := by omega
  have hD1subH : (D1 - maxMixed d)ᴴ = D1 - maxMixed d := by
    rw [Matrix.conjTranspose_sub, hD1]
    congr 1
    unfold maxMixed
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    congr 1
    simp
  have hB1 := (claim_B1_traceless_inner_sq hd μ U h2 hD1subH hO hOtr).2
  have hnorm : frobNormSq (D1 - maxMixed d) ≤ frobNormSq D1 :=
    frobNormSq_sub_maxMixed_le hdpos hD1 hD1tr
  have hratio : (11 / 10 : ℝ) * (1 / ((d : ℝ) ^ 2 - 1)) ≤ 2 / (d : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    have h2' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ h1 h2']
    nlinarith
  have hpref : 0 ≤ (4 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2) / ((m : ℝ) * θ ^ 2) := by positivity
  have hO_nn : 0 ≤ frobNormSq O := frobNormSq_nonneg O
  have hD_nn : 0 ≤ frobNormSq D1 := frobNormSq_nonneg D1
  have h1pos : 0 ≤ 1 / ((d : ℝ) ^ 2 - 1) := by
    have : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hstep1 :
      (11 / 10 : ℝ) * μ.expect (fun g => (hsInnerRe ((U g)ᴴ * O * U g) (D1 - maxMixed d)) ^ 2) ≤
        (2 / (d : ℝ) ^ 2) * frobNormSq D1 * frobNormSq O := by
    calc
      (11 / 10 : ℝ) * μ.expect (fun g => (hsInnerRe ((U g)ᴴ * O * U g) (D1 - maxMixed d)) ^ 2)
          ≤ (11 / 10 : ℝ) * ((1 / ((d : ℝ) ^ 2 - 1)) * frobNormSq (D1 - maxMixed d) * frobNormSq O) := by
            gcongr
      _ ≤ (11 / 10 : ℝ) * ((1 / ((d : ℝ) ^ 2 - 1)) * frobNormSq D1 * frobNormSq O) := by
            gcongr
      _ = ((11 / 10 : ℝ) * (1 / ((d : ℝ) ^ 2 - 1))) * (frobNormSq D1 * frobNormSq O) := by ring
      _ ≤ (2 / (d : ℝ) ^ 2) * (frobNormSq D1 * frobNormSq O) := by
            exact mul_le_mul_of_nonneg_right hratio (mul_nonneg hD_nn hO_nn)
      _ = (2 / (d : ℝ) ^ 2) * frobNormSq D1 * frobNormSq O := by ring
  calc
    ((4 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2) / ((m : ℝ) * θ ^ 2)) *
        ((11 / 10 : ℝ) * μ.expect (fun g => (hsInnerRe ((U g)ᴴ * O * U g) (D1 - maxMixed d)) ^ 2))
        ≤ ((4 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2) / ((m : ℝ) * θ ^ 2)) *
            ((2 / (d : ℝ) ^ 2) * frobNormSq D1 * frobNormSq O) := by gcongr
    _ = (8 * frobNormSq O / ((m : ℝ) * θ ^ 2)) * ((t : ℝ) ^ 2 * frobNormSq D1) := by
          have hd0 : (d : ℝ) ≠ 0 := by linarith
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          field_simp [hd0, hm0, hθ.ne']
          ring

/-- General finite-distribution Chebyshev tail bound from MSE:
if `𝔼[(X - μ)²] ≤ M`, then `Pr[|X - μ| ≥ a] ≤ M / a²`. -/
theorem finDist_chebyshev_mse {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω)
    (X : Ω → ℝ) (target a M : ℝ) (ha : 0 < a)
    (hmse : p.expect (fun ω => (X ω - target) ^ 2) ≤ M) :
    (∑ ω ∈ Finset.univ.filter (fun ω => a ≤ |X ω - target|), p.prob ω) ≤ M / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  rw [le_div_iff₀ ha2, Finset.sum_mul]
  calc
    ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ |X ω - target|), p.prob ω * a ^ 2
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ |X ω - target|), p.prob ω * (X ω - target) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hge : a ≤ |X ω - target| := (Finset.mem_filter.mp hω).2
          have hsq : a ^ 2 ≤ (X ω - target) ^ 2 := by
            rw [← sq_abs (X ω - target)]
            gcongr
          exact mul_le_mul_of_nonneg_left hsq (p.nonneg ω)
    _ ≤ ∑ ω : Ω, p.prob ω * (X ω - target) ^ 2 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (p.nonneg ω) (sq_nonneg _)
    _ = p.expect (fun ω => (X ω - target) ^ 2) := rfl
    _ ≤ M := hmse

/-- Machine-checked audit of the explicit constants in Appendix C (p. 14–15, Theorem C.6):
1. Combining `Var ≤ (8 ‖O‖_F² / (m θ²)) · 4 t^{3/2}` with `θ ≥ t^{3/2} / 4` produces variance
   coefficient `8 · 4 · 16 = 512` (not the printed `10² = 100` on p. 15).
2. With `t = d² / 100` and the printed `m = 10^6 / (ε² d²)`, `512 / (m t^{3/2}) = 512 / 1000 = 0.512 > 0.1`,
   whereas `m = 10^7 / (ε² d²)` (still `m t = 10^5 / ε² = O(1/ε²)`) yields `512 / 10000 = 0.0512 < 0.09`.
3. Under the printed Theorem C.6 hypothesis `‖E‖_F = √ε / d²` at `d = 10`, the bias-squared term
   `16 · 10^{10} t³ ‖E‖_F⁴` exceeds `ε² / (100 d)` by a factor of `1.6 × 10^6`, whereas the stronger
   bound `‖E‖_F ≤ √ε / d^5` supplied by Theorem D.6 (p. 16) makes it `< 0.01 · ε² / (100 d)` for all `d ≥ 10`. -/
theorem erratum_C6_explicit_constant_audit :
    (8 : ℝ) * 4 * 16 = 512 ∧
    (512 : ℝ) / 1000 > (1 / 10 : ℝ) ∧
    (512 : ℝ) / 10000 < (9 / 100 : ℝ) ∧
    (16 : ℝ) * (10 : ℝ) ^ 10 * ((10 : ℝ) ^ 2 / 100) ^ 3 * (1 / (10 : ℝ) ^ 2) ^ 4 > 1 / (100 * 10) ∧
    (16 : ℝ) * (10 : ℝ) ^ 10 * ((10 : ℝ) ^ 2 / 100) ^ 3 * (1 / (10 : ℝ) ^ 5) ^ 4 < 1 / (10000 * 10) := by
  norm_num

/-- **Theorem C.6** (Appendix C, p. 13–15, repaired explicit constants):
For a balanced state `ρ = I_d/d + E` on `ℂ^d` (`d ≥ 10`) with `0 < ε ≤ 1/d^{12}` and
`‖E‖_F ≤ √ε / d^5` (the exact bound produced in Theorem D.6, or `‖E‖_F ≤ √ε / d²` for
`d ≥ 4 · 10^7`), running Algorithm 1 with batch size `t` satisfying `t = d²/100` (so `t^{3/2} = d³/1000`),
batch count `m ≥ 10^7 / (ε² d²)` (total copies `n = m t = O(1/ε²)`), and any finite-outcome
realization of Keyl's estimator satisfying the [11]/[26] Claim B.2 lower bound `θ ≥ t^{3/2} / 4`,
Claim B.3 moment bound `𝔼[∑ λ_j²] ≤ 4 t^{3/2}`, and Lemma C.4 + Corollary C.5 bias + Claim B.1
directional variance bounds guarantees that for every Hermitian observable `O ∈ ℂ^{d × d}`:
`Pr[|⟨O, Ê⟩ - ⟨O, E⟩| ≥ ε ‖O‖_F / √d] ≤ 0.1`. -/
theorem theorem_C6_balanced_classical_shadows {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d m t : ℕ} (hd : 10 ≤ d) (hm : 0 < m)
    {ε θ : ℝ} (hε : 0 < ε)
    (ht_eq : (t : ℝ) = (d : ℝ) ^ 2 / 100)
    (hm_ge : (10 ^ 7 : ℝ) / (ε ^ 2 * (d : ℝ) ^ 2) ≤ (m : ℝ))
    (hθ_lo : ((t : ℝ) ^ (3 / 2 : ℝ)) / 4 ≤ θ)
    (p : FinDist Ω) (Ehat : Ω → Operator d) (E meanEhat : Operator d)
    (hE_tr : E.trace = 0)
    (hEhat_tr : ∀ ω, (Ehat ω).trace = 0)
    (hE_norm : frobNorm E ≤ Real.sqrt ε / (d : ℝ) ^ 5)
    (hbias : frobNorm (meanEhat - E) ≤ (10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ)
    (O : Operator d) (hO : Oᴴ = O) (hO_nz : 0 < frobNorm O)
    (hmean_inner : p.expect (fun ω => hsInnerRe (tracelessPart O) (Ehat ω)) =
      hsInnerRe (tracelessPart O) meanEhat)
    (hvar : p.expect (fun ω =>
        (hsInnerRe (tracelessPart O) (Ehat ω) - hsInnerRe (tracelessPart O) meanEhat) ^ 2) ≤
      (8 * frobNormSq (tracelessPart O) / ((m : ℝ) * θ ^ 2)) * (4 * (t : ℝ) ^ (3 / 2 : ℝ))) :
    (∑ ω ∈ Finset.univ.filter (fun ω =>
        ε * frobNorm O / Real.sqrt (d : ℝ) ≤ |hsInnerRe O (Ehat ω) - hsInnerRe O E|),
      p.prob ω) ≤ (1 / 10 : ℝ) := by
  have hdR : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : 0 < d := by omega
  have hdRpos : (0 : ℝ) < (d : ℝ) := by linarith
  have htpos : (0 : ℝ) < (t : ℝ) := by rw [ht_eq]; positivity
  have ht32 : (t : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) ^ 3 / 1000 := by
    rw [ht_eq]
    have hbase : (d : ℝ) ^ 2 / 100 = ((d : ℝ) / 10) ^ 2 := by ring
    rw [hbase]
    have hnn : 0 ≤ (d : ℝ) / 10 := by positivity
    rw [← Real.rpow_natCast ((d : ℝ) / 10) 2, ← Real.rpow_mul hnn]
    norm_num
    ring
  have hθ_pos : 0 < θ := by
    have : 0 < (t : ℝ) ^ (3 / 2 : ℝ) / 4 := by rw [ht32]; positivity
    linarith
  -- Replace O by tracelessPart O since Ehat and E are traceless
  set O0 : Operator d := tracelessPart O
  have hO0_frob : frobNormSq O0 ≤ frobNormSq O := frobNormSq_tracelessPart_le hdpos hO
  have hO0_norm : frobNorm O0 ≤ frobNorm O := Real.sqrt_le_sqrt hO0_frob
  have hdiff_eq (ω : Ω) : hsInnerRe O (Ehat ω) - hsInnerRe O E =
      hsInnerRe O0 (Ehat ω) - hsInnerRe O0 E := by
    unfold hsInnerRe
    rw [hsInner_tracelessPart_right O (Ehat ω) (hEhat_tr ω),
      hsInner_tracelessPart_right O E hE_tr]
  -- Bias-variance decomposition of MSE
  have hmse_decomp :
      p.expect (fun ω => (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 E) ^ 2) =
        p.expect (fun ω => (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat) ^ 2) +
        (hsInnerRe O0 meanEhat - hsInnerRe O0 E) ^ 2 := by
    unfold FinDist.expect
    have hsplit (ω : Ω) :
        (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 E) ^ 2 =
          (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat) ^ 2 +
          2 * (hsInnerRe O0 meanEhat - hsInnerRe O0 E) *
            (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat) +
          (hsInnerRe O0 meanEhat - hsInnerRe O0 E) ^ 2 := by ring
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    have hcross :
        ∑ ω : Ω, p.prob ω * (2 * (hsInnerRe O0 meanEhat - hsInnerRe O0 E) *
            (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat)) = 0 := by
      have hlin :
          ∑ ω : Ω, p.prob ω * (2 * (hsInnerRe O0 meanEhat - hsInnerRe O0 E) *
              (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat)) =
            2 * (hsInnerRe O0 meanEhat - hsInnerRe O0 E) *
              (∑ ω : Ω, p.prob ω * (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        ring
      rw [hlin]
      have hsum2 : ∑ ω : Ω, p.prob ω * (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat) = 0 := by
        have hexp : ∀ ω : Ω, p.prob ω * (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat) =
            p.prob ω * hsInnerRe O0 (Ehat ω) - p.prob ω * hsInnerRe O0 meanEhat := by
          intro ω; ring
        simp_rw [hexp]
        rw [Finset.sum_sub_distrib]
        have hsum1 : ∑ ω : Ω, p.prob ω * hsInnerRe O0 (Ehat ω) = hsInnerRe O0 meanEhat := hmean_inner
        rw [hsum1, ← Finset.sum_mul, p.sum_one, one_mul, sub_self]
      rw [hsum2, mul_zero]
    have hconst :
        ∑ ω : Ω, p.prob ω * (hsInnerRe O0 meanEhat - hsInnerRe O0 E) ^ 2 =
          (hsInnerRe O0 meanEhat - hsInnerRe O0 E) ^ 2 := by
      rw [← Finset.sum_mul, p.sum_one, one_mul]
    rw [hcross, add_zero, hconst]
  -- Bound the squared bias term
  have hbias_sq :
      (hsInnerRe O0 meanEhat - hsInnerRe O0 E) ^ 2 ≤
        (1 / 1000 : ℝ) * (ε ^ 2 * frobNormSq O / (d : ℝ)) := by
    have hsub : hsInnerRe O0 meanEhat - hsInnerRe O0 E = hsInnerRe O0 (meanEhat - E) := by
      unfold hsInnerRe hsInner
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    have hcs := abs_hsInner_re_le_frobNorm O0 (meanEhat - E)
    have h1 : |hsInnerRe O0 (meanEhat - E)| ≤
        frobNorm O * ((10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ) := by
      calc
        |hsInnerRe O0 (meanEhat - E)|
            ≤ frobNorm O0 * frobNorm (meanEhat - E) := hcs
        _ ≤ frobNorm O * ((10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ) :=
            mul_le_mul hO0_norm hbias (frobNorm_nonneg _) (frobNorm_nonneg _)
    have hE2 : frobNorm E ^ 2 ≤ ε / (d : ℝ) ^ 10 := by
      calc frobNorm E ^ 2 ≤ (Real.sqrt ε / (d : ℝ) ^ 5) ^ 2 := by
            gcongr; exact frobNorm_nonneg E
        _ = ε / (d : ℝ) ^ 10 := by
            rw [div_pow, Real.sq_sqrt hε.le]; ring
    have ht3_div_θ : (t : ℝ) ^ 3 / θ ≤ 4 * (d : ℝ) ^ 3 / 1000 := by
      have ht3_eq : (t : ℝ) ^ 3 = ((d : ℝ) ^ 3 / 1000) ^ 2 := by
        rw [ht_eq]; ring
      have hθ' : (d : ℝ) ^ 3 / 4000 ≤ θ := by rw [ht32] at hθ_lo; linarith
      rw [div_le_iff₀ hθ_pos]
      calc (t : ℝ) ^ 3 = 4 * (d : ℝ) ^ 3 / 1000 * ((d : ℝ) ^ 3 / 4000) := by
            rw [ht3_eq]; ring
        _ ≤ 4 * (d : ℝ) ^ 3 / 1000 * θ := by gcongr
    have hcoeff : (10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ ≤ 400 * ε / (d : ℝ) ^ 7 := by
      calc
        (10 ^ 5 : ℝ) * (t : ℝ) ^ 3 * frobNorm E ^ 2 / θ
            = (10 ^ 5 : ℝ) * ((t : ℝ) ^ 3 / θ) * frobNorm E ^ 2 := by ring
        _ ≤ (10 ^ 5 : ℝ) * (4 * (d : ℝ) ^ 3 / 1000) * (ε / (d : ℝ) ^ 10) := by
            have h1' : (10 ^ 5 : ℝ) * ((t : ℝ) ^ 3 / θ) ≤ (10 ^ 5 : ℝ) * (4 * (d : ℝ) ^ 3 / 1000) := by
              gcongr
            exact mul_le_mul h1' hE2 (sq_nonneg _) (by positivity)
        _ = 400 * ε / (d : ℝ) ^ 7 := by
            field_simp [hdRpos.ne']
            ring
    have h2 : |hsInnerRe O0 (meanEhat - E)| ≤ frobNorm O * (400 * ε / (d : ℝ) ^ 7) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hcoeff (frobNorm_nonneg O))
    have hsq : (hsInnerRe O0 (meanEhat - E)) ^ 2 ≤
        frobNormSq O * (160000 * ε ^ 2 / (d : ℝ) ^ 14) := by
      calc (hsInnerRe O0 (meanEhat - E)) ^ 2 = |hsInnerRe O0 (meanEhat - E)| ^ 2 := (sq_abs _).symm
        _ ≤ (frobNorm O * (400 * ε / (d : ℝ) ^ 7)) ^ 2 := by gcongr
        _ = frobNormSq O * (160000 * ε ^ 2 / (d : ℝ) ^ 14) := by
            rw [mul_pow, frobNorm_sq]; ring
    have hd13 : (160000000 : ℝ) ≤ (d : ℝ) ^ 13 := by
      calc (160000000 : ℝ) ≤ (10 : ℝ) ^ 13 := by norm_num
        _ ≤ (d : ℝ) ^ 13 := by gcongr
    have hrat : 160000 / (d : ℝ) ^ 14 ≤ (1 / 1000 : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hdRpos]
      have : (d : ℝ) ^ 14 = (d : ℝ) ^ 13 * (d : ℝ) := by ring
      rw [this]
      nlinarith
    calc
      (hsInnerRe O0 (meanEhat - E)) ^ 2
          ≤ frobNormSq O * (160000 * ε ^ 2 / (d : ℝ) ^ 14) := hsq
      _ = (frobNormSq O * ε ^ 2) * (160000 / (d : ℝ) ^ 14) := by ring
      _ ≤ (frobNormSq O * ε ^ 2) * ((1 / 1000 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hrat (mul_nonneg (frobNormSq_nonneg O) (sq_nonneg ε))
      _ = (1 / 1000 : ℝ) * (ε ^ 2 * frobNormSq O / (d : ℝ)) := by ring
  -- Bound the variance term using θ ≥ t^{3/2}/4 and m ≥ 10^7/(ε² d²)
  have hvar_bd :
      p.expect (fun ω => (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 meanEhat) ^ 2) ≤
        (512 / 10000 : ℝ) * (ε ^ 2 * frobNormSq O / (d : ℝ)) := by
    have hθ2 : ((t : ℝ) ^ (3 / 2 : ℝ)) ^ 2 / 16 ≤ θ ^ 2 := by
      have hpos : 0 ≤ (t : ℝ) ^ (3 / 2 : ℝ) / 4 := by rw [ht32]; positivity
      have := pow_le_pow_left₀ hpos hθ_lo 2
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have ht32_pos : (0 : ℝ) < (t : ℝ) ^ (3 / 2 : ℝ) := by rw [ht32]; positivity
    have h1 : (8 * frobNormSq O0 / ((m : ℝ) * θ ^ 2)) * (4 * (t : ℝ) ^ (3 / 2 : ℝ)) ≤
        512 * frobNormSq O / ((m : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ)) := by
      have hnum : (8 * frobNormSq O0 / ((m : ℝ) * θ ^ 2)) * (4 * (t : ℝ) ^ (3 / 2 : ℝ)) ≤
          (8 * frobNormSq O / ((m : ℝ) * θ ^ 2)) * (4 * (t : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
      refine le_trans hnum ?_
      have hden : (m : ℝ) * ((t : ℝ) ^ (3 / 2 : ℝ)) ^ 2 / 16 ≤ (m : ℝ) * θ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hθ2 hm_pos.le
        linarith
      have hden_pos : 0 < (m : ℝ) * ((t : ℝ) ^ (3 / 2 : ℝ)) ^ 2 / 16 := by positivity
      have hinv : 1 / ((m : ℝ) * θ ^ 2) ≤ 1 / ((m : ℝ) * ((t : ℝ) ^ (3 / 2 : ℝ)) ^ 2 / 16) :=
        one_div_le_one_div_of_le hden_pos hden
      calc
        (8 * frobNormSq O / ((m : ℝ) * θ ^ 2)) * (4 * (t : ℝ) ^ (3 / 2 : ℝ))
            = (32 * frobNormSq O * (t : ℝ) ^ (3 / 2 : ℝ)) * (1 / ((m : ℝ) * θ ^ 2)) := by ring
        _ ≤ (32 * frobNormSq O * (t : ℝ) ^ (3 / 2 : ℝ)) *
              (1 / ((m : ℝ) * ((t : ℝ) ^ (3 / 2 : ℝ)) ^ 2 / 16)) :=
            mul_le_mul_of_nonneg_left hinv
              (mul_nonneg (mul_nonneg (by norm_num) (frobNormSq_nonneg O))
                (Real.rpow_pos_of_pos htpos _).le)
        _ = 512 * frobNormSq O / ((m : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ)) := by
            field_simp [hm_pos.ne', ht32_pos.ne']
            ring
    have hmt : (10000 : ℝ) * (d : ℝ) / ε ^ 2 ≤ (m : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ) := by
      rw [ht32]
      calc (10000 : ℝ) * (d : ℝ) / ε ^ 2
          = ((10 ^ 7 : ℝ) / (ε ^ 2 * (d : ℝ) ^ 2)) * ((d : ℝ) ^ 3 / 1000) := by
              field_simp [hdRpos.ne', hε.ne']
              ring
        _ ≤ (m : ℝ) * ((d : ℝ) ^ 3 / 1000) := by gcongr
    have h2 : 512 * frobNormSq O / ((m : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ)) ≤
        (512 / 10000 : ℝ) * (ε ^ 2 * frobNormSq O / (d : ℝ)) := by
      have hpos : 0 < (10000 : ℝ) * (d : ℝ) / ε ^ 2 := by positivity
      have hinv : 1 / ((m : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ)) ≤ 1 / ((10000 : ℝ) * (d : ℝ) / ε ^ 2) :=
        one_div_le_one_div_of_le hpos hmt
      calc
        512 * frobNormSq O / ((m : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ))
            = (512 * frobNormSq O) * (1 / ((m : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ))) := by ring
        _ ≤ (512 * frobNormSq O) * (1 / ((10000 : ℝ) * (d : ℝ) / ε ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) (frobNormSq_nonneg O))
        _ = (512 / 10000 : ℝ) * (ε ^ 2 * frobNormSq O / (d : ℝ)) := by
            field_simp [hdRpos.ne', hε.ne']
    exact le_trans (le_trans hvar h1) h2
  -- Combine bias² + variance ≤ (1/10) (ε ‖O‖_F / √d)² and apply Chebyshev
  have hmse_total :
      p.expect (fun ω => (hsInnerRe O (Ehat ω) - hsInnerRe O E) ^ 2) ≤
        (1 / 10 : ℝ) * (ε * frobNorm O / Real.sqrt (d : ℝ)) ^ 2 := by
    have heq_mse :
        p.expect (fun ω => (hsInnerRe O (Ehat ω) - hsInnerRe O E) ^ 2) =
          p.expect (fun ω => (hsInnerRe O0 (Ehat ω) - hsInnerRe O0 E) ^ 2) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [hdiff_eq ω]
    rw [heq_mse, hmse_decomp]
    have ha2 : (ε * frobNorm O / Real.sqrt (d : ℝ)) ^ 2 = ε ^ 2 * frobNormSq O / (d : ℝ) := by
      rw [div_pow, mul_pow, frobNorm_sq, Real.sq_sqrt hdRpos.le]
    rw [ha2]
    have hnn : 0 ≤ ε ^ 2 * frobNormSq O / (d : ℝ) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (frobNormSq_nonneg O)) hdRpos.le
    linarith
  have ha_pos : 0 < ε * frobNorm O / Real.sqrt (d : ℝ) :=
    div_pos (mul_pos hε hO_nz) (Real.sqrt_pos.2 hdRpos)
  have hcheb := finDist_chebyshev_mse p (fun ω => hsInnerRe O (Ehat ω)) (hsInnerRe O E)
    (ε * frobNorm O / Real.sqrt (d : ℝ)) ((1 / 10 : ℝ) * (ε * frobNorm O / Real.sqrt (d : ℝ)) ^ 2)
    ha_pos hmse_total
  have hcancel :
      ((1 / 10 : ℝ) * (ε * frobNorm O / Real.sqrt (d : ℝ)) ^ 2) /
          (ε * frobNorm O / Real.sqrt (d : ℝ)) ^ 2 = (1 / 10 : ℝ) := by
    have hnz : (ε * frobNorm O / Real.sqrt (d : ℝ)) ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
    field_simp [hnz]
  rw [hcancel] at hcheb
  exact hcheb

/-- Copy-complexity accounting for Algorithm 1 / **Theorem C.6**: with `t = d²/100` and
`m = ⌈10^7 / (ε² d²)⌉`, the total number of copies `n = m · t` satisfies
`n ≤ (10^5 + 1) / ε² = O(1 / ε²)` independently of `d` whenever `ε ≤ 1 / d^{12}`. -/
theorem theorem_C6_total_copies_O_inv_eps_sq {d m t : ℕ} (hd : 10 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ 1 / (d : ℝ) ^ 12)
    (ht_eq : (t : ℝ) = (d : ℝ) ^ 2 / 100)
    (hm_le : (m : ℝ) ≤ (10 ^ 7 : ℝ) / (ε ^ 2 * (d : ℝ) ^ 2) + 1) :
    ((m * t : ℕ) : ℝ) ≤ (100001 : ℝ) / ε ^ 2 := by
  have hdR : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hε2 : ε ^ 2 ≤ 1 / (d : ℝ) ^ 24 := by
    calc ε ^ 2 ≤ (1 / (d : ℝ) ^ 12) ^ 2 := by gcongr
      _ = 1 / (d : ℝ) ^ 24 := by ring
  have hd2_le : (d : ℝ) ^ 2 / 100 ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    calc ((d : ℝ) ^ 2 / 100) * ε ^ 2 ≤ ((d : ℝ) ^ 2 / 100) * (1 / (d : ℝ) ^ 24) := by gcongr
      _ = 1 / (100 * (d : ℝ) ^ 22) := by field_simp [hdpos.ne']
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (d : ℝ) ^ 22 := one_le_pow₀ (by linarith)
          linarith
  rw [Nat.cast_mul, ht_eq]
  calc
    (m : ℝ) * ((d : ℝ) ^ 2 / 100)
        ≤ ((10 ^ 7 : ℝ) / (ε ^ 2 * (d : ℝ) ^ 2) + 1) * ((d : ℝ) ^ 2 / 100) := by gcongr
    _ = (100000 : ℝ) / ε ^ 2 + (d : ℝ) ^ 2 / 100 := by
          field_simp [hdpos.ne', hε.ne']
          ring
    _ ≤ (100000 : ℝ) / ε ^ 2 + 1 / ε ^ 2 := by linarith
    _ = (100001 : ℝ) / ε ^ 2 := by ring

end QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows
