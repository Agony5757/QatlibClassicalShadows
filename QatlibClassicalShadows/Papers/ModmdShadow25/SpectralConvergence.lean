/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows
public import QatlibClassicalShadows.Papers.ModmdShadow25.KoopmanGramAndDMD
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spectral convergence: Theorems 1 and 2, the Rogers–Szegő bound, and the resource ledger

Formalizes Section IV.A (Eqs. (44), (49)), Appendix D (Eqs. (D1), (D7), (D9)–(D19), (D25)) and the
resource statements of Sections V.B–V.C of [ModmdShadow25] (`2409.13691v3`, Shen, Buzali, Hu,
Klymko, Camps, Yelin, Van Beeumen, "Efficient Measurement-Driven Eigenenergy Estimation with
Classical Shadows"):

1. **Rogers–Szegő polynomials (Eqs. (D10)–(D11))**: the recurrence of Eq. (D10) with a general
   coefficient in place of the printed `1 − q^{j−1}`, its specialization `1 − q^{d−1}`, and the
   `q = 1` limit `W_d(ϑ) = Σ_k C(d,k) e^{−ik(ϑ+π)}` with `|W_d(ϑ)| = (2 − 2 cos ϑ)^{d/2}`, which is
   at most `2^d` (attained at `ϑ = π`) and equals `1` at `ϑ = π/3`.
2. **Eq. (D16) with `C = 1`**: `1 + δ/(2π/3) ≤ √(2 − 2 cos(δ + π/3))` for `0 ≤ δ ≤ 2π/3`, proved by
   concavity of `sin` on `[0, π]`; in the printed root form
   `1 + δ/(2π/3) ≤ |W_d(δ + π/3)|^{1/d}`.
3. **Excited-state fraction (Eqs. (D7), (D9), (D14)–(D15), (D17))**: the circular-sector convexity
   behind Eq. (D7), the monotonicity of the fraction `F(p)` of Eq. (D9) in the excited-state
   polynomial values (Eq. (D14)), its bound by `sin²Ξ/(cos²Ξ |W_{d−1}(L(λ_{i₀}))|²)` (Eq. (D15)),
   and the decay factor `ϵ̃^{−2(d−1)} tan²Ξ` of Eq. (D17).
4. **Trial phase (Eqs. (D17)–(D19))**: with `λ_n = e^{−iϑ_n}` and `ζ = ϵ̃^{−2(d−1)} tan²Ξ`, the
   trial point `(1 − ζ) λ₀ + ζ λ₁` has real and imaginary parts `A` and `−B`, so that Eq. (D18)
   reads `−arg((1 − ζ) λ₀ + ζ λ₁) = arctan(B/A)` on the branch `A > 0`. The phase error satisfies
   `ζ sin(ϑ₁ − ϑ₀) ≤ arctan(B/A) − ϑ₀ ≤ ζ sin(ϑ₁ − ϑ₀)/(1 − ζ(1 − cos(ϑ₁ − ϑ₀)))`, and hence
   `arctan(B/A) − ϑ₀ ≤ ζ sin(ϑ₁ − ϑ₀)(1 + 4ζ)`; this is Eq. (D19) with an explicit `O(ζ²)`
   constant.
5. **Theorems 1 and 2 (Eqs. (44)/(D1), (49)/(D25))**: the error of the trial polynomial is at most
   `cond(B)^{1/2} sin[(E_{N−1} − E₀)Δt]/(ϵ̃^{2(d−1)}Δt)·tan²Ξ` up to the explicit factor `1 + 4ζ`
   of the second-order term (Theorem 1), and the same bound with `‖tan²Θ‖₂` in place of `tan²Ξ`
   (Theorem 2). The single-observable (ODMD) prefactor `2^{I−1}ϵ̃^{2(I−1)}` grows without bound
   in `I`, while the MODMD factor `ϵ̃^{−2(d−1)}` decays exponentially in `d` and equals
   `C·exp(−r·t_max)` with `t_max = (K + d)Δt` and `r = 2 log ϵ̃/Δt ≥ 3(E₁ − E₀)/(2π)`.
6. **Errata**: e001 (Algorithm 1, Line 7 against Eq. (18)) and e002 (Eq. (50) against Eq. (51),
   and the undefined index `j` in Eq. (D10)).
7. **Resource ledger (Sections V.B–V.C)**: the shot budget `(K + d)·medianShotBudget`, the quoted
   count `2(K + d) log(I) ε_noise⁻²` with `2 log 7 < 4`, and the Trotter depth exponents
   `2/3 + 5/(3p) < 1 + 1/p` for `p > 2`.

The canonical-angle form of Eqs. (D33)/(D37) for the block Krylov subspace is not formalized: the
one-dimensional instance (the case the paper describes as "determined by the familiar `ℓ²`-inner
product") is Section 3, and Theorem 2 is obtained from the same trial-phase estimate with
`‖tan²Θ‖₂` in place of `tan²Ξ`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Matrix
open Qatlib.Papers.ShadowTomog26.EnergyEstimate
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows

namespace QatlibClassicalShadows.Papers.ModmdShadow25.SpectralConvergence

/-! ## Section 1: the Rogers–Szegő polynomials of Eq. (D10) and their `q = 1` limit (D11) -/

/-- The Rogers–Szegő recurrence of Eq. (D10) with a general coefficient `a j` in place of the
printed `1 − q^{j−1}`: the pair `(W_j, W_{j+1})` for `W_0 = 1`, `W_1 = z + 1` and
`W_{j+2} = (1 + z) W_{j+1} − a (j + 2) z W_j`. -/
def rogersSzegoAux (a : ℕ → ℂ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, z + 1)
  | j + 1 =>
      let p := rogersSzegoAux a z j
      (p.2, (1 + z) * p.2 - a (j + 2) * z * p.1)

/-- The Rogers–Szegő polynomial `W_d(z)` for the recurrence coefficient `a`. -/
def rogersSzegoGen (a : ℕ → ℂ) (d : ℕ) (z : ℂ) : ℂ := (rogersSzegoAux a z d).1

/-- The Rogers–Szegő polynomial `W_d(z|q)` of Eq. (D10) with the coefficient `1 − q^{d−1}`. -/
def rogersSzego (q : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  rogersSzegoGen (fun j => 1 - (q : ℂ) ^ (j - 1)) d z

/-- Eq. (D10) for `d = 1`: `W_1(z) = z + 1`. -/
theorem rogersSzegoGen_one (a : ℕ → ℂ) (z : ℂ) : rogersSzegoGen a 1 z = z + 1 := rfl

/-- Eq. (D10) for `d ≥ 2`: `W_{d+2} = (1 + z) W_{d+1} − a (d + 2) z W_d`. -/
theorem rogersSzegoGen_succ_succ (a : ℕ → ℂ) (d : ℕ) (z : ℂ) :
    rogersSzegoGen a (d + 2) z =
      (1 + z) * rogersSzegoGen a (d + 1) z - a (d + 2) * z * rogersSzegoGen a d z := rfl

/-- If the recurrence coefficient vanishes, the Rogers–Szegő family is the binomial `(1 + z)^d`. -/
theorem rogersSzegoGen_eq_pow (a : ℕ → ℂ) (ha : ∀ j, a j = 0) (d : ℕ) (z : ℂ) :
    rogersSzegoGen a d z = (1 + z) ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | _ | d
    · rfl
    · rw [rogersSzegoGen_one, pow_one, add_comm]
    · rw [rogersSzegoGen_succ_succ, ha (d + 2), ih (d + 1) (by omega), ih d (by omega)]
      ring

/-- Eq. (D10) at `q = 1`: `W_d(z|1) = (1 + z)^d`. -/
theorem rogersSzego_q_one (d : ℕ) (z : ℂ) : rogersSzego 1 d z = (1 + z) ^ d :=
  rogersSzegoGen_eq_pow _ (fun j => by simp) d z

/-- Erratum e002 (second part): the recurrence coefficient of Eq. (D10) is printed as `1 − q^{j−1}`
with an undefined index `j`. At `q = 1`, the only value used in Eqs. (D11) and (D16), the index is
immaterial: `1 − 1^{e} = 0` for every exponent `e`. -/
theorem rogersSzegoGen_q_one_any_exponent (e : ℕ → ℕ) (d : ℕ) (z : ℂ) :
    rogersSzegoGen (fun j => 1 - (1 : ℂ) ^ (e j)) d z = (1 + z) ^ d :=
  rogersSzegoGen_eq_pow _ (fun j => by simp) d z

/-- The phase polynomial `W_d(ϑ) = W_d(−e^{−iϑ}|1)` of Eq. (D11). -/
def rogersSzegoPhase (d : ℕ) (ϑ : ℝ) : ℂ := rogersSzego 1 d (-Complex.exp (-Complex.I * (ϑ : ℂ)))

/-- The phase polynomial is `(1 − e^{−iϑ})^d`. -/
theorem rogersSzegoPhase_eq_pow (d : ℕ) (ϑ : ℝ) :
    rogersSzegoPhase d ϑ = (1 - Complex.exp (-Complex.I * (ϑ : ℂ))) ^ d := by
  rw [rogersSzegoPhase, rogersSzego_q_one, sub_eq_add_neg]

/-- Eq. (D11): `W_d(ϑ) = Σ_k C(d,k) e^{−ik(ϑ+π)}`. -/
theorem rogersSzegoPhase_eq_binomial (d : ℕ) (ϑ : ℝ) :
    rogersSzegoPhase d ϑ =
      ∑ k ∈ Finset.range (d + 1),
        (d.choose k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * ((ϑ + Real.pi : ℝ) : ℂ)) := by
  have hneg : -Complex.exp (-Complex.I * (ϑ : ℂ)) =
      Complex.exp (-Complex.I * ((ϑ + Real.pi : ℝ) : ℂ)) := by
    have h : -Complex.I * ((ϑ + Real.pi : ℝ) : ℂ) =
        -Complex.I * (ϑ : ℂ) + -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp only [inv_neg, inv_one]
    ring
  rw [rogersSzegoPhase, rogersSzego_q_one,
    show (1 : ℂ) + -Complex.exp (-Complex.I * (ϑ : ℂ)) =
      Complex.exp (-Complex.I * ((ϑ + Real.pi : ℝ) : ℂ)) + 1 by rw [← hneg]; ring]
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hexp : Complex.exp (-Complex.I * ((ϑ + Real.pi : ℝ) : ℂ)) ^ k =
      Complex.exp (-Complex.I * (k : ℂ) * ((ϑ + Real.pi : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [one_pow, mul_one, hexp, mul_comm]

/-- `|1 − e^{−iϑ}| = √(2 − 2 cos ϑ)`. -/
theorem norm_one_sub_exp (ϑ : ℝ) :
    ‖1 - Complex.exp (-Complex.I * (ϑ : ℂ))‖ = Real.sqrt (2 - 2 * Real.cos ϑ) := by
  have h1 : Complex.exp (-Complex.I * (ϑ : ℂ)) =
      (Real.cos ϑ : ℂ) - (Real.sin ϑ : ℂ) * Complex.I := by
    have h2 : -Complex.I * (ϑ : ℂ) = ((-ϑ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  have h3 : (1 : ℂ) - Complex.exp (-Complex.I * (ϑ : ℂ)) =
      ((1 - Real.cos ϑ : ℝ) : ℂ) + (Real.sin ϑ : ℂ) * Complex.I := by
    rw [h1]
    push_cast
    ring
  rw [h3, Complex.norm_add_mul_I]
  congr 1
  have h4 : (1 - Real.cos ϑ) ^ 2 + Real.sin ϑ ^ 2 =
      1 - 2 * Real.cos ϑ + (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2) := by ring
  rw [h4, Real.cos_sq_add_sin_sq]
  ring

/-- `|W_d(ϑ)| = (2 − 2 cos ϑ)^{d/2}`. -/
theorem norm_rogersSzegoPhase (d : ℕ) (ϑ : ℝ) :
    ‖rogersSzegoPhase d ϑ‖ = Real.sqrt (2 - 2 * Real.cos ϑ) ^ d := by
  rw [rogersSzegoPhase_eq_pow, norm_pow, norm_one_sub_exp]

/-- `sup_ϑ |W_d(ϑ)| ≤ 2^d`. -/
theorem norm_rogersSzegoPhase_le (d : ℕ) (ϑ : ℝ) : ‖rogersSzegoPhase d ϑ‖ ≤ 2 ^ d := by
  rw [norm_rogersSzegoPhase]
  have h : Real.sqrt (2 - 2 * Real.cos ϑ) ≤ 2 := by
    calc Real.sqrt (2 - 2 * Real.cos ϑ) ≤ Real.sqrt 4 :=
          Real.sqrt_le_sqrt (by linarith [Real.neg_one_le_cos ϑ])
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h d

/-- The supremum of `|W_d(ϑ)|` over the circle is `2^d`, attained at `ϑ = π`. -/
theorem norm_rogersSzegoPhase_pi (d : ℕ) : ‖rogersSzegoPhase d Real.pi‖ = 2 ^ d := by
  rw [norm_rogersSzegoPhase, Real.cos_pi,
    show 2 - 2 * (-1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At the window edge `Ω = π/3` the phase polynomial has modulus one. -/
theorem norm_rogersSzegoPhase_pi_div_three (d : ℕ) : ‖rogersSzegoPhase d (Real.pi / 3)‖ = 1 := by
  rw [norm_rogersSzegoPhase, Real.cos_pi_div_three, show 2 - 2 * (1 / 2 : ℝ) = 1 by norm_num,
    Real.sqrt_one, one_pow]

/-! ## Section 2: the lower bound of Eq. (D16) and its concavity proof -/

/-- For `0 ≤ ϑ ≤ π`, `√(2 − 2 cos ϑ) = 2 sin(ϑ/2)`. -/
theorem sqrt_two_sub_two_cos {ϑ : ℝ} (h0 : 0 ≤ ϑ) (hπ : ϑ ≤ Real.pi) :
    Real.sqrt (2 - 2 * Real.cos ϑ) = 2 * Real.sin (ϑ / 2) := by
  have hcos : Real.cos ϑ = 1 - 2 * Real.sin (ϑ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (ϑ / 2)
    have hsq := Real.cos_sq_add_sin_sq (ϑ / 2)
    rw [show 2 * (ϑ / 2) = ϑ by ring] at h2
    linarith
  have hsin0 : 0 ≤ Real.sin (ϑ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [hcos, show 2 - 2 * (1 - 2 * Real.sin (ϑ / 2) ^ 2) = (2 * Real.sin (ϑ / 2)) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

/-- The concavity step of Eq. (D16): `2 sin((δ + π/3)/2)` lies above the chord joining its values
at `δ = 0` and `δ = 2π/3`. -/
theorem sin_half_lower_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 * Real.pi / 3) :
    1 + δ / (2 * Real.pi / 3) ≤ 2 * Real.sin ((δ + Real.pi / 3) / 2) := by
  have hlam0 : 0 ≤ δ / (2 * Real.pi / 3) := div_nonneg hδ0 (by positivity)
  have hlam1 : δ / (2 * Real.pi / 3) ≤ 1 := (div_le_one (by positivity)).mpr hδ1
  have hx : Real.pi / 6 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hy : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hc := (strictConcaveOn_sin_Icc.concaveOn).2 hx hy (by linarith : 0 ≤ 1 - δ / (2 * Real.pi / 3))
    hlam0 (by ring : (1 - δ / (2 * Real.pi / 3)) + δ / (2 * Real.pi / 3) = 1)
  simp only [Real.sin_pi_div_six, Real.sin_pi_div_two, smul_eq_mul, mul_one] at hc
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpt : (1 - δ / (2 * Real.pi / 3)) * (Real.pi / 6) + δ / (2 * Real.pi / 3) * (Real.pi / 2) =
      (δ + Real.pi / 3) / 2 := by
    field_simp
    ring
  rw [hpt] at hc
  have hc' : (1 - δ / (2 * Real.pi / 3)) * (1 / 2) + δ / (2 * Real.pi / 3) =
      (1 + δ / (2 * Real.pi / 3)) / 2 := by ring
  rw [hc'] at hc
  linarith [show 1 + δ / (2 * Real.pi / 3) = 2 * ((1 + δ / (2 * Real.pi / 3)) / 2) by ring]

/-- Eq. (D16) with `C = 1`: for `0 ≤ δ ≤ 2π/3`,
`1 + δ/(2π/3) ≤ √(2 − 2 cos(δ + π/3))`. -/
theorem rogersSzego_D16 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 * Real.pi / 3) :
    1 + δ / (2 * Real.pi / 3) ≤ Real.sqrt (2 - 2 * Real.cos (δ + Real.pi / 3)) := by
  rw [sqrt_two_sub_two_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  exact sin_half_lower_bound hδ0 hδ1

/-- Eq. (D16) in terms of the phase polynomial: `(1 + δ/(2π/3))^d ≤ |W_d(δ + π/3)|`. -/
theorem rogersSzegoPhase_D16 (d : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 * Real.pi / 3) :
    (1 + δ / (2 * Real.pi / 3)) ^ d ≤ ‖rogersSzegoPhase d (δ + Real.pi / 3)‖ := by
  rw [norm_rogersSzegoPhase]
  exact pow_le_pow_left₀ (by positivity) (rogersSzego_D16 hδ0 hδ1) d

/-- The printed left-hand side of Eq. (D16): `|W_d(ϑ)|^{1/d} = √(2 − 2 cos ϑ)`. -/
theorem rogersSzegoPhase_root (d : ℕ) (hd : d ≠ 0) (ϑ : ℝ) :
    ‖rogersSzegoPhase d ϑ‖ ^ (1 / (d : ℝ)) = Real.sqrt (2 - 2 * Real.cos ϑ) := by
  rw [norm_rogersSzegoPhase, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hd), Real.rpow_one]

/-- Eq. (D16) as printed, with `C = 1`, `Ω = π/3` and `ϵ_{0→1} = δ/Ω^c = δ/(2π/3)`:
`1 + ϵ_{0→1} ≤ |W_d(ϑ₁ − ϑ₀ + Ω)|^{1/d}`. -/
theorem rogersSzego_D16_printed (d : ℕ) (hd : d ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 * Real.pi / 3) :
    1 + δ / (2 * Real.pi / 3) ≤ ‖rogersSzegoPhase d (δ + Real.pi / 3)‖ ^ (1 / (d : ℝ)) := by
  rw [rogersSzegoPhase_root d hd]
  exact rogersSzego_D16 hδ0 hδ1

/-! ## Section 3: the circular-sector convexity of Eq. (D7) and the excited-state fraction of
Eqs. (D9) and (D14)–(D17) -/

private theorem im_exp_I_mul (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  have h : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Eq. (D7): a nonnegative combination of points `e^{iϑ_n}` with `ϑ_n ∈ [ϑlo, ϑhi]` and
`ϑhi − ϑlo ≤ π` lies in the closed circular sector, i.e. its rotation by `e^{−iϑlo}` has
nonnegative imaginary part and its rotation by `e^{−iϑhi}` has nonpositive imaginary part. -/
theorem sector_convexity {ν : Type*} (s : Finset ν) (c : ν → ℝ) (ϑ : ν → ℝ) (ϑlo ϑhi : ℝ)
    (hc : ∀ n ∈ s, 0 ≤ c n) (hlo : ∀ n ∈ s, ϑlo ≤ ϑ n) (hhi : ∀ n ∈ s, ϑ n ≤ ϑhi)
    (hspan : ϑhi - ϑlo ≤ Real.pi) :
    0 ≤ (Complex.exp (-Complex.I * (ϑlo : ℂ)) *
          ∑ n ∈ s, (c n : ℂ) * Complex.exp (Complex.I * (ϑ n : ℂ))).im ∧
      (Complex.exp (-Complex.I * (ϑhi : ℂ)) *
          ∑ n ∈ s, (c n : ℂ) * Complex.exp (Complex.I * (ϑ n : ℂ))).im ≤ 0 := by
  have hrot : ∀ a : ℝ, (Complex.exp (-Complex.I * (a : ℂ)) *
      ∑ n ∈ s, (c n : ℂ) * Complex.exp (Complex.I * (ϑ n : ℂ))).im =
      ∑ n ∈ s, c n * Real.sin (ϑ n - a) := by
    intro a
    rw [Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hexp : Complex.exp (-Complex.I * (a : ℂ)) *
        ((c n : ℂ) * Complex.exp (Complex.I * (ϑ n : ℂ))) =
        (c n : ℂ) * Complex.exp (Complex.I * ((ϑ n - a : ℝ) : ℂ)) := by
      have h : Complex.I * ((ϑ n - a : ℝ) : ℂ) =
          -Complex.I * (a : ℂ) + Complex.I * (ϑ n : ℂ) := by push_cast; ring
      rw [h, Complex.exp_add]
      ring
    rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      im_exp_I_mul]
  rw [hrot ϑlo, hrot ϑhi]
  constructor
  · exact Finset.sum_nonneg fun n hn => mul_nonneg (hc n hn)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hlo n hn]) (by linarith [hhi n hn, hspan]))
  · refine Finset.sum_nonpos fun n hn => ?_
    rw [show ϑ n - ϑhi = -(ϑhi - ϑ n) by ring, Real.sin_neg, mul_neg]
    exact neg_nonpos.mpr (mul_nonneg (hc n hn)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hhi n hn]) (by linarith [hlo n hn, hspan])))

/-- The excited-state fraction of Eq. (D9) with the ground-state polynomial value `w₀` and the
excited-state values `w n`:
`F(p) = Σ_{n ≠ i₀} |z_n w_n|² / (|z_{i₀} w₀|² + Σ_{n ≠ i₀} |z_n w_n|²)`. -/
def excitedFraction {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) (w₀ : ℂ) (w : Fin N → ℂ) : ℝ :=
  (∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * w n)) /
    (Complex.normSq (z i₀ * w₀) + ∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * w n))

/-- The fraction of Eq. (D9) is monotone in the excited-state polynomial values. -/
theorem excitedFraction_le_of_le {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) (w₀ : ℂ)
    (w w' : Fin N → ℂ) (hw₀ : 0 < Complex.normSq (z i₀ * w₀))
    (hw : ∀ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * w n) ≤ Complex.normSq (z n * w' n)) :
    excitedFraction i₀ z w₀ w ≤ excitedFraction i₀ z w₀ w' := by
  have hS : (∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * w n)) ≤
      ∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * w' n) :=
    Finset.sum_le_sum fun n hn => hw n hn
  have hden1 : 0 < Complex.normSq (z i₀ * w₀) +
      ∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * w n) :=
    lt_of_lt_of_le hw₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  have hden2 : 0 < Complex.normSq (z i₀ * w₀) +
      ∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * w' n) :=
    lt_of_lt_of_le hw₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  simp only [excitedFraction]
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [hS, Complex.normSq_nonneg (z i₀ * w₀)]

/-- Eq. (D14): replacing every excited-state value `|W_{d−1}(L(λ_n))|` by the window bound
`|W_{d−1}(Ω)|` can only increase the fraction. -/
theorem excitedFraction_D14 {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) (w₀ : ℂ) (w : Fin N → ℂ) (W : ℂ)
    (hw₀ : 0 < Complex.normSq (z i₀ * w₀))
    (hw : ∀ n ∈ Finset.univ.erase i₀, Complex.normSq (w n) ≤ Complex.normSq W) :
    excitedFraction i₀ z w₀ w ≤ excitedFraction i₀ z w₀ (fun _ => W) :=
  excitedFraction_le_of_le i₀ z w₀ w (fun _ => W) hw₀ fun n hn => by
    rw [Complex.normSq_mul, Complex.normSq_mul]
    exact mul_le_mul_of_nonneg_left (hw n hn) (Complex.normSq_nonneg _)

private theorem normSq_erase_le_one {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ)
    (hz : ∑ n, Complex.normSq (z n) = 1) : 0 ≤ 1 - Complex.normSq (z i₀) := by
  have h := Finset.add_sum_erase Finset.univ (fun n => Complex.normSq (z n)) (Finset.mem_univ i₀)
  rw [hz] at h
  linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.univ.erase i₀) => Complex.normSq_nonneg (z n)]

/-- Eq. (D15): with `Σ_n |z_n|² = 1`, `cos²Ξ = |z_{i₀}|²` and `|W_{d−1}(Ω)| = 1`, the fraction of
Eq. (D14) is at most `sin²Ξ/(cos²Ξ |W_{d−1}(L(λ_{i₀}))|²)`. -/
theorem excitedFraction_D15 {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) (w₀ W : ℂ)
    (hz : ∑ n, Complex.normSq (z n) = 1) (hW : Complex.normSq W = 1)
    (hzi : 0 < Complex.normSq (z i₀)) (hw₀ : 0 < Complex.normSq w₀) :
    excitedFraction i₀ z w₀ (fun _ => W) ≤
      (1 - Complex.normSq (z i₀)) / (Complex.normSq (z i₀) * Complex.normSq w₀) := by
  have hT : ∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n) = 1 - Complex.normSq (z i₀) := by
    have h := Finset.add_sum_erase Finset.univ (fun n => Complex.normSq (z n)) (Finset.mem_univ i₀)
    rw [hz] at h
    linarith
  have hS : ∑ n ∈ Finset.univ.erase i₀, Complex.normSq (z n * W) = 1 - Complex.normSq (z i₀) := by
    simp only [Complex.normSq_mul, hW, mul_one]
    exact hT
  have hT0 : 0 ≤ 1 - Complex.normSq (z i₀) := normSq_erase_le_one i₀ z hz
  have ha : 0 < Complex.normSq (z i₀) * Complex.normSq w₀ := mul_pos hzi hw₀
  simp only [excitedFraction]
  rw [hS, Complex.normSq_mul]
  exact div_le_div_of_nonneg_left hT0 ha (by linarith)

/-- `tan²Ξ` of Eq. (D15) in terms of the expansion coefficients: `cos²Ξ = |z_{i₀}|²` and
`sin²Ξ = 1 − |z_{i₀}|²`. -/
def tanSqAngle {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) : ℝ :=
  (1 - Complex.normSq (z i₀)) / Complex.normSq (z i₀)

/-- `tanSqAngle` is `tan²Ξ` under the identifications of Eq. (D15). -/
theorem tanSqAngle_eq_tan_sq {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) (Ξ : ℝ)
    (hcos : Real.cos Ξ ^ 2 = Complex.normSq (z i₀))
    (hsin : Real.sin Ξ ^ 2 = 1 - Complex.normSq (z i₀)) :
    tanSqAngle i₀ z = Real.tan Ξ ^ 2 := by
  rw [tanSqAngle, ← hsin, ← hcos, Real.tan_eq_sin_div_cos, div_pow]

/-- Eq. (D17): the bound of Eq. (D15) is at most `ϵt^{−2m} tan²Ξ` as soon as
`ϵt^m ≤ |W_{d−1}(L(λ_{i₀}))|`, which is Eq. (D16) with `C = 1`. -/
theorem excitedFraction_D17 {N : ℕ} (i₀ : Fin N) (z : Fin N → ℂ) (w₀ W : ℂ) (m : ℕ) (ϵt : ℝ)
    (hz : ∑ n, Complex.normSq (z n) = 1) (hW : Complex.normSq W = 1)
    (hzi : 0 < Complex.normSq (z i₀)) (hw₀ : 0 < Complex.normSq w₀)
    (hϵ : 1 ≤ ϵt) (hroot : ϵt ^ m ≤ ‖w₀‖) :
    excitedFraction i₀ z w₀ (fun _ => W) ≤
      tanSqAngle i₀ z * (ϵt ^ (2 * m))⁻¹ := by
  refine (excitedFraction_D15 i₀ z w₀ W hz hW hzi hw₀).trans ?_
  have hϵ0 : 0 ≤ ϵt := by linarith
  have hsq : ϵt ^ (2 * m) ≤ Complex.normSq w₀ := by
    calc ϵt ^ (2 * m) = (ϵt ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
      _ ≤ ‖w₀‖ ^ 2 := pow_le_pow_left₀ (pow_nonneg hϵ0 m) hroot 2
      _ = Complex.normSq w₀ := (Complex.normSq_eq_norm_sq w₀).symm
  have hinv : (Complex.normSq w₀)⁻¹ ≤ (ϵt ^ (2 * m))⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) hsq
  have hT0 : 0 ≤ 1 - Complex.normSq (z i₀) := normSq_erase_le_one i₀ z hz
  calc (1 - Complex.normSq (z i₀)) / (Complex.normSq (z i₀) * Complex.normSq w₀)
      = tanSqAngle i₀ z * (Complex.normSq w₀)⁻¹ := by rw [tanSqAngle]; ring
    _ ≤ tanSqAngle i₀ z * (ϵt ^ (2 * m))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (div_nonneg hT0 hzi.le)

/-! ## Section 4: the trial phase of Eqs. (D17)–(D19) -/

/-- The real part `A = (1 − ζ) cos ϑ₀ + ζ cos ϑ₁` of the trial point `(1 − ζ) λ₀ + ζ λ₁` of
Eq. (D17) with `λ_n = e^{−iϑ_n}`; it is the denominator of Eq. (D18). -/
def trialRe (ϑ₀ ϑ₁ ζ : ℝ) : ℝ := (1 - ζ) * Real.cos ϑ₀ + ζ * Real.cos ϑ₁

/-- The imaginary part `B = (1 − ζ) sin ϑ₀ + ζ sin ϑ₁` of the trial point; it is the numerator of
Eq. (D18). -/
def trialIm (ϑ₀ ϑ₁ ζ : ℝ) : ℝ := (1 - ζ) * Real.sin ϑ₀ + ζ * Real.sin ϑ₁

/-- The trial phase `arctan(B/A)` of Eq. (D18). -/
def trialPhase (ϑ₀ ϑ₁ ζ : ℝ) : ℝ := Real.arctan (trialIm ϑ₀ ϑ₁ ζ / trialRe ϑ₀ ϑ₁ ζ)

/-- The trial point `(1 − ζ) λ₀ + ζ λ₁` of Eq. (D17) has real part `trialRe` and imaginary part
`−trialIm`. -/
theorem trial_point_parts (ϑ₀ ϑ₁ ζ : ℝ) :
    (1 - (ζ : ℂ)) * Complex.exp (-Complex.I * (ϑ₀ : ℂ)) +
        (ζ : ℂ) * Complex.exp (-Complex.I * (ϑ₁ : ℂ)) =
      ((trialRe ϑ₀ ϑ₁ ζ : ℝ) : ℂ) + ((-trialIm ϑ₀ ϑ₁ ζ : ℝ) : ℂ) * Complex.I := by
  have h0 : Complex.exp (-Complex.I * (ϑ₀ : ℂ)) =
      (Real.cos ϑ₀ : ℂ) - (Real.sin ϑ₀ : ℂ) * Complex.I := by
    have h2 : -Complex.I * (ϑ₀ : ℂ) = ((-ϑ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  have h1 : Complex.exp (-Complex.I * (ϑ₁ : ℂ)) =
      (Real.cos ϑ₁ : ℂ) - (Real.sin ϑ₁ : ℂ) * Complex.I := by
    have h2 : -Complex.I * (ϑ₁ : ℂ) = ((-ϑ₁ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  rw [h0, h1]
  simp only [trialRe, trialIm]
  push_cast
  ring

private theorem sqrt_one_add_div_sq {A : ℝ} (hA : 0 < A) (B : ℝ) :
    Real.sqrt (1 + (B / A) ^ 2) = Real.sqrt (A ^ 2 + B ^ 2) / A := by
  have h1 : 1 + (B / A) ^ 2 = (A ^ 2 + B ^ 2) / A ^ 2 := by
    have hne : A ≠ 0 := ne_of_gt hA
    field_simp
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hA.le]

/-- Eq. (D18): on the branch `trialRe > 0`, the phase of the trial point is `−arctan(B/A)`. -/
theorem trial_arg_eq (ϑ₀ ϑ₁ ζ : ℝ) (hA : 0 < trialRe ϑ₀ ϑ₁ ζ) :
    -Complex.arg ((1 - (ζ : ℂ)) * Complex.exp (-Complex.I * (ϑ₀ : ℂ)) +
        (ζ : ℂ) * Complex.exp (-Complex.I * (ϑ₁ : ℂ))) = trialPhase ϑ₀ ϑ₁ ζ := by
  have hR : 0 < Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) :=
    Real.sqrt_pos.mpr (by have := sq_pos_of_pos hA; positivity)
  have hsq := sqrt_one_add_div_sq hA (trialIm ϑ₀ ϑ₁ ζ)
  have hsin : Real.sin (trialPhase ϑ₀ ϑ₁ ζ) =
      trialIm ϑ₀ ϑ₁ ζ / Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) := by
    rw [trialPhase, Real.sin_arctan, hsq]
    have hAne : trialRe ϑ₀ ϑ₁ ζ ≠ 0 := ne_of_gt hA
    have hRne : Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) ≠ 0 := ne_of_gt hR
    field_simp
  have harg : Complex.arg ((1 - (ζ : ℂ)) * Complex.exp (-Complex.I * (ϑ₀ : ℂ)) +
      (ζ : ℂ) * Complex.exp (-Complex.I * (ϑ₁ : ℂ))) =
      Real.arcsin (-trialIm ϑ₀ ϑ₁ ζ /
        Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2)) := by
    rw [trial_point_parts]
    have hre : (0 : ℝ) ≤ ((trialRe ϑ₀ ϑ₁ ζ : ℂ) + ((-trialIm ϑ₀ ϑ₁ ζ : ℝ) : ℂ) * Complex.I).re := by
      simp [hA.le]
    rw [Complex.arg_of_re_nonneg hre]
    have him : ((trialRe ϑ₀ ϑ₁ ζ : ℂ) + ((-trialIm ϑ₀ ϑ₁ ζ : ℝ) : ℂ) * Complex.I).im =
        -trialIm ϑ₀ ϑ₁ ζ := by simp
    have hnm : ‖((trialRe ϑ₀ ϑ₁ ζ : ℂ) + ((-trialIm ϑ₀ ϑ₁ ζ : ℝ) : ℂ) * Complex.I)‖ =
        Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) := by
      rw [Complex.norm_add_mul_I]
      congr 1
      ring
    rw [him, hnm]
  have harc : Real.arcsin (-trialIm ϑ₀ ϑ₁ ζ /
      Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2)) = -trialPhase ϑ₀ ϑ₁ ζ := by
    rw [neg_div, Real.arcsin_neg, ← hsin, Real.arcsin_sin]
    · rw [trialPhase]
      exact le_of_lt (Real.neg_pi_div_two_lt_arctan _)
    · rw [trialPhase]
      exact le_of_lt (Real.arctan_lt_pi_div_two _)
  rw [harg, harc, neg_neg]

/-- `A² + B² = 1 − 2ζ(1 − ζ)(1 − cos(ϑ₁ − ϑ₀))`. -/
theorem trial_norm_sq (ϑ₀ ϑ₁ ζ : ℝ) :
    trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2 =
      1 - 2 * ζ * (1 - ζ) * (1 - Real.cos (ϑ₁ - ϑ₀)) := by
  simp only [trialRe, trialIm]
  rw [Real.cos_sub]
  calc ((1 - ζ) * Real.cos ϑ₀ + ζ * Real.cos ϑ₁) ^ 2 +
        ((1 - ζ) * Real.sin ϑ₀ + ζ * Real.sin ϑ₁) ^ 2
      = (1 - ζ) ^ 2 * (Real.cos ϑ₀ ^ 2 + Real.sin ϑ₀ ^ 2) +
          ζ ^ 2 * (Real.cos ϑ₁ ^ 2 + Real.sin ϑ₁ ^ 2) +
          2 * ζ * (1 - ζ) * (Real.cos ϑ₁ * Real.cos ϑ₀ + Real.sin ϑ₁ * Real.sin ϑ₀) := by ring
    _ = (1 - ζ) ^ 2 + ζ ^ 2 +
          2 * ζ * (1 - ζ) * (Real.cos ϑ₁ * Real.cos ϑ₀ + Real.sin ϑ₁ * Real.sin ϑ₀) := by
          rw [Real.cos_sq_add_sin_sq ϑ₀, Real.cos_sq_add_sin_sq ϑ₁]
          ring
    _ = 1 - 2 * ζ * (1 - ζ) *
          (1 - (Real.cos ϑ₁ * Real.cos ϑ₀ + Real.sin ϑ₁ * Real.sin ϑ₀)) := by ring

/-- `A cos ϑ₀ + B sin ϑ₀ = 1 − ζ(1 − cos(ϑ₁ − ϑ₀))`. -/
theorem trial_re_rot (ϑ₀ ϑ₁ ζ : ℝ) :
    trialRe ϑ₀ ϑ₁ ζ * Real.cos ϑ₀ + trialIm ϑ₀ ϑ₁ ζ * Real.sin ϑ₀ =
      1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀)) := by
  simp only [trialRe, trialIm]
  rw [Real.cos_sub]
  calc ((1 - ζ) * Real.cos ϑ₀ + ζ * Real.cos ϑ₁) * Real.cos ϑ₀ +
        ((1 - ζ) * Real.sin ϑ₀ + ζ * Real.sin ϑ₁) * Real.sin ϑ₀
      = (1 - ζ) * (Real.cos ϑ₀ ^ 2 + Real.sin ϑ₀ ^ 2) +
          ζ * (Real.cos ϑ₁ * Real.cos ϑ₀ + Real.sin ϑ₁ * Real.sin ϑ₀) := by ring
    _ = 1 - ζ * (1 - (Real.cos ϑ₁ * Real.cos ϑ₀ + Real.sin ϑ₁ * Real.sin ϑ₀)) := by
          rw [Real.cos_sq_add_sin_sq ϑ₀]
          ring

/-- `B cos ϑ₀ − A sin ϑ₀ = ζ sin(ϑ₁ − ϑ₀)`. -/
theorem trial_im_rot (ϑ₀ ϑ₁ ζ : ℝ) :
    trialIm ϑ₀ ϑ₁ ζ * Real.cos ϑ₀ - trialRe ϑ₀ ϑ₁ ζ * Real.sin ϑ₀ = ζ * Real.sin (ϑ₁ - ϑ₀) := by
  simp only [trialRe, trialIm]
  rw [Real.sin_sub]
  ring

/-- `sin(arctan(B/A) − ϑ₀) = ζ sin(ϑ₁ − ϑ₀)/√(A² + B²)`. -/
theorem sin_trialPhase_sub (ϑ₀ ϑ₁ ζ : ℝ) (hA : 0 < trialRe ϑ₀ ϑ₁ ζ) :
    Real.sin (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) =
      ζ * Real.sin (ϑ₁ - ϑ₀) / Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) := by
  have hsq := sqrt_one_add_div_sq hA (trialIm ϑ₀ ϑ₁ ζ)
  have hR : 0 < Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) :=
    Real.sqrt_pos.mpr (by have := sq_pos_of_pos hA; positivity)
  have hAne : trialRe ϑ₀ ϑ₁ ζ ≠ 0 := ne_of_gt hA
  have hRne : Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) ≠ 0 := ne_of_gt hR
  rw [trialPhase, Real.sin_sub, Real.sin_arctan, Real.cos_arctan, hsq]
  field_simp
  linear_combination trial_im_rot ϑ₀ ϑ₁ ζ

/-- `cos(arctan(B/A) − ϑ₀) = (1 − ζ(1 − cos(ϑ₁ − ϑ₀)))/√(A² + B²)`. -/
theorem cos_trialPhase_sub (ϑ₀ ϑ₁ ζ : ℝ) (hA : 0 < trialRe ϑ₀ ϑ₁ ζ) :
    Real.cos (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) =
      (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀))) /
        Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) := by
  have hsq := sqrt_one_add_div_sq hA (trialIm ϑ₀ ϑ₁ ζ)
  have hR : 0 < Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) :=
    Real.sqrt_pos.mpr (by have := sq_pos_of_pos hA; positivity)
  have hAne : trialRe ϑ₀ ϑ₁ ζ ≠ 0 := ne_of_gt hA
  have hRne : Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) ≠ 0 := ne_of_gt hR
  rw [trialPhase, Real.cos_sub, Real.sin_arctan, Real.cos_arctan, hsq]
  field_simp
  linear_combination trial_re_rot ϑ₀ ϑ₁ ζ

/-- The two-sided bound behind Eqs. (D18)–(D19): on the principal branch (`−π/2 < ϑ₀ ≤ 0`,
`0 ≤ ϑ₁ − ϑ₀ ≤ π`, `A > 0`) and for `0 ≤ ζ ≤ 1/4`,
`ζ sin(ϑ₁ − ϑ₀) ≤ arctan(B/A) − ϑ₀ ≤ ζ sin(ϑ₁ − ϑ₀)/(1 − ζ(1 − cos(ϑ₁ − ϑ₀)))`. -/
theorem trialPhase_sub_bounds (ϑ₀ ϑ₁ ζ : ℝ) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4)
    (hϑ₀ : -(Real.pi / 2) < ϑ₀) (hϑ₀' : ϑ₀ ≤ 0)
    (hδ0 : 0 ≤ ϑ₁ - ϑ₀) (hδπ : ϑ₁ - ϑ₀ ≤ Real.pi) (hA : 0 < trialRe ϑ₀ ϑ₁ ζ) :
    ζ * Real.sin (ϑ₁ - ϑ₀) ≤ trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ ∧
      trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ ≤
        ζ * Real.sin (ϑ₁ - ϑ₀) / (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀))) := by
  have hsin := sin_trialPhase_sub ϑ₀ ϑ₁ ζ hA
  have hcos := cos_trialPhase_sub ϑ₀ ϑ₁ ζ hA
  have hR : 0 < Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) :=
    Real.sqrt_pos.mpr (by have := sq_pos_of_pos hA; positivity)
  have hD : 0 < 1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀)) := by
    have hc : 1 - Real.cos (ϑ₁ - ϑ₀) ≤ 2 := by linarith [Real.neg_one_le_cos (ϑ₁ - ϑ₀)]
    have h1 : ζ * (1 - Real.cos (ϑ₁ - ϑ₀)) ≤ ζ * 2 := mul_le_mul_of_nonneg_left hc hζ0
    linarith
  have hsinδ : 0 ≤ Real.sin (ϑ₁ - ϑ₀) := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδπ
  have hψlo : -(Real.pi / 2) < trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ := by
    have h1 := Real.neg_pi_div_two_lt_arctan (trialIm ϑ₀ ϑ₁ ζ / trialRe ϑ₀ ϑ₁ ζ)
    rw [trialPhase]
    linarith
  have hψpi : trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ < Real.pi := by
    have h1 := Real.arctan_lt_pi_div_two (trialIm ϑ₀ ϑ₁ ζ / trialRe ϑ₀ ϑ₁ ζ)
    rw [trialPhase]
    linarith
  have hcospos : 0 < Real.cos (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) := by
    rw [hcos]
    exact div_pos hD hR
  have hψhi : trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ < Real.pi / 2 := by
    by_contra h
    have hge : Real.pi / 2 ≤ trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ := not_lt.mp h
    have hmem : trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith, le_of_lt hψpi⟩
    have hle : Real.cos (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) ≤ Real.cos (Real.pi / 2) :=
      (Real.strictAntiOn_cos.le_iff_ge hmem ⟨by positivity, by linarith [Real.pi_pos]⟩).mpr hge
    rw [Real.cos_pi_div_two] at hle
    linarith
  have hψ0 : 0 ≤ trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ := by
    by_contra h
    have hlt : trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ < 0 := not_le.mp h
    have hneg : Real.sin (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith)
    have hnonneg : 0 ≤ Real.sin (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) := by
      rw [hsin]
      exact div_nonneg (mul_nonneg hζ0 hsinδ) hR.le
    linarith
  constructor
  · have h1 : ζ * Real.sin (ϑ₁ - ϑ₀) ≤ Real.sin (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) := by
      rw [hsin, le_div_iff₀ hR]
      calc ζ * Real.sin (ϑ₁ - ϑ₀) * Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2)
          ≤ ζ * Real.sin (ϑ₁ - ϑ₀) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hζ0 hsinδ)
            rw [trial_norm_sq]
            calc Real.sqrt (1 - 2 * ζ * (1 - ζ) * (1 - Real.cos (ϑ₁ - ϑ₀)))
                ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by
                    have hnn : 0 ≤ 2 * ζ * (1 - ζ) * (1 - Real.cos (ϑ₁ - ϑ₀)) :=
                      mul_nonneg (mul_nonneg (by linarith) (by linarith))
                        (by linarith [Real.cos_le_one (ϑ₁ - ϑ₀)])
                    linarith)
              _ = 1 := Real.sqrt_one
        _ = ζ * Real.sin (ϑ₁ - ϑ₀) := mul_one _
    exact h1.trans (Real.sin_le hψ0)
  · have htan : Real.tan (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) =
        ζ * Real.sin (ϑ₁ - ϑ₀) / (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀))) := by
      rw [Real.tan_eq_sin_div_cos, hsin, hcos]
      have hRne : Real.sqrt (trialRe ϑ₀ ϑ₁ ζ ^ 2 + trialIm ϑ₀ ϑ₁ ζ ^ 2) ≠ 0 := ne_of_gt hR
      have hDne : 1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀)) ≠ 0 := ne_of_gt hD
      field_simp
    calc trialPhase ϑ₀ ϑ₁ ζ - ϑ₀
        = Real.arctan (Real.tan (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀)) := (Real.arctan_tan hψlo hψhi).symm
      _ = Real.arctan (ζ * Real.sin (ϑ₁ - ϑ₀) / (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀)))) := by
          rw [htan]
      _ ≤ ζ * Real.sin (ϑ₁ - ϑ₀) / (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀))) :=
          Real.arctan_le_self (div_nonneg (mul_nonneg hζ0 hsinδ) hD.le)

/-- The leading-order form of Eqs. (D19) and (D1): for `0 ≤ ζ ≤ 1/4`,
`arctan(B/A) − ϑ₀ ≤ ζ sin(ϑ₁ − ϑ₀)(1 + 4ζ)`. -/
theorem trialPhase_sub_le_first_order (ϑ₀ ϑ₁ ζ : ℝ) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4)
    (hϑ₀ : -(Real.pi / 2) < ϑ₀) (hϑ₀' : ϑ₀ ≤ 0)
    (hδ0 : 0 ≤ ϑ₁ - ϑ₀) (hδπ : ϑ₁ - ϑ₀ ≤ Real.pi) (hA : 0 < trialRe ϑ₀ ϑ₁ ζ) :
    trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ ≤ ζ * Real.sin (ϑ₁ - ϑ₀) * (1 + 4 * ζ) := by
  refine (trialPhase_sub_bounds ϑ₀ ϑ₁ ζ hζ0 hζ1 hϑ₀ hϑ₀' hδ0 hδπ hA).2.trans ?_
  have hD : 0 < 1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀)) := by
    have hc : 1 - Real.cos (ϑ₁ - ϑ₀) ≤ 2 := by linarith [Real.neg_one_le_cos (ϑ₁ - ϑ₀)]
    have h1 : ζ * (1 - Real.cos (ϑ₁ - ϑ₀)) ≤ ζ * 2 := mul_le_mul_of_nonneg_left hc hζ0
    linarith
  have hsinδ : 0 ≤ Real.sin (ϑ₁ - ϑ₀) := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδπ
  have h4 : 4 * ζ ^ 2 ≤ ζ := by
    calc 4 * ζ ^ 2 = ζ * (4 * ζ) := by ring
      _ ≤ ζ * 1 := mul_le_mul_of_nonneg_left (by linarith) hζ0
      _ = ζ := mul_one ζ
  have hc : 1 - Real.cos (ϑ₁ - ϑ₀) ≤ 2 := by linarith [Real.neg_one_le_cos (ϑ₁ - ϑ₀)]
  have h1 : 1 ≤ (1 + 4 * ζ) * (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀))) := by
    calc 1 ≤ (1 + 4 * ζ) * (1 - 2 * ζ) := by
          have : (1 + 4 * ζ) * (1 - 2 * ζ) = 1 + 2 * ζ - 8 * ζ ^ 2 := by ring
          linarith
      _ ≤ (1 + 4 * ζ) * (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀))) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hc hζ0]) (by linarith)
  rw [div_le_iff₀ hD]
  calc ζ * Real.sin (ϑ₁ - ϑ₀)
      ≤ ζ * Real.sin (ϑ₁ - ϑ₀) * ((1 + 4 * ζ) * (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀)))) :=
        le_mul_of_one_le_right (mul_nonneg hζ0 hsinδ) h1
    _ = ζ * Real.sin (ϑ₁ - ϑ₀) * (1 + 4 * ζ) * (1 - ζ * (1 - Real.cos (ϑ₁ - ϑ₀))) := by ring

/-! ## Section 5: Theorems 1 and 2 -/

/-- The trial energy error `δE₀(d)` of Theorem 1 in the variables of its proof: the phase of the
extremal point (D17)–(D18) minus the exact phase `ϑ₀`, divided by the time step. -/
def trialEnergyError (ϑ₀ ϑ₁ ζ Δt : ℝ) : ℝ := (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) / Δt

/-- The decay factor `ζ = ϵt^{−2(d−1)}·T` of Eq. (D17), where `T = tan²Ξ` in Theorem 1 and
`T = ‖tan²Θ‖₂` in Theorem 2. -/
def trialDecay (ϵt T : ℝ) (d : ℕ) : ℝ := (ϵt ^ (2 * (d - 1)))⁻¹ * T

/-- Eq. (D19) with an explicit `O(ζ²)` constant: for `0 ≤ ζ ≤ 1/4`,
`0 ≤ δE₀ − ζ sin(ϑ₁ − ϑ₀)/Δt ≤ 4ζ² sin(ϑ₁ − ϑ₀)/Δt`. -/
theorem eq_D19_two_sided (ϑ₀ ϑ₁ ζ Δt : ℝ) (hΔt : 0 < Δt) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4)
    (hϑ₀ : -(Real.pi / 2) < ϑ₀) (hϑ₀' : ϑ₀ ≤ 0)
    (hδ0 : 0 ≤ ϑ₁ - ϑ₀) (hδπ : ϑ₁ - ϑ₀ ≤ Real.pi) (hA : 0 < trialRe ϑ₀ ϑ₁ ζ) :
    0 ≤ trialEnergyError ϑ₀ ϑ₁ ζ Δt - ζ * Real.sin (ϑ₁ - ϑ₀) / Δt ∧
      trialEnergyError ϑ₀ ϑ₁ ζ Δt - ζ * Real.sin (ϑ₁ - ϑ₀) / Δt ≤
        4 * ζ ^ 2 * Real.sin (ϑ₁ - ϑ₀) / Δt := by
  have hb := trialPhase_sub_bounds ϑ₀ ϑ₁ ζ hζ0 hζ1 hϑ₀ hϑ₀' hδ0 hδπ hA
  have hf := trialPhase_sub_le_first_order ϑ₀ ϑ₁ ζ hζ0 hζ1 hϑ₀ hϑ₀' hδ0 hδπ hA
  have hsplit : trialEnergyError ϑ₀ ϑ₁ ζ Δt - ζ * Real.sin (ϑ₁ - ϑ₀) / Δt =
      (trialPhase ϑ₀ ϑ₁ ζ - ϑ₀ - ζ * Real.sin (ϑ₁ - ϑ₀)) / Δt := by
    rw [trialEnergyError]
    ring
  rw [hsplit]
  constructor
  · exact div_nonneg (by linarith [hb.1]) hΔt.le
  · refine div_le_div_of_nonneg_right ?_ hΔt.le
    linarith [hf, show ζ * Real.sin (ϑ₁ - ϑ₀) * (1 + 4 * ζ) =
      ζ * Real.sin (ϑ₁ - ϑ₀) + 4 * ζ ^ 2 * Real.sin (ϑ₁ - ϑ₀) by ring]

/-- The error bound of Theorems 1 and 2 in the variables of Appendix D: for `0 ≤ ζ ≤ 1/4` the
trial energy error is at most `c·ζ sin(ϑ₁ − ϑ₀)/Δt·(1 + 4ζ)`, where `c ≥ 1` is the conditioning
factor `cond(B)^{1/2}`. -/
theorem trial_energy_error_bound (ϑ₀ ϑ₁ ζ Δt c : ℝ) (hΔt : 0 < Δt) (hc : 1 ≤ c)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4) (hϑ₀ : -(Real.pi / 2) < ϑ₀) (hϑ₀' : ϑ₀ ≤ 0)
    (hδ0 : 0 ≤ ϑ₁ - ϑ₀) (hδπ : ϑ₁ - ϑ₀ ≤ Real.pi) (hA : 0 < trialRe ϑ₀ ϑ₁ ζ) :
    c * trialEnergyError ϑ₀ ϑ₁ ζ Δt ≤ c * (ζ * Real.sin (ϑ₁ - ϑ₀) / Δt) * (1 + 4 * ζ) := by
  have hf := trialPhase_sub_le_first_order ϑ₀ ϑ₁ ζ hζ0 hζ1 hϑ₀ hϑ₀' hδ0 hδπ hA
  calc c * trialEnergyError ϑ₀ ϑ₁ ζ Δt
      = c * ((trialPhase ϑ₀ ϑ₁ ζ - ϑ₀) / Δt) := rfl
    _ ≤ c * ((ζ * Real.sin (ϑ₁ - ϑ₀) * (1 + 4 * ζ)) / Δt) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hΔt.le) (by linarith)
    _ = c * (ζ * Real.sin (ϑ₁ - ϑ₀) / Δt) * (1 + 4 * ζ) := by ring

/-- **Theorem 1** (Eq. (44)/(D1)). Let `Ẽ₀(d)` be the approximate ground-state energy of the
`d`-dimensional Krylov subspace. Under the variational bound of Eqs. (D17)–(D18) — the hypothesis
that the estimate is at most the trial phase `trialPhase` — the error satisfies
`δE₀(d) ≤ cond(B)^{1/2} sin[(E_{N−1} − E₀)Δt]/(ϵt_{0→1}^{2(d−1)}Δt)·tan²Ξ` up to the explicit
second-order factor `1 + 4ϵt_{0→1}^{−2(d−1)} tan²Ξ` of Eq. (D19). -/
theorem theorem1_ground_state_error (E₀ E₁ Δt ϵt Ξ c : ℝ) (d : ℕ)
    (hΔt : 0 < Δt) (hϵ : 1 ≤ ϵt) (hc : 1 ≤ c)
    (hE : E₀ ≤ E₁) (hgap : (E₁ - E₀) * Δt ≤ Real.pi)
    (hϑ₀ : -(Real.pi / 2) < E₀ * Δt) (hϑ₀' : E₀ * Δt ≤ 0)
    (hζ : trialDecay ϵt (Real.tan Ξ ^ 2) d ≤ 1 / 4)
    (hA : 0 < trialRe (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt (Real.tan Ξ ^ 2) d)) :
    c * trialEnergyError (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt (Real.tan Ξ ^ 2) d) Δt ≤
      c * (Real.sin ((E₁ - E₀) * Δt) / (ϵt ^ (2 * (d - 1)) * Δt)) * Real.tan Ξ ^ 2 *
        (1 + 4 * trialDecay ϵt (Real.tan Ξ ^ 2) d) := by
  have hϵ0 : 0 ≤ ϵt := by linarith
  have hζ0 : 0 ≤ trialDecay ϵt (Real.tan Ξ ^ 2) d := by
    rw [trialDecay]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hϵ0 _)) (sq_nonneg _)
  have hδ0 : 0 ≤ E₁ * Δt - E₀ * Δt := by
    have : 0 ≤ (E₁ - E₀) * Δt := mul_nonneg (sub_nonneg.mpr hE) hΔt.le
    linarith [show (E₁ - E₀) * Δt = E₁ * Δt - E₀ * Δt by ring]
  have hδπ : E₁ * Δt - E₀ * Δt ≤ Real.pi := by
    linarith [show (E₁ - E₀) * Δt = E₁ * Δt - E₀ * Δt by ring]
  have h := trial_energy_error_bound (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt (Real.tan Ξ ^ 2) d) Δt c
    hΔt hc hζ0 hζ hϑ₀ hϑ₀' hδ0 hδπ hA
  refine h.trans_eq ?_
  have hϵd : ϵt ^ (2 * (d - 1)) ≠ 0 := pow_ne_zero _ (by linarith)
  have hΔt' : Δt ≠ 0 := ne_of_gt hΔt
  rw [trialDecay, show E₁ * Δt - E₀ * Δt = (E₁ - E₀) * Δt by ring]
  field_simp

/-- **Theorem 2** (Eq. (49)/(D25)). In the multi-observable setting the same variational bound
holds with the canonical-angle factor `‖tan²Θ‖₂` in place of `tan²Ξ` and the `I`-th spectral gap
`ϵt_{I−1→I}` in place of `ϵt_{0→1}`, and without the single-observable prefactor
`2^{I−1}ϵt_{I−1→I}^{2(I−1)}`. -/
theorem theorem2_lowest_energies_error (E₀ E₁ Δt ϵt T c : ℝ) (d : ℕ)
    (hΔt : 0 < Δt) (hϵ : 1 ≤ ϵt) (hT : 0 ≤ T) (hc : 1 ≤ c)
    (hE : E₀ ≤ E₁) (hgap : (E₁ - E₀) * Δt ≤ Real.pi)
    (hϑ₀ : -(Real.pi / 2) < E₀ * Δt) (hϑ₀' : E₀ * Δt ≤ 0)
    (hζ : trialDecay ϵt T d ≤ 1 / 4)
    (hA : 0 < trialRe (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt T d)) :
    c * trialEnergyError (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt T d) Δt ≤
      c * (Real.sin ((E₁ - E₀) * Δt) / (ϵt ^ (2 * (d - 1)) * Δt)) * T *
        (1 + 4 * trialDecay ϵt T d) := by
  have hϵ0 : 0 ≤ ϵt := by linarith
  have hζ0 : 0 ≤ trialDecay ϵt T d := by
    rw [trialDecay]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hϵ0 _)) hT
  have hδ0 : 0 ≤ E₁ * Δt - E₀ * Δt := by
    have : 0 ≤ (E₁ - E₀) * Δt := mul_nonneg (sub_nonneg.mpr hE) hΔt.le
    linarith [show (E₁ - E₀) * Δt = E₁ * Δt - E₀ * Δt by ring]
  have hδπ : E₁ * Δt - E₀ * Δt ≤ Real.pi := by
    linarith [show (E₁ - E₀) * Δt = E₁ * Δt - E₀ * Δt by ring]
  have h := trial_energy_error_bound (E₀ * Δt) (E₁ * Δt) (trialDecay ϵt T d) Δt c
    hΔt hc hζ0 hζ hϑ₀ hϑ₀' hδ0 hδπ hA
  refine h.trans_eq ?_
  have hϵd : ϵt ^ (2 * (d - 1)) ≠ 0 := pow_ne_zero _ (by linarith)
  have hΔt' : Δt ≠ 0 := ne_of_gt hΔt
  rw [trialDecay, show E₁ * Δt - E₀ * Δt = (E₁ - E₀) * Δt by ring]
  field_simp

/-- The additional prefactor `2^{I−1} ϵt^{2(I−1)}` of the single-observable (ODMD) bound for the
`I`-th lowest eigenenergy, multiplied by the single-observable decay `ϵt^{−2(d−1)}` of Theorem 1,
equals `2^{I−1} ϵt^{−2(d−I)}`: it does not decay unless `d > I`. -/
theorem odmd_prefactor_mul_decay (I d : ℕ) (ϵt : ℝ) (hI : 1 ≤ I) (hd : I ≤ d) (hϵ : ϵt ≠ 0) :
    2 ^ (I - 1) * ϵt ^ (2 * (I - 1)) * (ϵt ^ (2 * (d - 1)))⁻¹ =
      2 ^ (I - 1) * (ϵt ^ (2 * (d - I)))⁻¹ := by
  have h1 : 2 * (d - 1) = 2 * (I - 1) + 2 * (d - I) := by omega
  have hne1 : ϵt ^ (2 * (I - 1)) ≠ 0 := pow_ne_zero _ hϵ
  rw [h1, pow_add, mul_inv]
  calc 2 ^ (I - 1) * ϵt ^ (2 * (I - 1)) *
        ((ϵt ^ (2 * (I - 1)))⁻¹ * (ϵt ^ (2 * (d - I)))⁻¹)
      = 2 ^ (I - 1) * (ϵt ^ (2 * (I - 1)) * (ϵt ^ (2 * (I - 1)))⁻¹) *
          (ϵt ^ (2 * (d - I)))⁻¹ := by ring
    _ = 2 ^ (I - 1) * (ϵt ^ (2 * (d - I)))⁻¹ := by rw [mul_inv_cancel₀ hne1, mul_one]

/-- The ODMD prefactor `2^{I−1} ϵt^{2(I−1)}` is at least one for `ϵt ≥ 1`. -/
theorem odmd_prefactor_ge_one (I : ℕ) (ϵt : ℝ) (hϵ : 1 ≤ ϵt) :
    1 ≤ 2 ^ (I - 1) * ϵt ^ (2 * (I - 1)) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hϵ)

/-- The ODMD prefactor grows without bound as the target energy index `I` increases. -/
theorem odmd_prefactor_tendsto_atTop (ϵt : ℝ) (hϵ : 1 < ϵt) :
    Filter.Tendsto (fun I : ℕ => 2 ^ (I - 1) * ϵt ^ (2 * (I - 1))) Filter.atTop Filter.atTop := by
  have hbase : 1 < 2 * ϵt ^ 2 := by nlinarith
  have hpow : Filter.Tendsto (fun n : ℕ => (2 * ϵt ^ 2) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  have hmono : Filter.Tendsto (fun I : ℕ => (2 * ϵt ^ 2) ^ (I - 1)) Filter.atTop Filter.atTop :=
    hpow.comp (Filter.tendsto_sub_atTop_nat 1)
  refine hmono.congr fun I => ?_
  rw [mul_pow, ← pow_mul]

/-- The MODMD decay factor `ϵt^{−2(d−1)} T` tends to zero as the delay count `d` grows. -/
theorem trialDecay_tendsto_zero (ϵt T : ℝ) (hϵ : 1 < ϵt) :
    Filter.Tendsto (fun d : ℕ => trialDecay ϵt T d) Filter.atTop (nhds 0) := by
  have hbase : 0 ≤ (ϵt ^ 2)⁻¹ := by positivity
  have hlt : (ϵt ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hpow : Filter.Tendsto (fun n : ℕ => ((ϵt ^ 2)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbase hlt
  have hsub : Filter.Tendsto (fun d : ℕ => ((ϵt ^ 2)⁻¹) ^ (d - 1)) Filter.atTop (nhds 0) :=
    hpow.comp (Filter.tendsto_sub_atTop_nat 1)
  have hmul := hsub.mul_const T
  rw [zero_mul] at hmul
  refine hmul.congr fun d => ?_
  rw [trialDecay, ← inv_pow, ← pow_mul, inv_pow]

/-- The MODMD decay factor is exponential in the delay count,
`ϵt^{−2(d−1)} T = e^{−2(d−1) log ϵt} T`. -/
theorem trialDecay_eq_exp (ϵt T : ℝ) (hϵ : 0 < ϵt) (d : ℕ) (hd : 1 ≤ d) :
    trialDecay ϵt T d = Real.exp (-(2 * ((d : ℝ) - 1)) * Real.log ϵt) * T := by
  rw [trialDecay, ← Real.exp_log (pow_pos hϵ _), ← Real.exp_neg, Real.log_pow]
  have hexp : -(↑(2 * (d - 1)) * Real.log ϵt) = -(2 * ((d : ℝ) - 1)) * Real.log ϵt := by
    push_cast
    rw [Nat.cast_sub hd]
    ring
  rw [hexp]

/-- The exponential convergence rate of Theorem 1 in terms of the maximal simulation time
`t_max = (K + d)Δt`: with `ϵt_{0→1} = 1 + 3(E₁ − E₀)Δt/(2π)`, the decay factor is
`C·exp(−r·t_max)` with `r = 2 log ϵt/Δt ≥ 3(E₁ − E₀)/(2π)`, so the error decays as
`exp(−c·(E₁ − E₀)·t_max)`. -/
theorem trialDecay_exp_rate (ΔE Δt T : ℝ) (K d : ℕ)
    (hΔE : 0 ≤ ΔE) (hΔt : 0 < Δt) (hgap : ΔE * Δt ≤ 2 * Real.pi / 3) (hd : 1 ≤ d) :
    let ϵt := 1 + 3 * ΔE * Δt / (2 * Real.pi)
    3 * ΔE / (2 * Real.pi) ≤ 2 * Real.log ϵt / Δt ∧
      trialDecay ϵt T d =
        T * Real.exp (2 * ((K + 1 : ℕ) : ℝ) * Real.log ϵt) *
          Real.exp (-(2 * Real.log ϵt / Δt) * (((K + d : ℕ) : ℝ) * Δt)) := by
  intro ϵt
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hϵ1 : 1 ≤ ϵt := by
    have : 0 ≤ 3 * ΔE * Δt / (2 * Real.pi) := by positivity
    linarith
  have hϵ2 : ϵt ≤ 2 := by
    have h3 : 3 * ΔE * Δt ≤ 2 * Real.pi := by
      linarith [show 3 * ΔE * Δt = 3 * (ΔE * Δt) by ring]
    have hq : 3 * ΔE * Δt / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr h3
    linarith
  have hlog : 1 - ϵt⁻¹ ≤ Real.log ϵt := Real.one_sub_inv_le_log_of_pos (by linarith)
  have hq : 3 * ΔE * Δt / (4 * Real.pi) ≤ 1 - ϵt⁻¹ := by
    have h2 : 1 - ϵt⁻¹ = (ϵt - 1) / ϵt := by
      have : ϵt ≠ 0 := by linarith
      field_simp
    have h1 : ϵt - 1 = 3 * ΔE * Δt / (2 * Real.pi) := by dsimp only [ϵt]; ring
    calc 3 * ΔE * Δt / (4 * Real.pi) = (ϵt - 1) / 2 := by rw [h1]; field_simp; ring
      _ ≤ (ϵt - 1) / ϵt := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
      _ = 1 - ϵt⁻¹ := h2.symm
  have hrate : 3 * ΔE / (2 * Real.pi) ≤ 2 * Real.log ϵt / Δt := by
    have hlog' : 3 * ΔE * Δt / (4 * Real.pi) ≤ Real.log ϵt := hq.trans hlog
    rw [le_div_iff₀ hΔt]
    calc 3 * ΔE / (2 * Real.pi) * Δt = 2 * (3 * ΔE * Δt / (4 * Real.pi)) := by
          field_simp
          ring
      _ ≤ 2 * Real.log ϵt := by linarith
  refine ⟨hrate, ?_⟩
  have hT := trialDecay_eq_exp ϵt T (by linarith) d hd
  rw [hT]
  have hexp : -(2 * ((d : ℝ) - 1)) * Real.log ϵt =
      2 * ((K + 1 : ℕ) : ℝ) * Real.log ϵt +
        (-(2 * Real.log ϵt / Δt) * (((K + d : ℕ) : ℝ) * Δt)) := by
    have hΔt' : Δt ≠ 0 := ne_of_gt hΔt
    field_simp
    push_cast
    ring
  rw [hexp, Real.exp_add]
  ring

/-! ## Section 6: errata e001 and e002 -/

/-- The Pauli `Z` matrix on one qubit. -/
def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- The state `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
def plusState2 : Fin 2 → ℂ := fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)

private theorem exp_smul_pauliZ2_mulVec (c : ℂ) :
    NormedSpace.exp (c • pauliZ2) *ᵥ plusState2 =
      fun i => Complex.exp (c * (![1, -1] : Fin 2 → ℂ) i) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have hd : c • pauliZ2 = Matrix.diagonal (fun i => c * (![1, -1] : Fin 2 → ℂ) i) := by
    rw [pauliZ2, ← Matrix.diagonal_smul]
    rfl
  rw [hd, Matrix.exp_diagonal]
  ext i
  rw [Matrix.mulVec_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rfl

private theorem conj_exp_I_mul (x : ℝ) :
    conj (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h2 : -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem conj_exp_neg_I_mul (x : ℝ) :
    conj (Complex.exp (-(Complex.I * (x : ℂ)))) = Complex.exp (Complex.I * (x : ℂ)) := by
  have h := conj_exp_I_mul (-x)
  have h1 : Complex.I * ((-x : ℝ) : ℂ) = -(Complex.I * (x : ℂ)) := by push_cast; ring
  rw [h1, neg_neg] at h
  exact h

/-- Erratum e001: Algorithm 1, Line 7 prints
`|ψ̃_n⟩ ← Σ_{(a,i)} z_{(a,i),n} O_i e^{−iH_aΔt}|ϕ₀⟩`, while Eq. (18) has
`|ψ̃_n⟩ = Σ_{(a,i)} z^*_{(a,i),n} e^{iH_aΔt} O_i |ϕ₀⟩`. With the pool's identity observable
`O₁ = Id`, a single delay (`d = 1`) and a real coefficient `z = 1`, the two expressions give
`e^{−iZΔt}|+⟩` and `e^{+iZΔt}|+⟩`, which are orthogonal at `Δt = π/4`. -/
theorem erratum_e001_states_orthogonal :
    ip (NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • pauliZ2) *ᵥ plusState2)
       (NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • pauliZ2) *ᵥ plusState2) = 0 := by
  rw [exp_smul_pauliZ2_mulVec, exp_smul_pauliZ2_mulVec]
  simp only [ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg,
    neg_neg]
  simp only [map_mul, Complex.conj_ofReal]
  rw [conj_exp_neg_I_mul (Real.pi / 4), conj_exp_I_mul (Real.pi / 4)]
  have hsq1 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by
    calc _ = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) ^ 2 *
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = Complex.exp ((2 : ℕ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by rw [← Complex.exp_nat_mul]
      _ = Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by
          rw [show (2 : ℕ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
              ((Real.pi : ℂ) / 2) * Complex.I by push_cast; ring,
            Complex.exp_pi_div_two_mul_I]
  have hsq2 : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by
    calc _ = Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 2 *
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = Complex.exp ((2 : ℕ) * (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by rw [← Complex.exp_nat_mul]
      _ = -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by
          rw [show (2 : ℕ) * (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
              -(((Real.pi : ℂ) / 2) * Complex.I) by push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hsq1, hsq2]
  ring

/-- Erratum e002 (first part): Eq. (50) as printed,
`‖Γ_{O_i}‖²_sh = (Tr[Γ_{O_i}]/N)(Id_a ⊗ Id)`, evaluates to zero for the traceless low-rank
observable `Γ_O` of Eq. (6). -/
theorem erratum_e002_eq50_printed {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ)
    (ϕ ϕperp : ι → ℂ) :
    (gammaO O ϕ ϕperp).trace / (Fintype.card ι : ℂ) = 0 := by
  rw [gammaO_trace, zero_div]

/-- Eq. (51) as printed, `‖Γ_{O_i}‖²_sh = 3Tr[Γ²_{O_i}]`, equals `6‖O ϕ₀‖²` for normalized
`ϕperp`. -/
theorem erratum_e002_eq51_value {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ)
    (ϕ ϕperp : ι → ℂ) (hϕperp : nq ϕperp = 1) :
    3 * (gammaO O ϕ ϕperp * gammaO O ϕ ϕperp).trace = ((6 * nq (O *ᵥ ϕ) : ℝ) : ℂ) := by
  rw [gammaO_trace_mul_self, hϕperp, mul_one]
  push_cast
  ring

/-- Erratum e002 (first part): the printed Eqs. (50) and (51) disagree for the low-rank
observable of Eq. (6) as soon as `O|ϕ₀⟩ ≠ 0`. -/
theorem erratum_e002_eq50_eq51_disagree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℂ) (ϕ ϕperp : ι → ℂ) (hϕperp : nq ϕperp = 1) (hO : 0 < nq (O *ᵥ ϕ)) :
    (gammaO O ϕ ϕperp).trace / (Fintype.card ι : ℂ) ≠
      3 * (gammaO O ϕ ϕperp * gammaO O ϕ ϕperp).trace := by
  rw [gammaO_trace, zero_div, erratum_e002_eq51_value O ϕ ϕperp hϕperp]
  intro h
  have hre : (0 : ℝ) = 6 * nq (O *ᵥ ϕ) := by
    have := congrArg Complex.re h
    simpa using this
  linarith

/-- The two candidate normalizations of Eq. (50) differ by a factor of two on the identity
operator of the ancilla-extended space, whose trace is `2N`. -/
theorem erratum_e002_normalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) :
    (1 : Matrix (Bool × ι) (Bool × ι) ℂ).trace / (Fintype.card ι : ℂ) = 2 ∧
      (1 : Matrix (Bool × ι) (Bool × ι) ℂ).trace / (2 * (Fintype.card ι : ℂ)) = 1 := by
  have htr : (1 : Matrix (Bool × ι) (Bool × ι) ℂ).trace = 2 * (Fintype.card ι : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring
  have hN' : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  rw [htr]
  constructor <;> field_simp

/-! ## Section 7: the resource ledger -/

/-- The total number of shots of the MODMD protocol: `K + d` time steps, each estimated with a
shared stream of `medianShotBudget k v ε δ` low-rank shadows. -/
def totalShots (K d k : ℕ) (v ε δ : ℝ) : ℕ := (K + d) * medianShotBudget k v ε δ

/-- The total shot budget is at most `(K + d)·612·(B/ε²)·log₄(2|Z|/δ)` for a Pauli pool with
`B = max_z ‖κ⃗_z‖₁²`. -/
theorem totalShots_le {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (κ : Z → PauliWord n → ℂ) (K d : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hv : ε ^ 2 ≤ 6 * Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)) :
    (totalShots K d (Fintype.card Z)
        (6 * Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2)) ε δ : ℝ) ≤
      ((K + d : ℕ) : ℝ) *
        (612 * (Finset.univ.sup' Finset.univ_nonempty (fun z => (∑ v, ‖κ z v‖) ^ 2) / ε ^ 2) *
          Real.logb 4 (2 * (Fintype.card Z : ℝ) / δ)) := by
  have h := pauliLowRankShadow_budget_rate κ hε hδ hd hv
  dsimp only [totalShots]
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The factor `2 log(I) < 4` quoted in Section V.B for the `I = 7` observable pool of Fig. 2. -/
theorem two_log_seven_lt_four : 2 * Real.log 7 < 4 := by
  have h7 : (7 : ℝ) < Real.exp 2 := by
    have h6 := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 6
    have hsum : (∑ i ∈ Finset.range 6, (2 : ℝ) ^ i / i.factorial) = 109 / 15 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog : Real.log 7 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h7
  linarith

/-- The quoted MODMD shot count `2(K + d) log(I) ε_noise⁻²` of Section V.B. -/
def quotedTotalShots (K d : ℕ) (I ε : ℝ) : ℝ := 2 * ((K + d : ℕ) : ℝ) * Real.log I / ε ^ 2

/-- For the `I = 7` pool of Fig. 2 the quoted MODMD count is less than four times the
single-observable count `(K + d) ε_noise⁻²`. -/
theorem quotedTotalShots_seven_le (K d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    quotedTotalShots K d 7 ε ≤ 4 * ((K + d : ℕ) : ℝ) / ε ^ 2 := by
  rw [quotedTotalShots]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 * ((K + d : ℕ) : ℝ) * Real.log 7 = Real.log 7 * (2 * ((K + d : ℕ) : ℝ)) := by ring
    _ ≤ 2 * (2 * ((K + d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [two_log_seven_lt_four]) (by positivity)
    _ = 4 * ((K + d : ℕ) : ℝ) := by ring

/-- The Trotter depth exponents of Section V.C: MODMD reaches `Õ(ϵ^{−2/3−5/(3p)})` for
`t_max = Õ(ϵ^{−2/3})`, while QPE needs `Ω(ϵ^{−1−1/p})`; the MODMD exponent is strictly smaller
for `p > 2`. -/
theorem modmd_depth_exponent_lt_qpe {p : ℝ} (hp : 2 < p) :
    2 / 3 + 5 / (3 * p) < 1 + 1 / p := by
  have hpn : p ≠ 0 := by linarith
  have h : 1 + 1 / p - (2 / 3 + 5 / (3 * p)) = (p - 2) / (3 * p) := by
    field_simp
    ring
  have hpos : 0 < (p - 2) / (3 * p) := div_pos (by linarith) (by linarith)
  linarith

/-- At `p = 2` the two Trotter depth exponents coincide. -/
theorem modmd_depth_exponent_le_qpe {p : ℝ} (hp : 2 ≤ p) :
    2 / 3 + 5 / (3 * p) ≤ 1 + 1 / p := by
  have hpn : p ≠ 0 := by linarith
  have h : 1 + 1 / p - (2 / 3 + 5 / (3 * p)) = (p - 2) / (3 * p) := by
    field_simp
    ring
  have hnn : 0 ≤ (p - 2) / (3 * p) := div_nonneg (by linarith) (by linarith)
  linarith

end QatlibClassicalShadows.Papers.ModmdShadow25.SpectralConvergence
